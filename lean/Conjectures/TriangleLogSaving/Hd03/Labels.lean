import Conjectures.TriangleLogSaving.Hd03.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt

-- OutDef
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

abbrev Raw := (ℕ × ℕ) × (ℕ × ℕ)

def edges (n : ℕ) : Finset Raw :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let J := Finset.Icc 1 n
  ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b

def coeff (n a : ℕ) : ℝ :=
  -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
    (ArithmeticFunction.moebius d : ℝ))

def mass (e : Raw) := Real.log e.2.1 * Real.log e.2.2

def score (n : ℕ) (B : Finset Raw) :=
  ∑ e ∈ B, mass e * (coeff n e.1.1 * coeff n e.1.2)

def left (B : Finset Raw) (p d : ℕ) :=
  (B.filter fun e => e.2.1 = p ∧ d ∣ e.1.1).card

def right (B : Finset Raw) (q d : ℕ) :=
  (B.filter fun e => e.2.2 = q ∧ d ∣ e.1.2).card

def Success (δ : ℝ) (n : ℕ) : Prop :=
  ∃ U V : Finset Raw, U ⊆ edges n ∧ V ⊆ edges n ∧ Disjoint U V ∧
    δ*n ≤ |score n U - score n V| ∧ ∀ d ∈ Icc 1 n, d^16 ≤ n → ∀ t ∈ Icc 1 n,
      left U t d = left V t d ∧ right U t d = right V t d

def pack (e : Edge) : Raw := ((e.1.2,e.2.2),(e.1.1,e.2.1))

theorem pack_inj : Function.Injective pack := by
  let inv (x : Raw) : Edge := ((x.2.1,x.1.1),(x.2.2,x.1.2))
  exact fun _ _ he => congrArg inv he

structure Scale (s Y X n : ℕ) : Prop where
  hy : Y = 2^s
  hx : X = Y^1000000000
  big : 64 < Y
  logs : 12000000008 ≤ Real.log Y
  lo : 2*X^3 ≤ n
  hi : n ≤ 16*X^3

namespace Scale
variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}
variable (d : Scale s Y X n)
include d

theorem yp : 0 < Y := lt_trans (by decide : 0 < 64) d.big
theorem xp : 0 < X := by rw [d.hx]; exact pow_pos d.yp _
theorem yx : Y ≤ X := by
  have aux {u v B : ℕ} (h : u = v^B) (hb : B ≠ 0) : v ≤ u :=
    h ▸ Nat.le_self_pow hb _
  exact aux d.hx (by decide)
theorem xn : X^3 ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans d.lo
theorem yn : Y ≤ n := d.yx.trans ((Nat.le_self_pow (by decide) _).trans d.xn)
theorem np : 0 < n := d.yp.trans_le d.yn
theorem ylog : Real.log Y = (s:ℝ) * Real.log 2 := by
  rw [d.hy,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

end Scale

end HD03.Out
end
end

-- OutScale
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

namespace Scale

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}
private theorem grow {u v t k : ℕ} (hy : 1 < Y) (hn : n ≤ Y^u)
    (ht : Y^v ≤ t) (h : u < v*k) : n < t^k := by
  have hp := Nat.pow_lt_pow_right hy h
  rw [pow_mul] at hp
  exact (hn.trans_lt hp).trans_le (Nat.pow_le_pow_left ht _)

private theorem shrink {u v t k : ℕ} (hy : 0 < Y) (hn : Y^u ≤ n)
    (ht : t ≤ Y^v) (h : v*k ≤ u) : t^k ≤ n := by
  have hp := Nat.pow_le_pow_right hy h
  rw [pow_mul] at hp
  exact (Nat.pow_le_pow_left ht _).trans (hp.trans hn)

variable (d : Scale s Y X n)
include d

theorem upper_pow : n ≤ Y^(1000000000*3+1) := by
  rw [pow_succ',pow_mul,← d.hx]
  exact d.hi.trans (Nat.mul_le_mul_right _ ((show 16 ≤ 64 by decide).trans d.big.le))

theorem lower_pow : Y^(1000000000*3) ≤ n := by
  rw [pow_mul, ← d.hx]
  exact d.xn

theorem small_div {t : ℕ} (ht : t^16 ≤ n) : t ≤ Y^187500001 := by
  have hY : 1 < Y := lt_trans (by decide : 1 < 64) d.big
  exact le_of_not_gt fun h => ht.not_gt (grow hY d.upper_pow h.le (by decide))

theorem small_tag {t : ℕ} (ht : t ≤ Y^187000000) : t^16 ≤ n := by
  exact shrink d.yp d.lower_pow ht (by decide)

theorem lo_factor {a p k : ℕ} (h : X^3 ≤ p*a) (hp : p ≤ X^2*k) : X ≤ k*a := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos d.xp 2)
  rw [← mul_assoc, ← pow_succ]
  exact h.trans (Nat.mul_le_mul_right _ hp)

theorem hi_factor {a p k : ℕ} (h : p*a ≤ 8*X^3) (hp : X^2*k ≤ p) : k*a ≤ 8*X := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos d.xp 2)
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_right _ hp).trans h).trans_eq (by ring)

theorem left_fourth {a : ℕ} (h : X ≤ Y^4*a) : n < a^4 := by
  have ha : Y^999999996 ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos d.yp 4)
    rw [← pow_add, show 4+999999996 = 1000000000 by rfl, ← d.hx]
    exact h
  have hY : 1 < Y := lt_trans (by decide : 1 < 64) d.big
  exact grow hY d.upper_pow ha (by decide)

theorem right_cube {b : ℕ} (h : Y*b ≤ 8*X) : b^3 ≤ n := by
  have h8 : 8 ≤ Y := (show 8 ≤ 64 by decide).trans d.big.le
  have hb : b ≤ X := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h8).trans h) (by decide)
  exact (Nat.pow_le_pow_left hb 3).trans d.xn

theorem prime_square {p : ℕ} (h : X^2 ≤ p) : n < p^2 := by
  have hx : 16 < X := (lt_trans (by decide : 16 < 64) d.big).trans_le d.yx
  calc
    _ ≤ 16*X^3 := d.hi
    _ < X*X^3 := Nat.mul_lt_mul_of_pos_right hx (pow_pos d.xp _)
    _ = (X^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h _

end Scale

end HD03.Out
end
end

-- OutLog
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

namespace Scale

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}
variable (d : Scale s Y X n)
include d

theorem log_bounds :
    16 < 1 + Real.log n ∧ 1 + Real.log n ≤ 3000000002 * Real.log Y := by
  have h1 := Real.log_le_log (Nat.cast_pos.mpr d.yp) (Nat.cast_le.mpr d.yn)
  have h2 := Real.log_le_log (Nat.cast_pos.mpr d.np) (Nat.cast_le.mpr d.upper_pow)
  rw [Nat.cast_pow, Real.log_pow] at h2
  norm_num at h2
  constructor <;> linarith only [h1,h2,d.logs]

theorem floor_lt : ⌊(n:ℝ)/(1 + Real.log n)^12⌋₊ < X^3 := by
  have hlo := d.log_bounds.1
  have h1 : (1:ℝ) ≤ 1 + Real.log n := by linarith only [hlo]
  have hp : (16:ℝ) < (1+Real.log n)^12 := by
    refine hlo.trans_le ?_
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 12)
  have hpos : 0 < (1+Real.log n)^12 := by linarith only [hp]
  apply (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hpos.le)).mpr
  rw [div_lt_iff₀ hpos, mul_comm _ ((1+Real.log n)^12)]
  have ht : (n:ℝ) ≤ 16 * ((X^3 : ℕ):ℝ) := by exact_mod_cast d.hi
  exact ht.trans_lt (mul_lt_mul_of_pos_right hp (Nat.cast_pos.mpr (pow_pos d.xp _)))

theorem gap_exp : 8 * Real.exp ((1 + Real.log n)^(3/50:ℝ)) < Y := by
  have h1 : (1:ℝ) ≤ 1 + Real.log n := by linarith only [d.log_bounds.1]
  have ht : 0 ≤ Real.log Y := by linarith only [d.logs]
  have hL : 1 + Real.log n ≤ (Real.log Y / 2)^2 := by
    have hm := mul_le_mul_of_nonneg_right d.logs ht
    linarith only [hm,d.log_bounds.2]
  have hs : (1 + Real.log n)^(3/50:ℝ) ≤ Real.log Y / 2 := by
    calc
      _ ≤ (1 + Real.log n)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = Real.sqrt (1 + Real.log n) := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt ((Real.log Y / 2)^2) := Real.sqrt_le_sqrt hL
      _ = _ := Real.sqrt_sq (by positivity)
  have h8 : 8 < Real.exp (Real.log Y / 2) :=
    lt_of_lt_of_le (by linarith only [d.logs]) (Real.add_one_le_exp _)
  calc
    _ ≤ 8 * Real.exp (Real.log Y / 2) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hs) (by norm_num)
    _ < Real.exp (Real.log Y / 2) * Real.exp (Real.log Y / 2) :=
      mul_lt_mul_of_pos_right h8 (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add,add_halves,Real.exp_log (Nat.cast_pos.mpr d.yp)]

theorem coeff_gap {a b : ℕ} (ha : 0 < a) (hu : Y^3*a ≤ 8*X) (hl : X ≤ Y^2*b) :
    (a:ℝ)*Real.exp ((1 + Real.log n)^(3/50:ℝ)) < b := by
  have h : Y*a ≤ 8*b := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos d.yp 2)
    calc
      _ = Y^3*a := by ring
      _ ≤ 8*X := hu
      _ ≤ 8*(Y^2*b) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have h' : (Y:ℝ)*a ≤ 8*b := by exact_mod_cast h
  have hm := mul_lt_mul_of_pos_right d.gap_exp (Nat.cast_pos.mpr ha)
  linarith only [hm,h']

end Scale

end HD03.Out
end
end

-- OutTag
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Out
open Graph

variable {s Y X n : ℕ} {h g : Slot → ℕ} {x : Slot} {e : Edge} {F : Finset Edge}

theorem factorization (hf : Fits Y X h x) : ∃ u, x.2 = h x * u ∧ Box.Rough (Y^187500001) u := by
  rcases hf.shape with ⟨h1,hr⟩ | ⟨_,_,hw⟩
  · exact ⟨x.2, by rw [h1, one_mul],hr⟩
  · exact hw

namespace Scale
variable (d : Scale s Y X n)
include d

theorem positive (hf : Fits Y X h x) : 0 < x.2 := by
  have hval : 0 < x.1*x.2 := (pow_pos d.xp 3).trans_le hf.low
  exact Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hval; exact lt_irrefl _ hval

theorem tag_small (hf : Fits Y X h x) : (h x)^16 ≤ n := by
  rcases hf.shape with ⟨h1,_⟩ | ⟨_,hs,_⟩
  · rw [h1,one_pow]
    exact d.np
  · exact d.small_tag hs

/-- Below the cutoff a divisor only sees the distinguished part of a coefficient. -/
theorem tagged (hf : Fits Y X h x) {t : ℕ} (ht : 0 < t) (ht' : t^16 ≤ n) :
    t ∣ x.2 ↔ t ∣ h x := by
  obtain ⟨u,hu,hr⟩ := factorization hf
  have hc : t.Coprime u := Nat.coprime_of_dvd fun p hp hpt hpu =>
    (hr p hp hpu).not_ge ((Nat.le_of_dvd ht hpt).trans (d.small_div ht'))
  rw [hu]
  exact ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

theorem short (hf : Fits Y X h x) :
    (Icc 1 x.2).filter (fun t => t ∣ x.2 ∧ t^16 ≤ n) = (h x).divisors := by
  have hv : h x ∣ x.2 := by
    obtain ⟨u,hu,_⟩ := factorization hf
    exact ⟨u,hu⟩
  have hp := Nat.pos_of_dvd_of_pos hv (d.positive hf)
  ext t
  constructor
  · intro ht
    obtain ⟨ht0,ht1,ht2⟩ := mem_filter.mp ht
    exact Nat.mem_divisors.mpr ⟨(d.tagged hf (mem_Icc.mp ht0).1 ht2).mp ht1,hp.ne'⟩
  · intro ht
    have htd := Nat.dvd_of_mem_divisors ht
    have hle := Nat.le_of_dvd hp htd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ht,
      hle.trans (Nat.le_of_dvd (d.positive hf) hv)⟩, htd.trans hv,
      (Nat.pow_le_pow_left hle 16).trans (d.tag_small hf)⟩

theorem coeff_eq (hf : Fits Y X h x) : coeff n x.2 = if h x = 1 then -1 else 0 := by
  rw [coeff,d.short hf]
  rcases hf.shape with ⟨h1,_⟩ | ⟨hp,_,_⟩
  · simp [h1]
  · rw [hp.divisors,sum_insert (by simp [Ne.symm hp.ne_one]),sum_singleton,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
      ite_eq_right hp.ne_one]
    norm_num

end Scale

end HD03.Out
end
end
