import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- DenseData
section
open Finset Filter Real
noncomputable section
namespace HD01


variable {Y Z d P a b : ℕ} {S : Finset ℕ}

theorem dense_info (hy : 2 ≤ Y) (ha : 520 ≤ a) (ha' : a ≤ 600)
    (hb : 1376 ≤ b) (hb' : b ≤ 1456) (he : a+b = 1976)
    (m : ℕ) (hm : m ∈ products Y {1} a b) :
    Y^1976 < m ∧ m ≤ Y^1984 ∧ ∀ p : ℕ, p.Prime → p ∣ m → Y^500 < p := by
  have h := RangeData.dense hy ha ha' hb hb' he
  refine ⟨(h.odd_size hm).2.1,?_⟩
  obtain ⟨t,ht,r,hr,q,hq,rfl⟩ := mem_products.mp hm
  rw [mem_singleton.mp ht,one_mul]
  obtain ⟨pr,lr,ur⟩ := mem_band.mp hr
  obtain ⟨pq,lq,uq⟩ := mem_band.mp hq
  constructor
  · have hh := Nat.mul_le_mul ur uq
    rw [← pow_add,show a+4+(b+4) = 1984 by omega] at hh
    exact hh
  intro p pp hp
  rcases pp.dvd_mul.mp hp with hp|hp
  · rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp hp]
    exact powBelow lr hy (by omega)
  · rw [(Nat.prime_dvd_prime_iff_eq pp pq).mp hp]
    exact powBelow lq hy (by omega)

theorem mults_unit {P : ℕ} [Fact P.Prime] {S : Finset ℕ} {x : ZMod P}
    (h : 0 < mults S x) : 1 ≤ mults S x := by
  obtain ⟨b,hb,h1,h2⟩ := mults_mem_iff.mp h
  rw [mults, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h1,h2⟩⟩)

theorem RangeData.major [Fact P.Prime] (h : RangeData Y S a b)
    (hp : P ≤ Y^2001) (x : ZMod P) :
    mults (products Y S a b) x ≤ mults S x := by
  by_cases hv : 0 < mults (products Y S a b) x
  · obtain ⟨m,hm,hz,hdiv⟩ := mults_mem_iff.mp hv
    obtain ⟨t,ht,r,_,p,_,rfl⟩ := mem_products.mp hm
    exact (h.le_one hp x).trans (mults_unit (mults_mem_iff.mpr
      ⟨t,ht,hz,dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right t r) p) hdiv⟩))
  · exact (le_of_not_gt hv).trans (mults_nonneg _ _)

theorem mass_single : mass {1} = 1 := by simp [mass]

theorem RangeData.odd_size' (h : RangeData Y S a b) (s : Scale Y Z d P)
    {A : ℕ} (ha : A ≤ Z) :
    ∀ m ∈ products Y S a b, Odd m ∧ 16*A*m ≤ Y^2000 := by
  intro m hm
  exact ⟨(h.odd_size hm).1, s.rangeSize ha (h.odd_size hm).2.2⟩

end HD01
end
end

-- TransferIntervalBasic
section
/-!
Residue classes in a short interval. The interval is strictly below the
modulus, so counting via the natural representative introduces no wraparound.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01

def slab (X A t : ℕ) : Prop := X ≤ A * t ∧ A * t ≤ 2 * X ∧ t % 4 = 1

instance slabDecidable (X A t : ℕ) : Decidable (slab X A t) := by
  unfold slab
  infer_instance

def slice {P : ℕ} [Fact P.Prime] (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : ℝ :=
  if slab X A x.val then mults S x else 0

variable {P : ℕ} [Fact P.Prime]

omit [Fact P.Prime] in
private theorem div_count_nonneg (S : Finset ℕ) (x : ZMod P) : 0 ≤ mults S x := by
  unfold mults
  refine sum_nonneg fun m _ => ?_
  split <;> simp

theorem slice_le (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : slice X A S x ≤ mults S x := by
  unfold slice
  split
  · exact le_rfl
  · exact div_count_nonneg _ _

theorem slice_nonneg (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : 0 ≤ slice X A S x := by
  unfold slice
  split
  · exact div_count_nonneg _ _
  · exact le_rfl

namespace Transfer

def hits (P : ℕ) [Fact P.Prime] (X A m : ℕ) : Finset (ZMod P) :=
  univ.filter fun x => slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val

theorem mem_hits {X A m : ℕ} {x : ZMod P} :
    x ∈ hits P X A m ↔ slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val := by
  simp only [hits, mem_filter, mem_univ, true_and]

private def tick (X L m j : ℕ) : ℕ :=
  4 * (X / (4 * L) + 1) + m % 4 + 4 * j

private theorem tick_mod {m : ℕ} (hm : Odd m) (X L j : ℕ) :
    m * tick X L m j % 4 = 1 := by
  have h : tick X L m j % 4 = m % 4 := by unfold tick; omega
  rw [Nat.mul_mod, h]
  have hm' := Nat.odd_iff.mp hm
  rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h₁ | h₁ <;> norm_num [h₁]

private theorem tick_bounds {X L j : ℕ} (hL : 0 < L) (m : ℕ) (hj : j < X / (8 * L)) :
    X ≤ L * tick X L m j ∧ L * tick X L m j ≤ 2 * X := by
  constructor
  · calc
      X ≤ 4 * L * (X / (4 * L) + 1) := (Nat.lt_mul_div_succ X (by positivity)).le
      _ = L * (4 * (X / (4 * L) + 1)) := by ring
      _ ≤ L * tick X L m j := Nat.mul_le_mul_left _ (by unfold tick; omega)
  · calc
      L * tick X L m j ≤ L * (4 * (X / (4 * L)) + 8 * (j + 1)) :=
        Nat.mul_le_mul_left _ (by unfold tick; omega)
      _ = 4 * L * (X / (4 * L)) + (j + 1) * (8 * L) := by ring
      _ ≤ X + X := Nat.add_le_add (Nat.mul_div_le _ _)
        ((Nat.le_div_iff_mul_le (by positivity : 0 < 8 * L)).mp hj)
      _ = 2 * X := (two_mul _).symm

theorem hits_lower {X A m : ℕ} (hA : 1 ≤ A) (hm : Odd m) (hp : 100 * X < P) :
    X / (8 * (A * m)) ≤ (hits P X A m).card := by
  have hL := Nat.mul_pos hA hm.pos
  let u (j : ℕ) := m * tick X (A * m) m j
  let f (j : ℕ) : ZMod P := u j
  have hu (j : ℕ) (hj : j < X / (8 * (A * m))) : slab X A (u j) := by
    have hh := tick_bounds hL m hj
    rw [mul_assoc] at hh
    exact ⟨hh.1, hh.2, tick_mod hm X (A * m) j⟩
  have hf (j : ℕ) (hj : j < X / (8 * (A * m))) : (f j).val = u j := by
    have h := (hu j hj).2.1
    have ht : u j ≤ A * u j := Nat.le_mul_of_pos_left _ hA
    exact ZMod.val_natCast_of_lt (by omega)
  refine le_card_of_inj_on_range f ?_ ?_
  · intro j hj
    rw [mem_hits, hf j hj]
    exact ⟨hu j hj, by have := (hu j hj).2.2; omega, dvd_mul_right _ _⟩
  · intro i hi j hj hij
    have h := congrArg ZMod.val hij
    rw [hf i hi, hf j hj] at h
    have hh := Nat.mul_left_cancel hm.pos h
    unfold tick at hh
    omega

theorem hits_upper {X A m : ℕ} (hA : 1 ≤ A) (hm : Odd m) :
    (hits P X A m).card ≤ 2 * X / (A * m) + 1 := by
  have hL := Nat.mul_pos hA hm.pos
  let q (x : ZMod P) := x.val / m
  have hq (x : ZMod P) (hx : x ∈ hits P X A m) : q x * m = x.val :=
    Nat.div_mul_cancel (mem_hits.mp hx).2.2
  have h : (hits P X A m).card ≤ (range (2 * X / (A * m) + 1)).card := by
    refine card_le_card_of_injOn q ?_ ?_
    · intro x hx
      rw [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hL]
      calc
        _ = A * (q x * m) := by ac_rfl
        _ = A * x.val := by rw [hq x hx]
        _ ≤ _ := (mem_hits.mp hx).1.2.1
    · intro x hx y hy heq
      exact ZMod.val_injective P ((hq x hx).symm.trans ((congrArg (· * m) heq).trans (hq y hy)))
  simpa only [card_range] using h

end Transfer
end HD01
end
end

-- TransferInterval
section
/-!
Count one divisor at a time and sum. This argument does not require the
sets of multiples for different divisors to be disjoint.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Transfer

private theorem interval_count {X A m n : ℕ} (hL : 0 < A * m) (hsmall : 16 * A * m ≤ X)
    (hlo : X / (8 * (A * m)) ≤ n) (hhi : n ≤ 2 * X / (A * m) + 1) :
    X ≤ 16 * (A * m) * n ∧ A * m * n ≤ 3 * X := by
  let L := A * m
  have hX : 16 * L ≤ X := by simpa only [L, mul_assoc] using hsmall
  have h₈ : 0 < 8 * L := by dsimp only [L]; positivity
  have hq : 1 ≤ X / (8 * L) := (Nat.le_div_iff_mul_le h₈).mpr (by omega)
  change X / (8 * L) ≤ n at hlo
  change n ≤ 2 * X / L + 1 at hhi
  constructor
  · calc
      X ≤ 8 * L * (X / (8 * L) + 1) := (Nat.lt_mul_div_succ X h₈).le
      _ ≤ 8 * L * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * L * n := by ring
  · calc
      L * n ≤ L * (2 * X / L + 1) := Nat.mul_le_mul_left L hhi
      _ = L * (2 * X / L) + L := by rw [mul_add, mul_one]
      _ ≤ 2 * X + L := Nat.add_le_add_right (Nat.mul_div_le _ _) _
      _ ≤ 3 * X := by omega

private theorem hit_ratio {X A m : ℕ} (hX : 0 < X) (hA : 1 ≤ A)
    (hp : 100 * X < P) (hp' : P ≤ 200 * X) (hm : Odd m) (hs : 16 * A * m ≤ X) :
    (m : ℝ)⁻¹ / 3200 ≤ (A : ℝ) * ((hits P X A m).card / (P : ℝ)) ∧
    (A : ℝ) * ((hits P X A m).card / (P : ℝ)) ≤ (m : ℝ)⁻¹ := by
  let n := (hits P X A m).card
  have h := interval_count (Nat.mul_pos hA hm.pos) hs
    (hits_lower hA hm hp) (hits_upper hA hm)
  have hlow : P ≤ 3200 * A * m * n := by
    calc
      P ≤ 200 * X := hp'
      _ ≤ 200 * (16 * (A * m) * n) := Nat.mul_le_mul_left _ h.1
      _ = 3200 * A * m * n := by ring
  have hhigh : A * m * n ≤ P := h.2.trans (by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm.pos
  have hp₀ : 0 < P := lt_trans (Nat.mul_pos (by decide) hX) hp
  have hp'' : 0 < (P : ℝ) := by exact_mod_cast hp₀
  rw [← one_div, div_div, ← mul_div_assoc]
  constructor
  · refine (div_le_div_iff₀ (by positivity) hp'').mpr ?_
    rw [one_mul]
    calc
      (P : ℝ) ≤ 3200 * (A : ℝ) * (m : ℝ) * (n : ℝ) := by exact_mod_cast hlow
      _ = (A : ℝ) * (n : ℝ) * ((m : ℝ) * 3200) := by ring
  · refine (div_le_div_iff₀ hp'' hm').mpr ?_
    rw [one_mul]
    calc
      (A : ℝ) * (n : ℝ) * (m : ℝ) = (A : ℝ) * (m : ℝ) * (n : ℝ) := by ring
      _ ≤ (P : ℝ) := by exact_mod_cast hhigh

theorem slice_sum (X A : ℕ) (S : Finset ℕ) :
    (A : ℝ) * (𝔼 x : ZMod P, slice X A S x) =
      ∑ m ∈ S, (A : ℝ) * ((hits P X A m).card / (P : ℝ)) := by
  have hslice (x : ZMod P) : slice X A S x =
      ∑ m ∈ S, if slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val then (1 : ℝ) else 0 := by
    by_cases h : slab X A x.val <;> simp [slice, h, mults]
  simp_rw [hslice]
  rw [expect_sum_comm, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_boole]
  rfl

end Transfer

theorem slice_bounds (X A : ℕ) (S : Finset ℕ) (hX : 0 < X) (hA : 1 ≤ A)
    (hp : 100 * X < P) (hp' : P ≤ 200 * X) (hs : ∀ m ∈ S, Odd m ∧ 16 * A * m ≤ X) :
    mass S / 3200 ≤ (A : ℝ) * (𝔼 x : ZMod P, slice X A S x) ∧
    (A : ℝ) * (𝔼 x : ZMod P, slice X A S x) ≤ mass S := by
  have h (m : ℕ) (hm : m ∈ S) :=
    Transfer.hit_ratio hX hA hp hp' (hs m hm).1 (hs m hm).2
  rw [Transfer.slice_sum, mass, sum_div]
  exact ⟨sum_le_sum fun m hm => (h m hm).1, sum_le_sum fun m hm => (h m hm).2⟩

end HD01
end
end

-- FreqKernel
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

private def ksum (Z : ℕ) (y : ZMod P) : ℂ :=
  ∑ j ∈ range Z, ZMod.stdAddChar ((j : ZMod P) * y)

private theorem ksum_norm_le (Z : ℕ) (y : ZMod P) : ‖ksum Z y‖ ≤ (Z : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.stdAddChar_apply]

private theorem char_near_one (n : ℕ) :
    ‖ZMod.stdAddChar (n : ZMod P) - 1‖ ≤ 8 * (n : ℝ) / P := by
  have hc : ZMod.stdAddChar (n : ZMod P) =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / P : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring
  rw [hc]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity))
    (by positivity)

theorem kernel_nonneg (Z : ℕ) (y : ZMod P) : 0 ≤ kernel Z y := by
  unfold kernel
  positivity

theorem kernel_le (Z : ℕ) (y : ZMod P) : kernel Z y ≤ (Z : ℝ) := by
  change ‖ksum Z y‖ ^ 2 / (Z : ℝ) ≤ _
  rcases Z.eq_zero_or_pos with rfl | hZ
  · simp
  rw [div_le_iff₀ (by positivity), ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (ksum_norm_le Z y) _

theorem kernel_lower (Z : ℕ) (y : ZMod P) (h : 50 * Z * y.val ≤ P) :
    (Z : ℝ) / 4 ≤ kernel Z y := by
  rcases Z.eq_zero_or_pos with rfl | hZ
  · simp [kernel]
  have hP : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hj (j : ℕ) (hj : j ∈ range Z) :
      ‖ZMod.stdAddChar ((j : ZMod P) * y) - 1‖ ≤ (1 : ℝ) / 2 := by
    have hh : 50 * (j * y.val) ≤ P := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 (mem_range.mp hj).le)).trans h
    have hc := char_near_one (P := P) (j * y.val)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val] at hc
    refine hc.trans ((div_le_iff₀ hP).mpr ?_)
    have hhr : (50 : ℝ) * ((j * y.val : ℕ) : ℝ) ≤ P := by exact_mod_cast hh
    linarith [show (0 : ℝ) ≤ ((j * y.val : ℕ) : ℝ) by positivity]
  have hsum : ‖ksum Z y - (Z : ℂ)‖ ≤ (Z : ℝ) / 2 := by
    have he : (∑ _j ∈ range Z, (1 : ℂ)) = (Z : ℂ) := by simp
    unfold ksum
    rw [← he, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans ?_)
    simp [div_eq_mul_inv]
  have hnorm : (Z : ℝ) / 2 ≤ ‖ksum Z y‖ := by
    have ht := norm_sub_norm_le (Z : ℂ) (ksum Z y)
    rw [norm_sub_rev, Complex.norm_natCast] at ht
    linarith
  change _ ≤ ‖ksum Z y‖ ^ 2 / (Z : ℝ)
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by positivity) hnorm 2]

theorem kernel_step (Z : ℕ) (y : ZMod P) :
    |kernel Z (y+1) - kernel Z y| ≤ 100 * (Z : ℝ)^2 / P := by
  rcases Z.eq_zero_or_pos with rfl | hZ
  · simp [kernel]
  have hj (j : ℕ) (hj : j ∈ range Z) :
      ‖ZMod.stdAddChar ((j : ZMod P) * (y+1)) - ZMod.stdAddChar ((j : ZMod P)*y)‖ ≤
        8 * (Z : ℝ) / P := by
    rw [mul_add, mul_one, AddChar.map_add_eq_mul, ← mul_sub_one, norm_mul]
    have hu : ‖ZMod.stdAddChar ((j : ZMod P)*y)‖ = 1 := by simp [ZMod.stdAddChar_apply]
    rw [hu, one_mul]
    refine (char_near_one j).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity))
      (by positivity)
  have hsum : ‖ksum Z (y+1) - ksum Z y‖ ≤ 8 * (Z : ℝ)^2 / P := by
    unfold ksum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hsum' := (abs_norm_sub_norm_le (ksum Z (y+1)) (ksum Z y)).trans hsum
  have hadd : |‖ksum Z (y+1)‖ + ‖ksum Z y‖| ≤ 2 * (Z : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [ksum_norm_le Z (y+1), ksum_norm_le Z y]
  change |‖ksum Z (y+1)‖ ^ 2 / (Z : ℝ) - ‖ksum Z y‖ ^ 2 / (Z : ℝ)| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ (Z : ℝ) by positivity), sq_sub_sq,
    abs_mul, div_le_iff₀ (by positivity)]
  refine (mul_le_mul hadd hsum' (abs_nonneg _) (by positivity)).trans ?_
  have hpos : 0 ≤ (Z : ℝ)^3 / P := by positivity
  calc
    _ = 16 * ((Z : ℝ)^3 / P) := by ring
    _ ≤ 100 * ((Z : ℝ)^3 / P) := mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = _ := by ring

end HD01
end
end

-- Weights
section
open Finset Filter Real
open scoped BigOperators
noncomputable section
namespace HD01


variable {Y Z d a b A P : ℕ} [Fact P.Prime] {D : Finset ℕ}

def densityC : ℝ := smallC * smallC / 3200

theorem densityC_pos : 0 < densityC := by
  rw [densityC]
  have := smallC_pos
  positivity

theorem densityC_le : densityC ≤ 1 := by norm_num [densityC,smallC]

def light (Y A : ℕ) (D : Finset ℕ) (a b : ℕ) (x : ZMod P) : ℝ :=
  (A:ℝ) * slice (Y^2000) A (products Y D a b) x / mass D

def heavy (Y a b : ℕ) (x : ZMod P) : ℝ :=
  mults (products Y {1} a b) x

theorem light_nonneg (Y A : ℕ) (D : Finset ℕ) (a b : ℕ) (x : ZMod P) :
    0 ≤ light Y A D a b x := by
  have h : 0 ≤ mass D := sum_nonneg (by intros;positivity)
  exact div_nonneg (mul_nonneg (by positivity) (slice_nonneg _ _ _ _)) h

theorem heavy_nonneg (Y a b : ℕ) (x : ZMod P) :
    0 ≤ heavy Y a b x := mults_nonneg _ _

variable (s : Scale Y Z d P)
include s

theorem heavy_unit (h : RangeData Y {1} a b) (x : ZMod P) :
    0 ≤ heavy Y a b x ∧ heavy Y a b x ≤ 1 :=
  ⟨heavy_nonneg _ _ _ _,h.le_one s.plarge x⟩

theorem heavy_lower (h : RangeData Y {1} a b) :
    densityC ≤ (𝔼 x, heavy Y a b (x : ZMod P)) := by
  have hm := h.mass_lower s.supply
  rw [mass_single,one_mul] at hm
  have hs := (slice_bounds (Y^2000) 1 (products Y {1} a b) (s.ypow _) le_rfl
    s.plow s.pup (h.odd_size' s s.zone)).1
  rw [Nat.cast_one,one_mul] at hs
  refine le_trans (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 3200)) (hs.trans ?_)
  exact expect_le_expect (fun i _ => slice_le _ _ _ i)

variable (v : Thin Y d D) (h : RangeData Y D a b)
include v h

theorem light_mean (hA : 1 ≤ A) (hAZ : A ≤ Z) :
    densityC ≤ (𝔼 x, light Y A D a b (x : ZMod P)) ∧
    (𝔼 x, light Y A D a b (x : ZMod P)) ≤ 4 := by
  have hm := v.pos s.hy
  have hlo := h.mass_lower s.supply
  have hi := (slice_bounds (Y^2000) A D (s.ypow _) hA s.plow s.pup (by
    intro t ht
    have hv := v.aux s.hy s.dlow s.dup ht
    exact ⟨hv.odd s.hy, s.rangeSize hAZ (powUp hv.hi s.hy (by decide))⟩)).2
  have hs := (slice_bounds (Y^2000) A (products Y D a b) (s.ypow _) hA
    s.plow s.pup (h.odd_size' s hAZ)).1
  unfold light
  rw [← expect_div,← mul_expect]
  constructor
  · rw [le_div_iff₀ hm,densityC]
    linarith
  · rw [div_le_iff₀ hm]
    have hu : (𝔼 x, slice (Y^2000) A (products Y D a b) (x : ZMod P)) ≤
        (𝔼 x, slice (Y^2000) A D (x : ZMod P)) := by
      apply expect_le_expect
      intro x _
      unfold slice
      split
      · exact h.major s.plarge x
      · exact le_rfl
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg A)).trans
      (hi.trans (by linarith))

theorem light_limit (A : ℕ) (x : ZMod P) :
    light Y A D a b x ≤ (A:ℝ) * (mass D)⁻¹ := by
  have hm := v.pos s.hy
  rw [light, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) ((slice_le _ _ _ _).trans (h.le_one s.plarge x))

private theorem light_major (A : ℕ) (x : ZMod P) :
    light Y A D a b x ≤ (A:ℝ) * nu D x := by
  have hm := v.pos s.hy
  rw [light, nu, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((slice_le _ _ _ _).trans (h.major s.plarge x)) (by positivity)) hm.le

theorem light_first (x : ZMod P) :
    0 ≤ light Y 1 D a b x ∧ light Y 1 D a b x ≤ 4 * nu D x := by
  have hm := v.pos s.hy
  have hn : 0 ≤ nu D x := div_nonneg (mults_nonneg _ _) hm.le
  refine ⟨light_nonneg _ _ _ _ _ _,(light_major s v h 1 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) hn

theorem light_second (x : ZMod P) :
    0 ≤ light Y Z D a b x ∧ light Y Z D a b x ≤ 4 * (kernel Z x * nu D x) := by
  have hm := v.pos s.hy
  have hn : 0 ≤ nu D x := div_nonneg (mults_nonneg _ _) hm.le
  refine ⟨light_nonneg _ _ _ _ _ _,?_⟩
  by_cases hz : slab (Y^2000) Z x.val
  · have hx : 50*Z*x.val ≤ P := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 50 hz.2.1).trans (by
        rw [← mul_assoc]
        exact s.plow.le)
    refine (light_major s v h Z x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [kernel_lower Z x hx]) hn
  · have hf : light Y Z D a b x = 0 := by simp [light,slice,hz]
    rw [hf]
    exact mul_nonneg (by norm_num) (mul_nonneg (kernel_nonneg Z x) hn)

end HD01
end
end
