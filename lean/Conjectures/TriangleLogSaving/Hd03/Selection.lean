import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Conjectures.TriangleLogSaving.Hd03.Geometry
import Conjectures.TriangleLogSaving.Hd03.WalkMain
import Conjectures.TriangleLogSaving.Hd03.Dyadic
import Conjectures.TriangleLogSaving.Hd03.BandSupply

-- PoolError
section
namespace HD03.Pool

private theorem clearScale {D A B : ℝ} (hp : 0 < D) (k : ℕ) (h : A*D^k ≤ B*D^k) :
    A ≤ B := le_of_mul_le_mul_right h (pow_pos hp _)

theorem absorb {Y s c R M : ℝ} (hy : 100 ≤ Y) (hsy : s ≤ Y)
    (hs : 0 ≤ s) (hc : 1 ≤ c*Y) (hM : 0 ≤ M) (hr : R*Y^100 ≤ M) :
    4*s^2*R ≤ c*M := by
  have hy1 : 1 ≤ Y := le_trans (by norm_num : (1:ℝ) ≤ 100) hy
  have hp : 0 < Y := zero_lt_one.trans_le hy1
  have scale : 4*s^2 ≤ c*Y^100 := by
    calc
      _ ≤ Y*Y^2 := mul_le_mul ((by norm_num : (4:ℝ) ≤ 100).trans hy)
        (pow_le_pow_left₀ hs hsy 2) (sq_nonneg _) hp.le
      _ = Y^3 := by ring
      _ ≤ Y^99 := pow_le_pow_right₀ hy1 (by decide : 3 ≤ 99)
      _ ≤ c*Y*Y^99 := le_mul_of_one_le_left (by positivity) hc
      _ = _ := by ring
  refine clearScale hp 100 ?_
  calc
    _ = 4*s^2*(R*Y^100) := by ring
    _ ≤ 4*s^2*M := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ c*Y^100*M := mul_le_mul_of_nonneg_right scale hM
    _ = _ := by ring

private theorem removeDiv {D E A B : ℝ} (hp : 0 < D) (k : ℕ)
    (h : E ≤ A*(B/D^k)) : E*D^k ≤ A*B := by
  have hd := pow_pos hp k
  have he := mul_le_mul_of_nonneg_right h hd.le
  rwa [mul_assoc A, div_mul_cancel₀ _ hd.ne'] at he

theorem error {Y X H E : ℝ} (hy : 100 ≤ Y) (h0 : 0 ≤ H)
    (hH : H*Y^1000 = X^2) (he : E ≤ 8*(X^2*Y^6)*(X^6/Y^1300)) :
    E*Y^100 ≤ H*X^6 := by
  have hy1 : 1 ≤ Y := le_trans (by norm_num : (1:ℝ) ≤ 100) hy
  have hp : 0 < Y := zero_lt_one.trans_le hy1
  have hpow : 8*Y^1106 ≤ Y^1300 := by
    calc
      _ ≤ Y*Y^1106 := mul_le_mul_of_nonneg_right ((by norm_num : (8:ℝ) ≤ 100).trans hy)
        (by positivity)
      _ = Y^1107 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy1 (by decide : 1107 ≤ 1300)
  refine clearScale hp 1300 ?_
  calc
    _ = E*Y^1300 * Y^100 := by ring
    _ ≤ 8*(X^2*Y^6)*X^6*Y^100 :=
      mul_le_mul_of_nonneg_right (removeDiv hp 1300 he) (by positivity)
    _ = H*X^6 * (8*Y^1106) := by rw [← hH]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end HD03.Pool
end

-- PoolMoment
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Pool

private theorem cauchy (T : Finset ℕ) (S : ℕ → ℕ) :
    (∑ n ∈ T, S n)^2 ≤ T.card * ∑ n ∈ T, S n^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) S

theorem fourth (T : Finset ℕ) (S : ℕ → ℕ) :
    (∑ n ∈ T, S n)^4 ≤ T.card^3 * ∑ n ∈ T, S n^4 := by
  have h := cauchy T (fun n => S n^2)
  simp only [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl] at h
  calc
    _ = ((∑ n ∈ T, S n)^2)^2 := by rw [← pow_mul]
    _ ≤ (T.card * ∑ n ∈ T, S n^2)^2 := Nat.pow_le_pow_left (cauchy T S) _
    _ = T.card^2 * (∑ n ∈ T, S n^2)^2 := mul_pow _ _ _
    _ ≤ T.card^2 * (T.card * ∑ n ∈ T, S n^4) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem moment {T : Finset ℕ} {Y X H : ℕ} {S W : ℕ → ℕ}
    (hy : 100 ≤ Y) (hH : H * Y^1000 = X^2) (ht : T.card ≤ 16*X^3)
    (hW : ∑ n ∈ T, W n ≤ X^7*Y^200)
    (hS : ∀ n ∈ T, S n^4 ≤ (X^2*Y^6)^2 * ((X^2*Y^6)*(4*H)) * W n) :
    (∑ n ∈ T, S n) * Y^100 ≤ X^6 := by
  have hsum := sum_le_sum hS
  rw [← mul_sum] at hsum
  have small : 16384 * Y^618 ≤ Y^1000 := by
    have hy1 : 0 < Y := lt_of_lt_of_le (by decide : 0 < 100) hy
    have mono {a b : ℕ} (h : a ≤ b) : Y^a ≤ Y^b := Nat.pow_le_pow_right hy1 h
    calc
      _ ≤ Y^3 * Y^618 :=
        Nat.mul_le_mul_right _ (le_trans (by decide : 16384 ≤ 100^3)
          (Nat.pow_le_pow_left hy 3))
      _ = Y^621 := by ring
      _ ≤ _ := mono (by decide : 621 ≤ 1000)
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ ((16*X^3)^3 * ((X^2*Y^6)^2 * ((X^2*Y^6)*(4*H)) * (X^7*Y^200))) *
        (Y^100)^4 := by
      exact Nat.mul_le_mul_right _ ((fourth T S).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (hsum.trans (Nat.mul_le_mul_left _ hW))))
    _ = X^22 * H * (16384 * Y^618) := by ring
    _ ≤ X^22 * H * Y^1000 := Nat.mul_le_mul_left _ small
    _ = X^22 * X^2 := by rw [mul_assoc, hH]
    _ = _ := by ring

end HD03.Pool
end
end

-- PoolMain
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Pool

private theorem excess {X H s c m e S F : ℝ} (hx : 0 < X) (hh : 0 < H)
    (hc : 0 < c) (hm : c*X^6 ≤ s^2*m) (he : 4*s^2*e ≤ c*(H*X^6))
    (hS : 4*s^2*S ≤ c*X^6) (hF : H*m ≤ 4*H*F + e + H*S)
    (hf : s^2*F ≤ 16*X^3*((c/256)*X^3)) : False := by
  have hp : 0 < c*(H*X^6) := by positivity
  linarith only [hp, he, mul_le_mul_of_nonneg_left hm hh.le,
    mul_le_mul_of_nonneg_left hS hh.le, mul_le_mul_of_nonneg_left hF (sq_nonneg s),
    mul_le_mul_of_nonneg_left hf hh.le]

theorem select {T : Finset ℕ} {Y X H s : ℕ} {c : ℝ}
    {F S W : ℕ → ℕ} {m e : ℕ → ℝ}
    (hy : 100 ≤ Y) (hx : 0 < X) (hs : 1 ≤ s) (hsy : s ≤ Y)
    (hc : 1 ≤ c*Y) (hH : H * Y^1000 = X^2) (ht : T.card ≤ 16*X^3)
    (hm : c*(X:ℝ)^6 ≤ (s:ℝ)^2*(∑ n ∈ T, m n))
    (he : (∑ n ∈ T, e n) ≤ 8*((X:ℝ)^2*(Y:ℝ)^6)*((X:ℝ)^6/(Y:ℝ)^1300))
    (hW : ∑ n ∈ T, W n ≤ X^7*Y^200)
    (hS : ∀ n ∈ T, S n^4 ≤ (X^2*Y^6)^2 * ((X^2*Y^6)*(4*H)) * W n)
    (hF : ∀ n ∈ T, (H:ℝ)*m n ≤ (4:ℝ)*H*F n + e n + (H:ℝ)*S n) :
    ∃ n ∈ T, (c/256)*(X:ℝ)^3 ≤ (s:ℝ)^2*F n := by
  have hy' : (100:ℝ) ≤ Y := by exact_mod_cast hy
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hsy' : (s:ℝ) ≤ Y := Nat.cast_le.mpr hsy
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hc' := pos_of_mul_pos_left (zero_lt_one.trans_le hc) (Nat.cast_nonneg Y)
  have hH' : (H:ℝ)*(Y:ℝ)^1000 = (X:ℝ)^2 := by exact_mod_cast hH
  have hh : 0 < (H:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, zero_mul] at hH
    exact (pow_pos hx 2).ne hH
  have he' := absorb hy' hsy' hs'.le hc (by positivity) (error hy' hh.le hH' he)
  have hsum : (∑ n ∈ T, (S n:ℝ)) * (Y:ℝ)^100 ≤ (X:ℝ)^6 := by
    exact_mod_cast moment hy hH ht hW hS
  have hS' := absorb hy' hsy' hs'.le hc (by positivity) hsum
  have hF' := sum_le_sum hF
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hF'
  by_contra! hbad
  apply excess hx' hh hc' hm he' hS' hF'
  have ht' : (T.card : ℝ) ≤ 16*(X:ℝ)^3 := by exact_mod_cast ht
  calc
    _ = ∑ n ∈ T, (s:ℝ)^2*F n := mul_sum _ _ _
    _ ≤ ∑ _n ∈ T, (c/256)*(X:ℝ)^3 := sum_le_sum fun n hn => (hbad n hn).le
    _ = (T.card:ℝ)*((c/256)*(X:ℝ)^3) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht' (by positivity)

end HD03.Pool
end
end

-- GraphPick
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

variable (L : Blocks Y X Z B M s 3 c) (R : Blocks Y X Z B M s 1 c)

def Target (X Y s : ℕ) (c : ℝ) :=
  ∃ n ∈ Icc (2*X^3) (16*X^3), Even n ∧
    ∃ (h g : Slot → ℕ) (F : Finset Edge), (∀ e ∈ F, Admissible Y X n h g e) ∧
      Flow.Balanced F (src h g) (dst h g) ∧ c*(X:ℝ)^3 ≤ (s:ℝ)^2*F.card

def RectBound (Y X : ℕ) := ∀ W : ℕ → Finset Walk.Quad,
  (∀ n ∈ Icc (2*X^3) (16*X^3), ∀ w ∈ W n, Walk.Rectangle Y X n w) →
    ∑ n ∈ Icc (2*X^3) (16*X^3), (W n).card ≤ X^7*Y^200

variable {H : ℕ} (D : ∀ n, Data L R n H)

theorem rect_total (a : Size Y X Z B M s P) (hw : RectBound Y X) :
    ∑ n ∈ centers X, (Flow.quads (D n).S).card ≤ X^7*Y^200 :=
  (sum_le_sum_of_subset (filter_subset _ _)).trans
    (hw (fun n => Flow.quads (D n).S) (fun n _ => rectangle L R a (D n)))

theorem pick (a : Size Y X Z B M s P) (hw : RectBound Y X)
    (hc : 0 < c) (hc' : 1 ≤ (c/10000000000)^2 * (Y:ℝ))
    (hH : H * Y^1000 = X^2)
    (he : (∑ n ∈ centers X, err L R n (D n).ψ) ≤
      8*((X:ℝ)^2*(Y:ℝ)^6)*((X:ℝ)^6/(Y:ℝ)^1300)) :
    Target X Y s ((c/10000000000)^2/256) := by
  obtain ⟨n,hn,hf⟩ := Pool.select (F:=fun n => (D n).F.card)
    (S:=fun n => (D n).S.card) (W:=fun n => (Flow.quads (D n).S).card)
    (m:=mass L R) (e:=fun n => err L R n (D n).ψ)
    (by have := a.y; omega) (by have := a.x; omega) a.slow a.shigh hc' hH
    (centers_size (by have := a.x; omega)) (mass_lower L R a hc) he
    (rect_total L R D a hw) (fun n _ => (D n).count) (fun n _ => (D n).cost)
  obtain ⟨hi,hev⟩ := mem_filter.mp hn
  exact ⟨n,hi,hev,L.tag,R.tag,(D n).F,fun _ h => admissible L R a ((D n).sub h),(D n).bal,hf⟩

end HD03.Graph
end
end

-- GraphLimit
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

open Filter

def Adequate (Y X Z B M s P : ℕ) (c : ℝ) :=
  0 < c → 1 ≤ (c/10000000000)^2 * (Y:ℝ) → P.Prime →
  Size Y X Z B M s P → RectBound Y X → (∃ H : ℕ, H * Y^1000 = X^2) →
  ∀ (_ : Blocks Y X Z B M s 3 c) (_ : Blocks Y X Z B M s 1 c),
    Target X Y s ((c/10000000000)^2/256)

theorem lower_const (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, 1 ≤ (c/10000000000)^2 * (Y:ℝ) := by
  have hh : 0 < (c/10000000000)^2 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (c/10000000000)^2))] with Y hY
  exact (div_le_iff₀' hh).mp hY

theorem supply_of (h : ∀ Y X Z B M s P c, Adequate Y X Z B M s P c) : Supply := by
  obtain ⟨c,hc,hb⟩ := heads Band.supply
  refine ⟨(c/10000000000)^2/256,by positivity,?_⟩
  have ht : Tendsto (fun s : ℕ => 2^s : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hb,eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 10000000000),
    ht.eventually (Walk.divisor_bound 1000000001),ht.eventually Walk.bound,
    ht.eventually (lower_const hc)] with s hblocks hs hy hd hw hc'
  obtain ⟨P,hp,a⟩ := choose_size (s:=s) (Y:=2^s) (X:=(2^s)^1000000000) hy rfl hs rfl hd
  obtain ⟨L⟩ := hblocks 3 (by decide) le_rfl
  obtain ⟨R⟩ := hblocks 1 le_rfl (by decide)
  refine h (2^s) ((2^s)^1000000000) ((2^s)^187500001) ((2^s)^10000) ((2^s)^100000) s P c hc hc' hp a hw ?_ L R
  refine ⟨(2^s)^1999999000,?_⟩
  rw [← pow_add,← pow_mul (2^s) 1000000000 2]

end HD03.Graph
end
end
