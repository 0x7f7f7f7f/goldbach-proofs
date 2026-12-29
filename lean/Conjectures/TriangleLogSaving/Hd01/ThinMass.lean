import Conjectures.TriangleLogSaving.Hd01.Factors
import Conjectures.TriangleLogSaving.Hd01.Realization
import Conjectures.TriangleLogSaving.Hd01.Weights
import Mathlib.Algebra.BigOperators.Fin

-- DCTheta
section
open Finset Filter Real

namespace HD01.DC

private theorem log_lower {D : Finset ℕ} {Y : ℕ} (hy : 2 ≤ Y)
    (hd : ∀ p ∈ D, Y ≤ p) :
    (D.card:ℝ)*log Y ≤ ∑ p ∈ D, log p := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp => log_le_log (by positivity) (Nat.cast_le.mpr (hd p hp))

private theorem logs_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem theta_control (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, (Y:ℝ) ≤ x →
      (1-ε)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1+ε)*x := by
  obtain ⟨r,hr⟩ := (Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds (show 1-ε < 1 by linarith)).and
      (eventually_lt_nhds (show 1 < 1+ε by linarith)))).exists_forall_of_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
    eventually_ge_atTop (2:ℕ)] with Y hy hy'
  intro x hx
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  change r ≤ (Y:ℝ) at hy
  obtain ⟨h1,h2⟩ := hr x (hy.trans hx)
  exact ⟨((lt_div_iff₀ hx').mp h1).le, ((div_lt_iff₀ hx').mp h2).le⟩

theorem card_control :
    ∀ᶠ Y : ℕ in atTop, ∀ d : ℕ, Y ≤ d → ∀ D : Finset ℕ,
    (∀ p ∈ D, p.Prime ∧ Y ≤ p ∧ p ≤ d) →
      (D.card:ℝ) ≤ 4*(d:ℝ)/log Y := by
  filter_upwards [theta_control 3 (by norm_num),eventually_ge_atTop (2:ℕ)] with Y hy hy'
  intro d hd D hD
  have hlog : 0 < log Y := log_pos (by exact_mod_cast hy')
  rw [le_div_iff₀ hlog]
  apply (log_lower hy' (fun p hp => (hD p hp).2.1)).trans
  have sub : D ⊆ (Ioc 0 ⌊(d:ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,_,hu⟩ := hD p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,by simpa only [Nat.floor_natCast] using hu⟩,pr⟩
  calc
    _ ≤ Chebyshev.theta d := sum_le_sum_of_subset_of_nonneg sub
      (fun p hp _ => logs_nonneg p (mem_filter.mp hp).2)
    _ ≤ (1+3)*(d:ℝ) := (hy d (Nat.cast_le.mpr hd)).2
    _ = _ := by ring

theorem near_control {Y : ℕ} {D : Finset ℕ} {l u : ℝ} (hy : 2 ≤ Y)
    (hl : 0 ≤ l) (hu : l ≤ u)
    (hD : ∀ p ∈ D, p.Prime ∧ Y ≤ p ∧ l < p ∧ (p:ℝ) ≤ u) :
    (D.card:ℝ)*log Y ≤ Chebyshev.theta u - Chebyshev.theta l := by
  apply (log_lower hy (fun p hp => (hD p hp).2.1)).trans
  have sub : (Ioc 0 ⌊l⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊u⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨⟨h1,h2⟩,h3⟩ := (show (0<p ∧ p ≤ ⌊l⌋₊) ∧ p.Prime from by
      simpa only [mem_filter,mem_Ioc] using hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans (Nat.floor_mono hu)⟩,h3⟩
  rw [Chebyshev.theta, Chebyshev.theta, ← sum_sdiff_eq_sub sub]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpr,_,hp1,hp2⟩ := hD p hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hpr.pos,(Nat.le_floor_iff (hl.trans hu)).mpr hp2⟩,hpr⟩,?_⟩
    intro h
    exact ((Nat.floor_lt hl).mpr hp1).not_ge (mem_Ioc.mp (mem_filter.mp h).1).2
  · intro p hp _
    exact logs_nonneg p (mem_filter.mp (mem_sdiff.mp hp).1).2

theorem thin_size {Y d : ℕ} {D : Finset ℕ} (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d)
    (hD : Thin Y d D) (t : ℕ) (ht : t ∈ D) : Y ≤ t := by
  have h1 := Nat.le_self_pow (by decide : 52 ≠ 0) Y
  exact h1.trans (hD.large hy hd t ht).le

theorem thin_card :
    ∀ᶠ Y : ℕ in atTop, ∀ d : ℕ, ∀ D : Finset ℕ, 2*Y^125 ≤ d →
      Thin Y d D → (D.card:ℝ) ≤ 4*(d:ℝ)/log Y := by
  filter_upwards [card_control,eventually_ge_atTop (2:ℕ)] with Y h hy
  intro d D hd hD
  have hY := Nat.le_self_pow (by decide : 125 ≠ 0) Y
  apply h d (by omega) D
  exact fun p hp => ⟨(hD.shape p hp).2.2,thin_size hy hd hD p hp,(hD.shape p hp).2.1⟩

end HD01.DC
end

-- DCLocal
section
open Finset Filter Real

namespace HD01.DC

theorem local_count (a : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ Y : ℕ in atTop, ∀ (d : ℕ) (D : Finset ℕ),
      2*Y^125 ≤ d → Thin Y d D →
      (D.card:ℝ) ≤ 4*(d:ℝ)/log Y ∧ ∀ t ∈ D,
        ((Grid.close D (ε*d) t).card:ℝ) ≤ (a^2/2)*(4*(d:ℝ)/log Y) := by
  let ε := min ((1:ℝ)/8) (a^2/4)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he1 : ε ≤ 1/8 := min_le_left _ _
  have he2 : ε ≤ a^2/4 := min_le_right _ _
  refine ⟨ε,he,?_⟩
  filter_upwards [thin_card,theta_control ε he,eventually_ge_atTop (2:ℕ)] with Y hcard hh hy
  intro d D hd hD
  refine ⟨hcard d D hd hD,fun t ht => ?_⟩
  have hY : 4*Y ≤ d := by
    have h0 := Nat.mul_le_mul_right Y hy
    have h1 : Y^2 ≤ Y^125 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [sq] at h1
    omega
  have hlog := log_pos (show 1 < (Y:ℝ) by exact_mod_cast hy)
  have lo : (d:ℝ) < 2*t := by exact_mod_cast (hD.shape t ht).1
  have up : (t:ℝ) ≤ d := Nat.cast_le.mpr (hD.shape t ht).2.1
  have hl : (Y:ℝ) ≤ t - ε*d := by
    have h4 : 4*(Y:ℝ) ≤ d := by exact_mod_cast hY
    linarith [mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg (α := ℝ) d)]
  have hu : (t:ℝ) - ε*d ≤ t + ε*d := by linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) d)]
  have hn : ∀ p ∈ Grid.close D (ε*d) t, p.Prime ∧ Y ≤ p ∧
      (t:ℝ)-ε*d < p ∧ (p:ℝ) ≤ t+ε*d := by
    intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    have hx' := abs_lt.mp hx
    exact ⟨(hD.shape p hp').2.2,thin_size hy hd hD p hp',by linarith,by linarith⟩
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  refine (near_control hy ((Nat.cast_nonneg _).trans hl) hu hn).trans ?_
  have h1 := (hh _ hl).1
  have h2 := (hh _ (hl.trans hu)).2
  linarith [mul_le_mul_of_nonneg_left up he.le,
    mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg (α := ℝ) d)]

end HD01.DC
end

-- ArWeight
section
open Finset Real
noncomputable section
namespace HD01.Ar
open FourSieve

def q (t : ℕ) := W t / t
def raw (a : ℕ × ℕ) := q a.1 * q a.2
def den : ℝ := 256 * (626 * C)
def fac (Y : ℕ) (i : Fin 4) : ℝ := if i.val < 2 then 1 else log Y
def budget (Y : ℕ) (i : Fin 4) := den * fac Y i
def measure (Y : ℕ) (i : Fin 4) (a : ℕ × ℕ) := raw a / budget Y i
def heads (D : Finset ℕ) (i : Fin 4) : Finset ℕ := if i.val < 2 then D else {1}

variable {Y d : ℕ} {D U : Finset ℕ} {ξ : ℝ}

theorem q_nonneg (t : ℕ) : 0 ≤ q t :=
  div_nonneg (zero_le_one.trans (one_le_W _)) (Nat.cast_nonneg _)

theorem raw_nonneg (a : ℕ × ℕ) : 0 ≤ raw a :=
  mul_nonneg (q_nonneg _) (q_nonneg _)

theorem den_pos : 0 < den := by
  have h := zero_lt_one.trans_le one_le_C
  unfold den
  positivity

theorem fac_pos (hl : 1 ≤ log Y) (i : Fin 4) : 0 < fac Y i := by
  unfold fac
  split
  · exact zero_lt_one
  exact zero_lt_one.trans_le hl

theorem budget_pos (hl : 1 ≤ log Y) (i : Fin 4) : 0 < budget Y i :=
  mul_pos den_pos (fac_pos hl _)

theorem measure_nonneg (hl : 1 ≤ log Y) (i : Fin 4) (a : ℕ × ℕ) :
    0 ≤ measure Y i a := div_nonneg (raw_nonneg _) (budget_pos hl i).le

theorem budget_product (Y : ℕ) :
    ∏ i, budget Y i = den^4 * (log Y)^2 := by
  rw [Fin.prod_univ_four]
  change den*1 * (den*1) * (den*log Y) * (den*log Y) = _
  ring

theorem erase_product (hl : 1 ≤ log Y) (i : Fin 4) (a : Fin 4 → ℕ × ℕ) :
    budget Y i * (∏ j ∈ univ.erase i, raw (a j)) =
      den^4 * (log Y)^2 * ∏ j ∈ univ.erase i, measure Y j (a j) := by
  rw [← budget_product,← mul_prod_erase _ _ (mem_univ i),mul_assoc,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  exact (mul_div_cancel₀ _ (budget_pos hl j).ne').symm

theorem prime_sum (hd : 0 < d) (hl : 1 ≤ log Y) (hD : Thin Y d D)
    (hU : U ⊆ D) (hn : (U.card:ℝ) ≤ ξ * (4*(d:ℝ)/log Y)) :
    ∑ t ∈ U, q t ≤ ξ * (256/log Y) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hl' : 0 < log Y := zero_lt_one.trans_le hl
  calc
    _ ≤ ∑ _t ∈ U, 64 / (d:ℝ) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ht',_,hp⟩ := hD.shape t (hU ht)
      have hh : (d:ℝ) < 2*t := by exact_mod_cast ht'
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr hp.pos) hd').mpr
      linarith only [hh,mul_le_mul_of_nonneg_right (W_prime hp) hd'.le]
    _ = (U.card:ℝ) * (64/d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ξ * (4*(d:ℝ)/log Y) * (64/d) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by field_simp; ring

theorem head_bound (hd : 0 < d) (hl : 1 ≤ log Y) (hD : Thin Y d D)
    (hn : (D.card:ℝ) ≤ 4*(d:ℝ)/log Y) (i : Fin 4) :
    ∑ t ∈ heads D i, q t ≤ 1 * (256*fac Y i/log Y) := by
  have hl' := zero_lt_one.trans_le hl
  unfold heads fac
  split
  · rw [mul_one]
    exact prime_sum hd hl hD (Subset.refl _) (by rw [one_mul]; exact hn)
  rw [sum_singleton,q,W,Nat.primeFactors_one,prod_empty,Nat.cast_one,div_one,
    one_mul,mul_div_cancel_right₀ _ hl'.ne']
  norm_num

theorem head_local (hd : 0 < d) (hl : 1 ≤ log Y) (hD : Thin Y d D)
    (i : Fin 4) (hi : i.val < 2) (α ε : ℝ) (t : ℕ)
    (hn : ((Grid.close D (ε*d) t).card:ℝ) ≤ (α^2/2)*(4*(d:ℝ)/log Y)) :
    ∑ u ∈ Grid.close D (ε*d) t, q u ≤ α^2 * (256*fac Y i/log Y) := by
  have hl' := zero_lt_one.trans_le hl
  rw [fac,ite_eq_left hi,mul_one]
  apply prime_sum hd hl hD (filter_subset _ _)
  exact hn.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg α]) (by positivity))

theorem tail_bound (hl : 1 ≤ log Y) :
    ∑ m ∈ Icc 1 (Y^625), q m ≤ 626 * C * log Y := by
  have hc := zero_le_one.trans one_le_C
  refine (sum_W_div _).trans ?_
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl hc]

theorem box_mass (hl : 1 ≤ log Y) (i : Fin 4) (hξ : 0 ≤ ξ)
    (hu : ∑ t ∈ U, q t ≤ ξ * (256*fac Y i/log Y)) :
    ∑ a ∈ U ×ˢ Icc 1 (Y^625), raw a ≤ ξ * budget Y i := by
  have hl' := zero_lt_one.trans_le hl
  have hf := fac_pos hl i
  rw [sum_product]
  simp only [raw,← mul_sum,← sum_mul]
  refine (mul_le_mul hu (tail_bound hl) (sum_nonneg fun _ _ => q_nonneg _) (by positivity)).trans_eq ?_
  unfold budget den
  field_simp

theorem mass_le_one (hl : 1 ≤ log Y) (hd : 0 < d) (hD : Thin Y d D)
    (hn : (D.card:ℝ) ≤ 4*(d:ℝ)/log Y) (i : Fin 4) (L : Finset (ℕ × ℕ))
    (hL : L ⊆ heads D i ×ˢ Icc 1 (Y^625)) : ∑ a ∈ L, measure Y i a ≤ 1 := by
  unfold measure
  rw [← sum_div,div_le_iff₀ (budget_pos hl i)]
  exact (sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => raw_nonneg _)).trans
    (box_mass hl i zero_le_one (head_bound hd hl hD hn i))

end HD01.Ar
end
end

-- ArNorm
section
open Finset Real
noncomputable section
namespace HD01.Ar
open FourSieve

def val (a : ℕ × ℕ) := a.1 * a.2
def main (K : ℝ) (Y m : ℕ) := 2*K * W m * (Y:ℝ)^2000 / (log Y)^4

theorem main_nonneg {K : ℝ} (hk : 0 ≤ K) (Y m : ℕ) : 0 ≤ main K Y m := by
  have hw := zero_le_one.trans (one_le_W m)
  unfold main
  positivity

theorem q_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : q (a*b) ≤ q a * q b := by
  unfold q
  rw [Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (W_mul ha hb) (by positivity)

theorem val_le_raw {a : ℕ × ℕ} (ha : 0 < val a) : q (val a) ≤ raw a := by
  exact q_mul (Nat.pos_of_ne_zero fun he => by simp [val,he] at ha)
    (Nat.pos_of_ne_zero fun he => by simp [val,he] at ha)

theorem q_four (a : Fin 4 → ℕ × ℕ) (ha : ∀ i, 0 < val (a i)) :
    q (∏ i, val (a i)) ≤ ∏ i, raw (a i) := by
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  have h01 := Nat.mul_pos (ha 0) (ha 1)
  have h012 := Nat.mul_pos h01 (ha 2)
  refine (q_mul h012 (ha 3)).trans ?_
  refine mul_le_mul ?_ (val_le_raw (ha 3)) (q_nonneg _) (mul_nonneg
    (mul_nonneg (raw_nonneg _) (raw_nonneg _)) (raw_nonneg _))
  refine (q_mul h01 (ha 2)).trans ?_
  refine mul_le_mul ?_ (val_le_raw (ha 2)) (q_nonneg _)
    (mul_nonneg (raw_nonneg _) (raw_nonneg _))
  exact (q_mul (ha 0) (ha 1)).trans (mul_le_mul (val_le_raw (ha 0)) (val_le_raw (ha 1))
    (q_nonneg _) (raw_nonneg _))

theorem q_insert (i : Fin 4) (a : Fin 4 → ℕ × ℕ) (b : ℕ × ℕ)
    (ha : ∀ j, 0 < val (Function.update a i b j)) :
    q (∏ j, val (Function.update a i b j)) ≤ raw b * ∏ j ∈ univ.erase i, raw (a j) := by
  refine (q_four _ ha).trans_eq ?_
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl ?_
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem error_small {Y d : ℕ} (hy : 2 ≤ Y) (hl : 1 ≤ log Y)
    (hd : d ≤ Y^1946) :
    (Y:ℝ)^16 * (d * (log Y)^4) ≤ (Y:ℝ)^2000 := by
  have hl' := zero_lt_one.trans_le hl
  have hY : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hd' : (d:ℝ) ≤ (Y:ℝ)^1946 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr hd
  calc
    _ ≤ (Y:ℝ)^16 * ((Y:ℝ)^1946 * (Y:ℝ)^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd'
        (pow_le_pow_left₀ hl'.le (log_le_self (by positivity)) _) (by positivity)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ hY (by decide)

theorem normalized {Y d m : ℕ} {K N : ℝ} (hy : 2 ≤ Y) (hl : 1 ≤ log Y)
    (hk : 0 ≤ K) (hd : 0 < d) (he : d ≤ Y^1946)
    (h : N ≤ K * W m * W d * (Y:ℝ)^2000 / ((d:ℝ) * (log Y)^4) + K * (Y:ℝ)^16) :
    N ≤ main K Y m * q d := by
  have hl' := zero_lt_one.trans_le hl
  have hw : 1 ≤ W m * W d := one_le_mul_of_one_le_of_one_le (one_le_W _) (one_le_W _)
  have herr : K * (Y:ℝ)^16 ≤ K * W m * W d * (Y:ℝ)^2000 / ((d:ℝ) * (log Y)^4) := by
    rw [le_div_iff₀ (by positivity),mul_assoc K,mul_assoc K (W m)]
    exact (mul_le_mul_of_nonneg_left (error_small hy hl he) hk).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hk hw) (by positivity))
  refine (h.trans (add_le_add le_rfl herr)).trans_eq ?_
  unfold main q
  rw [div_mul_div_comm,mul_comm ((log Y)^4),← add_div]
  ring

end HD01.Ar
end
end
