import Mathlib
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.InverseSeries

noncomputable section
open scoped Classical
open Finset.HasAntidiagonal

namespace Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts

private def Shifted (F : PowerSeries (Polynomial ℝ)) (c : ℕ → ℝ) : Prop :=
  PowerSeries.coeff 0 F = 1 ∧
  ∀ k : ℕ, 1 ≤ k →
    (∀ m : ℕ, k ≤ m → (PowerSeries.coeff k F).coeff m = 0) ∧
    (PowerSeries.coeff k F).coeff (k - 1) = c k

private theorem shifted_one : Shifted 1 (fun _ => 0) := by
  refine ⟨by simp, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  simp [PowerSeries.coeff_one, hk0]

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff ℝ m) f s

private theorem shifted_mul {F₁ F₂ : PowerSeries (Polynomial ℝ)} {c₁ c₂ : ℕ → ℝ}
    (h₁ : Shifted F₁ c₁) (h₂ : Shifted F₂ c₂) :
    Shifted (F₁ * F₂) (fun k => c₁ k + c₂ k) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h₁.1, h₂.1, mul_one]
  · have hdecomp : PowerSeries.coeff k (F₁ * F₂) =
        PowerSeries.coeff k F₁ + PowerSeries.coeff k F₂ +
        ∑ p ∈ (antidiagonal k).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
          PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 F₂ := by
      rw [PowerSeries.coeff_mul]
      have hk0 : (k, 0) ≠ (0, k) := by
        intro h
        have := Prod.mk.inj h
        omega
      have hsub : ({(k, 0), (0, k)} : Finset (ℕ × ℕ)) ⊆ antidiagonal k := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> rw [mem_antidiagonal] <;> omega
      have hsdiff : antidiagonal k \ {(k, 0), (0, k)} =
          (antidiagonal k).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_sdiff, mem_antidiagonal, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Finset.mem_filter]
        omega
      rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_pair hk0, h₂.1, h₁.1, mul_one, one_mul]
      abel
    have hcross_zero : ∀ m : ℕ, k - 1 ≤ m →
        (∑ p ∈ (antidiagonal k).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
          PowerSeries.coeff p.1 F₁ * PowerSeries.coeff p.2 F₂).coeff m = 0 := by
      intro m hm
      rw [poly_coeff_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, mem_antidiagonal] at hp
      rcases hp with ⟨hsum, hp1, hp2⟩
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqsum : q.1 + q.2 = m := mem_antidiagonal.mp hq
      by_cases hqa : p.1 ≤ q.1
      · rw [(h₁.2 p.1 hp1).1 q.1 hqa, zero_mul]
      · have hqb : p.2 ≤ q.2 := by omega
        rw [(h₂.2 p.2 hp2).1 q.2 hqb, mul_zero]
    constructor
    · intro m hm
      rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add,
        (h₁.2 k hk).1 m hm, (h₂.2 k hk).1 m hm,
        hcross_zero m (by omega)]
      ring
    · rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add,
        (h₁.2 k hk).2, (h₂.2 k hk).2, hcross_zero (k - 1) le_rfl]
      ring

private theorem shifted_pow {F : PowerSeries (Polynomial ℝ)} {c : ℕ → ℝ}
    (h : Shifted F c) (r : ℕ) :
    Shifted (F ^ r) (fun k => (r : ℝ) * c k) := by
  induction r with
  | zero =>
    simpa using shifted_one
  | succ r ih =>
    rw [pow_succ]
    have hm := shifted_mul ih h
    refine ⟨hm.1, fun k hk => ⟨(hm.2 k hk).1, ?_⟩⟩
    rw [(hm.2 k hk).2]
    push_cast
    ring

private theorem shifted_prod {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries (Polynomial ℝ)) (c : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Shifted (F i) (c i)) :
    Shifted (∏ i ∈ s, F i) (fun k => ∑ i ∈ s, c i k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using shifted_one
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hm := shifted_mul (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))
    refine ⟨hm.1, fun k hk => ⟨(hm.2 k hk).1, ?_⟩⟩
    rw [(hm.2 k hk).2]
    change c a k + ∑ i ∈ s, c i k = ∑ i ∈ Finset.cons a s ha, c i k
    rw [Finset.sum_cons]

private theorem coeff_y_pow (d j k : ℕ) :
    PowerSeries.coeff k
      ((PowerSeries.C ((Polynomial.X : Polynomial ℝ) ^ (d - 1)) * PowerSeries.X ^ d) ^ j) =
      if k = d * j then (Polynomial.X : Polynomial ℝ) ^ ((d - 1) * j) else 0 := by
  rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private theorem shifted_base_even {d : ℕ} (hd : 1 ≤ d) :
    Shifted (1 + PowerSeries.C ((Polynomial.X : Polynomial ℝ) ^ (d - 1)) * PowerSeries.X ^ d)
      (fun k => if k = d then 1 else 0) := by
  have hy1 := coeff_y_pow d 1
  simp only [pow_one, mul_one] at hy1
  refine ⟨?_, fun k hk => ?_⟩
  · rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl, hy1 0]
    have : 0 ≠ d := by omega
    simp [this]
  · have hk0 : k ≠ 0 := by omega
    dsimp only
    rw [map_add, PowerSeries.coeff_one, ite_eq_right hk0, zero_add, hy1 k]
    by_cases hkd : k = d
    · subst hkd
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine ⟨fun m hm => ?_, ?_⟩
      · rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
      · rw [Polynomial.coeff_X_pow, ite_eq_left rfl]
    · simp [hkd]

private theorem shifted_base_odd {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    Shifted (∑ j ∈ Finset.range (n + 1),
        (PowerSeries.C ((Polynomial.X : Polynomial ℝ) ^ (d - 1)) * PowerSeries.X ^ d) ^ j)
      (fun k => if k = d then 1 else 0) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [map_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [coeff_y_pow, ite_eq_right]
      have : 0 < d * j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hj0)
      omega
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  · dsimp only
    constructor
    · intro m hm
      rw [map_sum, poly_coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_y_pow]
      split_ifs with hkj
      · rw [Polynomial.coeff_X_pow, ite_eq_right]
        have hj1 : 1 ≤ j := by
          rcases j with _ | j'
          · simp at hkj; omega
          · omega
        have hdeg : (d - 1) * j < k := by
          have : (d - 1) * j + j = d * j := by
            calc (d - 1) * j + j = ((d - 1) + 1) * j := by ring
            _ = d * j := by rw [Nat.sub_add_cancel hd1]
          omega
        omega
      · simp
    · rw [map_sum, poly_coeff_sum]
      by_cases hkd : k = d
      · subst hkd
        rw [ite_eq_left rfl, Finset.sum_eq_single 1]
        · rw [coeff_y_pow, ite_eq_left (Nat.mul_one k).symm, Nat.mul_one,
            Polynomial.coeff_X_pow, ite_eq_left rfl]
        · intro j _ hj1
          rw [coeff_y_pow]
          split_ifs with hkj
          · exfalso
            have : j = 1 := by
              have h1 : k * 1 = k * j := by linarith
              exact (Nat.mul_right_inj (by omega : k ≠ 0)).mp h1.symm
            exact hj1 this
          · simp
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega : 1 < n + 1)) hmem
      · rw [ite_eq_right hkd]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_y_pow]
        split_ifs with hkj
        · rw [Polynomial.coeff_X_pow, ite_eq_right]
          have hj2 : 2 ≤ j := by
            rcases j with _ | _ | j'
            · simp at hkj; omega
            · simp at hkj; exact absurd hkj hkd
            · omega
          have hsum_j : (d - 1) * j + j = d * j := by
            calc (d - 1) * j + j = ((d - 1) + 1) * j := by ring
            _ = d * j := by rw [Nat.sub_add_cancel hd1]
          omega
        · simp

theorem Uc_coeff_pred (l : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    let t := (Polynomial.X : Polynomial ℝ)
    let Uc := PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n,
      let y := PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d
      if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
      else (1 + y) ^ (l d))
    Uc.coeff (n - 1) = (l n : ℝ) := by
  intro t Uc
  have hsh : Shifted (∏ d ∈ Finset.Icc 1 n,
      let y := PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d
      if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
      else (1 + y) ^ (l d))
      (fun k => ∑ d ∈ Finset.Icc 1 n, (l d : ℝ) * (if k = d then 1 else 0)) := by
    refine shifted_prod (Finset.Icc 1 n) _ _ fun d hd => ?_
    obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
    dsimp only
    split_ifs
    · exact shifted_pow (shifted_base_odd hd1 hdn) (l d)
    · exact shifted_pow (shifted_base_even hd1) (l d)
  have h2 := (hsh.2 n hn).2
  change Uc.coeff (n - 1) = ∑ d ∈ Finset.Icc 1 n, (l d : ℝ) * (if n = d then 1 else 0) at h2
  rw [h2, Finset.sum_eq_single n]
  · simp
  · intro d _ hdn
    simp [hdn.symm]
  · intro hmem
    exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem

private theorem geom_trunc_agree {R : Type*} [CommRing R] (y : PowerSeries R)
    {d n : ℕ} (hd : 1 ≤ d) (hy : ∀ k < d, PowerSeries.coeff k y = 0)
    (U : PowerSeries R) (hU : (1 - y) * U = 1) :
    ∀ k ≤ n, PowerSeries.coeff k (∑ j ∈ Finset.range (n + 1), y ^ j) =
      PowerSeries.coeff k U := by
  have hvan : ∀ m : ℕ, ∀ k < d * m, PowerSeries.coeff k (y ^ m) = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      simp at hk
    | succ m ih =>
      intro k hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
      by_cases h1 : p.1 < d * m
      · rw [ih p.1 h1, zero_mul]
      · have h2 : p.2 < d := by
          have : d * (m + 1) = d * m + d := Nat.mul_succ d m
          omega
        rw [hy p.2 h2, mul_zero]
  let S_n := ∑ j ∈ Finset.range (n + 1), y ^ j
  have hdiff : (S_n - U) = - (y ^ (n + 1) * U) := by
    calc
      S_n - U = S_n * ((1 - y) * U) - U := by rw [hU, mul_one]
      _ = (S_n * (1 - y)) * U - U := by rw [mul_assoc]
      _ = (1 - y ^ (n + 1)) * U - U := by
        have hgs : S_n * (1 - y) = 1 - y ^ (n + 1) := by
          have h := mul_neg_geom_sum y (n + 1)
          calc S_n * (1 - y) = - ((1 - y ^ (n + 1)) * (-1)) := by
                dsimp [S_n]; rw [← h]; ring
            _ = 1 - y ^ (n + 1) := by ring
        rw [hgs]
      _ = - (y ^ (n + 1) * U) := by ring
  intro k hk
  suffices hzero : PowerSeries.coeff k (S_n - U) = 0 by
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  rw [hdiff, map_neg, PowerSeries.coeff_mul, neg_eq_zero]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
  have hlt : p.1 < d * (n + 1) := by
    have : n + 1 ≤ d * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hd
    omega
  rw [hvan (n + 1) p.1 hlt, zero_mul]

private theorem agree_mul {R : Type*} [CommSemiring R] {f₁ g₁ f₂ g₂ : PowerSeries R} {n : ℕ}
    (h₁ : ∀ k ≤ n, PowerSeries.coeff k f₁ = PowerSeries.coeff k g₁)
    (h₂ : ∀ k ≤ n, PowerSeries.coeff k f₂ = PowerSeries.coeff k g₂) :
    ∀ k ≤ n, PowerSeries.coeff k (f₁ * f₂) = PowerSeries.coeff k (g₁ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

private theorem agree_pow {R : Type*} [CommSemiring R] {f g : PowerSeries R} {n : ℕ}
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) (r : ℕ) :
    ∀ k ≤ n, PowerSeries.coeff k (f ^ r) = PowerSeries.coeff k (g ^ r) := by
  induction r with
  | zero => intro _ _; simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact agree_mul ih h

private theorem agree_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    {f g : ι → PowerSeries R} {n : ℕ}
    (h : ∀ i ∈ s, ∀ k ≤ n, PowerSeries.coeff k (f i) = PowerSeries.coeff k (g i)) :
    ∀ k ≤ n, PowerSeries.coeff k (∏ i ∈ s, f i) = PowerSeries.coeff k (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => intro _ _; simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact agree_mul (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem one_sub_X_pow_mul_inv (c : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) *
      (1 - PowerSeries.C c * PowerSeries.X ^ d)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [map_sub, PowerSeries.constantCoeff_one, map_mul, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega : d ≠ 0), mul_zero, sub_zero]
  exact one_ne_zero

private theorem coeff_C_mul_X_pow_lt (c : ℝ) {d k : ℕ} (hk : k < d) :
    PowerSeries.coeff k (PowerSeries.C c * PowerSeries.X ^ d) = 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private def infFactorUc (l : ℕ → ℕ) (x : ℝ) (d : ℕ) : PowerSeries ℝ :=
  let y := PowerSeries.C (x ^ (d - 1)) * PowerSeries.X ^ d
  if d % 2 = 1 then (1 - y)⁻¹ ^ (l d) else (1 + y) ^ (l d)

private def infFactorA (l : ℕ → ℕ) (d : ℕ) : PowerSeries ℝ :=
  if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
  else (1 - PowerSeries.X ^ d)⁻¹ ^ (l d)

private theorem infFactorUc_high (l : ℕ → ℕ) (x : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff 0 (infFactorUc l x d) = 1 ∧
    ∀ k : ℕ, 0 < k → k < d → PowerSeries.coeff k (infFactorUc l x d) = 0 := by
  let y := PowerSeries.C (x ^ (d - 1)) * PowerSeries.X ^ d
  have h1 : ∀ k ≤ d - 1,
      PowerSeries.coeff k (∑ j ∈ Finset.range d, y ^ j) =
      PowerSeries.coeff k (1 - y)⁻¹ := by
    have hg := geom_trunc_agree (n := d - 1) y hd
      (fun k hk => coeff_C_mul_X_pow_lt _ hk) _
      (one_sub_X_pow_mul_inv (x ^ (d - 1)) hd)
    rwa [Nat.sub_add_cancel hd] at hg
  have hbase : ∀ F : PowerSeries ℝ,
      PowerSeries.coeff 0 F = 1 → (∀ k, 0 < k → k < d → PowerSeries.coeff k F = 0) →
      ∀ r : ℕ, PowerSeries.coeff 0 (F ^ r) = 1 ∧
        (∀ k, 0 < k → k < d → PowerSeries.coeff k (F ^ r) = 0) := by
    intro F hF0 hFk r
    induction r with
    | zero =>
      refine ⟨by simp, fun k hk0 _ => ?_⟩
      simp [PowerSeries.coeff_one, hk0.ne']
    | succ r ih =>
      refine ⟨?_, fun k hk0 hkd => ?_⟩
      · rw [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih.1, hF0, mul_one]
      · rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
        · have hp2 : 0 < p.2 := by omega
          rw [hFk p.2 hp2 (by omega), mul_zero]
        · rw [ih.2 p.1 hp1 (by omega), zero_mul]
  unfold infFactorUc
  dsimp only
  split_ifs
  · apply hbase
    · rw [← h1 0 (Nat.zero_le _), map_sum, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          coeff_C_mul_X_pow_lt _ hd, zero_pow hj0]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hd) hmem
    · intro k hk0 hkd
      rw [← h1 k (by omega), map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases j with _ | j'
      · simp [PowerSeries.coeff_one, hk0.ne']
      · rw [pow_succ', PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
        rw [coeff_C_mul_X_pow_lt _ (show p.1 < d by omega), zero_mul]
  · apply hbase
    · rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl, coeff_C_mul_X_pow_lt _ hd, add_zero]
    · intro k hk0 hkd
      rw [map_add, PowerSeries.coeff_one, ite_eq_right hk0.ne', zero_add,
        coeff_C_mul_X_pow_lt _ hkd]

private theorem infFactorA_high (l : ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff 0 (infFactorA l d) = 1 ∧
    ∀ k : ℕ, 0 < k → k < d → PowerSeries.coeff k (infFactorA l d) = 0 := by
  let y : PowerSeries ℝ := PowerSeries.C 1 * PowerSeries.X ^ d
  have hy_eq : y = PowerSeries.X ^ d := by simp [y]
  have h1 : ∀ k ≤ d - 1,
      PowerSeries.coeff k (∑ j ∈ Finset.range d, y ^ j) =
      PowerSeries.coeff k (1 - y)⁻¹ := by
    have hg := geom_trunc_agree (n := d - 1) y hd
      (fun k hk => coeff_C_mul_X_pow_lt _ hk) _
      (one_sub_X_pow_mul_inv 1 hd)
    rwa [Nat.sub_add_cancel hd] at hg
  have hbase : ∀ F : PowerSeries ℝ,
      PowerSeries.coeff 0 F = 1 → (∀ k, 0 < k → k < d → PowerSeries.coeff k F = 0) →
      ∀ r : ℕ, PowerSeries.coeff 0 (F ^ r) = 1 ∧
        (∀ k, 0 < k → k < d → PowerSeries.coeff k (F ^ r) = 0) := by
    intro F hF0 hFk r
    induction r with
    | zero =>
      refine ⟨by simp, fun k hk0 _ => ?_⟩
      simp [PowerSeries.coeff_one, hk0.ne']
    | succ r ih =>
      refine ⟨?_, fun k hk0 hkd => ?_⟩
      · rw [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih.1, hF0, mul_one]
      · rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
        · have hp2 : 0 < p.2 := by omega
          rw [hFk p.2 hp2 (by omega), mul_zero]
        · rw [ih.2 p.1 hp1 (by omega), zero_mul]
  unfold infFactorA
  split_ifs
  · apply hbase
    · rw [← hy_eq, map_add, PowerSeries.coeff_one, ite_eq_left rfl,
        coeff_C_mul_X_pow_lt _ hd, add_zero]
    · intro k hk0 hkd
      rw [← hy_eq, map_add, PowerSeries.coeff_one, ite_eq_right hk0.ne', zero_add,
        coeff_C_mul_X_pow_lt _ hkd]
  · rw [← hy_eq]
    apply hbase
    · rw [← h1 0 (Nat.zero_le _), map_sum, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          coeff_C_mul_X_pow_lt _ hd, zero_pow hj0]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hd) hmem
    · intro k hk0 hkd
      rw [← h1 k (by omega), map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases j with _ | j'
      · simp [PowerSeries.coeff_one, hk0.ne']
      · rw [pow_succ', PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
        rw [coeff_C_mul_X_pow_lt _ (show p.1 < d by omega), zero_mul]

private theorem prod_extend_agree (F : ℕ → PowerSeries ℝ)
    (hhigh : ∀ d, 1 ≤ d → PowerSeries.coeff 0 (F d) = 1 ∧
      ∀ k, 0 < k → k < d → PowerSeries.coeff k (F d) = 0)
    {n M : ℕ} (hnM : n ≤ M) :
    ∀ k ≤ n, PowerSeries.coeff k (∏ d ∈ Finset.Icc 1 n, F d) =
      PowerSeries.coeff k (∏ d ∈ Finset.Icc 1 M, F d) := by
  induction M with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    intro _ _; rfl
  | succ m ih =>
    by_cases hnm : n ≤ m
    · intro k hk
      rw [ih hnm k hk]
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.prod_insert hnot, mul_comm, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (k, 0)]
      · rw [(hhigh (m + 1) (by omega)).1, mul_one]
      · intro p hp hne
        have hp_eq : p.1 + p.2 = k := mem_antidiagonal.mp hp
        have hp2_pos : 0 < p.2 := by
          rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
          · exfalso; apply hne; ext <;> omega
          · exact hp2
        have hp2_lt : p.2 < m + 1 := by omega
        rw [(hhigh (m + 1) (by omega)).2 p.2 hp2_pos hp2_lt, mul_zero]
      · intro hmem
        exact absurd (mem_antidiagonal.mpr (Nat.add_zero k)) hmem
    · have heq : n = m + 1 := by omega
      subst heq
      intro _ _; rfl

private theorem eval_Uc_eq_coeff (l : ℕ → ℕ) (x : ℝ) {n M : ℕ} (hnM : n ≤ M) :
    Polynomial.eval x
      (PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n,
        let y := PowerSeries.C ((Polynomial.X : Polynomial ℝ) ^ (d - 1)) * PowerSeries.X ^ d
        if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
        else (1 + y) ^ (l d))) =
      PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 M, infFactorUc l x d) := by
  let t := (Polynomial.X : Polynomial ℝ)
  change (Polynomial.evalRingHom x)
      (PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n,
        let y := PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d
        if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
        else (1 + y) ^ (l d))) = _
  rw [← PowerSeries.coeff_map, map_prod]
  have h1 : PowerSeries.coeff n
      (∏ d ∈ Finset.Icc 1 n,
        PowerSeries.map (Polynomial.evalRingHom x)
          (let y := PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d
           if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
           else (1 + y) ^ (l d))) =
      PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, infFactorUc l x d) := by
    refine agree_prod (Finset.Icc 1 n) (fun d hd => ?_) n le_rfl
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    dsimp only [infFactorUc]
    have hy_map : PowerSeries.map (Polynomial.evalRingHom x)
        (PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d) =
        PowerSeries.C (x ^ (d - 1)) * PowerSeries.X ^ d := by
      simp [t]
    split_ifs
    · rw [map_pow, map_sum]
      refine agree_pow ?_ (l d)
      have hsum : (∑ j ∈ Finset.range (n + 1),
          PowerSeries.map (Polynomial.evalRingHom x)
            ((PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d) ^ j)) =
          ∑ j ∈ Finset.range (n + 1),
            (PowerSeries.C (x ^ (d - 1)) * PowerSeries.X ^ d) ^ j := by
        refine Finset.sum_congr rfl fun j _ => by rw [map_pow, hy_map]
      rw [hsum]
      exact geom_trunc_agree _ hd1 (fun k hk => coeff_C_mul_X_pow_lt _ hk) _
        (one_sub_X_pow_mul_inv (x ^ (d - 1)) hd1)
    · rw [map_pow, map_add, map_one, hy_map]
      intro _ _
      rfl
  rw [h1]
  exact prod_extend_agree (infFactorUc l x) (fun d hd => infFactorUc_high l x hd) hnM n le_rfl

private theorem coeff_A_eq_inf (a l : ℕ → ℕ)
    (hpbw : ∀ n, (a n : ℝ) = PowerSeries.coeff n
      (∏ d ∈ Finset.Icc 1 n,
        if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
        else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d)))
    {n M : ℕ} (hnM : n ≤ M) :
    (a n : ℝ) = PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 M, infFactorA l d) := by
  rw [hpbw n]
  have h1 : PowerSeries.coeff n
      (∏ d ∈ Finset.Icc 1 n,
        if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
        else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d)) =
      PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, infFactorA l d) := by
    refine agree_prod (Finset.Icc 1 n) (fun d hd => ?_) n le_rfl
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    dsimp only [infFactorA]
    split_ifs
    · intro _ _; rfl
    · refine agree_pow ?_ (l d)
      have hy1 : (PowerSeries.X : PowerSeries ℝ) ^ d =
          PowerSeries.C (1 : ℝ) * PowerSeries.X ^ d := by simp
      have hgeom := geom_trunc_agree (n := n)
        (PowerSeries.C (1 : ℝ) * PowerSeries.X ^ d) hd1
        (fun k hk => coeff_C_mul_X_pow_lt _ hk) _
        (one_sub_X_pow_mul_inv 1 hd1)
      simpa [← hy1] using hgeom
  rw [h1]
  exact prod_extend_agree (infFactorA l) (fun d hd => infFactorA_high l hd) hnM n le_rfl

private def evenExpand : PowerSeries ℝ →+* PowerSeries ℝ where
  toFun f := PowerSeries.mk (fun j => if j % 2 = 0 then PowerSeries.coeff (j / 2) f else 0)
  map_zero' := by
    ext j
    simp
  map_one' := by
    ext j
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hj : j = 0
    · subst hj; simp
    · split_ifs with h1 h2
      · exfalso; omega
      · rfl
      · rfl
  map_add' f g := by
    ext j
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> ring
  map_mul' f g := by
    ext j
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hj : j % 2 = 0
    · rw [ite_eq_left hj]
      let emb : ℕ × ℕ ↪ ℕ × ℕ :=
        ⟨fun p => (2 * p.1, 2 * p.2), fun p q h => by
          have := Prod.mk.inj h
          ext <;> omega⟩
      have hsub : (antidiagonal (j / 2)).map emb ⊆ antidiagonal j := by
        intro q hq
        simp only [Finset.mem_map, mem_antidiagonal] at hq
        rcases hq with ⟨⟨a, b⟩, hab, rfl⟩
        rw [mem_antidiagonal]
        change 2 * a + 2 * b = j
        omega
      have hzero : ∀ q ∈ antidiagonal j, q ∉ (antidiagonal (j / 2)).map emb →
          (if q.1 % 2 = 0 then PowerSeries.coeff (q.1 / 2) f else 0) *
          (if q.2 % 2 = 0 then PowerSeries.coeff (q.2 / 2) g else 0) = 0 := by
        intro q hq hnot
        have hq_eq : q.1 + q.2 = j := mem_antidiagonal.mp hq
        by_cases hq1 : q.1 % 2 = 0
        · have hq2 : q.2 % 2 = 0 := by omega
          exfalso
          apply hnot
          rw [Finset.mem_map]
          refine ⟨(q.1 / 2, q.2 / 2), ?_, ?_⟩
          · rw [mem_antidiagonal]
            omega
          · ext
            · change 2 * (q.1 / 2) = q.1; omega
            · change 2 * (q.2 / 2) = q.2; omega
        · rw [ite_eq_right hq1, zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hemb1 : (emb p).1 = 2 * p.1 := rfl
      have hemb2 : (emb p).2 = 2 * p.2 := rfl
      rw [hemb1, hemb2]
      have h1 : (2 * p.1) % 2 = 0 := by omega
      have h2 : (2 * p.2) % 2 = 0 := by omega
      have hd1 : (2 * p.1) / 2 = p.1 := by omega
      have hd2 : (2 * p.2) / 2 = p.2 := by omega
      rw [ite_eq_left h1, ite_eq_left h2, hd1, hd2]
    · rw [ite_eq_right hj]
      symm
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_eq : q.1 + q.2 = j := mem_antidiagonal.mp hq
      by_cases hq1 : q.1 % 2 = 0
      · have hq2 : q.2 % 2 ≠ 0 := by omega
        rw [ite_eq_right hq2, mul_zero]
      · rw [ite_eq_right hq1, zero_mul]

private theorem evenExpand_X :
    evenExpand PowerSeries.X = PowerSeries.X ^ 2 := by
  ext j
  simp only [evenExpand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hj : j = 2
  · subst hj; simp
  · split_ifs with h1 h2
    · exfalso; omega
    · rfl
    · rfl

private theorem coeff_evenExpand (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (evenExpand f) =
      if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  simp [evenExpand]

theorem series_identities {h a l : ℕ → ℕ}
    (hh : h = ACG.numH ACG.Std)
    (ha : a = ACG.numN ACG.Std Finset.univ)
    (hpbw : ∀ n, (a n : ℝ) = PowerSeries.coeff n
      (∏ d ∈ Finset.Icc 1 n,
        if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
        else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d))) :
    let t := (Polynomial.X : Polynomial ℝ)
    let Uc := fun n : ℕ =>
      PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n,
        let y := PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d
        if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
        else (1 + y) ^ (l d))
    let H := PowerSeries.mk (fun j : ℕ => (h j : ℝ))
    let J := PowerSeries.mk (fun j : ℕ => (-1 : ℝ) ^ j * (h j : ℝ))
    let S := PowerSeries.mk (fun j : ℕ => if j % 2 = 0 then (h (j / 2) : ℝ) else 0)
    let G := fun x : ℝ => PowerSeries.mk (fun n : ℕ => Polynomial.eval x (Uc n))
    (PowerSeries.mk (fun n : ℕ => (a n : ℝ))) * J = 1 ∧
    G (-1) = H ∧ G 1 * J = S ∧
    (∀ n : ℕ, (a n : ℝ) ≤ Polynomial.eval 1 (Uc n)) := by
  intro t Uc H J S G
  let A := PowerSeries.mk (fun n : ℕ => (a n : ℝ))
  have hh0 : h 0 = 1 := by
    rw [hh, ACG.numH]
    refine Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun u v => Subtype.ext ?_⟩, ⟨⟨[], rfl, List.isChain_nil⟩⟩⟩
    exact (List.length_eq_zero_iff.mp u.2.1).trans (List.length_eq_zero_iff.mp v.2.1).symm
  have hJ_unit : PowerSeries.constantCoeff J ≠ 0 := by
    simp [J, hh0]
  have hA_eq_inv : A = J⁻¹ := by
    ext n
    dsimp only [A]
    rw [PowerSeries.coeff_mk]
    have hhilb : J⁻¹ = ACG.hilbert h := rfl
    rw [hhilb, hh, ha, ACG.hilbert_numN ACG.Std n]
  have hAJ : A * J = 1 := by
    rw [hA_eq_inv]
    exact PowerSeries.inv_mul_cancel J hJ_unit
  let negPS : PowerSeries ℝ →+* PowerSeries ℝ := PowerSeries.rescale (-1 : ℝ)
  have hneg_X : negPS PowerSeries.X = -PowerSeries.X := by
    ext k
    simp only [negPS, PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]
    split_ifs with hk
    · subst hk; norm_num
    · norm_num
  have hneg_J : negPS J = H := by
    ext j
    simp only [negPS, PowerSeries.coeff_rescale, J, H, PowerSeries.coeff_mk]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hneg_H : negPS H = J := by
    ext j
    simp [negPS, PowerSeries.coeff_rescale, J, H]
  have hnegA_H : negPS A * H = 1 := by
    rw [← hneg_J, ← map_mul, hAJ, map_one]
  have hfactor_cancel : ∀ d : ℕ, 1 ≤ d →
      negPS (infFactorA l d) * infFactorUc l (-1) d = 1 := by
    intro d hd1
    unfold infFactorA infFactorUc
    dsimp only
    let Xd : PowerSeries ℝ := (PowerSeries.X : PowerSeries ℝ) ^ d
    have hy_neg1 : PowerSeries.C ((-1 : ℝ) ^ (d - 1)) * PowerSeries.X ^ d =
        if d % 2 = 1 then Xd else -Xd := by
      split_ifs with hodd
      · have heven : Even (d - 1) := Nat.even_iff.mpr (by omega)
        rw [heven.neg_one_pow, map_one, one_mul]
      · have hodd' : Odd (d - 1) := Nat.odd_iff.mpr (by omega)
        rw [hodd'.neg_one_pow]
        simp [Xd]
    have hneg_Xd : negPS ((PowerSeries.X : PowerSeries ℝ) ^ d) =
        if d % 2 = 1 then -Xd else Xd := by
      rw [map_pow, hneg_X]
      split_ifs with hodd
      · have ho : Odd d := Nat.odd_iff.mpr hodd
        rw [ho.neg_pow]
      · have he : Even d := Nat.even_iff.mpr (by omega)
        rw [he.neg_pow]
    have hinv_cancel : (1 - Xd) * (1 - Xd)⁻¹ = 1 := by
      simpa [Xd] using one_sub_X_pow_mul_inv 1 hd1
    split_ifs with hodd
    · rw [map_pow, map_add, map_one, hneg_Xd, ite_eq_left hodd, hy_neg1, ite_eq_left hodd,
        ← sub_eq_add_neg, ← mul_pow, hinv_cancel, one_pow]
    · have hinv_map : negPS ((1 - Xd)⁻¹) = (1 - Xd)⁻¹ := by
        have hmul : (1 - Xd) * negPS ((1 - Xd)⁻¹) = 1 := by
          have heq : 1 - Xd = negPS (1 - Xd) := by
            rw [map_sub, map_one, hneg_Xd, ite_eq_right hodd]
          calc
            (1 - Xd) * negPS ((1 - Xd)⁻¹)
              = negPS (1 - Xd) * negPS ((1 - Xd)⁻¹) := by rw [← heq]
            _ = negPS ((1 - Xd) * (1 - Xd)⁻¹) := (map_mul negPS _ _).symm
            _ = 1 := by rw [hinv_cancel, map_one]
        calc
          negPS ((1 - Xd)⁻¹)
            = (1 - Xd)⁻¹ * ((1 - Xd) * negPS ((1 - Xd)⁻¹)) := by
              rw [← mul_assoc, mul_comm (1 - Xd)⁻¹, hinv_cancel, one_mul]
          _ = (1 - Xd)⁻¹ := by rw [hmul, mul_one]
      change negPS ((1 - Xd)⁻¹ ^ l d) *
          (1 + PowerSeries.C ((-1 : ℝ) ^ (d - 1)) * PowerSeries.X ^ d) ^ l d = 1
      rw [map_pow, hinv_map, hy_neg1, ite_eq_right hodd, ← sub_eq_add_neg, ← mul_pow,
        mul_comm ((1 - Xd)⁻¹), hinv_cancel, one_pow]
  have hnegA_G : negPS A * G (-1) = 1 := by
    ext n
    have hA_trunc : ∀ k ≤ n, PowerSeries.coeff k (negPS A) =
        PowerSeries.coeff k (negPS (∏ d ∈ Finset.Icc 1 n, infFactorA l d)) := by
      intro k hk
      simp only [negPS, PowerSeries.coeff_rescale, A, PowerSeries.coeff_mk]
      rw [coeff_A_eq_inf a l hpbw hk]
    have hG_trunc : ∀ k ≤ n, PowerSeries.coeff k (G (-1)) =
        PowerSeries.coeff k (∏ d ∈ Finset.Icc 1 n, infFactorUc l (-1) d) := by
      intro k hk
      dsimp only [G]
      rw [PowerSeries.coeff_mk]
      exact eval_Uc_eq_coeff l (-1) hk
    rw [agree_mul hA_trunc hG_trunc n le_rfl, map_prod, ← Finset.prod_mul_distrib]
    have hprod1 : (∏ d ∈ Finset.Icc 1 n,
        negPS (infFactorA l d) * infFactorUc l (-1) d) = 1 := by
      refine Finset.prod_eq_one fun d hd => ?_
      exact hfactor_cancel d (Finset.mem_Icc.mp hd).1
    rw [hprod1]
  have hG_eq_H : G (-1) = H := by
    calc
      G (-1) = G (-1) * (negPS A * H) := by rw [hnegA_H, mul_one]
      _ = (negPS A * G (-1)) * H := by ring
      _ = H := by rw [hnegA_G, one_mul]
  have hG1_J : G 1 * J = S := by
    have hS_eq : S = evenExpand (G (-1)) := by
      rw [hG_eq_H]
      ext j
      simp [S, evenExpand, H]
    rw [hS_eq, ← hneg_H, ← hG_eq_H]
    ext n
    have h1 : ∀ k ≤ n, PowerSeries.coeff k (G 1) =
        PowerSeries.coeff k (∏ d ∈ Finset.Icc 1 n, infFactorUc l 1 d) := by
      intro k hk
      dsimp only [G]
      rw [PowerSeries.coeff_mk]
      exact eval_Uc_eq_coeff l 1 hk
    have h2 : ∀ k ≤ n, PowerSeries.coeff k (negPS (G (-1))) =
        PowerSeries.coeff k (negPS (∏ d ∈ Finset.Icc 1 n, infFactorUc l (-1) d)) := by
      intro k hk
      simp only [negPS, PowerSeries.coeff_rescale]
      congr 1
      dsimp only [G]
      rw [PowerSeries.coeff_mk]
      exact eval_Uc_eq_coeff l (-1) hk
    rw [agree_mul h1 h2 n le_rfl, map_prod, ← Finset.prod_mul_distrib]
    have hpair : ∀ d : ℕ, 1 ≤ d →
        infFactorUc l 1 d * negPS (infFactorUc l (-1) d) =
        evenExpand (infFactorUc l (-1) d) := by
      intro d hd1
      unfold infFactorUc
      dsimp only
      let Xd : PowerSeries ℝ := (PowerSeries.X : PowerSeries ℝ) ^ d
      let X2d : PowerSeries ℝ := (PowerSeries.X : PowerSeries ℝ) ^ (2 * d)
      have hy1 : PowerSeries.C ((1 : ℝ) ^ (d - 1)) * PowerSeries.X ^ d = Xd := by
        simp [Xd]
      have hy_neg1 : PowerSeries.C ((-1 : ℝ) ^ (d - 1)) * PowerSeries.X ^ d =
          if d % 2 = 1 then Xd else -Xd := by
        split_ifs with hodd
        · have he : Even (d - 1) := Nat.even_iff.mpr (by omega)
          rw [he.neg_one_pow, map_one, one_mul]
        · have ho : Odd (d - 1) := Nat.odd_iff.mpr (by omega)
          rw [ho.neg_one_pow]
          simp [Xd]
      have hneg_Xd : negPS Xd = if d % 2 = 1 then -Xd else Xd := by
        dsimp [Xd]
        rw [map_pow, hneg_X]
        split_ifs with hodd
        · have ho : Odd d := Nat.odd_iff.mpr hodd
          rw [ho.neg_pow]
        · have he : Even d := Nat.even_iff.mpr (by omega)
          rw [he.neg_pow]
      have hev_Xd : evenExpand Xd = X2d := by
        dsimp [Xd, X2d]
        rw [map_pow, evenExpand_X, ← pow_mul]
      have hX2d_sq : X2d = Xd * Xd := by
        dsimp [Xd, X2d]
        rw [← pow_add, Nat.two_mul]
      split_ifs with hodd
      · rw [hy1, hy_neg1, ite_eq_left hodd, map_pow, map_pow, ← mul_pow]
        congr 1
        have hc1 : (1 - Xd) * (1 - Xd)⁻¹ = 1 := by
          simpa [Xd] using one_sub_X_pow_mul_inv 1 hd1
        have hc_neg : (1 + Xd) * negPS ((1 - Xd)⁻¹) = 1 := by
          have heq : 1 + Xd = negPS (1 - Xd) := by
            rw [map_sub, map_one, hneg_Xd, ite_eq_left hodd, sub_neg_eq_add]
          rw [heq, ← map_mul, hc1, map_one]
        have hc_ev : (1 - X2d) * evenExpand ((1 - Xd)⁻¹) = 1 := by
          have heq : 1 - X2d = evenExpand (1 - Xd) := by
            rw [map_sub, map_one, hev_Xd]
          rw [heq, ← map_mul, hc1, map_one]
        have hdiff_sq : (1 - Xd) * (1 + Xd) = 1 - X2d := by
          rw [hX2d_sq]
          ring
        have hprod_one : (1 - X2d) * ((1 - Xd)⁻¹ * negPS ((1 - Xd)⁻¹)) = 1 := by
          calc
            (1 - X2d) * ((1 - Xd)⁻¹ * negPS ((1 - Xd)⁻¹))
              = ((1 - Xd) * (1 - Xd)⁻¹) * ((1 + Xd) * negPS ((1 - Xd)⁻¹)) := by
                rw [← hdiff_sq]; ring
            _ = 1 := by rw [hc1, hc_neg, mul_one]
        calc
          (1 - Xd)⁻¹ * negPS ((1 - Xd)⁻¹)
            = evenExpand ((1 - Xd)⁻¹) * ((1 - X2d) * ((1 - Xd)⁻¹ * negPS ((1 - Xd)⁻¹))) := by
              rw [← mul_assoc, mul_comm (evenExpand _), hc_ev, one_mul]
          _ = evenExpand ((1 - Xd)⁻¹) := by
              rw [hprod_one, mul_one]
      · rw [hy1, hy_neg1, ite_eq_right hodd, map_pow, map_pow, ← mul_pow,
          map_add, map_one, map_neg, hneg_Xd, ite_eq_right hodd,
          map_add, map_one, map_neg, hev_Xd]
        congr 1
        rw [hX2d_sq]
        ring
    have hprod_ev : (∏ d ∈ Finset.Icc 1 n,
        infFactorUc l 1 d * negPS (infFactorUc l (-1) d)) =
        evenExpand (∏ d ∈ Finset.Icc 1 n, infFactorUc l (-1) d) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun d hd => hpair d (Finset.mem_Icc.mp hd).1
    rw [hprod_ev, coeff_evenExpand, coeff_evenExpand]
    by_cases hn2 : n % 2 = 0
    · rw [ite_eq_left hn2, ite_eq_left hn2]
      dsimp only [G]
      rw [PowerSeries.coeff_mk]
      exact (eval_Uc_eq_coeff l (-1) (Nat.div_le_self n 2)).symm
    · rw [ite_eq_right hn2, ite_eq_right hn2]
  have ha_le_G1 : ∀ n : ℕ, (a n : ℝ) ≤ Polynomial.eval 1 (Uc n) := by
    have hmul_le : ∀ (P Q : PowerSeries ℝ) (m : ℕ),
        PowerSeries.coeff 0 P = 1 →
        (∀ k, 0 ≤ PowerSeries.coeff k P) →
        (∀ k, 0 ≤ PowerSeries.coeff k Q) →
        PowerSeries.coeff m Q ≤ PowerSeries.coeff m (P * Q) := by
      intro P Q m hP0 hP hQ
      rw [PowerSeries.coeff_mul]
      have h0m : (0, m) ∈ antidiagonal m := mem_antidiagonal.mpr (Nat.zero_add m)
      calc
        PowerSeries.coeff m Q = PowerSeries.coeff 0 P * PowerSeries.coeff m Q := by
          rw [hP0, one_mul]
        _ ≤ ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q :=
          Finset.single_le_sum (fun p _ => mul_nonneg (hP p.1) (hQ p.2)) h0m
    intro n
    have hG1_eq : G 1 = S * A := by
      calc
        G 1 = G 1 * (J * A) := by rw [mul_comm J A, hAJ, mul_one]
        _ = (G 1 * J) * A := by ring
        _ = S * A := by rw [hG1_J]
    have hcoeff_G1 : Polynomial.eval 1 (Uc n) = PowerSeries.coeff n (G 1) := by
      dsimp only [G]
      rw [PowerSeries.coeff_mk]
    have hcoeff_A : (a n : ℝ) = PowerSeries.coeff n A := by
      dsimp only [A]
      rw [PowerSeries.coeff_mk]
    rw [hcoeff_G1, hG1_eq, hcoeff_A]
    refine hmul_le S A n (by simp [S, hh0]) (fun k => ?_) (fun k => ?_)
    · simp only [S, PowerSeries.coeff_mk]
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · simp only [A, PowerSeries.coeff_mk]
      exact Nat.cast_nonneg _
  exact ⟨hAJ, hG_eq_H, hG1_J, ha_le_G1⟩

end Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts
