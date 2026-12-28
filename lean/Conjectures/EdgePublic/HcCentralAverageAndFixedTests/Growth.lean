import Mathlib

noncomputable section
open Finset
open scoped Classical
open MeasureTheory
namespace Avg

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]

private theorem probes {I : Type} (P : I → R →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ i, P i x = 0) → x = 0) :
    ∃ D : Finset I, ∀ x, (∀ i ∈ D, P i x = 0) → x = 0 := by
  let K (D : Finset I) : Submodule ℂ R := ⨅ i ∈ D, LinearMap.ker (P i)
  have mem (D : Finset I) (x : R) : x ∈ K D ↔ ∀ i ∈ D, P i x = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := (show WellFounded ((· < ·) : Submodule ℂ R → _ → Prop) from inferInstanceAs (IsArtinian ℂ R)).has_min
    (Set.range K) (Set.range_nonempty K)
  refine ⟨D, fun x hx => h x fun i => ?_⟩
  have le : K (insert i D) ≤ K D := by
    intro y hy
    exact (mem D y).mpr fun k hk => (mem _ y).mp hy k (mem_insert_of_mem hk)
  have eq := le.eq_of_not_lt (hm _ (Set.mem_range_self (f := K) (insert i D)))
  exact (mem (insert i D) x).mp (eq.symm ▸ (mem D x).mpr hx) i (mem_insert_self _ _)

omit [FiniteDimensional ℂ R] in
private theorem pointwise (S : R →ₗ[ℂ] R) (L : R →ₗ[ℂ] ℂ)
    {J : Type} [Fintype J] (e : J → R) (σ : Equiv.Perm J) (a : J → ℂ)
    {r : ℝ} (hr : 1 ≤ r) (d : ℕ)
    (hs : LinearMap.range (S^d) ≤ Submodule.span ℂ (Set.range e))
    (he : ∀ i, S (e i) = a i • e (σ i) ∧ ‖a i‖ ≤ r) (x : R) :
    ∃ C : ℝ, ∀ j : ℕ, ‖L ((S^j) x)‖ ≤ r^j * C := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let M := ∑ i, ‖L (e i)‖
  have b (j : ℕ) (i : J) : ‖L ((S^j) (e i))‖ ≤ r^j * M := by
    induction j generalizing i with
    | zero =>
      rw [pow_zero, one_apply_eq_self, pow_zero, one_mul]
      exact single_le_sum (f := fun i => ‖L (e i)‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    | succ j ih =>
      rw [pow_succ, mul_apply_eq_comp, (he i).1, map_smul, map_smul, norm_smul,
        pow_succ', mul_assoc]
      exact mul_le_mul (he i).2 (ih _) (norm_nonneg _) hr0.le
  have aux (y : R) (hy : y ∈ Submodule.span ℂ (Set.range e)) :
      ∃ C : ℝ, ∀ j : ℕ, ‖L ((S^j) y)‖ ≤ r^j * C := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨M, fun j => b j i⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ iy iz =>
      obtain ⟨A, hA⟩ := iy
      obtain ⟨B, hB⟩ := iz
      refine ⟨A+B, fun j => ?_⟩
      rw [map_add, map_add, mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hA j) (hB j))
    | smul c y _ iy =>
      obtain ⟨A, hA⟩ := iy
      refine ⟨‖c‖ * A, fun j => ?_⟩
      rw [map_smul, map_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA j) (norm_nonneg _)
  obtain ⟨A, hA⟩ := aux _ (hs (LinearMap.mem_range_self (S^d) x))
  let B := ∑ j ∈ range d, ‖L ((S^j) x)‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max A B, fun j => ?_⟩
  have hC := hB.trans (le_max_right A B)
  rcases lt_or_ge j d with hj | hj
  · exact (single_le_sum (f := fun j => ‖L ((S^j) x)‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr hj)).trans
      ((le_max_right A B).trans (le_mul_of_one_le_left hC (one_le_pow₀ hr)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, pow_add, mul_apply_eq_comp]
    exact (hA k).trans ((mul_le_mul_of_nonneg_left (le_max_left A B) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (Nat.le_add_right k d)) hC))

end

theorem growth : ∀ (q : ℝ) (N : ℕ), 1 < q →
      ∀ (R : Type) [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]
        (S : R →ₗ[ℂ] R) (L : R →ₗ[ℂ] ℂ) (v : ℤ → R)
        (I : Type) (P : I → R →ₗ[ℂ] ℂ)
        (J : Type) [Fintype J] (e : J → R) (σ : Equiv.Perm J) (a : J → ℂ) (d : ℕ),
      (∀ x, (∀ i, P i x=0) → x=0) →
      LinearMap.range (S^d) ≤ Submodule.span ℂ (Set.range e) →
      (∀ i, S (e i)=a i • e (σ i) ∧ ‖a i‖ ≤ q^N) →
      ∃ (D : Finset I) (C : ℝ), 0 < C ∧
        (∀ x, (∀ i ∈ D, P i x=0) → x=0) ∧
        ∀ l j, ‖L ((S^j) (v l))‖ ≤ C*q^(N*j)*∑ i ∈ D, ‖P i (v l)‖ := by

  intro q N hq R _ _ _ S L v I P J _ e σ a d hp hs he
  obtain ⟨D, hD⟩ := probes P hp
  let F : R →ₗ[ℂ] (↥D → ℂ) := LinearMap.pi fun i : ↥D => P i.val
  have ker : F.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx =>
    hD x fun i hi => congrFun hx ⟨i, hi⟩
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective ker
  let r := q^N
  have hr : 1 ≤ r := one_le_pow₀ hq.le
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let T (j : ℕ) : (↥D → ℂ) →L[ℂ] ℂ :=
    ((↑(r^j) : ℂ)⁻¹) • (L.comp ((S^j).comp G)).toContinuousLinearMap
  have eval (j : ℕ) (y : ↥D → ℂ) :
      ‖T j y‖ = (r^j)⁻¹ * ‖L ((S^j) (G y))‖ := by
    change ‖(↑(r^j) : ℂ)⁻¹ • L ((S^j) (G y))‖ = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 j)]
  have bound (y : ↥D → ℂ) : ∃ C, ∀ j, ‖T j y‖ ≤ C := by
    obtain ⟨C, hC⟩ := pointwise S L e σ a hr d hs he (G y)
    refine ⟨C, fun j => ?_⟩
    rw [eval, inv_mul_le_iff₀ (pow_pos hr0 j)]
    exact hC j
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) bound
  have hpC : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨D, max C 1, hpC, hD, fun l j => ?_⟩
  have hv : G (F (v l)) = v l := LinearMap.congr_fun hG (v l)
  have hF : ‖F (v l)‖ ≤ ∑ i ∈ D, ‖P i (v l)‖ := by
    apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).mpr
    intro i
    exact single_le_sum (f := fun i => ‖P i (v l)‖) (fun _ _ => norm_nonneg _) i.property
  have h := ((T j).le_opNorm (F (v l))).trans
    (mul_le_mul ((hC j).trans (le_max_left _ 1)) hF (norm_nonneg _) hpC.le)
  rw [eval, hv, inv_mul_le_iff₀ (pow_pos hr0 j)] at h
  rw [pow_mul, mul_comm (max C 1), mul_assoc]
  exact h

end Avg
