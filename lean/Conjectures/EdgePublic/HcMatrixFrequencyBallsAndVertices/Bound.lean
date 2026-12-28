import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq

variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}

private theorem minors (Z : Matrix (Fin a) (Fin a) F) (k : ℕ) (hk : k ≤ a) :
    Z.charpoly.coeff k =
      (-1) ^ (a-k) * ∑ s ∈ univ.powersetCard (a-k),
        (Z.submatrix (Subtype.val : s → Fin a) (Subtype.val : s → Fin a)).det := by
  simpa only [Fintype.card_fin, Nat.sub_sub_self hk] using
    Z.charpoly_coeff_eq_sum_minors (a-k) (by simp)

private theorem scaled (Z : Matrix (Fin a) (Fin a) F) (c : F) (k : ℕ) (hk : k ≤ a) :
    (c • Z).charpoly.coeff k = c ^ (a-k) * Z.charpoly.coeff k := by
  rw [minors _ k hk, minors _ k hk, mul_left_comm, Finset.mul_sum (a := c ^ (a-k))]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  change (c • Z.submatrix _ _).det = _
  rw [Matrix.det_smul, Fintype.card_coe, (mem_powersetCard.mp hs).2]

private theorem coeff_cont (k : ℕ) (hk : k ≤ a) :
    Continuous (fun Z : Matrix (Fin a) (Fin a) F => Z.charpoly.coeff k) := by
  simp_rw [minors _ k hk]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro s _
  exact (continuous_id.matrix_submatrix (Subtype.val : s → Fin a)
    (Subtype.val : s → Fin a)).matrix_det

private theorem coeff_bdd (K : Set (Matrix (Fin a) (Fin a) F)) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ Z ∈ K, ∀ k ≤ a, ‖Z.charpoly.coeff k‖ ≤ C := by
  have h (k : Fin (a+1)) := hK.exists_bound_of_continuousOn
    (coeff_cont (F := F) k.val (Nat.le_of_lt_succ k.isLt)).continuousOn
  choose C hC using h
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun Z hZ k hk => ?_⟩
  let i : Fin (a+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  exact (hC i Z hZ).trans (hD (Set.mem_range_self i))

private theorem scaled_small (π : F) (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1) (C : ℝ) :
    ∃ m : ℕ, ∀ Z : Matrix (Fin a) (Fin a) F, (∀ k ≤ a, ‖Z.charpoly.coeff k‖ ≤ C) →
      ∀ k < a, ‖(π ^ m • Z).charpoly.coeff k‖ ≤ 1 := by
  have h : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr h) hp'
  refine ⟨m, fun Z hZ k hk => ?_⟩
  rw [scaled Z _ k hk.le, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ ‖π‖ ^ m * max C 1 := mul_le_mul
      (pow_le_of_le_one (pow_nonneg hp.le _) (pow_le_one₀ hp.le hp'.le) (by omega))
      ((hZ k hk.le).trans (le_max_left _ _)) (norm_nonneg _) (pow_nonneg hp.le _)
    _ ≤ 1 := by
      rw [← le_div_iff₀ h, one_div]
      exact hm.le

theorem bound : ∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] (O : Subring F) (π : F),
 (∀ x, x∈O ↔ ‖x‖≤1) → 0<‖π‖ → ‖π‖<1 →
 (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 ∀ a : ℕ, 0<a →
 let M := Matrix (Fin a) (Fin a) F
 let lat := fun B:Mˣ => Submodule.span O
   {v : Fin a → F | ∃ i, v=fun j => (B:M) j i}
 (∀ (Z : M) (m : ℕ) (B : Mˣ),
   (∀ k<a, ((π^m • Z).charpoly.coeff k)∈O) →
   let T := π^m • Z
   let L := ⨆ i : Fin a,
     Submodule.map ((Matrix.mulVecLin (T^i.val)).restrictScalars O) (lat B)
   (∀ v∈L, T.mulVec v∈L) ∧ ∃ A:Mˣ, L=lat A) →
 ( ∀ (B:Mˣ) (y:Fin a → ℤ) (m:ℕ),
 let L := Submodule.span O {v : Fin a → F | ∃ i,
   v=fun j => π^(-y i)*(B:M) j i}
 ∀ Z:M,
 ((∀ v∈L, (π^m • Z).mulVec v∈L) ↔
 ∀ i j, ‖((↑B⁻¹:M)*Z*(B:M)) i j‖*‖π‖^(y i-y j)≤‖π‖^(-(m:ℤ)))) →
  (∀ S : Set M,
   (∃ C:ℝ, ∀ Z∈S, ∀ k≤a, ‖Z.charpoly.coeff k‖≤C) ↔
   ∃ K:Set M, IsCompact K ∧ ∀ Z∈S, ∃ A:Mˣ, (↑A⁻¹:M)*Z*(A:M)∈K) ∧
 (∀ (C : ℝ), ∃ m:ℕ, ∀ Z:M,
   (∀ k≤a, ‖Z.charpoly.coeff k‖≤C) →
   ∃ A:Mˣ, ∀ i j, ‖((↑A⁻¹:M)*Z*(A:M)) i j‖≤‖π‖^(-(m:ℤ))) := by
  intro F _ _ _ O π hO hp hp' _ a _ M lat stability weighted
  have hbound (C : ℝ) : ∃ m : ℕ, ∀ Z : M, (∀ k ≤ a, ‖Z.charpoly.coeff k‖ ≤ C) →
      ∃ A : Mˣ, ∀ i j, ‖((↑A⁻¹ : M) * Z * (A : M)) i j‖ ≤ ‖π‖ ^ (-(m : ℤ)) := by
    obtain ⟨m, hm⟩ := scaled_small (a := a) π hp hp' C
    refine ⟨m, fun Z hZ => ?_⟩
    obtain ⟨hstable, A, hA⟩ :=
      stability Z m 1 (fun k hk => (hO _).mpr (hm Z hZ k hk))
    rw [hA] at hstable
    have hw := weighted A (fun _ => 0) m Z
    simp only [neg_zero, zpow_zero, one_mul, sub_zero, mul_one] at hw
    exact ⟨A, hw.mp hstable⟩
  refine ⟨?_, hbound⟩
  intro S
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨m, hm⟩ := hbound C
    let ball := Metric.closedBall (0 : F) (‖π‖ ^ (-(m : ℤ)))
    let row := Set.univ.pi (fun _ : Fin a => ball)
    let K : Set M := Set.univ.pi (fun _ : Fin a => row)
    have hb : IsCompact ball := isCompact_closedBall _ _
    have hr : IsCompact row := isCompact_univ_pi (fun _ => hb)
    have hK : IsCompact K := isCompact_univ_pi (fun _ => hr)
    refine ⟨K, hK, fun Z hZ => ?_⟩
    obtain ⟨A, hA⟩ := hm Z (hC Z hZ)
    exact ⟨A, fun i _ j _ => mem_closedBall_zero_iff.mpr (hA i j)⟩
  · rintro ⟨K, hK, hS⟩
    obtain ⟨C, hC⟩ := coeff_bdd K hK
    refine ⟨C, fun Z hZ k hk => ?_⟩
    obtain ⟨A, hA⟩ := hS Z hZ
    have heq : ((↑A⁻¹ : M) * Z * (A : M)).charpoly = Z.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    rw [← heq]
    exact hC _ hA k hk

end MFreq
