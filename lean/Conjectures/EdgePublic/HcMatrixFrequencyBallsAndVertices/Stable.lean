import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq

private theorem topPower {F : Type*} [Field F] {a : ℕ} (O : Subring F)
    (T : Matrix (Fin a) (Fin a) F) (hT : ∀ i < a, T.charpoly.coeff i ∈ O)
    (L : Submodule O (Fin a → F)) (x : Fin a → F)
    (hx : ∀ i < a, (T ^ i).mulVec x ∈ L) : (T ^ a).mulVec x ∈ L := by
  have hd : T.charpoly.natDegree = a := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc := T.charpoly_monic.coeff_natDegree
  rw [hd] at hc
  have h := T.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, hd, sum_range_succ, hc, one_smul] at h
  rw [eq_neg_of_add_eq_zero_right h, Matrix.neg_mulVec, Matrix.sum_mulVec]
  apply L.neg_mem
  apply L.sum_mem
  intro i hi
  rw [Matrix.smul_mulVec]
  exact L.smul_mem (⟨_, hT i (mem_range.mp hi)⟩ : O) (hx i (mem_range.mp hi))

private theorem maxBasis {F : Type*} [NontriviallyNormedField F] {a : ℕ}
    (O : Subring F) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1)
    {ι : Type} [Fintype ι] (v : ι → Fin a → F)
    (f : Fin a → ι) (hf : IsUnit (Matrix.of fun i j => v (f j) i)) :
    ∃ A : (Matrix (Fin a) (Fin a) F)ˣ, Submodule.span O (Set.range v) =
      Submodule.span O {x : Fin a → F | ∃ j, x = fun i => A.val i j} := by
  let mat := fun g : Fin a → ι => Matrix.of fun i j => v (g j) i
  obtain ⟨g, _, hg⟩ := univ.exists_max_image (fun g => ‖(mat g).det‖) ⟨f, mem_univ _⟩
  have hpos : 0 < ‖(mat g).det‖ := lt_of_lt_of_le
    (norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det (mat f)).mp hf).ne_zero) (hg f (mem_univ _))
  have hn := norm_pos_iff.mp hpos
  have hu := (Matrix.isUnit_iff_isUnit_det (mat g)).mpr (isUnit_iff_ne_zero.mpr hn)
  refine ⟨hu.unit, le_antisymm ?_ ?_⟩
  · let P := Submodule.span O {x : Fin a → F | ∃ j, x = fun i => mat g i j}
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change v b ∈ P
    let w := (mat g).det⁻¹ • (mat g).cramer (v b)
    have hw : ∀ j, w j ∈ O := by
      intro j
      have he : (mat g).updateCol j (v b) = mat (Function.update g j b) := by
        ext i k
        rw [Matrix.updateCol_apply]
        by_cases h : k = j <;> simp [mat, h]
      apply (hO _).mpr
      dsimp only [w, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.cramer_apply, he, mul_comm, ← div_eq_mul_inv, norm_div, div_le_one hpos]
      exact hg _ (mem_univ _)
    have he : (∑ j, w j • (fun i => mat g i j)) = v b := by
      calc
        _ = (mat g).mulVec w := by
          rw [Matrix.mulVec_eq_sum]
          apply sum_congr rfl
          intro j _
          funext i
          exact mul_comm (w j) (mat g i j)
        _ = v b := by
          dsimp only [w]
          rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hn]
    rw [← he]
    apply P.sum_mem
    intro j _
    exact P.smul_mem (⟨_, hw j⟩ : O) (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (f := v) (g j))

theorem stable : ∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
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
   (∀ v∈L, T.mulVec v∈L) ∧ ∃ A:Mˣ, L=lat A) := by
  intro F _ _ _ O π hO _ _ _ a ha M lat Z m B hT T L
  have mem : ∀ i < a, ∀ x ∈ lat B, (T ^ i).mulVec x ∈ L := by
    intro i hi x hx
    exact Submodule.mem_iSup_of_mem (⟨i, hi⟩ : Fin a) ⟨x, hx, rfl⟩
  constructor
  · intro v hv
    refine Submodule.iSup_induction _ (motive := fun x => T.mulVec x ∈ L) hv ?_ ?_ ?_
    · rintro i _ ⟨x, hx, rfl⟩
      change T.mulVec ((T ^ i.val).mulVec x) ∈ L
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases h : i.val + 1 < a
      · exact mem _ h x hx
      · have he : i.val + 1 = a := by omega
        rw [he]
        exact topPower O T hT L x (fun j hj => mem j hj x hx)
    · rw [Matrix.mulVec_zero]
      exact L.zero_mem
    · intro x y hx hy
      rw [Matrix.mulVec_add]
      exact L.add_mem hx hy
  · let v := fun p : Fin a × Fin a =>
      (T ^ p.1.val).mulVec (fun j => (B : M) j p.2)
    have hL : L = Submodule.span O (Set.range v) := by
      apply le_antisymm
      · apply iSup_le
        intro i
        apply Submodule.map_le_iff_le_comap.mpr
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span (Set.mem_range_self (f := v) (i, j))
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact mem _ i.isLt _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hL]
    apply maxBasis O hO v (fun j => (⟨0, ha⟩, j))
    have he : (Matrix.of fun i j => v (⟨0, ha⟩, j) i) = (B : M) := by
      ext i j
      simp [v]
    rw [he]
    exact B.isUnit

end MFreq
