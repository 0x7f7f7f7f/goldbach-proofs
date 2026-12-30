import Mathlib

set_option maxHeartbeats 950000 in
theorem Conjectures.LanglandsBridges.DanusDeckNegativeContraction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (V : ℤ → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      (d : ∀ i, V i →ₗ[k] V (i+1)) (T : ∀ i, Module.End k (V i)),
      (∀ i x, T i (T i x) = x) →
      (∀ i x, T (i+1) (d i x) = d i (T i x)) →
      (∀ i x, d (i+1) (d i x) = 0) →
      (∀ i x, d (i+1) x = 0 → ∃ y, d i y = T (i+1) x - x) →
      ∃ h : ∀ i, V (i+1) →ₗ[k] V i, ∀ i x,
        T i (h i x) = -h i x ∧
        d i (h i x) + h (i+1) (d (i+1) x) =
          (2:k)⁻¹ • (x - T (i+1) x)) := by
  classical
  intro k _ _ V _ _ d T invol equiv sq exactness
  have sec (i : ℤ) : ∃ s : V (i+1) →ₗ[k] V i, ∀ y, d i (s (d i y)) = d i y := by
    obtain ⟨g,hg⟩ := (d i).rangeRestrict.exists_rightInverse_of_surjective (d i).range_rangeRestrict
    obtain ⟨s,hs⟩ := g.exists_extend
    refine ⟨s,fun y => ?_⟩
    let z := (d i).rangeRestrict y
    have he : s (d i y) = g z := LinearMap.congr_fun hs z
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hg z)
  choose s hs using sec
  let P (i : ℤ) : Module.End k (V i) := (2:k)⁻¹ • (LinearMap.id - T i)
  have ep (i : ℤ) (x : V i) : P i x = (2:k)⁻¹ • (x - T i x) := rfl
  have anti (i : ℤ) (x : V i) : T i (P i x) = - P i x := by
    rw [ep,map_smul,map_sub,invol,← smul_neg,neg_sub]
  have idem (i : ℤ) (x : V i) : P i (P i x) = P i x := by
    rw [ep i (P i x),anti,sub_neg_eq_add,← two_smul k,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]
  have dp (i : ℤ) (x : V i) : d i (P i x) = P (i+1) (d i x) := by
    rw [ep,ep,map_smul,map_sub,equiv]
  let S (i : ℤ) := (P i).comp ((s i).comp (P (i+1)))
  have es (i : ℤ) (x : V (i+1)) : S i x = P i (s i (P (i+1) x)) := rfl
  have ds (i : ℤ) (x : V (i+1)) (hx : d (i+1) (P (i+1) x) = 0) :
      d i (S i x) = P (i+1) x := by
    obtain ⟨y,hy⟩ := exactness i _ hx
    have key : d i ((2:k)⁻¹ • (-y)) = P (i+1) x := by
      rw [map_smul,map_neg,hy,neg_sub]
      exact (ep _ _).symm.trans (idem _ _)
    have hsec : d i (s i (P (i+1) x)) = P (i+1) x := by
      rw [← key,hs]
    rw [es,dp,hsec,idem]
  refine ⟨fun i => (S i).comp (LinearMap.id - (S (i+1)).comp (d (i+1))), ?_⟩
  intro i x
  change T i (S i (x - S (i+1) (d (i+1) x))) = -S i (x - S (i+1) (d (i+1) x)) ∧
    d i (S i (x - S (i+1) (d (i+1) x))) +
      S (i+1) (d (i+1) x - S (i+1+1) (d (i+1+1) (d (i+1) x))) = P (i+1) x
  refine ⟨anti _ _,?_⟩
  have dx : d (i+1) (S (i+1) (d (i+1) x)) = P (i+1+1) (d (i+1) x) := by
    apply ds
    rw [dp,sq,map_zero]
  have closed : d (i+1) (P (i+1) (x - S (i+1) (d (i+1) x))) = 0 := by
    rw [dp,map_sub,dx,map_sub,idem,sub_self]
  rw [ds _ _ closed,sq,map_zero,sub_zero,map_sub,es (i+1),idem,sub_add_cancel]
