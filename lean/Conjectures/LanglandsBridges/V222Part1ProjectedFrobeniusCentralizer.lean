import Mathlib

theorem Conjectures.LanglandsBridges.V222Part1ProjectedFrobeniusCentralizer (E G : Type) : (by
  classical
  exact
    ∀ [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : E →* G) (M Z : Subgroup E) (F : E) (n : ℕ),
      (∀ z ∈ Z, ∀ m ∈ M, Commute z m) →
      (∀ z, F⁻¹*z*F ∈ Z ↔ z ∈ Z) → F ^ n ∈ M → 0 < n →
      let D := Z.map π
      let Q := Subgroup.closure ((M.map π : Set G) ∪ {π F})
      {x ∈ D | ∀ y ∈ closure (Q : Set G), Commute x y}.Finite →
      ∃ α : MulAut D, α ^ n = 1 ∧ {x : D | α x = x}.Finite ∧
        (∀ m ∈ M, ∀ x : D, (α x).val = (π (F*m))⁻¹ * x.val * π (F*m)) ∧
        ∀ x : D, (α x = x ↔ ∀ y ∈ closure (Q : Set G), Commute x.val y)) := by
  intro _ _ _ _ _ π M Z F n hZM hF hn _ D Q hfin
  have hcomm (x : D) (m : E) (hm : m ∈ M) : Commute x.val (π m) := by
    obtain ⟨z, hz, he⟩ := Subgroup.mem_map.mp x.property
    rw [← he]
    exact (hZM z hz m hm).map π
  have hnorm : F ∈ Subgroup.normalizer Z :=
    Subgroup.mem_normalizer_iff''.mpr fun z => (hF z).symm
  let g : Subgroup.normalizer D :=
    ⟨π F, Subgroup.le_normalizer_map (H := Z) π (Subgroup.mem_map.mpr ⟨F, hnorm, rfl⟩)⟩
  let α : MulAut D := D.normalizerMonoidHom g⁻¹
  have hα (x : D) : (α x).val = (π F)⁻¹ * x.val * π F := by
    change (π F)⁻¹ * x.val * ((π F)⁻¹)⁻¹ = _
    rw [inv_inv]
  have hfix (x : D) : α x = x ↔ Commute x.val (π F) := by
    rw [Subtype.ext_iff, hα, mul_assoc, inv_mul_eq_iff_eq_mul]
    rfl
  have hclosed (x : D) : α x = x ↔
      ∀ y ∈ closure (Q : Set G), Commute x.val y := by
    rw [hfix]
    constructor
    · intro hx
      have hQ : Q ≤ Subgroup.centralizer {x.val} := by
        unfold Q
        rw [Subgroup.closure_le]
        intro y hy
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        rcases hy with hy | hy
        · obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
          exact (hcomm x m hm).symm
        · rw [Set.mem_singleton_iff.mp hy]
          exact hx.symm
      intro y hy
      have hm : y ∈ Subgroup.centralizer {x.val} :=
        closure_minimal (show (Q : Set G) ⊆ Set.centralizer {x.val} from hQ)
          (Set.isClosed_centralizer _) hy
      exact (Subgroup.mem_centralizer_singleton_iff.mp hm).symm
    · intro hx
      exact hx (π F) (subset_closure (show π F ∈ Q from
        Subgroup.subset_closure (Or.inr rfl)))
  refine ⟨α, ?_, ?_, ?_, hclosed⟩
  · unfold α
    rw [← map_pow, inv_pow, map_inv, inv_eq_one]
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    change (π F) ^ n * x.val * ((π F) ^ n)⁻¹ = x.val
    rw [mul_inv_eq_iff_eq_mul, ← map_pow]
    exact (hcomm x _ hn).symm.eq
  · apply (hfin.preimage (f := fun x : D => x.val) Subtype.val_injective.injOn).subset
    intro x hx
    exact ⟨x.property, (hclosed x).mp hx⟩
  · intro m hm x
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, map_mul, mul_assoc, ← (hcomm (α x) m hm).eq,
      ← mul_assoc, hα]
    simp [mul_assoc]
