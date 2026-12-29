import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

private theorem cliffAtoms {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) :
    IsAtomic (Subrepresentation ρ) := by
  let f := fun U : Subrepresentation ρ => Module.finrank K U.toSubmodule
  have hw : WellFoundedLT (Subrepresentation ρ) := by
    refine Subrelation.wf ?_ (measure f).wf
    intro U W h
    exact Submodule.finrank_lt_finrank_of_lt (show U.toSubmodule < W.toSubmodule from h)
  infer_instance

private def cliffPull {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (N : Subgroup G) [hN : N.Normal] (g : G)
    (U : Subrepresentation (ρ.comp N.subtype)) : Subrepresentation (ρ.comp N.subtype) where
  toSubmodule := U.toSubmodule.comap (ρ g)
  apply_mem_toSubmodule n x hx := by
    change ρ g (ρ n.val x) ∈ U.toSubmodule
    let a : N := ⟨g * n.val * g⁻¹,hN.conj_mem n.val n.property g⟩
    have ha : ρ (g * n.val * g⁻¹) (ρ g x) ∈ U.toSubmodule :=
      U.apply_mem_toSubmodule a hx
    rw [map_mul,map_mul,mul_apply_eq_comp,ρ.inv_self_apply,mul_apply_eq_comp] at ha
    exact ha

private def cliffIso {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (N : Subgroup G) [N.Normal] (g : G) :
    Subrepresentation (ρ.comp N.subtype) ≃o Subrepresentation (ρ.comp N.subtype) where
  toFun := cliffPull ρ N g
  invFun := cliffPull ρ N g⁻¹
  left_inv U := by
    apply SetLike.ext
    intro x
    change ρ g (ρ g⁻¹ x) ∈ U ↔ x ∈ U
    rw [ρ.self_inv_apply]
  right_inv U := by
    apply SetLike.ext
    intro x
    change ρ g⁻¹ (ρ g x) ∈ U ↔ x ∈ U
    rw [ρ.inv_self_apply]
  map_rel_iff' := by
    intro U W
    constructor
    · intro h x hx
      have h' : ρ g (ρ g⁻¹ x) ∈ W := h (show ρ g⁻¹ x ∈ cliffPull ρ N g U from
        (show ρ g (ρ g⁻¹ x) ∈ U by rwa [ρ.self_inv_apply]))
      rwa [ρ.self_inv_apply] at h'
    · intro h x hx
      exact h (show ρ g x ∈ U from hx)

set_option maxHeartbeats 800000 in
theorem Conjectures.Liuxiv.CliffordNormalRestriction : (∀ (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V) (N : Subgroup G) [N.Normal],
  Representation.IsSemisimpleRepresentation ρ →
  Representation.IsSemisimpleRepresentation (k := K) (ρ.comp N.subtype)) := by
  intro K G V _ _ _ _ _ ρ N _ h
  let σ : Representation K N V := ρ.comp N.subtype
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)
  let soc := sSup {A : Submodule (MonoidAlgebra K N) σ.asModule | IsAtom A}
  let S : Subrepresentation σ := e.symm soc
  have hat (A : Subrepresentation σ) (ha : IsAtom A) : A ≤ S := by
    apply e.le_iff_le.mp
    rw [show e S = soc from e.apply_symm_apply _]
    exact le_sSup (s := {A | IsAtom A}) ((e.isAtom_iff A).mpr ha)
  have hleast (W : Subrepresentation σ) (hw : ∀ A, IsAtom A → A ≤ W) : S ≤ W := by
    apply e.le_iff_le.mp
    rw [show e S = soc from e.apply_symm_apply _]
    apply sSup_le
    intro A ha
    have h' := e.monotone (hw (e.symm A) ((e.symm.isAtom_iff A).mpr ha))
    rwa [e.apply_symm_apply] at h'
  have hstable (g : G) : S ≤ cliffIso ρ N g S := by
    apply hleast
    intro A ha
    let t := cliffIso ρ N g
    have h' := t.monotone (hat (t.symm A) ((t.symm.isAtom_iff A).mpr ha))
    rwa [t.apply_symm_apply] at h'
  let U : Subrepresentation ρ := ⟨S.toSubmodule,fun g _ hx => hstable g hx⟩
  obtain ⟨W,hw⟩ := exists_isCompl U
  let Z : Subrepresentation σ := ⟨W.toSubmodule,fun n _ hx => W.apply_mem_toSubmodule n.val hx⟩
  have : IsAtomic (Subrepresentation σ) := cliffAtoms σ
  have hz : Z = ⊥ := by
    rcases eq_bot_or_exists_atom_le Z with hz | ⟨A,ha,hz⟩
    · exact hz
    have hle : A ≤ ⊥ := by
      intro x hx
      exact hw.disjoint.le_bot (show x ∈ U ⊓ W from ⟨hat A ha hx,hz hx⟩)
    exact (ha.1 (bot_unique hle)).elim
  have hw0 : W = ⊥ := by
    have hx := congrArg Subrepresentation.toSubmodule hz
    exact Subrepresentation.toSubmodule_injective hx
  have hu : U = ⊤ := by simpa [hw0] using hw.sup_eq_top
  have hs : S = ⊤ := by
    have hx := congrArg Subrepresentation.toSubmodule hu
    exact Subrepresentation.toSubmodule_injective hx
  apply e.complementedLattice_iff.mpr
  apply complementedLattice_of_sSup_atoms_eq_top
  change soc = ⊤
  exact (e.apply_symm_apply soc).symm.trans ((congrArg e hs).trans e.map_top)
