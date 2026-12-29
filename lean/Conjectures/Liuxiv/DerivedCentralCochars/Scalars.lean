import Mathlib

namespace CoSplit

private theorem detect {k : Type} [Field k] {n : ℕ} (hn : 0 < n) {x y : kˣ}
    (h : x.val • (1 : Matrix (Fin n) (Fin n) k) = y.val • 1) : x = y := by
  apply Units.ext
  let j : Fin n := ⟨0, hn⟩
  simpa [Matrix.smul_apply] using congrArg (fun M => M j j) h

theorem scalars (k G : Type) [Field k] [IsAlgClosed k] [Group G] (b : ℕ)
    (K : Subgroup G) (hk : K ≤ Subgroup.center G) (hk' : K ≤ commutator G)
    (d : Fin b → ℕ) (ρ : ∀ i, G →* Matrix.GeneralLinearGroup (Fin (d i)) k)
    (hd : ∀ i, 0 < d i) (hf : ∀ g, (∀ i, ρ i g = 1) → g = 1)
    (hir : ∀ i (W : Submodule k (Fin (d i) → k)),
      (∀ g v, v ∈ W → (ρ i g).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ f : K →* (Fin b → kˣ), Function.Injective f ∧ (∀ g i, (f g i)^d i = 1)
    := by
  classical
  have hex (g : K) (i : Fin b) : ∃ a : kˣ,
      (ρ i g.val).val = a.val • 1 ∧ a ^ d i = 1 := by
    let : Nonempty (Fin (d i)) := ⟨⟨0, hd i⟩⟩
    let T : Module.End k (Fin (d i) → k) := Matrix.toLin' (ρ i g.val).val
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue T
    have hw : T.eigenspace a = ⊤ := by
      refine (hir i _ ?_).resolve_left (Module.End.hasEigenvalue_iff.mp ha)
      intro x v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hc : (ρ i x).val * (ρ i g.val).val = (ρ i g.val).val * (ρ i x).val := by
        simpa only [map_mul, Units.val_mul] using
          congrArg (fun y => (ρ i y).val) (Subgroup.mem_center_iff.mp (hk g.property) x)
      change (ρ i g.val).val.mulVec v = a • v at hv
      change (ρ i g.val).val.mulVec _ = _
      rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have hm : (ρ i g.val).val = a • 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv : v ∈ T.eigenspace a := by rw [hw]; exact Submodule.mem_top
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact Module.End.mem_eigenspace_iff.mp hv
    have hdet : Matrix.GeneralLinearGroup.det (ρ i g.val) = 1 :=
      Group.Abelianization.commutator_le_ker
        (Matrix.GeneralLinearGroup.det.comp (ρ i)) (hk' g.property)
    have hp : a ^ d i = 1 := by
      simpa only [Matrix.GeneralLinearGroup.val_det_apply, hm, Matrix.det_smul,
        Matrix.det_one, mul_one, Fintype.card_fin, Units.val_one] using
        congrArg Units.val hdet
    have hn : a ≠ 0 := by
      intro hz
      rw [hz, zero_pow (hd i).ne'] at hp
      exact zero_ne_one hp
    refine ⟨Units.mk0 a hn, hm, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact hp
  choose c hc hp using hex
  let f : K →* (Fin b → kˣ) := {
    toFun := c
    map_one' := by
      funext i
      apply detect (hd i)
      rw [← hc]
      simp
    map_mul' := by
      intro x y
      funext i
      apply detect (hd i)
      change (c (x*y) i).val • _ = (c x i * c y i).val • _
      rw [← hc, Subgroup.coe_mul, map_mul, Units.val_mul, hc x, hc y, Matrix.smul_mul,
        one_mul, smul_smul, Units.val_mul]
  }
  refine ⟨f, ?_, hp⟩
  intro x y h
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply hf
  intro i
  rw [map_mul, map_inv]
  apply inv_mul_eq_one.mpr
  apply Units.ext
  have he : c x i = c y i := congrFun h i
  rw [hc x, hc y, he]

end CoSplit
