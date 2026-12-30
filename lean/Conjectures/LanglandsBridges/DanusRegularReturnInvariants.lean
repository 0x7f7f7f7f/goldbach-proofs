import Mathlib

theorem Conjectures.LanglandsBridges.DanusRegularReturnInvariants : (by
  classical
  exact
    ∀ (k Z V W : Type) [Field k] [Group Z] [Fintype Z]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : Representation k Z V) (τ : Representation k Z W)
      (α : MulAut Z) (r : V ≃ₗ[k] W)
      (L : Submodule k (Z → V)) (M : Submodule k (Z → W)),
      (∀ f, f ∈ L ↔ ∀ z t, f (z*t) = ρ z (f t)) →
      (∀ f, f ∈ M ↔ ∀ z t, f (z*t) = τ z (f t)) →
      (∀ z x, r (ρ z x) = τ (α.symm z) (r x)) →
      ∃ (e : V ≃ₗ[k] L) (d : W ≃ₗ[k] M) (T : L ≃ₗ[k] M),
        (∀ x z, (e x).val z = ρ z x) ∧ (∀ y z, (d y).val z = τ z y) ∧
        (∀ f, e.symm f = f.val 1) ∧ (∀ f, d.symm f = f.val 1) ∧
        (∀ f z, (T f).val z = r (f.val (α z))) ∧ ∀ x, T (e x) = d (r x)) := by
  intro k Z V W _ _ _ _ _ _ _ ρ τ α r L M hl hm hr
  let e : V ≃ₗ[k] L := {
    toFun := fun x => ⟨fun z => ρ z x, (hl _).mpr (by intro z t; simp [map_mul])⟩
    invFun := fun f => f.val 1
    left_inv := by intro x; simp
    right_inv := by intro f; apply Subtype.ext; funext z; simpa using ((hl _).mp f.property z 1).symm
    map_add' := by intros; apply Subtype.ext; funext z; simp
    map_smul' := by intros; apply Subtype.ext; funext z; simp }
  let d : W ≃ₗ[k] M := {
    toFun := fun x => ⟨fun z => τ z x, (hm _).mpr (by intro z t; simp [map_mul])⟩
    invFun := fun f => f.val 1
    left_inv := by intro x; simp
    right_inv := by intro f; apply Subtype.ext; funext z; simpa using ((hm _).mp f.property z 1).symm
    map_add' := by intros; apply Subtype.ext; funext z; simp
    map_smul' := by intros; apply Subtype.ext; funext z; simp }
  refine ⟨e,d,(e.symm.trans r).trans d,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro f z
    change τ z (r (f.val 1)) = _
    have h := (hl _).mp f.property (α z) 1
    rw [mul_one] at h
    rw [h,hr,α.symm_apply_apply]
  · intro x
    simp
