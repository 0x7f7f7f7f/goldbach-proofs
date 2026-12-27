import Mathlib

theorem Conjectures.PaperProblems.MarkelCentralClassSingleton : (∀ (G : Type) [Group G] (x : G), x ∈ Subgroup.center G → (ConjClasses.mk x).carrier = {x}) := by
  intro G _ x h
  ext y
  change IsConj x y ↔ y = x
  constructor
  · rintro ⟨u,t⟩
    exact (mul_right_cancel (((Subgroup.mem_center_iff.mp h) u.val).symm.trans t)).symm
  · rintro rfl
    exact IsConj.refl _
