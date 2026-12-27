import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful

theorem Conjectures.Bsd.PatchShaAvMainFromBaseChange : ((Conjectures.Bsd.PatchShaFaithful.ShaAVAfterBaseChangeTheorem → Conjectures.Bsd.PatchShaFaithful.ShaAVMainTheorem)) := by
  intro h k _ _ A
  exact h A k
