import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Bsd.ShaAvArenaTagZeroEdge : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q 0 x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + z) := by
  intro u q x z b
  unfold Conjectures.Bsd.ShaAvArenaV2.tagV Conjectures.Bsd.ShaAvArenaV2.horizV
  simp
