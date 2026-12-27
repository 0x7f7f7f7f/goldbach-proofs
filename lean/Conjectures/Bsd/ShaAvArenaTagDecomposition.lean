import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

theorem Conjectures.Bsd.ShaAvArenaTagDecomposition : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + (b : ℤ) • (∑ i, e i • q i) + z)) := by
  intro u q e x z b
  unfold Conjectures.Bsd.ShaAvArenaV2.tagV Conjectures.Bsd.ShaAvArenaV2.horizV
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
