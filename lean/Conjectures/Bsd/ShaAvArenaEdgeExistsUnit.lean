import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

theorem Conjectures.Bsd.ShaAvArenaEdgeExistsUnit : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∃ i, (e i).natAbs = 1)) := by
  intro u e he
  by_contra! hn
  apply he.2
  funext i
  change e i = 0
  have hi := abs_le.mp (he.1 i)
  have h := hn i
  omega
