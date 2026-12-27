import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041

theorem Conjectures.Cuts.Refute15594ec876e3dee4200300b3 : ¬ (Conjectures.Bsd.R12ArenaStation.XtrWritesScoresTask) := by
  intro scores
  apply Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041
  intro G κ C laws O one coarse
  have live : ∃ V : C.Obj, 0 < V.dim :=
    ⟨O, by rw [one]; exact zero_lt_one⟩
  exact (@scores G G κ κ C C laws laws O one coarse
    (Conjectures.Bsd.R12ArenaStation.scale_le_refl G) live).1
