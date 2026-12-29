import Conjectures.TriangleLogSaving.Hd03.Selection
import Conjectures.TriangleLogSaving.Hd03.Discrepancy
import Conjectures.TriangleLogSaving.Hd03.Tables

-- Complete
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

theorem adequate : Adequate Y X Z B M s P c := by
  intro hc hc' hp a hw hH L R
  obtain ⟨H,hH⟩ := hH
  let : Fact P.Prime := ⟨hp⟩
  let D : ∀ n : ℕ, Data L R n H := fun n => Classical.choice (data L R a n H)
  exact pick L R D a hw hc hc' hH (discrepancy L R a D)

theorem supply : Supply := supply_of (fun _ _ _ _ _ _ _ _ => adequate)

end HD03.Graph
end
end
