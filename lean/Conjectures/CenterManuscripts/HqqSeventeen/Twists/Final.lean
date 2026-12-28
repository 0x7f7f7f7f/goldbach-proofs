import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Orbit
import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Comparison
import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Assembly

-- Twists.Result
section

/-! The right triangle for the prescribed descent pattern. -/
namespace HqqPT

theorem rigid_triangle :
    ∀ N j : ℕ, Squarefree N → N % 8 = 5 → j ∣ N → j % 8 = 7 →
      Rigid N.primeFactors j.primeFactors → Triangle N :=
  assembled_of_compare (Comparison.compare Pic.realization)

end HqqPT

end
