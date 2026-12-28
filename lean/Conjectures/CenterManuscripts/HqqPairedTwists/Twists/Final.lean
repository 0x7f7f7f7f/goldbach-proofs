import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Orbit
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Comparison
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Assembly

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
