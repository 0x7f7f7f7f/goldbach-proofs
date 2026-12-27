import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Sieve
import Conjectures.CenterManuscripts.HqqDenominatorGuard.SplitProduct

section
namespace HqqTwin

theorem rows_of_joint {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5)
    (j : ∀ q : ℕ, Pair p q → Joint p q) : Rows p := by
  exact RowProof.rows_of_product hp hl hm j (RowProof.split_product hp hl hm)

end HqqTwin
end
