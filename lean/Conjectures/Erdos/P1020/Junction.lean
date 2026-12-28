import Conjectures.Erdos.P1020.Found3
import Conjectures.Erdos.P1020.Layer1
import Conjectures.Erdos.P1020.BusF
import Conjectures.Erdos.P1020.BusA
import Conjectures.Erdos.P1020.Bus4
import Conjectures.Erdos.P1020.BusF3
import Conjectures.Erdos.P1020.BusA3
import Conjectures.Erdos.P1020.Bus43

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Checker.Systems
section
noncomputable section
namespace Checker
def systems : Case → Bool → Sys
  | .low, false => sysA
  | .low, true => sysA3
  | .high, false => sys4
  | .high, true => sys43
  | .far, false => sysF
  | .far, true => sysF3
def Closed (t : Tile) : Prop :=
  ∃ C : Cert, C.check ((plan systems).system t) = true ∧ { C.R with J := 0 } = { t.R with J := 0 }
theorem Closed.infeasible {t : Tile} (h : Closed t) {m r : ℕ} (hmr : t.R.Mem m r) :
    ¬ Feasible ((plan systems).system t) m r (t.R.scalars r) := by
  obtain ⟨C, h, e⟩ := h
  exact Cert.infeasible h e hmr
end Checker
end
end


namespace Erdos1020

theorem allOrders (h : ∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 0 < k → r * k - 1 ≤ n →
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let ex (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card;
let f (n r k : ℕ) := ex n r (fun H => ¬ ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint);
∀ n r k : ℕ, 3 ≤ r → 1 ≤ k →
  f n r k = if n < r*k-1 then n.choose r else max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)
) := by
  dsimp only
  intro n r k hr hk
  split_ifs with hn
  · exact f_of_lt_kr (n := n) (r := r) (k := k) (by rw [Nat.mul_comm k r]; omega)
  · exact h r hr n k hk (le_of_not_gt hn)

end Erdos1020
