import Mathlib
import Conjectures.Erdos.P1020.Avg3
import Conjectures.Erdos.P1020.Closure
import Conjectures.Erdos.P1020.MatrixF
import Conjectures.Erdos.P1020.MatrixA
import Conjectures.Erdos.P1020.Matrix4
import Conjectures.Erdos.P1020.MatrixF3
import Conjectures.Erdos.P1020.MatrixA3
import Conjectures.Erdos.P1020.Matrix43

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
/-
Adapted from Rasmus Hjulskov, erdos-1020-lean, Apache-2.0.
https://github.com/rasmushjulskov/erdos-1020-lean/tree/84f691a8784686f5f7766953cb24e7b17d12a8f7
Based on Two deletions and the Erdős matching conjecture, doi:10.5281/zenodo.25707585.
The proof was developed by AI assistants under the author's direction.

Ported to v4.36, with changes to declarations, proofs, data and module structure.
The rectangle proofs use new quantized integer certificates from the same matrices.
The packing schemes use ordinary definitions, and all tests are checked in the kernel.
For small n we apply the source's cardinality lemma.

Source credits as given in the upstream NOTICE
* Definitions from google-deepmind/formal-conjectures, Apache-2.0,
  Copyright The Formal Conjectures Authors, at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63
  and 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
* The EMC modules and the arguments used in ChordBand and FixedLayerScoreMixed
  adapt material by wispiANt under Apache-2.0.
  https://github.com/wispiANt/lean-proofs/tree/028de0c3269198abdcb8d6b70db9da5092fbee82/erdos-matching-three
* The shift argument in TwinShift follows Mathlib/Combinatorics/SetFamily/KruskalKatona.lean
  by Bhavik Mehta and Yaël Dillies under Apache-2.0.
* The following license applies to the material from v3.0.0 of erdos-matching-conjecture
  by Rasmus Hjulskov. Quotation marks in this notice are typeset.


MIT License

Copyright (c) 2026 Rasmus Hjulskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The Apache License 2.0 is included at the repository root in LICENSE.
https://www.apache.org/licenses/LICENSE-2.0

-/
-- Averages.Models
section
namespace Erdos1020.Averages
open Checker Checker.Moment Checker.Radius
noncomputable def models : ∀ K three, Model K three (systems K three)
  | .low, false => ⟨tableA, radiiA, rfl, rfl, insA, sizesA, tableA_check, radiiA_check⟩
  | .low, true => ⟨tableA3, radiiA3, rfl, rfl, insA3, sizesA3, tableA3_check, radiiA3_check⟩
  | .high, false => ⟨table4, radii4, rfl, rfl, ins4, sizes4, table4_check, radii4_check⟩
  | .high, true => ⟨table43, radii43, rfl, rfl, ins43, sizes43, table43_check, radii43_check⟩
  | .far, false => ⟨tableF, radiiF, rfl, rfl, insF, sizesF, tableF_check, radiiF_check⟩
  | .far, true => ⟨tableF3, radiiF3, rfl, rfl, insF3, sizesF3, tableF3_check, radiiF3_check⟩
theorem statement_of_excluded (E : Excluded systems) : FixedLayer.Statement := statement_of models E
end Erdos1020.Averages
end

-- Averages.Final
section
namespace Erdos1020.Averages
open Checker
theorem excluded : Excluded systems := fun t ht _ _ => (closed t ht).infeasible
theorem statement : FixedLayer.Statement := statement_of_excluded excluded
end Erdos1020.Averages
end

-- Solution
section
namespace Erdos1020
theorem erdos_1020 (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) :=
  Averages.statement r hr n k hk hrk
end Erdos1020
end

theorem Conjectures.Erdos.P1020 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let ex (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card;
let f (n r k : ℕ) := ex n r (fun H => ¬ ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint);
∀ n r k : ℕ, 3 ≤ r → 1 ≤ k →
  f n r k = if n < r*k-1 then n.choose r else max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)
) := by
  exact Erdos1020.allOrders Erdos1020.erdos_1020
