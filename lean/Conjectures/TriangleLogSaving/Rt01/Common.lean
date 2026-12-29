import Conjectures.TriangleLogSaving.Rq10.Pages
import Conjectures.TriangleLogSaving.Rq10.Index

/- SPDX-License-Identifier: Apache-2.0
   RT01. Based on congge114's Rq10 in goldbach-proofs at
   c6624f7bc668728ce800d2a1e6837c8083b12056. We use the verified Rq10
   price, transport and finite indexing lemmas for a new path exchange.
   Underlying data are from Jr11 by cyrofan, Jg11 by zzgtzsgm and
   Rg02 by fyyyaug. All witness permutations are specific to RT01. -/

noncomputable section
open Finset RQTenData RQTenRefine JR11Code
namespace RtGrid

def swapPaths := Equiv.swap (49 : ℕ) 116 * Equiv.swap (51 : ℕ) 120 * Equiv.swap (64 : ℕ) 124
def h (x : ℕ) := fzero (swapPaths x)
def can (J : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn h g ∧ RQTenPub.short g (RQTenPub.bSet ∪ J)

def certifiedFor (m w : ℕ) : Prop :=
  RQTenPub.certified m false = true ∧
  (∀ i ∈ RQTenPub.bSet ∪ pick w, RQTenPub.cheap m i = true) ∧
  twist h (q ∘ RQTenPub.unpack m)

def covers (W : DB) (j : ℕ) : Prop := ∀ J ⊆ pick (W.get j), can J

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem provide {m j : ℕ} {W : DB} (hm : certifiedFor m (W.get j)) : covers W j := by
  obtain ⟨legal, cost, paths⟩ := hm
  intro J subJ
  refine ⟨_,(turn_iff _ _).mpr paths,RQTenPub.witness legal ?_⟩
  exact fun i hi => cost i (union_subset_union (Subset.refl _) subJ hi)

end RtGrid
end
