import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion

namespace GemProbe

open Finset

/-- Keep an increasing list of intervals on each of which a change
has been witnessed, taking one witnessed pair from each interval. -/
theorem extract {P : Type} [LinearOrder P] {n m : ℕ} {S : Finset P} {d : P → Bool}
    {l u : Fin n → P} (sep : ∀ i j, i < j → u i < l j)
    (f : Fin n → Prop) [DecidablePred f]
    (hf : ∀ i, f i → ∃ a ∈ S, ∃ b ∈ S, l i ≤ a ∧ a < b ∧ b ≤ u i ∧ d a ≠ d b)
    (hc : m ≤ (Finset.univ.filter f).card) : GV.Pairs.Many S d m := by
  let e := (univ.filter f).orderEmbOfCardLe hc
  have hit (i : Fin m) : ∃ a ∈ S, ∃ b ∈ S,
      l (e i) ≤ a ∧ a < b ∧ b ≤ u (e i) ∧ d a ≠ d b :=
    hf _ (mem_filter.mp (orderEmbOfCardLe_mem _ hc i)).2
  choose a ha b hb hlo hlt hhi hne using hit
  exact ⟨a,b,fun i => ⟨ha i,hb i,hlt i,hne i⟩,
    fun i j hij => ((hhi i).trans_lt (sep _ _ (e.strictMono hij))).trans_le (hlo j)⟩

end GemProbe
