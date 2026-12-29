import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Entropy

namespace CyclePartitionProof

/-!
# Three simultaneous samples

Budget for the ambient neighbour counts and all predicted cuts is spent
on the marginal law of each of the three colours separately.
-/

open Finset SimpleGraph Real
open PrefixSelection.Routing.Growth

namespace EGSharp
open Law

noncomputable section

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p H : ℝ}

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj]
    (p H : ℝ) (S : Finset V) : Prop where
  small : (S.card : ℝ) ≤ 33/32*p*size V
  lower : ∀ v, 31/32*p*(G.degree v : ℝ) ≤ hit G S v
  upper : ∀ v, hit G S v ≤ 33/32*p*(G.degree v : ℝ)
  tests : Tested G p H S

def accurate (p : ℝ) (X S : Finset V) : Prop :=
  31/32*p*X.card ≤ ((X ∩ S).card : ℝ) ∧
  ((X ∩ S).card : ℝ) ≤ 33/32*p*X.card

variable (h : Budget (size V) p H) (d : Law T) (c : T) (hp : d.wt c = p)

include h hp in
theorem row_check (X : Finset V) (hx : H ≤ X.card) :
    d.prob (fun f => ¬ accurate p X (bucket c f)) ≤ 2*risk (size V) := by
  let below (f : V → T) := ((X ∩ bucket c f).card : ℝ) < 31/32*p*X.card
  let above (f : V → T) := 33/32*p*X.card < ((X ∩ bucket c f).card : ℝ)
  have enough := h.quota.trans (mul_le_mul_of_nonneg_left hx h.pos.le)
  have low : d.prob below ≤ risk (size V) := by
    refine d.low c X (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)
      (show p * X.card ≤ d.wt c * X.card by rw [hp]) (b := 31/32*p*X.card)
      (E := -4*Real.log (2*size V)) ?_ below (fun _ ht => ht.le)
    linarith only [enough,h.large_log]
  have high : d.prob above ≤ risk (size V) := by
    refine d.high c X (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)
      (show d.wt c * X.card ≤ p * X.card by rw [hp]) (b := 33/32*p*X.card)
      (E := -4*Real.log (2*size V)) ?_ above (fun _ ht => ht.le)
    linarith only [enough,h.large_log]
  rw [two_mul]
  apply le_trans _ ((d.union below above).trans (add_le_add low high))
  refine d.mono fun f hn => ?_
  by_cases hl : below f
  · exact Or.inl hl
  · exact Or.inr (lt_of_not_ge fun hu => hn ⟨le_of_not_gt hl,hu⟩)

include h hp in
theorem one_sample (E : Expands G H) (deg : ∀ v, H ≤ (G.degree v : ℝ)) :
    d.prob (fun f => ¬ Ready G p H (bucket c f)) ≤ (2*size V+5)*risk (size V) := by
  let X : Option V → Finset V
    | none => univ
    | some v => G.neighborFinset v
  let off (v : Option V) (f : V → T) := ¬ accurate p (X v) (bucket c f)
  let fail (f : V → T) := ¬ Tested G p H (bucket c f)
  have lower (v) : H ≤ ((X v).card : ℝ) := by
    cases v with
    | none => simpa only [X,card_univ,size] using h.bounded
    | some v => simpa only [X,card_neighborFinset_eq_degree] using deg v
  have up : d.prob (fun f => ∃ v, off v f) ≤ (size V+1)*(2*risk (size V)) := by
    apply (d.many off).trans
    apply (sum_le_sum (s := univ) (fun v _ => row_check h d c hp (X v) (lower v))).trans
    simp [size]
  have cover (f) (hn : ¬ Ready G p H (bucket c f)) : (∃ v, off v f) ∨ fail f := by
    by_contra! hz
    have all (v) : accurate p (X v) (bucket c f) := not_not.mp (hz.1 v)
    have hm := all none
    simp only [accurate,X,univ_inter,card_univ] at hm
    have rows (v) := all (some v)
    simp only [accurate,X,card_neighborFinset_eq_degree] at rows
    exact hn ⟨hm.2,fun v => (rows v).1,fun v => (rows v).2,not_not.mp hz.2⟩
  apply (d.mono cover).trans
  refine (d.union _ _).trans ((add_le_add up (all_cuts h d c hp E)).trans ?_)
  exact le_of_eq (by ring)

include h in
theorem ready_samples (E : Expands G H) (deg : ∀ v, H ≤ (G.degree v : ℝ))
    (small : p ≤ 1/256) :
    ∃ S : Fin 3 → Finset V, (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, Ready G p H (S i) := by
  let D := colours p h.pos.le small
  let P (i : Fin 3) (f : V → Option (Fin 3)) := ¬ Ready G p H (bucket (some i) f)
  have each (i : Fin 3) : D.prob (P i) ≤ (2*size V+5)*risk (size V) :=
    one_sample h D (some i) rfl E deg
  have total : D.prob (fun f => ∃ i, P i f) < 1 := by
    apply lt_of_le_of_lt ((D.many P).trans (sum_le_sum fun i _ => each i))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      mul_assoc] using h.safe
  obtain ⟨f,hf⟩ := D.avoid total
  refine ⟨fun i => bucket (some i) f,?_,fun i => not_not.mp fun h => hf ⟨i,h⟩⟩
  intro i j hij
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    hij (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

end
end EGSharp

end CyclePartitionProof
