import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Fibres
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Leaf

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Subsets
open SimpleGraph Finset Cuts
variable {V : Type} [Fintype V]
variable {G : SimpleGraph V} {c : Finset V} {D : Finset (Sym2 V)}

omit [Fintype V] in
theorem mon_value (s : Finset (Finset V)) : cards.ev (mon s) = 2 ^ s.card := by
  rw [mon,map_prod,Finset.prod_congr rfl (fun c _ => Third.cards_eval c.card),prod_const]

omit [Fintype V] in
theorem atom_deriv (i j : ℕ) : cards.ev (MvPolynomial.pderiv i (p j)) =
    if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [p]
  rw [ite_eq_right h, p, MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero]

omit [Fintype V] in
theorem mon_deriv (s : Finset (Finset V)) (i : ℕ) :
    2 * cards.ev (MvPolynomial.pderiv i (mon s)) =
      ∑ c ∈ s, if i = c.card then (2 : ℚ) ^ s.card else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [mon]
  | @insert c s hc ih =>
    have he : mon (insert c s) = p c.card * mon s := prod_insert hc
    rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, Third.cards_eval, mon_value, atom_deriv, sum_insert hc, card_insert_of_notMem hc,
      pow_succ',mul_add,← mul_assoc, mul_assoc (2 : ℚ) 2, ih]
    have e : (∑ z ∈ s, if i = z.card then 2 * (2 : ℚ)^s.card else 0) =
        2 * ∑ z ∈ s, if i = z.card then (2 : ℚ)^s.card else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by split <;> simp
    rw [e]
    split <;> ring

theorem cut_deriv (h : G.IsTree) (hd : D ⊆ G.edgeFinset) (i : ℕ) :
    cards.ev (MvPolynomial.pderiv i (mon (blocks (G.deleteEdges ↑D)))) =
      ∑ c ∈ blocks (G.deleteEdges ↑D), if i = c.card then (2 : ℚ) ^ D.card else 0 := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  rw [mon_deriv,cut_count h hd,mul_sum]
  exact sum_congr rfl fun z _ => by split <;> simp [pow_succ']

theorem cut_column (h : G.IsTree) (c : Finset V) :
    (∑ D ∈ G.edgeFinset.powerset,
      if c ∈ blocks (G.deleteEdges ↑D) then (2 : ℚ) ^ D.card else 0) =
    if (G.induce (↑c : Set V)).Connected then
      2 ^ (frontier G c).card * 3 ^ (outside G c).card else 0 := by
  rw [← sum_filter]
  split
  · rename_i hc
    exact fibre_weight h hc
  rename_i hc
  exact sum_eq_zero (fun _ hD => (hc (block_connected h (mem_filter.mp hD).2)).elim)

theorem ordinary_deriv (h : G.IsTree) (i : ℕ) :
    cards.ev (MvPolynomial.pderiv i (cutU G)) =
      ∑ c ∈ univ.filter (fun c : Finset V => (G.induce (↑c : Set V)).Connected),
        if i = c.card then 2 ^ (frontier G c).card * 3 ^ (outside G c).card else 0 := by
  rw [cutU,map_sum,map_sum]
  calc
    _ = ∑ D ∈ G.edgeFinset.powerset, ∑ c : Finset V, if c ∈ blocks (G.deleteEdges ↑D)
          then if i = c.card then (2 : ℚ) ^ D.card else 0 else 0 := by
      refine sum_congr rfl (fun D hd => ?_)
      rw [cut_deriv h (mem_powerset.mp hd),sum_ite_mem,univ_inter]
    _ = _ := by
      rw [sum_comm,sum_filter]
      refine sum_congr rfl fun c _ => ?_
      by_cases hi : i = c.card
      · simp only [ite_eq_left hi]
        exact cut_column h c
      simp [hi]

theorem scalar (i j k n : ℕ) (h : i+j+k=n) :
    (1 / 3 : ℚ)^n * (3^i * (2^j * 3^k)) = (2/3)^j := by
  subst n
  rw [pow_add,pow_add,show (2 / 3 : ℚ) = (1 / 3 : ℚ) * 2 by norm_num,mul_pow]
  calc
    _ = ((1 / 3 : ℚ)^i * 3^i) * ((1 / 3 : ℚ)^k * 3^k) * ((1 / 3 : ℚ)^j * 2^j) := by ring
    _ = _ := by rw [Third.third_power,Third.third_power,one_mul,one_mul]

/-- Connected nonempty vertex sets, weighted by the number of crossing edges. -/
def connectedA (G : SimpleGraph V) : ℚ[X] :=
  ∑ c ∈ univ.filter (fun c : Finset V => (G.induce (↑c : Set V)).Connected),
    C ((2/3 : ℚ) ^ (frontier G c).card) * X ^ c.card

theorem graphA_eq (h : G.IsTree) : graphA G = connectedA G := by
  ext i
  rw [graphA,Third.A_coeff,ordinary_deriv h,connectedA,finsetSum_coeff,mul_sum,mul_sum]
  refine sum_congr rfl (fun c hc => ?_)
  rw [coeff_C_mul_X_pow]
  split
  · rename_i hi
    subst i
    exact scalar _ _ _ _ (card_formula h (mem_filter.mp hc).2)
  simp

theorem after_leaf (h : G.IsTree) {v : V} (hv : ∃! r, G.Adj v r) :
    leafCard G v = connectedA (G.induce ({v} : Set V)ᶜ) :=
  graphA_eq ⟨h.connected.induce_compl_singleton_of_degree_eq_one
    (degree_eq_one_iff_existsUnique_adj.mpr hv),h.isAcyclic.induce _⟩

variable {W V' W' : Type} [Fintype W] [Fintype V'] [Fintype W']
variable {H : SimpleGraph W} {G' : SimpleGraph V'} {H' : SimpleGraph W'}

/-- The deletion test with literal connected subsets of the two induced graphs. -/
theorem leaf_iff (h : G.IsTree) (k : H.IsTree) (u : cutU G = cutU H)
    (n : 1 < Fintype.card V) :
    Nonempty (G ≃g H) ↔
      ∃ (v : V) (w : W), (∃! r, G.Adj v r) ∧ (∃! s, H.Adj w s) ∧
        connectedA (G.induce ({v} : Set V)ᶜ) = connectedA (H.induce ({w} : Set W)ᶜ) := by
  rw [leaf_card_iff h k u n]
  constructor
  · rintro ⟨v,w,hv,hw,c⟩
    exact ⟨v,w,hv,hw,(after_leaf h hv).symm.trans (c.trans (after_leaf k hw))⟩
  rintro ⟨v,w,hv,hw,c⟩
  exact ⟨v,w,hv,hw,(after_leaf h hv).trans (c.trans (after_leaf k hw).symm)⟩

theorem exchange_iff (h : G.IsTree) (k : H.IsTree) (h' : G'.IsTree) (k' : H'.IsTree)
    {r : V} {s : W} {r' : V'} {s' : W'} {b d : Multiset RTree} (ne : b ≠ d)
    (p : Replaced h h' r r' b d) (q : Replaced k k' s s' b d) (u : cutU G = cutU H) :
    connectedA G' = connectedA H' ↔ ∃ e : G ≃g H, e r = s := by
  rw [← graphA_eq h', ← graphA_eq k']
  exact replacement_iff h k h' k' ne p q u

end Subsets
end StanleyRed.Cards
