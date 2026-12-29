import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.Normalize
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cards.View

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Cards
open RTree Polynomial
open scoped Classical

namespace Third

@[simp] theorem Q_zero : Q 0 = 1 := by simp [Q,normal]
@[simp] theorem B_zero : B 0 = 0 := by simp [B,normal]
@[simp] theorem F_zero : F 0 = X := by simp [F]

theorem Q_as_prod (s : Multiset RTree) :
    Q s = (s.map (fun d => C (2/3) + F d.children)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons d s ih =>
    rw [← Multiset.singleton_add, Q_add, ih, ← node_children d, Q_singleton]
    simp

theorem B_as_sum (s : Multiset RTree) :
    B s = (s.map (fun d => card d - C (1/3) * F d.children)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons d s ih =>
    rw [← Multiset.singleton_add, B_add, ih, ← node_children d, B_singleton]
    simp

/-- Attaching any known bag at one host. -/
theorem attach_bag (s b : Multiset RTree) :
    card (node (s+b)) = card (node s) + B b + (Q b - 1) * F s := by
  rw [card_node, card_node, F,F, Q_add, B_add]
  ring

/-- The division-free form of the same-host replacement identity. -/
theorem exchange (s b d : Multiset RTree) :
    (Q b - Q d) * F s = card (node (s+b)) - card (node (s+d)) - B b + B d := by
  rw [attach_bag,attach_bag]
  ring

theorem exchange_iff {s t b d : Multiset RTree} (ne : b ≠ d)
    (u : (node (s+b)).U = (node (t+b)).U) :
    card (node (s+d)) = card (node (t+d)) ↔ s = t := by
  constructor
  · intro h
    apply F_inj
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Q_inj.ne ne))
    rw [exchange,exchange,h,card_of_U u]
  rintro rfl
  rfl

/-- A single genuine leaf gives the original (z-1/3) identity. -/
theorem attach_leaf (s : Multiset RTree) :
    (X - C (1/3)) * F s =
      card (node (node 0 ::ₘ s)) - card (node s) - C (2/3) * X := by
  rw [← Multiset.singleton_add,add_comm ({node 0} : Multiset RTree),attach_bag,
    B_singleton,Q_singleton,card_node 0,F_zero,B_zero]
  rw [show (2 / 3 : ℚ) = 1 - 1/3 by norm_num,map_sub,C_1]
  ring

theorem leaf_iff {s t : Multiset RTree}
    (u : (node (node 0 ::ₘ s)).U = (node (node 0 ::ₘ t)).U) :
    card (node s) = card (node t) ↔ s = t := by
  have h : (X : ℚ[X]) - C (1 / 3) ≠ 0 := by
    intro z
    have hh := congrArg (fun f : ℚ[X] => f.coeff 1) z
    simp at hh
  constructor
  · intro e
    apply F_inj
    apply mul_left_cancel₀ h
    rw [attach_leaf, attach_leaf, e, card_of_U u]
  rintro rfl
  rfl

end Third

open SimpleGraph Cuts
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- One variable, no distinguished vertex in the input. -/
def graphA (G : SimpleGraph V) : ℚ[X] := Third.A (Fintype.card V) (cutU G)

theorem graphA_rooted (h : G.IsTree) (r : V) :
    graphA G = Third.card (rooted h r) := by
  rw [Third.card,rooted_size,rooted_U,graphA]

theorem iso_graphA (e : G ≃g H) (r : V) : graphA G = graphA H := by
  rw [graphA,graphA,iso_U e r,Fintype.card_congr e.toEquiv]

variable {V' W' : Type} [Fintype V'] [Fintype W']
variable {G' : SimpleGraph V'} {H' : SimpleGraph W'}

/-- Both graphs use the same actual residual child multiset. No correspondence
between the vertices of the two graphs is fixed in advance. -/
def Replaced (h : G.IsTree) (h' : G'.IsTree) (r : V) (r' : V')
    (b d : Multiset RTree) : Prop :=
  ∃ s : Multiset RTree, (rooted h r).children = s + b ∧ (rooted h' r').children = s + d

theorem replace_exists (h : G.IsTree) (r : V) (b d : Multiset RTree)
    (hb : b ≤ (rooted h r).children) :
    ∃ (M : Model) (k : (whole M).IsTree), Replaced h k r M.root b d := by
  obtain ⟨s,hs⟩ := Multiset.le_iff_exists_add.mp hb
  obtain ⟨M,hm⟩ := exists_model (node (s+d))
  have ht : Represents (whole M) M.root (node (s+d)) := ⟨_,hm,Iso.refl,rfl⟩
  exact ⟨M,hm.tree,s,hs.trans (add_comm _ _), by rw [rooted_eq hm.tree ht,children_node]⟩

/-- Equality of the two replacement cards is equivalent to an isomorphism
of the two original graphs preserving the specified hosts. -/
theorem replacement_iff (h : G.IsTree) (k : H.IsTree) (h' : G'.IsTree) (k' : H'.IsTree)
    {r : V} {s : W} {r' : V'} {s' : W'} {b d : Multiset RTree} (ne : b ≠ d)
    (p : Replaced h h' r r' b d) (q : Replaced k k' s s' b d)
    (u : cutU G = cutU H) :
    graphA G' = graphA H' ↔ ∃ e : G ≃g H, e r = s := by
  obtain ⟨i,hi,hi'⟩ := p
  obtain ⟨j,hj,hj'⟩ := q
  have l : rooted h r = node (i+b) := by rw [← hi,node_children]
  have t : rooted k s = node (j+b) := by rw [← hj,node_children]
  have u₀ : (node (i+b)).U = (node (j+b)).U := by rw [← l,← t,rooted_U,rooted_U,u]
  rw [graphA_rooted h' r',graphA_rooted k' s',← node_children (rooted h' r'),
    ← node_children (rooted k' s'),hi',hj',Third.exchange_iff ne u₀,← rooted_iso_iff h k,
    l,t]
  constructor
  · rintro rfl
    rfl
  intro he
  exact add_right_cancel (show i + b = j + b by simpa using congrArg children he)

end StanleyRed.Cards
