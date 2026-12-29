import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence.Residue

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

theorem triVal_large (W : Bag → R[X]) {u : Bag} (hu : 2 ≤ u.card)
    {s : Multiset Bag} (hs : Nonvoid s) (hn : s.card=2) :
    triVal W (u,s) = remVal W (u,s) := by
  obtain ⟨v,w,rfl⟩ := Multiset.card_eq_two.mp hn
  have hv := hs v (by simp)
  have hw := hs w (by simp)
  change triVal W (u,v ::ₘ {w}) = remVal W (u,v ::ₘ {w})
  rw [triVal_pair,remVal_pair,ite_eq_right (show u.card+w.card ≠ 2 by omega),
    ite_eq_right (show u.card+v.card ≠ 2 by omega),add_zero,add_zero]

theorem triVal_tail (P Q : Pack) (W : Bag → R[X]) :
    (over P.edges fun u => triVal W (u.1,u.2 ::ₘ {Q.labels})) =
      (over P.edges fun u => remVal W (u.1,u.2 ::ₘ {Q.labels})) +
      ((if Q.size=1 then P.inSum 1 W else 0) + (if P.size=2 then W Q.labels else 0)) := by
  unfold inSum
  rw [← over_two P (W Q.labels),← over_ite,← over_add,← over_add]
  apply over_congr
  intro u hu
  have := (edge_spec hu).2.1
  have h := Q.size_pos
  rw [triVal_pair,remVal_pair,edge_total hu]
  unfold size at h ⊢
  split_ifs <;> first | rfl | omega

theorem triVal_head (P Q : Pack) (W : Bag → R[X]) :
    (over Q.edges fun v => triVal W (P.labels,v.1 ::ₘ {v.2})) =
      (over Q.edges fun v => remVal W (P.labels,v.1 ::ₘ {v.2})) +
      ((if P.size=1 then Q.outSum 1 W else 0) + (if P.size=1 then Q.inSum 1 W else 0)) := by
  unfold outSum inSum
  rw [← over_ite,← over_ite,← over_add,← over_add]
  apply over_congr
  intro v hv
  have := (edge_spec hv).2.1
  have := (edge_spec hv).2.2
  have h := P.size_pos
  rw [triVal_pair,remVal_pair]
  unfold size at h ⊢
  split_ifs <;> first | rfl | omega

/-- Separating the child and parent contributions avoids any assumption
that a leaf or a label is unique. -/
theorem triple_join (P Q : Pack) (W : Bag → R[X]) :
    over (join P Q).triple W = (join P Q).residual W + (join P Q).inSum 2 W +
      (if P.size=1 then Q.outSum 1 W else 0) := by
  rw [triple_eval,residual,gather_two,gather_two,triVal_tail,triVal_head,inSum_two]
  have hp : (P.gather 2 fun a => triVal W (a.1+Q.labels,a.2)) =
      (P.gather 2 fun a => remVal W (a.1+Q.labels,a.2)) := by
    apply gather_congr
    intro a ha hn
    have h := (valid ha).2
    have := h a.1 (by simp [close])
    have hq := Q.size_pos
    unfold size at hq
    exact triVal_large W (by rw [Multiset.card_add]; omega)
      (fun v hv => h v (by simp [close,hv])) hn
  have hq : (Q.gather 2 fun a => triVal W (P.labels+a.1,a.2)) =
      (Q.gather 2 fun a => remVal W (P.labels+a.1,a.2)) := by
    apply gather_congr
    intro a ha hn
    have h := (valid ha).2
    have := h a.1 (by simp [close])
    have hp := P.size_pos
    unfold size at hp
    exact triVal_large W (by rw [Multiset.card_add]; omega)
      (fun v hv => h v (by simp [close,hv])) hn
  have he : (over P.edges fun u => over Q.edges fun v =>
      triVal W (u.1+v.1,u.2 ::ₘ {v.2})) = (over P.edges fun u => over Q.edges fun v =>
      remVal W (u.1+v.1,u.2 ::ₘ {v.2})) := by
    apply over_congr
    intro u hu
    apply over_congr
    intro v hv
    obtain ⟨_,h1,h2⟩ := edge_spec hu
    obtain ⟨_,h3,h4⟩ := edge_spec hv
    apply triVal_large W (by rw [Multiset.card_add]; omega) _ (by simp)
    intro t ht
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  rw [hp,hq,he]
  ac_rfl

end StanleyRed.Decoration.Pack
