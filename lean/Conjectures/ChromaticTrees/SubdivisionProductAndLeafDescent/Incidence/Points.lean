import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence.Gather

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

variable {K : Type} [AddCommMonoid K]

theorem point_card {a z : State} (h : z ∈ point (close a)) : z.2.card = a.2.card := by
  obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp h
  change ((close a).erase s).card = a.2.card
  rw [Multiset.card_erase_of_mem hs]
  simp [close]

theorem marked_layer (P : Pack) (n : ℕ) (f : State → K) :
    over (P.marked.filter (fun z => z.2.card = n)) f =
      P.gather n (fun a => over (point (close a)) f) := by
  rw [marked,Multiset.filter_bind,over_bind]
  apply over_congr
  intro a _
  by_cases hn : a.2.card=n
  · rw [ite_eq_left hn]
    exact congrArg (fun s => over s f) (Multiset.filter_eq_self.mpr fun z hz =>
      (point_card hz).trans hn)
  have he : (point (close a)).filter (fun z => z.2.card = n) = 0 :=
    Multiset.filter_eq_nil.mpr fun z hz h => hn ((point_card hz).symm.trans h)
  simp [he,hn,over]

theorem point_pair (u v : Bag) :
    point (u ::ₘ {v}) = (u, {v}) ::ₘ {(v,{u})} := by
  simp only [point,Multiset.map_cons,Multiset.map_singleton,Multiset.erase_cons_head]
  rw [Multiset.erase_cons_tail_of_mem (show v ∈ ({v} : Multiset Bag) by simp)]
  simp

theorem marked_zero (P : Pack) :
    P.marked.filter (fun z => z.2.card = 0) = {(P.labels,0)} := by
  have h := marked_layer P 0 (fun z => ({z} : Multiset State))
  rw [gather_zero] at h
  simpa [over,close,point,Multiset.sum_map_singleton] using h

theorem marked_one (P : Pack) :
    P.marked.filter (fun z => z.2.card = 1) = P.links.map (fun z => (z.1, {z.2})) := by
  have h := marked_layer P 1 (fun z => ({z} : Multiset State))
  rw [gather_one] at h
  simp only [over,Multiset.sum_map_singleton,close,point_pair] at h
  rw [h,links,Multiset.map_add,Multiset.map_map]
  induction P.edges using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih,Function.comp_def,
      Multiset.cons_add,Multiset.add_cons,Multiset.singleton_add,Prod.fst_swap,Prod.snd_swap]
    rw [Multiset.cons_swap]

theorem filter_over {ι : Type} (s : Multiset ι) (p : ι → Prop) [DecidablePred p] (f : ι → K) :
    over (s.filter p) f = over s (fun a => if p a then f a else 0) := by
  rw [Multiset.filter_eq_bind,over_bind]
  apply over_congr
  intro a _
  by_cases h : p a <;> simp [h,over]

def triVal (W : Bag → R[X]) (a : State) :=
  over (point (close a)) (fun z => if z.2.sum.card = 2 then W z.1 else 0)

theorem triple_eval (P : Pack) (W : Bag → R[X]) : over P.triple W = P.gather 2 (triVal W) := by
  have he : P.marked.filter (fun z => z.2.card=2 ∧ z.2.sum.card=2) =
      (P.marked.filter (fun z => z.2.card=2)).filter (fun z => z.2.sum.card=2) := by
    rw [Multiset.filter_filter]
    simp [and_comm]
  rw [triple,over_map,he,filter_over,marked_layer]
  rfl

theorem triVal_pair (W : Bag → R[X]) (u v w : Bag) :
    triVal W (u,v ::ₘ {w}) = (if v.card + w.card=2 then W u else 0)
      + ((if u.card + w.card=2 then W v else 0) + (if u.card + v.card=2 then W w else 0)) := by
  have e1 := Multiset.erase_cons_tail_of_mem (b:=u)
    (show v ∈ v ::ₘ ({w} : Multiset Bag) by simp)
  have e2 := Multiset.erase_cons_tail_of_mem (b:=u)
    (show w ∈ v ::ₘ ({w} : Multiset Bag) by simp)
  have e3 := Multiset.erase_cons_tail_of_mem (b:=v)
    (show w ∈ ({w} : Multiset Bag) by simp)
  simp only [triVal,over,point,close,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton,e1,e2,e3,Multiset.erase_cons_head]
  simp

end StanleyRed.Decoration.Pack
