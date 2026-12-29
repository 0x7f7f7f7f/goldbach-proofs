import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Components

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

variable {K : Type} [AddCommMonoid K]

/-- Evaluate a function on exactly n-cut configurations. -/
def gather (P : Pack) (n : ℕ) (f : State → K) :=
  over P.cuts (fun a => if a.2.card = n then f a else 0)

theorem gather_pair (P Q : Pack) (m n : ℕ) (f : State → State → K) :
    (P.gather m fun a => Q.gather n (f a)) =
      over P.cuts (fun a => over Q.cuts fun c =>
        if a.2.card=m ∧ c.2.card=n then f a c else 0) := by
  apply over_congr
  intro a _
  by_cases h : a.2.card=m
  · simp [gather,h]
  simp [over,h]

private theorem split1 (m n : ℕ) (u v : K) :
    (if m+n=1 then u else 0) + (if m+(n+1)=1 then v else 0) =
      (if m=0 ∧ n=0 then v else 0) + ((if m=1 ∧ n=0 then u else 0)
        + if m=0 ∧ n=1 then u else 0) := by
  rcases m with _|_|m <;> rcases n with _|_|n <;> simp
  split_ifs <;> first | omega | simp

private theorem split2 (m n : ℕ) (u v : K) :
    (if m+n=2 then u else 0) + (if m+(n+1)=2 then v else 0) =
      (if m=2 ∧ n=0 then u else 0) + (if m=0 ∧ n=2 then u else 0)
      + (if m=1 ∧ n=1 then u else 0) + (if m=1 ∧ n=0 then v else 0)
      + (if m=0 ∧ n=1 then v else 0) := by
  rcases m with _|_|_|m <;> rcases n with _|_|_|n <;> simp <;> split_ifs <;> first | omega | simp

theorem gather_join0 (P Q : Pack) (f : State → K) :
    (join P Q).gather 0 f = P.gather 0 (fun a => Q.gather 0 fun c => f (keep a c)) := by
  rw [gather_pair,gather,cuts,over_bind]
  apply over_congr
  intro a _
  rw [over_bind]
  apply over_congr
  intro c _
  simp [over,keep,drop,close]

theorem gather_join1 (P Q : Pack) (f : State → K) :
    (join P Q).gather 1 f =
      (P.gather 0 fun a => Q.gather 0 fun c => f (drop a c)) +
      ((P.gather 1 fun a => Q.gather 0 fun c => f (keep a c)) +
       (P.gather 0 fun a => Q.gather 1 fun c => f (keep a c))) := by
  rw [gather_pair,gather_pair,gather_pair,gather,cuts,over_bind]
  simp only [← Multiset.sum_map_add,over]
  apply over_congr
  intro a _
  rw [Multiset.map_bind,Multiset.sum_bind]
  apply over_congr
  intro c _
  simp only [keep,drop,close,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton,Multiset.card_add,Multiset.card_cons]
  exact split1 ..

theorem gather_join2 (P Q : Pack) (f : State → K) :
    (join P Q).gather 2 f =
      (P.gather 2 fun a => Q.gather 0 fun c => f (keep a c)) +
      (P.gather 0 fun a => Q.gather 2 fun c => f (keep a c)) +
      (P.gather 1 fun a => Q.gather 1 fun c => f (keep a c)) +
      (P.gather 1 fun a => Q.gather 0 fun c => f (drop a c)) +
      (P.gather 0 fun a => Q.gather 1 fun c => f (drop a c)) := by
  rw [gather_pair,gather_pair,gather_pair,gather_pair,gather_pair,gather,cuts,over_bind]
  simp only [← Multiset.sum_map_add,over]
  apply over_congr
  intro a _
  rw [Multiset.map_bind,Multiset.sum_bind]
  apply over_congr
  intro c _
  simp only [keep,drop,close,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton,Multiset.card_add,Multiset.card_cons]
  exact split2 ..

theorem gather_zero (P : Pack) (f : State → K) : P.gather 0 f = f (P.labels,0) := by
  induction P generalizing f with
  | atom A => simp [gather,over,labels,cuts]
  | join P Q ih jh =>
    rw [gather_join0,ih,jh]
    simp [keep,labels]

theorem gather_one (P : Pack) (f : State → K) :
    P.gather 1 f = over P.edges (fun z => f (z.1,{z.2})) := by
  induction P generalizing f with
  | atom A => simp [gather,over,edges,cuts]
  | join P Q ih jh =>
    rw [gather_join1,gather_zero,gather_zero,ih,gather_zero,jh,edges]
    simp only [gather_zero,over,Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,
      Multiset.sum_add,Multiset.map_map,Function.comp_def]
    simp [keep,drop,close]

theorem gather_two (P Q : Pack) (f : State → K) :
    (join P Q).gather 2 f =
      (P.gather 2 fun a => f (a.1+Q.labels,a.2)) +
      (Q.gather 2 fun c => f (P.labels+c.1,c.2)) +
      (over P.edges fun u => over Q.edges fun v => f (u.1+v.1,u.2 ::ₘ {v.2})) +
      (over P.edges fun u => f (u.1,u.2 ::ₘ {Q.labels})) +
      (over Q.edges fun v => f (P.labels,v.1 ::ₘ {v.2})) := by
  rw [gather_join2]
  simp only [gather_zero,gather_one,keep,drop,close,Multiset.singleton_add,zero_add,add_zero,
    Multiset.cons_zero]

theorem gather_congr {P : Pack} {n : ℕ} {f g : State → K}
    (h : ∀ a ∈ P.cuts, a.2.card=n → f a = g a) :
    P.gather n f = P.gather n g := by
  apply over_congr
  intro a ha
  by_cases hn : a.2.card=n
  · simp [hn,h _ ha hn]
  simp [hn]

end StanleyRed.Decoration.Pack
