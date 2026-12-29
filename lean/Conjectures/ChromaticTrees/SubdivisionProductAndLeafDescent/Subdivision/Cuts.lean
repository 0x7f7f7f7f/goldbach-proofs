import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Cuts.RootIso
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Bind

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

abbrev Bag := Multiset ℕ
abbrev State := ℕ × Bag

def tip : RTree := node 0

def branch (x y : RTree) : RTree := node (y ::ₘ x.children)

@[simp] theorem order_tip : tip.order = 1 := by simp [tip]

@[simp] theorem order_branch (x y : RTree) : (branch x y).order = x.order + y.order := by
  have e := order_node x.children
  rw [node_children] at e
  rw [branch,order_node,total_cons,e]
  omega

theorem branch_ind {motive : RTree → Prop} (single : motive tip)
    (graft : ∀ x y, motive x → motive y → motive (branch x y)) (t : RTree) : motive t := by
  induction t using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => exact single
    | cons y s h =>
      have k := graft (node s) y (h (fun x hx => ih x (by simp [hx]))) (ih y (by simp))
      simpa only [branch,children_node] using k

def close (z : State) : Bag := z.1 ::ₘ z.2

def keep (a c : State) : State := (a.1 + c.1, a.2 + c.2)
def drop (a c : State) : State := (a.1, a.2 + close c)

def choices (s : Multiset State) : Multiset State :=
  s.bind (fun a => a ::ₘ {(0,close a)})

def update (s t : Multiset State) : Multiset State :=
  t.bind fun a => (choices s).bind fun c => {a+c}

instance : LeftCommutative update := by
  constructor
  intro s t u
  simp only [update, Multiset.bind_assoc, Multiset.singleton_bind]
  apply Multiset.bind_congr
  intro a _
  rw [Multiset.bind_bind (choices t) (choices s)]
  simp only [add_right_comm a]

/-- Each occurrence corresponds to one set of cut edges.  The first coordinate
is the size of the open component at the root. -/
def cuts : RTree → Multiset State := fold (Multiset.foldr update {(1,0)})

@[simp] theorem cuts_tip : cuts tip = {(1,0)} := by simp [cuts,tip]

theorem cuts_branch (x y : RTree) :
    cuts (branch x y) = (cuts x).bind fun a => (cuts y).bind fun c =>
      keep a c ::ₘ {drop a c} := by
  have e := fold_node (Multiset.foldr update {(1,0)}) x.children
  rw [node_children] at e
  unfold branch cuts
  rw [fold_node,Multiset.map_cons,Multiset.foldr_cons,← e]
  simp only [update,choices,Multiset.bind_assoc,Multiset.cons_bind,Multiset.singleton_bind]
  apply Multiset.bind_congr
  intro a _
  apply Multiset.bind_congr
  intro c _
  rw [Multiset.singleton_add]
  rfl

theorem mem_branch {x y : RTree} {z : State} :
    z ∈ cuts (branch x y) ↔ ∃ a ∈ cuts x, ∃ c ∈ cuts y, z = keep a c ∨ z = drop a c := by
  simp only [cuts_branch,Multiset.mem_bind,Multiset.mem_cons,Multiset.mem_singleton]

theorem valid {x : RTree} {a : State} (h : a ∈ cuts x) :
    0 < a.1 ∧ (∀ i ∈ a.2, 0 < i) ∧ a.1 + a.2.sum = x.order := by
  induction x using branch_ind generalizing a with
  | single =>
    simp only [cuts_tip,Multiset.mem_singleton] at h
    simp [h]
  | graft x y ih jh =>
    obtain ⟨u,hu,v,hv,rfl|rfl⟩ := mem_branch.mp h
    · obtain ⟨p,q,r⟩ := ih hu
      obtain ⟨s,t,w⟩ := jh hv
      refine ⟨Nat.add_pos_left p _,fun i hi => ?_,?_⟩
      · exact (Multiset.mem_add.mp hi).elim (q i) (t i)
      simp only [keep,Multiset.sum_add,order_branch]
      omega
    · obtain ⟨p,q,r⟩ := ih hu
      obtain ⟨s,t,w⟩ := jh hv
      refine ⟨p,fun i hi => ?_,?_⟩
      · rcases Multiset.mem_add.mp hi with l|l
        · exact q i l
        rcases Multiset.mem_cons.mp l with rfl|l
        · exact s
        exact t i l
      simp only [drop,close,Multiset.sum_add,Multiset.sum_cons,order_branch]
      omega

variable {A : Type} [AddCommMonoid A] {x : RTree}

/-- Sum a statistic over edge cuts, retaining multiplicities. -/
def run (x : RTree) (f : State → A) : A := ((cuts x).map f).sum

@[simp] theorem run_tip (f : State → A) : run tip f = f (1,0) := by simp [run]

theorem run_branch (x y : RTree) (f : State → A) :
    run (branch x y) f = run x fun a => run y fun c => f (keep a c) + f (drop a c) := by
  simp only [run,cuts_branch,Multiset.map_bind,Multiset.sum_bind,Multiset.map_cons,
    Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton]

theorem run_congr {f g : State → A} (h : ∀ a ∈ cuts x, f a = g a) : run x f = run x g :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem run_add (x : RTree) (f g : State → A) :
    (run x fun a => f a + g a) = run x f + run x g := Multiset.sum_map_add

theorem run_comm (x y : RTree) (f : State → State → A) :
    (run x fun a => run y fun c => f a c) = run y fun c => run x fun a => f a c :=
  Multiset.sum_map_sum_map _ _

@[simp] theorem run_zero (x : RTree) : (run x fun _ => (0:A)) = 0 := by simp [run]

variable {S : Type} [Semiring S]
theorem run_left (x : RTree) (k : S) (f : State → S) :
    (run x fun a => k * f a) = k * run x f := Multiset.sum_map_mul_left

theorem run_right (x : RTree) (k : S) (f : State → S) :
    (run x fun a => f a * k) = run x f * k := Multiset.sum_map_mul_right

end StanleyRed.Subdivision
