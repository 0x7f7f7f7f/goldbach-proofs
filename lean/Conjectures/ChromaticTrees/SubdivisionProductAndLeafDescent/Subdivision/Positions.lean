import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Descent

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

variable {b i j : ℕ} {x y a c z : RTree}

theorem stretch_children (b : ℕ) (x : RTree) :
    (stretch b x).children = (x.children.map (stretch b)).map (stick (b-1)) := by
  conv_lhs => rw [← node_children x]
  unfold stretch
  rw [fold_node,children_node]

theorem stick_injective (i : ℕ) : Function.Injective (stick i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    intro x y h
    have he := congrArg children h
    simp only [stick_next,branch,children_node,Multiset.cons_inj_left] at he
    exact ih he

private theorem bag_inj_aux {f : RTree → RTree} {s t : Multiset RTree}
    (hs : ∀ a ∈ s, ∀ y, f a = f y → a = y) (he : s.map f = t.map f) : s = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    have h := congrArg Multiset.card he
    exact (Multiset.card_eq_zero.mp (by simpa using h.symm)).symm
  | cons a s ih =>
    rw [Multiset.map_cons] at he
    have h : f a ∈ t.map f := he ▸ Multiset.mem_cons_self ..
    obtain ⟨y,hy,ey⟩ := Multiset.mem_map.mp h
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hy
    have ha := hs a (by simp) y ey.symm
    subst y
    rw [Multiset.map_cons,Multiset.cons_inj_right] at he
    rw [ih (fun x hx => hs x (by simp [hx])) he]

theorem stretch_injective (b : ℕ) : Function.Injective (stretch b) := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y he
    have h := congrArg children he
    rw [stretch_children,stretch_children,children_node] at h
    have e := bag_inj_aux ih (Multiset.map_injective (stick_injective _) h)
    rw [e,node_children]

theorem stretch_split (h : stretch b z = branch a c) :
    ∃ x y, z = branch x y ∧ a = stretch b x ∧ c = stick (b-1) (stretch b y) := by
  have hm := congrArg children h
  rw [stretch_children,branch,children_node] at hm
  have hc : c ∈ (z.children.map (stretch b)).map (stick (b-1)) :=
    hm.symm ▸ Multiset.mem_cons_self ..
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hc
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hw
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hy
  have hz : z = branch (node s) y := by rw [branch,children_node,← hs,node_children]
  rw [hz,stretch_branch] at h
  have e := congrArg children h
  simp only [branch,children_node,Multiset.cons_inj_right] at e
  exact ⟨node s,y,hz,by rw [← node_children a,← e,node_children],rfl⟩

/-- A root of a subdivided tree is either an original vertex or
one of the b−1 internal points of a specific original edge. -/
inductive Position (b : ℕ) (x : RTree) : RTree → Prop
  | old (z : RTree) : ReRoot x z → Position b x (stretch b z)
  | inner (l r : RTree) (i j : ℕ) : i+j+2=b → ReRoot x (branch l r) →
      Position b x (branch (branch tip (stick i (stretch b l))) (stick j (stretch b r)))

theorem Position.cross {l r : RTree} (h : ReRoot x (branch l r)) (hb : i+j+2=b) :
    Position b x (branch (stick j (stretch b r)) (branch tip (stick i (stretch b l)))) := by
  cases j with
  | zero =>
    rw [stick_zero,← stick_next,show i+1=b-1 by omega,← stretch_branch]
    exact .old _ (h.trans (.move l r))
  | succ j =>
    rw [stick_next,branch_swap tip]
    exact .inner l r (i+1) j (by omega) h

theorem Position.advance (hb : 2 ≤ b) {t : RTree} (h : Position b x t)
    (e : t = branch a c) : Position b x (branch c a) := by
  cases h with
  | old y hy =>
    obtain ⟨l,r,rfl,rfl,rfl⟩ := stretch_split e
    rw [show b-1 = (b-2)+1 by omega,stick_next,branch_swap]
    exact .inner l r 0 (b-2) (by omega) hy
  | inner l r i j hn hr =>
    have he := congrArg children e
    simp only [branch,children_node] at he
    rcases Multiset.cons_eq_cons.mp he with ⟨rfl,h⟩|⟨_,s,h1,h2⟩
    · rw [← node_children a,← h]
      exact Position.cross hr hn
    have hs : s=tip.children := by
      have hk := congrArg Multiset.card h1
      rw [Multiset.card_cons,Multiset.card_cons,Nat.succ.injEq] at hk
      have ht : tip.children = 0 := by simp [tip]
      rw [ht,Multiset.card_zero] at hk
      exact (Multiset.card_eq_zero.mp hk.symm).trans ht.symm
    rw [hs] at h1 h2
    have ec := (Multiset.cons_inj_left _).mp h1
    rw [← ec,← node_children a,h2]
    have hh : ReRoot x (branch r l) := hr.trans (.move l r)
    exact Position.cross hh (by omega : j+i+2=b)

theorem Position.follow (hb : 2 ≤ b) (h : Position b x y) (hr : ReRoot y z) :
    Position b x z := by
  induction hr with
  | refl => exact h
  | move => exact h.advance hb rfl
  | trans _ _ ih jh => exact jh (ih h)

theorem reach_leaf (x y : RTree) : ∃ z, ReRoot (branch x y) (branch tip z) := by
  induction y using branch_ind generalizing x with
  | single => exact ⟨x,.move _ _⟩
  | graft y z _ ih =>
    obtain ⟨w,hw⟩ := ih (branch y x)
    rw [branch_swap y x z] at hw
    exact ⟨w,(ReRoot.move x (branch y z)).trans hw⟩

theorem non_two (x : RTree) : ∃ y, ReRoot x y ∧ y.children.card ≠ 2 := by
  induction x using branch_ind with
  | single => exact ⟨tip,.refl _,by simp [tip]⟩
  | graft x y _ _ =>
    obtain ⟨w,hw⟩ := reach_leaf x y
    exact ⟨_,hw,by simp [branch,tip]⟩

theorem Position.at_original (h : Position b x z) (hn : z.children.card ≠ 2) :
    ∃ y, ReRoot x y ∧ z = stretch b y := by
  cases h with
  | old y hy => exact ⟨y,hy,rfl⟩
  | inner => simp [branch,tip] at hn

theorem stretch_reroot_iff (hb : 2 ≤ b) :
    ReRoot (stretch b x) (stretch b y) ↔ ReRoot x y := by
  refine ⟨?_,stretch_reroot b⟩
  intro h
  obtain ⟨w,hw,hn⟩ := non_two y
  have p : Position b x (stretch b w) :=
    (Position.old x (.refl x)).follow hb (h.trans (stretch_reroot b hw))
  obtain ⟨v,hv,he⟩ := p.at_original (by simpa only [stretch_children,Multiset.card_map] using hn)
  have e := stretch_injective b he
  subst v
  exact hv.trans hw.symm

open Cuts SimpleGraph

variable {V W V' W' : Type} [Fintype V'] [Fintype W']
  {F : SimpleGraph V} {G : SimpleGraph W} {J : SimpleGraph V'} {H : SimpleGraph W'}

theorem IsSubdivision.iso_iff (h : IsSubdivision b F G) (h' : IsSubdivision b J H)
    (hb : 2 ≤ b) : Nonempty (F ≃g J) ↔ Nonempty (G ≃g H) := by
  obtain ⟨_,_,x,hg,hf⟩ := h
  obtain ⟨_,_,y,hh,hj⟩ := h'
  rw [iso_iff_reroot hf hj,iso_iff_reroot hg hh,stretch_reroot_iff hb]

end StanleyRed.Subdivision
