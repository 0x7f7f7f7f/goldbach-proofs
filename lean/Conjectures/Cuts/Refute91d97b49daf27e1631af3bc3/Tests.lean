import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Support

/-
SPDX-License-Identifier: Apache-2.0

Passing from individual countable tests to arbitrary open tests on a
finite product of metrizable layers. The point p is fixed before the
product and its open test are chosen.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace

theorem Stable.weaken {p : K} {x : Y} {A B : Set Y}
    (h : Stable p x A) (s : A ⊆ B) : Stable p x B := by
  obtain ⟨m,t⟩ := h
  exact ⟨m,t.mono fun _ h y e f => s (h y e f)⟩

theorem Stable.both {p : K} {x : Y} {A B : Set Y}
    (a : Stable p x A) (b : Stable p x B) : Stable p x (A ∩ B) := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  refine ⟨max i j,?_⟩
  filter_upwards [a,b] with z h k y e f
  exact ⟨h y e (f.restrict (le_max_left ..)), k y e (f.restrict (le_max_right ..))⟩

theorem Stable.finite {ι : Type} {p : K} {x : Y} {A : ι → Set Y}
    {s : Finset ι} (h : ∀ i ∈ s, Stable p x (A i)) :
    Stable p x (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0,Eventually.of_forall fun _ _ _ _ => ?_⟩
    simp
  | @insert i s _ ih =>
    have hi := h i (Finset.mem_insert_self ..)
    have hs := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    apply (hi.both hs).weaken
    intro y hy
    refine mem_iInter₂.mpr fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | u
    · exact hy.1
    · exact mem_iInter₂.mp hy.2 j u

structure Tested (p : K) (A : Set Y) {T : Type} [TopologicalSpace T]
    (f : Y → T) : Prop where
  miss (x : Y) : x ∉ A → Stable p x Aᶜ
  localize (x : Y) (V : Set T) : IsOpen V → f x ∈ V → Stable p x (Aᶜ ∪ f ⁻¹' V)

theorem all_tests (W : ℕ → Type) [∀ n, TopologicalSpace (W n)]
    (f : Y → ∀ n, W n) (cf : Continuous f)
    (M : ∀ n, ℕ → Set (W n)) (cl : ∀ n k, IsClosed (M n k))
    (met : ∀ n k, MetrizableSpace (M n k)) :
    ∃ p : K, ∀ n k, Tested p ((fun x => f x n) ⁻¹' M n k) (fun x => f x n) := by
  classical
  obtain ⟨N⟩ := has_network
  let q (n : ℕ) (x : Y) := f x n
  have cq (n : ℕ) : Continuous (q n) := (continuous_apply n).comp cf
  let := met
  choose D ct op use using fun n k => Net.layer_tests N (q n) (cq n) (M n k)
  let F (n k : ℕ) := q n ⁻¹' M n k
  let B := ⋃ n, ⋃ k, insert (F n k)ᶜ (D n k)
  have cb : B.Countable :=
    countable_iUnion fun n => countable_iUnion fun k => (ct n k).insert _
  have ob : ∀ V ∈ B, IsOpen V := by
    intro V hv
    obtain ⟨n,k,h⟩ := mem_iUnion₂.mp hv
    rcases h with rfl | h
    · exact ((cl n k).preimage (cq n)).isOpen_compl
    · exact op n k V h
  obtain ⟨p,hp⟩ := fresh B cb ob
  refine ⟨p,fun n k => ?_⟩
  have miss (x : Y) (hx : x ∉ F n k) : Stable p x (F n k)ᶜ :=
    hp _ (mem_iUnion₂.mpr ⟨n,k,mem_insert _ _⟩) _ hx
  refine ⟨miss, fun x V vo xv => ?_⟩
  by_cases h : x ∈ F n k
  · obtain ⟨U,hu,xu,w⟩ := use n k V vo x h xv
    apply (hp U (mem_iUnion₂.mpr ⟨n,k,mem_insert_of_mem _ hu⟩) x xu).weaken
    exact fun y hy => or_iff_not_imp_left.mpr fun hn => w y hy (not_not.mp hn)
  · exact (miss x h).weaken subset_union_left

theorem product_tests {ι : Type} [Fintype ι] {p : K}
    {W : ι → Type} [∀ i, TopologicalSpace (W i)] (g : Y → ∀ i, W i)
    (A : ι → ℕ → Set Y) (cover : ∀ i y, ∃ k, y ∈ A i k)
    (tests : ∀ i k, Tested p (A i k) (fun x => g x i)) :
    ∃ F : ℕ → Set Y, (∀ y, ∃ n, y ∈ F n) ∧ ∀ n, Tested p (F n) g := by
  classical
  obtain ⟨e,onto⟩ := exists_surjective_nat (ι → ℕ)
  let F (n : ℕ) := ⋂ i, A i (e n i)
  refine ⟨F,fun y => ?_,fun n => ?_⟩
  · choose k hk using fun i => cover i y
    obtain ⟨n,rfl⟩ := onto k
    exact ⟨n,mem_iInter.mpr hk⟩
  · constructor
    · intro x hx
      obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr hx)
      exact ((tests i _).miss x hi).weaken (compl_subset_compl.mpr (iInter_subset ..))
    · intro x V vo xv
      obtain ⟨s,v,h,sub⟩ := isOpen_pi_iff.mp vo _ xv
      let B (i : ι) := (A i (e n i))ᶜ ∪ (fun y => g y i) ⁻¹' v i
      have t : ∀ i ∈ s, Stable p x (B i) :=
        fun i hi => (tests i _).localize x _ (h i hi).1 (h i hi).2
      apply (Stable.finite t).weaken
      intro y hy
      apply or_iff_not_imp_left.mpr
      intro hn
      have yh : y ∈ F n := not_not.mp hn
      apply sub (a := g y)
      intro i hi
      exact (mem_iInter₂.mp hy i hi).resolve_left
        (not_not.mpr (mem_iInter.mp yh i))

end SplitGraph
