import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.LeafVariance
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Late
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Triple.Rigidity
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Rigidity

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A one-port tiling equal in U to a uniform decoration on the same
skeleton must already be uniform. -/
noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical
variable {P : Pack} {B : RTree} {k : ℕ}

/-- Edge-side sums together with the total determine every vertex value. -/
theorem vertex_zero (f : RTree → R) (ht : over P.labels f = 0)
    (he : ∀ z ∈ P.edges, over z.2 f = 0) : ∀ A ∈ P.labels, f A = 0 := by
  induction P with
  | atom A =>
    intro z hz
    have hz' : z = A := by simpa [labels] using hz
    simpa [hz',labels,over] using ht
  | join P Q hp hq =>
    have hr : over Q.labels f = 0 := he (P.labels,Q.labels) (by simp [edges])
    have hl : over P.labels f = 0 := by
      rw [labels,over,Multiset.map_add,Multiset.sum_add] at ht
      unfold over at hr
      rwa [hr,add_zero] at ht
    intro z hz
    rcases Multiset.mem_add.mp hz with h|h
    · apply hp hl _ _ h
      intro a ha
      exact he (a.1+Q.labels,a.2)
        (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr
          (.inl (Multiset.mem_map.mpr ⟨a,ha,rfl⟩))))
    apply hq hr _ _ h
    intro a ha
    exact he (P.labels+a.1,a.2)
      (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr
        (.inr (Multiset.mem_map.mpr ⟨a,ha,rfl⟩))))

theorem Comparison.no_early (h : P.Comparison B) (hn : 4 ≤ P.size)
    (a : Peak B k P.labels) (hk : k+k < B.order) :
    ∀ A ∈ P.labels, delta B k A = 0 := by
  have ht := h.first_sum (by omega) a (by omega)
  apply vertex_zero (delta B k) ht
  intro z hz
  have hl : z ∈ P.links := Multiset.mem_add.mpr (.inl hz)
  obtain ⟨he,hs,ht'⟩ := edge_spec hz
  by_cases hr : z.2.card = 1
  · exact h.tip_zero hn hk (Multiset.mem_filter.mpr ⟨hl,hr⟩)
  by_cases hh : z.1.card = 1
  · have hw : z.swap ∈ P.links :=
      Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_,hz,rfl⟩))
    have hd : over z.1 (delta B k) = 0 := h.tip_zero hn hk
      (Multiset.mem_filter.mpr ⟨hw,hh⟩)
    unfold over at hd ht
    rwa [← he,Multiset.map_add,Multiset.sum_add,hd,zero_add] at ht
  exact h.internal a (by omega) (by omega : 2 ≤ z.1.card) (by omega : 2 ≤ z.2.card)
    (link_size hl) (Multiset.mem_filter.mpr ⟨hl,rfl⟩)

theorem Comparison.small (h : P.Comparison B) (hn : 4 ≤ P.size) :
    ∀ A ∈ P.labels, (A.L-B.L).natDegree + (A.L-B.L).natDegree ≤ B.order := by
  have hne : P.labels ≠ 0 := Multiset.card_pos.mp P.size_pos
  obtain ⟨A,ha,hmax⟩ := Multiset.exists_max_image (fun A => (A.L-B.L).natDegree) hne
  have h₁ := degree_le_diff (h.sizes _ ha)
  let u := (A.L-B.L).natDegree
  have hu : u < B.order := h₁
  have hk : u+u ≤ B.order := by
    by_contra! he
    let k := B.order - u
    have hku : B.order-k=u := by unfold k; omega
    have hp : Peak B k P.labels := ⟨h.fit,by rw [hku]; exact hmax⟩
    have hz := h.no_early hn hp (by unfold k; omega) A ha
    rw [delta,hku] at hz
    have hd : A.L-B.L ≠ 0 := by
      intro hd
      have hu' : u = 0 := by unfold u; rw [hd, natDegree_zero]
      omega
    exact (leadingCoeff_ne_zero.mpr hd) hz
  exact fun y hy => (Nat.add_le_add (hmax _ hy) (hmax _ hy)).trans hk

theorem Comparison.large (h : P.Comparison B) (hn : 4 ≤ P.size) :
    ∀ A ∈ P.labels, A = B :=
  late (by omega) h.sizes (h.small hn) (h.whole_near (by omega)).estimate
    (h.leaves_near (by omega)).estimate (h.outer_small (by omega))

theorem size_one (h : P.size = 1) : ∃ A, P = atom A := by
  cases P with
  | atom => exact ⟨_,rfl⟩
  | join P Q =>
    rw [size_join] at h
    have := P.size_pos
    have := Q.size_pos
    omega

theorem size_two (h : P.size = 2) : ∃ A D, P = join (atom A) (atom D) := by
  cases P with
  | atom => simp at h
  | join P Q =>
    rw [size_join] at h
    have := P.size_pos
    have := Q.size_pos
    obtain ⟨A,rfl⟩ := size_one (P:=P) (by omega)
    obtain ⟨D,rfl⟩ := size_one (P:=Q) (by omega)
    exact ⟨A,D,rfl⟩

theorem Comparison.two (h : P.Comparison B) (hn : P.size = 2) :
    ∀ A ∈ P.labels, A = B := by
  obtain ⟨A,D,rfl⟩ := size_two hn
  have ha := h.sizes A (by simp [labels])
  have hd := h.sizes D (by simp [labels])
  obtain ⟨rfl,rfl⟩ := Mirror.direct_edge ha hd h.equal
  simp [labels]

theorem Comparison.triple (h : P.Comparison B) (hn : P.size = 3) :
    ∀ A ∈ P.labels, A = B := by
  cases P with
  | atom => simp at hn
  | join P Q =>
    rw [size_join] at hn
    have := P.size_pos
    have := Q.size_pos
    by_cases hp : P.size = 2
    · obtain ⟨C,A,rfl⟩ := size_two hp
      obtain ⟨D,rfl⟩ := size_one (P:=Q) (by omega)
      have he := Triple.rigid (h.sizes A (by simp [labels])) (h.sizes C (by simp [labels]))
        (h.sizes D (by simp [labels])) h.equal
      simp [labels,he.1,he.2.1,he.2.2]
    obtain ⟨C,D,rfl⟩ := size_two (P:=Q) (by omega)
    obtain ⟨A,rfl⟩ := size_one (P:=P) (by omega)
    have e : (graftR A (graftR C D)).U = (graftR B (graftR B B)).U := h.equal
    rw [(ReRoot.move A _).equal_U, (ReRoot.move B (graftR B B)).equal_U] at e
    have he := Triple.rigid (h.sizes D (by simp [labels])) (h.sizes C (by simp [labels]))
      (h.sizes A (by simp [labels])) e
    simp [labels,he.1,he.2.1,he.2.2]

theorem Comparison.rigid (h : P.Comparison B) (hn : 2 ≤ P.size) :
    ∀ A ∈ P.labels, A = B := by
  by_cases h₂ : P.size = 2
  · exact h.two h₂
  by_cases h₃ : P.size = 3
  · exact h.triple h₃
  exact h.large (by omega)

theorem decorated (h : P.Good B.order) (hn : 2 ≤ P.size)
    (hm : P.flat.U ∈ AlgebraOf B) : P.flat = decorate B P.shape :=
  uniform (Comparison.rigid ⟨h,compare P B h hm⟩ hn)

end StanleyRed.Decoration.Pack
