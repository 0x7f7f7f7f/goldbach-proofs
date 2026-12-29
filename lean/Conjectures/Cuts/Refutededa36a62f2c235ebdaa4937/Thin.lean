import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Core

/-
SPDX-License-Identifier: Apache-2.0
The σ-ideal of subsets of Baire space bounded by countably many compacta.
-/

namespace SepDims359
open Set Topology TopologicalSpace

theorem Thin.mono {A B : Set Pt} (h : Thin A) (le : B ⊆ A) : Thin B := by
  obtain ⟨K,c,s⟩ := h
  exact ⟨K,c,le.trans s⟩

theorem thin_compact {A : Set Pt} (c : IsCompact A) : Thin A :=
  ⟨fun _ => A, fun _ => c, subset_iUnion (fun _ : ℕ => A) 0⟩

theorem thin_empty : Thin ∅ := thin_compact isCompact_empty

theorem Thin.union {A B : Set Pt} (h : Thin A) (k : Thin B) : Thin (A ∪ B) := by
  obtain ⟨K,c,s⟩ := h
  obtain ⟨L,d,t⟩ := k
  refine ⟨fun i => K i ∪ L i, fun i => (c i).union (d i), union_subset ?_ ?_⟩
  · exact s.trans (iUnion_mono fun i => subset_union_left)
  · exact t.trans (iUnion_mono fun i => subset_union_right)

theorem thin_all_compacts {I : Type} [Countable I] (F : I → Set Pt)
    (c : ∀ i, IsCompact (F i)) : Thin (⋃ i, F i) := by
  obtain ⟨K,hK⟩ := ((countable_range F).insert (∅ : Set Pt)).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨K, fun n => ?_, iUnion_subset fun i => ?_⟩
  · have h : K n ∈ insert ∅ (range F) := hK.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp h with h | ⟨i,hi⟩
    · rw [h]; exact isCompact_empty
    · rw [← hi]; exact c i
  · obtain ⟨n, hn⟩ := show F i ∈ range K by rw [← hK]; exact Or.inr (mem_range_self _)
    rw [← hn]
    exact subset_iUnion K n

theorem thin_iUnion {I : Type} [Countable I] {F : I → Set Pt}
    (h : ∀ i, Thin (F i)) : Thin (⋃ i, F i) := by
  choose K c s using h
  apply (thin_all_compacts (fun i : I × ℕ => K i.1 i.2) (fun i => c _ _)).mono
  exact iUnion_subset fun i => (s i).trans (iUnion_subset fun j =>
    subset_iUnion (fun x : I × ℕ => K x.1 x.2) (i,j))

theorem not_thin_univ : ¬ Thin univ := by
  rintro ⟨K, c, s⟩
  choose p hp using fun n => ((c n).image (continuous_apply n)).finite_of_discrete.exists_notMem
  obtain ⟨i,hi⟩ := mem_iUnion.mp (s (show p ∈ univ from trivial))
  exact hp i ⟨p,hi,rfl⟩

theorem Thin.large_compl {A : Set Pt} (h : Thin A) : ¬ Thin Aᶜ := by
  intro k
  exact not_thin_univ (by simpa using h.union k)

/-- Delete open sets of small image. Every remaining relatively open set has large
image, as a countable basis suffices to cover the points deleted. -/
theorem large_core {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    (c : Z → Pt) (h : ¬ Thin (range c)) :
    ∃ s : Set Z, IsClosed s ∧ s.Nonempty ∧
      ∀ u : Set s, IsOpen u → u.Nonempty → ¬ Thin ((fun x : s => c x.val) '' u) := by
  let B := {U ∈ countableBasis Z | Thin (c '' U)}
  have cb : B.Countable := (countable_countableBasis Z).mono (fun _ hu => hu.1)
  have : Countable B := cb.to_subtype
  let D := ⋃₀ B
  have opD : IsOpen D := isOpen_sUnion (fun _ hu => (isBasis_countableBasis Z).isOpen hu.1)
  have sd : Thin (c '' D) := by
    apply (thin_iUnion (F := fun i : B => c '' i.val) (fun i => i.property.2)).mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨U,hu⟩,mem_image_of_mem _ hxu⟩
  refine ⟨Dᶜ,opD.isClosed_compl,?_,?_⟩
  · by_contra! e
    apply h
    apply sd.mono
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ D := by simpa using (show x ∉ Dᶜ by rw [e]; simp)
    exact mem_image_of_mem _ hx
  · rintro u ou ⟨x,hx⟩ sm
    obtain ⟨V,ov,rfl⟩ := isOpen_induced_iff.mp ou
    obtain ⟨U,bu,xu,uv⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open
      (show x.val ∈ V from hx) ov
    have hu : U ∈ B := by
      refine ⟨bu,(sd.union sm).mono ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      by_cases yd : y ∈ D
      · exact Or.inl (mem_image_of_mem _ yd)
      · exact Or.inr ⟨⟨y,yd⟩,uv hy,rfl⟩
    exact x.property (mem_sUnion.mpr ⟨U,hu,xu⟩)

end SepDims359