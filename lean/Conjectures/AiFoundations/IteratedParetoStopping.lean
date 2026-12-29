import Mathlib

theorem Conjectures.AiFoundations.IteratedParetoStopping : (by
  classical
  exact ∀ (X I : Type) [PartialOrder X] (K : Finset I) (f : I → X → X) (g : X → X)
    (S : ℕ → Finset X) (t : ℕ), Monotone g →
    (∀ i ∈ K, Monotone (f i)) → (∀ i ∈ K, ∀ x, f i (g x) = g (f i x)) →
    let D := fun A : Finset X => A.filter (fun x => ∀ y ∈ A, x ≤ y → y ≤ x)
    let step := fun A : Finset X => K.biUnion (fun i => A.image (f i))
    (∀ n, S (n+1) = D (step (S n))) → S (t+1) = D ((S t).image g) →
    ∀ n, S (t+n+1) = D ((S t).image (g^[n+1]))) := by
  classical
  intro X I inst K f g S t hg hf hcomm D step hS ht n
  have down (A : Finset X) (x : X) (hx : x ∈ A) : ∃ y ∈ D A, x ≤ y := by
    let L := fun z : X => A.filter (fun w => w ≤ z)
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (A.filter (fun z => x ≤ z))
      (fun z => (L z).card) ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
    obtain ⟨hyA, hxy⟩ := Finset.mem_filter.mp hy
    refine ⟨y, Finset.mem_filter.mpr ⟨hyA, ?_⟩, hxy⟩
    intro z hz hyz
    have he : L y = L z := by
      apply Finset.eq_of_subset_of_card_le _ (hmax z (Finset.mem_filter.mpr ⟨hz, hxy.trans hyz⟩))
      intro w hw
      obtain ⟨hwA, hwy⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwA, hwy.trans hyz⟩
    have hz' : z ∈ L y := he.symm ▸ (show z ∈ L z from Finset.mem_filter.mpr ⟨hz, le_rfl⟩)
    exact (Finset.mem_filter.mp hz').2
  have prune (A B : Finset X) (hsub : B ⊆ A) (hcov : ∀ x ∈ A, ∃ y ∈ B, x ≤ y) :
      D B = D A := by
    ext x
    simp only [D, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hm⟩
      refine ⟨hsub hx, ?_⟩
      intro y hy hxy
      obtain ⟨z, hz, hyz⟩ := hcov y hy
      exact hyz.trans (hm z hz (hxy.trans hyz))
    · rintro ⟨hx, hm⟩
      obtain ⟨z, hz, hxz⟩ := hcov x hx
      exact ⟨(le_antisymm hxz (hm z (hsub hz) hxz)).symm ▸ hz, fun y hy => hm y (hsub hy)⟩
  have ps (A : Finset X) : D (step (D A)) = D (step A) := by
    apply prune _ _ (Finset.biUnion_mono fun i _ => Finset.image_mono (f i) (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨y, hy, hzy⟩ := down A z hz
    exact ⟨f i y, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hy⟩, hf i hi hzy⟩
  have pg (A : Finset X) (m : ℕ) : D ((D A).image (g^[m])) = D (A.image (g^[m])) := by
    apply prune _ _ (Finset.image_mono _ (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, hzy⟩ := down A z hz
    exact ⟨_, Finset.mem_image_of_mem _ hy, hg.iterate m hzy⟩
  have commute (A : Finset X) (m : ℕ) : step (A.image (g^[m])) = (step A).image (g^[m]) := by
    unfold step
    rw [Finset.biUnion_image]
    apply Finset.biUnion_congr rfl
    intro i hi
    rw [Finset.image_image, Finset.image_image]
    have hc : Function.Commute (f i) g := hcomm i hi
    exact congrArg (fun h => A.image h) (funext (hc.iterate_right m))
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    rw [← Nat.add_assoc, hS (t+n+1), ih, ps, commute, ← pg, ← hS t, ht, pg,
      Finset.image_image, ← Function.iterate_succ]

