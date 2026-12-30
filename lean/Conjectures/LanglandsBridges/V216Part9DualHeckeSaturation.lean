import Mathlib

theorem Conjectures.LanglandsBridges.V216Part9DualHeckeSaturation : (by
  classical
  exact
    ∀ (V I : Type) [AddCommGroup V] [Module ℂ V]
      (J : I → Type) [∀ i, Fintype (J i)]
      (d : I → I) (e : ∀ i, J i ≃ J (d i))
      (H : ∀ i, Submodule ℂ V → Submodule ℂ (J i → V))
      (T : ∀ i j, Submodule ℂ (J j → V) → Submodule ℂ (J j → J i → V))
      (U : Submodule ℂ V),
      let pr := fun i (a : J i) => LinearMap.proj (R := ℂ) (φ := fun _ : J i => V) a
      let S := ⨆ j, ⨆ a, (H j U).map (pr j a)
      (∀ i, H i S = ⨆ j, ⨆ a, H i ((H j U).map (pr j a))) →
      (∀ i j A a, H i (A.map (pr j a)) =
        (T i j A).map (LinearMap.proj (R := ℂ) (φ := fun _ : J j => J i → V) a)) →
      (∀ i j, ∃ l, ∃ r : J j × J i ≃ J l, ∀ z ∈ T i j (H j U),
        ∃ y ∈ H l U, ∀ a b, z a b = y (r (a,b))) →
      (∀ i, Monotone (H i)) →
      (∀ i, ∀ v ∈ S, (fun a b => if a = e i b then v else 0) ∈ T i (d i) (H (d i) S)) →
      ∀ i, H i S = Submodule.pi Set.univ (fun _ : J i => S)) := by
  classical
  intro V I _ _ J _ d e H T U pr S hs ht hl hm hd
  have hle (i) : H i S ≤ Submodule.pi Set.univ (fun _ : J i => S) := by
    rw [hs]
    apply iSup_le
    intro j
    apply iSup_le
    intro a
    rw [ht]
    rintro _ ⟨z,hz,rfl⟩ b _
    obtain ⟨l,r,hr⟩ := hl i j
    obtain ⟨y,hy,he⟩ := hr z hz
    change z a b ∈ S
    rw [he]
    exact (show (H l U).map (pr l (r (a,b))) ≤ S from (le_iSup (fun a => (H l U).map (pr l a)) (r (a,b))).trans (le_iSup (fun j => ⨆ a, (H j U).map (pr j a)) l)) (show y (r (a,b)) ∈ (H l U).map (pr l (r (a,b))) from ⟨y,hy,rfl⟩)
  intro i
  refine le_antisymm (hle i) ?_
  intro x hx
  have h (b : J i) : (fun j => if e i b = e i j then x b else 0) ∈ H i S := by
    have hsub : (H (d i) S).map (pr (d i) (e i b)) ≤ S := by
      rintro _ ⟨y,hy,rfl⟩
      exact hle _ hy _ trivial
    apply hm i hsub
    rw [ht]
    exact ⟨_,hd i (x b) (hx b trivial),rfl⟩
  have he : x = ∑ b : J i, (fun j => if e i b = e i j then x b else 0) := by
    ext j
    simp [Finset.sum_apply]
  rw [he]
  exact (H i S).sum_mem fun b _ => h b
