import Mathlib

theorem Conjectures.LanglandsBridges.DanusProjectedComplement : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (A × B) V) (v : V) (p : Module.End ℂ V),
      let L := fun x : V => Submodule.span ℂ (Set.range (fun a : A => ρ (a,1) x))
      let Y := Submodule.span ℂ (Set.range (fun b : B => ρ (1,b) v))
      v ≠ 0 → p v = v →
      (∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g x)) = ⊤) →
      (∀ b : B, Commute p (ρ (1,b))) →
      (∀ a : A, ∃ c : ℂ, p (ρ (a,1) v) = c • v) →
      LinearMap.range p = Y ∧
      (∀ x ∈ Y, p x = x) ∧ p * p = p ∧
      (∀ x ∈ L v, p x = x ↔ ∃ c : ℂ, x = c • v)) := by
  intro A B V _ _ _ _ ρ v p L Y hv hpv hirr hcomm hsc
  have hm : ∀ (g h : A × B) (x : V), ρ g (ρ h x) = ρ (g * h) x := by
    intro g h x; rw [map_mul]; rfl
  have hpc : ∀ b x, p (ρ (1, b) x) = ρ (1, b) (p x) := fun b x => LinearMap.congr_fun (hcomm b).eq x
  have hY : ∀ x ∈ Y, p x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; simp only; rw [hpc, hpv]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul t x _ hx => rw [map_smul, hx]
  have hr : ∀ x, p x ∈ Y := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range fun g => ρ g v) := by rw [hirr v hv]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hy
      simp only
      obtain ⟨c, hc⟩ := hsc a
      rw [show (a, b) = ((1 : A), b) * (a, 1) by simp, ← hm, hpc, hc, map_smul]
      exact Y.smul_mem c (Submodule.subset_span ⟨b, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Y.add_mem hx hy
    | smul t x _ hx => rw [map_smul]; exact Y.smul_mem t hx
  refine ⟨le_antisymm (by rintro _ ⟨x, rfl⟩; exact hr x) fun x hx => ⟨x, hY x hx⟩, hY,
    LinearMap.ext fun x => hY _ (hr x), fun x hx => ⟨fun h => ?_, ?_⟩⟩
  · have : ∀ y ∈ L v, ∃ c : ℂ, p y = c • v := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hsc a
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨c1, h1⟩ := hx; obtain ⟨c2, h2⟩ := hy
        exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
      | smul t x _ hx =>
        obtain ⟨c1, h1⟩ := hx
        exact ⟨t * c1, by rw [map_smul, h1, mul_smul]⟩
    rw [← h]; exact this x hx
  · rintro ⟨c, rfl⟩; rw [map_smul, hpv]
