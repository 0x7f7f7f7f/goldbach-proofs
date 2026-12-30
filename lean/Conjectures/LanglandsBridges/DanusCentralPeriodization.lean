import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralPeriodization : (by
  classical
  exact
    ∀ (E L A X : Type) [Group E] [Group L] [Group A] [MeasurableSpace X]
      (d : E →* A) (z : L →* E) (f : E → ℂ)
      (μ : MeasureTheory.Measure X) (u : X → E),
      Function.Injective (d.comp z) → (∀ l x, Commute (z l) x) →
      (∀ x, f x ≠ 0 → d x = 1) → (∀ t, d (u t) = 1) →
      (∀ x, MeasureTheory.Integrable (fun t => f (u t*x)) μ ∧
        (∫ t, f (u t*x) ∂μ) = 0) →
      let F := fun x => ∑ᶠ l, f (z l*x)
      (∀ l x, F (z l*x) = F x) ∧ (∀ x ∈ d.ker, F x = f x) ∧
      ∀ x, MeasureTheory.Integrable (fun t => F (u t*x)) μ ∧
        (∫ t, F (u t*x) ∂μ) = 0) := by
  intro E L A X _ _ _ _ d z f μ u hinj hc hf hu hint F
  classical
  have huniq : ∀ (x : E) (l l' : L), d (z l * x) = 1 → d (z l' * x) = 1 → l = l' := by
    intro x l l' h h'
    apply hinj
    simp only [map_mul] at h h'
    exact mul_right_cancel (h.trans h'.symm)
  have hF : ∀ x l, d (z l * x) = 1 → F x = f (z l * x) := by
    intro x l hl
    exact finsum_eq_single _ l fun l' hl' => by
      by_contra h; exact hl' (huniq x l' l (hf _ h) hl)
  have hF0 : ∀ x, (¬ ∃ l, d (z l * x) = 1) → F x = 0 := by
    intro x hx
    exact finsum_eq_zero_of_forall_eq_zero fun l => by
      by_contra h; exact hx ⟨l, hf _ h⟩
  refine ⟨fun l x => ?_, fun x hx => ?_, fun x => ?_⟩
  · change ∑ᶠ l', f (z l' * (z l * x)) = ∑ᶠ l', f (z l' * x)
    simp only [← mul_assoc, ← map_mul]
    exact finsum_comp_equiv (Equiv.mulRight l) (f := fun l' => f (z l' * x))
  · rw [hF x 1 (by simpa using hx)]; simp
  · by_cases hx : ∃ l, d (z l * x) = 1
    · obtain ⟨l, hl⟩ := hx
      have e : (fun t => F (u t * x)) = fun t => f (u t * (z l * x)) := by
        funext t
        rw [hF _ l (by rw [map_mul, map_mul, hu, one_mul, ← map_mul, hl]), ← mul_assoc,
          (hc l (u t)).eq, mul_assoc]
      rw [e]; exact hint _
    · have e : (fun t => F (u t * x)) = fun _ => 0 := by
        funext t
        refine hF0 _ fun ⟨l, hl⟩ => hx ⟨l, ?_⟩
        rwa [map_mul, map_mul, hu, one_mul, ← map_mul] at hl
      rw [e]; simp
