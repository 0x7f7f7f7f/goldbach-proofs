import Mathlib

theorem Conjectures.LanglandsBridges.DanusLocalOrbitRecovery : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (A × B) V) (v : V) (p : Module.End ℂ V),
      let L := fun x : V => Submodule.span ℂ (Set.range (fun a : A => ρ (a,1) x))
      v ≠ 0 → p v = v →
      (∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g x)) = ⊤) →
      (∀ b : B, Commute p (ρ (1,b))) →
      (∀ a : A, ∃ c : ℂ, p (ρ (a,1) v) = c • v) →
      (∀ x, p x ∈ L x) →
      ∀ x ∈ L v, x ≠ 0 →
        (∃ a : A, p (ρ (a,1) x) ≠ 0) ∧ L x = L v) := by
  intro A B V _ _ _ _ ρ v p L hv hpv hirr hcomm hsc hpL x hx hx0
  have hm : ∀ (g h : A × B) (x : V), ρ g (ρ h x) = ρ (g * h) x := by
    intro g h x; rw [map_mul]; rfl
  have hA : ∀ (a a' : A) y, ρ (a, 1) (ρ (a', 1) y) = ρ (a * a', 1) y := by
    intro a a' y; rw [hm]; simp
  have hpc : ∀ b x, p (ρ (1, b) x) = ρ (1, b) (p x) := fun b x => LinearMap.congr_fun (hcomm b).eq x
  have hst : ∀ y z, z ∈ L y → ∀ a : A, ρ (a, 1) z ∈ L y := by
    intro y z hz a
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨a', rfl⟩ := hz; exact Submodule.subset_span ⟨a * a', (hA a a' y).symm⟩
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact (L y).add_mem hu hw
    | smul t u _ hu => rw [map_smul]; exact (L y).smul_mem t hu
  have hle : ∀ y z, z ∈ L y → L z ≤ L y := fun y z hz =>
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hst y z hz a)
  have hself : ∀ y, y ∈ L y := fun y => Submodule.subset_span ⟨1, by
    change ρ (1 : A × B) y = y; simp⟩
  have hex : ∃ a : A, p (ρ (a, 1) x) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h0 : ∀ y ∈ Submodule.span ℂ (Set.range fun g => ρ g x), p y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hy
        simp only
        rw [show (a, b) = ((1 : A), b) * (a, 1) by simp, ← hm, hpc, hn a, map_zero]
      | zero => simp
      | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
      | smul t u _ hu => rw [map_smul, hu, smul_zero]
    have := h0 v (by rw [hirr x hx0]; trivial)
    exact hv (hpv ▸ this)
  refine ⟨hex, le_antisymm (hle v x hx) ?_⟩
  obtain ⟨a, ha⟩ := hex
  have hline : ∀ y ∈ L v, ∃ c : ℂ, p y = c • v := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hsc a
    | zero => exact ⟨0, by simp⟩
    | add u w _ _ hu hw =>
      obtain ⟨c1, h1⟩ := hu; obtain ⟨c2, h2⟩ := hw
      exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
    | smul t u _ hu =>
      obtain ⟨c1, h1⟩ := hu
      exact ⟨t * c1, by rw [map_smul, h1, mul_smul]⟩
  obtain ⟨c, hc⟩ := hline _ (hst v x hx a)
  have hc0 : c ≠ 0 := by rintro rfl; exact ha (by rw [hc, zero_smul])
  have hmem : p (ρ (a, 1) x) ∈ L x := hle x _ (hst x x (hself x) a) (hpL _)
  rw [hc] at hmem
  exact hle x v ((Submodule.smul_mem_iff _ hc0).1 hmem)
