import Mathlib

theorem Conjectures.LanglandsBridges.DanusCommutingOrbitPairing : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (A × B) V) (v : V),
      let L := fun x : V => Submodule.span ℂ (Set.range (fun a : A => ρ (a,1) x))
      let Y := Submodule.span ℂ (Set.range (fun b : B => ρ (1,b) v))
      Submodule.span ℂ (Set.range (fun g => ρ g v)) = ⊤ →
      ∃ m : ↥(L v) →ₗ[ℂ] ↥Y →ₗ[ℂ] V,
        (∀ (x : ↥(L v)) (y : ↥Y) (a : A) (b : B),
          x.val = ρ (a,1) v → y.val = ρ (1,b) v → m x y = ρ (a,b) v) ∧
        Function.Surjective (TensorProduct.lift m)) := by
  intro A B V _ _ _ _ ρ v L Y htop
  have hm : ∀ (g h : A × B) (x : V), ρ g (ρ h x) = ρ (g * h) x := by
    intro g h x; rw [map_mul]; rfl
  have hAB : ∀ a b, ρ (a, 1) (ρ (1, b) v) = ρ (a, b) v := by intro a b; rw [hm]; simp
  have hBA : ∀ a b, ρ (1, b) (ρ (a, 1) v) = ρ (a, b) v := by intro a b; rw [hm]; simp
  let E : (A →₀ ℂ) →ₗ[ℂ] Module.End ℂ V := Finsupp.linearCombination ℂ fun a => ρ (a, 1)
  let F : (A →₀ ℂ) →ₗ[ℂ] ↥(L v) :=
    ((LinearMap.applyₗ v).comp E).codRestrict (L v) fun f => by
      change E f v ∈ L v
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, LinearMap.add_apply]; exact (L v).add_mem hf hg
      | single a c =>
        simp only [E, Finsupp.linearCombination_single, LinearMap.smul_apply]
        exact (L v).smul_mem c (Submodule.subset_span ⟨a, rfl⟩)
  have hF : ∀ f, (F f).val = E f v := fun _ => rfl
  have hFs : Function.Surjective F := by
    rintro ⟨x, hx⟩
    have : ∃ f, E f v = x := by
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨a, rfl⟩ := hy; exact ⟨Finsupp.single a 1, by simp [E]⟩
      | zero => exact ⟨0, by simp⟩
      | add u w _ _ hu hw =>
        obtain ⟨f, rfl⟩ := hu; obtain ⟨g, rfl⟩ := hw; exact ⟨f + g, by simp⟩
      | smul t u _ hu => obtain ⟨f, rfl⟩ := hu; exact ⟨t • f, by simp⟩
    obtain ⟨f, hf⟩ := this
    exact ⟨f, Subtype.ext hf⟩
  have hcomm : ∀ f b y, E f (ρ (1, b) y) = ρ (1, b) (E f y) := by
    intro f b y
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | single a c =>
      simp only [E, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul, hm]
      simp
  have hwd : ∀ f g, F f = F g → ∀ y ∈ Y, E f y = E g y := by
    intro f g hfg y hy
    have h0 : E f v = E g v := congrArg Subtype.val hfg
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; simp only; rw [hcomm, hcomm, h0]
    | zero => simp
    | add u w _ _ hu hw => rw [map_add, map_add, hu, hw]
    | smul t u _ hu => rw [map_smul, map_smul, hu]
  let sec : ↥(L v) → A →₀ ℂ := Function.surjInv hFs
  have hsec : ∀ x, F (sec x) = x := Function.surjInv_eq hFs
  let m : ↥(L v) →ₗ[ℂ] ↥Y →ₗ[ℂ] V :=
    LinearMap.mk₂ ℂ (fun x y => E (sec x) y.val)
      (fun x1 x2 y => by
        rw [hwd _ (sec x1 + sec x2) (by rw [hsec, map_add, hsec, hsec]) _ y.2]; simp)
      (fun t x y => by
        rw [hwd _ (t • sec x) (by rw [hsec, map_smul, hsec]) _ y.2]; simp)
      (fun x y1 y2 => by simp)
      (fun t x y => by simp)
  have hmv : ∀ (x : ↥(L v)) (y : ↥Y) (a : A) (b : B),
      x.val = ρ (a, 1) v → y.val = ρ (1, b) v → m x y = ρ (a, b) v := by
    intro x y a b hx hy
    change E (sec x) y.val = _
    rw [hy, hcomm, ← hF, hsec, hx, hBA]
  refine ⟨m, hmv, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← htop, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  let x : ↥(L v) := ⟨ρ (a, 1) v, Submodule.subset_span ⟨a, rfl⟩⟩
  let y : ↥Y := ⟨ρ (1, b) v, Submodule.subset_span ⟨b, rfl⟩⟩
  exact ⟨TensorProduct.tmul ℂ x y, hmv x y a b rfl rfl⟩
