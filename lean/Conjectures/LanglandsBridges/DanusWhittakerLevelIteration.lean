import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusWhittakerLevelIteration : (by
  classical
  exact
    ∀ (I G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (J K : I → Subgroup G)
      (χ : I → G →* ℂˣ) (L : V →ₗ[ℂ] ℂ) (v : V),
      let good := fun i x => ∀ g ∈ K i, ρ g x = (χ i g).val • x
      let cyc := fun i x => Submodule.span ℂ (Set.range (fun g : ↥(J i) => ρ g.val x))
      (∀ i j, i ≠ j → ∀ g ∈ J i, ∀ h ∈ K j, Commute g h) →
      (∀ i x, L x ≠ 0 → ∃ y ∈ cyc i x, L y ≠ 0 ∧ good i y) →
      L v ≠ 0 → {i | ¬ good i v}.Finite →
      ∃ w ∈ Submodule.span ℂ (Set.range (fun g => ρ g v)), L w ≠ 0 ∧ ∀ i, good i w) := by
  classical
  intro I G V _ _ _ ρ J K χ L v good cyc comm step hv hf
  let S := Submodule.span ℂ (Set.range (fun g => ρ g v))
  have aux (s : Finset I) : ∃ w ∈ S, L w ≠ 0 ∧ ∀ i, i ∈ s ∨ good i v → good i w := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨v, ?_, hv, fun i h => h.resolve_left (notMem_empty _)⟩
      exact Submodule.subset_span ⟨1,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx,lx,gx⟩ := ih
      obtain ⟨y,hy,ly,gy⟩ := step i x lx
      refine ⟨y,?_,ly,?_⟩
      · apply Submodule.span_le.mpr _ hy
        rintro _ ⟨g,rfl⟩
        change ρ g.val x ∈ S
        apply (show S ≤ S.comap (ρ g.val) from ?_) hx
        apply Submodule.span_le.mpr
        rintro _ ⟨a,rfl⟩
        exact Submodule.subset_span ⟨g.val*a,by simp [mul_apply_eq_comp]⟩
      · intro j hj
        by_cases e : i = j
        · subst j; exact gy
        have hj' : good j x := gx j (by simpa [Ne.symm e] using hj)
        intro h hh
        suffices y ∈ LinearMap.ker (ρ h - (χ j h).val • (1 : Module.End ℂ V)) by simpa [LinearMap.mem_ker,sub_eq_zero] using this
        apply Submodule.span_le.mpr _ hy
        rintro _ ⟨g,rfl⟩
        change ρ h (ρ g.val x) - (χ j h).val • ρ g.val x = 0
        rw [sub_eq_zero, ← mul_apply_eq_comp,
          ← map_mul, (comm i j e g.val g.property h hh).eq.symm, map_mul, mul_apply_eq_comp,
          hj' h hh, map_smul]
  obtain ⟨w,hw,lw,gw⟩ := aux hf.toFinset
  exact ⟨w,hw,lw,fun i => gw i (by simp; tauto)⟩
