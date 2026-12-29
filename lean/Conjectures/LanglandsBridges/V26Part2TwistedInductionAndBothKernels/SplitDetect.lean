import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitMinimum
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitEvaluation

/-! A minimal lift detected at a single flag. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H V : Type} [NontriviallyNormedField k] [Group H] [AddCommGroup V] [Module ℂ V]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n} {α : Fin n → ℂ}
  {ρ : H →* Module.End ℂ V} {W : Submodule ℂ (H → ℂ)} {p : (H → ℂ) →ₗ[ℂ] V}

lemma minimal_lift (s : Scale k q ord π) (d : Presents g q ord α ρ W p)
    {v : V} (hv : v ≠ 0) :
    ∃ (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) (u : H → ℂ),
      u ∈ W ∧ p u ≠ 0 ∧ Fixed (plus s g x r hr) u ∧
      ∀ y t (ht : 0 ≤ t) w, w ∈ W → p w ≠ 0 → Fixed (plus s g y t ht) w → r ≤ t := by
  let P := fun (x : Fin n → ℝ) (r : ℝ) =>
    ∃ u ∈ W, p u ≠ 0 ∧ ∀ a, Deep ord x r (g a - 1) → Deep ord x r (g a⁻¹ - 1) → rt a u = u
  have hP : ∀ x r y t, Refines x r y t → P y t → P x r := by
    rintro x r y t h ⟨u, hu, hp, hf⟩
    refine ⟨u, hu, hp, fun a h₁ h₂ => hf a ?_ ?_⟩
    · exact fun i j hn => h _ _ _ (h₁ i j hn)
    · exact fun i j hn => h _ _ _ (h₂ i j hn)
  obtain ⟨u₀, hu₀, he⟩ := d.onto v
  obtain ⟨r₀, hr₀, hf⟩ := smooth_fixed s (d.induced u₀ hu₀).2
  have h₀ : P 0 r₀ := ⟨u₀, hu₀, he.symm ▸ hv, fun a h₁ h₂ => hf a ⟨h₁, h₂⟩⟩
  obtain ⟨x, r, hr, ⟨u, hu, hp, hx⟩, hm⟩ := minimum_depth P hP ⟨0, r₀, hr₀, h₀⟩
  refine ⟨x, r, hr, u, hu, hp, fun a ha => hx a ha.1 ha.2, ?_⟩
  exact fun y t ht w hw hp' hfix =>
    hm y t ht ⟨w, hw, hp', fun a h₁ h₂ => hfix a ⟨h₁, h₂⟩⟩

/-- At a single evaluation h the subgroup below is determined entirely by
the two matrix filtrations. -/
def atFlag (g : H →* Mat k n) (J : Subgroup H) (h a : H) : Prop :=
  ∃ b c, Bunit g b ∧ c ∈ J ∧ h*a = b*h*c

lemma atFlag.eval (s : Scale k q ord π) {J : Subgroup H} {h a : H}
    (he : atFlag g J h a) {u : H → ℂ} (hu : PS g q ord α u) (hf : Fixed J u) :
    u (h*a) = u h := by
  obtain ⟨b, c, hb, hc, he⟩ := he
  rw [he, mul_assoc, hu.unit s hb]
  exact congrFun (hf c hc) h

/-- Any nonzero subquotient admits a minimal-depth lift whose symmetries can
be tested entirely at one flag h. No finite-length hypothesis is needed. -/
theorem detecting_lift [LocallyCompactSpace k] (s : Scale k q ord π)
    (d : Presents g q ord α ρ W p) {v : V} (hv : v ≠ 0) :
    ∃ (x : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r) (u : H → ℂ) (h : H),
      u ∈ W ∧ p u ≠ 0 ∧
      (∀ a ∈ level s g x, atFlag g (plus s g x r hr) h a → rt a u = u) ∧
      ∀ y t (ht : 0 ≤ t) w, w ∈ W → p w ≠ 0 → Fixed (plus s g y t ht) w → r ≤ t := by
  obtain ⟨x, r, hr, u, hu, hp, hf, hm⟩ := minimal_lift s d hv
  let K := level s g x
  let O := orbit K u
  let _ : Fintype ↥O := (finite_level_orbit s (d.induced _ hu).2 x).fintype
  have ho : u ∈ O := ⟨1, rt_one u⟩
  have hw : ∀ y ∈ O, y ∈ W := by
    rintro _ ⟨a, rfl⟩
    exact (d.stable _ hu a.val).1
  have hc : ∀ y ∈ O, Fixed (plus s g x r hr) y := by
    rintro _ ⟨a, rfl⟩ b hb
    have ha := (level s g x).inv_mem a.property
    have h := level_conj_plus ha hb
    rw [inv_inv] at h
    rw [← rt_mul, show b * a.val = a.val * (a.val⁻¹*b*a.val) by simp [mul_assoc],
      rt_mul, hf _ h]
  obtain ⟨h, hh⟩ := packet_nonzero O p ho hp
  refine ⟨x, r, hr, packet O h, h, packet_mem O W hw h, hh, ?_, hm⟩
  intro a ha he
  exact packet_fixed K u h ha fun y hy => he.eval s (d.induced y (hw y hy)) (hc y hy)

end LiuSplit
