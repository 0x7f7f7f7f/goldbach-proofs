import Conjectures.SampleCompression.QuadraticBound.BrouwerCube
import Conjectures.SampleCompression.QuadraticBound.ActivationPrices

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ActivationPrices

theorem cube_fixed {I : Type*} [Fintype I] (F : (I → ℝ) → (I → ℝ))
    (cont : Continuous F) (maps : ∀ u i, 0 ≤ F u i ∧ F u i ≤ 1) :
    ∃ u, F u = u := by
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let read (u : @unit_cube n) := fun i => u.val (e i)
  let applyF (u : @unit_cube n) : @unit_cube n :=
    ⟨fun j => F (read u) (e.symm j), fun j => (maps (read u) (e.symm j)).1,
      fun j => (maps (read u) (e.symm j)).2⟩
  have hr : Continuous read := continuous_pi (fun i =>
    (continuous_apply (e i)).comp continuous_subtype_val)
  have hc : Continuous applyF := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun j => (continuous_apply (e.symm j)).comp (cont.comp hr))
  obtain ⟨u,hu⟩ := fixed_point_unit_cube (n := n) ⟨applyF,hc⟩
  change applyF u = u at hu
  refine ⟨read u, ?_⟩
  funext i
  have hi := congrArg (fun x : @unit_cube n => x.val (e i)) hu
  change F (read u) (e.symm (e i)) = read u i at hi
  rwa [e.symm_apply_apply] at hi

variable {A X Ω : Type*} [Fintype A] [Fintype X] [Fintype Ω]

theorem profile_fixed {π : A → ℝ} {D : ℝ}
    (lower : ∀ a, 0 < D * π a)
    (F : Profile A X Ω → Profile A X Ω) (cont : Continuous F)
    (maps : ∀ z, InBox π D (F z)) :
    ∃ z, F z = z := by
  let unpack (u : A ⊕ (Ω × X) → ℝ) : Profile A X Ω :=
    (fun a => u (.inl a), fun ω x => u (.inr (ω,x)))
  let pack (z : Profile A X Ω) : A ⊕ (Ω × X) → ℝ :=
    Sum.elim z.1 (fun b => z.2 b.1 b.2)
  have hu : Continuous unpack :=
    (continuous_pi (fun a => continuous_apply (Sum.inl a))).prodMk
      (continuous_pi (fun ω => continuous_pi (fun x => continuous_apply (Sum.inr (ω,x)))))
  have hp : Continuous pack := by
    apply continuous_pi
    rintro (a | ⟨ω,x⟩)
    · exact (continuous_apply a).comp continuous_fst
    · exact (continuous_apply x).comp ((continuous_apply ω).comp continuous_snd)
  have hm (u : A ⊕ (Ω × X) → ℝ) (i) :
      0 ≤ pack (F (unpack u)) i ∧ pack (F (unpack u)) i ≤ 1 := by
    rcases i with a | ⟨ω,x⟩
    · have ha := (maps (unpack u)).1 a
      exact ⟨(lower a).le.trans ha.1,ha.2.trans (by norm_num)⟩
    · exact (maps (unpack u)).2 ω x
  obtain ⟨u, h⟩ := cube_fixed (pack ∘ F ∘ unpack) (hp.comp (cont.comp hu)) hm
  exact ⟨unpack u, congrArg unpack h⟩

theorem fixed_update [DecidableEq X]
    {D : ℝ} {π : A → ℝ} {prob : (A → ℝ) → Ω → ℝ}
    (lower : ∀ a, 0 < D * π a) (width : ∀ a, D * π a < 1 / 4)
    (continuous_prob : ∀ ω, Continuous fun r => prob r ω)
    (E : A → Finset X) (active : Ω → A → Bool) (p : A → ℝ) (c : X → ℝ) (ε : ℝ) :
    ∃ z, update E active p π c D ε prob z = z :=
  profile_fixed lower _ (continuous_update lower continuous_prob E active p c ε)
    (update_in_box width)

end SampleCompression.ActivationPrices
end
