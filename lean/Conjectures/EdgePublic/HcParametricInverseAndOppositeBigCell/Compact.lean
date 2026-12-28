import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace OpCell

section
variable {F : Type} [NontriviallyNormedField F] {a : ℕ} {K : Set (Fin a → F)}

private def BoundedLip (K : Set (Fin a → F)) (f : (Fin a → F) → F) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ (∀ x ∈ K, ‖f x‖ ≤ b) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ b * ‖x-y‖

private theorem bl_mul {f g : (Fin a → F) → F}
    (hf : BoundedLip K f) (hg : BoundedLip K g) :
    BoundedLip K (fun x => f x * g x) := by
  obtain ⟨b,hb,hf,df⟩ := hf
  obtain ⟨c,hc,hg,dg⟩ := hg
  refine ⟨b*c + b*c, by positivity, ?_, ?_⟩
  · intro x hx
    rw [norm_mul]
    exact (mul_le_mul (hf x hx) (hg x hx) (norm_nonneg _) hb).trans
      (le_add_of_nonneg_right (by positivity))
  intro x hx y hy
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ b * (c * ‖x-y‖) + (b * ‖x-y‖) * c :=
      (add_le_add (mul_le_mul (hf x hx) (dg x hx y hy) (norm_nonneg _) hb)
        (mul_le_mul (df x hx y hy) (hg y hy) (norm_nonneg _) (by positivity)))
    _ = _ := by ring

private theorem bl_poly (hK : IsCompact K) (p : MvPolynomial (Fin a) F) :
    BoundedLip K (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C t =>
    simp only [MvPolynomial.eval_C]
    exact ⟨‖t‖, norm_nonneg _, fun _ _ => le_rfl, fun x _ y _ => by
      rw [sub_self, norm_zero]
      positivity⟩
  | add p q hp hq =>
    obtain ⟨b,hb,hp,dp⟩ := hp
    obtain ⟨c,hc,hq,dq⟩ := hq
    simp only [map_add]
    refine ⟨b+c, add_nonneg hb hc, fun x hx =>
      (norm_add_le _ _).trans (add_le_add (hp x hx) (hq x hx)), ?_⟩
    intro x hx y hy
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (dp x hx y hy) (dq x hx y hy))
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply bl_mul hp
    obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    refine ⟨max 1 b, by positivity, fun x hx => le_max_of_le_right (hb x hx), ?_⟩
    intro x _ y _
    exact (norm_le_pi_norm (x-y) i).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))

private theorem bl_inv {f : (Fin a → F) → F} {ε : ℝ} (he : 0 < ε)
    (hf : BoundedLip K f) (hl : ∀ x ∈ K, ε ≤ ‖f x‖) :
    BoundedLip K (fun x => (f x)⁻¹) := by
  obtain ⟨b,hb,_,df⟩ := hf
  have invb : ∀ x ∈ K, ‖(f x)⁻¹‖ ≤ ε⁻¹ := fun x hx => by
    rw [norm_inv]
    exact (inv_anti₀ he (hl x hx))
  have nz : ∀ x ∈ K, f x ≠ 0 := fun x hx => norm_pos_iff.mp (he.trans_le (hl x hx))
  refine ⟨max ε⁻¹ (ε⁻¹ * b * ε⁻¹), by positivity,
    fun x hx => le_max_of_le_left (invb x hx), ?_⟩
  intro x hx y hy
  rw [inv_sub_inv' (nz x hx) (nz y hy), norm_mul, norm_mul, norm_sub_rev (f y)]
  calc
    _ ≤ ε⁻¹ * (b * ‖x-y‖) * ε⁻¹ :=
      mul_le_mul (mul_le_mul (invb x hx) (df x hx y hy) (norm_nonneg _) (by positivity))
        (invb y hy) (norm_nonneg _) (by positivity)
    _ = ε⁻¹ * b * ε⁻¹ * ‖x-y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
end

theorem compact : ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (a h : ℕ) (P Q : Fin h → MvPolynomial (Fin a) F)
      (K : Set (Fin a → F)) (density : (Fin a → F) → F) (ε : ℝ),
      IsCompact K → 0 < ε → ContinuousOn density K →
      (∀ x ∈ K, density x ≠ 0) →
      (∀ i x, x ∈ K → ε ≤ ‖MvPolynomial.eval x (Q i)‖) →
      ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
        (∀ i x, x ∈ K → ∀ y ∈ K,
          ‖MvPolynomial.eval x (P i)/MvPolynomial.eval x (Q i)-
            MvPolynomial.eval y (P i)/MvPolynomial.eval y (Q i)‖ ≤ C*‖x-y‖) ∧
        (∀ x ∈ K, C⁻¹ ≤ ‖density x‖ ∧ ‖density x‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ < δ → ‖density x‖=‖density y‖) := by
  intro F _ _ a h P Q K density ε hK he hd hn hQ
  have hr (i : Fin h) : BoundedLip K (fun x =>
      MvPolynomial.eval x (P i) / MvPolynomial.eval x (Q i)) := by
    simp only [div_eq_mul_inv]
    exact bl_mul (bl_poly hK (P i)) (bl_inv he (bl_poly hK (Q i)) (hQ i))
  unfold BoundedLip at hr
  choose b _ _ db using hr
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hd
  obtain ⟨E,hE⟩ := hK.exists_bound_of_continuousOn (hd.inv₀ hn)
  let C := max (max 1 B) (max D E)
  have h1 : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hC : 0 < C := one_pos.trans_le h1
  have lower : ∀ x ∈ K, C⁻¹ ≤ ‖density x‖ := by
    intro x hx
    apply (inv_le_comm₀ hC (norm_pos_iff.mpr (hn x hx))).mpr
    rw [← norm_inv]
    exact (hE x hx).trans (le_max_of_le_right (le_max_right _ _))
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hd) C⁻¹ (by positivity)
  refine ⟨C,δ,h1,hδ,?_,fun x hx => ⟨lower x hx,
    (hD x hx).trans (le_max_of_le_right (le_max_left _ _))⟩,?_⟩
  · intro i x hx y hy
    have hi : b i ≤ B := hB (Set.mem_range_self i)
    exact (db i x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_of_le_right hi)) (norm_nonneg _))
  intro x hx y hy hxy
  have hdxy := hU x hx y hy (by rwa [dist_eq_norm])
  rw [dist_eq_norm, sub_eq_add_neg] at hdxy
  have e := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (hdxy.trans_le (le_max_of_le_left (lower x hx)))
  rwa [norm_neg] at e

end OpCell
