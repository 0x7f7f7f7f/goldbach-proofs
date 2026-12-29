import Conjectures.TriangleLogSaving.Ux01.Part1

noncomputable section

namespace Ux01Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof
open scoped Classical Real

lemma square_inv_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-ε : ℝ) * Complex.I)⁻¹) -
      (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℝ) * Complex.I)⁻¹) +
      Complex.I * (∫ y : ℝ in (-ε)..ε, ((ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) -
      Complex.I * (∫ y : ℝ in (-ε)..ε, ((-ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) =
      2 * (π : ℂ) * Complex.I := by
  have hcont1 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (-ε : ℝ) * Complex.I)⁻¹) (Set.uIcc (-ε) ε) := by
    refine Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun x h0 => ?_)
    have hi := congrArg Complex.im h0
    simp at hi; linarith
  have hcont2 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (ε : ℝ) * Complex.I)⁻¹) (Set.uIcc (-ε) ε) := by
    refine Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun x h0 => ?_)
    have hi := congrArg Complex.im h0
    simp at hi; linarith
  have hcont3 : ContinuousOn (fun y : ℝ => ((ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) (Set.uIcc (-ε) ε) := by
    refine Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun y h0 => ?_)
    have hr := congrArg Complex.re h0
    simp at hr; linarith
  have hcont4 : ContinuousOn (fun y : ℝ => ((-ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) (Set.uIcc (-ε) ε) := by
    refine Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun y h0 => ?_)
    have hr := congrArg Complex.re h0
    simp at hr; linarith
  have hdiff_h : (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-ε : ℝ) * Complex.I)⁻¹) -
      (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℝ) * Complex.I)⁻¹) =
      (2 * Complex.I) * ∫ x : ℝ in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hne1 : (x : ℂ) + (-ε : ℝ) * Complex.I ≠ 0 := fun h0 => by
      have hi := congrArg Complex.im h0; simp at hi; linarith
    have hne2 : (x : ℂ) + (ε : ℝ) * Complex.I ≠ 0 := fun h0 => by
      have hi := congrArg Complex.im h0; simp at hi; linarith
    have hden : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < x ^ 2 + ε ^ 2).ne'
    have hprod : ((x : ℂ) + (-ε : ℝ) * Complex.I) * ((x : ℂ) + (ε : ℝ) * Complex.I) =
        ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -(ε : ℂ) ^ 2 * Complex.I_sq
    rw [inv_sub_inv hne1 hne2, hprod]
    push_cast
    field_simp [hden]
    ring
  have hdiff_v : Complex.I * (∫ y : ℝ in (-ε)..ε, ((ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) -
      Complex.I * (∫ y : ℝ in (-ε)..ε, ((-ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) =
      (2 * Complex.I) * ∫ y : ℝ in (-ε)..ε, ((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hcont3.intervalIntegrable hcont4.intervalIntegrable,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hne1 : ((ε : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have hr := congrArg Complex.re h0; simp at hr; linarith
    have hne2 : ((-ε : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have hr := congrArg Complex.re h0; simp at hr; linarith
    have hden : ((y ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < y ^ 2 + ε ^ 2).ne'
    have hprod : (((ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) * (((-ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        -(((y ^ 2 + ε ^ 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination (y : ℂ) ^ 2 * Complex.I_sq
    rw [inv_sub_inv hne1 hne2, hprod]
    push_cast
    field_simp [hden]
    ring
  have hreal_int : (∫ x : ℝ in (-ε)..ε, ε / (x ^ 2 + ε ^ 2)) = π / 2 := by
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => 1 / (1 + u ^ 2))
      (a := (-1 : ℝ)) (b := 1) (c := ε) hε.ne'
    have h1 : (∫ u : ℝ in (-1 : ℝ)..1, 1 / (1 + u ^ 2)) = π / 2 := by
      rw [integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_neg, Real.arctan_one]
      ring
    have hcongr : (∫ x : ℝ in (-ε)..ε, ε / (x ^ 2 + ε ^ 2)) =
        ε⁻¹ * ∫ x : ℝ in (ε * (-1))..(ε * 1), 1 / (1 + (x / ε) ^ 2) := by
      rw [show ε * (-1 : ℝ) = -ε by ring, show ε * (1 : ℝ) = ε by ring,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hden1 : x ^ 2 + ε ^ 2 ≠ 0 := (by positivity : 0 < x ^ 2 + ε ^ 2).ne'
      have hden2 : 1 + (x / ε) ^ 2 ≠ 0 := (by positivity : 0 < 1 + (x / ε) ^ 2).ne'
      field_simp [hε.ne', hden1, hden2]
      ring
    have h2 : (∫ x : ℝ in (ε * (-1))..(ε * 1), 1 / (1 + (x / ε) ^ 2)) =
        ε * ∫ u : ℝ in (-1 : ℝ)..1, 1 / (1 + u ^ 2) := by
      have := intervalIntegral.integral_comp_div (f := fun u : ℝ => 1 / (1 + u ^ 2))
        (a := ε * (-1)) (b := ε * 1) hε.ne'
      rw [show ε * (-1 : ℝ) / ε = -1 by field_simp [hε.ne'],
        show ε * (1 : ℝ) / ε = 1 by field_simp [hε.ne']] at this
      exact this
    rw [hcongr, h2, h1]
    field_simp [hε.ne']
  have hcast : (∫ x : ℝ in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) = ((π / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, hreal_int]
  have hsum : (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-ε : ℝ) * Complex.I)⁻¹) -
      (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℝ) * Complex.I)⁻¹) +
      Complex.I * (∫ y : ℝ in (-ε)..ε, ((ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) -
      Complex.I * (∫ y : ℝ in (-ε)..ε, ((-ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) =
      ((∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-ε : ℝ) * Complex.I)⁻¹) -
        (∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℝ) * Complex.I)⁻¹)) +
      (Complex.I * (∫ y : ℝ in (-ε)..ε, ((ε : ℝ) + (y : ℂ) * Complex.I)⁻¹) -
        Complex.I * (∫ y : ℝ in (-ε)..ε, ((-ε : ℝ) + (y : ℂ) * Complex.I)⁻¹)) := by ring
  rw [hsum, hdiff_h, hdiff_v, hcast]
  push_cast
  ring

lemma rect_inv_sub_integral {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * Complex.I - p)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) =
      2 * (π : ℂ) * Complex.I := by
  let ε : ℝ := min (min (p.re - a) (b - p.re)) (min (p.im - c) (d - p.im)) / 2
  have hε : 0 < ε := by
    have h1 : 0 < min (p.re - a) (b - p.re) := lt_min (by linarith) (by linarith)
    have h2 : 0 < min (p.im - c) (d - p.im) := lt_min (by linarith) (by linarith)
    exact half_pos (lt_min h1 h2)
  have hε1 : p.re - ε > a := by
    have : ε ≤ (p.re - a) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
    linarith
  have hε2 : p.re + ε < b := by
    have : ε ≤ (b - p.re) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
    linarith
  have hε3 : p.im - ε > c := by
    have : ε ≤ (p.im - c) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
    linarith
  have hε4 : p.im + ε < d := by
    have : ε ≤ (d - p.im) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two
    linarith
  let f : ℂ → ℂ := fun z => (z - p)⁻¹
  have hdiff_ne : ∀ S : Set ℂ, p ∉ S → DifferentiableOn ℂ f S := fun S hp z hz =>
    ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr fun h0 => hp (h0 ▸ hz))).differentiableWithinAt
  have hL := rect_boundary_zero (f := f) (a := a) (b := p.re - ε) (c := c) (d := d)
    (hdiff_ne _ fun hp => by
      have hr : p.re ∈ Set.uIcc a (p.re - ε) := hp.1
      rw [Set.uIcc_of_le (by linarith)] at hr
      linarith [hr.2])
  have hR := rect_boundary_zero (f := f) (a := p.re + ε) (b := b) (c := c) (d := d)
    (hdiff_ne _ fun hp => by
      have hr : p.re ∈ Set.uIcc (p.re + ε) b := hp.1
      rw [Set.uIcc_of_le (by linarith)] at hr
      linarith [hr.1])
  have hB := rect_boundary_zero (f := f) (a := p.re - ε) (b := p.re + ε) (c := c) (d := p.im - ε)
    (hdiff_ne _ fun hp => by
      have hi : p.im ∈ Set.uIcc c (p.im - ε) := hp.2
      rw [Set.uIcc_of_le (by linarith)] at hi
      linarith [hi.2])
  have hT := rect_boundary_zero (f := f) (a := p.re - ε) (b := p.re + ε) (c := p.im + ε) (d := d)
    (hdiff_ne _ fun hp => by
      have hi : p.im ∈ Set.uIcc (p.im + ε) d := hp.2
      rw [Set.uIcc_of_le (by linarith)] at hi
      linarith [hi.1])
  have hC : (∫ x : ℝ in (p.re - ε)..(p.re + ε), f ((x : ℂ) + ((p.im - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in (p.re - ε)..(p.re + ε), f ((x : ℂ) + ((p.im + ε : ℝ) : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (p.im - ε)..(p.im + ε), f (((p.re + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (p.im - ε)..(p.im + ε), f (((p.re - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (π : ℂ) * Complex.I := by
    have hs1 : (∫ x : ℝ in (p.re - ε)..(p.re + ε), f ((x : ℂ) + ((p.im - ε : ℝ) : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (-ε : ℝ) * Complex.I)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ => f ((u : ℂ) + ((p.im - ε : ℝ) : ℂ) * Complex.I)) (a := -ε) (b := ε) p.re
      rw [show -ε + p.re = p.re - ε by ring, show ε + p.re = p.re + ε by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      change ((((x + p.re : ℝ) : ℂ) + ((p.im - ε : ℝ) : ℂ) * Complex.I) - p)⁻¹ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hs2 : (∫ x : ℝ in (p.re - ε)..(p.re + ε), f ((x : ℂ) + ((p.im + ε : ℝ) : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-ε)..ε, ((x : ℂ) + (ε : ℝ) * Complex.I)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ => f ((u : ℂ) + ((p.im + ε : ℝ) : ℂ) * Complex.I)) (a := -ε) (b := ε) p.re
      rw [show -ε + p.re = p.re - ε by ring, show ε + p.re = p.re + ε by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      change ((((x + p.re : ℝ) : ℂ) + ((p.im + ε : ℝ) : ℂ) * Complex.I) - p)⁻¹ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hs3 : (∫ y : ℝ in (p.im - ε)..(p.im + ε), f (((p.re + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-ε)..ε, ((ε : ℝ) + (y : ℂ) * Complex.I)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ => f (((p.re + ε : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (a := -ε) (b := ε) p.im
      rw [show -ε + p.im = p.im - ε by ring, show ε + p.im = p.im + ε by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ => ?_
      change ((((p.re + ε : ℝ) : ℂ) + ((y + p.im : ℝ) : ℂ) * Complex.I) - p)⁻¹ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hs4 : (∫ y : ℝ in (p.im - ε)..(p.im + ε), f (((p.re - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-ε)..ε, ((-ε : ℝ) + (y : ℂ) * Complex.I)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ => f (((p.re - ε : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (a := -ε) (b := ε) p.im
      rw [show -ε + p.im = p.im - ε by ring, show ε + p.im = p.im + ε by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ => ?_
      change ((((p.re - ε : ℝ) : ℂ) + ((y + p.im : ℝ) : ℂ) * Complex.I) - p)⁻¹ = _
      congr 1
      apply Complex.ext <;> simp <;> ring
    rw [hs1, hs2, hs3, hs4]
    exact square_inv_integral hε
  have hint_h : ∀ y₀ : ℝ, y₀ ≠ p.im → ∀ u v : ℝ,
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) volume u v := by
    intro y₀ hy₀ u v
    refine (Continuous.inv₀ (by fun_prop) fun x h0 => ?_).intervalIntegrable u v
    have hi := congrArg Complex.im h0; simp at hi; exact hy₀ (sub_eq_zero.mp hi)
  have hint_v : ∀ x₀ : ℝ, x₀ ≠ p.re → ∀ u v : ℝ,
      IntervalIntegrable (fun y : ℝ => f ((x₀ : ℂ) + (y : ℂ) * Complex.I)) volume u v := by
    intro x₀ hx₀ u v
    refine (Continuous.inv₀ (by fun_prop) fun y h0 => ?_).intervalIntegrable u v
    have hr := congrArg Complex.re h0; simp at hr; exact hx₀ (sub_eq_zero.mp hr)
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) =
      (∫ x : ℝ in a..(p.re - ε), f ((x : ℂ) + (c : ℂ) * Complex.I)) +
      (∫ x : ℝ in (p.re - ε)..(p.re + ε), f ((x : ℂ) + (c : ℂ) * Complex.I)) +
      (∫ x : ℝ in (p.re + ε)..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_h c hc.ne _ _) (hint_h c hc.ne _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_h c hc.ne _ _) (hint_h c hc.ne _ _)]
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) =
      (∫ x : ℝ in a..(p.re - ε), f ((x : ℂ) + (d : ℂ) * Complex.I)) +
      (∫ x : ℝ in (p.re - ε)..(p.re + ε), f ((x : ℂ) + (d : ℂ) * Complex.I)) +
      (∫ x : ℝ in (p.re + ε)..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_h d hd.ne' _ _) (hint_h d hd.ne' _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_h d hd.ne' _ _) (hint_h d hd.ne' _ _)]
  have hv1 : (∫ y : ℝ in c..d, f (((p.re - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in c..(p.im - ε), f (((p.re - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y : ℝ in (p.im - ε)..(p.im + ε), f (((p.re - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y : ℝ in (p.im + ε)..d, f (((p.re - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have hne : p.re - ε ≠ p.re := by linarith
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_v _ hne _ _) (hint_v _ hne _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_v _ hne _ _) (hint_v _ hne _ _)]
  have hv2 : (∫ y : ℝ in c..d, f (((p.re + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in c..(p.im - ε), f (((p.re + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y : ℝ in (p.im - ε)..(p.im + ε), f (((p.re + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y : ℝ in (p.im + ε)..d, f (((p.re + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have hne : p.re + ε ≠ p.re := by linarith
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_v _ hne _ _) (hint_v _ hne _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_v _ hne _ _) (hint_v _ hne _ _)]
  change (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I)) = _
  linear_combination hL + hR + hB + hT + hC + hbot - htop - Complex.I * hv1 + Complex.I * hv2

lemma open_tube_of_vert_seg {U : Set ℂ} (hU : IsOpen U) {x₀ a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ s ∈ Set.Icc a b, ((x₀ : ℂ) + (s : ℂ) * Complex.I) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, |z.re - x₀| ≤ δ → a - δ ≤ z.im → z.im ≤ b + δ → z ∈ U := by
  have hball : ∀ s ∈ Set.Icc a b, ∃ r : ℝ, 0 < r ∧
      Metric.ball ((x₀ : ℂ) + (s : ℂ) * Complex.I) (2 * r) ⊆ U := by
    intro s hs
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU _ (hseg s hs)
    exact ⟨R / 2, half_pos hR, by rwa [show 2 * (R / 2) = R by ring]⟩
  choose r hr_pos hr_sub using hball
  have hcov : Set.Icc a b ⊆ ⋃ s : Set.Icc a b, Metric.ball s.1 (r s.1 s.2) := by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hr_pos s hs)⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc a b => Metric.ball s.1 (r s.1 s.2))
    (fun s => Metric.isOpen_ball) hcov
  have hFne : F.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have := hF ha
    simp [h0] at this
  let δ : ℝ := (F.inf' hFne fun s => r s.1 s.2) / 3
  have hδ : 0 < δ := by
    have hinf : 0 < F.inf' hFne fun s => r s.1 s.2 :=
      (Finset.lt_inf'_iff hFne).mpr fun s _ => hr_pos s.1 s.2
    positivity
  refine ⟨δ, hδ, fun z hre him1 him2 => ?_⟩
  let s' : ℝ := max a (min b z.im)
  have hs'_mem : s' ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hs'_dist : |z.im - s'| ≤ δ := by
    dsimp only [s']
    rw [abs_le]
    rcases le_total z.im b with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total a z.im with h2 | h2
      · rw [max_eq_right h2]; constructor <;> linarith
      · rw [max_eq_left h2]; constructor <;> linarith
    · rw [min_eq_left h1, max_eq_right hab]; constructor <;> linarith
  have hmem := hF hs'_mem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨s₀, hs₀F, hs₀ball⟩ := hmem
  have hδ_le : 3 * δ ≤ r s₀.1 s₀.2 := by
    have hle : F.inf' hFne (fun s => r s.1 s.2) ≤ r s₀.1 s₀.2 := Finset.inf'_le _ hs₀F
    dsimp only [δ]; linarith
  apply hr_sub s₀.1 s₀.2
  rw [Metric.mem_ball, dist_eq_norm]
  have hre_d : |(z - ((x₀ : ℂ) + (s₀.1 : ℂ) * Complex.I)).re| ≤ δ := by simpa using hre
  have him_d : |(z - ((x₀ : ℂ) + (s₀.1 : ℂ) * Complex.I)).im| < r s₀.1 s₀.2 + δ := by
    rw [Metric.mem_ball, Real.dist_eq] at hs₀ball
    have h1 : (z - ((x₀ : ℂ) + (s₀.1 : ℂ) * Complex.I)).im = (z.im - s') + (s' - s₀.1) := by
      simp
    rw [h1]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hnorm_le := Complex.norm_le_abs_re_add_abs_im (z - ((x₀ : ℂ) + (s₀.1 : ℂ) * Complex.I))
  linarith

lemma vert_convex_hasDerivAt {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {x₀ Y : ℝ} {z₀ : ℂ} (hzY : z₀.im ≤ Y)
    (hvert : ∀ s ∈ Set.Icc z₀.im Y, ((z₀.re : ℂ) + (s : ℂ) * Complex.I) ∈ U)
    (htop : ∀ u ∈ Set.uIcc x₀ z₀.re, ((u : ℂ) + (Y : ℂ) * Complex.I) ∈ U) :
    HasDerivAt (fun z : ℂ =>
      (∫ u : ℝ in x₀..z.re, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in z.im..Y, f ((z.re : ℂ) + (s : ℂ) * Complex.I)))
      (f z₀) z₀ := by
  obtain ⟨δ, hδ, htube⟩ := open_tube_of_vert_seg hU hzY hvert
  have hdiff_box : ∀ w : ℂ, ‖w - z₀‖ ≤ δ →
      DifferentiableOn ℂ f (Set.uIcc z₀.re w.re ×ℂ Set.uIcc z₀.im Y) := by
    intro w hw
    refine hf.mono fun ζ hζ => ?_
    have hre_w : |w.re - z₀.re| ≤ δ := by
      simpa using (Complex.abs_re_le_norm (w - z₀)).trans hw
    have hre_ζ : |ζ.re - z₀.re| ≤ δ := by
      have h1 : ζ.re ∈ Set.uIcc z₀.re w.re := hζ.1
      rw [Set.mem_uIcc] at h1
      rcases h1 with ⟨h1l, h1r⟩ | ⟨h1l, h1r⟩ <;> rw [abs_le] at hre_w ⊢ <;> constructor <;> linarith
    have him_ζ : z₀.im - δ ≤ ζ.im ∧ ζ.im ≤ Y + δ := by
      have h2 : ζ.im ∈ Set.uIcc z₀.im Y := hζ.2
      rw [Set.uIcc_of_le hzY] at h2
      constructor <;> linarith [h2.1, h2.2]
    exact htube ζ hre_ζ him_ζ.1 him_ζ.2
  have hP_diff : ∀ w : ℂ, ‖w - z₀‖ ≤ δ →
      ((∫ u : ℝ in x₀..w.re, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in w.im..Y, f ((w.re : ℂ) + (s : ℂ) * Complex.I))) -
      ((∫ u : ℝ in x₀..z₀.re, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in z₀.im..Y, f ((z₀.re : ℂ) + (s : ℂ) * Complex.I))) =
      (∫ u : ℝ in z₀.re..w.re, f ((u : ℂ) + (z₀.im : ℂ) * Complex.I)) +
        Complex.I * (∫ s : ℝ in z₀.im..w.im, f ((w.re : ℂ) + (s : ℂ) * Complex.I)) := by
    intro w hw
    have hre_w : |w.re - z₀.re| ≤ δ := by simpa using (Complex.abs_re_le_norm (w - z₀)).trans hw
    have him_w : |w.im - z₀.im| ≤ δ := by simpa using (Complex.abs_im_le_norm (w - z₀)).trans hw
    have hrect := rect_boundary_zero (f := f) (a := z₀.re) (b := w.re) (c := z₀.im) (d := Y) (hdiff_box w hw)
    have htop_int1 : IntervalIntegrable (fun u : ℝ => f ((u : ℂ) + (Y : ℂ) * Complex.I)) volume x₀ z₀.re := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      have hm := htop u hu
      exact ((hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)).comp_continuousWithinAt
        (f := fun u : ℝ => (u : ℂ) + (Y : ℂ) * Complex.I) (by fun_prop)
    have htop_int2 : IntervalIntegrable (fun u : ℝ => f ((u : ℂ) + (Y : ℂ) * Complex.I)) volume z₀.re w.re := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      have hre_u : |u - z₀.re| ≤ δ := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at hre_w ⊢ <;> constructor <;> linarith
      have hm : ((u : ℂ) + (Y : ℂ) * Complex.I) ∈ U := htube _ (by simpa using hre_u) (by simp; linarith) (by simp; linarith)
      exact ((hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)).comp_continuousWithinAt
        (f := fun u : ℝ => (u : ℂ) + (Y : ℂ) * Complex.I) (by fun_prop)
    have hv_int1 : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume z₀.im w.im := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      have hs_d : |s - z₀.im| ≤ δ := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at him_w ⊢ <;> constructor <;> linarith
      have hm : ((w.re : ℂ) + (s : ℂ) * Complex.I) ∈ U := htube _ (by simpa using hre_w) (by simp; rw [abs_le] at hs_d; linarith) (by simp; rw [abs_le] at hs_d; linarith)
      exact ((hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)).comp_continuousWithinAt
        (f := fun s : ℝ => (w.re : ℂ) + (s : ℂ) * Complex.I) (by fun_prop)
    have hv_int2 : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume w.im Y := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      have hm : ((w.re : ℂ) + (s : ℂ) * Complex.I) ∈ U := by
        rw [Set.mem_uIcc] at hs
        rw [abs_le] at him_w
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact htube _ (by simpa using hre_w) (by simp; linarith) (by simp; linarith)
      exact ((hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)).comp_continuousWithinAt
        (f := fun s : ℝ => (w.re : ℂ) + (s : ℂ) * Complex.I) (by fun_prop)
    have hsplit_top := intervalIntegral.integral_add_adjacent_intervals htop_int1 htop_int2
    have hsplit_v := intervalIntegral.integral_add_adjacent_intervals hv_int1 hv_int2
    linear_combination -hrect - hsplit_top - Complex.I * hsplit_v
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hz₀_mem : z₀ ∈ U := by simpa using hvert z₀.im ⟨le_rfl, hzY⟩
  have hcont : ContinuousAt f z₀ := (hf z₀ hz₀_mem).continuousWithinAt.continuousAt (hU.mem_nhds hz₀_mem)
  obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let r : ℝ := min δ (η / 2)
  have hr : 0 < r := lt_min hδ (half_pos hη)
  filter_upwards [Metric.closedBall_mem_nhds z₀ hr] with w hw
  have hw_le : ‖w - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hw_δ : ‖w - z₀‖ ≤ δ := hw_le.trans (min_le_left _ _)
  have hw_η : ‖w - z₀‖ ≤ η / 2 := hw_le.trans (min_le_right _ _)
  rw [hP_diff w hw_δ]
  have hre_le : |w.re - z₀.re| ≤ ‖w - z₀‖ := by simpa using Complex.abs_re_le_norm (w - z₀)
  have him_le : |w.im - z₀.im| ≤ ‖w - z₀‖ := by simpa using Complex.abs_im_le_norm (w - z₀)
  have hsub_eq : ((∫ u : ℝ in z₀.re..w.re, f ((u : ℂ) + (z₀.im : ℂ) * Complex.I)) +
      Complex.I * (∫ s : ℝ in z₀.im..w.im, f ((w.re : ℂ) + (s : ℂ) * Complex.I))) -
      (w - z₀) * f z₀ =
      (∫ u : ℝ in z₀.re..w.re, (f ((u : ℂ) + (z₀.im : ℂ) * Complex.I) - f z₀)) +
      Complex.I * (∫ s : ℝ in z₀.im..w.im, (f ((w.re : ℂ) + (s : ℂ) * Complex.I) - f z₀)) := by
    have h1 : IntervalIntegrable (fun u : ℝ => f ((u : ℂ) + (z₀.im : ℂ) * Complex.I)) volume z₀.re w.re := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      have hre_u : |u - z₀.re| ≤ δ := by
        rw [Set.mem_uIcc] at hu
        have hre_w : |w.re - z₀.re| ≤ δ := hre_le.trans hw_δ
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at hre_w ⊢ <;> constructor <;> linarith
      have hm : ((u : ℂ) + (z₀.im : ℂ) * Complex.I) ∈ U := htube _ (by simpa using hre_u) (by simp; linarith) (by simp; linarith)
      exact ((hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)).comp_continuousWithinAt
        (f := fun u : ℝ => (u : ℂ) + (z₀.im : ℂ) * Complex.I) (by fun_prop)
    have h2 : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume z₀.im w.im := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      have hs_d : |s - z₀.im| ≤ δ := by
        rw [Set.mem_uIcc] at hs
        have him_w : |w.im - z₀.im| ≤ δ := him_le.trans hw_δ
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] at him_w ⊢ <;> constructor <;> linarith
      have hm : ((w.re : ℂ) + (s : ℂ) * Complex.I) ∈ U := htube _ (by simpa using hre_le.trans hw_δ)
        (by simp; rw [abs_le] at hs_d; linarith) (by simp; rw [abs_le] at hs_d; linarith)
      exact ((hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)).comp_continuousWithinAt
        (f := fun s : ℝ => (w.re : ℂ) + (s : ℂ) * Complex.I) (by fun_prop)
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_sub h2 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      Complex.real_smul, Complex.real_smul]
    have hwz : w - z₀ = ((w.re - z₀.re : ℝ) : ℂ) + Complex.I * ((w.im - z₀.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]
    ring
  rw [smul_eq_mul, hsub_eq]
  have hb1 : ‖∫ u : ℝ in z₀.re..w.re, (f ((u : ℂ) + (z₀.im : ℂ) * Complex.I) - f z₀)‖ ≤
      (ε / 2) * |w.re - z₀.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hdist : dist ((u : ℂ) + (z₀.im : ℂ) * Complex.I) z₀ < η := by
      rw [dist_eq_norm]
      have heq : ((u : ℂ) + (z₀.im : ℂ) * Complex.I) - z₀ = ((u - z₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hu_le : |u - z₀.re| ≤ |w.re - z₀.re| := by
        have hu' : u ∈ Set.uIcc z₀.re w.re := Set.Ioc_subset_Icc_self hu
        rcases Set.mem_uIcc.mp hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith [le_abs_self (w.re - z₀.re), neg_le_abs (w.re - z₀.re)]
      linarith
    have h := hη_bd hdist
    rw [dist_eq_norm] at h
    exact h.le
  have hb2 : ‖∫ s : ℝ in z₀.im..w.im, (f ((w.re : ℂ) + (s : ℂ) * Complex.I) - f z₀)‖ ≤
      (ε / 2) * |w.im - z₀.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hdist : dist ((w.re : ℂ) + (s : ℂ) * Complex.I) z₀ < η := by
      rw [dist_eq_norm]
      have hre_s : |(((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀).re| ≤ η / 2 := by
        simp; linarith
      have him_s : |(((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀).im| ≤ η / 2 := by
        simp
        have hs' := Set.Ioc_subset_Icc_self hs
        have hs_le : |s - z₀.im| ≤ |w.im - z₀.im| := by
          rcases Set.mem_uIcc.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self (w.im - z₀.im), neg_le_abs (w.im - z₀.im)]
        linarith
      have hle := Complex.norm_le_abs_re_add_abs_im (((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀)
      have hstrict : ‖((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀‖ < η := by
        have hsq : ‖((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀‖ ^ 2 ≤ (η / 2) ^ 2 + (η / 2) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have h1 : (((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀).re ^ 2 ≤ (η / 2) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀).re]) hre_s
          have h2 : (((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀).im ^ 2 ≤ (η / 2) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀).im]) him_s
          nlinarith
        nlinarith [norm_nonneg (((w.re : ℂ) + (s : ℂ) * Complex.I) - z₀)]
      exact hstrict
    have h := hη_bd hdist
    rw [dist_eq_norm] at h
    exact h.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have h1 : (ε / 2) * |w.re - z₀.re| ≤ (ε / 2) * ‖w - z₀‖ :=
    mul_le_mul_of_nonneg_left hre_le (by positivity)
  have h2 : (ε / 2) * |w.im - z₀.im| ≤ (ε / 2) * ‖w - z₀‖ :=
    mul_le_mul_of_nonneg_left him_le (by positivity)
  linarith

lemma arc_re_mono {t₁ t₂ : ℝ} (h1 : -1 ≤ t₁) (h2 : t₂ ≤ 1) (h12 : t₁ ≤ t₂) :
    (arc t₁).re ≤ (arc t₂).re := by
  rw [arc_re, arc_re, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 2 * t₂ * (1 + t₁ ^ 2) - 2 * t₁ * (1 + t₂ ^ 2) = 2 * (t₂ - t₁) * (1 - t₁ * t₂) := by ring
  have hprod : t₁ * t₂ ≤ 1 := by nlinarith
  nlinarith

lemma arc_re_surj {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    ∃ t : ℝ, -1 < t ∧ t < 1 ∧ (arc t).re = u ∧ (arc t).im = Real.sqrt (1 - u ^ 2) := by
  set s : ℝ := Real.sqrt (1 - u ^ 2) with hs_def
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1u
  have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
  let t : ℝ := u / (1 + s)
  have hden : 0 < 1 + s := by linarith
  have ht1 : -1 < t := by
    dsimp only [t]; rw [lt_div_iff₀ hden]; linarith
  have ht2 : t < 1 := by
    dsimp only [t]; rw [div_lt_iff₀ hden]; linarith
  have ht_sq : 1 + t ^ 2 = 2 / (1 + s) := by
    dsimp only [t]
    field_simp [hden.ne']
    nlinarith [hs_sq]
  refine ⟨t, ht1, ht2, ?_, ?_⟩
  · rw [arc_re, ht_sq]
    dsimp only [t]
    field_simp [hden.ne']
  · rw [arc_im, ht_sq]
    dsimp only [t]
    field_simp [hden.ne']
    nlinarith [hs_sq]

lemma arc_strip_boundary_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {t₁ t₂ y Y : ℝ} (ht1 : -1 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ 1)
    (hY : ∀ t ∈ Set.Icc t₁ t₂, (arc t).im + y ≤ Y)
    (hmem : ∀ t ∈ Set.Icc t₁ t₂, ∀ s ∈ Set.Icc ((arc t).im + y) Y,
      (((arc t).re : ℂ) + (s : ℂ) * Complex.I) ∈ U)
    (htop : ∀ u ∈ Set.Icc (arc t₁).re (arc t₂).re, ((u : ℂ) + (Y : ℂ) * Complex.I) ∈ U) :
    (∫ t : ℝ in t₁..t₂, speed t * f (arc t + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ s : ℝ in ((arc t₂).im + y)..Y, f (((arc t₂).re : ℂ) + (s : ℂ) * Complex.I)) -
      (∫ u : ℝ in (arc t₁).re..(arc t₂).re, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
      Complex.I * (∫ s : ℝ in ((arc t₁).im + y)..Y, f (((arc t₁).re : ℂ) + (s : ℂ) * Complex.I)) = 0 := by
  let P : ℂ → ℂ := fun z =>
    (∫ u : ℝ in (arc t₁).re..z.re, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
      Complex.I * (∫ s : ℝ in z.im..Y, f ((z.re : ℂ) + (s : ℂ) * Complex.I))
  have hP_arc : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun τ : ℝ => P (arc τ + (y : ℂ) * Complex.I))
        (speed t * f (arc t + (y : ℂ) * Complex.I)) t := by
    intro t ht
    rw [Set.uIcc_of_le ht12] at ht
    have hre1 : (arc t₁).re ≤ (arc t).re := arc_re_mono ht1 (ht.2.trans ht2) ht.1
    have hre2 : (arc t).re ≤ (arc t₂).re := arc_re_mono (ht1.trans ht.1) ht2 ht.2
    have hP_z : HasDerivAt P (f (arc t + (y : ℂ) * Complex.I)) (arc t + (y : ℂ) * Complex.I) := by
      refine vert_convex_hasDerivAt hU hf (by simpa using hY t ht) ?_ ?_
      · intro s hs
        have hre_eq : (arc t + (y : ℂ) * Complex.I).re = (arc t).re := by simp
        have him_eq : (arc t + (y : ℂ) * Complex.I).im = (arc t).im + y := by simp
        rw [hre_eq]
        rw [him_eq] at hs
        exact hmem t ht s hs
      · intro u hu
        have hre_eq : (arc t + (y : ℂ) * Complex.I).re = (arc t).re := by simp
        rw [hre_eq, Set.uIcc_of_le hre1] at hu
        exact htop u ⟨hu.1, hu.2.trans hre2⟩
    have hcomp : HasDerivAt (P ∘ fun τ : ℝ => arc τ + (y : ℂ) * Complex.I)
        (speed t * f (arc t + (y : ℂ) * Complex.I)) t := by
      have hc : HasDerivAt (P ∘ fun τ : ℝ => arc τ + (y : ℂ) * Complex.I)
          (speed t • f (arc t + (y : ℂ) * Complex.I)) t :=
        HasDerivAt.scomp (g₁ := P) (h := fun τ : ℝ => arc τ + (y : ℂ) * Complex.I) t
          hP_z ((arc_deriv t).add_const ((y : ℂ) * Complex.I))
      simpa only [smul_eq_mul] using hc
    exact hcomp
  have hcont_arc : IntervalIntegrable (fun t : ℝ => speed t * f (arc t + (y : ℂ) * Complex.I)) volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le ht12] at ht
    have hm : arc t + (y : ℂ) * Complex.I ∈ U := by
      have h1 := hmem t ht ((arc t).im + y) ⟨le_rfl, hY t ht⟩
      have heq : (((arc t).re : ℂ) + (((arc t).im + y : ℝ) : ℂ) * Complex.I) = arc t + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rwa [heq] at h1
    have hcf : ContinuousAt f (arc t + (y : ℂ) * Complex.I) :=
      (hf _ hm).continuousWithinAt.continuousAt (hU.mem_nhds hm)
    have hca : ContinuousAt (fun τ : ℝ => arc τ + (y : ℂ) * Complex.I) t :=
      arc_cont.continuousAt.add continuousAt_const
    exact (speed_cont.continuousAt.mul (hcf.comp (f := fun τ : ℝ => arc τ + (y : ℂ) * Complex.I) hca)).continuousWithinAt
  have hint_arc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_arc hcont_arc
  have hP1 : P (arc t₁ + (y : ℂ) * Complex.I) =
      -Complex.I * (∫ s : ℝ in ((arc t₁).im + y)..Y, f (((arc t₁).re : ℂ) + (s : ℂ) * Complex.I)) := by
    dsimp only [P]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, intervalIntegral.integral_same, zero_sub, neg_mul]
  have hP2 : P (arc t₂ + (y : ℂ) * Complex.I) =
      (∫ u : ℝ in (arc t₁).re..(arc t₂).re, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in ((arc t₂).im + y)..Y, f (((arc t₂).re : ℂ) + (s : ℂ) * Complex.I)) := by
    dsimp only [P]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
  rw [hP1, hP2] at hint_arc
  linear_combination hint_arc

lemma fund_inv_sub_integral {y Y : ℝ} {p : ℂ} (hy : 0 < y) (hY : 1 + y < Y)
    (hpre1 : -1 < p.re) (hpre2 : p.re < 1) (hpim1 : Real.sqrt (1 - p.re ^ 2) + y < p.im) (hpim2 : p.im < Y) :
    (∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) -
      (∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) =
      2 * (π : ℂ) * Complex.I := by
  have hsq_cont : ContinuousAt (fun u : ℝ => Real.sqrt (1 - u ^ 2) + y) p.re := by fun_prop
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hsq_cont
    ((p.im - (Real.sqrt (1 - p.re ^ 2) + y)) / 2) (by linarith)
  let δ : ℝ := min (min (p.re - (-1)) (1 - p.re)) (min (δ₁ / 2) ((p.im - (Real.sqrt (1 - p.re ^ 2) + y)) / 2)) / 2
  have hδ : 0 < δ := by
    have h1 : 0 < min (p.re - (-1)) (1 - p.re) := lt_min (by linarith) (by linarith)
    have h2 : 0 < min (δ₁ / 2) ((p.im - (Real.sqrt (1 - p.re ^ 2) + y)) / 2) := lt_min (by linarith) (by linarith)
    exact half_pos (lt_min h1 h2)
  have hδ_re1 : -1 < p.re - δ := by
    have : δ ≤ (p.re - (-1)) / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
    linarith
  have hδ_re2 : p.re + δ < 1 := by
    have : δ ≤ (1 - p.re) / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
    linarith
  have hδ_lt1 : δ < δ₁ := by
    have : δ ≤ (δ₁ / 2) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
    linarith
  let c : ℝ := (Real.sqrt (1 - p.re ^ 2) + y + p.im) / 2
  have hc_lt : c < p.im := by dsimp only [c]; linarith
  have hc_ge : ∀ u ∈ Set.Icc (p.re - δ) (p.re + δ), Real.sqrt (1 - u ^ 2) + y < c := by
    intro u hu
    have hdist : dist u p.re < δ₁ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hbd := hδ₁_bd hdist
    rw [Real.dist_eq, abs_lt] at hbd
    dsimp only [c]; linarith [hbd.2]
  obtain ⟨t₁, ht₁1, ht₁2, hre1, _⟩ := arc_re_surj hδ_re1 (by linarith)
  obtain ⟨t₂, ht₂1, ht₂2, hre2, _⟩ := arc_re_surj (by linarith) hδ_re2
  have ht12 : t₁ ≤ t₂ := by
    by_contra hlt
    push Not at hlt
    have := arc_re_mono ht₂1.le ht₁2.le hlt.le
    linarith
  let U : Set ℂ := {z : ℂ | z ≠ p}
  have hU : IsOpen U := isOpen_ne
  let f : ℂ → ℂ := fun z => (z - p)⁻¹
  have hf : DifferentiableOn ℂ f U := fun z hz =>
    ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hz)).differentiableWithinAt
  have harc_im_le1 : ∀ t : ℝ, (arc t).im ≤ 1 := fun t => by
    rw [arc_im, div_le_one (by positivity)]; nlinarith
  have harc_im_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (arc t).im = Real.sqrt (1 - (arc t).re ^ 2) := by
    intro t ht
    have hnn : 0 ≤ (arc t).im := by rw [arc_im]; exact div_nonneg (by nlinarith [ht.1, ht.2]) (by positivity)
    have hsq : (arc t).re ^ 2 + (arc t).im ^ 2 = 1 := by
      have h := arc_norm t
      have h1 : ‖arc t‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    rw [show 1 - (arc t).re ^ 2 = (arc t).im ^ 2 by linarith, Real.sqrt_sq hnn]
  have hL := arc_strip_boundary_zero hU hf (t₁ := -1) (t₂ := t₁) (y := y) (Y := Y) le_rfl ht₁1.le ht₁2.le
    (fun t _ => by linarith [harc_im_le1 t])
    (fun t ht s _ => by
      intro h0
      have hr := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hr
      have hle := arc_re_mono (le_trans le_rfl ht.1) ht₁2.le ht.2
      linarith)
    (fun u _ => by
      intro h0
      have hi := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hi
      linarith)
  have hR := arc_strip_boundary_zero hU hf (t₁ := t₂) (t₂ := 1) (y := y) (Y := Y) ht₂1.le ht₂2.le le_rfl
    (fun t _ => by linarith [harc_im_le1 t])
    (fun t ht s _ => by
      intro h0
      have hr := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hr
      have hle := arc_re_mono ht₂1.le (ht.2.trans le_rfl) ht.1
      linarith)
    (fun u _ => by
      intro h0
      have hi := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hi
      linarith)
  have hMB := arc_strip_boundary_zero hU hf (t₁ := t₁) (t₂ := t₂) (y := y) (Y := c) ht₁1.le ht12 ht₂2.le
    (fun t ht => by
      have hre_in : (arc t).re ∈ Set.Icc (p.re - δ) (p.re + δ) :=
        ⟨hre1 ▸ arc_re_mono ht₁1.le (ht.2.trans ht₂2.le) ht.1,
         hre2 ▸ arc_re_mono (ht₁1.le.trans ht.1) ht₂2.le ht.2⟩
      rw [harc_im_eq t ⟨ht₁1.le.trans ht.1, ht.2.trans ht₂2.le⟩]
      exact (hc_ge _ hre_in).le)
    (fun t _ s hs => by
      intro h0
      have hi := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hi
      linarith [hs.2])
    (fun u _ => by
      intro h0
      have hi := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hi
      linarith)
  have hMT := rect_inv_sub_integral (a := p.re - δ) (b := p.re + δ) (c := c) (d := Y)
    (by linarith) (by linarith) hc_lt hpim2
  have harc_neg1 : (arc (-1)).re = -1 ∧ (arc (-1)).im = 0 := by rw [arc_re, arc_im]; norm_num
  have harc_pos1 : (arc 1).re = 1 ∧ (arc 1).im = 0 := by rw [arc_re, arc_im]; norm_num
  rw [harc_neg1.1, harc_neg1.2, zero_add, hre1] at hL
  rw [harc_pos1.1, harc_pos1.2, zero_add, hre2] at hR
  rw [hre1, hre2] at hMB
  have hint_arc : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t : ℝ => speed t * f (arc t + (y : ℂ) * Complex.I)) volume a b := by
    intro a b ha hab hb
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hne : arc t + (y : ℂ) * Complex.I ≠ p := by
      intro h0
      have hr := congrArg Complex.re h0
      have hi := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im] at hr hi
      rw [harc_im_eq t hmem, hr] at hi
      linarith
    have hcf : ContinuousAt f (arc t + (y : ℂ) * Complex.I) :=
      (hf _ hne).continuousWithinAt.continuousAt (hU.mem_nhds hne)
    have hca : ContinuousAt (fun τ : ℝ => arc τ + (y : ℂ) * Complex.I) t :=
      arc_cont.continuousAt.add continuousAt_const
    exact (speed_cont.continuousAt.mul (hcf.comp (f := fun τ : ℝ => arc τ + (y : ℂ) * Complex.I) hca)).continuousWithinAt
  have hint_top : ∀ a b : ℝ,
      IntervalIntegrable (fun u : ℝ => f ((u : ℂ) + (Y : ℂ) * Complex.I)) volume a b := by
    intro a b
    refine (Continuous.inv₀ (by fun_prop) fun u h0 => ?_).intervalIntegrable a b
    have hi := congrArg Complex.im h0; simp at hi; linarith
  have hint_v : ∀ x₀ : ℝ, x₀ ≠ p.re → ∀ a b : ℝ,
      IntervalIntegrable (fun s : ℝ => f ((x₀ : ℂ) + (s : ℂ) * Complex.I)) volume a b := by
    intro x₀ hx₀ a b
    refine (Continuous.inv₀ (by fun_prop) fun s h0 => ?_).intervalIntegrable a b
    have hr := congrArg Complex.re h0; simp at hr; exact hx₀ (sub_eq_zero.mp hr)
  have harc_sp : (∫ t : ℝ in (-1 : ℝ)..1, speed t * f (arc t + (y : ℂ) * Complex.I)) =
      (∫ t : ℝ in (-1 : ℝ)..t₁, speed t * f (arc t + (y : ℂ) * Complex.I)) +
      (∫ t : ℝ in t₁..t₂, speed t * f (arc t + (y : ℂ) * Complex.I)) +
      (∫ t : ℝ in t₂..1, speed t * f (arc t + (y : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_arc (-1) t₁ le_rfl ht₁1.le ht₁2.le) (hint_arc t₁ t₂ ht₁1.le ht12 ht₂2.le),
      intervalIntegral.integral_add_adjacent_intervals (hint_arc (-1) t₂ le_rfl (ht₁1.le.trans ht12) ht₂2.le) (hint_arc t₂ 1 ht₂1.le ht₂2.le le_rfl)]
  have htop_sp : (∫ u : ℝ in (-1 : ℝ)..1, f ((u : ℂ) + (Y : ℂ) * Complex.I)) =
      (∫ u : ℝ in (-1 : ℝ)..(p.re - δ), f ((u : ℂ) + (Y : ℂ) * Complex.I)) +
      (∫ u : ℝ in (p.re - δ)..(p.re + δ), f ((u : ℂ) + (Y : ℂ) * Complex.I)) +
      (∫ u : ℝ in (p.re + δ)..1, f ((u : ℂ) + (Y : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_top _ _) (hint_top _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint_top _ _) (hint_top _ _)]
  have hv1_sp : (∫ s : ℝ in ((arc t₁).im + y)..Y, f (((p.re - δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) =
      (∫ s : ℝ in ((arc t₁).im + y)..c, f (((p.re - δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) +
      (∫ s : ℝ in c..Y, f (((p.re - δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_v _ (by linarith) _ _) (hint_v _ (by linarith) _ _)).symm
  have hv2_sp : (∫ s : ℝ in ((arc t₂).im + y)..Y, f (((p.re + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) =
      (∫ s : ℝ in ((arc t₂).im + y)..c, f (((p.re + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) +
      (∫ s : ℝ in c..Y, f (((p.re + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_v _ (by linarith) _ _) (hint_v _ (by linarith) _ _)).symm
  have h1c : (((1 : ℝ) : ℂ)) = (1 : ℂ) := by simp
  have hm1c : (((-1 : ℝ) : ℂ)) = (-1 : ℂ) := by simp
  rw [hm1c] at hL
  rw [h1c] at hR
  change (∫ t : ℝ in (-1 : ℝ)..1, speed t * f (arc t + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ s : ℝ in y..Y, f ((1 : ℂ) + (s : ℂ) * Complex.I)) -
      (∫ u : ℝ in (-1 : ℝ)..1, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
      Complex.I * (∫ s : ℝ in y..Y, f ((-1 : ℂ) + (s : ℂ) * Complex.I)) = _
  change (∫ x : ℝ in (p.re - δ)..(p.re + δ), f ((x : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ x : ℝ in (p.re - δ)..(p.re + δ), f ((x : ℂ) + (Y : ℂ) * Complex.I)) +
      Complex.I * (∫ s : ℝ in c..Y, f (((p.re + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) -
      Complex.I * (∫ s : ℝ in c..Y, f (((p.re - δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) = _ at hMT
  linear_combination hL + hR + hMB + hMT + harc_sp - htop_sp - Complex.I * hv1_sp + Complex.I * hv2_sp

lemma intervalIntegral_split_poles {a b : ℝ} {γ w f Freg : ℝ → ℂ} {S : Finset ℂ} {r : ℂ → ℂ}
    (hw : ContinuousOn w (Set.uIcc a b)) (hγ : ContinuousOn γ (Set.uIcc a b))
    (hF : ContinuousOn Freg (Set.uIcc a b))
    (hnot : ∀ t ∈ Set.uIcc a b, γ t ∉ S)
    (heq : ∀ t ∈ Set.uIcc a b, f t = Freg t + ∑ p ∈ S, r p * (γ t - p)⁻¹) :
    (∫ t : ℝ in a..b, w t * f t) =
      (∫ t : ℝ in a..b, w t * Freg t) + ∑ p ∈ S, r p * (∫ t : ℝ in a..b, w t * (γ t - p)⁻¹) := by
  have h1 : ∀ t ∈ Set.uIcc a b, w t * f t = w t * Freg t + ∑ p ∈ S, r p * (w t * (γ t - p)⁻¹) := by
    intro t ht
    rw [heq t ht, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun p _ => by ring
  rw [intervalIntegral.integral_congr h1]
  have hiF : IntervalIntegrable (fun t => w t * Freg t) volume a b := (hw.mul hF).intervalIntegrable
  have hiP : ∀ p ∈ S, IntervalIntegrable (fun t => r p * (w t * (γ t - p)⁻¹)) volume a b := by
    intro p hp
    refine (continuousOn_const.mul (hw.mul ((hγ.sub continuousOn_const).inv₀ fun t ht => ?_))).intervalIntegrable
    exact sub_ne_zero.mpr fun h0 => hnot t ht (h0 ▸ hp)
  have heqS : (∑ p ∈ S, fun t => r p * (w t * (γ t - p)⁻¹)) = fun t => ∑ p ∈ S, r p * (w t * (γ t - p)⁻¹) := by
    ext t; exact Finset.sum_apply t S _
  have hiSum : IntervalIntegrable (fun t => ∑ p ∈ S, r p * (w t * (γ t - p)⁻¹)) volume a b := by
    rw [← heqS]; exact IntervalIntegrable.sum S hiP
  rw [intervalIntegral.integral_add hiF hiSum,
    intervalIntegral.integral_finsetSum hiP]
  congr 1; refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _

lemma fund_residue_formula {U : Set ℂ} (hU : IsOpen U) {f Freg : ℂ → ℂ}
    (hFreg : DifferentiableOn ℂ Freg U) {y Y : ℝ} (hy : 0 < y) (hY : 1 + y < Y)
    (hU_sub : ∀ z : ℂ, |z.re| ≤ 1 → Real.sqrt (1 - z.re ^ 2) + y ≤ z.im → z.im ≤ Y → z ∈ U)
    (S : Finset ℂ) (r : ℂ → ℂ)
    (hS : ∀ p ∈ S, -1 < p.re ∧ p.re < 1 ∧ Real.sqrt (1 - p.re ^ 2) + y < p.im ∧ p.im < Y)
    (heq : ∀ z ∈ U, z ∉ S → f z = Freg z + ∑ p ∈ S, r p * (z - p)⁻¹) :
    (∫ t : ℝ in (-1 : ℝ)..1, speed t * f (arc t + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ s : ℝ in y..Y, f ((1 : ℂ) + (s : ℂ) * Complex.I)) -
      (∫ u : ℝ in (-1 : ℝ)..1, f ((u : ℂ) + (Y : ℂ) * Complex.I)) -
      Complex.I * (∫ s : ℝ in y..Y, f ((-1 : ℂ) + (s : ℂ) * Complex.I)) =
      2 * (π : ℂ) * Complex.I * ∑ p ∈ S, r p := by
  have harc_im_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (arc t).im = Real.sqrt (1 - (arc t).re ^ 2) := by
    intro t ht
    have hnn : 0 ≤ (arc t).im := by rw [arc_im]; exact div_nonneg (by nlinarith [ht.1, ht.2]) (by positivity)
    have hsq : (arc t).re ^ 2 + (arc t).im ^ 2 = 1 := by
      have h := arc_norm t
      have h1 : ‖arc t‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    rw [show 1 - (arc t).re ^ 2 = (arc t).im ^ 2 by linarith, Real.sqrt_sq hnn]
  have harc_re_le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(arc t).re| ≤ 1 := fun t _ =>
    (Complex.abs_re_le_norm (arc t)).trans_eq (arc_norm t)
  have hF0 := arc_strip_boundary_zero hU hFreg (t₁ := -1) (t₂ := 1) (y := y) (Y := Y)
    le_rfl (by norm_num) le_rfl
    (fun t _ => by have : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
                   linarith)
    (fun t ht s hs => by
      refine hU_sub _ (by simpa using harc_re_le t ht) ?_ (by simpa using hs.2)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [← harc_im_eq t ht]; exact hs.1)
    (fun u hu => by
      have harc1 : (arc (-1)).re = -1 ∧ (arc 1).re = 1 := by rw [arc_re, arc_re]; norm_num
      rw [harc1.1, harc1.2] at hu
      refine hU_sub _ (by simpa [abs_le] using hu) ?_ (by simp)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hsq : Real.sqrt (1 - u ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      linarith)
  have harc_end : (arc (-1)).re = -1 ∧ (arc (-1)).im = 0 ∧ (arc 1).re = 1 ∧ (arc 1).im = 0 := by
    rw [arc_re, arc_im, arc_re, arc_im]; norm_num
  rw [harc_end.1, harc_end.2.1, harc_end.2.2.1, harc_end.2.2.2, zero_add] at hF0
  have h1c : (((1 : ℝ) : ℂ)) = (1 : ℂ) := by simp
  have hm1c : (((-1 : ℝ) : ℂ)) = (-1 : ℂ) := by simp
  rw [h1c, hm1c] at hF0
  have hnot_arc : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, arc t + (y : ℂ) * Complex.I ∈ U ∧ arc t + (y : ℂ) * Complex.I ∉ S := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    refine ⟨hU_sub _ (by simpa using harc_re_le t ht) ?_ ?_, fun hmem => ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [harc_im_eq t ht]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      have : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
      linarith
    · have hp := hS _ hmem
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hp
      rw [harc_im_eq t ht] at hp
      linarith [hp.2.2.1]
  have hnot_v1 : ∀ s ∈ Set.uIcc y Y, (1 : ℂ) + (s : ℂ) * Complex.I ∈ U ∧ (1 : ℂ) + (s : ℂ) * Complex.I ∉ S := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    refine ⟨hU_sub _ (by simp) (by simp [hs.1]) (by simp [hs.2]), fun hmem => ?_⟩
    have hp := hS _ hmem; simp at hp
  have hnot_vm1 : ∀ s ∈ Set.uIcc y Y, (-1 : ℂ) + (s : ℂ) * Complex.I ∈ U ∧ (-1 : ℂ) + (s : ℂ) * Complex.I ∉ S := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    refine ⟨hU_sub _ (by simp) (by simp [hs.1]) (by simp [hs.2]), fun hmem => ?_⟩
    have hp := hS _ hmem; simp at hp
  have hnot_top : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, (u : ℂ) + (Y : ℂ) * Complex.I ∈ U ∧ (u : ℂ) + (Y : ℂ) * Complex.I ∉ S := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    refine ⟨hU_sub _ (by simpa [abs_le] using hu) (by
      simp; have : Real.sqrt (1 - u ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith); linarith) (by simp),
      fun hmem => ?_⟩
    have hp := hS _ hmem; simp at hp
  have hcongr_arc : (∫ t : ℝ in (-1 : ℝ)..1, speed t * f (arc t + (y : ℂ) * Complex.I)) =
      (∫ t : ℝ in (-1 : ℝ)..1, speed t * Freg (arc t + (y : ℂ) * Complex.I)) +
      ∑ p ∈ S, r p * (∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) :=
    intervalIntegral_split_poles speed_cont.continuousOn (arc_cont.add continuous_const).continuousOn
      (hFreg.continuousOn.comp (arc_cont.add continuous_const).continuousOn fun t ht => (hnot_arc t ht).1)
      (fun t ht => (hnot_arc t ht).2) (fun t ht => heq _ (hnot_arc t ht).1 (hnot_arc t ht).2)
  have hcongr_v1 : (∫ s : ℝ in y..Y, f ((1 : ℂ) + (s : ℂ) * Complex.I)) =
      (∫ s : ℝ in y..Y, Freg ((1 : ℂ) + (s : ℂ) * Complex.I)) +
      ∑ p ∈ S, r p * (∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) := by
    have hγ1 : ContinuousOn (fun s : ℝ => (1 : ℂ) + (s : ℂ) * Complex.I) (Set.uIcc y Y) := by fun_prop
    have h := intervalIntegral_split_poles (w := fun _ => (1 : ℂ))
      (γ := fun s : ℝ => (1 : ℂ) + (s : ℂ) * Complex.I)
      (f := fun s : ℝ => f ((1 : ℂ) + (s : ℂ) * Complex.I))
      (Freg := fun s : ℝ => Freg ((1 : ℂ) + (s : ℂ) * Complex.I))
      continuousOn_const hγ1
      (hFreg.continuousOn.comp hγ1 fun s hs => (hnot_v1 s hs).1)
      (fun s hs => (hnot_v1 s hs).2) (fun s hs => heq _ (hnot_v1 s hs).1 (hnot_v1 s hs).2)
    simpa only [one_mul] using h
  have hcongr_vm1 : (∫ s : ℝ in y..Y, f ((-1 : ℂ) + (s : ℂ) * Complex.I)) =
      (∫ s : ℝ in y..Y, Freg ((-1 : ℂ) + (s : ℂ) * Complex.I)) +
      ∑ p ∈ S, r p * (∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) := by
    have hγ2 : ContinuousOn (fun s : ℝ => (-1 : ℂ) + (s : ℂ) * Complex.I) (Set.uIcc y Y) := by fun_prop
    have h := intervalIntegral_split_poles (w := fun _ => (1 : ℂ))
      (γ := fun s : ℝ => (-1 : ℂ) + (s : ℂ) * Complex.I)
      (f := fun s : ℝ => f ((-1 : ℂ) + (s : ℂ) * Complex.I))
      (Freg := fun s : ℝ => Freg ((-1 : ℂ) + (s : ℂ) * Complex.I))
      continuousOn_const hγ2
      (hFreg.continuousOn.comp hγ2 fun s hs => (hnot_vm1 s hs).1)
      (fun s hs => (hnot_vm1 s hs).2) (fun s hs => heq _ (hnot_vm1 s hs).1 (hnot_vm1 s hs).2)
    simpa only [one_mul] using h
  have hcongr_top : (∫ u : ℝ in (-1 : ℝ)..1, f ((u : ℂ) + (Y : ℂ) * Complex.I)) =
      (∫ u : ℝ in (-1 : ℝ)..1, Freg ((u : ℂ) + (Y : ℂ) * Complex.I)) +
      ∑ p ∈ S, r p * (∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) := by
    have hγ3 : ContinuousOn (fun u : ℝ => (u : ℂ) + (Y : ℂ) * Complex.I) (Set.uIcc (-1 : ℝ) 1) := by fun_prop
    have h := intervalIntegral_split_poles (w := fun _ => (1 : ℂ))
      (γ := fun u : ℝ => (u : ℂ) + (Y : ℂ) * Complex.I)
      (f := fun u : ℝ => f ((u : ℂ) + (Y : ℂ) * Complex.I))
      (Freg := fun u : ℝ => Freg ((u : ℂ) + (Y : ℂ) * Complex.I))
      continuousOn_const hγ3
      (hFreg.continuousOn.comp hγ3 fun u hu => (hnot_top u hu).1)
      (fun u hu => (hnot_top u hu).2) (fun u hu => heq _ (hnot_top u hu).1 (hnot_top u hu).2)
    simpa only [one_mul] using h
  rw [hcongr_arc, hcongr_v1, hcongr_vm1, hcongr_top]
  have hcomb : ((∫ t : ℝ in (-1 : ℝ)..1, speed t * Freg (arc t + (y : ℂ) * Complex.I)) +
      ∑ p ∈ S, r p * ∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * ((∫ s : ℝ in y..Y, Freg ((1 : ℂ) + (s : ℂ) * Complex.I)) +
        ∑ p ∈ S, r p * ∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) -
      ((∫ u : ℝ in (-1 : ℝ)..1, Freg ((u : ℂ) + (Y : ℂ) * Complex.I)) +
        ∑ p ∈ S, r p * ∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * ((∫ s : ℝ in y..Y, Freg ((-1 : ℂ) + (s : ℂ) * Complex.I)) +
        ∑ p ∈ S, r p * ∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) =
      ((∫ t : ℝ in (-1 : ℝ)..1, speed t * Freg (arc t + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ s : ℝ in y..Y, Freg ((1 : ℂ) + (s : ℂ) * Complex.I)) -
        (∫ u : ℝ in (-1 : ℝ)..1, Freg ((u : ℂ) + (Y : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in y..Y, Freg ((-1 : ℂ) + (s : ℂ) * Complex.I))) +
      ∑ p ∈ S, r p * ((∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) +
        Complex.I * (∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) -
        (∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) -
        Complex.I * (∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹)) := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hsum_eq : (∑ p ∈ S, r p * ∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) +
        (∑ p ∈ S, Complex.I * (r p * ∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹)) -
        (∑ p ∈ S, r p * ∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) -
        (∑ p ∈ S, Complex.I * (r p * ∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹)) =
        ∑ p ∈ S, r p * ((∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) +
          Complex.I * (∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) -
          (∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) -
          Complex.I * (∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linear_combination hsum_eq
  rw [hcomb, hF0, zero_add]
  have hterms : ∑ p ∈ S, r p * ((∫ t : ℝ in (-1 : ℝ)..1, speed t * (arc t + (y : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ s : ℝ in y..Y, ((1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹) -
      (∫ u : ℝ in (-1 : ℝ)..1, ((u : ℂ) + (Y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ s : ℝ in y..Y, ((-1 : ℂ) + (s : ℂ) * Complex.I - p)⁻¹)) =
      ∑ p ∈ S, r p * (2 * (π : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hS p hp
    rw [fund_inv_sub_integral hy hY h1 h2 h3 h4]
  rw [hterms, ← Finset.sum_mul, mul_comm]

lemma hMod_analyticAt {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ hMod z := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr (fun w hw => (hMod_diff hw).differentiableWithinAt) z hz

lemma hMod_mul_phase_tendsto :
    Tendsto (fun z : ℂ => hMod z * HalfLog.Samples.phase z) HalfLog.Samples.high (𝓝 1) := by
  have h1 := HalfLog.Samples.form_lead 1
  have h2 := HalfLog.Samples.theta_limit.pow 3
  rw [one_pow] at h2
  have hdiv := h1.div h2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  have him_half : ∀ᶠ z : ℂ in HalfLog.Samples.high, (1 / 2 : ℝ) ≤ z.im :=
    (eventually_ge_atTop (1 / 2 : ℝ)).filter_mono tendsto_comap
  filter_upwards [him_half] with z hz
  have hth_ne : jacobiTheta z ≠ 0 := by
    intro h0
    have hbd := (theta_high_bounds hz).1
    rw [h0, norm_zero] at hbd
    norm_num at hbd
  have hth3 : jacobiTheta z ^ 3 ≠ 0 := pow_ne_zero 3 hth_ne
  simp only [Pi.div_apply, HalfLog.form, hMod_def, pow_one]
  rw [mul_assoc, mul_div_cancel_left₀ _ hth3]

lemma hMod_logDeriv_tendsto_high (w : ℂ) :
    Tendsto (fun z : ℂ => deriv hMod z / (hMod z - w)) HalfLog.Samples.high (𝓝 (-((π : ℂ) * Complex.I))) := by
  let g : ℂ → ℂ := fun z => hMod z * HalfLog.Samples.phase z - 1
  have hg0 : Tendsto g HalfLog.Samples.high (𝓝 0) := by
    have h := hMod_mul_phase_tendsto.sub_const (1 : ℂ)
    rwa [sub_self] at h
  have hdg0 : Tendsto (deriv g) HalfLog.Samples.high (𝓝 0) := by
    rw [Metric.tendsto_nhds] at hg0 ⊢
    intro ε hε
    have hball := hg0 (ε / 4) (by positivity)
    obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (eventually_comap.mp hball)
    refine eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨max Y 1 + 1, fun y hy z hz => ?_⟩)
    have hzim : max Y 1 + 1 ≤ z.im := hz.symm ▸ hy
    have hr : (0 : ℝ) < 1 / 2 := by norm_num
    have hdiff : DiffContOnCl ℂ g (Metric.ball z (1 / 2)) := by
      have hd : DifferentiableOn ℂ g {ζ : ℂ | 0 < ζ.im} := by
        intro ζ hζ
        exact ((hMod_diff hζ).mul ((differentiableAt_id.const_mul ((π : ℂ) * Complex.I)).cexp)).sub_const 1
          |>.differentiableWithinAt
      refine hd.diffContOnCl_ball fun ζ hζ => ?_
      show 0 < ζ.im
      have h1 := (abs_le.mp (Complex.abs_im_le_norm (ζ - z))).1
      rw [Complex.sub_im] at h1
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      linarith [le_max_right Y 1]
    have hbd : ∀ ζ ∈ Metric.sphere z (1 / 2), ‖g ζ‖ ≤ ε / 4 := by
      intro ζ hζ
      have hdist : ‖ζ - z‖ ≤ 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using le_of_eq hζ
      have h1 := (abs_le.mp (Complex.abs_im_le_norm (ζ - z))).1
      rw [Complex.sub_im] at h1
      have hζY : Y ≤ ζ.im := by linarith [le_max_left Y 1]
      have hd := hY ζ.im hζY ζ rfl
      rw [dist_zero_right] at hd
      exact hd.le
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hbd
    rw [dist_zero_right]
    linarith
  have hnum : Tendsto (fun z : ℂ => deriv hMod z * HalfLog.Samples.phase z)
      HalfLog.Samples.high (𝓝 (-((π : ℂ) * Complex.I))) := by
    have hcomb := hdg0.sub (hMod_mul_phase_tendsto.const_mul ((π : ℂ) * Complex.I))
    rw [mul_one, zero_sub] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [HalfLog.Samples.im_large] with z hz
    have hdg_eq : deriv g z = deriv hMod z * HalfLog.Samples.phase z +
        hMod z * ((π : ℂ) * Complex.I * HalfLog.Samples.phase z) := by
      have h1 : HasDerivAt hMod (deriv hMod z) z := (hMod_diff hz).hasDerivAt
      have h2 : HasDerivAt HalfLog.Samples.phase ((π : ℂ) * Complex.I * HalfLog.Samples.phase z) z := by
        have hlin : HasDerivAt (fun ζ : ℂ => (π : ℂ) * Complex.I * ζ) ((π : ℂ) * Complex.I) z := by
          simpa using (hasDerivAt_id z).const_mul ((π : ℂ) * Complex.I)
        unfold HalfLog.Samples.phase
        simpa only [mul_comm _ (Complex.exp _)] using hlin.cexp
      have h3 : HasDerivAt g (deriv hMod z * HalfLog.Samples.phase z +
          hMod z * ((π : ℂ) * Complex.I * HalfLog.Samples.phase z)) z :=
        (h1.mul h2).sub_const 1
      exact h3.deriv
    rw [hdg_eq]
    ring
  have hden : Tendsto (fun z : ℂ => (hMod z - w) * HalfLog.Samples.phase z)
      HalfLog.Samples.high (𝓝 1) := by
    have h := hMod_mul_phase_tendsto.sub (HalfLog.Samples.phase_zero.const_mul w)
    rw [mul_zero, sub_zero] at h
    refine h.congr fun z => by ring
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr fun z => ?_
  change (deriv hMod z * HalfLog.Samples.phase z) / ((hMod z - w) * HalfLog.Samples.phase z) = _
  rw [mul_div_mul_right _ _ (HalfLog.Samples.phase_ne z)]

lemma hMod_arc_odd_logDeriv {w : ℂ} (hw : w.im ≠ 0) :
    (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * (deriv hMod (arc t) / (hMod (arc t) - w))) = 0 := by
  have hcomp : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      speed (-t) * (deriv hMod (arc (-t)) / (hMod (arc (-t)) - w)) =
      -(speed t * (deriv hMod (arc t) / (hMod (arc t) - w))) := by
    intro t ht
    have hpos := arc_pos ht
    have hneg_pos : 0 < (arc (-t)).im := arc_pos ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq_h : hMod (arc (-t)) = hMod (arc t) := by rw [arc_neg, hMod_S hpos]
    have hder_eq : speed (-t) * deriv hMod (arc (-t)) = -(speed t * deriv hMod (arc t)) := by
      rw [arc_neg, deriv_hMod_S hpos]
      have hs := speed_neg t
      have hsq : (-Complex.I * arc t) ^ 2 = -(arc t ^ 2) := by
        linear_combination (arc t ^ 2) * Complex.I_sq
      rw [hsq] at hs
      linear_combination -(deriv hMod (arc t)) * hs
    rw [heq_h]
    calc
      speed (-t) * (deriv hMod (arc (-t)) / (hMod (arc t) - w))
          = (speed (-t) * deriv hMod (arc (-t))) / (hMod (arc t) - w) := by ring
      _ = (-(speed t * deriv hMod (arc t))) / (hMod (arc t) - w) := by rw [hder_eq]
      _ = -(speed t * (deriv hMod (arc t) / (hMod (arc t) - w))) := by ring
  have href : (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed (-t) * (deriv hMod (arc (-t)) / (hMod (arc (-t)) - w))) =
      ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * (deriv hMod (arc t) / (hMod (arc t) - w)) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_neg_eq_self ((Set.Ioo (-1 : ℝ) 1).indicator
        (fun t => speed t * (deriv hMod (arc t) / (hMod (arc t) - w)))) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hmem : -t ∈ Set.Ioo (-1 : ℝ) 1 ↔ t ∈ Set.Ioo (-1 : ℝ) 1 := by
      simp only [Set.mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [Set.indicator, hmem]
  have hneg_eq : (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed (-t) * (deriv hMod (arc (-t)) / (hMod (arc (-t)) - w))) =
      -(∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * (deriv hMod (arc t) / (hMod (arc t) - w))) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo hcomp
  have h2 : (2 : ℂ) * (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * (deriv hMod (arc t) / (hMod (arc t) - w))) = 0 := by
    linear_combination hneg_eq - href
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def fundOpen (z : ℂ) : Prop := |z.re| < 1 ∧ 1 < ‖z‖ ∧ 0 < z.im

lemma hMod_arc_lifted_logDeriv_tendsto {w : ℂ} (hw : w.im ≠ 0) :
    Tendsto (fun y : ℝ => ∫ t : ℝ in (-1 : ℝ)..1,
      speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
        (hMod (arc t + (y : ℂ) * Complex.I) - w))) (𝓝[>] 0) (𝓝 0) := by
  have hw_pos : 0 < |w.im| := abs_pos.mpr hw
  have hw_norm_pos : 0 < ‖w‖ := lt_of_lt_of_le hw_pos (Complex.abs_im_le_norm w)
  obtain ⟨_, _, _, _, _, d₂, _, _, _, _, _, hd₂, hcone⟩ := hMod_cone_exact
  obtain ⟨Cc, hCc, hdc⟩ := deriv_hMod_cone_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * d₂ / (π * ‖w‖))
  let δ₁ : ℝ := min (1 / 2) (π * ‖w‖ / (2 * d₂ + 1))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_half : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hcone_small : ∀ z : ℂ, 0 < z.im → z.im ≤ δ₁ → (|z.re - 1| ≤ z.im ∨ |z.re + 1| ≤ z.im) →
      ‖hMod z‖ ≤ ‖w‖ / 2 ∧ ‖deriv hMod z‖ ≤ Cc * (2 / π ^ 2) := by
    intro z hz hzim hca
    obtain ⟨v, hvim, hvre, _, hheq, hdheq⟩ := cone_shift_both hz hca
    have hv_pos : 0 < v.im := by rw [hvim]; exact hz
    have hv_le1 : v.im ≤ 1 := by rw [hvim]; linarith
    have hv_le34 : v.im ≤ 3 / 4 := by rw [hvim]; linarith
    have hY_lo : 1 / (2 * z.im) ≤ (-1 / v).im := by rw [← hvim]; exact (cone_inv_im hv_pos hvre).1
    have hexp_le : Real.exp (-2 * π * (-1 / v).im) ≤ Real.exp (-π / z.im) := by
      apply Real.exp_le_exp.mpr
      have h1 : 2 * π * (1 / (2 * z.im)) = π / z.im := by field_simp [hz.ne']
      have h2 := mul_le_mul_of_nonneg_left hY_lo (by positivity : (0 : ℝ) ≤ 2 * π)
      have ha1 : -2 * π * (-1 / v).im = -(2 * π * (-1 / v).im) := by ring
      have ha2 : -π / z.im = -(π / z.im) := by ring
      linarith
    constructor
    · have hh := (hcone v hv_pos hv_le1 hvre).2.2.2
      rw [← hheq] at hh
      have he1 := exp_neg_inv_le_pow π Real.pi_pos 1 hz
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at he1
      have hle_d : δ₁ ≤ π * ‖w‖ / (2 * d₂ + 1) := min_le_right _ _
      have h1 : d₂ * (z.im / π) ≤ ‖w‖ / 2 := by
        have h2 : d₂ * (z.im / π) ≤ d₂ * (δ₁ / π) := by gcongr
        refine h2.trans ?_
        have h3 : δ₁ / π ≤ ‖w‖ / (2 * d₂ + 1) := by
          rw [div_le_iff₀ Real.pi_pos]
          calc
            δ₁ ≤ π * ‖w‖ / (2 * d₂ + 1) := hle_d
            _ = ‖w‖ / (2 * d₂ + 1) * π := by ring
        have h4 : d₂ * (δ₁ / π) ≤ d₂ * (‖w‖ / (2 * d₂ + 1)) := mul_le_mul_of_nonneg_left h3 hd₂.le
        refine h4.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact hh.trans ((mul_le_mul_of_nonneg_left (hexp_le.trans he1) hd₂.le).trans h1)
    · have hd := hdc v hv_pos hv_le34 hvre
      rw [← hdheq, hvim] at hd
      have he2 := exp_neg_inv_le_pow π Real.pi_pos 2 hz
      have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac2] at he2
      refine hd.trans ?_
      have h1 : Cc * (z.im ^ 2)⁻¹ * Real.exp (-2 * π * (-1 / v).im) ≤
          Cc * (z.im ^ 2)⁻¹ * (2 * (z.im / π) ^ 2) :=
        mul_le_mul_of_nonneg_left (hexp_le.trans he2) (by positivity)
      refine h1.trans_eq ?_
      rw [div_pow]
      field_simp [hz.ne', Real.pi_pos.ne']
  have hcomp_exists : ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ ≤ 1 / 4 ∧ ∃ M : ℝ, 0 < M ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) y₀, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        δ₁ ≤ (arc t + (y : ℂ) * Complex.I).im →
        ‖hMod (arc t + (y : ℂ) * Complex.I) - w‖ ≥ |w.im| / 2 ∧
        ‖deriv hMod (arc t + (y : ℂ) * Complex.I)‖ ≤ M := by
    let K : Set ℂ := Metric.closedBall (0 : ℂ) 2 ∩ {z : ℂ | δ₁ / 2 ≤ z.im}
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hdiffK : DifferentiableOn ℂ hMod {z : ℂ | 0 < z.im} := fun z hz => (hMod_diff hz).differentiableWithinAt
    have hKsub : K ⊆ {z : ℂ | 0 < z.im} := fun z hz => by
      show 0 < z.im; have h1 : δ₁ / 2 ≤ z.im := hz.2; linarith [hδ₁_pos]
    have hcont_h : ContinuousOn hMod K := hdiffK.continuousOn.mono hKsub
    have hcont_d : ContinuousOn (deriv hMod) K :=
      (hdiffK.deriv (isOpen_lt continuous_const Complex.continuous_im)).continuousOn.mono hKsub
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont_d
    have hucont : UniformContinuousOn hMod K := hK.uniformContinuousOn_of_continuous hcont_h
    rw [Metric.uniformContinuousOn_iff] at hucont
    obtain ⟨r, hr, hr_bd⟩ := hucont (|w.im| / 2) (half_pos hw_pos)
    let y₀ : ℝ := min (1 / 4) (min (δ₁ / 2) (r / 2))
    have hy₀_pos : 0 < y₀ := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hr))
    refine ⟨y₀, hy₀_pos, min_le_left _ _, max M₀ 1, by positivity, fun y hy t ht him => ?_⟩
    have hy_d : y < δ₁ / 2 := hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy_r : y < r / 2 := hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmem1 : arc t + (y : ℂ) * Complex.I ∈ K := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        refine (norm_add_le _ _).trans ?_
        rw [arc_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1, Complex.norm_I, mul_one]
        have hy4 : y ≤ 1 / 4 := hy.2.le.trans (min_le_left _ _)
        linarith
      · show δ₁ / 2 ≤ (arc t + (y : ℂ) * Complex.I).im; linarith
    have hmem0 : arc t ∈ K := by
      refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, arc_norm]; norm_num, ?_⟩
      show δ₁ / 2 ≤ (arc t).im
      have him_eq : (arc t + (y : ℂ) * Complex.I).im = (arc t).im + y := by simp
      linarith
    have hdist : dist (arc t + (y : ℂ) * Complex.I) (arc t) < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy.1, Complex.norm_I, mul_one]
      linarith
    have hdiff_lt := hr_bd _ hmem1 _ hmem0 hdist
    rw [dist_eq_norm] at hdiff_lt
    have h0_ge : |w.im| ≤ ‖hMod (arc t) - w‖ := by
      have him0 := (hMod_arc_pos_real ht).1
      have h1 := Complex.abs_im_le_norm (hMod (arc t) - w)
      rw [Complex.sub_im, him0, zero_sub, abs_neg] at h1
      exact h1
    constructor
    · have htri := norm_sub_norm_le (hMod (arc t) - w) (hMod (arc t) - hMod (arc t + (y : ℂ) * Complex.I))
      have heq : (hMod (arc t) - w) - (hMod (arc t) - hMod (arc t + (y : ℂ) * Complex.I)) =
          hMod (arc t + (y : ℂ) * Complex.I) - w := by ring
      have hrev : ‖hMod (arc t) - hMod (arc t + (y : ℂ) * Complex.I)‖ =
          ‖hMod (arc t + (y : ℂ) * Complex.I) - hMod (arc t)‖ := norm_sub_rev _ _
      rw [heq, hrev] at htri
      linarith
    · exact (hM₀ _ hmem1).trans (le_max_left _ _)
  obtain ⟨y₀, hy₀_pos, hy₀_le, M, hM_pos, hM_bd⟩ := hcomp_exists
  let B : ℝ := 2 * max (Cc * (2 / π ^ 2) / (‖w‖ / 2)) (M / (|w.im| / 2))
  have hcongr : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ t : ℝ in (-1 : ℝ)..1,
        speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
          (hMod (arc t + (y : ℂ) * Complex.I) - w))) =
      ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1,
        speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
          (hMod (arc t + (y : ℂ) * Complex.I) - w)) := by
    filter_upwards with y
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine (Tendsto.congr' (hcongr.mono fun y hy => hy.symm) ?_)
  rw [← hMod_arc_odd_logDeriv hw]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_
  · filter_upwards [Ioo_mem_nhdsGT hy₀_pos] with y hy
    have hcont : ContinuousOn (fun t : ℝ => speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
        (hMod (arc t + (y : ℂ) * Complex.I) - w))) (Set.Ioo (-1 : ℝ) 1) := by
      intro t ht
      have him : 0 < (arc t + (y : ℂ) * Complex.I).im := by simp; linarith [arc_pos ht, hy.1]
      have hne : hMod (arc t + (y : ℂ) * Complex.I) - w ≠ 0 := by
        rcases le_or_gt (arc t + (y : ℂ) * Complex.I).im δ₁ with hlo | hhi
        · have hca : |(arc t + (y : ℂ) * Complex.I).re - 1| ≤ (arc t + (y : ℂ) * Complex.I).im ∨
              |(arc t + (y : ℂ) * Complex.I).re + 1| ≤ (arc t + (y : ℂ) * Complex.I).im := by
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, zero_add]
            exact (arc_cone ht).imp (fun h => by linarith [hy.1]) (fun h => by linarith [hy.1])
          have h1 := (hcone_small _ him hlo hca).1
          intro h0
          have h2 : hMod (arc t + (y : ℂ) * Complex.I) = w := sub_eq_zero.mp h0
          rw [h2] at h1; linarith
        · have h1 := (hM_bd y hy t ht hhi.le).1
          intro h0; rw [h0, norm_zero] at h1; linarith
      have hd_h := (hMod_diff him).continuousAt
      have hd_dh := (hMod_analyticAt him).deriv.continuousAt
      have hc_arg : ContinuousAt (fun u : ℝ => arc u + (y : ℂ) * Complex.I) t :=
        arc_cont.continuousAt.add continuousAt_const
      exact (speed_cont.continuousAt.mul
        ((hd_dh.comp (f := fun u : ℝ => arc u + (y : ℂ) * Complex.I) hc_arg).div
          ((hd_h.comp (f := fun u : ℝ => arc u + (y : ℂ) * Complex.I) hc_arg).sub continuousAt_const) hne)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhdsGT hy₀_pos] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have him : 0 < (arc t + (y : ℂ) * Complex.I).im := by simp; linarith [arc_pos ht, hy.1]
    rw [norm_mul, norm_div]
    refine mul_le_mul (speed_bound t) ?_ (by positivity) (by norm_num)
    rcases le_or_gt (arc t + (y : ℂ) * Complex.I).im δ₁ with hlo | hhi
    · have hca : |(arc t + (y : ℂ) * Complex.I).re - 1| ≤ (arc t + (y : ℂ) * Complex.I).im ∨
          |(arc t + (y : ℂ) * Complex.I).re + 1| ≤ (arc t + (y : ℂ) * Complex.I).im := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        exact (arc_cone ht).imp (fun h => by linarith [hy.1]) (fun h => by linarith [hy.1])
      obtain ⟨hh, hd⟩ := hcone_small _ him hlo hca
      have hden : ‖w‖ / 2 ≤ ‖hMod (arc t + (y : ℂ) * Complex.I) - w‖ := by
        have htri := norm_sub_norm_le w (hMod (arc t + (y : ℂ) * Complex.I))
        rw [norm_sub_rev] at htri; linarith
      exact (div_le_div₀ (by positivity) hd (by positivity) hden).trans (le_max_left _ _)
    · obtain ⟨hden, hd⟩ := hM_bd y hy t ht hhi.le
      exact (div_le_div₀ (by positivity) hd (by positivity) hden).trans (le_max_right _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have him : 0 < (arc t).im := arc_pos ht
    have hne : hMod (arc t) - w ≠ 0 := by
      intro h0
      have hi := congrArg Complex.im h0
      rw [Complex.sub_im, (hMod_arc_pos_real ht).1, zero_sub, Complex.zero_im, neg_eq_zero] at hi
      exact hw hi
    have h0_eq : arc t + ((0 : ℝ) : ℂ) * Complex.I = arc t := by simp
    have hd_h : ContinuousAt hMod (arc t + ((0 : ℝ) : ℂ) * Complex.I) := by rw [h0_eq]; exact (hMod_diff him).continuousAt
    have hd_dh : ContinuousAt (deriv hMod) (arc t + ((0 : ℝ) : ℂ) * Complex.I) := by rw [h0_eq]; exact (hMod_analyticAt him).deriv.continuousAt
    have hne0 : hMod (arc t + ((0 : ℝ) : ℂ) * Complex.I) - w ≠ 0 := by rwa [h0_eq]
    have hc_arg : ContinuousAt (fun y : ℝ => arc t + (y : ℂ) * Complex.I) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hc_at : ContinuousAt (fun y : ℝ => speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
        (hMod (arc t + (y : ℂ) * Complex.I) - w))) 0 :=
      continuousAt_const.mul ((hd_dh.comp (f := fun y : ℝ => arc t + (y : ℂ) * Complex.I) hc_arg).div
        ((hd_h.comp (f := fun y : ℝ => arc t + (y : ℂ) * Complex.I) hc_arg).sub continuousAt_const) hne0)
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      (hc_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))

lemma hMod_order_ne_top (w : ℂ) {z : ℂ} (hz : 0 < z.im) :
    analyticOrderAt (fun ζ : ℂ => hMod ζ - w) z ≠ ⊤ := by
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconn : IsPreconnected {ζ : ℂ | 0 < ζ.im} :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun ζ : ℂ => hMod ζ - w) {ζ : ℂ | 0 < ζ.im} :=
    fun ζ hζ => (hMod_analyticAt hζ).sub analyticAt_const
  intro htop
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz
    (analyticOrderAt_eq_top.mp htop)
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨Y, hY⟩ := exists_nat_gt ((‖w‖ + 1) / (e₁ * π) + 1)
  have hY_ge : (1 / 2 : ℝ) ≤ (Y : ℝ) := by linarith [show (0 : ℝ) ≤ (‖w‖ + 1) / (e₁ * π) by positivity]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hmem : (Complex.I * (Y : ℂ)) ∈ {ζ : ℂ | 0 < ζ.im} := by
    show 0 < (Complex.I * (Y : ℂ)).im
    simp [hY_pos]
  have h0 : hMod (Complex.I * (Y : ℂ)) - w = 0 := hzero hmem
  have hbd := (hhigh (Complex.I * (Y : ℂ)) (by simpa using hY_ge)).1
  have heq : hMod (Complex.I * (Y : ℂ)) = w := sub_eq_zero.mp h0
  rw [heq] at hbd
  have hexp : π * (Y : ℝ) ≤ Real.exp (π * (Y : ℝ)) := by linarith [Real.add_one_le_exp (π * (Y : ℝ))]
  have him : (Complex.I * (Y : ℂ)).im = (Y : ℝ) := by simp
  rw [him] at hbd
  have hmul : e₁ * (π * (Y : ℝ)) ≤ ‖w‖ := (mul_le_mul_of_nonneg_left hexp he₁.le).trans hbd
  have hlt : (‖w‖ + 1) < e₁ * (π * (Y : ℝ)) := by
    have h1 : (‖w‖ + 1) / (e₁ * π) < (Y : ℝ) := by linarith
    have h2 := (div_lt_iff₀ (by positivity : 0 < e₁ * π)).mp h1
    linarith
  linarith

end Ux01Proof
