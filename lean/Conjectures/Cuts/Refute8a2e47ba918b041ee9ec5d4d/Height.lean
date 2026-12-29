import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Weak

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from nero-oss, sub_2851c817f28b1d2167001ed8166a90f7.
-- Rebased the imports to incorporate the family in the quantitative result.

/- Adapted from the proof by kent234535, Left to Solve PR 396532.
   https://github.com/lefttosolve2/open-math-agents/pull/396532
   Revision eb8d500bdd6cbdc9129d2c4b7875a22bc0e632b9.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Model declarations from google-deepmind/formal-conjectures,
   Copyright 2025 The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE in the repository root.
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for Goldbach by nero-oss: split modules, isolate the model,
   retain the integral scaling witness and use the frozen pair statement. -/

open scoped nonZeroDivisors NumberField
open EllipticCurveRank WeierstrassCurve Polynomial
namespace Family22


/- Section 3: Naive height, approximate parallelogram law, and infinite descent -/

section HeightDescent

variable (E : RatEllipticCurve)

noncomputable def naiveHeight (P : E.toWeierstrass.Point) : ℝ :=
  Height.logHeight P.xRep

lemma naiveHeight_zero : naiveHeight E 0 = 0 := by
  simp only [naiveHeight, WeierstrassCurve.Affine.Point.xRep_zero]
  rw [Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight, Height.logHeight₁_zero]

lemma naiveHeight_some {x y : ℚ} (h : E.toWeierstrass.Nonsingular x y) :
    naiveHeight E (.some x y h) = Height.logHeight₁ x := by
  simp only [naiveHeight, WeierstrassCurve.Affine.Point.xRep_some]
  exact (Height.logHeight₁_eq_logHeight x).symm

lemma naiveHeight_nonneg (P : E.toWeierstrass.Point) : 0 ≤ naiveHeight E P := by
  rcases P with _ | ⟨x, y, h⟩
  · change 0 ≤ naiveHeight E 0
    rw [naiveHeight_zero]
  · rw [naiveHeight_some]
    exact Height.zero_le_logHeight₁ x

lemma naiveHeight_neg (P : E.toWeierstrass.Point) : naiveHeight E (-P) = naiveHeight E P := by
  simp only [naiveHeight, WeierstrassCurve.Affine.Point.xRep_neg]

lemma naiveHeight_finite_le (B : ℝ) :
    { P : E.toWeierstrass.Point | naiveHeight E P ≤ B }.Finite := by
  let Sx : Set ℚ := { x : ℚ | Height.logHeight₁ x ≤ B }
  have hSx : Sx.Finite := NumberField.finite_setOfPred_logHeight₁_le ℚ B
  have hfib : ∀ x : ℚ, ({ P : E.toWeierstrass.Point | P.xRep = ![x, 1] }).Finite := by
    intro x
    by_cases hne : ({ P : E.toWeierstrass.Point | P.xRep = ![x, 1] }).Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      refine (Set.Finite.insert P₀ (Set.finite_singleton (-P₀))).subset ?_
      intro P hP
      have hrep : P.xRep = P₀.xRep := hP.trans hP₀.symm
      rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have hsub : { P : E.toWeierstrass.Point | naiveHeight E P ≤ B } ⊆
      ({(0 : E.toWeierstrass.Point)} ∪ ⋃ x ∈ Sx, { P : E.toWeierstrass.Point | P.xRep = ![x, 1] }) := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · left; rfl
    · right
      refine Set.mem_biUnion ?_ rfl
      simpa [Sx, naiveHeight_some] using hP
  exact ((Set.finite_singleton _).union (hSx.biUnion fun x _ => hfib x)).subset hsub

private lemma max_three_sym2_bounds (a b c d : ℝ) :
    max |a| |b| * max |c| |d| ≤ 2 * max (max |a * c| |a * d + b * c|) |b * d| ∧
    max (max |a * c| |a * d + b * c|) |b * d| ≤ 2 * (max |a| |b| * max |c| |d|) := by
  set M := max (max |a * c| |a * d + b * c|) |b * d|
  set P := max |a| |b| * max |c| |d|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
  have hac : |a * c| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hadbc : |a * d + b * c| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbd : |b * d| ≤ M := le_max_right _ _
  have had : |a * d| ≤ 2 * M := by
    by_cases h : |b * c| ≤ |a * d| / 2
    · have htri : |a * d| - |b * c| ≤ |a * d + b * c| := by
        have h1 := abs_sub_abs_le_abs_sub (a * d) (-(b * c))
        simp only [sub_neg_eq_add, abs_neg] at h1
        exact h1
      linarith
    · push Not at h
      have hsq : |a * d| ^ 2 ≤ (2 * M) ^ 2 := by
        have hmul : |a * d| * |b * c| = |a * c| * |b * d| := by
          simp only [abs_mul]; ring
        have hle : |a * c| * |b * d| ≤ M * M :=
          mul_le_mul hac hbd (abs_nonneg _) hM0
        nlinarith [abs_nonneg (a * d)]
      nlinarith [abs_nonneg (a * d)]
  have hbc : |b * c| ≤ 2 * M := by
    by_cases h : |a * d| ≤ |b * c| / 2
    · have htri : |b * c| - |a * d| ≤ |a * d + b * c| := by
        have h1 := abs_sub_abs_le_abs_sub (b * c) (-(a * d))
        simp only [sub_neg_eq_add, abs_neg, add_comm (b * c)] at h1
        exact h1
      linarith
    · push Not at h
      have hsq : |b * c| ^ 2 ≤ (2 * M) ^ 2 := by
        have hmul : |b * c| * |a * d| = |a * c| * |b * d| := by
          simp only [abs_mul]; ring
        have hle : |a * c| * |b * d| ≤ M * M :=
          mul_le_mul hac hbd (abs_nonneg _) hM0
        nlinarith [abs_nonneg (b * c)]
      nlinarith [abs_nonneg (b * c)]
  constructor
  · have hP_eq : P = max (max |a * c| |a * d|) (max |b * c| |b * d|) := by
      simp only [P, abs_mul]
      rcases le_total |a| |b| with hab | hba <;> rcases le_total |c| |d| with hcd | hdc
      · rw [max_eq_right hab, max_eq_right hcd]
        have h1 : |a| * |c| ≤ |b| * |d| := mul_le_mul hab hcd (abs_nonneg _) (abs_nonneg _)
        have h2 : |a| * |d| ≤ |b| * |d| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
        have h3 : |b| * |c| ≤ |b| * |d| := mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
        rw [max_eq_right h3, max_eq_right (max_le h1 h2)]
      · rw [max_eq_right hab, max_eq_left hdc]
        have h1 : |a| * |c| ≤ |b| * |c| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
        have h2 : |a| * |d| ≤ |b| * |c| := mul_le_mul hab hdc (abs_nonneg _) (abs_nonneg _)
        have h3 : |b| * |d| ≤ |b| * |c| := mul_le_mul_of_nonneg_left hdc (abs_nonneg _)
        rw [max_eq_left h3, max_eq_right (max_le h1 h2)]
      · rw [max_eq_left hba, max_eq_right hcd]
        have h1 : |a| * |c| ≤ |a| * |d| := mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
        have h2 : |b| * |c| ≤ |a| * |d| := mul_le_mul hba hcd (abs_nonneg _) (abs_nonneg _)
        have h3 : |b| * |d| ≤ |a| * |d| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)
        rw [max_eq_right h1, max_eq_left (max_le h2 h3)]
      · rw [max_eq_left hba, max_eq_left hdc]
        have h1 : |a| * |d| ≤ |a| * |c| := mul_le_mul_of_nonneg_left hdc (abs_nonneg _)
        have h2 : |b| * |c| ≤ |a| * |c| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)
        have h3 : |b| * |d| ≤ |a| * |c| := mul_le_mul hba hdc (abs_nonneg _) (abs_nonneg _)
        rw [max_eq_left h1, max_eq_left (max_le h2 h3)]
    rw [hP_eq]
    exact max_le (max_le (by linarith) had) (max_le hbc (by linarith))
  · have haP : |a| * |c| ≤ P := mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hadP : |a| * |d| ≤ P := mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hbcP : |b| * |c| ≤ P := mul_le_mul (le_max_right _ _) (le_max_left _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hbdP : |b| * |d| ≤ P := mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hP0 : 0 ≤ P := le_trans (mul_nonneg (abs_nonneg _) (abs_nonneg _)) haP
    refine max_le (max_le ?_ ?_) ?_
    · rw [abs_mul]; linarith
    · calc |a * d + b * c| ≤ |a * d| + |b * c| := abs_add_le _ _
        _ = |a| * |d| + |b| * |c| := by simp only [abs_mul]
        _ ≤ P + P := add_le_add hadP hbcP
        _ = 2 * P := by ring
    · rw [abs_mul]; linarith

private lemma gcd_eq_one_of_dvd_one {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (h1 : s.gcd f ∣ 1) : s.gcd f = 1 := by
  have hnorm : normalize (s.gcd f) = s.gcd f := Finset.normalize_gcd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with h | h
  · exact h
  · rw [h] at hnorm
    have hneg : normalize (-1 : ℤ) = 1 := by decide
    omega

private lemma gcd_fin2_eq_one {a b : ℤ} (h : IsCoprime a b) :
    (Finset.univ : Finset (Fin 2)).gcd ![a, b] = 1 := by
  obtain ⟨r, s, hrs⟩ := h
  apply gcd_eq_one_of_dvd_one
  have hd0 : (Finset.univ : Finset (Fin 2)).gcd ![a, b] ∣ a :=
    Finset.gcd_dvd (b := (0 : Fin 2)) (Finset.mem_univ _)
  have hd1 : (Finset.univ : Finset (Fin 2)).gcd ![a, b] ∣ b :=
    Finset.gcd_dvd (b := (1 : Fin 2)) (Finset.mem_univ _)
  rw [← hrs]
  exact dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)

private lemma gcd_sym2_eq_one {a b c d : ℤ} (h1 : IsCoprime a b) (h2 : IsCoprime c d) :
    (Finset.univ : Finset (Fin 3)).gcd ![a * c, a * d + b * c, b * d] = 1 := by
  obtain ⟨r, s, hrs⟩ := h1
  obtain ⟨t, u, htu⟩ := h2
  set g := (Finset.univ : Finset (Fin 3)).gcd ![a * c, a * d + b * c, b * d]
  have hd0 : g ∣ a * c := Finset.gcd_dvd (b := (0 : Fin 3)) (Finset.mem_univ _)
  have hd1 : g ∣ a * d + b * c := Finset.gcd_dvd (b := (1 : Fin 3)) (Finset.mem_univ _)
  have hd2 : g ∣ b * d := Finset.gcd_dvd (b := (2 : Fin 3)) (Finset.mem_univ _)
  have hcomb : (r * t * (a * c) + s * u * (b * d)) ^ 2 +
      2 * (r * t * (a * c) + s * u * (b * d)) * (r * u * (a * d) + s * t * (b * c)) +
      (r ^ 2 * u ^ 2 * (a * d) + s ^ 2 * t ^ 2 * (b * c)) * (a * d + b * c) +
      (2 * r * s * t * u - r ^ 2 * u ^ 2 - s ^ 2 * t ^ 2) * (a * c) * (b * d) = 1 := by
    have hprod : (r * a + s * b) * (t * c + u * d) = 1 := by rw [hrs, htu, mul_one]
    have hsq : ((r * a + s * b) * (t * c + u * d)) ^ 2 = 1 := by rw [hprod, one_pow]
    linear_combination hsq
  have hd_X : g ∣ r * t * (a * c) + s * u * (b * d) :=
    dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd2 _)
  have hd_one : g ∣ 1 := by
    rw [← hcomb]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · rw [sq]; exact dvd_mul_of_dvd_right hd_X _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_X _) _
    · exact dvd_mul_of_dvd_right hd1 _
    · exact dvd_mul_of_dvd_right hd2 _
  exact gcd_eq_one_of_dvd_one hd_one

private lemma xRep_coprime_int (P : E.toWeierstrass.Point) :
    ∃ (a b : ℤ) (c : ℚ), c ≠ 0 ∧ IsCoprime a b ∧ P.xRep = c • ![(a : ℚ), (b : ℚ)] := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, 0, 1, one_ne_zero, isCoprime_one_left, ?_⟩
    ext i; fin_cases i <;> simp [WeierstrassCurve.Affine.Point.xRep]
  · refine ⟨x.num, (x.den : ℤ), ((x.den : ℚ))⁻¹, inv_ne_zero (Nat.cast_ne_zero.mpr x.den_nz),
      Rat.isCoprime_num_den x, ?_⟩
    have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    ext i
    fin_cases i
    · change x = (x.den : ℚ)⁻¹ * (x.num : ℚ)
      rw [inv_mul_eq_div, Rat.num_div_den]
    · change (1 : ℚ) = (x.den : ℚ)⁻¹ * ((x.den : ℤ) : ℚ)
      rw [Int.cast_natCast, inv_mul_cancel₀ hd]

lemma abs_logHeight_sym2x_sub_le (P Q : E.toWeierstrass.Point) :
    |Height.logHeight (P.sym2x Q) - (naiveHeight E P + naiveHeight E Q)| ≤ Real.log 2 := by
  obtain ⟨a, b, c₁, hc₁, hcop₁, hP⟩ := xRep_coprime_int E P
  obtain ⟨c, d, c₂, hc₂, hcop₂, hQ⟩ := xRep_coprime_int E Q
  have hgcd₁ : (Finset.univ : Finset (Fin 2)).gcd ![a, b] = 1 := gcd_fin2_eq_one hcop₁
  have hgcd₂ : (Finset.univ : Finset (Fin 2)).gcd ![c, d] = 1 := gcd_fin2_eq_one hcop₂
  have hgcd₃ : (Finset.univ : Finset (Fin 3)).gcd ![a * c, a * d + b * c, b * d] = 1 :=
    gcd_sym2_eq_one hcop₁ hcop₂
  have hsym : P.sym2x Q = (c₁ * c₂) •
      (((↑) : ℤ → ℚ) ∘ ![a * c, a * d + b * c, b * d]) := by
    ext i
    simp only [WeierstrassCurve.Affine.Point.sym2x, hP, hQ, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    fin_cases i <;> simp <;> ring
  have hsup2 : ∀ u v : ℤ, (⨆ i : Fin 2, |![u, v] i|) = max |u| |v| := fun u v =>
    le_antisymm (ciSup_le fun i => by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le (f := fun i : Fin 2 => |![u, v] i|) 0 le_rfl)
        (Finite.le_ciSup_of_le (f := fun i : Fin 2 => |![u, v] i|) 1 le_rfl))
  have hsup3 : ∀ u v w : ℤ, (⨆ i : Fin 3, |![u, v, w] i|) = max (max |u| |v|) |w| := fun u v w =>
    le_antisymm
      (ciSup_le fun i => by
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _)
      (max_le (max_le (Finite.le_ciSup_of_le (f := fun i : Fin 3 => |![u, v, w] i|) 0 le_rfl)
        (Finite.le_ciSup_of_le (f := fun i : Fin 3 => |![u, v, w] i|) 1 le_rfl))
        (Finite.le_ciSup_of_le (f := fun i : Fin 3 => |![u, v, w] i|) 2 le_rfl))
  have hmhP : Height.mulHeight P.xRep = max |(a : ℝ)| |(b : ℝ)| := by
    rw [hP, Height.mulHeight_smul_eq_mulHeight _ hc₁]
    have hcomp : ![(a : ℚ), (b : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd₁, hsup2]
    push_cast; rfl
  have hmhQ : Height.mulHeight Q.xRep = max |(c : ℝ)| |(d : ℝ)| := by
    rw [hQ, Height.mulHeight_smul_eq_mulHeight _ hc₂]
    have hcomp : ![(c : ℚ), (d : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![c, d] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd₂, hsup2]
    push_cast; rfl
  have hmhS : Height.mulHeight (P.sym2x Q) =
      max (max |(a : ℝ) * (c : ℝ)| |(a : ℝ) * (d : ℝ) + (b : ℝ) * (c : ℝ)|)
        |(b : ℝ) * (d : ℝ)| := by
    rw [hsym, Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero hc₁ hc₂),
      Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd₃, hsup3]
    push_cast; rfl
  obtain ⟨hlb, hub⟩ := max_three_sym2_bounds (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
  rw [← hmhP, ← hmhQ, ← hmhS] at hlb hub
  have hPpos : 0 < Height.mulHeight P.xRep := Height.mulHeight_pos _
  have hQpos : 0 < Height.mulHeight Q.xRep := Height.mulHeight_pos _
  have hSpos : 0 < Height.mulHeight (P.sym2x Q) := Height.mulHeight_pos _
  have hlog_ub : Height.logHeight (P.sym2x Q) ≤ naiveHeight E P + naiveHeight E Q + Real.log 2 := by
    simp only [naiveHeight, Height.logHeight_eq_log_mulHeight]
    have h1 := Real.log_le_log hSpos hub
    rw [Real.log_mul (by norm_num) (mul_pos hPpos hQpos).ne',
      Real.log_mul hPpos.ne' hQpos.ne'] at h1
    linarith
  have hlog_lb : naiveHeight E P + naiveHeight E Q ≤ Height.logHeight (P.sym2x Q) + Real.log 2 := by
    simp only [naiveHeight, Height.logHeight_eq_log_mulHeight]
    have h1 := Real.log_le_log (mul_pos hPpos hQpos) hlb
    rw [Real.log_mul hPpos.ne' hQpos.ne', Real.log_mul (by norm_num) hSpos.ne'] at h1
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma eval_addSubMap_short (x : Fin 3 → ℚ) :
    (fun i => (WeierstrassCurve.addSubMap E.toWeierstrass i).eval x) =
      ![x 0 ^ 2 - 2 * (E.A : ℚ) * x 0 * x 2 - 4 * (E.B : ℚ) * x 1 * x 2 + (E.A : ℚ) ^ 2 * x 2 ^ 2,
        2 * x 1 * x 0 + 2 * (E.A : ℚ) * x 1 * x 2 + 4 * (E.B : ℚ) * x 2 ^ 2,
        x 1 ^ 2 - 4 * x 0 * x 2] := by
  ext i
  fin_cases i
  · simp [WeierstrassCurve.addSubMap, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, RatEllipticCurve.toWeierstrass]
  · simp [WeierstrassCurve.addSubMap, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, RatEllipticCurve.toWeierstrass]
  · simp [WeierstrassCurve.addSubMap]

lemma logHeight_addSubMap_sym2x
    (hno : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0)
    (P Q : E.toWeierstrass.Point) :
    Height.logHeight (fun i => (WeierstrassCurve.addSubMap E.toWeierstrass i).eval (P.sym2x Q)) =
      Height.logHeight ((P + Q).sym2x (P - Q)) := by
  rw [eval_addSubMap_short]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, zero_sub,
      WeierstrassCurve.Affine.Point.sym2x_neg_right]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def]
      congr 1; ext i; fin_cases i <;> simp
    · congr 1; ext i; fin_cases i <;> simp <;> ring
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, sub_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring
    · have heq1 : y₁ ^ 2 = x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ) :=
        (short_equation_iff E x₁ y₁).mp h₁.1
      have heq2 : y₂ ^ 2 = x₂ ^ 3 + (E.A : ℚ) * x₂ + (E.B : ℚ) :=
        (short_equation_iff E x₂ y₂).mp h₂.1
      by_cases hx : x₁ = x₂
      · have hy1_ne : y₁ ≠ 0 := short_y_ne_zero_of_no_root E hno h₁.1
        have hyn : y₁ ≠ E.toWeierstrass.negY x₁ y₁ := by
          rw [short_negY]; intro h; exact hy1_ne (by linarith)
        have hslope_eq : E.toWeierstrass.slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁) := by
          have hyn' : y₁ ≠ -y₁ := fun h => hy1_ne (by linarith)
          simp only [WeierstrassCurve.Affine.slope, ↓reduceIte]
          rw [short_negY, ite_eq_right hyn']
          simp only [RatEllipticCurve.toWeierstrass]
          ring
        have haddX_eq : E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁) =
            ((3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁)) ^ 2 - 2 * x₁ := by
          rw [hslope_eq]
          simp only [WeierstrassCurve.Affine.addX, RatEllipticCurve.toWeierstrass]
          ring
        have h4y_ne : 4 * y₁ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy1_ne)
        have hvec : ![(x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1] =
            (4 * y₁ ^ 2) • ![E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁), 1, 0] := by
          rw [haddX_eq]
          ext i
          fin_cases i
          · change (x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
                4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2 =
              (4 * y₁ ^ 2) * (((3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁)) ^ 2 - 2 * x₁)
            field_simp [hy1_ne]
            linear_combination 32 * x₁ * heq1
          · change 2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 +
                4 * (E.B : ℚ) * 1 ^ 2 = (4 * y₁ ^ 2) * 1
            linear_combination -4 * heq1
          · change (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1 = (4 * y₁ ^ 2) * 0
            ring
        have hy_cases : y₁ = y₂ ∨ y₁ = -y₂ := by
          have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq1, heq2, hx]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        rcases hy_cases with hy | hy
        · subst hx; subst hy
          have hsub0 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ = 0 := by
            have h12 : h₁ = h₂ := Subsingleton.elim _ _
            rw [h12, sub_self]
          have hadd2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ =
              WeierstrassCurve.Affine.Point.some _ _
                (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h => hyn h.2)) :=
            WeierstrassCurve.Affine.Point.add_of_Y_ne hyn
          rw [hsub0, hadd2, WeierstrassCurve.Affine.Point.sym2x_some_zero,
            WeierstrassCurve.Affine.Point.sym2x_some_some]
          change Height.logHeight ![(x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1] =
            Height.logHeight ![E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁), 1, 0]
          rw [hvec, Height.logHeight_smul_eq_logHeight _ h4y_ne]
        · subst hx
          have hneg : WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ =
              -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
            rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨rfl, by rw [short_negY]; linarith⟩
          rw [hneg, add_neg_cancel, sub_neg_eq_add]
          have hadd2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
              WeierstrassCurve.Affine.Point.some _ _
                (WeierstrassCurve.Affine.nonsingular_add h₁ h₁ (fun h => hyn h.2)) :=
            WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn
          rw [hadd2, WeierstrassCurve.Affine.Point.sym2x_zero_some,
            WeierstrassCurve.Affine.Point.sym2x_neg_right,
            WeierstrassCurve.Affine.Point.sym2x_some_some]
          change Height.logHeight ![(x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1] =
            Height.logHeight ![E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁), 1, 0]
          rw [hvec, Height.logHeight_smul_eq_logHeight _ h4y_ne]
      · have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hdx2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
        have hadd : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _
              (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h => hx h.1)) :=
          WeierstrassCurve.Affine.Point.add_of_X_ne hx
        have hsub : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _
              (WeierstrassCurve.Affine.nonsingular_add h₁
                ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h₂) (fun h => hx h.1)) := by
          rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
        rw [hadd, hsub, WeierstrassCurve.Affine.Point.sym2x_some_some,
          WeierstrassCurve.Affine.Point.sym2x_some_some]
        have hxp : E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) =
            ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, hx, ↓reduceIte,
            RatEllipticCurve.toWeierstrass]
          ring
        have hxm : E.toWeierstrass.addX x₁ x₂
            (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)) =
            ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
          rw [short_negY]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, hx, ↓reduceIte,
            RatEllipticCurve.toWeierstrass]
          ring
        have hvec : ![(x₁ * x₂) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₂) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₂) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₂) * (x₁ * x₂) + 2 * (E.A : ℚ) * (x₁ + x₂) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) * 1] =
            (x₁ - x₂) ^ 2 • ![E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) *
                E.toWeierstrass.addX x₁ x₂
                  (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
              E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) +
                E.toWeierstrass.addX x₁ x₂
                  (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
              1] := by
          rw [hxp, hxm]
          ext i
          fin_cases i
          · change (x₁ * x₂) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₂) * 1 -
                4 * (E.B : ℚ) * (x₁ + x₂) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2 =
              (x₁ - x₂) ^ 2 * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) *
                (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂))
            field_simp [hdx]
            have hcross : (y₁ ^ 2 - y₂ ^ 2) ^ 2 =
                ((x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ)) -
                  (x₂ ^ 3 + (E.A : ℚ) * x₂ + (E.B : ℚ))) ^ 2 := by
              rw [heq1, heq2]
            linear_combination -hcross +
              2 * (x₁ + x₂) * (x₁ - x₂) ^ 2 * (heq1 + heq2)
          · change 2 * (x₁ + x₂) * (x₁ * x₂) + 2 * (E.A : ℚ) * (x₁ + x₂) * 1 +
                4 * (E.B : ℚ) * 1 ^ 2 =
              (x₁ - x₂) ^ 2 * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) +
                (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂))
            field_simp [hdx]
            linear_combination -2 * heq1 - 2 * heq2
          · change (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) * 1 = (x₁ - x₂) ^ 2 * 1
            ring
        change Height.logHeight ![(x₁ * x₂) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₂) * 1 -
            4 * (E.B : ℚ) * (x₁ + x₂) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
            2 * (x₁ + x₂) * (x₁ * x₂) + 2 * (E.A : ℚ) * (x₁ + x₂) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
            (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) * 1] =
          Height.logHeight ![E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) *
              E.toWeierstrass.addX x₁ x₂
                (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
            E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) +
              E.toWeierstrass.addX x₁ x₂
                (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
            1]
        rw [hvec, Height.logHeight_smul_eq_logHeight _ hdx2]

/-- Approximate parallelogram law for the naive logarithmic height on `E(Q)`. -/
lemma approx_parallelogram (hno : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : E.toWeierstrass.Point,
      |naiveHeight E (P + Q) + naiveHeight E (P - Q) -
        2 * naiveHeight E P - 2 * naiveHeight E Q| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.Affine.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
    E.toWeierstrass
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨max C₀ 0 + 3 * Real.log 2, by linarith [le_max_right C₀ 0], fun P Q => ?_⟩
  have h1 := hC₀ (P.sym2x Q)
  rw [logHeight_addSubMap_sym2x E hno P Q] at h1
  have h2 := abs_logHeight_sym2x_sub_le E (P + Q) (P - Q)
  have h3 := abs_logHeight_sym2x_sub_le E P Q
  have h1' := abs_sub_le_iff.mp h1
  have h2' := abs_sub_le_iff.mp h2
  have h3' := abs_sub_le_iff.mp h3
  have hC0_le : C₀ ≤ max C₀ 0 := le_max_left _ _
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The Mordell-Weil theorem for a rational short Weierstrass elliptic curve whose cubic RHS is
irreducible over `Q`. -/
theorem mordell_weil_of_irreducible [hirr : Fact (Irreducible (cubicRat E.A E.B))] :
    Module.Finite ℤ E.toWeierstrass.Point := by
  classical
  have hno := no_rat_root_of_irreducible E
  obtain ⟨C, hC0, hpara⟩ := approx_parallelogram E hno
  have hfinQ := weak_mordell_weil E
  let Qtyp := E.toWeierstrass.Point ⧸
    (AddMonoidHom.range (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point))
  let _ : Fintype Qtyp := Fintype.ofFinite Qtyp
  let R : Finset E.toWeierstrass.Point := Finset.univ.image (fun c : Qtyp => Quotient.out c)
  have hR_rep : ∀ P : E.toWeierstrass.Point,
      ∃ r ∈ R, ∃ Q : E.toWeierstrass.Point, P = (2 : ℤ) • Q + r := by
    intro P
    let c : Qtyp := QuotientAddGroup.mk P
    let r : E.toWeierstrass.Point := Quotient.out c
    have hr : r ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ c)
    have hmk : QuotientAddGroup.mk r = c := Quotient.out_eq c
    have hdiff : -r + P ∈ AddMonoidHom.range (nsmulAddMonoidHom 2) :=
      (QuotientAddGroup.eq).mp hmk
    obtain ⟨Q, hQ⟩ := hdiff
    refine ⟨r, hr, Q, ?_⟩
    have h2Q : (2 : ℤ) • Q = -r + P := by
      simpa [two_nsmul, two_zsmul] using hQ
    rw [h2Q, add_comm, ← add_assoc, add_neg_cancel, zero_add]
  let MR : ℝ := ∑ r ∈ R, naiveHeight E r
  have hMR_ge : ∀ r ∈ R, naiveHeight E r ≤ MR := fun r hr =>
    Finset.single_le_sum (fun x _ => naiveHeight_nonneg E x) hr
  have hMR0 : 0 ≤ MR := Finset.sum_nonneg fun x _ => naiveHeight_nonneg E x
  let B : ℝ := MR + C + 1
  let S : Set E.toWeierstrass.Point := { Q | naiveHeight E Q ≤ B }
  have hSfin : S.Finite := naiveHeight_finite_le E B
  let G : AddSubgroup E.toWeierstrass.Point := AddSubgroup.closure (S ∪ (R : Set _))
  have hgen : ∀ P : E.toWeierstrass.Point, P ∈ G := by
    intro P
    suffices ∀ n : ℕ, ∀ P : E.toWeierstrass.Point, ⌊2 * naiveHeight E P⌋₊ ≤ n → P ∈ G from
      this ⌊2 * naiveHeight E P⌋₊ P le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn
      by_cases hle : naiveHeight E P ≤ B
      · exact AddSubgroup.subset_closure (Or.inl hle)
      · push Not at hle
        obtain ⟨r, hr, Q, hPQ⟩ := hR_rep P
        have h2Q : (2 : ℤ) • Q = P - r := by
          rw [hPQ]; abel
        have hpara1 := (abs_sub_le_iff.mp (hpara Q Q)).2
        rw [sub_self, naiveHeight_zero, add_zero] at hpara1
        have hQ2 : 4 * naiveHeight E Q - C ≤ naiveHeight E ((2 : ℤ) • Q) := by
          rw [two_zsmul]; linarith
        have hpara2 := (abs_sub_le_iff.mp (hpara P r)).1
        have hPr_nn : 0 ≤ naiveHeight E (P + r) := naiveHeight_nonneg E (P + r)
        have hPmr : naiveHeight E (P - r) ≤ 2 * naiveHeight E P + 2 * MR + C := by
          linarith [hMR_ge r hr]
        have hQ_drop : 2 * naiveHeight E Q + 1 < 2 * naiveHeight E P := by
          rw [h2Q] at hQ2
          linarith
        have hQ_nn : 0 ≤ 2 * naiveHeight E Q := by linarith [naiveHeight_nonneg E Q]
        have hfloor_lt : ⌊2 * naiveHeight E Q⌋₊ < ⌊2 * naiveHeight E P⌋₊ := by
          have h1 : (⌊2 * naiveHeight E Q⌋₊ : ℝ) ≤ 2 * naiveHeight E Q := Nat.floor_le hQ_nn
          have h2 : (⌊2 * naiveHeight E Q⌋₊ + 1 : ℕ) ≤ ⌊2 * naiveHeight E P⌋₊ := by
            refine Nat.le_floor ?_
            push_cast
            linarith
          omega
        have hQ_mem : Q ∈ G := ih ⌊2 * naiveHeight E Q⌋₊ (lt_of_lt_of_le hfloor_lt hn) Q le_rfl
        have hr_mem : r ∈ G := AddSubgroup.subset_closure (Or.inr hr)
        rw [hPQ]
        exact G.add_mem (G.zsmul_mem hQ_mem 2) hr_mem
  have htop : G = ⊤ := eq_top_iff.mpr fun P _ => hgen P
  have hfin_set : (S ∪ (R : Set E.toWeierstrass.Point)).Finite := hSfin.union R.finite_toSet
  rw [Module.Finite.iff_addGroup_fg]
  exact AddGroup.fg_iff.mpr ⟨_, htop, hfin_set⟩

end HeightDescent

end Family22
