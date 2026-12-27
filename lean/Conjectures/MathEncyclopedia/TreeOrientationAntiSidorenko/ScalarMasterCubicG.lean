import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.ScalarMasterCubicGStart

section
namespace ScalarMasterCubicG

open BernsteinCert

private theorem rhs_lin_lower {w L : ℝ} (hw : 0 ≤ w) :
    1 + Real.exp (-(3 / 5) * w) * L ≤
      1 + L + (1 - Real.exp (-(3 / 5) * w)) * max (-L) 0 := by
  have hexp_le : Real.exp (-(3 / 5) * w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  by_cases hL : 0 ≤ L
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; ring_nf; linarith

private theorem r3A_elem_28 {t : ℝ} (ht : 0 ≤ t) :
    (28 - 49 * t) * Real.exp ((7 / 5) * t) ≤ 28 := by
  let f : ℝ → ℝ := fun x => (28 - 49 * x) * Real.exp ((7 / 5) * x)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x => -(49 / 5) * (1 + 7 * x) * Real.exp ((7 / 5) * x))
    · intro x _
      have h1 := hasDerivAt_sub_mul 28 49 x
      have h2 := hasDerivAt_exp_mul (7 / 5) x
      convert h1.fun_mul h2 using 1; ring
    · intro x hx
      have hx0 : 0 ≤ x := hx
      have : 0 ≤ (49 / 5) * (1 + 7 * x) * Real.exp ((7 / 5) * x) := by positivity
      linarith
  have h0t := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [f, mul_zero, sub_zero, Real.exp_zero, mul_one] at h0t
  exact h0t

private theorem r3A_cc_deriv_bound {v : ℝ} (hv0 : 0 ≤ v) (hv37 : v ≤ 3 / 7) :
    ((1 + v) ^ 2 * Real.exp (-(7 / 5) * v)) *
      ((1 + v) * Real.exp (-(7 / 5) * v) * ((3 - 7 * v) / 5)) ≤
      (3 / 5) * Real.exp ((3 / 5) * v) := by

  let q : ℝ → ℝ := fun x => (1 + x) ^ 3 * (3 - 7 * x) * Real.exp (-(17 / 5) * x)
  have hq_anti : AntitoneOn q (Set.Icc 0 (3 / 7)) := by
    apply antitoneOn_Icc_of_hasDerivAt_nonpos
      (f' := fun x => (1 + x) ^ 2 * Real.exp (-(17 / 5) * x) *
        (-(41 / 5) - (72 / 5) * x + (119 / 5) * x ^ 2))
    · intro x _
      have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ 3) (3 * (1 + x) ^ 2) x := by
        have hlin : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) 1 x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
          convert this using 1; ring
        have hpow := hlin.pow 3
        convert hpow using 1; ring
      have h2 := hasDerivAt_sub_mul 3 7 x
      have h3 := hasDerivAt_exp_mul (-(17 / 5)) x
      convert (h1.fun_mul h2).fun_mul h3 using 1; ring
    · intro x hx
      have h1 : 0 ≤ (1 + x) ^ 2 * Real.exp (-(17 / 5) * x) := by positivity
      have h2 : -(41 / 5) - (72 / 5) * x + (119 / 5) * x ^ 2 ≤ 0 := by
        have hx2 : x ^ 2 ≤ (3 / 7) * x := by nlinarith only [hx.1, hx.2]
        linarith only [hx.1, hx2]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hq := hq_anti ⟨le_rfl, by norm_num⟩ ⟨hv0, hv37⟩ hv0
  simp only [q, add_zero, one_pow, mul_zero, sub_zero, Real.exp_zero, mul_one] at hq
  have hmul := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (1 / 5) * Real.exp ((3 / 5) * v))
  have hL : (1 + v) ^ 3 * (3 - 7 * v) * Real.exp (-(17 / 5) * v) * ((1 / 5) * Real.exp ((3 / 5) * v)) =
      ((1 + v) ^ 2 * Real.exp (-(7 / 5) * v)) *
        ((1 + v) * Real.exp (-(7 / 5) * v) * ((3 - 7 * v) / 5)) := by
    have hE : Real.exp (-(17 / 5) * v) * Real.exp ((3 / 5) * v) =
        Real.exp (-(7 / 5) * v) * Real.exp (-(7 / 5) * v) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (1 + v) ^ 3 * (3 - 7 * v) * Real.exp (-(17 / 5) * v) * ((1 / 5) * Real.exp ((3 / 5) * v))
        = (1 + v) ^ 3 * ((3 - 7 * v) / 5) * (Real.exp (-(17 / 5) * v) * Real.exp ((3 / 5) * v)) := by ring
      _ = (1 + v) ^ 3 * ((3 - 7 * v) / 5) * (Real.exp (-(7 / 5) * v) * Real.exp (-(7 / 5) * v)) := by rw [hE]
      _ = ((1 + v) ^ 2 * Real.exp (-(7 / 5) * v)) *
            ((1 + v) * Real.exp (-(7 / 5) * v) * ((3 - 7 * v) / 5)) := by ring
  rw [hL] at hmul
  linarith

private theorem r3A_psi_nonpos {t : ℝ} (ht : 0 ≤ t) :
    (4 / 5) * Real.exp (-(14 / 5) * t) + (1 / 5 + (7 / 5) * t) * Real.exp (-(7 / 5) * t) -
      Real.exp ((3 / 5) * t) ≤ 0 := by
  let ψ : ℝ → ℝ := fun x =>
    (4 / 5) * Real.exp (-(14 / 5) * x) + (1 / 5 + (7 / 5) * x) * Real.exp (-(7 / 5) * x) -
      Real.exp ((3 / 5) * x)
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x => (1 / 25) * Real.exp (-(14 / 5) * x) *
          ((28 - 49 * x) * Real.exp ((7 / 5) * x) - 56) - (3 / 5) * Real.exp ((3 / 5) * x))
    · intro x _
      have h1 : HasDerivAt (fun y : ℝ => (4 / 5) * Real.exp (-(14 / 5) * y))
          (-(56 / 25) * Real.exp (-(14 / 5) * x)) x := by
        convert (hasDerivAt_exp_mul (-(14 / 5)) x).const_mul (4 / 5 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => (1 / 5 + (7 / 5) * y) * Real.exp (-(7 / 5) * y))
          (((28 - 49 * x) / 25) * Real.exp (-(7 / 5) * x)) x := by
        convert (hasDerivAt_affine (1 / 5) (7 / 5) x).fun_mul (hasDerivAt_exp_mul (-(7 / 5)) x) using 1
        ring
      have h3 := hasDerivAt_exp_mul (3 / 5) x
      convert (h1.fun_add h2).fun_sub h3 using 1
      have hE : Real.exp (-(14 / 5) * x) * Real.exp ((7 / 5) * x) = Real.exp (-(7 / 5) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      symm
      calc -(56 / 25) * Real.exp (-(14 / 5) * x) + (28 - 49 * x) / 25 * Real.exp (-(7 / 5) * x) -
            3 / 5 * Real.exp (3 / 5 * x)
          = -(56 / 25) * Real.exp (-(14 / 5) * x) +
              (28 - 49 * x) / 25 * (Real.exp (-(14 / 5) * x) * Real.exp ((7 / 5) * x)) -
              3 / 5 * Real.exp (3 / 5 * x) := by rw [hE]
        _ = 1 / 25 * Real.exp (-(14 / 5) * x) * ((28 - 49 * x) * Real.exp (7 / 5 * x) - 56) -
              3 / 5 * Real.exp (3 / 5 * x) := by ring
    · intro x hx
      have h28 := r3A_elem_28 hx
      have hA : (1 / 25) * Real.exp (-(14 / 5) * x) *
          ((28 - 49 * x) * Real.exp ((7 / 5) * x) - 56) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hB : 0 ≤ (3 / 5) * Real.exp ((3 / 5) * x) := by positivity
      linarith
  have h0t := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [ψ, mul_zero, add_zero, Real.exp_zero, mul_one] at h0t
  linarith

private theorem r3A_f_nonpos_of_le {w t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ w) :
    let r := Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2
    (2 / 5) * r ^ 2 + (1 / 5 + (7 / 5) * t) * r + 2 / 5 + (3 / 5) * t - Real.exp ((3 / 5) * w) ≤ 0 := by
  dsimp only
  set v := w - t
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hw_eq : w = v + t := by dsimp [v]; ring
  let c : ℝ → ℝ := fun x => (1 + x) ^ 2 * Real.exp (-(7 / 5) * x)
  let c' : ℝ → ℝ := fun x => (1 + x) * Real.exp (-(7 / 5) * x) * ((3 - 7 * x) / 5)
  let f : ℝ → ℝ := fun x =>
    (2 / 5) * (c x) ^ 2 * Real.exp (-(14 / 5) * t) +
      (1 / 5 + (7 / 5) * t) * c x * Real.exp (-(7 / 5) * t) +
      2 / 5 + (3 / 5) * t - Real.exp ((3 / 5) * x) * Real.exp ((3 / 5) * t)
  have hf_eq : (2 / 5) * (Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2) ^ 2 +
      (1 / 5 + (7 / 5) * t) * (Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2) +
      2 / 5 + (3 / 5) * t - Real.exp ((3 / 5) * w) = f v := by
    dsimp [f, c]
    have h1 : 1 + w - t = 1 + v := by dsimp [v]; ring
    have hE1 : Real.exp (-(7 / 5) * w) = Real.exp (-(7 / 5) * v) * Real.exp (-(7 / 5) * t) := by
      rw [← Real.exp_add, hw_eq]; congr 1; ring
    have hE2 : Real.exp (-(7 / 5) * t) ^ 2 = Real.exp (-(14 / 5) * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hE3 : Real.exp ((3 / 5) * w) = Real.exp ((3 / 5) * v) * Real.exp ((3 / 5) * t) := by
      rw [← Real.exp_add, hw_eq]; congr 1; ring
    rw [h1, hE1, hE3, mul_pow, mul_pow, hE2]; ring
  rw [hf_eq]

  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x => (4 / 5) * c x * c' x * Real.exp (-(14 / 5) * t) +
        (1 / 5 + (7 / 5) * t) * c' x * Real.exp (-(7 / 5) * t) -
        (3 / 5) * Real.exp ((3 / 5) * x) * Real.exp ((3 / 5) * t))
    · intro x _
      have hc : HasDerivAt c (c' x) x := by
        have h := hasDerivAt_gFactor 0 x
        have hceq : (fun y : ℝ => Real.exp (-(7 / 5) * y) * (1 + 0 + y) ^ 2) = c := by
          ext y; dsimp [c]; ring
        rw [hceq] at h
        convert h using 1; dsimp [c']; ring
      have h1 : HasDerivAt (fun y : ℝ => (2 / 5) * (c y) ^ 2 * Real.exp (-(14 / 5) * t))
          ((4 / 5) * c x * c' x * Real.exp (-(14 / 5) * t)) x := by
        have := ((hc.pow 2).const_mul (2 / 5 : ℝ)).mul_const (Real.exp (-(14 / 5) * t))
        convert this using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => (1 / 5 + (7 / 5) * t) * c y * Real.exp (-(7 / 5) * t))
          ((1 / 5 + (7 / 5) * t) * c' x * Real.exp (-(7 / 5) * t)) x := by
        have := (hc.const_mul (1 / 5 + (7 / 5) * t)).mul_const (Real.exp (-(7 / 5) * t))
        convert this using 1
      have h3 : HasDerivAt (fun y : ℝ => Real.exp ((3 / 5) * y) * Real.exp ((3 / 5) * t))
          ((3 / 5) * Real.exp ((3 / 5) * x) * Real.exp ((3 / 5) * t)) x :=
        (hasDerivAt_exp_mul (3 / 5) x).mul_const (Real.exp ((3 / 5) * t))
      have h4 := ((h1.fun_add h2).fun_add (hasDerivAt_const x (2 / 5 + (3 / 5) * t))).fun_sub h3
      convert h4 using 1
      · ext y; dsimp [f]; ring
      · ring
    · intro x hx
      have hx0 : 0 ≤ x := hx
      by_cases h37 : 3 / 7 ≤ x
      · have hc'_np : c' x ≤ 0 := by
          dsimp [c']
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h37])
        have hc_nn : 0 ≤ c x := by dsimp [c]; positivity
        have hA : (4 / 5) * c x * c' x * Real.exp (-(14 / 5) * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc'_np)
            (le_of_lt (Real.exp_pos _))
        have hB : (1 / 5 + (7 / 5) * t) * c' x * Real.exp (-(7 / 5) * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht0]) hc'_np)
            (le_of_lt (Real.exp_pos _))
        have hC : 0 ≤ (3 / 5) * Real.exp ((3 / 5) * x) * Real.exp ((3 / 5) * t) := by positivity
        linarith only [hA, hB, hC]
      · have hx37 : x ≤ 3 / 7 := le_of_not_ge h37
        have hcc' : c x * c' x ≤ (3 / 5) * Real.exp ((3 / 5) * x) := r3A_cc_deriv_bound hx0 hx37
        have hc' : c' x ≤ (3 / 5) * Real.exp ((3 / 5) * x) := by
          dsimp [c']
          have h1 : (1 + x) * ((3 - 7 * x) / 5) ≤ 3 / 5 := by nlinarith only [hx0]
          have h2 : Real.exp (-(7 / 5) * x) ≤ Real.exp ((3 / 5) * x) :=
            Real.exp_le_exp.mpr (by linarith only [hx0])
          have h3 : 0 ≤ (1 + x) * ((3 - 7 * x) / 5) :=
            mul_nonneg (by linarith only [hx0]) (by linarith only [hx37])
          calc (1 + x) * Real.exp (-(7 / 5) * x) * ((3 - 7 * x) / 5)
              = ((1 + x) * ((3 - 7 * x) / 5)) * Real.exp (-(7 / 5) * x) := by ring
            _ ≤ (3 / 5) * Real.exp ((3 / 5) * x) :=
                mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by norm_num)
        have hA : (4 / 5) * c x * c' x * Real.exp (-(14 / 5) * t) ≤
            (3 / 5) * Real.exp ((3 / 5) * x) * ((4 / 5) * Real.exp (-(14 / 5) * t)) := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcc' (by norm_num : (0 : ℝ) ≤ 4 / 5))
            (le_of_lt (Real.exp_pos (-(14 / 5) * t)))
          linarith only [h1]
        have hB : (1 / 5 + (7 / 5) * t) * c' x * Real.exp (-(7 / 5) * t) ≤
            (3 / 5) * Real.exp ((3 / 5) * x) * ((1 / 5 + (7 / 5) * t) * Real.exp (-(7 / 5) * t)) := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc' (by linarith only [ht0] : 0 ≤ 1 / 5 + (7 / 5) * t))
            (le_of_lt (Real.exp_pos (-(7 / 5) * t)))
          linarith only [h1]
        have hψ := mul_nonpos_of_nonneg_of_nonpos
          (by positivity : 0 ≤ (3 / 5) * Real.exp ((3 / 5) * x)) (r3A_psi_nonpos ht0)
        linarith only [hA, hB, hψ]
  have hfv : f v ≤ f 0 := hf_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv0) hv0

  let f0 : ℝ → ℝ := fun x =>
    (2 / 5) * Real.exp (-(14 / 5) * x) + (1 / 5 + (7 / 5) * x) * Real.exp (-(7 / 5) * x) +
      2 / 5 + (3 / 5) * x - Real.exp ((3 / 5) * x)
  have hf0_eq : f 0 = f0 t := by simp [f, f0, c]
  have hf0_anti : AntitoneOn f0 (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x => (1 / 25) * Real.exp (-(14 / 5) * x) *
          ((28 - 49 * x) * Real.exp ((7 / 5) * x) - 28) + (3 / 5) * (1 - Real.exp ((3 / 5) * x)))
    · intro x _
      have h1 : HasDerivAt (fun y : ℝ => (2 / 5) * Real.exp (-(14 / 5) * y))
          (-(28 / 25) * Real.exp (-(14 / 5) * x)) x := by
        convert (hasDerivAt_exp_mul (-(14 / 5)) x).const_mul (2 / 5 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => (1 / 5 + (7 / 5) * y) * Real.exp (-(7 / 5) * y))
          (((28 - 49 * x) / 25) * Real.exp (-(7 / 5) * x)) x := by
        convert (hasDerivAt_affine (1 / 5) (7 / 5) x).fun_mul (hasDerivAt_exp_mul (-(7 / 5)) x) using 1
        ring
      have h3 := hasDerivAt_affine (2 / 5) (3 / 5) x
      have h4 := hasDerivAt_exp_mul (3 / 5) x
      have htot := ((h1.fun_add h2).fun_add h3).fun_sub h4
      convert htot using 1
      · ext y; dsimp [f0]; ring
      · have hE : Real.exp (-(14 / 5) * x) * Real.exp ((7 / 5) * x) = Real.exp (-(7 / 5) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        symm
        calc -(28 / 25) * Real.exp (-(14 / 5) * x) + (28 - 49 * x) / 25 * Real.exp (-(7 / 5) * x) +
              3 / 5 - 3 / 5 * Real.exp (3 / 5 * x)
            = -(28 / 25) * Real.exp (-(14 / 5) * x) +
                (28 - 49 * x) / 25 * (Real.exp (-(14 / 5) * x) * Real.exp ((7 / 5) * x)) +
                3 / 5 - 3 / 5 * Real.exp (3 / 5 * x) := by rw [hE]
          _ = 1 / 25 * Real.exp (-(14 / 5) * x) * ((28 - 49 * x) * Real.exp (7 / 5 * x) - 28) +
                3 / 5 * (1 - Real.exp (3 / 5 * x)) := by ring
    · intro x hx
      have h28 := r3A_elem_28 hx
      have hA : (1 / 25) * Real.exp (-(14 / 5) * x) *
          ((28 - 49 * x) * Real.exp ((7 / 5) * x) - 28) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h28])
      have hB : (3 / 5) * (1 - Real.exp ((3 / 5) * x)) ≤ 0 := by
        have h1 := Real.one_le_exp (by linarith only [Set.mem_Ici.mp hx] : 0 ≤ (3 / 5) * x)
        linarith only [h1]
      linarith only [hA, hB]
  have hf0_le := hf0_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
  simp only [f0, mul_zero, add_zero, Real.exp_zero, mul_one] at hf0_le
  dsimp only [f0] at hf0_eq
  linarith only [hfv, hf0_eq, hf0_le]

private theorem r3A_f_nonpos_of_ge {w t : ℝ} (hw : 0 ≤ w) (hwt : w ≤ t) (ht1 : t ≤ 1 + w) :
    let r := Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2
    (2 / 5) * r ^ 2 + (1 / 5 + (7 / 5) * t) * r + 2 / 5 + (3 / 5) * t - Real.exp ((3 / 5) * w) ≤ 0 := by
  dsimp only
  set u := 1 + w - t
  have hu0 : 0 ≤ u := by dsimp [u]; linarith only [ht1]
  have hu1 : u ≤ 1 := by dsimp [u]; linarith only [hwt]
  have ht_eq : t = 1 + w - u := by dsimp [u]; ring
  set D2 := 1 + (7 / 5) * w + (49 / 50) * w ^ 2
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hD2_le : D2 ≤ Real.exp ((7 / 5) * w) := by
    have h1 := exp_ge_D2 (x := (7 / 5) * w) (by linarith only [hw]); dsimp [D2]; linarith only [h1]
  have hexp_neg75 : Real.exp (-(7 / 5) * w) ≤ 1 / D2 := by
    have : -(7 / 5) * w = -((7 / 5) * w) := by ring
    rw [this, Real.exp_neg, one_div]
    exact inv_anti₀ hD2_pos hD2_le
  have hexp_35 : 1 + (3 / 5) * w + (9 / 50) * w ^ 2 ≤ Real.exp ((3 / 5) * w) := by
    have h1 := exp_ge_D2 (x := (3 / 5) * w) (by linarith only [hw]); linarith only [h1]
  have hcoeff_nn : 0 ≤ 8 / 5 - (7 / 5) * u + (7 / 5) * w := by linarith only [hu1, hw]
  have hr_ub : Real.exp (-(7 / 5) * w) * u ^ 2 ≤ u ^ 2 / D2 := by
    have h1 := mul_le_div_of_le_one_div (sq_nonneg u) hexp_neg75; linarith only [h1]
  have hr2_ub : (Real.exp (-(7 / 5) * w) * u ^ 2) ^ 2 ≤ (u ^ 2 / D2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr_ub 2

  have hpoly : 0 ≤ D2 ^ 2 * ((3 / 5) * u + (9 / 50) * w ^ 2) - (2 / 5) * u ^ 4 -
      (8 / 5 - (7 / 5) * u + (7 / 5) * w) * u ^ 2 * D2 := by
    have hid : D2 ^ 2 * ((3 / 5) * u + (9 / 50) * w ^ 2) - (2 / 5) * u ^ 4 -
        (8 / 5 - (7 / 5) * u + (7 / 5) * w) * u ^ 2 * D2 =
        u * ((1 / 5) * ((1 - u) - (7 / 10) * w) ^ 2 + (41 / 500) * w ^ 2) +
        (2 / 5) * u * (1 - u) ^ 3 +
        (7 / 25) * u * (1 - u) * (7 - 7 * u) * w +
        ((9 / 50) * (1 - u) + (49 / 250) * u * ((1 - u) * (12 - 7 * u) + u)) * w ^ 2 +
        (63 / 125 + (343 / 1250) * u * (6 - 5 * u)) * w ^ 3 +
        (441 / 625 + (7203 / 12500) * u) * w ^ 4 +
        (3087 / 6250) * w ^ 5 + (21609 / 125000) * w ^ 6 := by
      dsimp [D2]; ring
    have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
    have h7 : 0 ≤ 7 - 7 * u := by linarith only [hu1]
    have h12 : 0 ≤ 12 - 7 * u := by linarith only [hu1]
    have h6 : 0 ≤ 6 - 5 * u := by linarith only [hu1]
    rw [hid]; positivity
  have hdiv : (2 / 5) * (u ^ 2 / D2) ^ 2 + (8 / 5 - (7 / 5) * u + (7 / 5) * w) * (u ^ 2 / D2) ≤
      (3 / 5) * u + (9 / 50) * w ^ 2 := by
    have hsq : 0 < D2 ^ 2 := sq_pos_of_pos hD2_pos
    have hrew : D2 ^ 2 * ((2 / 5) * (u ^ 2 / D2) ^ 2 +
        (8 / 5 - (7 / 5) * u + (7 / 5) * w) * (u ^ 2 / D2)) =
        (2 / 5) * u ^ 4 + (8 / 5 - (7 / 5) * u + (7 / 5) * w) * u ^ 2 * D2 := by
      field_simp [ne_of_gt hD2_pos]
    exact le_of_mul_le_mul_left (by rw [hrew]; linarith only [hpoly]) hsq
  have h1 : 1 / 5 + (7 / 5) * t = 8 / 5 - (7 / 5) * u + (7 / 5) * w := by rw [ht_eq]; ring
  have h2 : 2 / 5 + (3 / 5) * t = 1 + (3 / 5) * w - (3 / 5) * u := by rw [ht_eq]; ring
  rw [h1]
  have hterm2 := mul_le_mul_of_nonneg_left hr_ub hcoeff_nn
  linarith only [h2, hr2_ub, hterm2, hdiv, hexp_35]

private theorem regime3_caseA {w T H : ℝ} (hw : 0 ≤ w) (hT_lo : -(1 + w) ≤ T) (hT_hi : T ≤ 0)
    (hH0 : 0 ≤ H) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H ≤ rhsCubic (1 / 2) w T H := by
  set t := -T
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 + w := by dsimp [t]; linarith
  have hchi : chi1 H ≤ 1 + H := chi1_le_one_add hH0
  have hlin := rhs_lin_lower (w := w) (L := 2 * T + H) hw
  have hU_nn : 0 ≤ (1 / 2) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
  set r := Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2
  have hf_le : (2 / 5) * r ^ 2 + (1 / 5 + (7 / 5) * t) * r + 2 / 5 + (3 / 5) * t -
      Real.exp ((3 / 5) * w) ≤ 0 := by
    by_cases htw : t ≤ w
    · exact r3A_f_nonpos_of_le ht0 htw
    · exact r3A_f_nonpos_of_ge hw (le_of_not_ge htw) ht1

  have hquad : r * (1 + H) - Real.exp ((3 / 5) * w) - (H - 2 * t) - (5 / 8) * (H - (7 / 5) * t) ^ 2 ≤ 0 := by
    have hid : (r * (1 + H) - Real.exp ((3 / 5) * w) - (H - 2 * t) - (5 / 8) * (H - (7 / 5) * t) ^ 2) =
        ((2 / 5) * r ^ 2 + (1 / 5 + (7 / 5) * t) * r + 2 / 5 + (3 / 5) * t - Real.exp ((3 / 5) * w)) -
        (5 / 8) * (H - (4 / 5) * (r - 1 + (7 / 4) * t)) ^ 2 := by ring
    linarith [sq_nonneg (H - (4 / 5) * (r - 1 + (7 / 4) * t))]

  have hsc := mul_le_mul_of_nonneg_left hquad (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
  have hE1 : Real.exp (-(3 / 5) * w) * (r * (1 + H)) = Real.exp (-2 * w) * (1 + T + w) ^ 2 * (1 + H) := by
    dsimp [r, t]
    have h1 : 1 + w - -T = 1 + T + w := by ring
    rw [h1]
    have h2 : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * (1 + H)) =
        (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * (1 + H) := by ring
    rw [h2, ← Real.exp_add]
    have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
    rw [this]
  have hE2 : Real.exp (-(3 / 5) * w) * Real.exp ((3 / 5) * w) = 1 := by
    rw [← Real.exp_add]
    have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
    rw [this, Real.exp_zero]
  have hT_rew1 : H - 2 * t = 2 * T + H := by dsimp [t]; ring
  have hT_rew2 : H - (7 / 5) * t = H + (7 / 5) * T := by dsimp [t]; ring
  have h1 : Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H ≤
      Real.exp (-2 * w) * (1 + T + w) ^ 2 * (1 + H) :=
    mul_le_mul_of_nonneg_left hchi (by positivity)
  have h2 : Real.exp (-2 * w) * (1 + T + w) ^ 2 * (1 + H) ≤
      1 + Real.exp (-(3 / 5) * w) * (2 * T + H) +
        Real.exp (-(3 / 5) * w) * ((5 / 8) * (H + (7 / 5) * T) ^ 2) := by
    rw [mul_sub, mul_sub, mul_sub, hE1, hE2, hT_rew1, hT_rew2] at hsc
    linarith
  unfold rhsCubic
  have hU_mul : 0 ≤ Real.exp (-(3 / 5) * w) * ((1 / 2) * (max (T + H - 69 / 100) 0) ^ 2) := by
    positivity
  linarith

private theorem r3B_comp_id (lam w : ℝ) :
    let E2 := (1 + (7 / 10) * w + (49 / 200) * w ^ 2) ^ 2
    let YY := lam * (1 + w)
    let TT := (1 - lam) * (1 + w)
    let neg4A := 3 * YY ^ 2 + (5 / 2) * E2
    let B := 2 * YY ^ 2 - E2 + (7 / 4) * TT * E2
    let C := (3 / 4) * YY ^ 2 - (1 + (3 / 5) * w) * E2 + 2 * TT * E2 - (49 / 40) * TT ^ 2 * E2
    lam * (eval2D r3B_comp_poly lam w / 3200000000) = -(neg4A * C + B ^ 2) := by
  dsimp only [r3B_comp_poly, eval2D, eval1D]; push_cast; ring

private theorem r3B_tail_id (lam u : ℝ) :
    evalTail r3B_tail_rows lam u = eval2D r3B_comp_poly lam (3 + u) := by
  dsimp only [r3B_tail_rows, r3B_comp_poly, evalTail, eval2D, eval1D]; push_cast; ring

private theorem r3B_quad_id {E2 YY TT H w : ℝ} (hE2 : E2 ≠ 0) :
    let neg4A := 3 * YY ^ 2 + (5 / 2) * E2
    let B := 2 * YY ^ 2 - E2 + (7 / 4) * TT * E2
    let C := (3 / 4) * YY ^ 2 - (1 + (3 / 5) * w) * E2 + 2 * TT * E2 - (49 / 40) * TT ^ 2 * E2
    4 * E2 * neg4A * ((YY ^ 2 / E2) * (3 / 4 + 2 * H - (3 / 4) * H ^ 2) - (1 + (3 / 5) * w) -
      (H - 2 * TT) - (5 / 8) * (H - (7 / 5) * TT) ^ 2) =
    4 * (neg4A * C + B ^ 2) - (neg4A * H - 2 * B) ^ 2 := by
  dsimp only; field_simp [hE2]; ring

private theorem regime3_caseB {w T H : ℝ} (hw : 0 ≤ w) (hT_lo : -(1 + w) ≤ T) (hT_hi : T ≤ 0)
    (hH1 : 1 / 3 ≤ H) (hH2 : H ≤ 1) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * phiB H ≤ rhsCubic (11 / 20) w T H := by
  set t := -T
  have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hT_hi]
  have ht1 : t ≤ 1 + w := by dsimp [t]; linarith only [hT_lo]
  set lam := (1 + w - t) / (1 + w)
  have h1w : 0 < 1 + w := by linarith only [hw]
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith only [ht1]) (le_of_lt h1w)
  have hlam1 : lam ≤ 1 := (div_le_one h1w).mpr (by linarith only [ht0])
  have hYY : lam * (1 + w) = 1 + w - t := div_mul_cancel₀ _ (ne_of_gt h1w)
  have hTT : (1 - lam) * (1 + w) = t := by
    have : (1 - lam) * (1 + w) = (1 + w) - lam * (1 + w) := by ring
    rw [this, hYY]; ring
  set E := 1 + (7 / 10) * w + (49 / 200) * w ^ 2
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hE_le : E ≤ Real.exp ((7 / 10) * w) := by
    have hD2 := exp_ge_D2 (x := (7 / 10) * w) (by linarith only [hw]); dsimp [E]; linarith only [hD2]
  have hE2_le : E ^ 2 ≤ Real.exp ((7 / 5) * w) := by
    have hsq := mul_le_mul hE_le hE_le (le_of_lt hE_pos) (le_of_lt (Real.exp_pos _))
    rw [← sq, ← Real.exp_add] at hsq
    have : (7 / 10) * w + (7 / 10) * w = (7 / 5) * w := by ring
    rwa [this] at hsq
  set R := (lam * (1 + w)) ^ 2 / E ^ 2
  set r := Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2
  have hr_le_R : r ≤ R := by
    dsimp [r, R]; rw [hYY]
    have : -(7 / 5) * w = -((7 / 5) * w) := by ring
    rw [this, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
    exact div_le_div₀ (sq_nonneg _) le_rfl (sq_pos_of_pos hE_pos) hE2_le

  have hdiv_nn : 0 ≤ eval2D r3B_comp_poly lam w := by
    by_cases hw3 : w ≤ 3
    · exact check2DCert_sound (x := lam) (y := w)
        (by decide) (by decide) (by decide) (by decide) chk_r3B_comp
        (zero_div_le hlam0) (le_one_div_one hlam1)
        (zero_div_le hw) (le_ofNat_div_one hw3)
    · set u := w - 3
      have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hw3]
      have hw_eq : w = 3 + u := by dsimp [u]; ring
      have htail := checkTailBox_sound (x := lam) (u := u)
        (by decide) (by decide) chk_r3B_tail
        (zero_div_le hlam0) (le_one_div_one hlam1) hu0
      rw [hw_eq, ← r3B_tail_id]; exact htail

  have hquad : R * (3 / 4 + 2 * H - (3 / 4) * H ^ 2) - (1 + (3 / 5) * w) - (H - 2 * t) -
      (5 / 8) * (H - (7 / 5) * t) ^ 2 ≤ 0 := by
    set E2 := E ^ 2
    set YY := lam * (1 + w)
    set TT := (1 - lam) * (1 + w)
    set neg4A := 3 * YY ^ 2 + (5 / 2) * E2
    set B := 2 * YY ^ 2 - E2 + (7 / 4) * TT * E2
    set C := (3 / 4) * YY ^ 2 - (1 + (3 / 5) * w) * E2 + 2 * TT * E2 - (49 / 40) * TT ^ 2 * E2
    have hE2_pos : 0 < E2 := sq_pos_of_pos hE_pos
    have hA_pos : 0 < neg4A := by dsimp [neg4A]; positivity
    have hnum_np : neg4A * C + B ^ 2 ≤ 0 := by
      have hid := r3B_comp_id lam w
      have h1 : 0 ≤ lam * (eval2D r3B_comp_poly lam w / 3200000000) :=
        mul_nonneg hlam0 (div_nonneg hdiv_nn (by positivity))
      rw [hid] at h1
      exact neg_nonneg.mp h1

    have hmul_id : 4 * E2 * neg4A * (R * (3 / 4 + 2 * H - (3 / 4) * H ^ 2) - (1 + (3 / 5) * w) -
        (H - 2 * t) - (5 / 8) * (H - (7 / 5) * t) ^ 2) =
        4 * (neg4A * C + B ^ 2) - (neg4A * H - 2 * B) ^ 2 := by
      rw [← hTT]
      exact r3B_quad_id (E2 := E2) (YY := YY) (TT := TT) (H := H) (w := w) (ne_of_gt hE2_pos)
    have hprod_np : 4 * E2 * neg4A * (R * (3 / 4 + 2 * H - (3 / 4) * H ^ 2) - (1 + (3 / 5) * w) -
        (H - 2 * t) - (5 / 8) * (H - (7 / 5) * t) ^ 2) ≤ 0 := by
      rw [hmul_id]
      exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum_np) (sq_nonneg _))
    exact nonpos_of_mul_nonpos_right hprod_np (mul_pos (mul_pos (by positivity) hE2_pos) hA_pos)

  have hq_pos : 0 ≤ 3 / 4 + 2 * H - (3 / 4) * H ^ 2 := by nlinarith only [hH1, hH2]
  have hr_step : r * phiB H ≤ R * (3 / 4 + 2 * H - (3 / 4) * H ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_left (phiB_le_quad hH1 hH2) (by dsimp [r]; positivity))
      (mul_le_mul_of_nonneg_right hr_le_R hq_pos)
  have hexp35 : 1 + (3 / 5) * w ≤ Real.exp ((3 / 5) * w) := by
    have := Real.add_one_le_exp ((3 / 5) * w); linarith only [this]
  have hfull : r * phiB H - Real.exp ((3 / 5) * w) - (H - 2 * t) -
      (5 / 8) * (H - (7 / 5) * t) ^ 2 ≤ 0 := by linarith only [hquad, hr_step, hexp35]
  have hsc := mul_le_mul_of_nonneg_left hfull (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
  have hE1 : Real.exp (-(3 / 5) * w) * (r * phiB H) =
      Real.exp (-2 * w) * (1 + T + w) ^ 2 * phiB H := by
    dsimp [r, t]
    have h1 : 1 + w - -T = 1 + T + w := by ring
    rw [h1]
    have h2 : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * phiB H) =
        (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * phiB H := by ring
    rw [h2, ← Real.exp_add]
    have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
    rw [this]
  have hE2 : Real.exp (-(3 / 5) * w) * Real.exp ((3 / 5) * w) = 1 := by
    rw [← Real.exp_add]
    have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
    rw [this, Real.exp_zero]
  have hT_rew1 : H - 2 * t = 2 * T + H := by dsimp [t]; ring
  have hT_rew2 : H - (7 / 5) * t = H + (7 / 5) * T := by dsimp [t]; ring
  rw [mul_sub, mul_sub, mul_sub, hE1, hE2, hT_rew1, hT_rew2, mul_zero] at hsc
  have hlin := rhs_lin_lower (w := w) (L := 2 * T + H) hw
  have hU_mul : 0 ≤ Real.exp (-(3 / 5) * w) * ((11 / 20) * (max (T + H - 69 / 100) 0) ^ 2) := by
    positivity
  unfold rhsCubic; linarith only [hsc, hlin, hU_mul]

private theorem exp_neg_five_fourths : Real.exp (-(5 / 4)) ≤ 3 / 10 := by
  have hD3 := exp_ge_D3 (x := 5 / 4) (by norm_num)
  have h1 : (10 / 3 : ℝ) ≤ Real.exp (5 / 4) := by linarith
  rw [Real.exp_neg]
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 10 / 3) h1
  linarith

private theorem r4a_s1_id (u s : ℝ) :
    let h := (5 / 4) * (s * u)
    ((3 / 5) * (1 + u) + (5 / 8) * (h - 4 / 5 - (7 / 5) * u) ^ 2) * (1 + h + h ^ 2 / 2) -
        (1 + u) ^ 2 =
      u ^ 2 * (eval2D r4a_s1_poly u s / 20480) := by
  dsimp only [r4a_s1_poly, eval2D, eval1D]; push_cast; ring

private theorem r4a_s2_id (s v : ℝ) :
    let T := s * v
    let h := (5 / 4) * v
    ((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) * (1 + h + h ^ 2 / 2) -
        (1 + T) ^ 2 =
      v ^ 2 * (eval2D r4a_s2_poly s v / 20480) := by
  dsimp only [r4a_s2_poly, eval2D, eval1D]; push_cast; ring

private theorem regime4a {cU w T H : ℝ} (hcU : 0 ≤ cU) (hw : 0 ≤ w)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hH : H ≤ 0) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * Real.exp H ≤ rhsCubic cU w T H := by
  set h := -H
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH]
  have hH_eq : H = -h := by dsimp [h]; ring

  let F : ℝ → ℝ := fun x =>
    Real.exp (-(7 / 5) * x) * (1 + T + x) ^ 2 * Real.exp (-h) - Real.exp ((3 / 5) * x) -
      (2 * T - h) - (5 / 8) * (h - (7 / 5) * T) ^ 2
  have hF_anti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos
      (f' := fun x =>
        Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) * Real.exp (-h) -
        (3 / 5) * Real.exp ((3 / 5) * x))
    · intro x _
      have h1 := (hasDerivAt_gFactor T x).mul_const (Real.exp (-h))
      have h2 := hasDerivAt_exp_mul (3 / 5) x
      have htot := ((h1.fun_sub h2).fun_sub (hasDerivAt_const x (2 * T - h))).fun_sub
        (hasDerivAt_const x ((5 / 8) * (h - (7 / 5) * T) ^ 2))
      convert htot using 1; ring
    · intro x hx
      have hx0 : 0 ≤ x := hx
      have heh : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hh0])
      by_cases h37 : 3 / 7 ≤ T + x
      · have h1 : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) * Real.exp (-h) ≤ 0 := by
          have ha : 0 ≤ Real.exp (-(7 / 5) * x) * (1 + T + x) := by positivity
          have hb : 3 / 5 - (7 / 5) * (T + x) ≤ 0 := by linarith only [h37]
          have hc : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ha hb
          exact mul_nonpos_of_nonpos_of_nonneg hc (le_of_lt (Real.exp_pos _))
        have h2 : 0 ≤ (3 / 5) * Real.exp ((3 / 5) * x) := by positivity
        linarith only [h1, h2]
      · set u := T + x
        have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT0, hx0]
        have hprod : (1 + u) * (3 / 5 - (7 / 5) * u) ≤ 3 / 5 := by
          have h1 : 3 / 5 - (1 + u) * (3 / 5 - (7 / 5) * u) = (4 / 5) * u + (7 / 5) * u ^ 2 := by ring
          have h2 : 0 ≤ (4 / 5) * u + (7 / 5) * u ^ 2 := by positivity
          linarith only [h1, h2]
        have hE : Real.exp (-(7 / 5) * x) ≤ Real.exp ((3 / 5) * x) :=
          Real.exp_le_exp.mpr (by linarith only [hx0])
        have hprod_nn : 0 ≤ (1 + u) * (3 / 5 - (7 / 5) * u) :=
          mul_nonneg (by linarith only [hu0]) (by linarith only [h37])
        have hA : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) * Real.exp (-h) ≤
            (3 / 5) * Real.exp ((3 / 5) * x) := by
          have hrew : Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)) * Real.exp (-h) =
              (Real.exp (-(7 / 5) * x) * ((1 + u) * (3 / 5 - (7 / 5) * u))) * Real.exp (-h) := by
            dsimp [u]; ring
          rw [hrew]
          have hstep1 : Real.exp (-(7 / 5) * x) * ((1 + u) * (3 / 5 - (7 / 5) * u)) ≤
              Real.exp ((3 / 5) * x) * (3 / 5) :=
            mul_le_mul hE hprod hprod_nn (le_of_lt (Real.exp_pos _))
          have hstep2 := mul_le_mul hstep1 heh (le_of_lt (Real.exp_pos _)) (by positivity)
          linarith only [hstep2]
        linarith only [hA]
  have hFw : F w ≤ F 0 := hF_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw

  have hF0 : F 0 ≤ 0 := by
    have hcomp : 1 + (2 * T - h) + (5 / 8) * (h - (7 / 5) * T) ^ 2 =
        (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by ring
    simp only [F, mul_zero, Real.exp_zero, one_mul, add_zero]
    suffices hgoal : (1 + T) ^ 2 * Real.exp (-h) ≤
        (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 by linarith only [hcomp, hgoal]
    by_cases hh54 : h ≤ 5 / 4
    · have hD2 : 1 + h + h ^ 2 / 2 ≤ Real.exp h := exp_ge_D2 hh0
      have hD2_pos : 0 < 1 + h + h ^ 2 / 2 := by positivity
      have hexp_ub : Real.exp (-h) ≤ 1 / (1 + h + h ^ 2 / 2) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ hD2_pos hD2
      have hbl := blowup_unit_square
        (Q := fun U V => ((3 / 5) * (1 + U) + (5 / 8) * ((5 / 4) * V - 4 / 5 - (7 / 5) * U) ^ 2) *
          (1 + (5 / 4) * V + ((5 / 4) * V) ^ 2 / 2) - (1 + U) ^ 2)
        (k := 2) hT0 hT1 (by linarith only [hh0] : 0 ≤ (4 / 5) * h) (by linarith only [hh54] : (4 / 5) * h ≤ 1)
        (by norm_num)
        (fun u' s hu'0 hu'1 hs0 hs1 => by
          refine ⟨eval2D r4a_s1_poly u' s / 20480, ?_, ?_⟩
          · have hnn := check2DCert_sound (x := u') (y := s)
              (by decide) (by decide) (by decide) (by decide) chk_r4a_s1
              (zero_div_le hu'0) (le_one_div_one hu'1)
              (zero_div_le hs0) (le_one_div_one hs1)
            exact div_nonneg hnn (by positivity)
          · exact r4a_s1_id u' s)
        (fun s v' hs0 hs1 hv'0 hv'1 => by
          refine ⟨eval2D r4a_s2_poly s v' / 20480, ?_, ?_⟩
          · have hnn := check2DCert_sound (x := s) (y := v')
              (by decide) (by decide) (by decide) (by decide) chk_r4a_s2
              (zero_div_le hs0) (le_one_div_one hs1)
              (zero_div_le hv'0) (le_one_div_one hv'1)
            exact div_nonneg hnn (by positivity)
          · exact r4a_s2_id s v')
      have hV : (5 / 4) * ((4 / 5) * h) = h := by ring
      rw [hV] at hbl
      have hdiv : (1 + T) ^ 2 / (1 + h + h ^ 2 / 2) ≤
          (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
        rw [div_le_iff₀ hD2_pos]; linarith only [hbl]
      have hmul : (1 + T) ^ 2 * Real.exp (-h) ≤ (1 + T) ^ 2 / (1 + h + h ^ 2 / 2) :=
        mul_le_div_of_le_one_div (sq_nonneg (1 + T)) hexp_ub
      exact le_trans hmul hdiv
    ·
      have hexp_le : Real.exp (-h) ≤ 3 / 10 :=
        le_trans (Real.exp_le_exp.mpr (by linarith only [hh54])) exp_neg_five_fourths
      have h1 : (1 + T) ^ 2 * Real.exp (-h) ≤ (1 + T) ^ 2 * (3 / 10) :=
        mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      have h2 : (1 + T) ^ 2 * (3 / 10) ≤ (3 / 5) * (1 + T) := by nlinarith only [hT0, hT1]
      linarith only [h1, h2, sq_nonneg (h - 4 / 5 - (7 / 5) * T)]

  have hFw0 : F w ≤ 0 := le_trans hFw hF0
  have hsc := mul_le_mul_of_nonneg_left hFw0 (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
  have hE1 : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * Real.exp (-h)) =
      Real.exp (-2 * w) * (1 + T + w) ^ 2 * Real.exp H := by
    rw [hH_eq]
    have : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * Real.exp (-h)) =
        (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * Real.exp (-h) := by ring
    rw [this, ← Real.exp_add]
    have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
    rw [this]
  have hE2 : Real.exp (-(3 / 5) * w) * Real.exp ((3 / 5) * w) = 1 := by
    rw [← Real.exp_add]
    have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
    rw [this, Real.exp_zero]
  have hL_eq : 2 * T - h = 2 * T + H := by rw [hH_eq]; ring
  have hQ_eq : (h - (7 / 5) * T) ^ 2 = (H + (7 / 5) * T) ^ 2 := by rw [hH_eq]; ring
  dsimp only [F] at hsc
  rw [mul_sub, mul_sub, mul_sub, hE1, hE2, hL_eq, hQ_eq, mul_zero] at hsc
  have hlin := rhs_lin_lower (w := w) (L := 2 * T + H) hw
  have hU_nn : 0 ≤ Real.exp (-(3 / 5) * w) * (cU * (max (T + H - 69 / 100) 0) ^ 2) := by positivity
  unfold rhsCubic; linarith only [hsc, hlin, hU_nn]

private theorem r4b_comp_id (u h : ℝ) :
    let T := 1 + u
    let D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
    let E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
    eval2D r4b_comp_poly u h =
      150000 * (((1 + 2 * T - h) * E4 + (5 / 8) * (h - (7 / 5) * T) ^ 2) *
        D5 * (1 + h + h ^ 2 / 2) - 4 * T ^ 2 * E4) := by
  dsimp only [r4b_comp_poly, eval2D, eval1D]; push_cast; ring

private theorem regime4b {cU w T H : ℝ} (hcU : 0 ≤ cU) (hT1 : 1 ≤ T) (hwT : T - 1 ≤ w)
    (hH : H ≤ 0) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * Real.exp H ≤ rhsCubic cU w T H := by
  set h := -H
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH]
  have hH_eq : H = -h := by dsimp [h]; ring
  have hw0 : 0 ≤ w := by linarith only [hT1, hwT]
  by_cases hh54 : h ≤ 5 / 4
  ·
    refine regime2_reduce_to_bdry hT1 hwT (by linarith only [hT1, hH_eq, hh54]) (le_of_lt (Real.exp_pos H)) ?_
    have hmaxL : max (-(2 * T + H)) 0 = 0 := max_eq_right (by linarith only [hT1, hH_eq, hh54])
    unfold rhsCubic; rw [hmaxL, mul_zero, add_zero]
    by_cases hT_hi : 11 / 5 ≤ T
    ·
      have hTe : T * Real.exp (-(T - 1)) ≤ 1 := by
        have : T ≤ Real.exp (T - 1) := by have h' := Real.add_one_le_exp (T - 1); linarith only [h']
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact this
      have hT2e : T ^ 2 * Real.exp (-2 * (T - 1)) ≤ 1 := by
        have hsq : (T * Real.exp (-(T - 1))) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith only [hT1] : 0 ≤ T) (le_of_lt (Real.exp_pos _))) hTe 2
        have heq : (T * Real.exp (-(T - 1))) ^ 2 = T ^ 2 * Real.exp (-2 * (T - 1)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        linarith only [hsq, heq]
      have heH : Real.exp H ≤ 1 := Real.exp_le_one_iff.mpr hH
      have hLHS : 4 * T ^ 2 * Real.exp (-2 * (T - 1)) * Real.exp H ≤ 4 := by
        have h1 : 4 * T ^ 2 * Real.exp (-2 * (T - 1)) ≤ 4 := by linarith only [hT2e]
        have h2 : 0 ≤ 4 * T ^ 2 * Real.exp (-2 * (T - 1)) := by positivity
        nlinarith only [h1, h2, heH]
      have hnn : 0 ≤ Real.exp (-(3 / 5) * (T - 1)) *
          ((5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2) := by positivity
      linarith only [hLHS, hT_hi, hH_eq, hh54, hnn]
    ·
      set u := T - 1
      have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT1]
      have hu1 : u ≤ 6 / 5 := by dsimp [u]; linarith only [hT_hi]
      have hT_eq : T = 1 + u := by dsimp [u]; ring
      set D5 := 1 + 2 * u + (2 * u) ^ 2 / 2 + (2 * u) ^ 3 / 6 + (2 * u) ^ 4 / 24 + (2 * u) ^ 5 / 120
      set E4 := 1 + (3 / 5) * u + ((3 / 5) * u) ^ 2 / 2 + ((3 / 5) * u) ^ 3 / 6 + ((3 / 5) * u) ^ 4 / 18
      set D2h := 1 + h + h ^ 2 / 2
      have hD5_pos : 0 < D5 := by dsimp [D5]; positivity
      have hE4_pos : 0 < E4 := by dsimp [E4]; positivity
      have hD2h_pos : 0 < D2h := by dsimp [D2h]; positivity
      have hexp_neg2 : Real.exp (-2 * u) ≤ 1 / D5 := by
        have : -2 * u = -(2 * u) := by ring
        rw [this, Real.exp_neg, one_div]; exact inv_anti₀ hD5_pos (exp_ge_D5 (by linarith only [hu0]))
      have hexp_negh : Real.exp (-h) ≤ 1 / D2h := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ hD2h_pos (exp_ge_D2 hh0)
      have hexp_neg35 : 1 / E4 ≤ Real.exp (-(3 / 5) * u) := by
        have : -(3 / 5) * u = -((3 / 5) * u) := by ring
        rw [this, Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (exp_le_deg4_on_18_25 (by linarith only [hu0]) (by linarith only [hu1]))
      have hnn := check2DCert_sound (x := u) (y := h)
        (by decide) (by decide) (by decide) (by decide) chk_r4b_comp
        (zero_div_le hu0) (le_ofNat_div hu1)
        (zero_div_le hh0) (le_ofNat_div hh54)
      have hid := r4b_comp_id u h; dsimp only at hid
      rw [hid, ← hT_eq] at hnn; clear hid
      have h1 : 4 * T ^ 2 * Real.exp (-2 * u) * Real.exp (-h) ≤ 4 * T ^ 2 / (D5 * D2h) := by
        have hA := mul_le_mul hexp_neg2 hexp_negh (le_of_lt (Real.exp_pos _)) (by positivity)
        have hB := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4 * T ^ 2)
        have hL : 4 * T ^ 2 * (Real.exp (-2 * u) * Real.exp (-h)) =
            4 * T ^ 2 * Real.exp (-2 * u) * Real.exp (-h) := by ring
        have hR : 4 * T ^ 2 * (1 / D5 * (1 / D2h)) = 4 * T ^ 2 / (D5 * D2h) := by
          field_simp [ne_of_gt hD5_pos, ne_of_gt hD2h_pos]
        rwa [hL, hR] at hB
      have h2 : (5 / 8) * (h - (7 / 5) * T) ^ 2 / E4 ≤
          Real.exp (-(3 / 5) * u) * ((5 / 8) * (h - (7 / 5) * T) ^ 2) :=
        div_le_mul_of_one_div_le (by positivity) hexp_neg35
      have h3 : 4 * T ^ 2 / (D5 * D2h) ≤ 1 + 2 * T - h + (5 / 8) * (h - (7 / 5) * T) ^ 2 / E4 := by
        rw [div_le_iff₀ (mul_pos hD5_pos hD2h_pos)]
        have hmul : 4 * T ^ 2 * E4 ≤
            ((1 + 2 * T - h) * E4 + (5 / 8) * (h - (7 / 5) * T) ^ 2) * D5 * D2h :=
          le_of_scale_sub_nonneg (by positivity) hnn
        have hdiv := (le_div_iff₀ hE4_pos).mpr hmul
        have hrew : (((1 + 2 * T - h) * E4 + (5 / 8) * (h - (7 / 5) * T) ^ 2) * D5 * D2h) / E4 =
            (1 + 2 * T - h + (5 / 8) * (h - (7 / 5) * T) ^ 2 / E4) * (D5 * D2h) := by
          field_simp [ne_of_gt hE4_pos]
        rw [hrew] at hdiv; exact hdiv
      have hQ_eq : (h - (7 / 5) * T) ^ 2 = (H + (7 / 5) * T) ^ 2 := by rw [hH_eq]; ring
      have hU_nn : 0 ≤ Real.exp (-(3 / 5) * (T - 1)) * (cU * (max (T + H - 69 / 100) 0) ^ 2) := by
        positivity
      rw [← hH_eq] at h1
      dsimp only [u] at h1 h2 ⊢
      rw [hQ_eq] at h2 h3
      have hL_eq : 1 + 2 * T - h = 1 + (2 * T + H) := by rw [hH_eq]; ring
      rw [hL_eq] at h3
      rw [mul_add]
      exact le_trans (trans_add_le h1 h2 h3) (add_le_add le_rfl (le_add_of_nonneg_right hU_nn))
  ·
    have hexp_h : Real.exp H ≤ 3 / 10 := by
      rw [hH_eq]
      exact le_trans (Real.exp_le_exp.mpr (by linarith only [hh54])) exp_neg_five_fourths

    let g : ℝ → ℝ := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) ^ 2
    have hg_anti : AntitoneOn g (Set.Ici (T - 1)) := by
      apply antitoneOn_Ici_of_hasDerivAt_nonpos
        (f' := fun x => Real.exp (-(7 / 5) * x) * (1 + T + x) * (3 / 5 - (7 / 5) * (T + x)))
      · intro x _; exact hasDerivAt_gFactor T x
      · intro x hx
        have hx_ge : T - 1 ≤ x := hx
        have h1 : 0 ≤ Real.exp (-(7 / 5) * x) * (1 + T + x) := by
          have : 0 ≤ 1 + T + x := by linarith only [hT1, hx_ge]
          positivity
        exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith only [hT1, hx_ge])
    have hgw : g w ≤ g (T - 1) := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hwT) hwT
    have hexp_le : Real.exp ((3 / 5) * (T - 1)) ≤ Real.exp ((3 / 5) * w) :=
      Real.exp_le_exp.mpr (by linarith only [hwT])

    set u := T - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hT1]
    have hT_eq : T = 1 + u := by dsimp [u]; ring
    have hD2 : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
      have h1 := exp_ge_D2 (x := 2 * u) (by linarith only [hu0]); linarith only [h1]
    have hD1 : 1 + (7 / 5) * u ≤ Real.exp ((7 / 5) * u) := by
      have h1 := Real.add_one_le_exp ((7 / 5) * u); linarith only [h1]
    have hquad : (6 / 5) * (1 + u) ^ 2 ≤ Real.exp (2 * u) + (1 / 5 + (3 / 5) * u) * Real.exp ((7 / 5) * u) := by
      have h1 : (1 / 5 + (3 / 5) * u) * (1 + (7 / 5) * u) ≤ (1 / 5 + (3 / 5) * u) * Real.exp ((7 / 5) * u) :=
        mul_le_mul_of_nonneg_left hD1 (by linarith only [hu0])
      have h2 : (1 + 2 * u + 2 * u ^ 2) + (1 / 5 + (3 / 5) * u) * (1 + (7 / 5) * u) - (6 / 5) * (1 + u) ^ 2 =
          (12 / 25) * u + (41 / 25) * u ^ 2 := by ring
      have hnn : 0 ≤ (12 / 25) * u + (41 / 25) * u ^ 2 := by positivity
      linarith only [hD2, h1, h2, hnn]

    have hbdry_u : g (T - 1) * (3 / 10) ≤ Real.exp ((3 / 5) * (T - 1)) + (-2 / 5 + (3 / 5) * T) := by
      have hsc := mul_le_mul_of_nonneg_left hquad (le_of_lt (Real.exp_pos (-(7 / 5) * u)))
      have hL : Real.exp (-(7 / 5) * u) * ((6 / 5) * (1 + u) ^ 2) = g (T - 1) * (3 / 10) := by
        dsimp [g, u]
        have : 1 + T + (T - 1) = 2 * T := by ring
        rw [this]; ring
      have hR1 : Real.exp (-(7 / 5) * u) * Real.exp (2 * u) = Real.exp ((3 / 5) * (T - 1)) := by
        rw [← Real.exp_add]; dsimp [u]; congr 1; ring
      have hR2 : Real.exp (-(7 / 5) * u) * ((1 / 5 + (3 / 5) * u) * Real.exp ((7 / 5) * u)) =
          -2 / 5 + (3 / 5) * T := by
        have : Real.exp (-(7 / 5) * u) * ((1 / 5 + (3 / 5) * u) * Real.exp ((7 / 5) * u)) =
            (1 / 5 + (3 / 5) * u) * (Real.exp (-(7 / 5) * u) * Real.exp ((7 / 5) * u)) := by ring
        rw [this, ← Real.exp_add]
        have hz : -(7 / 5) * u + (7 / 5) * u = 0 := by ring
        rw [hz, Real.exp_zero, mul_one, hT_eq]; ring
      rw [hL, mul_add, hR1, hR2] at hsc; exact hsc
    have hcomp : -2 / 5 + (3 / 5) * T ≤ 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 := by
      have hid : 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 - (-2 / 5 + (3 / 5) * T) =
          (5 / 8) * (H + (7 / 5) * T + 4 / 5) ^ 2 := by ring
      linarith only [hid, sq_nonneg (H + (7 / 5) * T + 4 / 5)]
    have hgw_bound : g w * Real.exp H ≤ Real.exp ((3 / 5) * w) + (2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2) := by
      have h1 : g w * Real.exp H ≤ g w * (3 / 10) :=
        mul_le_mul_of_nonneg_left hexp_h (by dsimp [g]; positivity)
      have h2 : g w * (3 / 10) ≤ g (T - 1) * (3 / 10) := mul_le_mul_of_nonneg_right hgw (by positivity)
      linarith only [h1, h2, hbdry_u, hexp_le, hcomp]
    have hsc := mul_le_mul_of_nonneg_left hgw_bound (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
    have hE1 : Real.exp (-(3 / 5) * w) * (g w * Real.exp H) =
        Real.exp (-2 * w) * (1 + T + w) ^ 2 * Real.exp H := by
      dsimp [g]
      have : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * Real.exp H) =
          (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * Real.exp H := by ring
      rw [this, ← Real.exp_add]
      have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
      rw [this]
    have hE2 : Real.exp (-(3 / 5) * w) * Real.exp ((3 / 5) * w) = 1 := by
      rw [← Real.exp_add]
      have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
      rw [this, Real.exp_zero]
    rw [hE1, mul_add, hE2, mul_add] at hsc
    have hlin := rhs_lin_lower (w := w) (L := 2 * T + H) hw0
    have hU_nn : 0 ≤ Real.exp (-(3 / 5) * w) * (cU * (max (T + H - 69 / 100) 0) ^ 2) := by positivity
    unfold rhsCubic; linarith only [hsc, hlin, hU_nn]

private noncomputable def r4c_P6_gen (E2 YY TT w lam : ℝ) : ℝ :=
  (49 / 20) * YY ^ 2 * TT ^ 2 * E2 + ((3 / 2) * E2 - (1 / 2) * YY ^ 2) * TT * E2 +
    ((5 / 2) * E2 - 2 * YY ^ 2) * (YY ^ 2 - E2 - ((3 / 5) * w + (9 / 50) * lam * w ^ 2) * E2) +
    (E2 - YY ^ 2) ^ 2

private noncomputable def r4c_P6 (lam w : ℝ) : ℝ :=
  r4c_P6_gen ((1 + (7 / 10) * w + (49 / 200) * w ^ 2) ^ 2) (lam * (1 + w)) ((1 - lam) * (1 + w)) w lam

private theorem r4c_s1_id (u s : ℝ) :
    -r4c_P6 (1 - u) (4 * (s * u)) = u ^ 2 * ((1 - u) * eval2D r4c_s1_poly u s / 7812500) := by
  dsimp only [r4c_P6, r4c_P6_gen, r4c_s1_poly, eval2D, eval1D]; push_cast; ring

private theorem r4c_s2_id (s v : ℝ) :
    -r4c_P6 (1 - s * v) (4 * v) = v ^ 2 * ((1 - s * v) * eval2D r4c_s2_poly s v / 7812500) := by
  dsimp only [r4c_P6, r4c_P6_gen, r4c_s2_poly, eval2D, eval1D]; push_cast; ring

private theorem r4c_tail_id (lam u : ℝ) :
    -r4c_P6 lam (4 + u) = lam * (evalTail r4c_tail_rows lam u / 32000000000) := by
  dsimp only [r4c_P6, r4c_P6_gen, r4c_tail_rows, evalTail, eval1D]; push_cast; ring

private theorem r4c_quad_id {E2 YY TT h w lam : ℝ} (hE2 : E2 ≠ 0) :
    let neg4A := (5 / 2) * E2 - 2 * YY ^ 2
    let B := E2 - YY ^ 2 - (7 / 4) * TT * E2
    4 * E2 * neg4A * ((YY ^ 2 / E2) * (1 - h + h ^ 2 / 2) -
      (1 + (3 / 5) * w + (9 / 50) * lam * w ^ 2) + 2 * TT + h -
      (5 / 8) * (h + (7 / 5) * TT) ^ 2) =
    4 * r4c_P6_gen E2 YY TT w lam - (neg4A * h - 2 * B) ^ 2 := by
  dsimp only [r4c_P6_gen]; field_simp [hE2]; ring

private theorem regime4c {cU w T H : ℝ} (hcU : 0 ≤ cU) (hw : 0 ≤ w)
    (hT_lo : -(1 + w) ≤ T) (hT_hi : T ≤ 0) (hH : H ≤ 0) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * Real.exp H ≤ rhsCubic cU w T H := by
  set t := -T
  set h := -H
  have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hT_hi]
  have ht1 : t ≤ 1 + w := by dsimp [t]; linarith only [hT_lo]
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH]
  set lam := (1 + w - t) / (1 + w)
  have h1w : 0 < 1 + w := by linarith only [hw]
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith only [ht1]) (le_of_lt h1w)
  have hlam1 : lam ≤ 1 := (div_le_one h1w).mpr (by linarith only [ht0])
  have hYY : lam * (1 + w) = 1 + w - t := div_mul_cancel₀ _ (ne_of_gt h1w)
  have hTT : (1 - lam) * (1 + w) = t := by
    have : (1 - lam) * (1 + w) = (1 + w) - lam * (1 + w) := by ring
    rw [this, hYY]; ring
  set E := 1 + (7 / 10) * w + (49 / 200) * w ^ 2
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hE_le : E ≤ Real.exp ((7 / 10) * w) := by
    have hD2 := exp_ge_D2 (x := (7 / 10) * w) (by linarith only [hw]); dsimp [E]; linarith only [hD2]
  have hE2_le : E ^ 2 ≤ Real.exp ((7 / 5) * w) := by
    have hsq := mul_le_mul hE_le hE_le (le_of_lt hE_pos) (le_of_lt (Real.exp_pos _))
    rw [← sq, ← Real.exp_add] at hsq
    have : (7 / 10) * w + (7 / 10) * w = (7 / 5) * w := by ring
    rwa [this] at hsq
  set R := (lam * (1 + w)) ^ 2 / E ^ 2
  set r := Real.exp (-(7 / 5) * w) * (1 + w - t) ^ 2
  have hr_le_R : r ≤ R := by
    dsimp [r, R]; rw [hYY]
    have : -(7 / 5) * w = -((7 / 5) * w) := by ring
    rw [this, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
    exact div_le_div₀ (sq_nonneg _) le_rfl (sq_pos_of_pos hE_pos) hE2_le

  have hP6_np : r4c_P6 lam w ≤ 0 := by
    by_cases hw4 : w ≤ 4
    · have hbl := blowup_unit_square
        (Q := fun U V => -r4c_P6 (1 - U) (4 * V))
        (k := 2) (by linarith only [hlam1] : 0 ≤ 1 - lam) (by linarith only [hlam0] : 1 - lam ≤ 1)
        (by linarith only [hw] : 0 ≤ w / 4) (by linarith only [hw4] : w / 4 ≤ 1)
        (by dsimp only [r4c_P6, r4c_P6_gen]; norm_num)
        (fun u' s hu'0 hu'1 hs0 hs1 => by
          refine ⟨(1 - u') * eval2D r4c_s1_poly u' s / 7812500, ?_, ?_⟩
          · have hnn := check2DCert_sound (x := u') (y := s)
              (by decide) (by decide) (by decide) (by decide) chk_r4c_s1
              (zero_div_le hu'0) (le_one_div_one hu'1)
              (zero_div_le hs0) (le_one_div_one hs1)
            exact div_nonneg (mul_nonneg (by linarith only [hu'1]) hnn) (by positivity)
          · exact r4c_s1_id u' s)
        (fun s v' hs0 hs1 hv'0 hv'1 => by
          refine ⟨(1 - s * v') * eval2D r4c_s2_poly s v' / 7812500, ?_, ?_⟩
          · have hnn := check2DCert_sound (x := s) (y := v')
              (by decide) (by decide) (by decide) (by decide) chk_r4c_s2
              (zero_div_le hs0) (le_one_div_one hs1)
              (zero_div_le hv'0) (le_one_div_one hv'1)
            have h1sv : 0 ≤ 1 - s * v' := by nlinarith only [hs0, hs1, hv'0, hv'1]
            exact div_nonneg (mul_nonneg h1sv hnn) (by positivity)
          · exact r4c_s2_id s v')
      have h1 : 1 - (1 - lam) = lam := by ring
      have h2 : 4 * (w / 4) = w := by ring
      rw [h1, h2] at hbl; exact neg_nonneg.mp hbl
    · set u := w - 4
      have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hw4]
      have hw_eq : w = 4 + u := by dsimp [u]; ring
      have htail := checkTailBox_sound (x := lam) (u := u)
        (by decide) (by decide) chk_r4c_tail
        (zero_div_le hlam0) (le_one_div_one hlam1) hu0
      have hid := r4c_tail_id lam u
      rw [hw_eq]
      have hpos : 0 ≤ -r4c_P6 lam (4 + u) := by
        rw [hid]; exact mul_nonneg hlam0 (div_nonneg htail (by positivity))
      exact neg_nonneg.mp hpos

  have hneg4A_pos : 0 < (5 / 2) * E ^ 2 - 2 * (lam * (1 + w)) ^ 2 := by
    have hlam2 : (lam * (1 + w)) ^ 2 ≤ (1 + w) ^ 2 := by
      have h1 : lam * (1 + w) ≤ 1 + w := by nlinarith only [hlam1, hw]
      exact pow_le_pow_left₀ (mul_nonneg hlam0 (by linarith only [hw])) h1 2
    have h54 : 0 < (5 / 2) * E ^ 2 - 2 * (1 + w) ^ 2 := by
      have hid : (5 / 2) * E ^ 2 - 2 * (1 + w) ^ 2 =
          (1 / 2) * ((w - 5 / 9) ^ 2 * (9 / 10) + 13 / 18) +
            (343 / 400) * w ^ 3 + (2401 / 16000) * w ^ 4 := by
        dsimp [E]; ring
      rw [hid]; positivity
    linarith only [hlam2, h54]
  have hquad : R * (1 - h + h ^ 2 / 2) - (1 + (3 / 5) * w + (9 / 50) * lam * w ^ 2) +
      2 * t + h - (5 / 8) * (h + (7 / 5) * t) ^ 2 ≤ 0 := by
    set E2 := E ^ 2
    set YY := lam * (1 + w)
    set TT := (1 - lam) * (1 + w)
    set neg4A := (5 / 2) * E2 - 2 * YY ^ 2
    set B := E2 - YY ^ 2 - (7 / 4) * TT * E2
    have hE2_pos : 0 < E2 := sq_pos_of_pos hE_pos
    have hmul_id : 4 * E2 * neg4A * (R * (1 - h + h ^ 2 / 2) -
        (1 + (3 / 5) * w + (9 / 50) * lam * w ^ 2) + 2 * t + h -
        (5 / 8) * (h + (7 / 5) * t) ^ 2) =
        4 * r4c_P6 lam w - (neg4A * h - 2 * B) ^ 2 := by
      rw [← hTT]
      exact r4c_quad_id (E2 := E2) (YY := YY) (TT := TT) (h := h) (w := w) (lam := lam) (ne_of_gt hE2_pos)
    have hprod_np : 4 * E2 * neg4A * (R * (1 - h + h ^ 2 / 2) -
        (1 + (3 / 5) * w + (9 / 50) * lam * w ^ 2) + 2 * t + h -
        (5 / 8) * (h + (7 / 5) * t) ^ 2) ≤ 0 := by
      rw [hmul_id]
      exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hP6_np) (sq_nonneg _))
    exact nonpos_of_mul_nonpos_right hprod_np (mul_pos (mul_pos (by positivity) hE2_pos) hneg4A_pos)

  have h1h_nn : 0 ≤ 1 - h + h ^ 2 / 2 := by
    have hid : 1 - h + h ^ 2 / 2 = (h - 1) ^ 2 / 2 + 1 / 2 := by ring
    linarith only [hid, sq_nonneg (h - 1)]
  have hr_step : r * Real.exp (-h) ≤ R * (1 - h + h ^ 2 / 2) :=
    le_trans (mul_le_mul_of_nonneg_left (exp_neg_le_quad hh0) (by dsimp [r]; positivity))
      (mul_le_mul_of_nonneg_right hr_le_R h1h_nn)
  have hexp35 : 1 + (3 / 5) * w + (9 / 50) * lam * w ^ 2 ≤ Real.exp ((3 / 5) * w) := by
    have hD2 := exp_ge_D2 (x := (3 / 5) * w) (by linarith only [hw])
    have hlw : (9 / 50) * lam * w ^ 2 ≤ (9 / 50) * w ^ 2 := by nlinarith only [hlam1, sq_nonneg w]
    linarith only [hD2, hlw]
  have hfull : r * Real.exp (-h) - Real.exp ((3 / 5) * w) + 2 * t + h -
      (5 / 8) * (h + (7 / 5) * t) ^ 2 ≤ 0 := by linarith only [hquad, hr_step, hexp35]
  have hsc := mul_le_mul_of_nonneg_left hfull (le_of_lt (Real.exp_pos (-(3 / 5) * w)))
  have hE1 : Real.exp (-(3 / 5) * w) * (r * Real.exp (-h)) =
      Real.exp (-2 * w) * (1 + T + w) ^ 2 * Real.exp H := by
    dsimp [r, t, h]
    have h1 : 1 + w - -T = 1 + T + w := by ring
    have h2 : - -H = H := by ring
    rw [h1, h2]
    have h3 : Real.exp (-(3 / 5) * w) * (Real.exp (-(7 / 5) * w) * (1 + T + w) ^ 2 * Real.exp H) =
        (Real.exp (-(3 / 5) * w) * Real.exp (-(7 / 5) * w)) * (1 + T + w) ^ 2 * Real.exp H := by ring
    rw [h3, ← Real.exp_add]
    have : -(3 / 5) * w + -(7 / 5) * w = -2 * w := by ring
    rw [this]
  have hE2 : Real.exp (-(3 / 5) * w) * Real.exp ((3 / 5) * w) = 1 := by
    rw [← Real.exp_add]
    have : -(3 / 5) * w + (3 / 5) * w = 0 := by ring
    rw [this, Real.exp_zero]
  have hL_eq : -2 * t - h = 2 * T + H := by dsimp [t, h]; ring
  have hQ_eq : (h + (7 / 5) * t) ^ 2 = (H + (7 / 5) * T) ^ 2 := by dsimp [t, h]; ring
  have hrew : r * Real.exp (-h) - Real.exp ((3 / 5) * w) + 2 * t + h -
      (5 / 8) * (h + (7 / 5) * t) ^ 2 =
      r * Real.exp (-h) - Real.exp ((3 / 5) * w) - (2 * T + H) -
        (5 / 8) * (H + (7 / 5) * T) ^ 2 := by rw [← hL_eq, ← hQ_eq]; ring
  rw [hrew, mul_sub, mul_sub, mul_sub, hE1, hE2, mul_zero] at hsc
  have hlin := rhs_lin_lower (w := w) (L := 2 * T + H) hw
  have hU_nn : 0 ≤ Real.exp (-(3 / 5) * w) * (cU * (max (T + H - 69 / 100) 0) ^ 2) := by positivity
  unfold rhsCubic; linarith only [hsc, hlin, hU_nn]

theorem scalar_master_cubicG_partI_caseA {w T H : ℝ}
    (hw : 0 ≤ w) (hT_lo : -(1 + w) ≤ T) (hT_hi : T ≤ 1 + w) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H ≤ rhsCubic (1 / 2) w T H := by
  by_cases hH : 0 ≤ H
  · by_cases hT0 : 0 ≤ T
    · by_cases hT1 : T ≤ 1
      · exact regime1_caseA hw hT0 hT1 hH
      · exact regime2_caseA (le_of_not_ge hT1) (by linarith) hH
    · exact regime3_caseA hw hT_lo (le_of_not_ge hT0) hH
  · have hH_le : H ≤ 0 := le_of_not_ge hH
    rw [chi1_eq_neg hH_le]
    by_cases hT0 : 0 ≤ T
    · by_cases hT1 : T ≤ 1
      · exact regime4a (by norm_num) hw hT0 hT1 hH_le
      · exact regime4b (by norm_num) (le_of_not_ge hT1) (by linarith) hH_le
    · exact regime4c (by norm_num) hw hT_lo (le_of_not_ge hT0) hH_le

theorem scalar_master_cubicG_partI_caseB {w T H b : ℝ}
    (hw : 0 ≤ w) (hT_lo : -(1 + w) ≤ T) (hT_hi : T ≤ 1 + w)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hH_lo : -(1 - b) ≤ H) (hH_hi : H ≤ 1 - b) :
    Real.exp (-2 * w) * (1 + T + w) ^ 2 * psiB H b ≤ rhsCubic (11 / 20) w T H := by
  have _ := hb1; have _ := hH_lo
  by_cases hH3 : H ≤ 1 / 3
  · have hpsi : psiB H b ≤ chi1 H := psiB_le_chi1_of_le_third hb0 hH3
    have h1 : Real.exp (-2 * w) * (1 + T + w) ^ 2 * psiB H b ≤
        Real.exp (-2 * w) * (1 + T + w) ^ 2 * chi1 H :=
      mul_le_mul_of_nonneg_left hpsi (by positivity)
    have hA := scalar_master_cubicG_partI_caseA (H := H) hw hT_lo hT_hi
    have hmono : rhsCubic (1 / 2) w T H ≤ rhsCubic (11 / 20) w T H := by
      unfold rhsCubic
      have hsq : 0 ≤ Real.exp (-(3 / 5) * w) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
      linarith
    exact le_trans (le_trans h1 hA) hmono
  · have hH_ge : 1 / 3 ≤ H := le_of_not_ge hH3
    have hH_le1 : H ≤ 1 := by linarith
    have hpsi : psiB H b ≤ phiB H := psiB_le_phiB hH_hi hH_ge
    have h1 : Real.exp (-2 * w) * (1 + T + w) ^ 2 * psiB H b ≤
        Real.exp (-2 * w) * (1 + T + w) ^ 2 * phiB H :=
      mul_le_mul_of_nonneg_left hpsi (by positivity)
    refine le_trans h1 ?_
    by_cases hT0 : 0 ≤ T
    · by_cases hT1 : T ≤ 1
      · exact regime1_caseB hw hT0 hT1 hH_ge hH_le1
      · exact regime2_caseB (le_of_not_ge hT1) (by linarith) hH_ge hH_le1
    · exact regime3_caseB hw hT_lo (le_of_not_ge hT0) hH_ge hH_le1

private theorem part2_env_le_one {β b T : ℝ} (hb0 : 0 ≤ b)
    (hT_lo : -1 + b ≤ T) (hβT : β * (1 + T) ≤ 1) :
    Real.exp (2 * β * b) * (1 + T - b) ^ 2 ≤ (1 + T) ^ 2 := by
  have h1 : 1 - β * b ≤ Real.exp (-(β * b)) := by
    have := Real.add_one_le_exp (-(β * b)); linarith
  have h2 : 1 + T - b ≤ (1 + T) * (1 - β * b) := by nlinarith
  have h3 : 1 + T - b ≤ (1 + T) * Real.exp (-(β * b)) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (β * b)))
  have hR : Real.exp (β * b) * ((1 + T) * Real.exp (-(β * b))) = 1 + T := by
    have : Real.exp (β * b) * ((1 + T) * Real.exp (-(β * b))) =
        (1 + T) * (Real.exp (β * b) * Real.exp (-(β * b))) := by ring
    rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hR] at h4
  have hnn : 0 ≤ Real.exp (β * b) * (1 + T - b) := mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have hsq : (Real.exp (β * b) * (1 + T - b)) ^ 2 ≤ (1 + T) ^ 2 := by nlinarith
  have hL : (Real.exp (β * b) * (1 + T - b)) ^ 2 = Real.exp (2 * β * b) * (1 + T - b) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rwa [hL] at hsq

private theorem part2_env_mid {β b T : ℝ} (hβ : 0 < β) (hT_lo : -1 + b ≤ T) :
    Real.exp (2 * β * b) * (1 + T - b) ^ 2 ≤
      (1 / β ^ 2) * Real.exp (2 * β * (T - (1 / β - 1))) := by
  have h1 : β * (1 + T - b) ≤ Real.exp (β * (1 + T - b) - 1) := by
    have := Real.add_one_le_exp (β * (1 + T - b) - 1); linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (β * b)))
  rw [← Real.exp_add] at h2
  have hexp : β * b + (β * (1 + T - b) - 1) = β * (T - (1 / β - 1)) := by
    field_simp [ne_of_gt hβ]; ring
  rw [hexp] at h2
  have h3 : Real.exp (β * b) * (1 + T - b) ≤ (1 / β) * Real.exp (β * (T - (1 / β - 1))) := by
    have hdiv : (1 / β) * Real.exp (β * (T - (1 / β - 1))) =
        Real.exp (β * (T - (1 / β - 1))) / β := by ring
    rw [hdiv, le_div_iff₀ hβ]; linarith
  have hnn : 0 ≤ Real.exp (β * b) * (1 + T - b) := mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have hsq : (Real.exp (β * b) * (1 + T - b)) ^ 2 ≤
      ((1 / β) * Real.exp (β * (T - (1 / β - 1)))) ^ 2 := by nlinarith
  have hL : (Real.exp (β * b) * (1 + T - b)) ^ 2 = Real.exp (2 * β * b) * (1 + T - b) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hR : ((1 / β) * Real.exp (β * (T - (1 / β - 1)))) ^ 2 =
      (1 / β ^ 2) * Real.exp (2 * β * (T - (1 / β - 1))) := by
    rw [mul_pow, one_div_pow, ← Real.exp_nat_mul]; congr 2; ring
  rwa [hL, hR] at hsq

private theorem part2_env_hi {β b T : ℝ} (hT_lo : -1 + b ≤ T) (hT_hi : T ≤ 1 - b)
    (h2βT : 1 ≤ 2 * β * T) (hT0 : 0 ≤ T) :
    Real.exp (2 * β * b) * (1 + T - b) ^ 2 ≤ 4 * T ^ 2 * Real.exp (2 * β * (1 - T)) := by
  set t := 1 - T - b
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have h1 : 1 + β * t ≤ Real.exp (β * t) := by
    have := Real.add_one_le_exp (β * t); linarith
  have h2 : 1 + T - b ≤ 2 * T * (1 + β * t) := by dsimp [t]; nlinarith
  have h3 : 1 + T - b ≤ 2 * T * Real.exp (β * t) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (β * b)))
  have hR : Real.exp (β * b) * (2 * T * Real.exp (β * t)) = 2 * T * Real.exp (β * (1 - T)) := by
    have : Real.exp (β * b) * (2 * T * Real.exp (β * t)) =
        2 * T * (Real.exp (β * b) * Real.exp (β * t)) := by ring
    rw [this, ← Real.exp_add]
    have : β * b + β * t = β * (1 - T) := by dsimp [t]; ring
    rw [this]
  rw [hR] at h4
  have hnn : 0 ≤ Real.exp (β * b) * (1 + T - b) := mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have hsq : (Real.exp (β * b) * (1 + T - b)) ^ 2 ≤ (2 * T * Real.exp (β * (1 - T))) ^ 2 := by
    nlinarith
  have hL : (Real.exp (β * b) * (1 + T - b)) ^ 2 = Real.exp (2 * β * b) * (1 + T - b) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hR2 : (2 * T * Real.exp (β * (1 - T))) ^ 2 = 4 * T ^ 2 * Real.exp (2 * β * (1 - T)) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have h2 : ((2 : ℕ) : ℝ) * (β * (1 - T)) = 2 * β * (1 - T) := by push_cast; ring
    rw [h1, h2]
  rwa [hL, hR2] at hsq

private theorem part2_tail_hi {cU F T H : ℝ} (hcU : 0 ≤ cU) (hF : F ≤ 28 / 5)
    (hT : 7 / 13 ≤ T) (hH : 3 ≤ H) :
    F * chi1 H ≤ rhsCubicZero cU T H := by
  have hchi := chi1_ge_three_ub hH
  have hchi_nn : 0 ≤ chi1 H := chi1_nonneg H
  have hLHS : F * chi1 H ≤ 24 / 5 := by
    have := mul_le_mul hF hchi hchi_nn (by norm_num)
    linarith
  unfold rhsCubicZero
  have hnn : 0 ≤ (5 / 8) * (H + (7 / 5) * T) ^ 2 + cU * (max (T + H - 69 / 100) 0) ^ 2 := by
    positivity
  linarith

private theorem part2_tail_neg {cU F T H : ℝ} (hcU : 0 ≤ cU) (hF : F ≤ 28 / 5)
    (hT : 7 / 13 ≤ T) (hH : H ≤ -2) :
    F * chi1 H ≤ rhsCubicZero cU T H := by
  rw [chi1_eq_neg (by linarith)]
  have hD4 : (7 : ℝ) ≤ Real.exp 2 := by
    have := exp_ge_D4 (x := 2) (by norm_num); linarith
  have heH : Real.exp H ≤ 1 / 7 := by
    have h1 : Real.exp H ≤ Real.exp (-2) := Real.exp_le_exp.mpr hH
    have h2 : Real.exp (-2) ≤ 1 / 7 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hD4
    exact le_trans h1 h2
  have hLHS : F * Real.exp H ≤ 4 / 5 := by
    have := mul_le_mul hF heH (le_of_lt (Real.exp_pos _)) (by norm_num)
    linarith
  unfold rhsCubicZero
  have hcomp : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 =
      (3 / 5) * (1 + T) + (5 / 8) * (H + (7 / 5) * T + 4 / 5) ^ 2 := by ring
  have hU_nn : 0 ≤ cU * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
  linarith [sq_nonneg (H + (7 / 5) * T + 4 / 5)]

theorem scalar_master_cubicG_partII_half_A {b T H : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT_lo : -1 + b ≤ T) (hT_hi : T ≤ 1 - b) :
    Real.exp b * (1 + T - b) ^ 2 * chi1 H ≤ rhsCubicZero (1 / 2) T H := by
  have _ := hb1
  have hchi_nn : 0 ≤ chi1 H := chi1_nonneg H
  have henv := part2_env_le_one (β := 1 / 2) hb0 hT_lo (by linarith)
  have h2b : 2 * (1 / 2 : ℝ) * b = b := by ring
  rw [h2b] at henv
  have h1 := mul_le_mul_of_nonneg_right henv hchi_nn
  have h0 := scalar_master_cubicG_partI_caseA (w := 0) (T := T) (H := H)
    le_rfl (by linarith) (by linarith)
  rw [rhsCubic_zero] at h0
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero] at h0
  exact le_trans h1 h0

theorem scalar_master_cubicG_partII_half_B {b T H bH : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT_lo : -1 + b ≤ T) (hT_hi : T ≤ 1 - b)
    (hbH0 : 0 ≤ bH) (hbH1 : bH ≤ 1) (hH_lo : -(1 - bH) ≤ H) (hH_hi : H ≤ 1 - bH) :
    Real.exp b * (1 + T - b) ^ 2 * psiB H bH ≤ rhsCubicZero (11 / 20) T H := by
  have _ := hb1
  have hpsi_nn : 0 ≤ psiB H bH := by
    unfold psiB; exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have henv := part2_env_le_one (β := 1 / 2) hb0 hT_lo (by linarith)
  have h2b : 2 * (1 / 2 : ℝ) * b = b := by ring
  rw [h2b] at henv
  have h1 := mul_le_mul_of_nonneg_right henv hpsi_nn
  have h0 := scalar_master_cubicG_partI_caseB (w := 0) (T := T) (H := H) (b := bH)
    le_rfl (by linarith) (by linarith) hbH0 hbH1 hH_lo hH_hi
  rw [rhsCubic_zero] at h0
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero] at h0
  exact le_trans h1 h0

private noncomputable def fac35_1 (T : ℝ) : ℝ :=
  (25 / 9) * (1 + (6 / 5) * (T - 2 / 3) + ((6 / 5) * (T - 2 / 3)) ^ 2 / 2 +
    ((6 / 5) * (T - 2 / 3)) ^ 3 / 5)

private noncomputable def fac35_2 (T : ℝ) : ℝ :=
  4 * T ^ 2 * (1 + (6 / 5) * (1 - T) + ((6 / 5) * (1 - T)) ^ 2 / 2 +
    ((6 / 5) * (1 - T)) ^ 3 / 5)

private theorem p2_35_1_a_id (T s : ℝ) :
    let H := s * (69 / 100 - T)
    eval2D p2_35_1_a_poly T s =
      240000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 - fac35_1 T * (1 + H)) := by
  dsimp only [p2_35_1_a_poly, eval2D, eval1D, fac35_1]; push_cast; ring

private theorem p2_35_1_b_id (T s : ℝ) :
    let H := (69 / 100 - T) + s * (31 / 100 + T)
    eval2D p2_35_1_b_poly T s =
      1200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - fac35_1 T * (1 + H)) := by
  dsimp only [p2_35_1_b_poly, eval2D, eval1D, fac35_1]; push_cast; ring

private theorem p2_35_1_c_id (T H : ℝ) :
    eval2D p2_35_1_c_poly T H =
      600000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - fac35_1 T * (1 + H)) := by
  dsimp only [p2_35_1_c_poly, eval2D, eval1D, fac35_1]; push_cast; ring

private theorem p2_35_1_13_id (T h : ℝ) :
    let H := 1 + h
    let D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
    eval2D p2_35_1_13_poly T h =
      4800000 * ((1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2) * D4 - fac35_1 T * (2 * H)) := by
  dsimp only [p2_35_1_13_poly, eval2D, eval1D, fac35_1]; push_cast; ring

private theorem p2_35_1_n1_id (T h : ℝ) :
    eval2D p2_35_1_n1_poly T h =
      1200 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2) - fac35_1 T) := by
  dsimp only [p2_35_1_n1_poly, eval2D, eval1D, fac35_1]; push_cast; ring

private theorem p2_35_1_n2_id (T h : ℝ) :
    eval2D p2_35_1_n2_poly T h =
      1200 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2 + h ^ 3 / 6) - fac35_1 T) := by
  dsimp only [p2_35_1_n2_poly, eval2D, eval1D, fac35_1]; push_cast; ring

private theorem p2_35_1_Bm_id (T H : ℝ) :
    eval2D p2_35_1_Bm_poly T H =
      600000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (13 / 20) * (T + H - 69 / 100) ^ 2 - fac35_1 T * phiB_mid3 H) := by
  dsimp only [p2_35_1_Bm_poly, eval2D, eval1D, fac35_1, phiB_mid3]; push_cast; ring

private theorem p2_35_1_Bh_id (T H : ℝ) :
    eval2D p2_35_1_Bh_poly T H =
      600000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (13 / 20) * (T + H - 69 / 100) ^ 2 - fac35_1 T * phiB_hi3 H) := by
  dsimp only [p2_35_1_Bh_poly, eval2D, eval1D, fac35_1, phiB_hi3]; push_cast; ring

private theorem p2_35_2_0_id (T H : ℝ) :
    eval2D p2_35_2_0_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2 - fac35_2 T * (1 + H)) := by
  dsimp only [p2_35_2_0_poly, eval2D, eval1D, fac35_2]; push_cast; ring

private theorem p2_35_2_13_id (T h : ℝ) :
    let H := 1 + h
    let D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
    eval2D p2_35_2_13_poly T h =
      4800000 * ((1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (11 / 20) * (T + H - 69 / 100) ^ 2) * D4 - fac35_2 T * (2 * H)) := by
  dsimp only [p2_35_2_13_poly, eval2D, eval1D, fac35_2]; push_cast; ring

private theorem p2_35_2_n1_id (T h : ℝ) :
    eval2D p2_35_2_n1_poly T h =
      10000 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2) - fac35_2 T) := by
  dsimp only [p2_35_2_n1_poly, eval2D, eval1D, fac35_2]; push_cast; ring

private theorem p2_35_2_n2_id (T h : ℝ) :
    eval2D p2_35_2_n2_poly T h =
      30000 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2 + h ^ 3 / 6) - fac35_2 T) := by
  dsimp only [p2_35_2_n2_poly, eval2D, eval1D, fac35_2]; push_cast; ring

private theorem p2_35_2_Bm_id (T H : ℝ) :
    eval2D p2_35_2_Bm_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (13 / 20) * (T + H - 69 / 100) ^ 2 - fac35_2 T * phiB_mid3 H) := by
  dsimp only [p2_35_2_Bm_poly, eval2D, eval1D, fac35_2, phiB_mid3]; push_cast; ring

private theorem p2_35_2_Bh_id (T H : ℝ) :
    eval2D p2_35_2_Bh_poly T H =
      200000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (13 / 20) * (T + H - 69 / 100) ^ 2 - fac35_2 T * phiB_hi3 H) := by
  dsimp only [p2_35_2_Bh_poly, eval2D, eval1D, fac35_2, phiB_hi3]; push_cast; ring

private theorem fac35_1_le_28_5 {T : ℝ} (h1 : 2 / 3 ≤ T) (h2 : T ≤ 5 / 6) :
    fac35_1 T ≤ 28 / 5 := by
  unfold fac35_1
  set u := (6 / 5) * (T - 2 / 3)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 / 5 := by dsimp [u]; linarith
  have h1' : u ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
  have h2' : u ^ 3 ≤ (1 / 5) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
  linarith

private theorem fac35_2_le_28_5 {T : ℝ} (h1 : 5 / 6 ≤ T) (h2 : T ≤ 1) :
    fac35_2 T ≤ 28 / 5 := by
  unfold fac35_2
  set u := (6 / 5) * (1 - T)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 / 5 := by dsimp [u]; linarith
  have hT2 : T ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith : 0 ≤ T) h2 2
  have h1' : u ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
  have h2' : u ^ 3 ≤ (1 / 5) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
  have hpoly : 1 + u + u ^ 2 / 2 + u ^ 3 / 5 ≤ 7 / 5 := by linarith
  have hpoly_nn : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 5 := by positivity
  have := mul_le_mul (by linarith : 4 * T ^ 2 ≤ 4) hpoly hpoly_nn (by norm_num)
  linarith only [this]

private theorem partII_3_5_A_mid {T H : ℝ} (hT1 : 2 / 3 ≤ T) (hT2 : T ≤ 5 / 6) :
    fac35_1 T * chi1 H ≤ rhsCubicZero (11 / 20) T H := by
  have hF0 : 0 ≤ fac35_1 T := by
    unfold fac35_1
    have : 0 ≤ (6 / 5) * (T - 2 / 3) := by linarith only [hT1]
    positivity
  by_cases hH0 : 0 ≤ H
  · by_cases hH1 : H ≤ 1
    · rw [chi1_eq_mid hH0 hH1]; unfold rhsCubicZero
      by_cases hT69 : T ≤ 69 / 100
      · by_cases hTH : T + H ≤ 69 / 100
        · have hmax_nn : 0 ≤ (11 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
          obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param hH0 (by linarith only [hTH] : H ≤ 69 / 100 - T)
          have hnn := check2DCert_sound (x := T) (y := s)
            (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_a
            (two00_div_300_le hT1) (le_two07_div_300 hT69)
            (zero_div_le hs0) (le_one_div_one hs1)
          have hid := p2_35_1_a_id T s; dsimp only at hid
          have hH' : H = s * (69 / 100 - T) := by linarith only [hHeq]
          rw [hid, ← hH'] at hnn; clear hid
          have hle := le_of_scale_sub_nonneg (by positivity) hnn
          linarith only [hle, hmax_nn]
        · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hTH])
          rw [hmax]
          obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param (by linarith only [hTH] : 69 / 100 - T ≤ H) hH1
          have hnn := check2DCert_sound (x := T) (y := s)
            (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_b
            (two00_div_300_le hT1) (le_two07_div_300 hT69)
            (zero_div_le hs0) (le_one_div_one hs1)
          have hid := p2_35_1_b_id T s; dsimp only at hid
          have hH' : H = (69 / 100 - T) + s * (31 / 100 + T) := by linarith only [hHeq]
          rw [hid, ← hH'] at hnn; clear hid
          exact le_of_scale_sub_nonneg (by positivity) hnn
      · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT69, hH0])
        rw [hmax]
        have hnn := check2DCert_sound (x := T) (y := H)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_c
          (two07_div_300_le (le_of_not_ge hT69)) (le_250_div_300 hT2)
          (zero_div_le hH0) (le_one_div_one hH1)
        rw [p2_35_1_c_id] at hnn
        exact le_of_scale_sub_nonneg (by positivity) hnn
    · by_cases hH3 : H ≤ 3
      · rw [chi1_eq_hi (le_of_not_ge hH1)]; unfold rhsCubicZero
        have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH1])
        rw [hmax]
        set h := H - 1
        have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH1]
        have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH3]
        have hH_eq : H = 1 + h := by dsimp [h]; ring
        set D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
        have hD4_pos : 0 < D4 := by dsimp [D4]; positivity
        have hexp_ub : Real.exp (1 - H) ≤ 1 / D4 := by
          have : 1 - H = -h := by dsimp [h]; ring
          rw [this, Real.exp_neg, one_div]; exact inv_anti₀ hD4_pos (exp_ge_D4 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_13
          (four_div_six_le hT1) (le_ofNat_div hT2)
          (zero_div_le hh0) (le_ofNat_div_one hh2)
        have hid := p2_35_1_13_id T h; dsimp only at hid
        rw [hid, ← hH_eq] at hnn; clear hid
        have h1 : fac35_1 T * (2 * H * Real.exp (1 - H)) ≤ fac35_1 T * (2 * H) / D4 := by
          have := mul_le_div_of_le_one_div (by positivity : 0 ≤ fac35_1 T * (2 * H)) hexp_ub
          linarith only [this]
        have h2 : fac35_1 T * (2 * H) / D4 ≤
            1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2 := by
          rw [div_le_iff₀ hD4_pos]
          have h' := le_of_scale_sub_nonneg (by positivity) hnn
          dsimp only [D4]; rw [hH_eq] at h' ⊢; exact h'
        exact le_trans h1 h2
      · exact part2_tail_hi (by positivity) (fac35_1_le_28_5 hT1 hT2) (by linarith only [hT1]) (le_of_not_ge hH3)
  · have hH_le : H ≤ 0 := le_of_not_ge hH0
    by_cases hH2 : -2 ≤ H
    · rw [chi1_eq_neg hH_le]; unfold rhsCubicZero
      set h := -H
      have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH_le]
      have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH2]
      have hH_eq : H = -h := by dsimp [h]; ring
      have hcomp : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 =
          (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by rw [hH_eq]; ring
      have hU_nn : 0 ≤ (11 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
      by_cases hh54 : h ≤ 5 / 4
      · have hD2_pos : 0 < 1 + h + h ^ 2 / 2 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD2_pos (exp_ge_D2 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_n1
          (four_div_six_le hT1) (le_ofNat_div hT2)
          (zero_div_le hh0) (le_ofNat_div hh54)
        rw [p2_35_1_n1_id] at hnn
        have h1 : fac35_1 T * Real.exp H ≤ fac35_1 T / (1 + h + h ^ 2 / 2) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac35_1 T / (1 + h + h ^ 2 / 2) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD2_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
      · have hD3_pos : 0 < 1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD3_pos (exp_ge_D3 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_n2
          (four_div_six_le hT1) (le_ofNat_div hT2)
          (ofNat_div_le (le_of_not_ge hh54)) (le_eight_div_four hh2)
        rw [p2_35_1_n2_id] at hnn
        have h1 : fac35_1 T * Real.exp H ≤ fac35_1 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac35_1 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD3_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
    · exact part2_tail_neg (by positivity) (fac35_1_le_28_5 hT1 hT2) (by linarith only [hT1]) (le_of_not_ge hH2)

private theorem partII_3_5_A_hi {T H : ℝ} (hT1 : 5 / 6 ≤ T) (hT2 : T ≤ 1) :
    fac35_2 T * chi1 H ≤ rhsCubicZero (11 / 20) T H := by
  have hF0 : 0 ≤ fac35_2 T := by
    unfold fac35_2
    have : 0 ≤ (6 / 5) * (1 - T) := by linarith only [hT2]
    positivity
  by_cases hH0 : 0 ≤ H
  · by_cases hH1 : H ≤ 1
    · rw [chi1_eq_mid hH0 hH1]; unfold rhsCubicZero
      have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH0])
      rw [hmax]
      have hnn := check2DCert_sound (x := T) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_p2_35_2_0
        (ofNat_div_le hT1) (le_self_div_ofNat hT2)
        (zero_div_le hH0) (le_one_div_one hH1)
      rw [p2_35_2_0_id] at hnn
      exact le_of_scale_sub_nonneg (by positivity) hnn
    · by_cases hH3 : H ≤ 3
      · rw [chi1_eq_hi (le_of_not_ge hH1)]; unfold rhsCubicZero
        have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH1])
        rw [hmax]
        set h := H - 1
        have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH1]
        have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH3]
        have hH_eq : H = 1 + h := by dsimp [h]; ring
        set D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
        have hD4_pos : 0 < D4 := by dsimp [D4]; positivity
        have hexp_ub : Real.exp (1 - H) ≤ 1 / D4 := by
          have : 1 - H = -h := by dsimp [h]; ring
          rw [this, Real.exp_neg, one_div]; exact inv_anti₀ hD4_pos (exp_ge_D4 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_2_13
          (ofNat_div_le hT1) (le_self_div_ofNat hT2)
          (zero_div_le hh0) (le_ofNat_div_one hh2)
        have hid := p2_35_2_13_id T h; dsimp only at hid
        rw [hid, ← hH_eq] at hnn; clear hid
        have h1 : fac35_2 T * (2 * H * Real.exp (1 - H)) ≤ fac35_2 T * (2 * H) / D4 := by
          have := mul_le_div_of_le_one_div (by positivity : 0 ≤ fac35_2 T * (2 * H)) hexp_ub
          linarith only [this]
        have h2 : fac35_2 T * (2 * H) / D4 ≤
            1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 + (11 / 20) * (T + H - 69 / 100) ^ 2 := by
          rw [div_le_iff₀ hD4_pos]
          have h' := le_of_scale_sub_nonneg (by positivity) hnn
          dsimp only [D4]; rw [hH_eq] at h' ⊢; exact h'
        exact le_trans h1 h2
      · exact part2_tail_hi (by positivity) (fac35_2_le_28_5 hT1 hT2) (by linarith only [hT1]) (le_of_not_ge hH3)
  · have hH_le : H ≤ 0 := le_of_not_ge hH0
    by_cases hH2 : -2 ≤ H
    · rw [chi1_eq_neg hH_le]; unfold rhsCubicZero
      set h := -H
      have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH_le]
      have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH2]
      have hH_eq : H = -h := by dsimp [h]; ring
      have hcomp : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 =
          (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by rw [hH_eq]; ring
      have hU_nn : 0 ≤ (11 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
      by_cases hh54 : h ≤ 5 / 4
      · have hD2_pos : 0 < 1 + h + h ^ 2 / 2 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD2_pos (exp_ge_D2 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_2_n1
          (ofNat_div_le hT1) (le_self_div_ofNat hT2)
          (zero_div_le hh0) (le_ofNat_div hh54)
        rw [p2_35_2_n1_id] at hnn
        have h1 : fac35_2 T * Real.exp H ≤ fac35_2 T / (1 + h + h ^ 2 / 2) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac35_2 T / (1 + h + h ^ 2 / 2) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD2_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
      · have hD3_pos : 0 < 1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD3_pos (exp_ge_D3 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_35_2_n2
          (ofNat_div_le hT1) (le_self_div_ofNat hT2)
          (ofNat_div_le (le_of_not_ge hh54)) (le_eight_div_four hh2)
        rw [p2_35_2_n2_id] at hnn
        have h1 : fac35_2 T * Real.exp H ≤ fac35_2 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac35_2 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD3_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
    · exact part2_tail_neg (by positivity) (fac35_2_le_28_5 hT1 hT2) (by linarith only [hT1]) (le_of_not_ge hH2)

theorem scalar_master_cubicG_partII_3_5_A {b T H : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT_lo : -1 + b ≤ T) (hT_hi : T ≤ 1 - b) :
    Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2 * chi1 H ≤ rhsCubicZero (11 / 20) T H := by
  have _ := hb1
  have hchi_nn : 0 ≤ chi1 H := chi1_nonneg H
  have h2b : 2 * (3 / 5 : ℝ) * b = (6 / 5) * b := by ring
  by_cases hT23 : T ≤ 2 / 3
  · have henv := part2_env_le_one (β := 3 / 5) hb0 hT_lo (by linarith)
    rw [h2b] at henv
    have h1 := mul_le_mul_of_nonneg_right henv hchi_nn
    have h0 := scalar_master_cubicG_partI_caseA (w := 0) (T := T) (H := H)
      le_rfl (by linarith) (by linarith)
    rw [rhsCubic_zero] at h0
    simp only [mul_zero, Real.exp_zero, one_mul, add_zero] at h0
    have hmono : rhsCubicZero (1 / 2) T H ≤ rhsCubicZero (11 / 20) T H := by
      unfold rhsCubicZero; linarith only [sq_nonneg (max (T + H - 69 / 100) 0)]
    exact le_trans (le_trans h1 h0) hmono
  · have hT_ge : 2 / 3 ≤ T := le_of_not_ge hT23
    by_cases hT56 : T ≤ 5 / 6
    · have henv := part2_env_mid (β := 3 / 5) (by norm_num) hT_lo
      have hfac : Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2 ≤ fac35_1 T := by
        have hexp := exp_le_deg3_on_quarter (x := (6 / 5) * (T - 2 / 3)) (by linarith) (by linarith)
        have hrew1 : 2 * (3 / 5 : ℝ) * b = (6 / 5) * b := by ring
        have hrew2 : (1 / (3 / 5 : ℝ) ^ 2) = 25 / 9 := by norm_num
        have hrew3 : 2 * (3 / 5 : ℝ) * (T - (1 / (3 / 5 : ℝ) - 1)) = (6 / 5) * (T - 2 / 3) := by ring
        rw [hrew1, hrew2, hrew3] at henv
        exact le_trans henv (mul_le_mul_of_nonneg_left hexp (by norm_num))
      exact le_trans (mul_le_mul_of_nonneg_right hfac hchi_nn) (partII_3_5_A_mid hT_ge hT56)
    · have hT_ge56 : 5 / 6 ≤ T := le_of_not_ge hT56
      have hT_le1 : T ≤ 1 := by linarith
      have henv := part2_env_hi (β := 3 / 5) hT_lo hT_hi (by linarith) (by linarith)
      have hfac : Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2 ≤ fac35_2 T := by
        have hexp := exp_le_deg3_on_quarter (x := (6 / 5) * (1 - T)) (by linarith) (by linarith)
        have hrew1 : 2 * (3 / 5 : ℝ) * b = (6 / 5) * b := by ring
        have hrew2 : 2 * (3 / 5 : ℝ) * (1 - T) = (6 / 5) * (1 - T) := by ring
        rw [hrew1, hrew2] at henv
        exact le_trans henv (mul_le_mul_of_nonneg_left hexp (by positivity))
      exact le_trans (mul_le_mul_of_nonneg_right hfac hchi_nn) (partII_3_5_A_hi hT_ge56 hT_le1)

theorem scalar_master_cubicG_partII_3_5_B {b T H bH : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT_lo : -1 + b ≤ T) (hT_hi : T ≤ 1 - b)
    (hbH0 : 0 ≤ bH) (hbH1 : bH ≤ 1) (hH_lo : -(1 - bH) ≤ H) (hH_hi : H ≤ 1 - bH) :
    Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2 * psiB H bH ≤ rhsCubicZero (13 / 20) T H := by
  have _ := hb1; have _ := hbH1; have _ := hH_lo
  by_cases hH3 : H ≤ 1 / 3
  · have hpsi := psiB_le_chi1_of_le_third hbH0 hH3
    have h1 := mul_le_mul_of_nonneg_left hpsi (by positivity : 0 ≤ Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2)
    have hA := scalar_master_cubicG_partII_3_5_A (H := H) hb0 hb1 hT_lo hT_hi
    have hmono : rhsCubicZero (11 / 20) T H ≤ rhsCubicZero (13 / 20) T H := by
      unfold rhsCubicZero; linarith only [sq_nonneg (max (T + H - 69 / 100) 0)]
    exact le_trans (le_trans h1 hA) hmono
  · have hH_ge : 1 / 3 ≤ H := le_of_not_ge hH3
    have hH_le1 : H ≤ 1 := by linarith
    have hpsi := psiB_le_phiB hH_hi hH_ge
    have hphi_nn : 0 ≤ phiB H := by unfold phiB; split_ifs <;> positivity
    have h1 := mul_le_mul_of_nonneg_left hpsi (by positivity : 0 ≤ Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2)
    refine le_trans h1 ?_
    by_cases hT23 : T ≤ 2 / 3
    · have henv := part2_env_le_one (β := 3 / 5) hb0 hT_lo (by linarith)
      have h2b : 2 * (3 / 5 : ℝ) * b = (6 / 5) * b := by ring
      rw [h2b] at henv
      have h2 := mul_le_mul_of_nonneg_right henv hphi_nn

      have h0 : (1 + T) ^ 2 * phiB H ≤ rhsCubicZero (11 / 20) T H := by
        rw [← rhsCubic_zero]
        by_cases hT0 : 0 ≤ T
        · have := regime1_caseB (w := 0) (T := T) (H := H) le_rfl hT0 (by linarith) hH_ge hH_le1
          simpa using this
        · have := regime3_caseB (w := 0) (T := T) (H := H) le_rfl (by linarith) (le_of_not_ge hT0) hH_ge hH_le1
          simpa using this
      have hmono : rhsCubicZero (11 / 20) T H ≤ rhsCubicZero (13 / 20) T H := by
        unfold rhsCubicZero; linarith only [sq_nonneg (max (T + H - 69 / 100) 0)]
      exact le_trans (le_trans h2 h0) hmono
    · have hT_ge : 2 / 3 ≤ T := le_of_not_ge hT23
      unfold rhsCubicZero
      have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith)
      rw [hmax]
      by_cases hT56 : T ≤ 5 / 6
      · have henv := part2_env_mid (β := 3 / 5) (by norm_num) hT_lo
        have hfac : Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2 ≤ fac35_1 T := by
          have hexp := exp_le_deg3_on_quarter (x := (6 / 5) * (T - 2 / 3))
            (by linarith only [hT_ge]) (by linarith only [hT56])
          have hrew1 : 2 * (3 / 5 : ℝ) * b = (6 / 5) * b := by ring
          have hrew2 : (1 / (3 / 5 : ℝ) ^ 2) = 25 / 9 := by norm_num
          have hrew3 : 2 * (3 / 5 : ℝ) * (T - (1 / (3 / 5 : ℝ) - 1)) = (6 / 5) * (T - 2 / 3) := by ring
          rw [hrew1, hrew2, hrew3] at henv
          exact le_trans henv (mul_le_mul_of_nonneg_left hexp (by norm_num))
        have hF0 : 0 ≤ fac35_1 T := by
          unfold fac35_1
          have : 0 ≤ (6 / 5) * (T - 2 / 3) := by linarith only [hT_ge]
          positivity
        have h2 := mul_le_mul_of_nonneg_right hfac hphi_nn
        refine le_trans h2 ?_
        by_cases h23 : H ≤ 2 / 3
        · have hphi := mul_le_mul_of_nonneg_left (phiB_le_mid3 hH_ge h23) hF0
          have hnn := check2DCert_sound (x := T) (y := H)
            (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_Bm
            (four_div_six_le hT_ge) (le_ofNat_div hT56)
            (one_div_ofNat_le hH_ge) (le_ofNat_div h23)
          rw [p2_35_1_Bm_id] at hnn
          exact le_trans hphi (le_of_scale_sub_nonneg (by positivity) hnn)
        · have hH_ge23 : 2 / 3 ≤ H := le_of_not_ge h23
          have hphi := mul_le_mul_of_nonneg_left (phiB_le_hi3 hH_ge23 hH_le1) hF0
          have hnn := check2DCert_sound (x := T) (y := H)
            (by decide) (by decide) (by decide) (by decide) chk_p2_35_1_Bh
            (four_div_six_le hT_ge) (le_ofNat_div hT56)
            (ofNat_div_le hH_ge23) (le_self_div_ofNat hH_le1)
          rw [p2_35_1_Bh_id] at hnn
          exact le_trans hphi (le_of_scale_sub_nonneg (by positivity) hnn)
      · have hT_ge56 : 5 / 6 ≤ T := le_of_not_ge hT56
        have hT_le1 : T ≤ 1 := by linarith only [hT_hi, hb0]
        have henv := part2_env_hi (β := 3 / 5) hT_lo hT_hi (by linarith only [hT_ge56]) (by linarith only [hT_ge56])
        have hfac : Real.exp ((6 / 5) * b) * (1 + T - b) ^ 2 ≤ fac35_2 T := by
          have hexp := exp_le_deg3_on_quarter (x := (6 / 5) * (1 - T))
            (by linarith only [hT_le1]) (by linarith only [hT_ge56])
          have hrew1 : 2 * (3 / 5 : ℝ) * b = (6 / 5) * b := by ring
          have hrew2 : 2 * (3 / 5 : ℝ) * (1 - T) = (6 / 5) * (1 - T) := by ring
          rw [hrew1, hrew2] at henv
          exact le_trans henv (mul_le_mul_of_nonneg_left hexp (by positivity))
        have hF0 : 0 ≤ fac35_2 T := by
          unfold fac35_2
          have : 0 ≤ (6 / 5) * (1 - T) := by linarith only [hT_le1]
          positivity
        have h2 := mul_le_mul_of_nonneg_right hfac hphi_nn
        refine le_trans h2 ?_
        by_cases h23 : H ≤ 2 / 3
        · have hphi := mul_le_mul_of_nonneg_left (phiB_le_mid3 hH_ge h23) hF0
          have hnn := check2DCert_sound (x := T) (y := H)
            (by decide) (by decide) (by decide) (by decide) chk_p2_35_2_Bm
            (ofNat_div_le hT_ge56) (le_self_div_ofNat hT_le1)
            (one_div_ofNat_le hH_ge) (le_ofNat_div h23)
          rw [p2_35_2_Bm_id] at hnn
          exact le_trans hphi (le_of_scale_sub_nonneg (by positivity) hnn)
        · have hH_ge23 : 2 / 3 ≤ H := le_of_not_ge h23
          have hphi := mul_le_mul_of_nonneg_left (phiB_le_hi3 hH_ge23 hH_le1) hF0
          have hnn := check2DCert_sound (x := T) (y := H)
            (by decide) (by decide) (by decide) (by decide) chk_p2_35_2_Bh
            (ofNat_div_le hT_ge56) (le_self_div_ofNat hT_le1)
            (ofNat_div_le hH_ge23) (le_self_div_ofNat hH_le1)
          rw [p2_35_2_Bh_id] at hnn
          exact le_trans hphi (le_of_scale_sub_nonneg (by positivity) hnn)

private noncomputable def fac1320_1 (T : ℝ) : ℝ :=
  (400 / 169) * (1 + (13 / 10) * (T - 7 / 13) + ((13 / 10) * (T - 7 / 13)) ^ 2 / 2 +
    ((13 / 10) * (T - 7 / 13)) ^ 3 / 6 + ((13 / 10) * (T - 7 / 13)) ^ 4 / 20)

private noncomputable def fac1320_2 (T : ℝ) : ℝ :=
  4 * T ^ 2 * (1 + (13 / 10) * (1 - T) + ((13 / 10) * (1 - T)) ^ 2 / 2 +
    ((13 / 10) * (1 - T)) ^ 3 / 6 + ((13 / 10) * (1 - T)) ^ 4 / 20)

private theorem p2_1320_1_a_id (T s : ℝ) :
    let H := s * (69 / 100 - T)
    eval2D p2_1320_1_a_poly T s =
      202800000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 - fac1320_1 T * (1 + H)) := by
  dsimp only [p2_1320_1_a_poly, eval2D, eval1D, fac1320_1]; push_cast; ring

private theorem p2_1320_1_b_id (T s : ℝ) :
    let H := (69 / 100 - T) + s * (31 / 100 + T)
    eval2D p2_1320_1_b_poly T s =
      202800000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (21 / 20) * (T + H - 69 / 100) ^ 2 - fac1320_1 T * (1 + H)) := by
  dsimp only [p2_1320_1_b_poly, eval2D, eval1D, fac1320_1]; push_cast; ring

private theorem p2_1320_1_c_id (T H : ℝ) :
    eval2D p2_1320_1_c_poly T H =
      101400000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (21 / 20) * (T + H - 69 / 100) ^ 2 - fac1320_1 T * (1 + H)) := by
  dsimp only [p2_1320_1_c_poly, eval2D, eval1D, fac1320_1]; push_cast; ring

private theorem p2_1320_1_13_id (T h : ℝ) :
    let H := 1 + h
    let D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
    eval2D p2_1320_1_13_poly T h =
      811200000 * ((1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (21 / 20) * (T + H - 69 / 100) ^ 2) * D4 - fac1320_1 T * (2 * H)) := by
  dsimp only [p2_1320_1_13_poly, eval2D, eval1D, fac1320_1]; push_cast; ring

private theorem p2_1320_1_n1_id (T h : ℝ) :
    eval2D p2_1320_1_n1_poly T h =
      1014000 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2) - fac1320_1 T) := by
  dsimp only [p2_1320_1_n1_poly, eval2D, eval1D, fac1320_1]; push_cast; ring

private theorem p2_1320_1_n2_id (T h : ℝ) :
    eval2D p2_1320_1_n2_poly T h =
      1014000 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2 + h ^ 3 / 6) - fac1320_1 T) := by
  dsimp only [p2_1320_1_n2_poly, eval2D, eval1D, fac1320_1]; push_cast; ring

private theorem p2_1320_2_0_id (T H : ℝ) :
    eval2D p2_1320_2_0_poly T H =
      600000 * (1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (21 / 20) * (T + H - 69 / 100) ^ 2 - fac1320_2 T * (1 + H)) := by
  dsimp only [p2_1320_2_0_poly, eval2D, eval1D, fac1320_2]; push_cast; ring

private theorem p2_1320_2_13_id (T h : ℝ) :
    let H := 1 + h
    let D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
    eval2D p2_1320_2_13_poly T h =
      4800000 * ((1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 +
        (21 / 20) * (T + H - 69 / 100) ^ 2) * D4 - fac1320_2 T * (2 * H)) := by
  dsimp only [p2_1320_2_13_poly, eval2D, eval1D, fac1320_2]; push_cast; ring

private theorem p2_1320_2_n1_id (T h : ℝ) :
    eval2D p2_1320_2_n1_poly T h =
      150000 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2) - fac1320_2 T) := by
  dsimp only [p2_1320_2_n1_poly, eval2D, eval1D, fac1320_2]; push_cast; ring

private theorem p2_1320_2_n2_id (T h : ℝ) :
    eval2D p2_1320_2_n2_poly T h =
      150000 * (((3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2) *
        (1 + h + h ^ 2 / 2 + h ^ 3 / 6) - fac1320_2 T) := by
  dsimp only [p2_1320_2_n2_poly, eval2D, eval1D, fac1320_2]; push_cast; ring

private theorem fac1320_1_le_28_5 {T : ℝ} (h1 : 7 / 13 ≤ T) (h2 : T ≤ 10 / 13) :
    fac1320_1 T ≤ 28 / 5 := by
  unfold fac1320_1
  set u := (13 / 10) * (T - 7 / 13)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 3 / 10 := by dsimp [u]; linarith
  have h1' : u ^ 2 ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
  have h2' : u ^ 3 ≤ (3 / 10) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
  have h3' : u ^ 4 ≤ (3 / 10) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
  linarith

private theorem fac1320_2_le_28_5 {T : ℝ} (h1 : 10 / 13 ≤ T) (h2 : T ≤ 1) :
    fac1320_2 T ≤ 28 / 5 := by
  unfold fac1320_2
  set u := (13 / 10) * (1 - T)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 3 / 10 := by dsimp [u]; linarith
  have hT2 : T ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith : 0 ≤ T) h2 2
  have h1' : u ^ 2 ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
  have h2' : u ^ 3 ≤ (3 / 10) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
  have h3' : u ^ 4 ≤ (3 / 10) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
  have hpoly : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 20 ≤ 7 / 5 := by linarith
  have hpoly_nn : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 20 := by positivity
  have := mul_le_mul (by linarith : 4 * T ^ 2 ≤ 4) hpoly hpoly_nn (by norm_num)
  linarith only [this]

private theorem partII_13_20_A_mid {T H : ℝ} (hT1 : 7 / 13 ≤ T) (hT2 : T ≤ 10 / 13) :
    fac1320_1 T * chi1 H ≤ rhsCubicZero (21 / 20) T H := by
  have hF0 : 0 ≤ fac1320_1 T := by
    unfold fac1320_1
    have : 0 ≤ (13 / 10) * (T - 7 / 13) := by linarith only [hT1]
    positivity
  by_cases hH0 : 0 ≤ H
  · by_cases hH1 : H ≤ 1
    · rw [chi1_eq_mid hH0 hH1]; unfold rhsCubicZero
      by_cases hT69 : T ≤ 69 / 100
      · by_cases hTH : T + H ≤ 69 / 100
        · have hmax_nn : 0 ≤ (21 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
          obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param hH0 (by linarith only [hTH] : H ≤ 69 / 100 - T)
          have hnn := check2DCert_sound (x := T) (y := s)
            (by decide) (by decide) (by decide) (by decide) chk_p2_1320_1_a
            (seven00_div_1300_le hT1) (le_897_div_1300 hT69)
            (zero_div_le hs0) (le_one_div_one hs1)
          have hid := p2_1320_1_a_id T s; dsimp only at hid
          have hH' : H = s * (69 / 100 - T) := by linarith only [hHeq]
          rw [hid, ← hH'] at hnn; clear hid
          have hle := le_of_scale_sub_nonneg (by positivity) hnn
          linarith only [hle, hmax_nn]
        · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hTH])
          rw [hmax]
          obtain ⟨s, hs0, hs1, hHeq⟩ := exists_unit_param (by linarith only [hTH] : 69 / 100 - T ≤ H) hH1
          have hnn := check2DCert_sound (x := T) (y := s)
            (by decide) (by decide) (by decide) (by decide) chk_p2_1320_1_b
            (seven00_div_1300_le hT1) (le_897_div_1300 hT69)
            (zero_div_le hs0) (le_one_div_one hs1)
          have hid := p2_1320_1_b_id T s; dsimp only at hid
          have hH' : H = (69 / 100 - T) + s * (31 / 100 + T) := by linarith only [hHeq]
          rw [hid, ← hH'] at hnn; clear hid
          exact le_of_scale_sub_nonneg (by positivity) hnn
      · have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT69, hH0])
        rw [hmax]
        have hnn := check2DCert_sound (x := T) (y := H)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_1_c
          (eight97_div_1300_le (le_of_not_ge hT69)) (le_1000_div_1300 hT2)
          (zero_div_le hH0) (le_one_div_one hH1)
        rw [p2_1320_1_c_id] at hnn
        exact le_of_scale_sub_nonneg (by positivity) hnn
    · by_cases hH3 : H ≤ 3
      · rw [chi1_eq_hi (le_of_not_ge hH1)]; unfold rhsCubicZero
        have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH1])
        rw [hmax]
        set h := H - 1
        have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH1]
        have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH3]
        have hH_eq : H = 1 + h := by dsimp [h]; ring
        set D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
        have hD4_pos : 0 < D4 := by dsimp [D4]; positivity
        have hexp_ub : Real.exp (1 - H) ≤ 1 / D4 := by
          have : 1 - H = -h := by dsimp [h]; ring
          rw [this, Real.exp_neg, one_div]; exact inv_anti₀ hD4_pos (exp_ge_D4 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_1_13
          (ofNat_div_le hT1) (le_ofNat_div hT2)
          (zero_div_le hh0) (le_ofNat_div_one hh2)
        have hid := p2_1320_1_13_id T h; dsimp only at hid
        rw [hid, ← hH_eq] at hnn; clear hid
        have h1 : fac1320_1 T * (2 * H * Real.exp (1 - H)) ≤ fac1320_1 T * (2 * H) / D4 := by
          have := mul_le_div_of_le_one_div (by positivity : 0 ≤ fac1320_1 T * (2 * H)) hexp_ub
          linarith only [this]
        have h2 : fac1320_1 T * (2 * H) / D4 ≤
            1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 + (21 / 20) * (T + H - 69 / 100) ^ 2 := by
          rw [div_le_iff₀ hD4_pos]
          have h' := le_of_scale_sub_nonneg (by positivity) hnn
          dsimp only [D4]; rw [hH_eq] at h' ⊢; exact h'
        exact le_trans h1 h2
      · exact part2_tail_hi (by positivity) (fac1320_1_le_28_5 hT1 hT2) hT1 (le_of_not_ge hH3)
  · have hH_le : H ≤ 0 := le_of_not_ge hH0
    by_cases hH2 : -2 ≤ H
    · rw [chi1_eq_neg hH_le]; unfold rhsCubicZero
      set h := -H
      have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH_le]
      have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH2]
      have hH_eq : H = -h := by dsimp [h]; ring
      have hcomp : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 =
          (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by rw [hH_eq]; ring
      have hU_nn : 0 ≤ (21 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
      by_cases hh54 : h ≤ 5 / 4
      · have hD2_pos : 0 < 1 + h + h ^ 2 / 2 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD2_pos (exp_ge_D2 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_1_n1
          (ofNat_div_le hT1) (le_ofNat_div hT2)
          (zero_div_le hh0) (le_ofNat_div hh54)
        rw [p2_1320_1_n1_id] at hnn
        have h1 : fac1320_1 T * Real.exp H ≤ fac1320_1 T / (1 + h + h ^ 2 / 2) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac1320_1 T / (1 + h + h ^ 2 / 2) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD2_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
      · have hD3_pos : 0 < 1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD3_pos (exp_ge_D3 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_1_n2
          (ofNat_div_le hT1) (le_ofNat_div hT2)
          (ofNat_div_le (le_of_not_ge hh54)) (le_eight_div_four hh2)
        rw [p2_1320_1_n2_id] at hnn
        have h1 : fac1320_1 T * Real.exp H ≤ fac1320_1 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac1320_1 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD3_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
    · exact part2_tail_neg (by positivity) (fac1320_1_le_28_5 hT1 hT2) hT1 (le_of_not_ge hH2)

private theorem partII_13_20_A_hi {T H : ℝ} (hT1 : 10 / 13 ≤ T) (hT2 : T ≤ 1) :
    fac1320_2 T * chi1 H ≤ rhsCubicZero (21 / 20) T H := by
  have hF0 : 0 ≤ fac1320_2 T := by
    unfold fac1320_2
    have : 0 ≤ (13 / 10) * (1 - T) := by linarith only [hT2]
    positivity
  by_cases hH0 : 0 ≤ H
  · by_cases hH1 : H ≤ 1
    · rw [chi1_eq_mid hH0 hH1]; unfold rhsCubicZero
      have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH0])
      rw [hmax]
      have hnn := check2DCert_sound (x := T) (y := H)
        (by decide) (by decide) (by decide) (by decide) chk_p2_1320_2_0
        (ofNat_div_le hT1) (le_self_div_ofNat hT2)
        (zero_div_le hH0) (le_one_div_one hH1)
      rw [p2_1320_2_0_id] at hnn
      exact le_of_scale_sub_nonneg (by positivity) hnn
    · by_cases hH3 : H ≤ 3
      · rw [chi1_eq_hi (le_of_not_ge hH1)]; unfold rhsCubicZero
        have hmax : max (T + H - 69 / 100) 0 = T + H - 69 / 100 := max_eq_left (by linarith only [hT1, hH1])
        rw [hmax]
        set h := H - 1
        have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH1]
        have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH3]
        have hH_eq : H = 1 + h := by dsimp [h]; ring
        set D4 := 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24
        have hD4_pos : 0 < D4 := by dsimp [D4]; positivity
        have hexp_ub : Real.exp (1 - H) ≤ 1 / D4 := by
          have : 1 - H = -h := by dsimp [h]; ring
          rw [this, Real.exp_neg, one_div]; exact inv_anti₀ hD4_pos (exp_ge_D4 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_2_13
          (ofNat_div_le hT1) (le_self_div_ofNat hT2)
          (zero_div_le hh0) (le_ofNat_div_one hh2)
        have hid := p2_1320_2_13_id T h; dsimp only at hid
        rw [hid, ← hH_eq] at hnn; clear hid
        have h1 : fac1320_2 T * (2 * H * Real.exp (1 - H)) ≤ fac1320_2 T * (2 * H) / D4 := by
          have := mul_le_div_of_le_one_div (by positivity : 0 ≤ fac1320_2 T * (2 * H)) hexp_ub
          linarith only [this]
        have h2 : fac1320_2 T * (2 * H) / D4 ≤
            1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 + (21 / 20) * (T + H - 69 / 100) ^ 2 := by
          rw [div_le_iff₀ hD4_pos]
          have h' := le_of_scale_sub_nonneg (by positivity) hnn
          dsimp only [D4]; rw [hH_eq] at h' ⊢; exact h'
        exact le_trans h1 h2
      · exact part2_tail_hi (by positivity) (fac1320_2_le_28_5 hT1 hT2) (by linarith only [hT1]) (le_of_not_ge hH3)
  · have hH_le : H ≤ 0 := le_of_not_ge hH0
    by_cases hH2 : -2 ≤ H
    · rw [chi1_eq_neg hH_le]; unfold rhsCubicZero
      set h := -H
      have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hH_le]
      have hh2 : h ≤ 2 := by dsimp [h]; linarith only [hH2]
      have hH_eq : H = -h := by dsimp [h]; ring
      have hcomp : 1 + 2 * T + H + (5 / 8) * (H + (7 / 5) * T) ^ 2 =
          (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by rw [hH_eq]; ring
      have hU_nn : 0 ≤ (21 / 20) * (max (T + H - 69 / 100) 0) ^ 2 := by positivity
      by_cases hh54 : h ≤ 5 / 4
      · have hD2_pos : 0 < 1 + h + h ^ 2 / 2 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD2_pos (exp_ge_D2 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_2_n1
          (ofNat_div_le hT1) (le_self_div_ofNat hT2)
          (zero_div_le hh0) (le_ofNat_div hh54)
        rw [p2_1320_2_n1_id] at hnn
        have h1 : fac1320_2 T * Real.exp H ≤ fac1320_2 T / (1 + h + h ^ 2 / 2) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac1320_2 T / (1 + h + h ^ 2 / 2) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD2_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
      · have hD3_pos : 0 < 1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by positivity
        have hexp_ub : Real.exp H ≤ 1 / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) := by
          rw [hH_eq, Real.exp_neg, one_div]; exact inv_anti₀ hD3_pos (exp_ge_D3 hh0)
        have hnn := check2DCert_sound (x := T) (y := h)
          (by decide) (by decide) (by decide) (by decide) chk_p2_1320_2_n2
          (ofNat_div_le hT1) (le_self_div_ofNat hT2)
          (ofNat_div_le (le_of_not_ge hh54)) (le_eight_div_four hh2)
        rw [p2_1320_2_n2_id] at hnn
        have h1 : fac1320_2 T * Real.exp H ≤ fac1320_2 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) :=
          mul_le_div_of_le_one_div hF0 hexp_ub
        have h2 : fac1320_2 T / (1 + h + h ^ 2 / 2 + h ^ 3 / 6) ≤
            (3 / 5) * (1 + T) + (5 / 8) * (h - 4 / 5 - (7 / 5) * T) ^ 2 := by
          rw [div_le_iff₀ hD3_pos]; exact le_of_scale_sub_nonneg (by positivity) hnn
        exact le_add_of_le_of_nonneg (hcomp.symm ▸ le_trans h1 h2) hU_nn
    · exact part2_tail_neg (by positivity) (fac1320_2_le_28_5 hT1 hT2) (by linarith only [hT1]) (le_of_not_ge hH2)

theorem scalar_master_cubicG_partII_13_20_A {b T H : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT_lo : -1 + b ≤ T) (hT_hi : T ≤ 1 - b) :
    Real.exp ((13 / 10) * b) * (1 + T - b) ^ 2 * chi1 H ≤ rhsCubicZero (21 / 20) T H := by
  have _ := hb1
  have hchi_nn : 0 ≤ chi1 H := chi1_nonneg H
  have h2b : 2 * (13 / 20 : ℝ) * b = (13 / 10) * b := by ring
  by_cases hT7 : T ≤ 7 / 13
  · have henv := part2_env_le_one (β := 13 / 20) hb0 hT_lo (by linarith)
    rw [h2b] at henv
    have h1 := mul_le_mul_of_nonneg_right henv hchi_nn
    have h0 := scalar_master_cubicG_partI_caseA (w := 0) (T := T) (H := H)
      le_rfl (by linarith) (by linarith)
    rw [rhsCubic_zero] at h0
    simp only [mul_zero, Real.exp_zero, one_mul, add_zero] at h0
    have hmono : rhsCubicZero (1 / 2) T H ≤ rhsCubicZero (21 / 20) T H := by
      unfold rhsCubicZero; linarith only [sq_nonneg (max (T + H - 69 / 100) 0)]
    exact le_trans (le_trans h1 h0) hmono
  · have hT_ge : 7 / 13 ≤ T := le_of_not_ge hT7
    by_cases hT10 : T ≤ 10 / 13
    · have henv := part2_env_mid (β := 13 / 20) (by norm_num) hT_lo
      have hfac : Real.exp ((13 / 10) * b) * (1 + T - b) ^ 2 ≤ fac1320_1 T := by
        have hexp := exp_le_deg4_on_3_10 (x := (13 / 10) * (T - 7 / 13)) (by linarith) (by linarith)
        have hrew1 : 2 * (13 / 20 : ℝ) * b = (13 / 10) * b := by ring
        have hrew2 : (1 / (13 / 20 : ℝ) ^ 2) = 400 / 169 := by norm_num
        have hrew3 : 2 * (13 / 20 : ℝ) * (T - (1 / (13 / 20 : ℝ) - 1)) = (13 / 10) * (T - 7 / 13) := by ring
        rw [hrew1, hrew2, hrew3] at henv
        exact le_trans henv (mul_le_mul_of_nonneg_left hexp (by norm_num))
      exact le_trans (mul_le_mul_of_nonneg_right hfac hchi_nn) (partII_13_20_A_mid hT_ge hT10)
    · have hT_ge10 : 10 / 13 ≤ T := le_of_not_ge hT10
      have hT_le1 : T ≤ 1 := by linarith
      have henv := part2_env_hi (β := 13 / 20) hT_lo hT_hi (by linarith) (by linarith)
      have hfac : Real.exp ((13 / 10) * b) * (1 + T - b) ^ 2 ≤ fac1320_2 T := by
        have hexp := exp_le_deg4_on_3_10 (x := (13 / 10) * (1 - T)) (by linarith) (by linarith)
        have hrew1 : 2 * (13 / 20 : ℝ) * b = (13 / 10) * b := by ring
        have hrew2 : 2 * (13 / 20 : ℝ) * (1 - T) = (13 / 10) * (1 - T) := by ring
        rw [hrew1, hrew2] at henv
        exact le_trans henv (mul_le_mul_of_nonneg_left hexp (by positivity))
      exact le_trans (mul_le_mul_of_nonneg_right hfac hchi_nn) (partII_13_20_A_hi hT_ge10 hT_le1)

end ScalarMasterCubicG
end
