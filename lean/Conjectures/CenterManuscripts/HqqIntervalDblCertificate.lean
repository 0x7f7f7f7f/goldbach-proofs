import Mathlib

private theorem a13comp {p q p' q' : ℚ}
    (h : (p : ℝ) + q * Real.sqrt 13 = p' + q' * Real.sqrt 13) :
    p = p' ∧ q = q' := by
  have hsirr : Irrational (Real.sqrt 13) := by
    have h13 := Nat.Prime.irrational_sqrt (p := 13) (by norm_num)
    norm_num at h13 ⊢
  by_cases hq : q = q'
  · subst hq
    constructor
    · have h2 : (p : ℝ) = p' := by linarith
      exact_mod_cast h2
    · rfl
  · exfalso
    apply hsirr
    refine ⟨(p' - p) / (q - q'), ?_⟩
    have hqq : (q : ℝ) - q' ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hq
    push_cast
    field_simp
    linarith

private theorem a13mul (p q p' q' : ℚ) :
    ((p : ℝ) + q * Real.sqrt 13) * ((p' : ℝ) + q' * Real.sqrt 13) =
      ((p * p' + 13 * q * q' : ℚ) : ℝ) + (p * q' + q * p' : ℚ) * Real.sqrt 13 := by
  have hs : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination (q : ℝ) * q' * hs

private theorem a13eq {p q p' q' : ℚ} :
    ((p : ℝ) + q * Real.sqrt 13 = p' + q' * Real.sqrt 13) ↔ p = p' ∧ q = q' :=
  ⟨a13comp, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem a13cong {p q p' q' : ℚ} (hp : p = p') (hq : q = q') :
    (p : ℝ) + q * Real.sqrt 13 = p' + q' * Real.sqrt 13 := by
  rw [hp, hq]

private def a13D (k l : ℚ) : ℚ := k ^ 2 - 13 * l ^ 2

private def a13R0 (i j k l : ℚ) : ℚ :=
  (3 * i ^ 2 + 39 * j ^ 2 - 7 / 2) * k - 13 * (6 * i * j - 1 / 2) * l

private def a13R1 (i j k l : ℚ) : ℚ :=
  (6 * i * j - 1 / 2) * k - (3 * i ^ 2 + 39 * j ^ 2 - 7 / 2) * l

private def a13X0 (i j k l : ℚ) : ℚ :=
  a13R0 i j k l ^ 2 + 13 * a13R1 i j k l ^ 2

private def a13X1 (i j k l : ℚ) : ℚ :=
  2 * a13R0 i j k l * a13R1 i j k l

private theorem a13dbl_iff (a b c e i j k l : ℚ) :
    (((k : ℝ) + l * Real.sqrt 13 ≠ 0 ∧
      ((k : ℝ) + l * Real.sqrt 13) ^ 2 =
        ((i : ℝ) + j * Real.sqrt 13) ^ 3 -
          ((1 + Real.sqrt 13) / 2) ^ 2 * ((i : ℝ) + j * Real.sqrt 13) ∧
      ((3 * ((i : ℝ) + j * Real.sqrt 13) ^ 2 - ((1 + Real.sqrt 13) / 2) ^ 2) /
          (2 * ((k : ℝ) + l * Real.sqrt 13))) ^ 2 -
        2 * ((i : ℝ) + j * Real.sqrt 13) = a + b * Real.sqrt 13 ∧
      (3 * ((i : ℝ) + j * Real.sqrt 13) ^ 2 - ((1 + Real.sqrt 13) / 2) ^ 2) /
          (2 * ((k : ℝ) + l * Real.sqrt 13)) *
        (((i : ℝ) + j * Real.sqrt 13) -
          (((3 * ((i : ℝ) + j * Real.sqrt 13) ^ 2 - ((1 + Real.sqrt 13) / 2) ^ 2) /
              (2 * ((k : ℝ) + l * Real.sqrt 13))) ^ 2 -
            2 * ((i : ℝ) + j * Real.sqrt 13))) -
        ((k : ℝ) + l * Real.sqrt 13) = c + e * Real.sqrt 13) ↔
    (¬ (k = 0 ∧ l = 0) ∧
      k ^ 2 + 13 * l ^ 2 = i ^ 3 + 39 * i * j ^ 2 - 7 / 2 * i - 13 / 2 * j ∧
      2 * k * l = 3 * i ^ 2 * j - 1 / 2 * i + 13 * j ^ 3 - 7 / 2 * j ∧
      a13X0 i j k l = (a + 2 * i) * (4 * a13D k l ^ 2) ∧
      a13X1 i j k l = (b + 2 * j) * (4 * a13D k l ^ 2) ∧
      a13R0 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          13 * a13R1 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l) =
        (c + k) * (8 * a13D k l ^ 3) ∧
      a13R1 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          a13R0 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l) =
        (e + l) * (8 * a13D k l ^ 3))) := by
  set s : ℝ := Real.sqrt 13 with hs
  set x : ℝ := i + j * s with hx
  set y : ℝ := k + l * s with hydef
  set d : ℝ := (1 + s) / 2 with hddef
  set r : ℝ := (3 * x ^ 2 - d ^ 2) / (2 * y) with hrdef
  set X : ℝ := r ^ 2 - 2 * x with hXdef
  have hx2 : x ^ 2 = ((i ^ 2 + 13 * j ^ 2 : ℚ) : ℝ) + (2 * i * j : ℚ) * s := by
    rw [pow_two]
    refine (a13mul i j i j).trans (a13cong (by ring) (by ring))
  have hy2 : y ^ 2 = ((k ^ 2 + 13 * l ^ 2 : ℚ) : ℝ) + (2 * k * l : ℚ) * s := by
    rw [pow_two]
    refine (a13mul k l k l).trans (a13cong (by ring) (by ring))
  have hd2 : d ^ 2 = ((7 / 2 : ℚ) : ℝ) + (1 / 2 : ℚ) * s := by
    have hd : d = ((1 / 2 : ℚ) : ℝ) + (1 / 2 : ℚ) * s := by
      rw [hddef]
      push_cast
      ring
    rw [pow_two, hd]
    refine (a13mul (1 / 2) (1 / 2) (1 / 2) (1 / 2)).trans
      (a13cong (by norm_num) (by norm_num))
  have hx3 : x ^ 3 = ((i ^ 3 + 39 * i * j ^ 2 : ℚ) : ℝ) +
      (3 * i ^ 2 * j + 13 * j ^ 3 : ℚ) * s := by
    rw [pow_succ, hx2]
    refine (a13mul (i ^ 2 + 13 * j ^ 2) (2 * i * j) i j).trans
      (a13cong (by ring) (by ring))
  have hd2x : d ^ 2 * x = ((7 / 2 * i + 13 / 2 * j : ℚ) : ℝ) +
      (1 / 2 * i + 7 / 2 * j : ℚ) * s := by
    rw [hd2]
    refine (a13mul (7 / 2) (1 / 2) i j).trans (a13cong (by ring) (by ring))
  have hy_iff : y ≠ 0 ↔ ¬ (k = 0 ∧ l = 0) := by
    constructor
    · intro hy hkl
      apply hy
      rw [hydef, hkl.1, hkl.2]
      simp
    · intro hkl hy
      apply hkl
      have h0 : (k : ℝ) + l * s = ((0 : ℚ) : ℝ) + (0 : ℚ) * s := by
        rw [← hydef, hy]
        simp
      obtain ⟨h1, h2⟩ := a13comp h0
      exact ⟨h1, h2⟩
  have hD : ¬ (k = 0 ∧ l = 0) → a13D k l ≠ 0 := by
    intro hkl hD0
    have hy : y ≠ 0 := hy_iff.mpr hkl
    have hprod : y * ((k : ℝ) + (-l : ℚ) * s) = 0 := by
      rw [hydef]
      refine (a13mul k l k (-l)).trans ?_
      have e1 : k * k + 13 * l * (-l) = 0 := by
        have : a13D k l = k * k + 13 * l * (-l) := by
          rw [a13D]
          ring
        rw [← this, hD0]
      rw [a13cong (p' := 0) (q' := 0) e1 (by ring)]
      simp
    have hconj : (k : ℝ) + (-l : ℚ) * s = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h hy
      · exact h
    have h0 : (k : ℝ) + (-l : ℚ) * s = ((0 : ℚ) : ℝ) + (0 : ℚ) * s := by
      rw [hconj]
      simp
    obtain ⟨h1, h2⟩ := a13comp h0
    exact hkl ⟨h1, by linarith⟩
  have hcurve_iff : (y ^ 2 = x ^ 3 - d ^ 2 * x) ↔
      (k ^ 2 + 13 * l ^ 2 = i ^ 3 + 39 * i * j ^ 2 - 7 / 2 * i - 13 / 2 * j ∧
        2 * k * l = 3 * i ^ 2 * j - 1 / 2 * i + 13 * j ^ 3 - 7 / 2 * j) := by
    rw [hy2, hx3, hd2x]
    have hsub : (((i ^ 3 + 39 * i * j ^ 2 : ℚ) : ℝ) +
        (3 * i ^ 2 * j + 13 * j ^ 3 : ℚ) * s) -
        (((7 / 2 * i + 13 / 2 * j : ℚ) : ℝ) + (1 / 2 * i + 7 / 2 * j : ℚ) * s) =
        ((i ^ 3 + 39 * i * j ^ 2 - (7 / 2 * i + 13 / 2 * j) : ℚ) : ℝ) +
          (3 * i ^ 2 * j + 13 * j ^ 3 - (1 / 2 * i + 7 / 2 * j) : ℚ) * s := by
      push_cast
      ring
    rw [hsub, a13eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hN : 3 * x ^ 2 - d ^ 2 =
      ((3 * i ^ 2 + 39 * j ^ 2 - 7 / 2 : ℚ) : ℝ) + (6 * i * j - 1 / 2 : ℚ) * s := by
    rw [hx2, hd2]
    push_cast
    ring
  have hr_eq : y ≠ 0 → r =
      ((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
        (a13R1 i j k l / (2 * a13D k l) : ℚ) * s := by
    intro hy
    have hkl : ¬ (k = 0 ∧ l = 0) := hy_iff.mp hy
    have hD0 : a13D k l ≠ 0 := hD hkl
    apply mul_left_cancel₀ (a := 2 * y) (mul_ne_zero two_ne_zero hy)
    have hleft : (2 * y) * r = 3 * x ^ 2 - d ^ 2 := by
      rw [hrdef]
      field_simp
    rw [hleft]
    · have hmul : (2 * y) * (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
          (a13R1 i j k l / (2 * a13D k l) : ℚ) * s) =
          ((3 * i ^ 2 + 39 * j ^ 2 - 7 / 2 : ℚ) : ℝ) +
            (6 * i * j - 1 / 2 : ℚ) * s := by
        have step1 : y * (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
            (a13R1 i j k l / (2 * a13D k l) : ℚ) * s) =
            ((k * (a13R0 i j k l / (2 * a13D k l)) +
              13 * l * (a13R1 i j k l / (2 * a13D k l)) : ℚ) : ℝ) +
              (k * (a13R1 i j k l / (2 * a13D k l)) +
                l * (a13R0 i j k l / (2 * a13D k l)) : ℚ) * s := by
          rw [hydef]
          exact a13mul k l _ _
        have e1 : 2 * (k * (a13R0 i j k l / (2 * a13D k l)) +
            13 * l * (a13R1 i j k l / (2 * a13D k l))) =
            3 * i ^ 2 + 39 * j ^ 2 - 7 / 2 := by
          rw [a13R0, a13R1]
          field_simp [hD0]
          rw [a13D]
          ring
        have e2 : 2 * (k * (a13R1 i j k l / (2 * a13D k l)) +
            l * (a13R0 i j k l / (2 * a13D k l))) =
            6 * i * j - 1 / 2 := by
          rw [a13R0, a13R1]
          field_simp [hD0]
          rw [a13D]
          ring
        calc (2 * y) * (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
              (a13R1 i j k l / (2 * a13D k l) : ℚ) * s)
            = 2 * (y * (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
              (a13R1 i j k l / (2 * a13D k l) : ℚ) * s)) := by ring
          _ = ((2 * (k * (a13R0 i j k l / (2 * a13D k l)) +
              13 * l * (a13R1 i j k l / (2 * a13D k l))) : ℚ) : ℝ) +
              (2 * (k * (a13R1 i j k l / (2 * a13D k l)) +
                l * (a13R0 i j k l / (2 * a13D k l))) : ℚ) * s := by
              rw [step1]
              push_cast
              ring
          _ = ((3 * i ^ 2 + 39 * j ^ 2 - 7 / 2 : ℚ) : ℝ) +
              (6 * i * j - 1 / 2 : ℚ) * s := a13cong e1 e2
      rw [hmul, ← hN]
  have hX_eq : y ≠ 0 → X =
      ((a13X0 i j k l / (4 * a13D k l ^ 2) - 2 * i : ℚ) : ℝ) +
        (a13X1 i j k l / (4 * a13D k l ^ 2) - 2 * j : ℚ) * s := by
    intro hy
    have hkl : ¬ (k = 0 ∧ l = 0) := hy_iff.mp hy
    have hD0 : a13D k l ≠ 0 := hD hkl
    have hprod : (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
          (a13R1 i j k l / (2 * a13D k l) : ℚ) * s) *
        (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
          (a13R1 i j k l / (2 * a13D k l) : ℚ) * s) =
        ((a13X0 i j k l / (4 * a13D k l ^ 2) : ℚ) : ℝ) +
          (a13X1 i j k l / (4 * a13D k l ^ 2) : ℚ) * s :=
      (a13mul _ _ _ _).trans (a13cong
        (by rw [a13X0]; field_simp [hD0]; ring)
        (by rw [a13X1]; field_simp [hD0]; ring))
    rw [hXdef, hr_eq hy, pow_two, hprod, hx]
    push_cast
    ring
  have hX_iff : y ≠ 0 → (X = a + b * s ↔
      a13X0 i j k l = (a + 2 * i) * (4 * a13D k l ^ 2) ∧
        a13X1 i j k l = (b + 2 * j) * (4 * a13D k l ^ 2)) := by
    intro hy
    have hkl : ¬ (k = 0 ∧ l = 0) := hy_iff.mp hy
    have hD0 : a13D k l ≠ 0 := hD hkl
    rw [hX_eq hy, a13eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    · have : a13X0 i j k l / (4 * a13D k l ^ 2) = a + 2 * i := by linarith
      rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD0))] at this
      linarith [this]
    · have : a13X1 i j k l / (4 * a13D k l ^ 2) = b + 2 * j := by linarith
      rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD0))] at this
      linarith [this]
    · have : a13X0 i j k l / (4 * a13D k l ^ 2) = a + 2 * i := by
        rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD0))]
        linarith [h1]
      linarith
    · have : a13X1 i j k l / (4 * a13D k l ^ 2) = b + 2 * j := by
        rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD0))]
        linarith [h2]
      linarith
  have hthird_eq : y ≠ 0 → r * (x - X) - y =
      (((a13R0 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          13 * a13R1 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) - k : ℚ) : ℝ) +
        (((a13R1 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          a13R0 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) - l : ℚ)) * s := by
    intro hy
    have hkl : ¬ (k = 0 ∧ l = 0) := hy_iff.mp hy
    have hD0 : a13D k l ≠ 0 := hD hkl
    have hxX : x - X =
        ((3 * i - a13X0 i j k l / (4 * a13D k l ^ 2) : ℚ) : ℝ) +
          (3 * j - a13X1 i j k l / (4 * a13D k l ^ 2) : ℚ) * s := by
      rw [hX_eq hy, hx]
      push_cast
      ring
    have hprod : (((a13R0 i j k l / (2 * a13D k l) : ℚ) : ℝ) +
          (a13R1 i j k l / (2 * a13D k l) : ℚ) * s) *
        (((3 * i - a13X0 i j k l / (4 * a13D k l ^ 2) : ℚ) : ℝ) +
          (3 * j - a13X1 i j k l / (4 * a13D k l ^ 2) : ℚ) * s) =
        (((a13R0 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          13 * a13R1 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) : ℚ) : ℝ) +
        (((a13R1 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          a13R0 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) : ℚ)) * s :=
      (a13mul _ _ _ _).trans (a13cong
        (by field_simp [hD0]; ring)
        (by field_simp [hD0]; ring))
    rw [hr_eq hy, hxX, hprod, hydef]
    push_cast
    ring
  have hthird_iff : y ≠ 0 → (r * (x - X) - y = c + e * s ↔
      a13R0 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          13 * a13R1 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l) =
        (c + k) * (8 * a13D k l ^ 3) ∧
      a13R1 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          a13R0 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l) =
        (e + l) * (8 * a13D k l ^ 3)) := by
    intro hy
    have hkl : ¬ (k = 0 ∧ l = 0) := hy_iff.mp hy
    have hD0 : a13D k l ≠ 0 := hD hkl
    rw [hthird_eq hy, a13eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    · have hdiv : (a13R0 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          13 * a13R1 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) = c + k := by linarith
      rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0))] at hdiv
      linarith [hdiv]
    · have hdiv : (a13R1 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          a13R0 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) = e + l := by linarith
      rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0))] at hdiv
      linarith [hdiv]
    · have hdiv : (a13R0 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          13 * a13R1 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) = c + k := by
        rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0))]
        linarith [h1]
      linarith
    · have hdiv : (a13R1 i j k l * (12 * i * a13D k l ^ 2 - a13X0 i j k l) +
          a13R0 i j k l * (12 * j * a13D k l ^ 2 - a13X1 i j k l)) /
          (8 * a13D k l ^ 3) = e + l := by
        rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0))]
        linarith [h2]
      linarith
  constructor
  · rintro ⟨hy, hcurve, hXeq, hthirdEq⟩
    refine ⟨hy_iff.mp hy, (hcurve_iff.mp hcurve).1, (hcurve_iff.mp hcurve).2,
      ((hX_iff hy).mp hXeq).1, ((hX_iff hy).mp hXeq).2,
      ((hthird_iff hy).mp hthirdEq).1, ((hthird_iff hy).mp hthirdEq).2⟩
  · rintro ⟨hkl, h1, h2, h3, h4, h5, h6⟩
    have hy : y ≠ 0 := hy_iff.mpr hkl
    exact ⟨hy, hcurve_iff.mpr ⟨h1, h2⟩, (hX_iff hy).mpr ⟨h3, h4⟩,
      (hthird_iff hy).mpr ⟨h5, h6⟩⟩

theorem Conjectures.CenterManuscripts.HqqIntervalDblCertificate : (let d : ℝ := (1 + Real.sqrt 13) / 2; let D : ℚ → ℚ → ℚ := fun k l => k ^ 2 - 13 * l ^ 2; let R0 : ℚ → ℚ → ℚ → ℚ → ℚ := fun i j k l => (3 * i ^ 2 + 39 * j ^ 2 - 7 / 2) * k - 13 * (6 * i * j - 1 / 2) * l; let R1 : ℚ → ℚ → ℚ → ℚ → ℚ := fun i j k l => (6 * i * j - 1 / 2) * k - (3 * i ^ 2 + 39 * j ^ 2 - 7 / 2) * l; let X0 : ℚ → ℚ → ℚ → ℚ → ℚ := fun i j k l => R0 i j k l ^ 2 + 13 * R1 i j k l ^ 2; let X1 : ℚ → ℚ → ℚ → ℚ → ℚ := fun i j k l => 2 * R0 i j k l * R1 i j k l; ∀ a b c e : ℚ, (∃ i j k l : ℚ, let x : ℝ := i + j * Real.sqrt 13; let y : ℝ := k + l * Real.sqrt 13; let r := (3 * x ^ 2 - d ^ 2) / (2 * y); let X := r ^ 2 - 2 * x; y ≠ 0 ∧ y ^ 2 = x ^ 3 - d ^ 2 * x ∧ X = (a : ℝ) + b * Real.sqrt 13 ∧ r * (x - X) - y = (c : ℝ) + e * Real.sqrt 13) ↔ ∃ i j k l : ℚ, ¬ (k = 0 ∧ l = 0) ∧ k ^ 2 + 13 * l ^ 2 = i ^ 3 + 39 * i * j ^ 2 - 7 / 2 * i - 13 / 2 * j ∧ 2 * k * l = 3 * i ^ 2 * j - 1 / 2 * i + 13 * j ^ 3 - 7 / 2 * j ∧ X0 i j k l = (a + 2 * i) * (4 * D k l ^ 2) ∧ X1 i j k l = (b + 2 * j) * (4 * D k l ^ 2) ∧ R0 i j k l * (12 * i * D k l ^ 2 - X0 i j k l) + 13 * R1 i j k l * (12 * j * D k l ^ 2 - X1 i j k l) = (c + k) * (8 * D k l ^ 3) ∧ R1 i j k l * (12 * i * D k l ^ 2 - X0 i j k l) + R0 i j k l * (12 * j * D k l ^ 2 - X1 i j k l) = (e + l) * (8 * D k l ^ 3)) := by
  intro d D R0 R1 X0 X1 a b c e
  constructor
  · rintro ⟨i, j, k, l, h⟩
    exact ⟨i, j, k, l, (a13dbl_iff a b c e i j k l).mp h⟩
  · rintro ⟨i, j, k, l, h⟩
    exact ⟨i, j, k, l, (a13dbl_iff a b c e i j k l).mpr h⟩
