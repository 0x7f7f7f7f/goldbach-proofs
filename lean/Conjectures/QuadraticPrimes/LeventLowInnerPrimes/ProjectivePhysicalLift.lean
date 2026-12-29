import Mathlib

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 1 Module 4: Projective physical lift, non-coprime root lift exact count,
  physical window L1/L2 bounds, Farey unimodular factorization, and relative
  matrix multiplicity (R4 Eq. (5)-(7), (10), (32)-(33)).
  Zero community dependencies; uses only Mathlib.
-/

/-! ### 1. Primitive Gaussian bottom row and normalized SL2(Z) chart -/

/-- Exact determinant-norm identity: for A*E - B*C = 1, u = C^2 + E^2, r = A*C + B*E,
    we have u * (A^2 + B^2) = r^2 + 1. -/
theorem norm_det_root_identity (A B C E : ℤ) (hdet : A * E - B * C = 1) :
    (C ^ 2 + E ^ 2) * (A ^ 2 + B ^ 2) = (A * C + B * E) ^ 2 + 1 := by
  nlinarith [hdet]

/-- Exact lifted quadratic form along the progression n = r + k * u. -/
theorem lifted_quadratic_identity (A B C E k : ℤ) (hdet : A * E - B * C = 1) :
    let u := C ^ 2 + E ^ 2
    let r := A * C + B * E
    (r + k * u) ^ 2 + 1 = u * ((A + k * C) ^ 2 + (B + k * E) ^ 2) := by
  dsimp only
  have h1 := norm_det_root_identity A B C E hdet
  nlinarith [h1]

/-- Existence and uniqueness of the normalized top row (A, B) for a primitive positive
    bottom row (C, E): A*E - B*C = 1 and 0 <= A*C + B*E < C^2 + E^2. -/
theorem existsUnique_normalized_top_row {C E : ℤ} (hC : 0 < C) (hE : 0 < E)
    (hcop : IsCoprime C E) :
    ∃! p : ℤ × ℤ, p.1 * E - p.2 * C = 1 ∧ 0 ≤ p.1 * C + p.2 * E ∧ p.1 * C + p.2 * E < C ^ 2 + E ^ 2 := by
  obtain ⟨x, y, hxy⟩ := hcop
  -- x * C + y * E = 1, so (y) * E - (-x) * C = 1
  let A0 : ℤ := y
  let B0 : ℤ := -x
  have hdet0 : A0 * E - B0 * C = 1 := by
    simp only [A0, B0]
    linarith
  let u : ℤ := C ^ 2 + E ^ 2
  have hu : 0 < u := by positivity
  let r0 : ℤ := A0 * C + B0 * E
  let t : ℤ := r0 / u
  let A : ℤ := A0 - t * C
  let B : ℤ := B0 - t * E
  have hdet : A * E - B * C = 1 := by
    simp only [A, B]
    linarith [hdet0]
  have hr_eq : A * C + B * E = r0 % u := by
    have hdiv := Int.emod_add_mul_ediv r0 u
    simp only [A, B, r0, u, t]
    nlinarith [hdiv]
  have hr0 : 0 ≤ A * C + B * E := by
    rw [hr_eq]
    exact Int.emod_nonneg r0 hu.ne'
  have hr1 : A * C + B * E < u := by
    rw [hr_eq]
    exact Int.emod_lt_of_pos r0 hu
  refine ⟨(A, B), ⟨hdet, hr0, hr1⟩, ?_⟩
  rintro ⟨A', B'⟩ ⟨hdet', hr0', hr1'⟩
  have hsub : (A' - A) * E = (B' - B) * C := by linarith
  have hC_dvd : C ∣ A' - A := by
    refine ⟨(A' - A) * x + (B' - B) * y, ?_⟩
    calc A' - A = (A' - A) * (x * C + y * E) := by rw [hxy, mul_one]
      _ = (A' - A) * x * C + y * ((A' - A) * E) := by ring
      _ = (A' - A) * x * C + y * ((B' - B) * C) := by rw [hsub]
      _ = C * ((A' - A) * x + (B' - B) * y) := by ring
  obtain ⟨m, hm⟩ := hC_dvd
  have hB_eq : B' - B = m * E := by
    have : m * C * E = (B' - B) * C := by
      calc m * C * E = (C * m) * E := by ring
        _ = (A' - A) * E := by rw [← hm]
        _ = (B' - B) * C := hsub
    have : (m * E - (B' - B)) * C = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | hC0
    · linarith
    · linarith
  have hdiff : (A' * C + B' * E) - (A * C + B * E) = m * u := by
    have hA' : A' = A + C * m := by linarith
    have hB' : B' = B + m * E := by linarith
    rw [hA', hB']
    simp only [u]
    ring
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have : m ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ m := by omega
      nlinarith
  subst hm0
  ext <;> dsimp <;> linarith

/-! ### 2. Projective line P^1(F_p), SL2(Z) action, and exact non-coprime root lift -/

/-- Projective line over ZMod p: `some y` represents `[y : 1]`, `none` represents `[1 : 0]`. -/
abbrev ProjLine (p : ℕ) := Option (ZMod p)

/-- Projective action of an integer 2x2 matrix (a, b; c, d) on P^1(F_p). -/
def sl2ActP (p : ℕ) (a b c d : ℤ) (y : ProjLine p) : ProjLine p :=
  match y with
  | none =>
    if (c : ZMod p) = 0 then none else some ((a : ZMod p) * (c : ZMod p)⁻¹)
  | some t =>
    let den : ZMod p := (c : ZMod p) * t + (d : ZMod p)
    if den = 0 then none else some (((a : ZMod p) * t + (b : ZMod p)) * den⁻¹)

/-- Identity matrix acts trivially on P^1(F_p). -/
theorem sl2ActP_one (p : ℕ) [Fact p.Prime] (y : ProjLine p) :
    sl2ActP p 1 0 0 1 y = y := by
  cases y with
  | none => simp [sl2ActP]
  | some t => simp [sl2ActP]

/-- Multiplicativity of the projective action of SL2(Z) on P^1(F_p). -/
theorem sl2ActP_mul (p : ℕ) [Fact p.Prime] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (h1 : a₁ * d₁ - b₁ * c₁ = 1) (h2 : a₂ * d₂ - b₂ * c₂ = 1) (y : ProjLine p) :
    sl2ActP p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) y =
      sl2ActP p a₁ b₁ c₁ d₁ (sl2ActP p a₂ b₂ c₂ d₂ y) := by
  have h1m : (a₁ : ZMod p) * (d₁ : ZMod p) - (b₁ : ZMod p) * (c₁ : ZMod p) = 1 := by
    have h := congrArg (Int.cast (R := ZMod p)) h1
    simpa using h
  have h2m : (a₂ : ZMod p) * (d₂ : ZMod p) - (b₂ : ZMod p) * (c₂ : ZMod p) = 1 := by
    have h := congrArg (Int.cast (R := ZMod p)) h2
    simpa using h
  cases y with
  | none =>
    simp only [sl2ActP, Int.cast_add, Int.cast_mul]
    by_cases hc2 : (c₂ : ZMod p) = 0
    · have ha2 : (a₂ : ZMod p) ≠ 0 := by
        intro ha
        rw [ha, hc2] at h2m
        simp at h2m
      simp only [hc2, ite_true, mul_zero, add_zero]
      by_cases hc1 : (c₁ : ZMod p) = 0
      · simp [hc1]
      · have hc1a2 : (c₁ : ZMod p) * (a₂ : ZMod p) ≠ 0 := mul_ne_zero hc1 ha2
        simp only [hc1, hc1a2, ite_false]
        congr 1
        field_simp [hc1, ha2]
    · simp only [hc2, ite_false]
      have hden_eq : (c₁ : ZMod p) * ((a₂ : ZMod p) * (c₂ : ZMod p)⁻¹) + (d₁ : ZMod p)
          = ((c₁ : ZMod p) * (a₂ : ZMod p) + (d₁ : ZMod p) * (c₂ : ZMod p)) * (c₂ : ZMod p)⁻¹ := by
        field_simp [hc2]
      have hnum_eq : (a₁ : ZMod p) * ((a₂ : ZMod p) * (c₂ : ZMod p)⁻¹) + (b₁ : ZMod p)
          = ((a₁ : ZMod p) * (a₂ : ZMod p) + (b₁ : ZMod p) * (c₂ : ZMod p)) * (c₂ : ZMod p)⁻¹ := by
        field_simp [hc2]
      rw [hden_eq, hnum_eq]
      by_cases hcomb : (c₁ : ZMod p) * (a₂ : ZMod p) + (d₁ : ZMod p) * (c₂ : ZMod p) = 0
      · simp [hcomb]
      · have hprod_ne : ((c₁ : ZMod p) * (a₂ : ZMod p) + (d₁ : ZMod p) * (c₂ : ZMod p)) * (c₂ : ZMod p)⁻¹ ≠ 0 :=
          mul_ne_zero hcomb (inv_ne_zero hc2)
        simp only [hcomb, hprod_ne, ite_false]
        congr 1
        field_simp [hc2, hcomb]
  | some t =>
    simp only [sl2ActP, Int.cast_add, Int.cast_mul]
    set u2 : ZMod p := (a₂ : ZMod p) * t + (b₂ : ZMod p)
    set v2 : ZMod p := (c₂ : ZMod p) * t + (d₂ : ZMod p)
    have hnum_id : ((a₁ : ZMod p) * (a₂ : ZMod p) + (b₁ : ZMod p) * (c₂ : ZMod p)) * t
        + ((a₁ : ZMod p) * (b₂ : ZMod p) + (b₁ : ZMod p) * (d₂ : ZMod p))
        = (a₁ : ZMod p) * u2 + (b₁ : ZMod p) * v2 := by
      simp only [u2, v2]
      ring
    have hden_id : ((c₁ : ZMod p) * (a₂ : ZMod p) + (d₁ : ZMod p) * (c₂ : ZMod p)) * t
        + ((c₁ : ZMod p) * (b₂ : ZMod p) + (d₁ : ZMod p) * (d₂ : ZMod p))
        = (c₁ : ZMod p) * u2 + (d₁ : ZMod p) * v2 := by
      simp only [u2, v2]
      ring
    rw [hnum_id, hden_id]
    by_cases hv2 : v2 = 0
    · have hu2 : u2 ≠ 0 := by
        intro hu
        have hcr : (a₂ : ZMod p) * v2 - (c₂ : ZMod p) * u2 = (a₂ : ZMod p) * (d₂ : ZMod p) - (b₂ : ZMod p) * (c₂ : ZMod p) := by
          simp only [u2, v2]
          ring
        rw [hu, hv2, h2m] at hcr
        simp at hcr
      simp only [hv2, ite_true, mul_zero, add_zero]
      by_cases hc1 : (c₁ : ZMod p) = 0
      · simp [hc1]
      · have hc1u2 : (c₁ : ZMod p) * u2 ≠ 0 := mul_ne_zero hc1 hu2
        simp only [hc1, hc1u2, ite_false]
        congr 1
        field_simp [hc1, hu2]
    · simp only [hv2, ite_false]
      have hden_eq : (c₁ : ZMod p) * (u2 * v2⁻¹) + (d₁ : ZMod p)
          = ((c₁ : ZMod p) * u2 + (d₁ : ZMod p) * v2) * v2⁻¹ := by
        field_simp [hv2]
      have hnum_eq : (a₁ : ZMod p) * (u2 * v2⁻¹) + (b₁ : ZMod p)
          = ((a₁ : ZMod p) * u2 + (b₁ : ZMod p) * v2) * v2⁻¹ := by
        field_simp [hv2]
      rw [hden_eq, hnum_eq]
      by_cases hcomb : (c₁ : ZMod p) * u2 + (d₁ : ZMod p) * v2 = 0
      · simp [hcomb]
      · have hprod_ne : ((c₁ : ZMod p) * u2 + (d₁ : ZMod p) * v2) * v2⁻¹ ≠ 0 :=
          mul_ne_zero hcomb (inv_ne_zero hv2)
        simp only [hcomb, hprod_ne, ite_false]
        congr 1
        field_simp [hv2, hcomb]

/-- Every SL2(Z) matrix acts bijectively on P^1(F_p). -/
theorem sl2ActP_bijective (p : ℕ) [Fact p.Prime] {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    Function.Bijective (sl2ActP p a b c d) := by
  have hinv_det : d * a - (-b) * (-c) = 1 := by linarith
  refine Function.bijective_iff_has_inverse.mpr ⟨sl2ActP p d (-b) (-c) a, ?_, ?_⟩
  · intro y
    have h := sl2ActP_mul p hinv_det hdet y
    have h1 : d * a + -b * c = 1 := by linarith
    have h2 : d * b + -b * d = 0 := by ring
    have h3 : -c * a + a * c = 0 := by ring
    have h4 : -c * b + a * d = 1 := by linarith
    rw [h1, h2, h3, h4, sl2ActP_one] at h
    exact h.symm
  · intro y
    have h := sl2ActP_mul p hdet hinv_det y
    have h1 : a * d + b * -c = 1 := by linarith
    have h2 : a * -b + b * a = 0 := by ring
    have h3 : c * d + d * -c = 0 := by ring
    have h4 : c * -b + d * a = 1 := by linarith
    rw [h1, h2, h3, h4, sl2ActP_one] at h
    exact h.symm

/-- Exact prime-level lift criterion (R4 Eq. (5)): valid even when p divides u = C^2 + E^2. -/
theorem prime_lift_iff_projective_root (p : ℕ) [Fact p.Prime] {A B C E k : ℤ}
    (hdet : A * E - B * C = 1) :
    ((A + k * C : ℤ) : ZMod p) ^ 2 + ((B + k * E : ℤ) : ZMod p) ^ 2 = 0 ↔
      ∃ ζ : ZMod p, ζ ^ 2 = -1 ∧ sl2ActP p A B C E (some ζ) = some (-(k : ZMod p)) := by
  have hdetm : (A : ZMod p) * (E : ZMod p) - (B : ZMod p) * (C : ZMod p) = 1 := by
    have h := congrArg (Int.cast (R := ZMod p)) hdet
    simpa using h
  set X : ZMod p := (A : ZMod p) + (k : ZMod p) * (C : ZMod p)
  set Y : ZMod p := (B : ZMod p) + (k : ZMod p) * (E : ZMod p)
  have hXY_ne : ¬ (X = 0 ∧ Y = 0) := by
    rintro ⟨hX, hY⟩
    have hcomb : X * (E : ZMod p) - Y * (C : ZMod p) = 1 := by
      simp only [X, Y]
      linear_combination hdetm
    rw [hX, hY] at hcomb
    simp at hcomb
  constructor
  · intro hsq
    have hXne : X ≠ 0 := by
      intro hX0
      have hYsq : Y ^ 2 = 0 := by
        simpa [X, Y, hX0] using hsq
      have hY0 : Y = 0 := by
        simpa [sq] using hYsq
      exact hXY_ne ⟨hX0, hY0⟩
    let ζ : ZMod p := -Y * X⁻¹
    have hζ2 : ζ ^ 2 = -1 := by
      have hsq' : X ^ 2 + Y ^ 2 = 0 := by
        simpa [X, Y, Int.cast_add, Int.cast_mul] using hsq
      have hY2 : Y ^ 2 = -(X ^ 2) := eq_neg_of_add_eq_zero_right hsq'
      simp only [ζ]
      rw [mul_pow, neg_sq, hY2]
      field_simp [hXne]
    have hlin : X * ζ + Y = 0 := by
      simp only [ζ]
      field_simp [hXne]
      ring
    have hden_ne : (C : ZMod p) * ζ + (E : ZMod p) ≠ 0 := by
      intro hden0
      have hnum0 : (A : ZMod p) * ζ + (B : ZMod p) = 0 := by
        have hrel : ((A : ZMod p) * ζ + (B : ZMod p)) + (k : ZMod p) * ((C : ZMod p) * ζ + (E : ZMod p)) = X * ζ + Y := by
          simp only [X, Y]
          ring
        rw [hden0, hlin] at hrel
        simpa using hrel
      have hcr2 : ((C : ZMod p) * ζ + (E : ZMod p)) * (A : ZMod p)
          - ((A : ZMod p) * ζ + (B : ZMod p)) * (C : ZMod p) = 1 := by
        linear_combination hdetm
      rw [hden0, hnum0] at hcr2
      simp at hcr2
    refine ⟨ζ, hζ2, ?_⟩
    simp only [sl2ActP, hden_ne, ite_false]
    congr 1
    have hrel : ((A : ZMod p) * ζ + (B : ZMod p)) = -(k : ZMod p) * ((C : ZMod p) * ζ + (E : ZMod p)) := by
      have h1 : ((A : ZMod p) * ζ + (B : ZMod p)) + (k : ZMod p) * ((C : ZMod p) * ζ + (E : ZMod p)) = X * ζ + Y := by
        simp only [X, Y]
        ring
      rw [hlin] at h1
      linear_combination h1
    rw [hrel]
    field_simp [hden_ne]
  · rintro ⟨ζ, hζ2, hact⟩
    simp only [sl2ActP] at hact
    split_ifs at hact with hden0
    have hval : ((A : ZMod p) * ζ + (B : ZMod p)) * ((C : ZMod p) * ζ + (E : ZMod p))⁻¹ = -(k : ZMod p) := by
      simpa using hact
    have hnum : (A : ZMod p) * ζ + (B : ZMod p) = -(k : ZMod p) * ((C : ZMod p) * ζ + (E : ZMod p)) := by
      calc (A : ZMod p) * ζ + (B : ZMod p)
          = (((A : ZMod p) * ζ + (B : ZMod p)) * ((C : ZMod p) * ζ + (E : ZMod p))⁻¹)
              * ((C : ZMod p) * ζ + (E : ZMod p)) := by
              rw [mul_assoc, inv_mul_cancel₀ hden0, mul_one]
        _ = -(k : ZMod p) * ((C : ZMod p) * ζ + (E : ZMod p)) := by rw [hval]
    have hlin : X * ζ + Y = 0 := by
      simp only [X, Y]
      linear_combination hnum
    have hY : Y = -(X * ζ) := eq_neg_of_add_eq_zero_right hlin
    have hsq : X ^ 2 + Y ^ 2 = 0 := by
      rw [hY, neg_sq, mul_pow, hζ2]
      ring
    simpa [X, Y, Int.cast_add, Int.cast_mul] using hsq

/-! ### 3. Physical window F_q(y): zero mean, L1 bound, and L2 bound (R4 Eq. (6)-(7)) -/

/-- Centered physical window on affine residues modulo q. -/
def physWindow (q : ℕ) (H : ℝ) (f : ℤ → ℝ) (S : Finset ℤ) (y : ZMod q) : ℝ :=
  H * ((∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k) - (1 / (q : ℝ)) * ∑ k ∈ S, f k)

/-- Exact zero-mean property of physWindow modulo q > 0. -/
theorem sum_physWindow_eq_zero {q : ℕ} [NeZero q] (H : ℝ) (f : ℤ → ℝ) (S : Finset ℤ) :
    ∑ y : ZMod q, physWindow q H f S y = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [physWindow, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hfiber : (∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k) = ∑ k ∈ S, f k := by
    have hbij : (∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k)
        = ∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => -(k : ZMod q) = y), f k := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter]
      refine and_congr_right (fun _ => ?_)
      constructor <;> intro hk
      · rw [hk, neg_neg]
      · rw [← hk, neg_neg]
    rw [hbij]
    simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
      (g := fun k : ℤ => -(k : ZMod q)) (f := f) (fun _ _ => Finset.mem_univ _))
  rw [hfiber]
  field_simp [hq]
  ring

/-- L1 bound on physWindow (R4 Eq. (7a)). -/
theorem sum_abs_physWindow_le {q : ℕ} [NeZero q] {H : ℝ} (hH : 0 ≤ H) (f : ℤ → ℝ) (S : Finset ℤ) :
    ∑ y : ZMod q, |physWindow q H f S y| ≤ 2 * H * ∑ k ∈ S, |f k| := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hstep : ∀ y : ZMod q,
      |physWindow q H f S y| ≤
        H * ((∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|) + (1 / (q : ℝ)) * ∑ k ∈ S, |f k|) := by
    intro y
    unfold physWindow
    rw [abs_mul, abs_of_nonneg hH]
    apply mul_le_mul_of_nonneg_left _ hH
    calc |(∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k) - (1 / (q : ℝ)) * ∑ k ∈ S, f k|
        ≤ |∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k| + |(1 / (q : ℝ)) * ∑ k ∈ S, f k| := abs_sub _ _
      _ ≤ (∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|) + (1 / (q : ℝ)) * ∑ k ∈ S, |f k| := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  calc ∑ y : ZMod q, |physWindow q H f S y|
      ≤ ∑ y : ZMod q, H * ((∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|)
          + (1 / (q : ℝ)) * ∑ k ∈ S, |f k|) := Finset.sum_le_sum (fun y _ => hstep y)
    _ = H * ((∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|)
          + (q : ℝ) * ((1 / (q : ℝ)) * ∑ k ∈ S, |f k|)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul]
    _ = 2 * H * ∑ k ∈ S, |f k| := by
        have hfiber : (∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|) = ∑ k ∈ S, |f k| := by
          have hbij : (∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|)
              = ∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => -(k : ZMod q) = y), |f k| := by
            apply Finset.sum_congr rfl
            intro y _
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext k
            simp only [Finset.mem_filter]; exact and_congr_right (fun _ => ⟨fun hk => by rw [hk, neg_neg], fun hk => by rw [← hk, neg_neg]⟩)
          rw [hbij]
          simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
            (g := fun k : ℤ => -(k : ZMod q)) (f := fun k => |f k|) (fun _ _ => Finset.mem_univ _))
        rw [hfiber]
        field_simp [hq.ne']
        ring

/-- L2 bound on physWindow (R4 Eq. (7b)): variance drop plus per-residue multiplicity cap. -/
theorem sum_sq_physWindow_le {q : ℕ} [NeZero q] {H Mf : ℝ} {Bhit : ℕ}
    (hH : 0 ≤ H) (hMf : 0 ≤ Mf) (f : ℤ → ℝ) (S : Finset ℤ)
    (hbound : ∀ k ∈ S, |f k| ≤ Mf)
    (hhit : ∀ y : ZMod q, (S.filter (fun k : ℤ => (k : ZMod q) = -y)).card ≤ Bhit) :
    ∑ y : ZMod q, (physWindow q H f S y) ^ 2 ≤ H ^ 2 * (Bhit : ℝ) * Mf * ∑ k ∈ S, |f k| := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let a : ZMod q → ℝ := fun y => ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), f k
  let μ : ℝ := (1 / (q : ℝ)) * ∑ k ∈ S, f k
  have hsum_a : ∑ y : ZMod q, a y = (q : ℝ) * μ := by
    have hfiber : (∑ y : ZMod q, a y) = ∑ k ∈ S, f k := by
      have hbij : (∑ y : ZMod q, a y)
          = ∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => -(k : ZMod q) = y), f k := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext k
        simp only [Finset.mem_filter]; exact and_congr_right (fun _ => ⟨fun hk => by rw [hk, neg_neg], fun hk => by rw [← hk, neg_neg]⟩)
      rw [hbij]
      simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
        (g := fun k : ℤ => -(k : ZMod q)) (f := f) (fun _ _ => Finset.mem_univ _))
    rw [hfiber]
    simp only [μ]
    field_simp [hq.ne']
  have hvar : ∑ y : ZMod q, (a y - μ) ^ 2 ≤ ∑ y : ZMod q, (a y) ^ 2 := by
    have hexp : ∑ y : ZMod q, (a y - μ) ^ 2
        = (∑ y : ZMod q, (a y) ^ 2) - 2 * μ * (∑ y : ZMod q, a y) + (q : ℝ) * μ ^ 2 := by
      have h1 : ∀ y : ZMod q, (a y - μ) ^ 2 = (a y) ^ 2 - 2 * μ * a y + μ ^ 2 := fun y => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hexp, hsum_a]
    have hnn : 0 ≤ (q : ℝ) * μ ^ 2 := by positivity
    linarith
  have ha_bound : ∀ y : ZMod q, (a y) ^ 2 ≤ (Bhit : ℝ) * Mf * ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k| := by
    intro y
    have h1 : |a y| ≤ ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k| ≤ (Bhit : ℝ) * Mf := by
      calc ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|
          ≤ ∑ _k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), Mf :=
            Finset.sum_le_sum (fun k hk => hbound k (Finset.mem_filter.mp hk).1)
        _ = ((S.filter (fun k : ℤ => (k : ZMod q) = -y)).card : ℝ) * Mf := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Bhit : ℝ) * Mf := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hhit y)) hMf
    have h3 : 0 ≤ ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc (a y) ^ 2 = |a y| * |a y| := by rw [← sq, sq_abs]
      _ ≤ ((Bhit : ℝ) * Mf) * (∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|) := by
          exact mul_le_mul (h1.trans h2) h1 (abs_nonneg _) (by positivity)
  have hfiber_abs : (∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|) = ∑ k ∈ S, |f k| := by
    have hbij : (∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k|)
        = ∑ y : ZMod q, ∑ k ∈ S.filter (fun k : ℤ => -(k : ZMod q) = y), |f k| := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter]
      refine and_congr_right (fun _ => ?_)
      constructor <;> intro hk
      · rw [hk, neg_neg]
      · rw [← hk, neg_neg]
    rw [hbij]
    simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod q)))
      (g := fun k : ℤ => -(k : ZMod q)) (f := fun k => |f k|) (fun _ _ => Finset.mem_univ _))
  calc ∑ y : ZMod q, (physWindow q H f S y) ^ 2
      = H ^ 2 * ∑ y : ZMod q, (a y - μ) ^ 2 := by
        simp only [physWindow, a, μ, mul_pow, ← Finset.mul_sum]
    _ ≤ H ^ 2 * ∑ y : ZMod q, (a y) ^ 2 := mul_le_mul_of_nonneg_left hvar (sq_nonneg H)
    _ ≤ H ^ 2 * ∑ y : ZMod q, (Bhit : ℝ) * Mf * ∑ k ∈ S.filter (fun k : ℤ => (k : ZMod q) = -y), |f k| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => ha_bound y)) (sq_nonneg H)
    _ = H ^ 2 * (Bhit : ℝ) * Mf * ∑ k ∈ S, |f k| := by
        rw [← Finset.mul_sum, hfiber_abs]
        ring

/-! ### 4. Relative matrix bounds and Farey reduced-fraction spacing (R4 Eq. (32)-(33)) -/

/-- Exact relative matrix entry bound (R4 Eq. (32)): for two normalized matrices with
    0 < v_1 <= l_1, 0 <= v_2 < l_2, v_1 l_2 - v_2 l_1 = 1, the product delta * delta'^{-1}
    has bottom-left entry c = l_1 l'_2 - l_2 l'_1, and c = 0 forces delta = delta'. -/
theorem relative_matrix_c_eq_zero_imp_eq
    {v₁ v₂ l₁ l₂ v₁' v₂' l₁' l₂' : ℤ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₁' : 0 < l₁') (hl₂' : 0 < l₂')
    (hd : v₁ * l₂ - v₂ * l₁ = 1) (hd' : v₁' * l₂' - v₂' * l₁' = 1)
    (hv₁ : 0 < v₁) (hv₁_le : v₁ ≤ l₁) (hv₂ : 0 ≤ v₂) (hv₂_lt : v₂ < l₂)
    (hv₁' : 0 < v₁') (hv₁'_le : v₁' ≤ l₁') (hv₂' : 0 ≤ v₂') (hv₂'_lt : v₂' < l₂')
    (hc0 : l₁ * l₂' - l₂ * l₁' = 0) :
    v₁ = v₁' ∧ v₂ = v₂' ∧ l₁ = l₁' ∧ l₂ = l₂' := by
  have hcop : IsCoprime l₁ l₂ := ⟨-v₂, v₁, by linarith⟩
  have hcop' : IsCoprime l₁' l₂' := ⟨-v₂', v₁', by linarith⟩
  have hmul : l₁ * l₂' = l₂ * l₁' := by linarith
  have hl1_dvd : l₁ ∣ l₁' := ⟨-v₂ * l₁' + v₁ * l₂', by nlinarith [hd, hmul]⟩
  have hl1'_dvd : l₁' ∣ l₁ := ⟨-v₂' * l₁ + v₁' * l₂, by nlinarith [hd', hmul]⟩
  have hl1_eq : l₁ = l₁' := Int.dvd_antisymm hl₁.le hl₁'.le hl1_dvd hl1'_dvd
  have hl2_eq : l₂ = l₂' := by nlinarith
  subst hl1_eq
  subst hl2_eq
  have hdiff : (v₁ - v₁') * l₂ = (v₂ - v₂') * l₁ := by linarith
  have hdv : l₁ ∣ v₁ - v₁' := ⟨-v₂ * (v₁ - v₁') + v₁ * (v₂ - v₂'), by nlinarith [hd, hdiff]⟩
  obtain ⟨k, hk⟩ := hdv
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  subst hk0
  have hv1_eq : v₁ = v₁' := by linarith
  have hv2_eq : v₂ = v₂' := by nlinarith
  exact ⟨hv1_eq, hv2_eq, rfl, rfl⟩

/-- Reduced fraction separation: two distinct fractions p1/q1 != p2/q2 with 1 <= q1, q2 <= Q
    are separated by at least 1 / Q^2. -/
theorem reduced_fraction_spacing {p₁ q₁ p₂ q₂ Q : ℤ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hQ₁ : q₁ ≤ Q) (hQ₂ : q₂ ≤ Q)
    (hne : (p₁ : ℝ) / (q₁ : ℝ) ≠ (p₂ : ℝ) / (q₂ : ℝ)) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| := by
  have hq1R : (0 : ℝ) < (q₁ : ℝ) := Int.cast_pos.mpr hq₁
  have hq2R : (0 : ℝ) < (q₂ : ℝ) := Int.cast_pos.mpr hq₂
  have hQR : (0 : ℝ) < (Q : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le hq₁ hQ₁)
  have hdiff_ne : p₁ * q₂ - p₂ * q₁ ≠ 0 := by
    intro h0
    apply hne
    have h0R : (p₁ : ℝ) * (q₂ : ℝ) = (p₂ : ℝ) * (q₁ : ℝ) := by
      have : ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at this
      linarith
    rw [div_eq_div_iff hq1R.ne' hq2R.ne']
    exact h0R
  have habs_int : (1 : ℝ) ≤ |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |p₁ * q₂ - p₂ * q₁| := Int.one_le_abs hdiff_ne
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|p₁ * q₂ - p₂ * q₁| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa [Int.cast_abs] using h2
  have hnum : |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)|
      = |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have hsub : (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)
        = ((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      push_cast
      field_simp [hq1R.ne', hq2R.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hq1R hq2R)]
  rw [hnum]
  have hden_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ₁
    have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ₂
    nlinarith
  calc (1 : ℝ) / (Q : ℝ) ^ 2
      ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hq1R hq2R) hden_le
    _ ≤ |((p₁ * q₂ - p₂ * q₁ : ℤ) : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right habs_int (mul_pos hq1R hq2R).le

/-- Cardinality of a finite set of well-separated real points in an interval [a, a + W]. -/
theorem card_separated_in_interval {S : Finset ℝ} {a W δ : ℝ}
    (hW : 0 ≤ W) (hδ : 0 < δ)
    (hmem : ∀ x ∈ S, a ≤ x ∧ x ≤ a + W)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ 1 + W / δ := by
  by_cases hne : S.Nonempty
  · let f : ℝ → ℕ := fun x => ⌊(x - a) / δ⌋₊
    have hinj : Set.InjOn f (S : Set ℝ) := by
      intro x hx y hy hxy
      by_contra hneq
      have h1 : 0 ≤ (x - a) / δ := div_nonneg (by linarith [(hmem x hx).1]) hδ.le
      have h2 : 0 ≤ (y - a) / δ := div_nonneg (by linarith [(hmem y hy).1]) hδ.le
      have hdist : 1 ≤ |(x - a) / δ - (y - a) / δ| := by
        have heq : (x - a) / δ - (y - a) / δ = (x - y) / δ := by ring
        rw [heq, abs_div, abs_of_pos hδ, one_le_div hδ]
        exact hsep x hx y hy hneq
      have hfx : (f x : ℝ) ≤ (x - a) / δ ∧ (x - a) / δ < (f x : ℝ) + 1 :=
        ⟨Nat.floor_le h1, Nat.lt_floor_add_one _⟩
      have hfy : (f y : ℝ) ≤ (y - a) / δ ∧ (y - a) / δ < (f y : ℝ) + 1 :=
        ⟨Nat.floor_le h2, Nat.lt_floor_add_one _⟩
      rw [hxy] at hfx
      have hlt : |(x - a) / δ - (y - a) / δ| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
    have hsub : S.image f ⊆ Finset.range (⌊W / δ⌋₊ + 1) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      rw [Finset.mem_range]
      have hle : (x - a) / δ ≤ W / δ :=
        div_le_div_of_nonneg_right (by linarith [(hmem x hx).2]) hδ.le
      have hfl : f x ≤ ⌊W / δ⌋₊ := Nat.floor_mono hle
      omega
    have hcard : S.card ≤ ⌊W / δ⌋₊ + 1 := by
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (⌊W / δ⌋₊ + 1)).card := Finset.card_le_card hsub
        _ = ⌊W / δ⌋₊ + 1 := Finset.card_range _
    have hfl_le : (⌊W / δ⌋₊ : ℝ) ≤ W / δ := Nat.floor_le (div_nonneg hW hδ.le)
    have hcardR : (S.card : ℝ) ≤ (⌊W / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ W / δ := div_nonneg hW hδ.le
    linarith

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
