import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVGrid

open Finset

/-!
# Uniform two-coordinate strip count

The normalized coordinates are r / Q in [x,y) and (κ r - s) / ρ in [a,b).
The congruence classes v and σ are arbitrary integers modulo two.
-/

namespace UVStrip

/-- A quantitative rational separation condition, with reciprocal constant C. -/
def Bad (κ C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℤ, 1 ≤ C * n * |(n : ℝ) * κ - m|

variable {κ C T Q ρ B x y a b : ℝ} {d q : ℕ} {p : ℤ}

/-- A single reduced fraction for the whole progression. Dirichlet at floor T
gives a denominator at most T, and separation bounds it from below. -/
theorem approximate (hκ : Bad κ C) (hC : 0 < C) (hT : 1 ≤ T) (hd : 0 < d) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ Int.gcd p q = 1 ∧
      |(d : ℝ) * κ - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2 ∧
      (q : ℝ) ≤ T ∧ T ≤ C * d * q := by
  have hT0 : 0 < T := by linarith
  obtain ⟨z, hz, hzT⟩ := Real.exists_rat_abs_sub_le_and_den_le ((d : ℝ) * κ) (Nat.floor_pos.mpr hT)
  have hq : 0 < z.den := z.den_pos
  have hqT : (z.den : ℝ) ≤ T :=
    (Nat.cast_le.mpr hzT).trans (Nat.floor_le hT0.le)
  have h : |(d : ℝ) * κ - (z.num : ℝ) / z.den| ≤ 1 / (T * z.den) := by
    rw [← Rat.cast_def]
    exact hz.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one T).le (by positivity)))
  refine ⟨z.den, z.num, hq, ?_, ?_, hqT, ?_⟩
  · rw [Int.gcd_def, Int.natAbs_natCast]
    exact z.reduced.gcd_eq_one
  · rw [sq]
    exact h.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hqT (by positivity)))
  · have e : |(↑(d * z.den) : ℝ) * κ - z.num| * T ≤ 1 := by
      have eq : (↑(d * z.den) : ℝ) * κ - z.num =
          ((d : ℝ) * κ - (z.num : ℝ) / z.den) * z.den := by
        push_cast
        field_simp
      rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < z.den)]
      linarith only [(le_div_iff₀ (by positivity : 0 < T * z.den)).mp h]
    have sep := hκ (d * z.den) (by positivity) z.num
    have l := mul_le_mul_of_nonneg_right sep hT0.le
    have r := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C * (↑(d * z.den) : ℝ))
    push_cast at l r
    linarith only [l, r]

def rValue (d : ℕ) (v j : ℤ) : ℤ := d * (v + 2 * j)

def sValue (σ m : ℤ) : ℤ := σ + 2 * m

noncomputable def boundary (d : ℕ) (v : ℤ) (Q x : ℝ) : ℝ := (Q * x / d - v) / 2

noncomputable def shift (d : ℕ) (v σ : ℤ) (κ : ℝ) : ℝ := (d * κ * v - σ) / 2

/-- Integer parameters before applying the affine progression maps. -/
noncomputable def coords (d : ℕ) (v σ : ℤ) (κ Q ρ x y a b : ℝ) : Finset (Σ _ : ℤ, ℤ) :=
  (Ico ⌈boundary d v Q x⌉ ⌈boundary d v Q y⌉).sigma fun j =>
    UVGrid.lifts (shift d v σ κ + j * ((d : ℝ) * κ)) (ρ * a / 2) (ρ * b / 2)

def point (d : ℕ) (v σ : ℤ) (w : Σ _ : ℤ, ℤ) : ℤ × ℤ :=
  (rValue d v w.1, sValue σ w.2)

/-- Actual pairs (r,s), with no multiple counting of different lifts. -/
noncomputable def strip (d : ℕ) (v σ : ℤ) (κ Q ρ x y a b : ℝ) : Finset (ℤ × ℤ) :=
  (coords d v σ κ Q ρ x y a b).image (point d v σ)

noncomputable def count (d : ℕ) (v σ : ℤ) (κ Q ρ x y a b : ℝ) : ℝ :=
  (strip d v σ κ Q ρ x y a b).card

variable {v σ j m r s : ℤ}

theorem boundary_le (hd : 0 < d) :
    boundary d v Q x ≤ (j : ℝ) ↔ Q * x ≤ (rValue d v j : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [boundary, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), sub_le_iff_le_add,
    div_le_iff₀ hd', rValue]
  push_cast
  ring_nf

theorem mem_coords (hd : 0 < d) :
    (⟨j,m⟩ : Σ _ : ℤ, ℤ) ∈ coords d v σ κ Q ρ x y a b ↔
      (Q * x ≤ (rValue d v j : ℝ) ∧ (rValue d v j : ℝ) < Q * y) ∧
      (ρ * a ≤ κ * rValue d v j - sValue σ m ∧ κ * rValue d v j - sValue σ m < ρ * b) := by
  have lt : (j : ℝ) < boundary d v Q y ↔ (rValue d v j : ℝ) < Q * y :=
    lt_iff_lt_of_le_iff_le (boundary_le hd)
  have e : shift d v σ κ + j * ((d : ℝ) * κ) - m =
      (κ * rValue d v j - sValue σ m) / 2 := by
    unfold shift rValue sValue
    push_cast
    ring
  simp only [coords, mem_sigma, mem_Ico, Int.ceil_le, Int.lt_ceil, UVGrid.mem_lifts,
    boundary_le hd, lt, e, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]

/-- For odd d, the parametrization runs over exactly the required residue classes. -/
theorem mem_strip (hod : Odd d) :
    (r,s) ∈ strip d v σ κ Q ρ x y a b ↔
      (d : ℤ) ∣ r ∧ r ≡ v [ZMOD 2] ∧ s ≡ σ [ZMOD 2] ∧
      (Q * x ≤ (r : ℝ) ∧ (r : ℝ) < Q * y) ∧
      (ρ * a ≤ κ * r - s ∧ κ * r - s < ρ * b) := by
  have hd : 0 < d := by obtain ⟨k,hk⟩ := hod; omega
  have odd : (d : ℤ) ≡ 1 [ZMOD 2] := by
    obtain ⟨k,hk⟩ := hod
    rw [Int.ModEq]
    omega
  have par (w : ℤ) : (d : ℤ) * w ≡ w [ZMOD 2] := by simpa using odd.mul_right w
  constructor
  · intro h
    obtain ⟨⟨i,n⟩, hi, e⟩ := mem_image.mp h
    change (rValue d v i, sValue σ n) = (r,s) at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨⟨v + 2*i, rfl⟩, (par _).trans ?_, ?_, (mem_coords hd).mp hi⟩
    · rw [Int.ModEq]
      omega
    · rw [Int.ModEq, sValue]
      omega
  · rintro ⟨⟨w, rfl⟩, hr, hs, h⟩
    obtain ⟨i, rfl⟩ := Int.modEq_iff_add_fac.mp (((par w).symm.trans hr).symm)
    obtain ⟨n, rfl⟩ := Int.modEq_iff_add_fac.mp hs.symm
    exact mem_image.mpr ⟨⟨i,n⟩, (mem_coords hd).mpr h, rfl⟩

theorem mem_strip_normalized (hod : Odd d) (hQ : 0 < Q) (hρ : 0 < ρ) :
    (r,s) ∈ strip d v σ κ Q ρ x y a b ↔
      (d : ℤ) ∣ r ∧ r ≡ v [ZMOD 2] ∧ s ≡ σ [ZMOD 2] ∧
      (r : ℝ) / Q ∈ Set.Ico x y ∧ (κ * r - s) / ρ ∈ Set.Ico a b := by
  rw [mem_strip hod, Set.mem_Ico, Set.mem_Ico, le_div_iff₀ hQ, div_lt_iff₀ hQ,
    le_div_iff₀ hρ, div_lt_iff₀ hρ, mul_comm x Q, mul_comm y Q, mul_comm a ρ, mul_comm b ρ]

theorem count_eq (hd : 0 < d) (v σ : ℤ) (κ Q ρ x y a b : ℝ) :
    count d v σ κ Q ρ x y a b =
      ∑ i ∈ Ico ⌈boundary d v Q x⌉ ⌈boundary d v Q y⌉,
        ((UVGrid.lifts (shift d v σ κ + i * ((d : ℝ) * κ)) (ρ * a / 2) (ρ * b / 2)).card : ℝ) := by
  have inj : Set.InjOn (point d v σ) (coords d v σ κ Q ρ x y a b) := by
    rintro ⟨i,m⟩ _ ⟨j,n⟩ _ e
    simp only [point, rValue, sValue, Prod.mk.injEq] at e
    have h := mul_left_cancel₀ (by omega : (d : ℤ) ≠ 0) e.1
    have ij : i = j := by omega
    have mn : m = n := by omega
    subst i m
    rfl
  rw [count, strip, card_image_of_injOn inj, coords, card_sigma, Nat.cast_sum]

theorem boundary_diff (d : ℕ) (v : ℤ) (Q x y : ℝ) :
    boundary d v Q y - boundary d v Q x = Q * (y - x) / (2 * d) := by
  unfold boundary
  ring

theorem rounded_length (d : ℕ) (v : ℤ) (Q x y : ℝ) :
    |(⌈boundary d v Q y⌉ : ℝ) - ⌈boundary d v Q x⌉ - Q * (y - x) / (2 * d)| ≤ 1 := by
  rw [← boundary_diff d v Q x y, abs_le]
  constructor <;> linarith [Int.le_ceil (boundary d v Q y), Int.le_ceil (boundary d v Q x),
    Int.ceil_lt_add_one (boundary d v Q x), Int.ceil_lt_add_one (boundary d v Q y)]

private theorem adjust {N L J W D : ℝ} (hD : 1 ≤ D) (hW : 0 ≤ W)
    (hL : |L - J| ≤ 1) (hN : |N - L * W| ≤ 3 * (L / D + 1) + D * W) :
    |N - J * W| ≤ 6 + 3 * (J / D) + (D + 1) * W := by
  have hD0 : 0 < D := by linarith
  rw [abs_le] at hL hN ⊢
  have u : L / D ≤ J / D + 1 := by
    apply (div_le_iff₀ hD0).mpr
    rw [add_mul, div_mul_cancel₀ _ hD0.ne']
    linarith
  constructor
  · linarith only [u, hN.1, mul_le_mul_of_nonneg_right hL.1 hW]
  · linarith only [u, hN.2, mul_le_mul_of_nonneg_right hL.2 hW]

/-- The estimate for any supplied reduced approximant of the step dκ. -/
theorem with_fraction (hd : 0 < d) (hq : 0 < q) (hp : Int.gcd p q = 1)
    (hα : |(d : ℝ) * κ - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (hQ : 0 ≤ Q) (hρ : 0 ≤ ρ) (hxy : x ≤ y) (hab : a ≤ b) (v σ : ℤ) :
    |count d v σ κ Q ρ x y a b - Q * ρ / (4 * d) * (y - x) * (b - a)| ≤
      6 + 3 * (Q * (y - x) / (2 * d) / q) + ((q : ℝ) + 1) * (ρ * (b - a) / 2) := by
  have hj : boundary d v Q x ≤ boundary d v Q y := by
    apply sub_nonneg.mp
    rw [boundary_diff]
    exact div_nonneg (mul_nonneg hQ (sub_nonneg.mpr hxy)) (by positivity)
  have hw : ρ * a / 2 ≤ ρ * b / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hρ) (by norm_num)
  have e := UVGrid.segment_Ico hq hp hα (shift d v σ κ) hw (Int.ceil_le_ceil hj)
  have g := adjust (by exact_mod_cast hq : (1 : ℝ) ≤ q) (sub_nonneg.mpr hw)
    (rounded_length d v Q x y) e
  rw [← count_eq hd, show ρ * b / 2 - ρ * a / 2 = ρ * (b - a) / 2 by ring,
    show Q * (y - x) / (2 * d) * (ρ * (b - a) / 2) =
      Q * ρ / (4 * d) * (y - x) * (b - a) by ring] at g
  exact g

/-- A free scale T. The error is independent of d and of both residue classes. -/
theorem uniform (hκ : Bad κ C) (hC : 0 < C) (hT : 1 ≤ T) (hd : 0 < d)
    (hQ : 0 ≤ Q) (hρ : 0 ≤ ρ) (hxy : x ≤ y) (hx : y - x ≤ B)
    (hab : a ≤ b) (ha : b - a ≤ 2 * B) (v σ : ℤ) :
    |count d v σ κ Q ρ x y a b - Q * ρ / (4 * d) * (y - x) * (b - a)| ≤
      6 + 3 * (C * B * Q / (2 * T)) + 2 * T * (ρ * B) := by
  obtain ⟨q, p, hq, hp, hα, hqT, hTq⟩ := approximate hκ hC hT hd
  have hB : 0 ≤ B := (sub_nonneg.mpr hxy).trans hx
  have hT0 : 0 < T := by linarith
  have first : Q * (y - x) / (2 * d) / q ≤ C * B * Q / (2 * T) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ Q * B * (2 * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hQ) (by positivity)
      _ ≤ Q * B * (2 * (C * d * q)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hTq]) (by positivity)
      _ = _ := by ring
  have last : ((q : ℝ) + 1) * (ρ * (b - a) / 2) ≤ 2 * T * (ρ * B) := by
    apply mul_le_mul (by linarith only [hT, hqT]) _ _ (by positivity)
    · linarith only [mul_le_mul_of_nonneg_left ha hρ]
    · exact div_nonneg (mul_nonneg hρ (sub_nonneg.mpr hab)) (by norm_num)
  exact (with_fraction hd hq hp hα hQ hρ hxy hab v σ).trans
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left first (by norm_num : (0 : ℝ) ≤ 3)) _) last)

variable {M : ℝ}

/-- At ρ = Q/M the choice T = √M balances the two parts of the error. -/
theorem uniform_sqrt (hκ : Bad κ C) (hC : 0 < C) (hM : 1 ≤ M) (hd : 0 < d)
    (hQ : 0 ≤ Q) (hxy : x ≤ y) (hx : y - x ≤ B)
    (hab : a ≤ b) (ha : b - a ≤ 2 * B) (v σ : ℤ) :
    |count d v σ κ Q (Q / M) x y a b - Q * (Q / M) / (4 * d) * (y - x) * (b - a)| ≤
      6 + (3 * C / 2 + 2) * B * (Q / Real.sqrt M) := by
  have hM0 : 0 < M := by linarith
  have hT : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  refine (uniform hκ hC hT hd hQ (div_nonneg hQ hM0.le) hxy hx hab ha v σ).trans_eq ?_
  have t : 0 < Real.sqrt M := by positivity
  field_simp
  rw [Real.sq_sqrt hM0.le]
  ring

private theorem norm_lower (n : ℕ) (hn : 0 < n) (m : ℤ) :
    1 ≤ |(n : ℝ)^2 - 2 * (m : ℝ)^2| := by
  have ne : (n : ℤ)^2 - 2 * m^2 ≠ 0 := by
    intro h
    have e : (n : ℝ)^2 = 2 * (m : ℝ)^2 := by exact_mod_cast sub_eq_zero.mp h
    have hm : (m : ℝ) ≠ 0 := by
      intro hm
      rw [hm] at e
      have pos : (0 : ℝ) < (n : ℝ)^2 := by positivity
      linarith
    have root := congrArg Real.sqrt e
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs] at root
    apply irrational_sqrt_two.ne_rational (n : ℤ) |m|
    rw [Int.cast_natCast, Int.cast_abs, eq_div_iff (abs_ne_zero.mpr hm)]
    exact root.symm
  exact_mod_cast Int.one_le_abs ne

/-- Rational separation for the specific slope in the moving-box problem. -/
theorem bad_kappa : Bad (1 / Real.sqrt 2) 6 := by
  intro n hn m
  let z := (n : ℝ) * (1 / Real.sqrt 2)
  change 1 ≤ 6 * n * |z - m|
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : 1 ≤ |z - m|
  · linarith only [hn1, mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n)]
  have hnz : |z| ≤ n := by
    rw [show z = (n : ℝ) / Real.sqrt 2 by dsimp [z]; ring, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (by norm_num))
  have other : |z + m| ≤ 3 * n := by
    have hm : |(m : ℝ)| ≤ |z| + |z - m| := by
      simpa only [sub_sub_cancel] using abs_sub z (z - (m : ℝ))
    linarith [abs_add_le z (m : ℝ)]
  have sq : 2 * z^2 = (n : ℝ)^2 := by
    rw [show z = (n : ℝ) / Real.sqrt 2 by dsimp [z]; ring,
      div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have norm := norm_lower n hn m
  rw [← sq, show 2 * z^2 - 2 * (m : ℝ)^2 = 2 * (z - m) * (z + m) by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at norm
  linarith only [norm, mul_le_mul_of_nonneg_left other (abs_nonneg (z - m))]

/-- A bound uniform even when d is larger than the natural box scale. -/
theorem kappa (hM : 1 ≤ M) (hd : 0 < d) (hQ : 0 ≤ Q)
    (hxy : x ≤ y) (hx : y - x ≤ B) (hab : a ≤ b) (ha : b - a ≤ 2 * B) (v σ : ℤ) :
    |count d v σ (1 / Real.sqrt 2) Q (Q / M) x y a b -
      Q * (Q / M) / (4 * d) * (y - x) * (b - a)| ≤ 6 + 11 * B * (Q / Real.sqrt M) := by
  have h := uniform_sqrt bad_kappa (by norm_num) hM hd hQ hxy hx hab ha v σ
  rw [show (3 : ℝ) * 6 / 2 + 2 = 11 by norm_num] at h
  exact h

theorem kappa_sqrtM (hM : 1 ≤ M) (hd : 0 < d) (hQ : 0 ≤ Q) (hQM : Q ≤ M)
    (hxy : x ≤ y) (hx : y - x ≤ B) (hab : a ≤ b) (ha : b - a ≤ 2 * B) (v σ : ℤ) :
    |count d v σ (1 / Real.sqrt 2) Q (Q / M) x y a b -
      Q * (Q / M) / (4 * d) * (y - x) * (b - a)| ≤ (6 + 11 * B) * Real.sqrt M := by
  have hB : 0 ≤ B := (sub_nonneg.mpr hxy).trans hx
  have hM0 : 0 < M := by linarith
  have h : Q / Real.sqrt M ≤ Real.sqrt M := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt M), Real.mul_self_sqrt hM0.le]
    exact hQM
  refine (kappa hM hd hQ hxy hx hab ha v σ).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 11 * B), Real.one_le_sqrt.mpr hM]

theorem sqrtV (hQ : 0 ≤ Q) (M : ℝ) : Real.sqrt (Q * (Q / M)) = Q / Real.sqrt M := by
  rw [← mul_div_assoc, ← sq, Real.sqrt_div (sq_nonneg Q), Real.sqrt_sq hQ]

/-- The sharper scale √V of the strip estimate, V = Q² / M. -/
theorem kappa_sqrtV (hM : 1 ≤ M) (hd : 0 < d) (hQ : Real.sqrt M ≤ Q)
    (hxy : x ≤ y) (hx : y - x ≤ B) (hab : a ≤ b) (ha : b - a ≤ 2 * B) (v σ : ℤ) :
    |count d v σ (1 / Real.sqrt 2) Q (Q / M) x y a b -
      Q * (Q / M) / (4 * d) * (y - x) * (b - a)| ≤ (6 + 11 * B) * Real.sqrt (Q * (Q / M)) := by
  have hM0 : 0 < M := by linarith
  have hQ0 := (Real.sqrt_nonneg M).trans hQ
  have h : 1 ≤ Q / Real.sqrt M := by
    rwa [le_div_iff₀ (by positivity : 0 < Real.sqrt M), one_mul]
  rw [sqrtV hQ0]
  refine (kappa hM hd hQ0 hxy hx hab ha v σ).trans ?_
  linarith only [h]

/-! The independent q-coordinate uses one progression of step 4d. -/

variable {u t : ℤ} {l h : ℝ}

def qValue (d : ℕ) (u j : ℤ) : ℤ := d * ((d : ℤ) * u + 4 * j)

noncomputable def qBoundary (d : ℕ) (u : ℤ) (Q l : ℝ) : ℝ := (Q * l / d - d * u) / 4

noncomputable def qSet (d : ℕ) (u : ℤ) (Q l h : ℝ) : Finset ℤ :=
  (Ico ⌈qBoundary d u Q l⌉ ⌈qBoundary d u Q h⌉).image (qValue d u)

private theorem qBoundary_le (hd : 0 < d) :
    qBoundary d u Q l ≤ (j : ℝ) ↔ Q * l ≤ (qValue d u j : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [qBoundary, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), sub_le_iff_le_add,
    div_le_iff₀ hd', qValue]
  push_cast
  ring_nf

private theorem mod_four (hod : Odd d) (z : ℤ) :
    (d : ℤ) * ((d : ℤ) * z) ≡ z [ZMOD 4] := by
  have e : (d : ℤ) * d ≡ 1 [ZMOD 4] := by
    obtain ⟨w, hw⟩ := hod
    have c : (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 3 := by omega
    rw [Int.ModEq, Int.mul_emod]
    rcases c with c | c <;> rw [c] <;> decide
  simpa only [mul_assoc, one_mul] using e.mul_right z

theorem mem_qSet (hod : Odd d) (hQ : 0 < Q) :
    t ∈ qSet d u Q l h ↔ (d : ℤ) ∣ t ∧ t ≡ u [ZMOD 4] ∧ (t : ℝ) / Q ∈ Set.Ico l h := by
  have hd : 0 < d := by obtain ⟨k,hk⟩ := hod; omega
  have e (i : ℤ) :
      i ∈ Ico ⌈qBoundary d u Q l⌉ ⌈qBoundary d u Q h⌉ ↔ (qValue d u i : ℝ) / Q ∈ Set.Ico l h := by
    have lt : (i : ℝ) < qBoundary d u Q h ↔ (qValue d u i : ℝ) < Q * h :=
      lt_iff_lt_of_le_iff_le (qBoundary_le hd)
    rw [mem_Ico, Int.ceil_le, Int.lt_ceil, qBoundary_le hd, lt, Set.mem_Ico, le_div_iff₀ hQ,
      div_lt_iff₀ hQ, mul_comm l Q, mul_comm h Q]
  constructor
  · intro ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    have m : (d : ℤ) * u + 4 * i ≡ d * u [ZMOD 4] := by rw [Int.ModEq]; omega
    exact ⟨⟨(d : ℤ) * u + 4*i, rfl⟩, (m.mul_left d).trans (mod_four hod u), (e i).mp hi⟩
  · rintro ⟨⟨w, rfl⟩, ht, hz⟩
    have c := (mod_four hod w).symm.trans (ht.mul_left d)
    obtain ⟨i,rfl⟩ := Int.modEq_iff_add_fac.mp c.symm
    exact mem_image.mpr ⟨i, (e i).mpr hz, rfl⟩

theorem qSet_bound (hd : 0 < d) (hQ : 0 ≤ Q) (hl : l ≤ h) (u : ℤ) :
    |((qSet d u Q l h).card : ℝ) - Q * (h - l) / (4 * d)| ≤ 1 := by
  have inj : Function.Injective (qValue d u) := by
    intro i j e
    have k := mul_left_cancel₀ (by omega : (d : ℤ) ≠ 0) (show
        (d : ℤ) * ((d : ℤ) * u + 4*i) = (d : ℤ) * ((d : ℤ) * u + 4*j) from e)
    omega
  have eq : qBoundary d u Q h - qBoundary d u Q l = Q * (h - l) / (4 * d) := by
    unfold qBoundary
    ring
  have le : qBoundary d u Q l ≤ qBoundary d u Q h := by
    apply sub_nonneg.mp
    rw [eq]
    exact div_nonneg (mul_nonneg hQ (sub_nonneg.mpr hl)) (by positivity)
  rw [qSet, card_image_of_injective _ inj, ← eq, abs_le]
  constructor
  · linarith only [UVGrid.grid_lower (qBoundary d u Q l) (qBoundary d u Q h)]
  · linarith only [UVGrid.grid_upper le]

/-- The triple count is the cardinality of this set of actual integer triples. -/
noncomputable def box (d : ℕ) (u v σ : ℤ) (κ Q ρ l h x y a b : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  qSet d u Q l h ×ˢ strip d v σ κ Q ρ x y a b

theorem mem_box (hod : Odd d) (hQ : 0 < Q) (hρ : 0 < ρ) :
    (t,r,s) ∈ box d u v σ κ Q ρ l h x y a b ↔
      ((d : ℤ) ∣ t ∧ t ≡ u [ZMOD 4] ∧ (t : ℝ) / Q ∈ Set.Ico l h) ∧
      ((d : ℤ) ∣ r ∧ r ≡ v [ZMOD 2] ∧ s ≡ σ [ZMOD 2] ∧
        (r : ℝ) / Q ∈ Set.Ico x y ∧ (κ * r - s) / ρ ∈ Set.Ico a b) := by
  rw [box, mem_product]
  exact and_congr (mem_qSet hod hQ) (mem_strip_normalized hod hQ hρ)

theorem box_pos (hod : Odd d) (hQ : 0 < Q) (hρ : 0 < ρ) (hl : 0 < l) (hx : 0 < x)
    (e : (t,r,s) ∈ box d u v σ κ Q ρ l h x y a b) : 1 ≤ t ∧ 1 ≤ r := by
  obtain ⟨⟨_, _, ht, _⟩, _, _, _, ⟨hr, _⟩, _⟩ := (mem_box hod hQ hρ).mp e
  have ht0 := (lt_div_iff₀ hQ).mp (hl.trans_le ht)
  have hr0 := (lt_div_iff₀ hQ).mp (hx.trans_le hr)
  have tp : (0 : ℝ) < t := by simpa only [zero_mul] using ht0
  have rp : (0 : ℝ) < r := by simpa only [zero_mul] using hr0
  exact ⟨Int.cast_pos.mp tp, Int.cast_pos.mp rp⟩

private theorem combine {A R P W K S : ℝ}
    (hB : 1 ≤ B) (hK : 0 ≤ K) (hS : 0 ≤ S) (hwide : 1 ≤ B * K)
    (hA : 0 ≤ A) (hP : P ≤ B * K) (hW : 0 ≤ W) (hw : W ≤ B^2 * K * S)
    (e : |A - P| ≤ 1) (f : |R - W| ≤ (6 + 11 * B) * S) :
    |A * R - P * W| ≤ 35 * B^2 * K * S := by
  have hB0 : 0 ≤ B := by linarith
  have h1 : |A * (R - W)| ≤ (2 * B * K) * (17 * B * S) := by
    rw [abs_mul, abs_of_nonneg hA]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · linarith only [(abs_le.mp e).2, hP, hwide]
    · exact f.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) hS)
  have h2 : |(A - P) * W| ≤ B^2 * K * S := by
    rw [abs_mul, abs_of_nonneg hW]
    exact (mul_le_of_le_one_left hW e).trans hw
  rw [show A * R - P * W = A * (R - W) + (A - P) * W by ring]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- Explicit version of the uniform box estimate. All three normalized
windows are half open. Use positive lower endpoints l and x for q,r ≥ 1. -/
theorem box_bound (hM : 1 ≤ M) (hQ : Real.sqrt M ≤ Q) (hQM : Q ≤ M)
    (hB : 1 ≤ B) (hod : Odd d) (hdQ : (d : ℝ) ≤ B * Q)
    (hl : l ≤ h) (hlB : h - l ≤ B) (hxy : x ≤ y) (hx : y - x ≤ B)
    (hab : a ≤ b) (ha : b - a ≤ 2 * B) (u v σ : ℤ) :
    |((box d u v σ (1 / Real.sqrt 2) Q (Q / M) l h x y a b).card : ℝ) -
      Q * (Q * (Q / M)) / (16 * (d : ℝ)^2) * ((h - l) * (y - x) * (b - a))| ≤
      35 * B^2 * (Q / d) * Real.sqrt (Q * (Q / M)) := by
  have hM0 : 0 < M := by linarith
  have hQ0 : 0 < Q := (Real.sqrt_pos.mpr hM0).trans_le hQ
  have hd : 0 < d := by obtain ⟨k,hk⟩ := hod; omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB0 : 0 ≤ B := by linarith
  let K := Q / d
  let S := Real.sqrt (Q * (Q / M))
  have hK : 0 ≤ K := by unfold K; positivity
  have hw : 1 ≤ B * K := by
    unfold K
    rwa [← mul_div_assoc, le_div_iff₀ hd0, one_mul]
  have S1 : 1 ≤ S := by
    unfold S
    rwa [sqrtV hQ0.le, le_div_iff₀ (Real.sqrt_pos.mpr hM0), one_mul]
  have hr : Q / M ≤ S := (div_le_one_of_le₀ hQM hM0.le).trans S1
  have hP : Q * (h - l) / (4 * d) ≤ B * K := by
    rw [show Q * (h - l) / (4 * d) = (h - l) * K / 4 by unfold K; ring]
    linarith only [mul_le_mul_of_nonneg_right hlB hK, mul_nonneg hB0 hK]
  have h1 := sub_nonneg.mpr hxy
  have h2 := sub_nonneg.mpr hab
  have hW : 0 ≤ Q * (Q / M) / (4 * d) * (y - x) * (b - a) := by positivity
  have hW' : Q * (Q / M) / (4 * d) * (y - x) * (b - a) ≤ B^2 * K * S := by
    have e : Q * (Q / M) / (4 * d) = K * (Q / M) / 4 := by unfold K; ring
    rw [e]
    calc
      _ ≤ K * S / 4 * B * (2 * B) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ B^2 * K * S from
                      mul_nonneg (mul_nonneg (sq_nonneg B) hK) (zero_le_one.trans S1)]
  have bound := combine hB hK (zero_le_one.trans S1) hw
    (Nat.cast_nonneg (qSet d u Q l h).card) hP hW hW' (qSet_bound hd hQ0.le hl u)
    (kappa_sqrtV hM hd hQ hxy hx hab ha v σ)
  rw [box, card_product, Nat.cast_mul]
  rw [show Q * (Q * (Q / M)) / (16 * (d : ℝ)^2) * ((h - l) * (y - x) * (b - a)) =
      Q * (h - l) / (4 * d) * (Q * (Q / M) / (4 * d) * (y - x) * (b - a)) by ring]
  exact bound


end UVStrip
