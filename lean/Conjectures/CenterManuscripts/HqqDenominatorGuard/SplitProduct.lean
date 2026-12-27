import Mathlib

section
/-! Local comparison for a truncated quadratic Euler product. Compare the
square of each factor at 1 + 2δ with its value at 1 + δ. For primes larger
than exp(1/δ) the quotient is at most one, without summing a prime tail. -/

namespace HqqTwin.RowProof.Euler
noncomputable section

open DirichletCharacter ZMod
open scoped Classical

/-- The character of discriminant -4p. At the excluded primes the local
comparison below only needs that the character is quadratic. -/
theorem character {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5) :
    ∃ χ : DirichletCharacter ℂ (4 * p), χ ≠ 1 ∧ χ.IsQuadratic ∧
      ∀ l : ℕ, l.Prime → 2 * p < l → ¬ IsSquare (-(p : ZMod l)) →
        χ l = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let χ₁ : DirichletCharacter ℂ 4 := χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ₂ : DirichletCharacter ℂ p :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have d₁ : 4 ∣ 4 * p := dvd_mul_right ..
  have d₂ : p ∣ 4 * p := dvd_mul_left ..
  let χ := changeLevel d₁ χ₁ * changeLevel d₂ χ₂
  have value (a : ℤ) (ha : IsCoprime a (↑(4 * p) : ℤ)) :
      χ a = (χ₄ a : ℂ) * (legendreSym p a : ℂ) := by
    unfold χ
    rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' χ₁ d₁ ha,
      changeLevel_eq_cast_of_dvd' χ₂ d₂ ha]
    rfl
  have hp4 : p % 4 = 1 := by omega
  refine ⟨χ, ?_, ?_, ?_⟩
  · have h := value (-1) ⟨-1, 0, by ring⟩
    rw [legendreSym.at_neg_one (by omega), χ₄_nat_one_mod_four hp4,
      show χ₄ ((-1 : ℤ) : ZMod 4) = -1 by decide] at h
    intro he
    rw [he, MulChar.one_apply (by simp)] at h
    norm_num at h
  · have h₁ : χ₁ ^ 2 = 1 := (isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one
    have h₂ : χ₂ ^ 2 = 1 := ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one
    apply MulChar.isQuadratic_iff_sq_eq_one.mpr
    unfold χ
    rw [mul_pow, ← map_pow, ← map_pow, h₁, h₂, map_one, map_one, one_mul]
  · intro l hprime hlp hns
    let _ : Fact l.Prime := ⟨hprime⟩
    have hl2 : l ≠ 2 := by omega
    have co : Nat.Coprime l (4 * p) := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨(show Nat.Coprime l 2 from
        (Nat.coprime_primes hprime Nat.prime_two).mpr hl2).pow_right 2,
        (Nat.coprime_primes hprime hp).mpr (by omega)⟩
    have hv := value l co.isCoprime
    have hs : legendreSym l (-(p : ℤ)) = -1 := by
      apply (legendreSym.eq_neg_one_iff l).mpr
      simpa only [Int.cast_neg, Int.cast_natCast] using hns
    rw [legendreSym.at_neg hl2, legendreSym.quadratic_reciprocity_one_mod_four hp4 hl2] at hs
    rw [Int.cast_natCast, Int.cast_natCast] at hv
    rw [hv, ← Int.cast_mul, hs, Int.cast_neg, Int.cast_one]

variable {N : ℕ}

/-- Combined Euler factor for ζ(s)L(χ,s) in absolute value. -/
def factor (χ : DirichletCharacter ℂ N) (s : ℝ) (l : ℕ) : ℝ :=
  ‖(1 - (l : ℂ) ^ (-(s : ℂ)))⁻¹ * (1 - χ l * (l : ℂ) ^ (-(s : ℂ)))⁻¹‖

def correction (l : ℕ) : ℝ :=
  ‖(1 - (l : ℂ) ^ (-(2 : ℂ)))⁻¹‖

def weight (l : ℕ) : ℝ := 1 + 2 / ((l : ℝ) - 1)

def good (p l : ℕ) : Prop :=
  l.Prime ∧ 2 * p < l ∧ IsSquare (-(p : ZMod l))

/-- For a prime, the exponent counts one linear factor at a ramified prime,
two linear factors at a split prime, or one quadratic factor at an inert prime. -/
private theorem shape (χ : DirichletCharacter ℂ N) (s : ℝ) (l : ℕ)
    (t : ℝ) (ht : (l : ℂ) ^ (-(s : ℂ)) = (t : ℂ)) (h0 : 0 ≤ t) (h1 : t < 1) :
    (χ l = 0 → factor χ s l = (1 - t)⁻¹) ∧
    (χ l = 1 → factor χ s l = ((1 - t)⁻¹) ^ 2) ∧
    (χ l = -1 → factor χ s l = (1 - t ^ 2)⁻¹) := by
  have e : ‖(1 - (t : ℂ))⁻¹‖ = (1 - t)⁻¹ := by
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
  have e' : ‖(1 + (t : ℂ))⁻¹‖ = (1 + t)⁻¹ := by
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t)]
  unfold factor
  rw [ht, norm_mul]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, zero_mul, sub_zero, inv_one, norm_one, mul_one, e]
  · rw [h, one_mul, e, sq]
  · rw [h, neg_one_mul, sub_neg_eq_add, e, e', ← mul_inv,
      show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

private theorem cpow_shift (l : ℕ) (hl : 0 < l) (s : ℝ) :
    (l : ℂ) ^ (-((↑(1 + s : ℝ)) : ℂ)) =
      (((l : ℝ)⁻¹ * (l : ℝ) ^ (-s)) : ℝ) := by
  have h : (0 : ℝ) < l := by exact_mod_cast hl
  have he : (l : ℝ) ^ (-(1 + s)) = (l : ℝ)⁻¹ * (l : ℝ) ^ (-s) := by
    rw [show -(1 + s) = -1 + -s by ring, Real.rpow_add h, Real.rpow_neg_one]
  rw [← he, Complex.ofReal_cpow h.le, Complex.ofReal_neg, Complex.ofReal_natCast]

private theorem correction_eq (l : ℕ) (hl : 1 < (l : ℝ)) :
    correction l = (1 - ((l : ℝ)⁻¹) ^ 2)⁻¹ := by
  have he : (l : ℂ) ^ (-(2 : ℂ)) = (((l : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.cpow_neg, Complex.cpow_two, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_natCast, inv_pow]
  have hx : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have ht : 0 < 1 - ((l : ℝ)⁻¹) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ by positivity]
  unfold correction
  rw [he, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

/-- Elementary comparison for one real Euler denominator. -/
private theorem compare_inv {x r : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    let a := (1 - x * r)⁻¹
    let b := (1 - x * r ^ 2)⁻¹
    b ^ 2 ≤ a * (1 - x)⁻¹ ∧ (2 * r ≤ 1 → b ^ 2 ≤ a) := by
  have ha : 0 < 1 - x * r := by nlinarith
  have hb : 0 < 1 - x * r ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hxpos : 0 < 1 - x := by linarith
  dsimp only
  rw [inv_pow, ← mul_inv]
  constructor
  · apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    have hle : x * r ^ 2 ≤ x * r := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      nlinarith
    exact mul_le_mul (by linarith) (by nlinarith : 1 - x ≤ 1 - x * r ^ 2)
      (by linarith) hb.le |>.trans_eq (sq _).symm
  · intro h
    apply (inv_le_inv₀ (by positivity) ha).mpr
    have hle := mul_le_mul_of_nonneg_left h (mul_nonneg hx.le hr)
    nlinarith [sq_nonneg (x * r ^ 2)]

theorem weight_ge_one (l : ℕ) (hl : 1 ≤ l) : 1 ≤ weight l := by
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr h))

private theorem weight_eq (l : ℕ) (hl : 1 < (l : ℝ)) :
    ((1 - (l : ℝ)⁻¹)⁻¹) ^ 2 = correction l * weight l := by
  have hp : (0 : ℝ) < l := by linarith
  have hsub : (0 : ℝ) < l - 1 := by linarith
  have hd : 0 < 1 - (l : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hl)
  rw [correction_eq l hl, show 1 - (l : ℝ)⁻¹ ^ 2 =
    (1 - (l : ℝ)⁻¹) * (1 + (l : ℝ)⁻¹) by ring]
  unfold weight
  field_simp
  ring

private theorem tail {l y : ℕ} (hy : 1 < (y : ℝ)) (hly : y < l) :
    2 * (l : ℝ) ^ (-(Real.log y)⁻¹) ≤ 1 := by
  have hyl : (y : ℝ) < l := by exact_mod_cast hly
  have hy0 : (0 : ℝ) < y := by linarith
  have hδ : 1 ≤ Real.log l * (Real.log y)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.log_pos hy)]
    exact Real.log_le_log hy0 hyl.le
  rw [Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by linarith),
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  exact le_trans (by linarith : 2 ≤ Real.log l * (Real.log y)⁻¹ + 1) (Real.add_one_le_exp _)

private theorem compare_linear {x r B : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hB : 1 ≤ B)
    (h : 2 * r ≤ 1 ∨ ((1 - x)⁻¹) ^ 2 ≤ B) :
    let a := (1 - x * r)⁻¹
    let b := (1 - x * r ^ 2)⁻¹
    b ^ 2 ≤ a * B ∧ (b ^ 2) ^ 2 ≤ a ^ 2 * B := by
  have ha : 0 ≤ (1 - x * r)⁻¹ := inv_nonneg.mpr (by nlinarith)
  obtain ⟨hall, htail⟩ := compare_inv hx hx1 hr hr1
  dsimp only
  rcases h with h | h
  · have hb := htail h
    exact ⟨hb.trans (le_mul_of_one_le_right ha hB),
      (pow_le_pow_left₀ (sq_nonneg _) hb 2).trans (le_mul_of_one_le_right (sq_nonneg _) hB)⟩
  · have hi : 1 ≤ (1 - x)⁻¹ := by
      rw [← one_div, one_le_div (by linarith : 0 < 1 - x)]
      linarith
    have hle : (1 - x)⁻¹ ≤ B := le_trans (by nlinarith) h
    refine ⟨hall.trans (mul_le_mul_of_nonneg_left hle ha), ?_⟩
    refine (pow_le_pow_left₀ (sq_nonneg _) hall 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The primes up to 2p cost a fixed product. Among larger primes, only
split primes up to y need the extra weight. -/
theorem compare_factor {p y l : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ.IsQuadratic)
    (hinert : ∀ m : ℕ, m.Prime → 2 * p < m → ¬ IsSquare (-(p : ZMod m)) → χ m = -1)
    (hy : 1 < (y : ℝ)) (hl : l.Prime) :
    let δ := (Real.log y)⁻¹
    factor χ (1 + 2 * δ) l ^ 2 ≤ factor χ (1 + δ) l * correction l *
      ((if l ≤ 2 * p then weight l else 1) * (if good p l ∧ l ≤ y then weight l else 1)) := by
  intro δ
  let x := (l : ℝ)⁻¹
  let r := (l : ℝ) ^ (-δ)
  let extra := (if l ≤ 2 * p then weight l else 1) * (if good p l ∧ l ≤ y then weight l else 1)
  have hl1 : 1 < (l : ℝ) := by exact_mod_cast hl.one_lt
  have hl0 : 0 < (l : ℝ) := by linarith
  have hx : 0 < x := inv_pos.mpr hl0
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hl1
  have hr : 0 ≤ r := Real.rpow_nonneg hl0.le _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1.le
    (neg_nonpos.mpr (inv_nonneg.mpr (Real.log_pos hy).le))
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have e₂ : (l : ℝ) ^ (-(2 * δ)) = r ^ 2 := by
    rw [show -(2 * δ) = -δ + -δ by ring, Real.rpow_add hl0, sq]
  have s₁ := shape χ (1 + δ) l (x * r) (cpow_shift l hl.pos δ)
    (mul_nonneg hx.le hr) (by nlinarith)
  have s₂ := shape χ (1 + 2 * δ) l (x * r ^ 2)
    (by rw [cpow_shift l hl.pos, e₂]) (mul_nonneg hx.le (sq_nonneg _)) (by nlinarith)
  have hw := weight_ge_one l hl.pos
  have hex : 1 ≤ extra := by
    unfold extra
    exact one_le_mul_of_one_le_of_one_le (by split <;> first | exact hw | exact le_rfl)
      (by split <;> first | exact hw | exact le_rfl)
  have hc : 1 ≤ correction l := by
    rw [correction_eq l hl1, ← one_div, one_le_div (show 0 < 1 - x ^ 2 by nlinarith)]
    exact sub_le_self _ (sq_nonneg _)
  change _ ≤ _ * correction l * extra
  by_cases hi : χ l = -1
  · have hf : 0 ≤ factor χ (1 + δ) l := norm_nonneg _
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hf (zero_le_one.trans hc)) hex)
    rw [s₂.2.2 hi, s₁.2.2 hi, correction_eq l hl1, mul_pow, mul_pow]
    exact (compare_inv (sq_pos_of_pos hx) (by nlinarith) (sq_nonneg r) hr2).1
  have hb : 2 * r ≤ 1 ∨ ((1 - x)⁻¹) ^ 2 ≤ correction l * extra := by
    by_cases hly : l ≤ y
    · right
      unfold x
      rw [weight_eq l hl1]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc)
      unfold extra
      by_cases hsmall : l ≤ 2 * p
      · rw [ite_eq_left hsmall]
        exact le_mul_of_one_le_right (zero_le_one.trans hw) (by split <;> first | exact hw | exact le_rfl)
      · have hg : good p l := ⟨hl, lt_of_not_ge hsmall,
          Classical.byContradiction fun hn => hi (hinert l hl (lt_of_not_ge hsmall) hn)⟩
        rw [ite_eq_right hsmall, ite_eq_left (And.intro hg hly), one_mul]
    · exact Or.inl (tail hy (lt_of_not_ge hly))
  have hbound := compare_linear hx hx1 hr hr1 (one_le_mul_of_one_le_of_one_le hc hex) hb
  rw [mul_assoc]
  rcases hχ l with h | h | h
  · rw [s₂.1 h, s₁.1 h]
    exact hbound.1
  · rw [s₂.2.1 h, s₁.2.1 h]
    exact hbound.2
  · exact (hi h).elim

end
end HqqTwin.RowProof.Euler
end

section
/-! The lower bound for the split-prime product. For F = |ζ L(χ, ·)| the
local comparison gives F(1+2δ)² ≤ F(1+δ) |ζ(2)| C(p) P(p,y), where
δ = 1/log y. The simple pole at 1 then supplies the factor log y. -/

namespace HqqTwin.RowProof
noncomputable section

open Filter DirichletCharacter
open scoped Classical Topology

namespace Euler

def small (p : ℕ) : ℝ := ∏ l ∈ Finset.Icc 1 (2 * p), weight l

def splitProd (p y : ℕ) : ℝ :=
  ∏ l ∈ (Finset.Icc 1 y).filter
    (fun l => l.Prime ∧ 2 * p < l ∧ IsSquare (-(p : ZMod l))), weight l

private theorem prod_mono {s t : Finset ℕ} (h : s ⊆ t) (ht : ∀ l ∈ t, 1 ≤ l) :
    ∏ l ∈ s, weight l ≤ ∏ l ∈ t, weight l := by
  exact Finset.prod_le_prod_of_subset_of_one_le₀ h
    (fun l hl => zero_le_one.trans (weight_ge_one l (ht l (h hl))))
    (fun l hl _ => weight_ge_one l (ht l hl))

theorem small_pos (p : ℕ) : 0 < small p := by
  exact lt_of_lt_of_le zero_lt_one (Finset.one_le_prod₀ fun l hl =>
    weight_ge_one l (Finset.mem_Icc.mp hl).1)

theorem splitProd_pos (p y : ℕ) : 0 < splitProd p y := by
  exact lt_of_lt_of_le zero_lt_one (Finset.one_le_prod₀ fun l hl =>
    weight_ge_one l (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1)

variable {N : ℕ}

private theorem finite_compare {p y : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ.IsQuadratic)
    (hinert : ∀ m : ℕ, m.Prime → 2 * p < m → ¬ IsSquare (-(p : ZMod m)) → χ m = -1)
    (hy : 1 < (y : ℝ)) (n : ℕ) :
    let δ := (Real.log y)⁻¹
    (∏ l ∈ Nat.primesBelow n, factor χ (1 + 2 * δ) l) ^ 2 ≤
      (∏ l ∈ Nat.primesBelow n, factor χ (1 + δ) l) *
      (∏ l ∈ Nat.primesBelow n, correction l) * (small p * splitProd p y) := by
  intro δ
  have hsmall : (∏ l ∈ Nat.primesBelow n, if l ≤ 2 * p then weight l else 1) ≤ small p := by
    rw [← Finset.prod_filter]
    unfold small
    refine prod_mono ?_ (fun _ hl => (Finset.mem_Icc.mp hl).1)
    intro l hl
    obtain ⟨hl₁, hl₂⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesBelow.mp hl₁).2.pos, hl₂⟩
  have hsplit : (∏ l ∈ Nat.primesBelow n, if good p l ∧ l ≤ y then weight l else 1) ≤
      splitProd p y := by
    rw [← Finset.prod_filter]
    unfold splitProd
    refine prod_mono ?_ (fun _ hl => (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1)
    intro l hl
    obtain ⟨_, hg, hly⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg.1.pos, hly⟩, hg⟩
  have h := Finset.prod_le_prod₀ (s := Nat.primesBelow n) (fun _ _ => sq_nonneg _)
    (fun l hl => compare_factor χ hχ hinert hy (Nat.mem_primesBelow.mp hl).2)
  simp only [Finset.prod_pow, Finset.prod_mul_distrib] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  apply mul_le_mul hsmall hsplit _ (small_pos p).le
  rw [← Finset.prod_filter]
  exact Finset.prod_nonneg fun l hl =>
    zero_le_one.trans (weight_ge_one l (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hl).1).2.pos)

variable [NeZero N]

def F (χ : DirichletCharacter ℂ N) (s : ℝ) : ℝ :=
  ‖riemannZeta (s : ℂ) * LFunction χ s‖

private theorem tendsto_factor (χ : DirichletCharacter ℂ N) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n => ∏ l ∈ Nat.primesBelow n, factor χ s l) atTop (𝓝 (F χ s)) := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  have hL := LSeries_eulerProduct χ hsc
  rw [← LFunction_eq_LSeries χ hsc] at hL
  have h := ((riemannZeta_eulerProduct hsc).mul hL).norm
  simpa only [← Finset.prod_mul_distrib, norm_prod, factor, F] using h

private theorem tendsto_correction :
    Tendsto (fun n => ∏ l ∈ Nat.primesBelow n, correction l) atTop (𝓝 ‖riemannZeta 2‖) := by
  simpa only [norm_prod, correction] using
    (riemannZeta_eulerProduct (s := (2 : ℂ)) (by norm_num)).norm

theorem global_compare {p y : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ.IsQuadratic)
    (hinert : ∀ m : ℕ, m.Prime → 2 * p < m → ¬ IsSquare (-(p : ZMod m)) → χ m = -1)
    (hy : 1 < (y : ℝ)) :
    let δ := (Real.log y)⁻¹
    F χ (1 + 2 * δ) ^ 2 ≤ F χ (1 + δ) * ‖riemannZeta 2‖ * (small p * splitProd p y) := by
  intro δ
  have hd : 0 < δ := inv_pos.mpr (Real.log_pos hy)
  have h₁ := tendsto_factor χ (show 1 < 1 + δ by linarith)
  have h₂ := tendsto_factor χ (show 1 < 1 + 2 * δ by linarith)
  exact le_of_tendsto_of_tendsto' (h₂.pow 2)
    ((h₁.mul tendsto_correction).mul_const (small p * splitProd p y))
    (finite_compare χ hχ hinert hy)

/-- The positive real residue of the absolute value of ζ L(χ, ·) from the right. -/
theorem pole {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hpos : ∀ᶠ y in atTop, 0 < d y) :
    Tendsto (fun y => d y * F χ (1 + d y)) atTop (𝓝 ‖LFunction χ 1‖) := by
  have hs : Tendsto (fun y => ((1 + d y : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 + 0)).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add hd)
    · filter_upwards [hpos] with y hy
      change ((1 + d y : ℝ) : ℂ) ≠ 1
      exact_mod_cast (show 1 + d y ≠ 1 by linarith)
  have hL := ((differentiable_LFunction hχ).continuous.tendsto 1).comp
    (tendsto_nhds_of_tendsto_nhdsWithin hs)
  have h := ((riemannZeta_residue_one.comp hs).mul hL).norm
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hpos] with y hy
  simp only [Function.comp_apply, F, mul_assoc, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]

end Euler

open Euler

/-- S3. The product over split primes in the row grows at least as log y. -/
theorem split_product {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in Filter.atTop, c * Real.log y ≤
      ∏ l ∈ (Finset.Icc 1 y).filter
        (fun l => l.Prime ∧ 2 * p < l ∧ IsSquare (-(p : ZMod l))),
        (1 + 2 / ((l : ℝ) - 1)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨χ, hnon, hχ, hinert⟩ := character hp hl hm
  let L := ‖LFunction χ 1‖
  let Z := ‖riemannZeta 2‖
  have hL : 0 < L := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hnon)
  have hZ : 0 < Z := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hC := small_pos p
  let d : ℕ → ℝ := fun y => (Real.log y)⁻¹
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hy₁ : ∀ᶠ y : ℕ in atTop, 1 < (y : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  have hpos : ∀ᶠ y in atTop, 0 < d y :=
    hy₁.mono fun _ h => inv_pos.mpr (Real.log_pos h)
  have hd₂ : Tendsto (fun y => 2 * d y) atTop (𝓝 0) := by simpa using hd.const_mul 2
  have h₁ := (pole hnon hd hpos).eventually (gt_mem_nhds (show L < 2 * L by linarith))
  have h₂ := (pole hnon hd₂ (hpos.mono fun _ h => mul_pos (by norm_num) h)).eventually
    (lt_mem_nhds (show L / 2 < L by linarith))
  refine ⟨(L / 4) ^ 2 / (2 * L * Z * small p), by positivity, ?_⟩
  filter_upwards [hy₁, hpos, h₁, h₂] with y hy hdy hupper hlower
  change d y * F χ (1 + d y) < 2 * L at hupper
  change L / 2 < 2 * d y * F χ (1 + 2 * d y) at hlower
  change _ * Real.log y ≤ splitProd p y
  rw [← le_div_iff₀ (Real.log_pos hy), div_eq_mul_inv (splitProd p y), mul_comm (splitProd p y),
    div_le_iff₀ (by positivity : 0 < 2 * L * Z * small p)]
  calc
    (L / 4) ^ 2 ≤ (d y * F χ (1 + 2 * d y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ d y ^ 2 * (F χ (1 + d y) * Z * (small p * splitProd p y)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (global_compare χ hχ hinert hy) (sq_nonneg _)
    _ = d y * splitProd p y * (d y * F χ (1 + d y) * Z * small p) := by ring
    _ ≤ d y * splitProd p y * (2 * L * Z * small p) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hupper.le hZ.le) hC.le)
        (mul_pos hdy (splitProd_pos p y)).le


end
end HqqTwin.RowProof
end
