import Conjectures.SampleCompression.QuadraticBound.Reduction
import Mathlib.Tactic.FieldSimp

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Reduction.Iteration

noncomputable section

universe u v w

def cutoff (C : ℕ) : ℝ :=
  max ((20 * ((C : ℝ) + 1)) ^ 8) (2 * (400 : ℝ) ^ 8)

def coefficient (C₀ : ℝ) : List ℝ → ℝ
  | [] => 1 / (128 * C₀)
  | R :: rs => nextCoeff R (coefficient C₀ rs)

def weight (t R : ℝ) : ℝ := R ^ (-t)

def totalWeight (t : ℝ) (rs : List ℝ) : ℝ := (rs.map (weight t)).sum

def totalSize (C d : ℕ) (rs : List ℝ) : ℕ := (rs.map (shortSize C d)).sum

inductive Path (C₀ : ℝ) (C d : ℕ) : List ℝ → ℝ → Prop
  | start (large : 1 ≤ C₀ * logD d) : Path C₀ C d [] (C₀ * logD d)
  | step {rs R} (prev : Path C₀ C d rs R) (high : cutoff C < R) :
      Path C₀ C d (R :: rs) (nextR R)

variable {C d : ℕ} {C₀ R r t : ℝ} {rs : List ℝ}

theorem step_threshold (high : cutoff C < R) : (20 * ((C : ℝ) + 1)) ^ 8 ≤ R :=
  (le_max_left _ _).trans high.le

theorem step_bounds (high : cutoff C < R) :
    (400 : ℝ) ^ 8 ≤ nextR R ∧ nextR R ≤ 3 * R / 5 ∧ nextR R + 1 ≤ R := by
  obtain ⟨hsize, hf, _⟩ := threshold_bounds (step_threshold high)
  have h20 : 20 ≤ R := by linarith only [hsize, Nat.cast_nonneg (α := ℝ) C]
  have hbig : 2 * (400 : ℝ) ^ 8 ≤ R := (le_max_right _ _).trans high.le
  obtain ⟨lo, hi⟩ := nextR_bounds (by linarith only [h20] : 0 < R) hf
  exact ⟨by linarith only [lo, hbig], hi, by linarith only [hi, h20]⟩

theorem Path.range (path : Path C₀ C d rs R) :
    1 ≤ R ∧ R ≤ C₀ * logD d := by
  induction path with
  | start h => exact ⟨h, le_rfl⟩
  | step _ high ih =>
    obtain ⟨lo, _, hi⟩ := step_bounds high
    exact ⟨by linarith only [lo], by linarith only [hi, ih.2]⟩

theorem growth (hr : 0 < r) (shrink : r ≤ 3 * R / 5) (ht : 1 / 10 ≤ t) :
    21 * weight t R ≤ 20 * weight t r := by
  have hR : 0 < R := by linarith only [hr, shrink]
  have h₁ : (21 : ℝ) / 20 ≤ ((5 : ℝ) / 3) ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow
      (by positivity : (0 : ℝ) ≤ ((21 : ℝ) / 20) ^ 10)
      (by norm_num : ((21 : ℝ) / 20) ^ 10 ≤ 5 / 3)
      (by positivity : (0 : ℝ) ≤ ((10 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
    norm_num at h ⊢
    exact h
  have h₂ : (21 : ℝ) / 20 ≤ ((5 : ℝ) / 3) ^ t :=
    h₁.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)
  have h₃ : (21 : ℝ) / 20 * r ^ t ≤ R ^ t := by
    calc
      _ ≤ ((5 : ℝ) / 3) ^ t * r ^ t :=
        mul_le_mul_of_nonneg_right h₂ (Real.rpow_pos_of_pos hr _).le
      _ = ((5 : ℝ) / 3 * r) ^ t :=
        (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 3) hr.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith only [shrink])
        (by linarith only [ht])
  unfold weight
  rw [Real.rpow_neg hR.le, Real.rpow_neg hr.le, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hR t)
        (Real.rpow_pos_of_pos hr t)]
  linarith only [h₃]

theorem Path.sum_bound (path : Path C₀ C d rs R) (ht : 1 / 10 ≤ t) :
    totalWeight t rs ≤ 20 * weight t R := by
  induction path with
  | start h =>
    simp only [totalWeight, List.map_nil, List.sum_nil]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans h) _)
  | @step rs R _ high ih =>
    obtain ⟨lo, hi, _⟩ := step_bounds high
    have hg := growth (by linarith only [lo] : 0 < nextR R) hi ht
    have hsum : totalWeight t (R :: rs) = weight t R + totalWeight t rs := by
      simp only [totalWeight, List.map_cons, List.sum_cons]
    rw [hsum]
    linarith only [hg, ih]

theorem weight_fraction (R : ℝ) : weight (1 / 8) R = fraction R := by
  unfold weight fraction
  rw [neg_div]

theorem Path.sums (path : Path C₀ C d rs R) :
    totalWeight (1 / 8) rs ≤ 1 / 20 ∧ totalWeight (1 / 10) rs ≤ 20 := by
  constructor
  · have hsum := path.sum_bound (by norm_num : (1 : ℝ) / 10 ≤ 1 / 8)
    cases path with
    | start _ => norm_num [totalWeight]
    | @step rs S _ high =>
      have hlo := (step_bounds high).1
      have hcmp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 400 ^ 8)
        hlo (by norm_num : -((1 : ℝ) / 8) ≤ 0)
      have hroot : ((400 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 400 := by
        have h := Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 400)
          (by decide : (8 : ℕ) ≠ 0)
        norm_num at h ⊢
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 400 ^ 8), hroot] at hcmp
      unfold weight at hsum
      linarith only [hcmp, hsum]
  · have hsum := path.sum_bound (le_refl ((1 : ℝ) / 10))
    have hle : weight (1 / 10) R ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos path.range.1 (by norm_num)
    linarith only [hsum, hle]

theorem Path.coefficient_estimate (path : Path C₀ C d rs R) (hC₀ : 1 ≤ C₀) :
    0 ≤ coefficient C₀ rs ∧ coefficient C₀ rs ≤ 1 / (128 * C₀) ∧
    (1 - 10 * totalWeight (1 / 8) rs) * (1 / (128 * C₀)) ≤ coefficient C₀ rs := by
  induction path with
  | start _ =>
    simp only [coefficient, totalWeight, List.map_nil, List.sum_nil, mul_zero,
      sub_zero, one_mul, le_refl, and_self, and_true]
    positivity
  | @step rs R prev high ih =>
    have hf := (threshold_bounds (step_threshold high)).2.1
    have hp : 0 < fraction R :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one prev.range.1) _
    have hsum : totalWeight (1 / 8) (R :: rs) =
        fraction R + totalWeight (1 / 8) rs := by
      simp only [totalWeight, List.map_cons, List.sum_cons, weight_fraction]
    rw [coefficient, nextCoeff, hsum]
    have hdec := mul_nonneg hp.le ih.1
    have hmax := mul_le_mul_of_nonneg_left ih.2.1 hp.le
    refine ⟨mul_nonneg (by linarith only [hf]) ih.1, ?_, ?_⟩
    · linarith only [hdec, ih.2.1]
    · linarith only [hmax, ih.2.2]

theorem Path.coefficient_bounds (path : Path C₀ C d rs R) (hC₀ : 1 ≤ C₀) :
    1 / (256 * C₀) ≤ coefficient C₀ rs ∧ coefficient C₀ rs ≤ 1 / (128 * C₀) := by
  obtain ⟨_, hi, lo⟩ := path.coefficient_estimate hC₀
  refine ⟨?_, hi⟩
  have hs := path.sums.1
  have hprod := mul_le_mul_of_nonneg_right hs
    (by positivity : (0 : ℝ) ≤ 1 / (128 * C₀))
  have half : 1 / (256 * C₀) = (1 / 2 : ℝ) * (1 / (128 * C₀)) := by
    ring
  rw [half]
  linarith only [lo, hprod]

theorem logD_le (hd : 1 ≤ d) : logD d ≤ 2 * (d : ℝ) := by
  have h : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := lt_of_lt_of_le zero_lt_one h
  unfold logD
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]
  linarith only [h, Real.log_le_sub_one_of_pos hp]

theorem initial_large (hC₀ : 1 ≤ C₀) (hL : 256 * C₀ ≤ logD d) :
    1 ≤ C₀ * logD d :=
  one_le_mul_of_one_le_of_one_le hC₀ (by linarith only [hC₀, hL])

theorem Path.short_bound (path : Path C₀ C d rs R)
    (hd : 1 ≤ d) (hL : 256 * C₀ ≤ logD d) :
    (shortSize C d R : ℝ) ≤ 2 * (C : ℝ) * (d : ℝ) ^ 2 * weight (1 / 10) R := by
  have hlo := path.range.1
  have hp := lt_of_lt_of_le zero_lt_one hlo
  have hupper : R ≤ (d : ℝ) ^ 2 := by
    have hu : C₀ ≤ (d : ℝ) / 2 := by linarith only [hL, logD_le hd]
    calc
      _ ≤ _ := path.range.2
      _ ≤ ((d : ℝ) / 2) * (2 * (d : ℝ)) :=
        mul_le_mul hu (logD_le hd) (logD_pos hd).le (by positivity)
      _ = _ := by ring
  have hpw : 0 < R ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hp _
  have hone : 1 ≤ (d : ℝ) ^ 2 / R ^ ((1 : ℝ) / 10) := by
    rw [le_div_iff₀ hpw, one_mul]
    exact (Real.rpow_le_self_of_one_le hlo (by norm_num)).trans hupper
  have hr := Nat.ceil_lt_add_one (zero_le_one.trans hone)
  have hdouble : (⌈(d : ℝ) ^ 2 / R ^ ((1 : ℝ) / 10)⌉₊ : ℝ) ≤
      2 * ((d : ℝ) ^ 2 / R ^ ((1 : ℝ) / 10)) := by
    linarith only [hr, hone]
  unfold shortSize weight
  rw [Nat.cast_mul, Real.rpow_neg hp.le]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg (α := ℝ) C)
    _ = _ := by ring

theorem Path.totalSize_bound (path : Path C₀ C d rs R)
    (hd : 1 ≤ d) (hL : 256 * C₀ ≤ logD d) :
    (totalSize C d rs : ℝ) ≤ 2 * (C : ℝ) * (d : ℝ) ^ 2 * totalWeight (1 / 10) rs := by
  induction path with
  | start _ => simp [totalSize, totalWeight]
  | @step rs S prev _ ih =>
    have ht := prev.short_bound hd hL
    have hc : totalSize C d (S :: rs) = shortSize C d S + totalSize C d rs := by
      simp only [totalSize, List.map_cons, List.sum_cons]
    have hw : totalWeight (1 / 10) (S :: rs) =
        weight (1 / 10) S + totalWeight (1 / 10) rs := by
      simp only [totalWeight, List.map_cons, List.sum_cons]
    rw [hc, Nat.cast_add, hw, mul_add]
    exact add_le_add ht ih

theorem Path.quadratic (path : Path C₀ C d rs R)
    (hd : 1 ≤ d) (hL : 256 * C₀ ≤ logD d) :
    totalSize C d rs ≤ 40 * C * d ^ 2 := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  have h := mul_le_mul_of_nonneg_left path.sums.2
    (by positivity : (0 : ℝ) ≤ 2 * (C : ℝ) * (d : ℝ) ^ 2)
  norm_num
  linarith only [path.totalSize_bound hd hL, h]

variable {X : Type u} {Law : Type v} {M : Type w} [DecidableEq X]

abbrev currentScale (C₀ : ℝ) (d : ℕ) (rs : List ℝ) (R : ℝ) :=
  scale C₀ d R (coefficient C₀ rs)

abbrev Initial (E : Model X Law M) (C₀ : ℝ) (d : ℕ) (q₀ : Law) : Prop :=
  E.State (currentScale C₀ d [] (C₀ * logD d)) ∅ q₀ 0

inductive Run (E : Model X Law M) (q₀ : Law) (C₀ : ℝ) (C d : ℕ) :
    List ℝ → ℝ → Finset X → Law → ℝ → Prop
  | start (large : 1 ≤ C₀ * logD d) (initial : Initial E C₀ d q₀) :
      Run E q₀ C₀ C d [] (C₀ * logD d) ∅ q₀ 0
  | step {rs R P q a T p b}
      (prev : Run E q₀ C₀ C d rs R P q a) (high : cutoff C < R)
      (result : E.Result (currentScale C₀ d rs R)
        (currentScale C₀ d (R :: rs) (nextR R))
        P q a (shortSize C d R) (penalty C d R) (slack d R (coefficient C₀ rs))
        T p b) :
      Run E q₀ C₀ C d (R :: rs) (nextR R) T p b

variable {E : Model X Law M} {P : Finset X} {q₀ q : Law} {a : ℝ}

namespace Run

theorem path (run : Run E q₀ C₀ C d rs R P q a) : Path C₀ C d rs R := by
  induction run with
  | start large _ => exact .start large
  | step _ high _ ih => exact .step ih high

theorem state (run : Run E q₀ C₀ C d rs R P q a) :
    E.State (currentScale C₀ d rs R) P q a := by
  cases run with
  | start _ initial => exact initial
  | step _ _ result => exact result.state

theorem cost (run : Run E q₀ C₀ C d rs R P q a) :
    P.card ≤ totalSize C d rs := by
  induction run with
  | start _ _ => simp
  | @step rs R P q a T p b _ _ result ih =>
    have h := result.added
    rw [Finset.card_sdiff_of_subset result.extendsSet] at h
    have hs : totalSize C d (R :: rs) = shortSize C d R + totalSize C d rs := by
      simp only [totalSize, List.map_cons, List.sum_cons]
    rw [hs]
    omega

theorem budget (run : Run E q₀ C₀ C d rs R P q a)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) :
    a + coefficient C₀ rs * R / logD d ≤ 1 / 128 := by
  induction run with
  | start _ _ =>
    have h₁ : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
    have h₂ := logD_pos hd
    rw [coefficient, zero_add]
    apply le_of_eq
    field_simp
  | step _ _ result ih => exact result.budget.trans ih

theorem nonnegative (run : Run E q₀ C₀ C d rs R P q a)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) : 0 ≤ a := by
  induction run with
  | start _ _ => exact le_rfl
  | step prev high result ih =>
    rcases result.outcome with ⟨_, _, eq⟩ | ⟨_, eq, _⟩
    · exact eq.symm ▸ ih
    · rw [eq]
      have hpos := lt_of_lt_of_le zero_lt_one prev.path.range.1
      have hcoeff := (prev.path.coefficient_estimate hC₀).1
      have hf := (threshold_bounds (step_threshold high)).2.1
      obtain ⟨hu, hb, _⟩ := error_bounds hd hpos hcoeff hf
      exact add_nonneg ih (add_nonneg hb hu)

theorem accuracy (run : Run E q₀ C₀ C d rs R P q a)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) : E.Accurate q (1 / 128) := by
  have hc := (run.path.coefficient_estimate hC₀).1
  have hR := zero_le_one.trans run.path.range.1
  have hL := logD_pos hd
  have hroom : 0 ≤ coefficient C₀ rs * R / logD d := by positivity
  exact fun x => (run.state.accuracy x).trans
    ((le_add_of_nonneg_right hroom).trans (run.budget hd hC₀))

theorem can_step (run : Run E q₀ C₀ C d rs R P q a)
    (short : Shortening E (4 * C₀ ^ 3) C d)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) (hL : 256 * C₀ ≤ logD d)
    (high : cutoff C < R) :
    ∃ T p b, Run E q₀ C₀ C d (R :: rs) (nextR R) T p b := by
  have hcoeff := (run.path.coefficient_bounds hC₀).1
  obtain ⟨_, _, T, p, b, result, _⟩ := reduce_one_scale run.state short hd hC₀
    hL hcoeff (step_threshold high) run.path.range.2
  exact ⟨T, p, b, .step run high result⟩

theorem finish (run : Run E q₀ C₀ C d rs R P q a)
    (short : Shortening E (4 * C₀ ^ 3) C d)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) (hL : 256 * C₀ ≤ logD d)
    {n : ℕ} (fuel : R ≤ (n : ℝ)) :
    ∃ rs' r T p b, rs <:+ rs' ∧ Run E q₀ C₀ C d rs' r T p b ∧ r ≤ cutoff C := by
  induction n generalizing rs R P q a with
  | zero =>
    have h := run.path.range.1
    rw [Nat.cast_zero] at fuel
    exfalso
    linarith only [h, fuel]
  | succ n ih =>
    by_cases low : R ≤ cutoff C
    · exact ⟨rs, R, P, q, a, List.suffix_refl _, run, low⟩
    have high := lt_of_not_ge low
    obtain ⟨T, p, b, child⟩ := run.can_step short hd hC₀ hL high
    have lower : nextR R ≤ (n : ℝ) := by
      rw [Nat.cast_succ] at fuel
      linarith only [fuel, (step_bounds high).2.2]
    obtain ⟨rs', r, V, p', b', ext, done, terminal⟩ := ih child lower
    exact ⟨rs', r, V, p', b', (List.suffix_cons R rs).trans ext, done, terminal⟩

end Run

structure Terminal (E : Model X Law M) (q₀ : Law) (C₀ : ℝ) (C d : ℕ)
    (rs : List ℝ) (R : ℝ) (P : Finset X) (q : Law) (a : ℝ) : Prop where
  history : Run E q₀ C₀ C d rs R P q a
  state : E.State (currentScale C₀ d rs R) P q a
  range : 1 ≤ R ∧ R ≤ cutoff C
  bounds : 1 / (256 * C₀) ≤ coefficient C₀ rs ∧ coefficient C₀ rs ≤ 1 / (128 * C₀)
  budget : 0 ≤ a ∧ a + coefficient C₀ rs * R / logD d ≤ 1 / 128
  accuracy : E.Accurate q (1 / 128)
  sums : totalWeight (1 / 8) rs ≤ 1 / 20 ∧ totalWeight (1 / 10) rs ≤ 20
  positions : P.card ≤ totalSize C d rs ∧ totalSize C d rs ≤ 40 * C * d ^ 2

theorem from_initial (initial : Initial E C₀ d q₀)
    (short : Shortening E (4 * C₀ ^ 3) C d)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) (hL : 256 * C₀ ≤ logD d) :
    ∃ rs R P q a, Terminal E q₀ C₀ C d rs R P q a := by
  have base := Run.start (C := C) (initial_large hC₀ hL) initial
  obtain ⟨rs, R, P, q, a, _, run, low⟩ :=
    base.finish short hd hC₀ hL (Nat.le_ceil _)
  exact ⟨rs, R, P, q, a, run, run.state, ⟨run.path.range.1, low⟩,
    run.path.coefficient_bounds hC₀, ⟨run.nonnegative hd hC₀, run.budget hd hC₀⟩,
    run.accuracy hd hC₀, run.path.sums, ⟨run.cost, run.path.quadratic hd hL⟩⟩

def SauerEntropy (E : Model X Law M) (d : ℕ) : Prop :=
  ∀ (U : Finset X) (Q : Law),
    E.condH Q ∅ U ≤ (d : ℝ) * (1 + Real.log (1 + (U.card : ℝ) / d))

theorem initial_log_bound (hd : 1 ≤ d) (hC₀ : 8 ≤ C₀) (hL : 256 * C₀ ≤ logD d)
    {n : ℕ} (hn : n ≤ slots C₀ d (C₀ * logD d)) :
    1 + Real.log (1 + (n : ℝ) / d) ≤ C₀ * logD d := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd'
  have hc : 0 ≤ C₀ := by linarith only [hC₀]
  have hc' : C₀ ≤ (d : ℝ) := by linarith only [hL, logD_le hd, hc]
  have hl := logD_pos hd
  have hcost : C₀ ^ 3 * (d : ℝ) ^ 2 * (C₀ * logD d) ≤ 2 * (d : ℝ) ^ 7 := by
    calc
      _ = C₀ ^ 4 * (d : ℝ) ^ 2 * logD d := by ring
      _ ≤ (d : ℝ) ^ 4 * (d : ℝ) ^ 2 * (2 * (d : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hc' 4)
          (sq_nonneg _)) (logD_le hd) hl.le (by positivity)
      _ = _ := by ring
  have hceil : (n : ℝ) < C₀ ^ 3 * (d : ℝ) ^ 2 * (C₀ * logD d) + 1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hn) (Nat.ceil_lt_add_one (by positivity))
  have hnum : 1 + (n : ℝ) / d ≤ 4 * (d : ℝ) ^ 7 := by
    have h₁ := div_le_self (Nat.cast_nonneg (α := ℝ) n) hd'
    have h₂ : 1 ≤ (d : ℝ) ^ 7 := one_le_pow₀ hd'
    linarith only [h₁, h₂, hceil, hcost]
  have hlog : 1 + Real.log (4 * (d : ℝ) ^ 7) ≤ 7 * logD d := by
    unfold logD
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
      Real.log_pow, Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ _ := add_le_add_right (Real.log_le_log (by positivity) hnum) 1
    _ ≤ 7 * logD d := hlog
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC₀]) hl.le

theorem initial_of_sauer (realizes : E.Accurate q₀ 0) (sauer : SauerEntropy E d)
    (hd : 1 ≤ d) (hC₀ : 8 ≤ C₀) (hL : 256 * C₀ ≤ logD d) :
    Initial E C₀ d q₀ := by
  refine ⟨realizes, ?_⟩
  intro U Q _ hsize _ _
  exact (sauer U Q).trans (mul_le_mul_of_nonneg_left
    (initial_log_bound hd hC₀ hL hsize) (Nat.cast_nonneg d))

theorem from_sauer (realizes : E.Accurate q₀ 0) (sauer : SauerEntropy E d)
    (short : Shortening E (4 * C₀ ^ 3) C d)
    (hd : 1 ≤ d) (hC₀ : 8 ≤ C₀) (hL : 256 * C₀ ≤ logD d) :
    ∃ rs R P q a, Terminal E q₀ C₀ C d rs R P q a :=
  from_initial (initial_of_sauer realizes sauer hd hC₀ hL) short hd
    (by linarith only [hC₀]) hL

def LastStep (E : Model X Law M) (menu : Finset X → Prop)
    (extra test : ℕ) (drift gain : ℝ) : Prop :=
  ∀ (P : Finset X) (q : Law), E.Accurate q (1 / 32) →
    (∃ T : Finset X, P ⊆ T ∧ T.card ≤ P.card + extra ∧ menu T) ∨
    (∃ (V : Finset X) (p : Law), V.card ≤ test ∧
      E.marginal P p = E.marginal P q ∧
      (∀ x, E.error p x ≤ E.error q x + drift) ∧ gain ≤ E.condH p P V)

theorem stop_at_last_scale {s : Scale} {menu : Finset X → Prop}
    {extra test J : ℕ} {drift gain : ℝ}
    (st : E.State s P q a) (budget : a + s.room ≤ 1 / 32)
    (step : LastStep E menu extra test drift gain) (hne : 0 ≤ drift)
    (time : (J : ℝ) * drift ≤ s.room) (length : J * test ≤ s.length)
    (enough : s.cap < (J : ℝ) * gain) :
    ∃ T : Finset X, P ⊆ T ∧ T.card ≤ P.card + J * test + extra ∧ menu T := by
  by_contra! none
  have iter : ∀ n : ℕ, n ≤ J →
      ∃ (T : Finset X) (p : Law), P ⊆ T ∧ T.card ≤ P.card + n * test ∧
      E.marginal P p = E.marginal P q ∧ E.Accurate p (a + (n : ℝ) * drift) ∧
      (n : ℝ) * gain ≤ E.H p T - E.H q P := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨P, q, Finset.Subset.refl _, by simp, rfl, ?_, by simp⟩
      simpa using st.accuracy
    | succ n ih =>
      intro hn
      have hn' : n ≤ J := by omega
      obtain ⟨T, p, incl, size, same, acc, info⟩ := ih hn'
      have t := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn') hne).trans time
      have ok : E.Accurate p (1 / 32) := fun x =>
        (acc x).trans ((add_le_add_right t a).trans budget)
      rcases step T p ok with ⟨V, ext, small, success⟩ |
          ⟨V, p', small, keep, move, bonus⟩
      · have fit := Nat.mul_le_mul_right test hn'
        exact False.elim (none V (incl.trans ext) (by omega) success)
      · have keepP := (E.restrict incl keep).trans same
        refine ⟨T ∪ V, p', incl.trans Finset.subset_union_left, ?_, keepP, ?_, ?_⟩
        · have h := Finset.card_union_le T V
          rw [Nat.succ_mul]
          omega
        · intro x
          rw [Nat.cast_succ]
          linarith only [acc x, move x]
        · have eq : E.H p' T = E.H p T := congrArg E.entropy keep
          rw [Nat.cast_succ]
          unfold Model.condH at bonus
          linarith only [info, bonus, eq]
  obtain ⟨T, p, incl, size, same, acc, info⟩ := iter J le_rfl
  have upper := st.bound_extension incl (by omega) same
    (fun x => (acc x).trans (add_le_add_right time a))
  exact not_lt_of_ge (info.trans upper) enough

theorem Terminal.find_menu {menu : Finset X → Prop} {extra test J : ℕ}
    {drift gain : ℝ} (done : Terminal E q₀ C₀ C d rs R P q a)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀)
    (step : LastStep E menu extra test drift gain) (hne : 0 ≤ drift)
    (time : (J : ℝ) * drift ≤ (1 / (256 * C₀)) * R / logD d)
    (length : J * test ≤ slots C₀ d R)
    (enough : (d : ℝ) * R < (J : ℝ) * gain) :
    ∃ T : Finset X, P ⊆ T ∧
      T.card ≤ (40 * C + ⌈C₀ ^ 3 * cutoff C⌉₊) * d ^ 2 + extra ∧ menu T := by
  have htime : (J : ℝ) * drift ≤ coefficient C₀ rs * R / logD d :=
    time.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right done.bounds.1 (zero_le_one.trans done.range.1))
      (logD_pos hd).le)
  have hbound : a + coefficient C₀ rs * R / logD d ≤ 1 / 32 :=
    done.budget.2.trans (by norm_num)
  obtain ⟨T, incl, size, success⟩ :=
    stop_at_last_scale done.state hbound step hne htime length enough
  have hm : slots C₀ d R ≤ ⌈C₀ ^ 3 * cutoff C⌉₊ * d ^ 2 := by
    unfold slots
    rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_pow]
    calc
      _ = C₀ ^ 3 * R * (d : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left done.range.2 (by positivity : 0 ≤ C₀ ^ 3)).trans
          (Nat.le_ceil _)) (sq_nonneg _)
  have hp := done.positions.1.trans done.positions.2
  refine ⟨T, incl, ?_, success⟩
  rw [Nat.add_mul]
  omega

def base (G : ℕ) : ℝ := 128 * (G : ℝ) ^ 2

def multiplier (G : ℕ) : ℕ := 2048 * 128 * G ^ 3

def menuSize (G D : ℕ) : ℕ := ⌈(G : ℝ) * D * Real.log D ^ 2⌉₊

def testSize (G D : ℕ) : ℕ := ⌈(G : ℝ) * D * Real.log D⌉₊

def rounds (G D d : ℕ) (R : ℝ) : ℕ :=
  ⌈2 * (d : ℝ) * R / (Real.log D / G)⌉₊

def Alternative (E : Model X Law M) (menu : Finset X → Prop) (G : ℕ) : Prop :=
  ∀ D : ℕ, G ≤ D → LastStep E menu (menuSize G D) (testSize G D)
    (1 / (D : ℝ)) (Real.log D / G)

variable {G K : ℕ}

theorem base_bounds (hg : 1 ≤ G) :
    8 ≤ base G ∧ G ≤ multiplier G ∧
    1536 * base G * (G : ℝ) ≤ multiplier G ∧
    6 * (G : ℝ) ^ 2 * multiplier G ≤ base G ^ 3 := by
  have hg' : 1 ≤ (G : ℝ) := by exact_mod_cast hg
  have hsq : 1 ≤ (G : ℝ) ^ 2 := one_le_pow₀ hg'
  have hpow := pow_le_pow_right₀ hg' (by decide : 5 ≤ 6)
  have hm : (multiplier G : ℝ) = 2048 * base G * G := by
    unfold multiplier base
    push_cast
    ring
  have hb : 8 ≤ base G := by unfold base; linarith only [hsq]
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [← Nat.cast_le (α := ℝ), hm]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hb])
  · rw [hm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hb])) (by positivity)
  · rw [hm]
    unfold base
    linarith only [hpow, show 0 ≤ (G : ℝ) ^ 6 by positivity]

theorem terminal_logs (hk : 1 ≤ K) (hkd : K ≤ d) (hl : 4 ≤ logD d) :
    0 < Real.log ((K : ℝ) * d) ∧ logD d ≤ 2 * Real.log ((K : ℝ) * d) ∧
    Real.log ((K : ℝ) * d) ≤ d ∧ Real.log ((K : ℝ) * d) ^ 2 ≤ 16 * d := by
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hkd' : (K : ℝ) ≤ d := by exact_mod_cast hkd
  have hkpos := lt_of_lt_of_le zero_lt_one hk'
  have hdpos := hkpos.trans_le hkd'
  have hl' : logD d = 2 + Real.log d := by
    unfold logD
    rw [Real.log_mul (Real.exp_ne_zero _) hdpos.ne', Real.log_exp]
  have hlow : Real.log (d : ℝ) ≤ Real.log ((K : ℝ) * d) :=
    Real.log_le_log hdpos (le_mul_of_one_le_left hdpos.le hk')
  have hhi : Real.log ((K : ℝ) * d) ≤ 2 * Real.log d := by
    rw [Real.log_mul hkpos.ne' hdpos.ne']
    linarith only [Real.log_le_log hkpos hkd']
  have hhalf := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ) / 2 by positivity)
  rw [Real.log_div hdpos.ne' (by norm_num)] at hhalf
  have hs := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hdpos ((1 : ℝ) / 2))
  rw [Real.log_rpow hdpos] at hs
  have hroot : ((d : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = d := by
    have h := Real.rpow_inv_natCast_pow hdpos.le (by decide : (2 : ℕ) ≠ 0)
    norm_num at h ⊢
    exact h
  have hp : 0 < Real.log ((K : ℝ) * d) := by linarith only [hl, hl', hlow]
  refine ⟨hp, by linarith only [hl, hl', hlow], ?_, ?_⟩
  · linarith only [hhi, hhalf, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have he : Real.log ((K : ℝ) * d) ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
      linarith only [hhi, hs]
    calc
      _ ≤ _ := pow_le_pow_left₀ hp.le he 2
      _ = _ := by rw [mul_pow, hroot]; norm_num

theorem round_bounds {D : ℕ} (hD : 0 < Real.log D) (hs : Real.log D ≤ d)
    (hG : 1 ≤ G) (hR : 1 ≤ R) :
    (d : ℝ) * R < (rounds G D d R : ℝ) * (Real.log D / G) ∧
    (rounds G D d R : ℝ) * Real.log D ≤ 3 * (d : ℝ) * R * G := by
  have hg : 1 ≤ (G : ℝ) := by exact_mod_cast hG
  have hp : 0 < Real.log D / G := by positivity
  have hdp := hD.trans_le hs
  have hrp := lt_of_lt_of_le zero_lt_one hR
  have lo : 2 * (d : ℝ) * R / (Real.log D / G) ≤ (rounds G D d R : ℝ) :=
    Nat.le_ceil _
  have hi : (rounds G D d R : ℝ) < 2 * (d : ℝ) * R / (Real.log D / G) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsmall : Real.log D / G ≤ (d : ℝ) * R :=
    ((div_le_self hD.le hg).trans hs).trans (le_mul_of_one_le_right hdp.le hR)
  constructor
  · linarith only [(div_le_iff₀ hp).mp lo, mul_pos hdp hrp]
  · have h' : (rounds G D d R : ℝ) - 1 ≤ 2 * (d : ℝ) * R / (Real.log D / G) :=
      by linarith only [hi]
    have h₁ : (rounds G D d R : ℝ) * Real.log D / G ≤ 3 * (d : ℝ) * R := by
      rw [mul_div_assoc]
      linarith only [(le_div_iff₀ hp).mp h', hsmall]
    exact (div_le_iff₀ (by positivity : 0 < (G : ℝ))).mp h₁

theorem terminal_budgets {D : ℕ} (hD : D = K * d) (hG : 1 ≤ G)
    (hk : 1 ≤ K) (hkd : K ≤ d) (hC₀ : 1 ≤ C₀)
    (hmin : 1536 * C₀ * (G : ℝ) ≤ K)
    (hmax : 6 * (G : ℝ) ^ 2 * K ≤ C₀ ^ 3)
    (hL : 4 ≤ logD d) (hR : 1 ≤ R) :
    (rounds G D d R : ℝ) * (1 / (D : ℝ)) ≤
      (1 / (256 * C₀)) * R / logD d ∧
    rounds G D d R * testSize G D ≤ slots C₀ d R ∧
    (d : ℝ) * R < (rounds G D d R : ℝ) * (Real.log D / G) ∧
    menuSize G D ≤ 16 * G * K * d ^ 2 := by
  have hcast : (D : ℝ) = (K : ℝ) * d := by rw [hD, Nat.cast_mul]
  have logs := terminal_logs hk hkd hL
  rw [← hcast] at logs
  obtain ⟨hp, hl, hs, hsq⟩ := logs
  obtain ⟨gain, hr⟩ := round_bounds hp hs hG hR
  have hK : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast hk.trans hkd
  have hg : 1 ≤ (G : ℝ) := by exact_mod_cast hG
  have hD₁ : 1 ≤ (D : ℝ) := hcast.symm ▸ one_le_mul_of_one_le_of_one_le hK hd
  have hD' := lt_of_lt_of_le zero_lt_one hD₁
  have hl' : 0 < logD d := by linarith only [hL]
  refine ⟨?_, ?_, gain, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg (α := ℝ) (rounds G D d R))
    have h₂ := mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ R * (d : ℝ))
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hD' hl']
    calc
      _ ≤ 6 * (d : ℝ) * R * G := by linarith only [hr, h₁]
      _ ≤ 1 / (256 * C₀) * R * D := by
        rw [hcast, div_mul_eq_mul_div, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity : 0 < 256 * C₀)]
        linarith only [h₂]
  · have hone : 1 ≤ (G : ℝ) * D * Real.log D :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg hD₁)
        (by linarith only [hL, hl])
    have t : (testSize G D : ℝ) ≤ 2 * G * D * Real.log D := by
      unfold testSize
      linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hone), hone]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left t
        (Nat.cast_nonneg (α := ℝ) (rounds G D d R))
      _ = (2 * G * D) * ((rounds G D d R : ℝ) * Real.log D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 * G * D)
      _ = 6 * (G : ℝ) ^ 2 * K * ((d : ℝ) ^ 2 * R) := by rw [hcast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmax (by positivity : 0 ≤ (d : ℝ) ^ 2 * R)
      _ = C₀ ^ 3 * (d : ℝ) ^ 2 * R := by ring
      _ ≤ _ := Nat.le_ceil _
  · unfold menuSize
    rw [Nat.ceil_le]
    push_cast
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (G : ℝ) * D)
      _ = _ := by rw [hcast]; ring

def menuCoefficient (C G : ℕ) : ℕ :=
  40 * C + ⌈base G ^ 3 * cutoff C⌉₊ + 16 * G * multiplier G

theorem quadratic_menu {menu : Finset X → Prop} (realizes : E.Accurate q₀ 0)
    (sauer : SauerEntropy E d) (short : Shortening E (4 * base G ^ 3) C d)
    (step : Alternative E menu G) (hG : 1 ≤ G)
    (hkd : multiplier G ≤ d) (hL : 256 * base G ≤ logD d) :
    ∃ T : Finset X, T.card ≤ menuCoefficient C G * d ^ 2 ∧ menu T := by
  obtain ⟨hb, hgk, hkmin, hkmax⟩ := base_bounds hG
  have hk := hG.trans hgk
  have hd := hk.trans hkd
  have hb' : 1 ≤ base G := by linarith only [hb]
  obtain ⟨rs, R, P, q, a, done⟩ := from_sauer realizes sauer short hd hb hL
  let D := multiplier G * d
  have hD : G ≤ D := hgk.trans (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨time, length, gain, extra⟩ :=
    terminal_budgets (D := D) rfl hG hk hkd hb' hkmin hkmax
      (by linarith only [hL, hb]) done.range.1
  obtain ⟨T, _, bound, success⟩ :=
    done.find_menu hd hb' (step D hD) (by positivity) time length gain
  refine ⟨T, bound.trans ?_, success⟩
  unfold menuCoefficient
  conv_rhs => rw [Nat.add_mul]
  exact Nat.add_le_add_left extra _

end

end SampleCompression.Reduction.Iteration
