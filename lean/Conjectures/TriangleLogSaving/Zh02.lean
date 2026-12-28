import Mathlib
import Conjectures.TriangleLogSaving.SM12.BigPrimes
import Conjectures.TriangleLogSaving.SM12.Characteristic
import Conjectures.TriangleLogSaving.SM12.Ellipse
import Conjectures.TriangleLogSaving.SM12.Gaussian
import Conjectures.TriangleLogSaving.SM12.JTrace
import Conjectures.TriangleLogSaving.SM12.JWindow
import Conjectures.TriangleLogSaving.SM12.Regular
import Conjectures.TriangleLogSaving.SM12.Setup

namespace ZH02
noncomputable section
variable {d : Type*} [Fintype d]

def twist (m : d → ℕ) (P : d → Prop) [DecidablePred P] (x : d → ℝ) :=
  Complex.exp (Complex.I * ((∑ i, (m i : ℝ) *
    (if P i then 2*Real.pi*x i else 0) : ℝ) : ℂ))

lemma periodic (m : d → ℕ) (P : d → Prop) [DecidablePred P] (x : d → ℝ) (n : d → ℤ) :
    twist m P (x + fun i => (n i : ℝ)) = twist m P x := by
  let q : ℤ := ∑ i, if P i then (m i : ℤ)*n i else 0
  have h : (∑ i, (m i : ℝ)*(if P i then 2*Real.pi*(x i + n i) else 0)) =
      (∑ i, (m i : ℝ)*(if P i then 2*Real.pi*x i else 0)) + (q:ℝ)*(2*Real.pi) := by
    unfold q
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : P i <;> simp [hi]; ring
  unfold twist
  simp only [Pi.add_apply, h]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [show Complex.I * (((q:ℝ)*(2*Real.pi) : ℝ) : ℂ) =
    (q:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [Fintype d] in
lemma derivative_period [DecidableEq d] (H : (d → ℝ) → ℝ) (b : d → ℝ)
    (h : ∀ x, H (x+b) = H x) (p : d) (x : d → ℝ) :
    deriv (fun u => H (Function.update (x+b) p u)) ((x+b) p) =
    deriv (fun u => H (Function.update x p u)) (x p) := by
  rw [Pi.add_apply, ← deriv_comp_add_const]
  congr 1
  funext u
  rw [show Function.update (x+b) p (u+b p) = Function.update x p u + b by
    ext i
    by_cases hi : i = p <;> simp [hi], h]

end
end ZH02

open Finset
noncomputable section
namespace ZH02

def S (z : ℂ) (r : ℕ) := ∑ i ∈ range r, z ^ i

lemma upper {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) : ‖S z r‖ ≤ r := by
  unfold S
  exact (norm_sum_le _ _).trans (by simp [norm_pow, hz])

lemma step {z : ℂ} (_hz : ‖z‖ = 1) (r : ℕ) :
    ‖z^r - 1‖ = ‖S z r‖ * ‖1-z‖ := by
  rw [norm_sub_rev (1 : ℂ) z, ← norm_mul, S, geom_sum_mul]

lemma near {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) (h : r * ‖1-z‖ ≤ 1) :
    (r : ℝ)^2 ≤ 4 * ‖S z r‖^2 := by
  have aux (n : ℕ) : ‖S z n - (n : ℂ)‖ ≤ (n:ℝ)^2 * ‖1-z‖ / 2 := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, show S z (n+1) = S z n + z^n from sum_range_succ _ _,
        show S z n + z^n - ((n:ℂ)+1) = (S z n - (n:ℂ)) + (z^n - 1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [step hz]
      nlinarith [mul_le_mul_of_nonneg_right (upper hz n) (norm_nonneg (1-z)), norm_nonneg (1-z)]
  have a := norm_sub_norm_le (r:ℂ) (S z r)
  rw [Complex.norm_natCast, norm_sub_rev] at a
  have b : (r:ℝ) ≤ 2 * ‖S z r‖ := by
    nlinarith [aux r, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]
  nlinarith [sq_le_sq₀ (Nat.cast_nonneg r) (by positivity) |>.mpr b]

def weight (d : ℝ) (i : ℕ) : ℝ := if ((i:ℝ)+1)*d ≤ 1 then i+1 else 0

lemma far {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) :
    ‖S z r‖^2 ≤ 4 + 32 * ∑ i ∈ range r, weight ‖1-z‖ i := by
  let d := ‖1-z‖
  let B := fun n => 4 + 32 * ∑ i ∈ range n, weight d i
  have hd : 0 ≤ d := norm_nonneg _
  have aux (n : ℕ) : 4 + 16 * (n:ℝ)^2 ≤ B n ∨ 4 ≤ B n * d^2 := by
    induction n with
    | zero => left; simp [B]
    | succ n ih =>
      rw [show B (n+1) = B n + 32 * weight d n by unfold B; rw [sum_range_succ]; ring]
      rcases ih with h | h
      · by_cases a : ((n:ℝ)+1)*d ≤ 1
        · left; rw [weight, ite_eq_left a, Nat.cast_succ]; nlinarith
        right
        rw [weight, ite_eq_right a, mul_zero, add_zero]
        by_cases hn : n = 0
        · subst n; norm_num at a; simp [B, abs_of_nonneg hd]; linarith
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have u : 1 ≤ 2 * (n:ℝ) * d := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg d), sq_nonneg (2*(n:ℝ)*d-1), sq_nonneg d]
      · right
        have hw : 0 ≤ weight d n := by unfold weight; split <;> positivity
        nlinarith [mul_nonneg hw (sq_nonneg d)]
  change _ ≤ B r
  rcases aux r with h | h
  · nlinarith [upper hz r, norm_nonneg (S z r), sq_nonneg (r:ℝ)]
  have a : ‖S z r‖ * d ≤ 2 := by
    rw [show d = ‖1-z‖ from rfl, ← step hz]
    have q := norm_sub_le (z^r) 1
    rw [norm_pow, hz, one_pow, norm_one] at q; linarith
  have p : 0 < d := by by_contra! e; rw [le_antisymm e hd] at h; norm_num at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  rw [← mul_pow]
  nlinarith [mul_nonneg (norm_nonneg (S z r)) hd]

variable {ι : Type*} [Zero ι] {z : ι → ℂ} {D : ι → ℝ} {r : ℕ} {C T : ℝ}

omit [Zero ι] in
theorem forward (hz : ∀ k, ‖z k‖ = 1) (hd : ∀ k, 0 ≤ D k)
    (hr : 1 ≤ r) (E : Finset ι) (he : ∀ k ∈ E, (r:ℝ)*‖1-z k‖ ≤ 1)
    (ho : ∑ k ∈ E, ‖S (z k) r‖^2 * D k ≤ C*r*T) :
    (r:ℝ) * ∑ k ∈ E, D k ≤ 4*C*T := by
  have a : (r:ℝ)^2 * ∑ k ∈ E, D k ≤ 4 * ∑ k ∈ E, ‖S (z k) r‖^2 * D k := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (near (hz k) r (he k hk)) (hd k)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by exact_mod_cast hr)
  nlinarith

theorem backward (hz : ∀ k, ‖z k‖ = 1) (hd : ∀ k, 0 ≤ D k)
    (hr : 1 ≤ r) (E : Finset ι) (he : ∀ k ∈ E, k ≠ 0)
    (ht : ∑ k ∈ E, D k ≤ T) (hc : 0 ≤ C)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ r → ∀ F : Finset ι,
      (∀ k ∈ F, k ≠ 0 ∧ (h:ℝ)*‖1-z k‖ ≤ 1) → (h:ℝ) * ∑ k ∈ F, D k ≤ C*T) :
    ∑ k ∈ E, ‖S (z k) r‖^2 * D k ≤ 64*(C+1)*r*T := by
  classical
  have block (i : ℕ) (hi : i ∈ range r) :
      ∑ k ∈ E, weight ‖1-z k‖ i * D k ≤ C*T := by
    let P := fun k => ((i:ℝ)+1)*‖1-z k‖ ≤ 1
    have b := hs (i+1) (by omega) (mem_range.mp hi) (E.filter P) (by
      intro k hk
      obtain ⟨hk, hp⟩ := mem_filter.mp hk
      exact ⟨he k hk, by rw [Nat.cast_succ]; exact hp⟩)
    rw [Nat.cast_succ, mul_sum, sum_filter] at b
    simpa only [weight, ite_mul, zero_mul, P] using b
  have hT : 0 ≤ T := (sum_nonneg fun k _ => hd k).trans ht
  calc
    _ ≤ ∑ k ∈ E, (4 + 32 * ∑ i ∈ range r, weight ‖1-z k‖ i) * D k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (far (hz k) r) (hd k)
    _ = 4 * ∑ k ∈ E, D k + 32 * ∑ i ∈ range r, ∑ k ∈ E, weight ‖1-z k‖ i * D k := by
      simp only [add_mul, mul_assoc, sum_mul, sum_add_distrib, ← mul_sum]
      rw [sum_comm (s := E)]
    _ ≤ 4*T + 32 * ∑ _i ∈ range r, C*T := by
      gcongr
      apply block; assumption
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [mul_le_mul_of_nonneg_right hr' hT, show 0 ≤ C*(r:ℝ)*T by positivity]

open Filter Topology
theorem transfer (hz : ∀ k, ‖z k‖ = 1) (hd : ∀ k, 0 ≤ D k)
    (ht : HasSum D T) (N : ℕ) (W : ℕ → ℝ)
    [DecidableEq ι] (hw : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      HasSum (fun k => if k ≠ 0 then ‖S (z k) r‖^2 * D k else 0) (W r))
    (C : ℝ) (hc : 0 ≤ C) :
    let small := fun A : ℝ => ∀ r : ℕ, 1 ≤ r → r ≤ N →
      ∀ E : Finset ι, (∀ k ∈ E, k ≠ 0 ∧ (r:ℝ)*‖1-z k‖ ≤ 1) →
        (r:ℝ) * ∑ k ∈ E, D k ≤ A*T
    let orbit := fun A : ℝ => ∀ r : ℕ, 1 ≤ r → r ≤ N → W r ≤ A*r*T
    (orbit C → small (4*C)) ∧ (small C → orbit (64*(C+1))) := by
  have partial_le {f : ι → ℝ} {A : ℝ} (hf : HasSum f A) (hp : ∀ k, 0 ≤ f k)
      (E : Finset ι) : ∑ k ∈ E, f k ≤ A := by
    rw [← hf.tsum_eq]
    exact hf.summable.sum_le_tsum E (fun k _ => hp k)
  constructor
  · intro ho r hr hn E he
    apply forward hz hd hr E (fun k hk => (he k hk).2)
    refine le_trans ?_ (ho r hr hn)
    refine le_trans ?_ (partial_le (hw r hr hn) ?_ E)
    · apply sum_le_sum
      intro k hk
      simp [(he k hk).1]
    · intro k
      split
      · exact mul_nonneg (sq_nonneg _) (hd k)
      · exact le_rfl
  intro hs r hr hn
  apply le_of_tendsto (hw r hr hn)
  filter_upwards with E
  rw [← sum_filter]
  exact backward hz hd hr _ (fun _ hk => (mem_filter.mp hk).2) (partial_le ht hd _) hc
    (fun h hh hle => hs h hh (hle.trans hn))

end ZH02
end

open MeasureTheory UnitAddTorus Filter
open scoped ENNReal
noncomputable section
namespace ZH02
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma weighted {Φ U : α → ℝ} {s M : ℝ} (hs : 0 ≤ s)
    (hΦ : AEStronglyMeasurable Φ μ) (hb : ∀ᵐ x ∂μ, Φ x ≤ M)
    (hu : MemLp U 2 μ) :
    MemLp (fun x => Real.exp (s * Φ x / 2) * U x) 2 μ := by
  apply (hu.const_mul (Real.exp (s*M/2))).mono
  · have hc : Continuous (fun t : ℝ => Real.exp (s*t/2)) := by fun_prop
    exact (hc.comp_aestronglyMeasurable hΦ).mul hu.aestronglyMeasurable
  filter_upwards [hb] with x hx
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  gcongr

lemma weighted_energy {ι : Type*} (E : Finset ι) {Φ : α → ℝ} {s M : ℝ}
    (hs : 0 ≤ s) (hΦ : AEStronglyMeasurable Φ μ) (hb : ∀ᵐ x ∂μ, Φ x ≤ M)
    (U : ι → α → ℝ) (hu : ∀ i ∈ E, MemLp (U i) 2 μ) :
    ∑ i ∈ E, (∫ x, (Real.exp (s * Φ x / 2) * U i x)^2 ∂μ) =
      ∫ x, (∑ i ∈ E, U i x ^ 2) * Real.exp (s*Φ x) ∂μ := by
  rw [← integral_finsetSum E (fun i hi => (weighted hs hΦ hb (hu i hi)).integrable_sq)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, mul_comm]

-- Match the local normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

lemma parseval_rep {f g : UnitAddTorus d → ℂ} (a : g =ᵐ[volume] f)
    (h : HasSum (fun k => ‖mFourierCoeff g k‖^2) (∫ x, ‖g x‖^2)) :
    HasSum (fun k => ‖mFourierCoeff f k‖^2) (∫ x, ‖f x‖^2) := by
  have b : mFourierCoeff g = mFourierCoeff f := by
    funext k
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [hx]
  have c : (∫ x, ‖g x‖^2) = ∫ x, ‖f x‖^2 := by
    apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [hx]
  rw [← b, ← c]
  exact h

lemma parseval {f : UnitAddTorus d → ℂ} (hf : MemLp f 2) :
    HasSum (fun k => ‖mFourierCoeff f k‖^2) (∫ x, ‖f x‖^2) :=
  parseval_rep hf.coeFn_toLp (hasSum_sq_mFourierCoeff (hf.toLp f))


lemma cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus d → E) :
    (∫ x, f x) = ∫ x in Set.Icc (0 : d → ℝ) 1, f (fun i => x i) := by
  rw [integral_preimage f 0]
  apply setIntegral_congr_set
  have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : d => (volume : Measure ℝ))
    (f := (0 : d → ℝ)) (g := 1)
  simpa only [Set.pi, Set.mem_univ, forall_const, Pi.zero_apply, Pi.one_apply, zero_add] using! h

lemma char_add (k : d → ℤ) (x y : UnitAddTorus d) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma shift (k : d → ℤ) (a : UnitAddTorus d) (f : UnitAddTorus d → ℂ) :
    mFourierCoeff (fun x => f (x+a)) k = mFourier (-k) (-a) * mFourierCoeff f k := by
  unfold mFourierCoeff
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun x => mFourier (-k) (-a) * (mFourier (-k) x • f x)) a]
  simp only [smul_eq_mul, ← mul_assoc, ← char_add, show ∀ x : UnitAddTorus d, -a + (x+a) = x from fun x => by abel]

lemma shift_iter (k : d → ℤ) (a : UnitAddTorus d) (f : UnitAddTorus d → ℂ) (n : ℕ) :
    mFourierCoeff (fun x => f (x+n • a)) k =
      (mFourier (-k) (-a))^n * mFourierCoeff f k := by
  rw [shift]
  suffices h : mFourier (-k) (-(n • a)) = (mFourier (-k) (-a))^n by rw [h]
  induction n with
  | zero => simp [mFourier]
  | succ n ih => rw [succ_nsmul, neg_add, char_add, ih, pow_succ]

lemma phase (k : d → ℤ) (x : d → ℝ) :
    mFourier (-k) (fun i => x i) =
      Complex.exp (Complex.I * ((-2 * Real.pi * (∑ i, (k i : ℝ)*x i) : ℝ) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Pi.neg_apply,
    ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma coeff_cube (f : UnitAddTorus d → ℂ) (k : d → ℤ) :
    mFourierCoeff f k = ∫ x in Set.Icc (0 : d → ℝ) 1, f (fun i => x i) *
      Complex.exp (Complex.I * ((-2 * Real.pi * (∑ i, (k i : ℝ)*x i) : ℝ) : ℂ)) := by
  unfold mFourierCoeff
  rw [cube]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  dsimp only
  rw [smul_eq_mul, phase, mul_comm]

lemma rot (k : d → ℤ) (a : ℝ) (b : d → ℝ) :
    mFourier (-k) (fun i => (↑(a*b i/(2*Real.pi)) : UnitAddCircle)) =
      Complex.exp (Complex.I * ((-a * ∑ i, (k i : ℝ)*b i : ℝ) : ℂ)) := by
  rw [phase k (fun i => a*b i/(2*Real.pi))]
  congr 3
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [Real.pi_ne_zero]

lemma int_char [DecidableEq d] (k : d → ℤ) :
    (∫ x, mFourier (-k) x) = if k = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := d)) k 0
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add,
    zero_add, add_zero] using! h

lemma mul_int {f : UnitAddTorus d → ℂ} (hf : MemLp f 2) (k : d → ℤ) :
    Integrable (fun x => mFourier (-k) x • f x) := by
  apply (hf.integrable (by norm_num)).bdd_mul (c := 1)
    (mFourier (-k)).continuous.aestronglyMeasurable
  exact Eventually.of_forall fun x =>
    ((mFourier (-k)).norm_coe_le_norm x).trans_eq mFourier_norm

lemma centered [DecidableEq d] {f : UnitAddTorus d → ℂ} (hf : MemLp f 2) (k : d → ℤ) :
    mFourierCoeff (fun x => f x - ∫ y, f y) k =
      if k ≠ 0 then mFourierCoeff f k else 0 := by
  unfold mFourierCoeff
  simp only [smul_sub]
  rw [integral_sub (mul_int hf k) (mul_int (memLp_const _) k)]
  simp only [smul_eq_mul, integral_mul_const, int_char]
  by_cases h : k = 0
  · subst k; simp [mFourier_zero]
  · simp [h]

lemma orbit_sum [DecidableEq d] {f : UnitAddTorus d → ℂ} (hf : MemLp f 2)
    (a : UnitAddTorus d) (r : ℕ) :
    HasSum (fun k => if k ≠ 0 then
      ‖∑ n ∈ Finset.range r, (mFourier (-k) (-a))^n‖^2 * ‖mFourierCoeff f k‖^2 else 0)
      (∫ x, ‖∑ n ∈ Finset.range r, (f (x+n • a) - ∫ y, f y)‖^2) := by
  let g := fun x => f x - ∫ y, f y
  have hg : MemLp g 2 := hf.sub (memLp_const _)
  let F := fun (n : ℕ) (x : UnitAddTorus d) => g (x+n • a)
  have hF (n : ℕ) : MemLp (F n) 2 := hg.comp_measurePreserving
    (measurePreserving_add_right volume (n • a))
  have hp := parseval (memLp_finsetSum (Finset.range r) (f := F) (fun n _ => hF n))
  suffices he : ∀ k, mFourierCoeff (fun x => ∑ n ∈ Finset.range r, F n x) k =
      (∑ n ∈ Finset.range r, (mFourier (-k) (-a))^n) *
        (if k ≠ 0 then mFourierCoeff f k else 0) by
    convert hp using 1
    funext k
    rw [he]
    split <;> simp [mul_pow]
  intro k
  rw [← centered hf, Finset.sum_mul]
  simp_rw [← shift_iter]
  unfold mFourierCoeff
  simp only [Finset.smul_sum]
  exact integral_finsetSum _ (fun n _ => mul_int (hF n) k)

def lift (f : (d → ℝ) → ℂ) (x : UnitAddTorus d) := f (measurableEquivPiIoc 0 x).val

lemma lift_mem {f : (d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (Set.Icc 0 1))) :
    MemLp (lift f) 2 := by
  have h : MemLp f 2 (volume.restrict {x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) (0+1)}) := by
    apply hf.mono_measure
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact ⟨fun i => (hx i).1.le, fun i => by simpa using (hx i).2⟩
  exact h.comp_measurePreserving ((measurePreserving_subtype_coe
    (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))).comp
    (measurePreserving_equivPiIoc (0 : d → ℝ)))

omit [Fintype d] in
lemma lift_eq {f : (d → ℝ) → ℂ}
    (hf : ∀ (x : d → ℝ) (n : d → ℤ), f (x + fun i => (n i : ℝ)) = f x)
    (x : d → ℝ) : lift f (fun i => x i) = f x := by
  let y := (measurableEquivPiIoc (0 : d → ℝ) (fun i => x i)).val
  have h (i : d) : ∃ n : ℤ, (n : ℝ) = y i - x i := by
    have a : (↑(y i - x i) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact congrFun ((measurableEquivPiIoc (0 : d → ℝ)).symm_apply_apply
        (fun j => (x j : UnitAddCircle))) i
    simpa [zsmul_eq_mul] using ((AddCircle.coe_eq_zero_iff (1:ℝ)).mp a)
  choose n hn using h
  change f y = _
  rw [show y = x + fun i => (n i : ℝ) by ext i; rw [Pi.add_apply, hn]; ring]
  exact hf x n

lemma real_orbit [DecidableEq d] (f : (d → ℝ) → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Icc 0 1)))
    (hper : ∀ (x : d → ℝ) (n : d → ℤ), f (x + fun i => (n i : ℝ)) = f x)
    (a : ℝ) (b : d → ℝ) (r : ℕ) :
    let B := Set.Icc (0 : d → ℝ) 1
    let z := fun k : d → ℤ => Complex.exp (Complex.I * ((-a * ∑ i, (k i : ℝ)*b i : ℝ) : ℂ))
    let D := fun k : d → ℤ => ‖∫ x in B, (f x : ℂ) *
      Complex.exp (Complex.I * ((-2 * Real.pi * (∑ i, (k i : ℝ)*x i) : ℝ) : ℂ))‖^2
    HasSum D (∫ x in B, f x ^ 2) ∧
    HasSum (fun k => if k ≠ 0 then ‖∑ n ∈ Finset.range r, z k ^ n‖^2 * D k else 0)
      (∫ x in B, (∑ n ∈ Finset.range r,
        (f (fun i => x i - n*a*b i/(2*Real.pi)) - ∫ y in B, f y))^2) := by
  let F := fun x => (f x : ℂ)
  let t : UnitAddTorus d := fun i => ↑(a*b i/(2*Real.pi))
  have hm : MemLp F 2 (volume.restrict (Set.Icc 0 1)) := by
    apply hf.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simp
  have eq (x : d → ℝ) : lift F (fun i => x i) = (f x : ℂ) :=
    lift_eq (f := F) (fun y n => by simp [F, hper]) x
  have eq' (x : d → ℝ) (n : ℕ) :
      lift F ((fun i => (x i : UnitAddCircle)) + n • (-t)) =
        (f (fun i => x i - n*a*b i/(2*Real.pi)) : ℂ) := by
    rw [← eq]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, t, ← QuotientAddGroup.mk_neg,
      ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add, nsmul_eq_mul]
    congr 1
    ring
  have mean : (∫ y, lift F y) = Complex.ofReal (∫ y in Set.Icc 0 1, f y) := by
    rw [cube, ← integral_complex_ofReal]
    simp_rw [eq]
  have u := parseval (lift_mem hm)
  have v := orbit_sum (lift_mem hm) (-t) r
  rw [cube] at u v
  simp only [coeff_cube, eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at u
  simp only [coeff_cube, eq, neg_neg, show ∀ k : d → ℤ, mFourier (-k) t = Complex.exp (Complex.I * ((-a * ∑ i, (k i : ℝ)*b i : ℝ) : ℂ)) from fun k => rot k a b,
    eq', mean, ← Complex.ofReal_sub, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at v
  exact ⟨u, v⟩

end ZH02
end
open MeasureTheory
open ZH02

-- Use the window and trace argument of SM12.lean (052ff3b0, lines 61–79).
-- Compactness suffices here, so we only need continuity of each trace.
set_option maxHeartbeats 3000000 in
theorem Conjectures.TriangleLogSaving.Zh02 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let Φ : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, X x j
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let D : ((Fin (K+1) → ℝ) → ℝ) → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun H x p =>
  deriv (fun u : ℝ => H (Function.update x p u)) (x p)
let U : ℕ → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun j => D (fun x => X x j)
let weak : Prop := ∀ j ∈ J,
  MeasureTheory.MemLp (fun x => X x j) 2 (MeasureTheory.volume.restrict B) ∧
  ∀ p : Fin (K+1),
    MeasureTheory.MemLp (fun x => U j x p) 2 (MeasureTheory.volume.restrict B) ∧
    ∀ H : (Fin (K+1) → ℝ) → ℝ, ContDiff ℝ 1 H →
      (∀ x : (Fin (K+1) → ℝ), ∀ q : Fin (K+1), H (Function.update x q (x q+1)) = H x) →
      (∫ x in B, X x j * D H x p) = -(∫ x in B, U j x p * H x)
let A : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, ∑ p : Fin (K+1), (U j x p)^2
let T := fun (s : ℝ) (V : (Fin (K+1) → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let rot := fun k : Fin (K+1) → ℤ =>
  e (-a*∑ p : Fin (K+1), (k p:ℝ)*Real.log (p.val:ℝ))
let τ := fun (l : ℕ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) =>
  x p - (l:ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)
let phase := fun (k : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) =>
  e (-2*Real.pi*(∑ p, (k p:ℝ)*x p))
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
let V := fun (j : ℕ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) =>
  Real.exp (s*Φ x/2)*U j x p
let D := fun k : Fin (K+1) → ℤ =>
  ∑ j ∈ J, ∑ p : Fin (K+1), ‖∫ x in B, (V j x p:ℂ)*phase k x‖^2
let W := fun (r : ℕ) => ∑ j ∈ J, ∑ p : Fin (K+1),
  ∫ x in B, (∑ l ∈ Finset.range r, (V j (τ l x) p - (∫ y in B, V j y p)))^2
let small := fun C : ℝ => ∀ r : ℕ, 1 ≤ r → r ≤ K-2 →
  ∀ E : Finset (Fin (K+1) → ℤ), (∀ k ∈ E, k ≠ 0 ∧ (r:ℝ)*‖1-rot k‖ ≤ 1) →
    (r:ℝ)*(∑ k ∈ E, D k) ≤ C*T s A
let orbit := fun C : ℝ => ∀ r : ℕ, 1 ≤ r → r ≤ K-2 → W r ≤ C*r*T s A
∀ C : ℝ, 0 ≤ C →
 (orbit C → small (4*C)) ∧ (small C → orbit (64*(C+1)))) := by
  obtain ⟨K₀,h₀⟩ := Filter.eventually_atTop.mp
    ((Mesh12.setup.and Mesh12.big_primes).and (Filter.eventually_ge_atTop 1000))
  refine ⟨max K₀ 1000, by omega, ?_⟩
  intro K t hK ht l hfloor G hG hd θ v a R e F Y g L J c h w W X Φ B D U weak A T z τ phase hw s hs hmax V E O small orbit C hc
  obtain ⟨⟨hsetup,hP⟩,hk⟩ := h₀ K (by omega)
  have hlog : SM23.IsLogGamma G := ⟨hG,hd⟩
  obtain ⟨ha,hL,⟨Q,hQ,hDQ,hdom⟩,hcen⟩ := hsetup t ht hfloor G hlog
  obtain ⟨b,hb,hel⟩ := Mesh12.ellipses K hk hP G
  have hsmall : Mesh12.Small (Mesh12.box t l) (Mesh12.Y G K) :=
    Mesh12.ellipse_small hb (Mesh12.ellipse_characteristic b hb) (fun u _ => hel u)
  have hcont (j : ℕ) (hj : j ∈ J) : ContinuousOn (fun x => X x j) B := by
    obtain ⟨hl,hr⟩ := hcen j hj
    obtain ⟨hB,htest,he⟩ := Mesh12.window ha hL hl hr
    have hX := (Mesh12.Jensen.trace_control hB hDQ
      (Mesh12.regular K hk G hlog Q hQ hdom) hsmall htest).1
    have eq : (fun x => X x j) = (fun x => Mesh12.Jensen.rate (Mesh12.box t l)
        (Mesh12.w a (c j) L) (Mesh12.Y G K x)) := by
      funext x
      exact congrArg (fun u : ℂ => ‖u‖^2) (he (Mesh12.Y G K x))
    rw [eq]
    exact hX.norm.pow 2
  have hcΦ : ContinuousOn Φ B := continuousOn_finsetSum J hcont
  have hcompact : IsCompact B := isCompact_Icc
  obtain ⟨M,hm⟩ := (hcompact.image_of_continuousOn hcΦ).bddAbove
  have hM : ∀ᵐ x ∂(volume.restrict B), Φ x ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_Icc)] with x hx
    exact hm (Set.mem_image_of_mem Φ hx)
  have hΦ : AEStronglyMeasurable Φ (volume.restrict B) :=
    (memLp_finsetSum J (f := fun j x => X x j) (fun j hj => (hw j hj).1)).aestronglyMeasurable
  have per (x : Fin (K+1) → ℝ) (n : Fin (K+1) → ℤ) :
      X (x + fun i => (n i : ℝ)) = X x := by
    have ff : F (x + fun i => (n i : ℝ)) = F x := by
      funext u
      apply Finset.sum_congr rfl
      intro m _
      exact congrArg (fun y : ℂ => y * (m:ℂ)^(-1/2-Complex.I*u))
        (periodic (fun p : Fin (K+1) => m.factorization p.val) (fun p => K < p.val^2) x n)
    have yy : Y (x + fun i => (n i : ℝ)) = Y x := by unfold Y; rw [ff]
    unfold X
    rw [yy]
  have vp (j : ℕ) (p : Fin (K+1)) (x : Fin (K+1) → ℝ) (n : Fin (K+1) → ℤ) :
      V j (x + fun i => (n i : ℝ)) p = V j x p := by
    have u : U j (x + fun i => (n i : ℝ)) p = U j x p :=
      derivative_period (fun y => X y j) _ (fun y => congrFun (per y n) j) p x
    unfold V Φ
    rw [u, per]
  have spec (j : ℕ) (hj : j ∈ J) (p : Fin (K+1)) (r : ℕ) :=
    real_orbit (fun x => V j x p) (weighted hs hΦ hM ((hw j hj).2 p).1)
      (vp j p) a (fun p => Real.log (p.val:ℝ)) r
  have mass : HasSum E (T s A) := by
    have q := weighted_energy (J ×ˢ (Finset.univ : Finset (Fin (K+1)))) hs hΦ hM
      (fun i x => U i.1 x i.2) (fun i hi => ((hw i.1 (Finset.mem_product.mp hi).1).2 i.2).1)
    simp only [Finset.sum_product] at q
    unfold T A
    rw [← q]
    exact hasSum_sum fun j hj => hasSum_sum fun p _ => (spec j hj p 0).1
  have hz (k) : ‖z k‖ = 1 := by
    have hn (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
    exact hn _
  have hE (k) : 0 ≤ E k := by unfold E; positivity
  apply transfer hz hE mass (K-2) O _ C hc
  intro r _ _
  have H := hasSum_sum (s := J) fun j hj => hasSum_sum (s := Finset.univ)
    fun p _ => (spec j hj p r).2
  convert H using 1
  funext k
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, E, Finset.mul_sum, S, z, e, phase, B]
