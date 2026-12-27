import Conjectures.Erdos.P787.Bohr
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-
Ported selections from Left to Solve, Open Math Agents, Erdos787.erdos_787.variants.beker.
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/Erdos787.erdos_787.variants.beker.lean
Git blob 535f8227dbccbcd6f847cbb52f98db05e46fe88d.
Based on the earlier Beker formalization by @aliuyar1234, PR 67851,
including the Kelley-Meka work, plby/lean-proofs, LeanAPAP and AddCombi.
Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache License 2.0.
Changes by @NianSi-AI with Codex: selected lemmas, removed problem dependency,
adjusted imports and visibility, adapted for toolchain 4.36.0.
-/
namespace Erdos787Beker
open Finset
open scoped BigOperators Pointwise NNReal
open scoped ComplexConjugate ZMod
noncomputable def smoothedPairing {G : Type*} [AddCommGroup G] [Fintype G] (w g f : G → ℝ) (b : G) : ℝ :=
  ∑ z, w z * ∑ y, g y * f (y + z - b)

noncomputable def smoothMass {G : Type*} [Fintype G] [AddCommGroup G] (u w : G → ℝ) : ℕ → G → ℝ
  | 0 => w
  | r + 1 => massConv u (smoothMass u w r)

theorem smoothed_pairing_variation {P : ℕ} [NeZero P] (A B X : Finset (ZMod P)) (w : ZMod P → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) (r : ℕ) (t : ZMod P) {ν : ℝ} (hν : 0 ≤ ν)
    (hphase : ∀ k : ZMod P, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass X x : ℂ)) k‖ → ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν) :
    let F := smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
    |F t - F 0| ≤ (ν + 2 * (1 / 2 : ℝ) ^ r) / Real.sqrt ((A.card : ℝ) * B.card) := by
  classical
  dsimp only
  let χ := ZMod.stdAddChar (N := P)
  have hdft_conv (f g : ZMod P → ℝ) (k : ZMod P) :
      ZMod.dft (fun x => (massConv f g x : ℂ)) k = ZMod.dft (fun x => (f x : ℂ)) k * ZMod.dft (fun x => (g x : ℂ)) k := by
    simp only [ZMod.dft_apply, massConv, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_; rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => by
      change χ (-(x * k)) * ((f (x - y) : ℂ) * (g y : ℂ)) = χ (-((x - y) * k)) * (f (x - y) : ℂ) * (χ (-(y * k)) * (g y : ℂ))
      rw [show -(x * k) = -((x - y) * k) + -(y * k) by ring, AddChar.map_add_eq_mul]; ring
  have hdft_sm (u w' : ZMod P → ℝ) (n : ℕ) (k : ZMod P) :
      ZMod.dft (fun x => (smoothMass u w' n x : ℂ)) k = ZMod.dft (fun x => (u x : ℂ)) k ^ n * ZMod.dft (fun x => (w' x : ℂ)) k := by
    induction n with
    | zero => simp [smoothMass]
    | succ n ih => rw [smoothMass, hdft_conv, ih, pow_succ]; ring
  have hdft_prob (u : ZMod P → ℝ) (hu : ∀ z, 0 ≤ u z) (hu1 : ∑ z, u z = 1) (k : ZMod P) :
      ‖ZMod.dft (fun x => (u x : ℂ)) k‖ ≤ 1 := by
    rw [ZMod.dft_apply]
    exact (norm_sum_le _ _).trans (by simp only [norm_smul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu _), hu1, le_refl])
  have hparseval (f : ZMod P → ℂ) : ∑ k, ‖ZMod.dft f k‖ ^ 2 = (P : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    have inv (x : ZMod P) : ∑ k, χ (k * x) * ZMod.dft f k = (P : ℂ) * f x := by
      have hx := congrFun (ZMod.dft.symm_apply_apply f) x
      rw [ZMod.invDFT_apply, smul_eq_mul] at hx; simp only [smul_eq_mul] at hx
      exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (NeZero.ne P))).mp hx
    have adj (x : ZMod P) : ∑ k, χ (-(x * k)) * conj (ZMod.dft f k) = (P : ℂ) * conj (f x) := by
      simpa only [map_sum, map_mul, map_natCast, ← AddChar.map_neg_eq_conj, mul_comm _ x] using congrArg (starRingEnd ℂ) (inv x)
    have heq : ∑ k, ZMod.dft f k * conj (ZMod.dft f k) = (P : ℂ) * ∑ x, f x * conj (f x) :=
      calc _ = ∑ k, ∑ x, f x * (χ (-(x * k)) * conj (ZMod.dft f k)) := sum_congr rfl fun k _ => by
            conv_lhs => lhs; rw [show ZMod.dft f k = ∑ x, χ (-(x * k)) * f x by simp [χ, ZMod.dft_apply]]
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_comm, mul_sum]; exact sum_congr rfl fun x _ => by rw [← mul_sum, adj]; ring
    simpa only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_inj] using heq
  have hen (S : Finset (ZMod P)) : ∑ k, ‖ZMod.dft (fun x => (uniformMass S x : ℂ)) k‖ ^ 2 = (P : ℝ) / S.card := by
    rw [hparseval, div_eq_mul_inv]; congr 1
    by_cases h : S.Nonempty
    · simp [uniformMass, h.card_ne_zero, sq]
    · simp [not_nonempty_iff_eq_empty.mp h, uniformMass]
  let U := fun k => ZMod.dft (fun x => (uniformMass X x : ℂ)) k
  let F := fun k => ZMod.dft (fun x => (uniformMass (-A) x : ℂ)) k *
    ZMod.dft (fun x => (uniformMass B x : ℂ)) k * ZMod.dft (fun x => (w x : ℂ)) k
  let f := smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
  have hpair : f = massConv (massConv (fun x => uniformMass (-A) x) (uniformMass B)) (smoothMass (uniformMass X) w r) := by
    funext x; unfold f smoothedPairing massConv
    refine sum_congr rfl fun z _ => ?_; rw [mul_comm]; congr 1
    refine sum_congr rfl fun y _ => ?_; rw [mul_comm]; congr 1
    simp [uniformMass, show -(x - z - y) = y + z - x by abel]
  have hcoeff : ZMod.dft (fun x => (f x : ℂ)) = fun k => U k ^ r * F k := by
    funext k; rw [hpair, hdft_conv, hdft_conv, hdft_sm]; dsimp only [U, F]; ring
  have hinv := congrArg ZMod.dft.symm hcoeff; rw [ZMod.dft.symm_apply_apply] at hinv
  have hU1 (k : ZMod P) : ‖U k‖ ≤ 1 := by
    by_cases h : X.Nonempty
    · exact hdft_prob _ (uniformMass_nonneg X) (sum_uniformMass h) k
    · simp [U, not_nonempty_iff_eq_empty.mp h, uniformMass, ZMod.dft_apply]
  have hdiff : |f t - f 0| ≤ (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * ∑ k, ‖F k‖) := by
    have h1 : ‖ZMod.dft.symm (fun k => U k ^ r * F k) (0 + t) - ZMod.dft.symm (fun k => U k ^ r * F k) 0‖ ≤
        (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * ∑ k, ‖F k‖) := by
      simp only [ZMod.invDFT_apply, smul_eq_mul, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans_eq (mul_sum ..).symm)) (by positivity)
      rw [mul_add, AddChar.map_add_eq_mul, show χ (k * 0) * χ (k * t) * (U k ^ r * F k) - χ (k * 0) * (U k ^ r * F k) =
        χ (k * 0) * (χ (k * t) - 1) * U k ^ r * F k by ring]
      simp only [norm_mul, norm_pow, AddChar.norm_apply, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases h : 1 / 2 ≤ ‖U k‖
      · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hU1 k))).trans ((hphase k h).trans (le_add_of_nonneg_right (by positivity)))
      · have hc : ‖χ (k * t) - 1‖ ≤ 2 := by have := norm_sub_le (χ (k * t)) 1; rw [AddChar.norm_apply, norm_one] at this; linarith
        exact (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) r) (by positivity) (by norm_num)).trans (by linarith)
    simpa only [← hinv, zero_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h1
  have hmass : ∑ k, ‖F k‖ ≤ Real.sqrt ((P : ℝ) / A.card) * Real.sqrt ((P : ℝ) / B.card) := by
    refine (sum_le_sum fun k _ => by simp only [F, norm_mul]; exact mul_le_of_le_one_right (by positivity) (hdft_prob w hw hw1 k)).trans ?_
    simpa only [hen, card_neg] using Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun k => ‖ZMod.dft (fun x => (uniformMass (-A) x : ℂ)) k‖)
      (fun k => ‖ZMod.dft (fun x => (uniformMass B x : ℂ)) k‖)
  calc |f t - f 0| ≤ (P : ℝ)⁻¹ * ((ν + 2 * (1 / 2 : ℝ) ^ r) * (Real.sqrt ((P : ℝ) / A.card) * Real.sqrt ((P : ℝ) / B.card))) := hdiff.trans (by gcongr)
    _ = _ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc _ = ((P : ℝ)⁻¹ * Real.sqrt P ^ 2) * ((ν + 2 * (1 * 2⁻¹ : ℝ) ^ r) * ((Real.sqrt B.card)⁻¹ * (Real.sqrt A.card)⁻¹)) := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ hP, one_mul]

lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have anti {f f' : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (f' u) u) (h : ∀ u ≥ 0, f' u ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
      f t ≤ f 0 :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; exact h u (interior_subset hu)) Set.self_mem_Ici ht ht
  have h1 (u : ℝ) (hu : 0 ≤ u) : Real.sinh u - u * Real.cosh u ≤ 0 := by
    simpa using anti (fun y => ((Real.hasDerivAt_sinh y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y))).congr_deriv (by simp))
      (fun y hy => neg_nonpos.mpr (mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy))) hu
  have h2 : Real.exp (-(|x| ^ 2 / 2)) * Real.cosh |x| ≤ 1 := by
    have hd2 (y : ℝ) : HasDerivAt (fun z => Real.exp (-(z ^ 2 / 2)) * Real.cosh z)
        (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
      have hp : HasDerivAt (fun z => -(z ^ 2 / 2)) (-y) y :=
        (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by simp)
      exact (hp.exp.mul (Real.hasDerivAt_cosh y)).congr_deriv (by ring)
    simpa using anti hd2 (fun y hy => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h1 y hy)) (abs_nonneg x)
  rw [sq_abs, Real.cosh_abs, Real.exp_neg] at h2
  exact ((inv_mul_le_iff₀ (Real.exp_pos _)).mp h2).trans_eq (mul_one _)

lemma norm_one_sub_mul_le {a b : ℂ} (ha : ‖a‖ = 1) : ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  have h : 1 - a * b = (1 - a) + a * (1 - b) := by ring
  simpa [h, norm_mul, ha] using norm_add_le (1 - a) (a * (1 - b))

lemma norm_one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ = 1) :
    ‖1 - ∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖1 - f i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (norm_one_sub_mul_le (hf a (mem_insert_self a s))).trans
      (add_le_add_right (ih fun i hi => hf i (mem_insert_of_mem hi)) _)

lemma rademacher_even_moment {k : ℕ} (a : Fin k → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ σ : Fin k → Bool, (∑ i, (if σ i then (1 : ℝ) else -1) * a i) ^ (2 * m)) / (2 ^ k : ℝ) ≤
      2 * (2 * Real.exp 1 * m) ^ m * (∑ i, a i ^ 2) ^ m := by
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  let V : ℝ := ∑ i, a i ^ 2
  by_cases hV0 : V = 0
  · have ha0 (i : Fin k) : a i = 0 := sq_eq_zero_iff.mp (le_antisymm
      (hV0 ▸ single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))
    simp [ha0, show 2 * m ≠ 0 by omega, show m ≠ 0 by omega]
  have hVpos : 0 < V := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hV0)
  let lam : ℝ := Real.sqrt (2 * m / V)
  have hlam_sq : lam ^ 2 = 2 * m / V := Real.sq_sqrt (by positivity)
  have hmgf (t : ℝ) : (∑ σ : Fin k → Bool, Real.exp (t * ∑ i, sgn (σ i) * a i)) / (2 ^ k : ℝ) =
      ∏ i : Fin k, Real.cosh (t * a i) := by
    have hprod : ∑ σ : Fin k → Bool, Real.exp (t * ∑ i, sgn (σ i) * a i) =
        ∏ i : Fin k, (Real.exp (t * a i) + Real.exp (-(t * a i))) := by
      simp_rw [mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum (fun i b => Real.exp (t * (sgn b * a i)))]
      exact prod_congr rfl fun i _ => by simp [sgn]
    rw [hprod, show (2 ^ k : ℝ) = ∏ _i : Fin k, (2 : ℝ) by simp, ← prod_div_distrib]
    exact prod_congr rfl fun i _ => (Real.cosh_eq _).symm
  have hcosh : ∏ i : Fin k, Real.cosh (lam * a i) ≤ Real.exp m := by
    calc ∏ i : Fin k, Real.cosh (lam * a i)
        ≤ ∏ i : Fin k, Real.exp ((lam * a i) ^ 2 / 2) :=
          prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) fun _ _ => cosh_le_exp_half_sq _
      _ = Real.exp (∑ i : Fin k, (lam * a i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp m := by
          congr 1
          have : ∑ i : Fin k, (lam * a i) ^ 2 / 2 = lam ^ 2 / 2 * V := by
            simp only [V, mul_pow, mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, hlam_sq]; field_simp
  have hsum : lam ^ (2 * m) * ((∑ σ : Fin k → Bool, (∑ i, sgn (σ i) * a i) ^ (2 * m)) / (2 ^ k : ℝ)) ≤
      2 * ((2 * m).factorial : ℝ) * Real.exp m := by
    rw [← mul_div_assoc, mul_sum]; simp_rw [← mul_pow]
    calc (∑ σ : Fin k → Bool, (lam * ∑ i, sgn (σ i) * a i) ^ (2 * m)) / (2 ^ k : ℝ)
        ≤ (∑ σ : Fin k → Bool, ((2 * m).factorial : ℝ) *
            (Real.exp (lam * ∑ i, sgn (σ i) * a i) + Real.exp ((-lam) * ∑ i, sgn (σ i) * a i))) / (2 ^ k : ℝ) := by
          gcongr with σ
          set u := lam * ∑ i, sgn (σ i) * a i
          have hp := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))).mp
            ((single_le_sum (f := fun i => |u| ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
              (mem_range.mpr (Nat.lt_succ_self _))).trans (Real.sum_le_exp_of_nonneg (abs_nonneg u) _))).trans_eq (mul_comm _ _)
          rw [(even_two_mul m).pow_abs] at hp
          refine hp.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          rw [show (-lam) * ∑ i, sgn (σ i) * a i = -u by simp only [u]; ring]
          rcases le_or_gt 0 u with hu | hu
          · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
          · rw [abs_of_neg hu]; linarith [Real.exp_pos u]
      _ = ((2 * m).factorial : ℝ) * (2 * ∏ i : Fin k, Real.cosh (lam * a i)) := by
          rw [← mul_sum, sum_add_distrib, mul_div_assoc, add_div, hmgf lam, hmgf (-lam)]
          simp_rw [neg_mul, Real.cosh_neg]; ring
      _ ≤ 2 * ((2 * m).factorial : ℝ) * Real.exp m := by nlinarith [hcosh, Nat.cast_nonneg (α := ℝ) (2 * m).factorial]
  rw [pow_mul, hlam_sq] at hsum
  have hfac : ((2 * m).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow (2 * m))
  refine le_of_mul_le_mul_left (hsum.trans ?_) (by positivity : 0 < (2 * (m : ℝ) / V) ^ m)
  calc 2 * ((2 * m).factorial : ℝ) * Real.exp m
      ≤ 2 * (2 * (m : ℝ)) ^ (2 * m) * Real.exp m := by gcongr
    _ = (2 * (m : ℝ) / V) ^ m * (2 * (2 * Real.exp 1 * m) ^ m * V ^ m) := by
        rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one],
          div_pow, show (2 * (m : ℝ)) ^ (2 * m) = (2 * (m : ℝ)) ^ m * (2 * (m : ℝ)) ^ m by rw [← pow_add, ← two_mul],
          show (2 * Real.exp 1 * (m : ℝ)) ^ m = (2 * (m : ℝ)) ^ m * Real.exp 1 ^ m by rw [← mul_pow]; congr 1; ring]
        field_simp [hVpos.ne']

lemma avg_pow_even_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (m : ℕ) :
    ((∑ i ∈ s, f i) / s.card) ^ (2 * m) ≤ (∑ i ∈ s, f i ^ (2 * m)) / s.card := by
  have hj := (convexOn_pow (2 * m)).map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
    (p := fun i => |f i|) (fun _ _ => by positivity) (by simp [hs.card_ne_zero]) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, (even_two_mul m).pow_abs] at hj
  rw [← mul_sum, ← mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
  refine (le_trans ?_ hj)
  rw [← (even_two_mul m).pow_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [abs_div, abs_of_pos (a := (s.card : ℝ)) (Nat.cast_pos.mpr hs.card_pos)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma empirical_indicator_moment {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Finset G) (hA : A.Nonempty) (f : G → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let Ak := Fintype.piFinset (fun _ : Fin k => A)
    let μ := (∑ a ∈ A, f a) / A.card
    (∑ t ∈ Ak, ((∑ i : Fin k, f (t i)) / k - μ) ^ (2 * m)) / (Ak.card : ℝ) ≤
      2 * (4 * Real.exp 1 * m / k) ^ m * μ := by
  intro Ak μ
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hAk_card : (Ak.card : ℝ) = (A.card : ℝ) ^ k := by simp [Ak]
  have hAk_ne : Ak.Nonempty := card_pos.mp (by simp [Ak, pow_pos hA.card_pos])
  have hAk_pos : (0 : ℝ) < Ak.card := Nat.cast_pos.mpr hAk_ne.card_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have havg_coord (i : Fin k) : (∑ t' ∈ Ak, f (t' i)) / Ak.card = μ := by
    have hsum : ∑ t' ∈ Ak, f (t' i) = (A.card : ℝ) ^ (k - 1) * ∑ a ∈ A, f a := by
      have hp := (Fintype.prod_sum fun j : Fin k => fun a : G => if a ∈ A then (if j = i then f a else 1) else 0).symm
      have hrhs : ∏ j : Fin k, ∑ a : G, (if a ∈ A then (if j = i then f a else 1) else 0) =
          (A.card : ℝ) ^ (k - 1) * ∑ a ∈ A, f a := by
        rw [← mul_prod_erase _ _ (mem_univ i), mul_comm]
        congr 1
        · calc ∏ j ∈ univ.erase i, ∑ a : G, (if a ∈ A then (if j = i then f a else 1) else 0)
              = ∏ _j ∈ univ.erase i, (A.card : ℝ) := prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
            _ = (A.card : ℝ) ^ (k - 1) := by simp [card_erase_of_mem]
        · simp [sum_ite_mem]
      rw [← hrhs, ← hp]; symm
      refine (sum_subset (subset_univ Ak) fun t _ ht => ?_).symm.trans (sum_congr rfl fun t ht => ?_)
      · have : ∃ j : Fin k, t j ∉ A := by by_contra hall; push Not at hall; exact ht (Fintype.mem_piFinset.mpr hall)
        obtain ⟨j, hj⟩ := this; exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
      · rw [prod_eq_single i (fun j _ hj => by simp [Fintype.mem_piFinset.mp ht j, hj]) (fun h => (h (mem_univ i)).elim)]
        simp [Fintype.mem_piFinset.mp ht i]
    rw [hsum, hAk_card, show (A.card : ℝ) ^ k = (A.card : ℝ) ^ (k - 1) * A.card by rw [← pow_succ, Nat.sub_add_cancel hk]]
    dsimp [μ]; field_simp [hAc.ne']
  have hsymm (t : Fin k → G) : (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) ≤
      (∑ t' ∈ Ak, (∑ i : Fin k, (f (t i) - f (t' i))) ^ (2 * m)) / Ak.card := by
    have hmean : ∑ i : Fin k, (f (t i) - μ) = (∑ t' ∈ Ak, ∑ i : Fin k, (f (t i) - f (t' i))) / Ak.card := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun i _ => by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hAk_pos.ne', havg_coord i]
    rw [hmean]; exact avg_pow_even_le Ak hAk_ne _ m
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  have hsign (σ : Fin k → Bool) :
      ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) =
      ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, sgn (σ i) * (f (p.1 i) - f (p.2 i))) ^ (2 * m) := by
    let sw (p : (Fin k → G) × (Fin k → G)) :=
      (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
    have hmem : ∀ p ∈ Ak ×ˢ Ak, sw p ∈ Ak ×ˢ Ak := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
      · dsimp [sw]; split_ifs; exact Fintype.mem_piFinset.mp h1 i; exact Fintype.mem_piFinset.mp h2 i
      · dsimp [sw]; split_ifs; exact Fintype.mem_piFinset.mp h2 i; exact Fintype.mem_piFinset.mp h1 i
    have hinv (p) : sw (sw p) = p := by ext i <;> (dsimp [sw]; cases σ i <;> rfl)
    refine sum_bij (fun p _ => sw p) hmem (fun _ _ _ _ h => by simpa [hinv] using congrArg sw h)
      (fun p hp => ⟨sw p, hmem p hp, hinv p⟩) fun p _ => by
        congr 1; exact sum_congr rfl fun i _ => by dsimp [sw, sgn]; cases σ i <;> simp [neg_sub]
  have h1 : ∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) ≤
      (∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / Ak.card := by
    rw [sum_product, sum_div]; exact sum_le_sum fun t _ => hsymm t
  have h2 : ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) ≤
      2 * (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ (m - 1) *
        ∑ p ∈ Ak ×ˢ Ak, ∑ i : Fin k, (f (p.1 i) + f (p.2 i)) := by
    have havg : ∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m) =
        ∑ p ∈ Ak ×ˢ Ak, (∑ σ : Fin k → Bool, (∑ i, sgn (σ i) * (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / (2 ^ k : ℝ) := by
      rw [← sum_div, sum_comm]; simp_rw [← hsign, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity : (2 ^ k : ℝ) ≠ 0)]
    rw [havg, mul_sum]
    refine sum_le_sum fun p _ => (rademacher_even_moment (fun i => f (p.1 i) - f (p.2 i)) hm).trans ?_
    rw [mul_assoc (2 * (2 * Real.exp 1 * m) ^ m)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set S := ∑ i : Fin k, (f (p.1 i) + f (p.2 i))
    have hsq : ∑ i : Fin k, (f (p.1 i) - f (p.2 i)) ^ 2 ≤ S :=
      sum_le_sum fun i _ => by nlinarith [hf0 (p.1 i), hf1 (p.1 i), hf0 (p.2 i), hf1 (p.2 i)]
    have hS_le : S ≤ 2 * k := (sum_le_sum (g := fun _ => (2 : ℝ)) fun i _ => by linarith [hf1 (p.1 i), hf1 (p.2 i)]).trans (by simp [mul_comm])
    calc (∑ i : Fin k, (f (p.1 i) - f (p.2 i)) ^ 2) ^ m
        ≤ S ^ m := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hsq m
      _ = S ^ (m - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ (2 * k : ℝ) ^ (m - 1) * S := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun _ _ => add_nonneg (hf0 _) (hf0 _)) hS_le _)
          (sum_nonneg fun _ _ => add_nonneg (hf0 _) (hf0 _))
  have hsum_Ak : ∑ t ∈ Ak, ∑ i : Fin k, f (t i) = k * μ * Ak.card := by
    rw [sum_comm]; simp_rw [show ∀ i : Fin k, ∑ t ∈ Ak, f (t i) = μ * Ak.card from fun i =>
      (div_eq_iff hAk_pos.ne').mp (havg_coord i)]
    simp; ring
  have h4 : ∑ p ∈ Ak ×ˢ Ak, ∑ i : Fin k, (f (p.1 i) + f (p.2 i)) = 2 * k * μ * (Ak.card : ℝ) ^ 2 := by
    rw [sum_product]; simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, hsum_Ak]
    rw [← mul_sum, hsum_Ak]; ring
  have hrew (t : Fin k → G) : ((∑ i : Fin k, f (t i)) / k - μ) ^ (2 * m) =
      (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m) / (k : ℝ) ^ (2 * m) := by
    rw [← div_pow]; congr 1
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hk_pos.ne']
  simp_rw [hrew]; rw [← sum_div, div_right_comm]
  have htot : (∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m)) / Ak.card ≤ 2 * (4 * Real.exp 1 * m * k) ^ m * μ := by
    calc (∑ t ∈ Ak, (∑ i : Fin k, (f (t i) - μ)) ^ (2 * m)) / Ak.card
        ≤ (∑ p ∈ Ak ×ˢ Ak, (∑ i : Fin k, (f (p.1 i) - f (p.2 i))) ^ (2 * m)) / (Ak.card : ℝ) ^ 2 := by
          rw [sq, ← div_div]; exact div_le_div_of_nonneg_right h1 hAk_pos.le
      _ ≤ 2 * (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ (m - 1) * (2 * k * μ) := by
          rw [div_le_iff₀ (sq_pos_of_pos hAk_pos)]; exact h2.trans_eq (by rw [h4]; ring)
      _ = 2 * (4 * Real.exp 1 * m * k) ^ m * μ := by
          have hp : (2 * k : ℝ) ^ (m - 1) * (2 * k) = (2 * k : ℝ) ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
          have hm' : (2 * Real.exp 1 * m) ^ m * (2 * k : ℝ) ^ m = (4 * Real.exp 1 * m * k) ^ m := by rw [← mul_pow]; congr 1; ring
          linear_combination 2 * (2 * Real.exp 1 * m) ^ m * μ * hp + 2 * μ * hm'
  calc _ ≤ (2 * (4 * Real.exp 1 * m * k) ^ m * μ) / (k : ℝ) ^ (2 * m) := by gcongr
    _ = 2 * (4 * Real.exp 1 * m / k) ^ m * μ := by
        rw [div_pow, mul_pow, show (k : ℝ) ^ (2 * m) = (k : ℝ) ^ m * (k : ℝ) ^ m by rw [← pow_add, ← two_mul]]
        field_simp [hk_pos.ne']

noncomputable def almostPeriodSamples {G : Type*} (B C : Finset G) (ε : ℝ) (r : ℕ) : ℕ :=
  ⌈64 * (⌈1 + Real.log (min 1 ((C.card : ℝ) / B.card))⁻¹⌉₊ : ℕ) /
    (((ε / r) / Real.exp 1) / 2) ^ 2⌉₊

theorem asymmetric_sampling {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A B C S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hS : S.Nonempty) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hsmall : ((A + S).card : ℝ) ≤ K * A.card) {r : ℕ} (hr : r ≠ 0) :
    ∃ (T : Finset G) (z : G), T ⊆ S ∧ z ∈ T ∧
      (S.card : ℝ) / (2 * K ^ (almostPeriodSamples B C ε r)) ≤ T.card ∧
      let F : G → ℝ := massConv (massConv (uniformMass A) (fun x => if x ∈ B then 1 else 0)) (uniformMass C)
      ∀ x, |smoothMass (uniformMass (-z +ᵥ T)) F r x - F x| ≤ ε := by
  classical
  let indB (x : G) : ℝ := if x ∈ B then 1 else 0
  let g (y : G) : ℝ := massConv (uniformMass A) indB y
  let F (x : G) : ℝ := massConv g (uniformMass C) x
  let q : ℝ := min 1 ((C.card : ℝ) / B.card)
  let m : ℕ := ⌈1 + Real.log q⁻¹⌉₊
  let k : ℕ := almostPeriodSamples B C ε r
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hBc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hCc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hq_pos : 0 < q := lt_min one_pos (by positivity)
  have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    linarith [Real.log_nonneg ((one_le_inv₀ hq_pos).mpr (min_le_left _ _))])).ne'
  have hk_ge : 256 * Real.exp 1 ^ 2 * m / (ε / r) ^ 2 ≤ k :=
    (le_of_eq (by field_simp; ring)).trans (Nat.le_ceil (64 * (m : ℝ) / (((ε / r) / Real.exp 1) / 2) ^ 2))
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_ge
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hk_pos)
  have hBC_le : (B.card : ℝ) / C.card ≤ Real.exp ((m : ℝ) - 1) := by
    have hinv : (B.card : ℝ) / C.card ≤ q⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hq_pos (min_le_right _ _)
    exact hinv.trans (by rw [← Real.exp_log (inv_pos.mpr hq_pos)]; exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (1 + Real.log q⁻¹)]))
  let Ak := Fintype.piFinset (fun _ : Fin k => A)
  have hAk_ne : Ak.Nonempty := card_pos.mp (by simp [Ak, pow_pos hA.card_pos])
  have hAk_pos : (0 : ℝ) < Ak.card := Nat.cast_pos.mpr hAk_ne.card_pos
  have hAk_card : (Ak.card : ℝ) = (A.card : ℝ) ^ k := by simp [Ak]
  let gt (t : Fin k → G) (y : G) : ℝ := (∑ i : Fin k, indB (y - t i)) / k
  let Ft (t : Fin k → G) (x : G) : ℝ := massConv (gt t) (uniformMass C) x
  have hg_eq (y : G) : g y = (∑ a ∈ A, indB (y - a)) / A.card := by
    change ∑ z, uniformMass A (y - z) * indB z = _
    rw [← Fintype.sum_equiv (Equiv.subLeft y) (fun a => uniformMass A a * indB (y - a))
      (fun z => uniformMass A (y - z) * indB z) fun a => by simp [Equiv.subLeft_apply]]
    simp only [uniformMass, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]
  have hg_sum : ∑ y : G, g y = B.card := by
    simp_rw [hg_eq, ← sum_div]; rw [sum_comm]
    have hs (a : G) : ∑ y : G, indB (y - a) = B.card := by
      rw [Fintype.sum_equiv (Equiv.subRight a) (fun y => indB (y - a)) indB fun _ => rfl]; simp [indB]
    simp [hs, hAc.ne']
  let M (t : Fin k → G) : ℝ := (∑ y : G, (gt t y - g y) ^ (2 * m)) / C.card
  have hM_avg : (∑ t ∈ Ak, M t) / Ak.card ≤ (ε / (2 * r)) ^ (2 * m) / 2 := by
    have h1 : (∑ t ∈ Ak, ∑ y : G, (gt t y - g y) ^ (2 * m)) / Ak.card ≤ 2 * (4 * Real.exp 1 * m / k) ^ m * B.card := by
      rw [sum_comm, sum_div, ← hg_sum, mul_sum]
      refine sum_le_sum fun y _ => by
        simpa only [gt, hg_eq] using empirical_indicator_moment A hA (fun a => indB (y - a))
          (fun _ => by dsimp [indB]; split_ifs <;> norm_num) (fun _ => by dsimp [indB]; split_ifs <;> norm_num) hk_ge1 hm_ge1
    have h2 : (∑ t ∈ Ak, M t) / Ak.card ≤ 2 * (4 * Real.exp 1 * m / k) ^ m * ((B.card : ℝ) / C.card) := by
      simp only [M, ← sum_div]; rw [div_right_comm]
      exact (div_le_div_of_nonneg_right h1 hCc.le).trans_eq (by ring)
    refine h2.trans ?_
    have he1 : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcoef : 4 * ((B.card : ℝ) / C.card) ≤ (2 * Real.exp 1) ^ m := by
      calc 4 * ((B.card : ℝ) / C.card) ≤ 2 * Real.exp 1 * Real.exp ((m : ℝ) - 1) :=
            mul_le_mul he1 hBC_le (by positivity) (by positivity)
        _ = 2 * Real.exp 1 ^ m := by rw [mul_assoc, ← Real.exp_add, show 1 + ((m : ℝ) - 1) = m by ring, ← Real.exp_nat_mul, mul_one]
        _ ≤ 2 ^ m * Real.exp 1 ^ m := by gcongr; exact le_self_pow₀ (by norm_num) (by omega)
        _ = (2 * Real.exp 1) ^ m := (mul_pow _ _ _).symm
    have hbase : 8 * Real.exp 1 ^ 2 * m / k ≤ (ε / (2 * r)) ^ 2 := by
      rw [div_le_iff₀ hk_pos]
      nlinarith [(div_le_iff₀ (by positivity : 0 < (ε / r) ^ 2)).mp hk_ge, show (ε / (2 * r)) ^ 2 = (ε / r) ^ 2 / 4 by ring]
    have hf : 2 * (2 * (4 * Real.exp 1 * m / k) ^ m * ((B.card : ℝ) / C.card)) ≤ ((ε / (2 * r)) ^ 2) ^ m :=
      calc _ = (4 * Real.exp 1 * m / k) ^ m * (4 * ((B.card : ℝ) / C.card)) := by ring
        _ ≤ (4 * Real.exp 1 * m / k) ^ m * (2 * Real.exp 1) ^ m := by gcongr
        _ = (8 * Real.exp 1 ^ 2 * m / k) ^ m := by rw [← mul_pow]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase m
    rw [pow_mul]; linarith
  let Good := Ak.filter (fun t => M t ≤ (ε / (2 * r)) ^ (2 * m))
  have hGood_card : (Ak.card : ℝ) / 2 ≤ Good.card := by
    let Bad := Ak \ Good
    have hBad : (Bad.card : ℝ) * (ε / (2 * r)) ^ (2 * m) ≤ ∑ t ∈ Ak, M t := by
      calc _ = ∑ _t ∈ Bad, (ε / (2 * r)) ^ (2 * m) := by simp
        _ ≤ ∑ t ∈ Bad, M t := sum_le_sum fun t ht => by
            have ⟨h1, h2⟩ := mem_sdiff.mp ht; by_contra hlt; push Not at hlt; exact h2 (mem_filter.mpr ⟨h1, hlt.le⟩)
        _ ≤ ∑ t ∈ Ak, M t := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
            div_nonneg (sum_nonneg fun _ _ => (even_two_mul m).pow_nonneg _) hCc.le
    have hsum_le : ∑ t ∈ Ak, M t ≤ (Ak.card : ℝ) * ((ε / (2 * r)) ^ (2 * m) / 2) :=
      ((div_le_iff₀ hAk_pos).mp hM_avg).trans_eq (mul_comm _ _)
    have hp : 0 < (ε / (2 * r)) ^ (2 * m) := by positivity
    have hpart : (Good.card : ℝ) + Bad.card = Ak.card := by
      have h : Bad.card + Good.card = Ak.card := card_sdiff_add_card_eq_card (filter_subset _ Ak)
      exact_mod_cast (by omega : Good.card + Bad.card = Ak.card)
    nlinarith
  have hGood_pt (t : Fin k → G) (ht : t ∈ Good) (x : G) : |Ft t x - F x| ≤ ε / (2 * r) := by
    have hdiff : Ft t x - F x = (∑ c ∈ C, (gt t (x - c) - g (x - c))) / C.card := by
      simp only [Ft, F, massConv, uniformMass, mul_ite, mul_zero, sum_ite_mem, univ_inter,
        ← sum_sub_distrib, ← sub_mul, ← sum_mul, div_eq_mul_inv]
    have hpow : |Ft t x - F x| ^ (2 * m) ≤ (ε / (2 * r)) ^ (2 * m) := by
      rw [(even_two_mul m).pow_abs, hdiff]
      refine ((avg_pow_even_le C hC _ m).trans ?_).trans (mem_filter.mp ht).2
      refine div_le_div_of_nonneg_right ((sum_le_univ_sum_of_nonneg fun _ =>
        (even_two_mul m).pow_nonneg _).trans_eq (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl)) hCc.le
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 * m ≠ 0)]
  let ASk := Fintype.piFinset (fun _ : Fin k => A + S)
  let fib (u : Fin k → G) := S.filter (fun s => (fun i => u i - s) ∈ Good)
  have hfib_sum : ∑ u ∈ ASk, (fib u).card = Good.card * S.card := by
    rw [← card_product, ← card_sigma]
    symm
    refine card_bij (fun p _ => ⟨fun i => p.1 i + p.2, p.2⟩) (fun p hp => by
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i => add_mem_add (Fintype.mem_piFinset.mp (filter_subset _ Ak h1) i) h2,
          mem_filter.mpr ⟨h2, by simpa using h1⟩⟩)
      (fun p₁ _ p₂ _ h => by
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
        have h1 : (fun i => p₁.1 i + p₁.2) = fun i => p₂.1 i + p₂.2 := congrArg Sigma.fst h
        exact Prod.ext (funext fun i => add_right_cancel (b := p₂.2) (by simpa [h2] using congrFun h1 i)) h2)
      (fun q hq => by
        obtain ⟨hsS, hg⟩ := mem_filter.mp (mem_sigma.mp hq).2
        exact ⟨(fun i => q.1 i - q.2, q.2), mem_product.mpr ⟨hg, hsS⟩, by ext <;> simp⟩)
  obtain ⟨u, _, hmax⟩ := exists_max_image ASk (fun u => ((fib u).card : ℝ))
    (card_pos.mp (by simp [ASk, pow_pos (hA.add hS).card_pos]))
  let T := fib u
  have hT_size : (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
    have h1 : (Good.card : ℝ) * S.card ≤ ASk.card * T.card := by
      have hs : ∑ v ∈ ASk, ((fib v).card : ℝ) = Good.card * S.card := by exact_mod_cast hfib_sum
      exact hs.symm.trans_le ((sum_le_sum fun v hv => hmax v hv).trans_eq (by simp [T]))
    have hASk_le : (ASk.card : ℝ) ≤ K ^ k * Ak.card := by
      rw [hAk_card, show (ASk.card : ℝ) = ((A + S).card : ℝ) ^ k by simp [ASk], ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall k
    rw [div_le_iff₀ (by positivity)]
    have h2 : (Ak.card : ℝ) / 2 * S.card ≤ (K ^ k * Ak.card) * T.card :=
      ((mul_le_mul_of_nonneg_right hGood_card hSc.le).trans h1).trans (mul_le_mul_of_nonneg_right hASk_le (Nat.cast_nonneg _))
    exact le_of_mul_le_mul_left (by linarith : Ak.card * S.card ≤ Ak.card * (T.card * (2 * K ^ k))) hAk_pos
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT_size))
  refine ⟨T, z, filter_subset _ S, hz, hT_size, ?_⟩
  have hshift (y : G) (hy : y ∈ -z +ᵥ T) (x : G) : |F (x - y) - F x| ≤ ε / r := by
    obtain ⟨s, hs, rfl⟩ := mem_vadd_finset.mp hy
    have hFrel (w : G) : Ft (fun i => u i - s) w = Ft (fun i => u i - z) (w + (s - z)) := by
      refine sum_congr rfl fun c _ => ?_; congr 1; dsimp [gt]; congr 1
      exact sum_congr rfl fun i _ => by congr 1; abel
    have h1 := hGood_pt _ (mem_filter.mp hs).2 (x - (-z +ᵥ s))
    rw [hFrel, show x - (-z +ᵥ s) + (s - z) = x by simp [vadd_eq_add]; abel, abs_sub_comm] at h1
    linarith [abs_sub_le (F (x - (-z +ᵥ s))) (Ft (fun i => u i - z) x) (F x), hGood_pt _ (mem_filter.mp hz).2 x,
      show ε / (2 * r) + ε / (2 * r) = ε / r by ring]
  have hind (j : ℕ) : ∀ x : G, |smoothMass (uniformMass (-z +ᵥ T)) F j x - F x| ≤ j * (ε / r) := by
    induction j with
    | zero => intro x; simp [smoothMass]
    | succ j ih =>
      intro x; let X := -z +ᵥ T
      have hX_ne : X.Nonempty := ⟨0, mem_vadd_finset.mpr ⟨z, hz, by simp⟩⟩
      have hsum1 : ∑ y : G, uniformMass X y = 1 := by simp [uniformMass, hX_ne.card_ne_zero]
      have hsplit : smoothMass (uniformMass X) F (j + 1) x - F x =
          ∑ y : G, uniformMass X y * ((smoothMass (uniformMass X) F j (x - y) - F (x - y)) + (F (x - y) - F x)) := by
        change (∑ y : G, uniformMass X (x - y) * smoothMass (uniformMass X) F j y) - F x = _
        rw [Fintype.sum_equiv (Equiv.subLeft x) _ (fun y => uniformMass X y * smoothMass (uniformMass X) F j (x - y))
          (fun y => by simp [Equiv.subLeft_apply])]
        conv_lhs => rw [show F x = ∑ y : G, uniformMass X y * F x by rw [← sum_mul, hsum1, one_mul]]
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      calc |∑ y : G, _| ≤ ∑ y : G, |_| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : G, uniformMass X y * ((j : ℝ) * (ε / r) + ε / r) := sum_le_sum fun y _ => by
            by_cases hy : y ∈ X
            · have hu : 0 ≤ uniformMass X y := by simp [uniformMass, hy]
              rw [abs_mul, abs_of_nonneg hu]
              exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (ih (x - y)) (hshift y hy x))) hu
            · simp [uniformMass, hy]
        _ = ((j + 1 : ℕ) : ℝ) * (ε / r) := by rw [← sum_mul, hsum1, one_mul]; push_cast; ring
  exact fun x => (hind r x).trans_eq (mul_div_cancel₀ _ hrp.ne')

private noncomputable def toAddCharacter {G : Type*} [Fintype G] [AddCommGroup G]
    (ψ : AddChar G ℂ) : AddCharacter G := by
  let e := AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)
  have he (u : AddCircle (1 : ℝ)) : e u = AddCircle.toCircle u := AddCircle.homeomorphCircle_apply _ u
  exact
    { toFun := fun x => e.symm ((AddChar.circleEquivComplex.symm ψ) x)
      map_zero' := e.injective (by rw [e.apply_symm_apply, he, AddCircle.toCircle_zero, AddChar.map_zero_eq_one])
      map_add' := fun x y => e.injective (by
        rw [e.apply_symm_apply, he, AddCircle.toCircle_add, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply, AddChar.map_add_eq_mul]) }

lemma norm_one_sub_char_le {G : Type*} [Fintype G] [AddCommGroup G] (ψ : AddChar G ℂ) (x : G) :
    ‖1 - ψ x‖ ≤ 2 * Real.pi * ‖toAddCharacter ψ x‖ := by
  let a := BohrSet.phase (toAddCharacter ψ x)
  have hψ : ψ x = Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    have h1 : (AddCircle.toCircle (toAddCharacter ψ x) : ℂ) = ψ x := by
      have : AddCircle.toCircle (toAddCharacter ψ x) = (AddChar.circleEquivComplex.symm ψ) x := by
        rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0)]; simp [toAddCharacter]
      rw [this]; exact DFunLike.congr_fun (AddChar.circleEquivComplex.apply_symm_apply ψ) x
    rw [← h1, show toAddCharacter ψ x = (a : AddCircle (1 : ℝ)) from (BohrSet.coe_phase _).symm]
    simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1; push_cast; field_simp
  rw [hψ, BohrSet.norm_eq_abs_phase]
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ (2 * Real.pi * |a|) ^ 2 := by
    set θ := 2 * Real.pi * a
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hcos
    have hs : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
    have hth : (2 * Real.pi * |a|) ^ 2 = θ ^ 2 := by simp only [θ, mul_pow, sq_abs]
    rw [hth]; nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  exact le_of_sq_le_sq hsq (by positivity)

private def LocalDissoc {G : Type*} [AddCommGroup G] (B' : Finset G) (Δ : Finset (AddChar G ℂ)) : Prop :=
  ∀ S ⊆ Δ, S.Nonempty → ∀ U ⊆ S, ‖∑ y ∈ B', ((∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ) y‖ ≤ (B'.card : ℝ) / 2

lemma local_chang_card_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (X B' Bplus : Finset G) (hX : X.Nonempty) (hB' : B'.Nonempty) (Δ : Finset (AddChar G ℂ))
    (hspec : ∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖) (hdissoc : LocalDissoc B' Δ)
    (hcov : ∀ x ∈ X, ∀ t : Fin (2 * Δ.card) → G, (∀ i, t i ∈ B') → x - ∑ i, t i ∈ Bplus) :
    Real.exp ((Δ.card : ℝ) / 8) ≤ 2 * (Bplus.card : ℝ) / X.card := by
  classical
  let r := 2 * Δ.card
  let B'r := Fintype.piFinset (fun _ : Fin r => B')
  have hB'c : (0 : ℝ) < B'.card := Nat.cast_pos.mpr hB'.card_pos
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hB'r_card : (B'r.card : ℝ) = (B'.card : ℝ) ^ r := by simp [B'r]
  have hB'r_pos : (0 : ℝ) < B'r.card := by rw [hB'r_card]; positivity
  let h (x : G) : ℝ := (∑ t ∈ B'r, if x - ∑ i, t i ∈ Bplus then (1 : ℝ) else 0) / B'r.card
  have hh_nn (x : G) : 0 ≤ h x := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) hB'r_pos.le
  have hh_one (x : G) (hx : x ∈ X) : h x = 1 := by
    simp only [h]
    rw [sum_congr rfl fun t ht => ite_eq_left (hcov x hx t fun i => Fintype.mem_piFinset.mp ht i),
      sum_const, nsmul_eq_mul, mul_one, div_self hB'r_pos.ne']
  have hh_char (χ : AddChar G ℂ) : ∑ x : G, (h x : ℂ) * χ x =
      (∑ z ∈ Bplus, χ z) * ((∑ y ∈ B', χ y) / (B'.card : ℂ)) ^ r := by
    have h1 (x : G) : (h x : ℂ) * χ x = (∑ t ∈ B'r, (if x - ∑ i, t i ∈ Bplus then (1 : ℂ) else 0) * χ x) / (B'r.card : ℂ) := by
      simp only [h, Complex.ofReal_div, Complex.ofReal_sum, div_mul_eq_mul_div, sum_mul]
      congr 1; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    simp_rw [h1, ← sum_div]; rw [sum_comm]
    have hin (t : Fin r → G) : ∑ x : G, (if x - ∑ i, t i ∈ Bplus then (1 : ℂ) else 0) * χ x =
        (∑ z ∈ Bplus, χ z) * ∏ i : Fin r, χ (t i) := by
      rw [Fintype.sum_equiv (Equiv.subRight (∑ i, t i)) _
        (fun z => (if z ∈ Bplus then (1 : ℂ) else 0) * χ (z + ∑ i, t i))
        fun x => by simp [Equiv.subRight_apply, sub_add_cancel]]
      have hχs (s : Finset (Fin r)) : χ (∑ i ∈ s, t i) = ∏ i ∈ s, χ (t i) := by
        induction s using Finset.induction <;> simp [*, AddChar.map_add_eq_mul]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, AddChar.map_add_eq_mul, hχs, ← sum_mul]
    simp_rw [hin]; rw [← mul_sum]
    have hprod : ∑ t ∈ B'r, ∏ i : Fin r, χ (t i) = (∑ y ∈ B', χ y) ^ r := by
      have hp := (Fintype.prod_sum (fun _ : Fin r => fun y : G => if y ∈ B' then χ y else 0)).symm
      simp only [prod_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter] at hp
      rw [← hp]; symm
      refine (sum_subset (subset_univ B'r) fun t _ ht => ?_).symm.trans (sum_congr rfl fun t ht =>
        prod_congr rfl fun i _ => ite_eq_left (Fintype.mem_piFinset.mp ht i))
      have : ∃ i : Fin r, t i ∉ B' := by by_contra hall; push Not at hall; exact ht (Fintype.mem_piFinset.mpr hall)
      obtain ⟨i, hi⟩ := this; exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
    rw [hprod, show (B'r.card : ℂ) = (B'.card : ℂ) ^ r by exact_mod_cast hB'r_card, mul_div_assoc, div_pow]
  let θ (γ : AddChar G ℂ) : ℂ := let s := ∑ x ∈ X, γ x; if s = 0 then 1 else starRingEnd ℂ s / (‖s‖ : ℂ)
  have hθ_norm (γ : AddChar G ℂ) : ‖θ γ‖ = 1 := by
    dsimp [θ]; split_ifs with hs
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hs), div_self (norm_ne_zero_iff.mpr hs)]
  have hθ_sum (γ : AddChar G ℂ) (hγ : γ ∈ Δ) : (X.card : ℝ) / 2 ≤ ∑ x ∈ X, (θ γ * γ x).re := by
    have hs : ∑ x ∈ X, γ x ≠ 0 := fun h0 => by linarith [hspec γ hγ, h0 ▸ norm_zero (E := ℂ)]
    have heq : ∑ x ∈ X, (θ γ * γ x).re = ‖∑ x ∈ X, γ x‖ := by
      rw [← Complex.re_sum, ← mul_sum]
      simp only [θ, ite_eq_right hs, div_mul_eq_mul_div, Complex.conj_mul', sq]
      rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)), Complex.ofReal_re]
    linarith [hspec γ hγ]
  let c := Real.cosh (1 / 2); let s := Real.sinh (1 / 2) / c
  have hc_pos : 0 < c := Real.cosh_pos _
  have hs_pos : 0 < s := div_pos (Real.sinh_pos_iff.mpr (by norm_num)) hc_pos
  have hs_lt1 : s < 1 := (div_lt_one hc_pos).mpr (by
    linarith [Real.exp_pos (-(1 / 2 : ℝ)), show Real.cosh (1 / 2) - Real.sinh (1 / 2) = Real.exp (-(1 / 2)) by rw [Real.cosh_eq, Real.sinh_eq]; ring])
  let R (x : G) : ℝ := ∏ γ ∈ Δ, (1 + s * (θ γ * γ x).re)
  have habs_re (γ : AddChar G ℂ) (x : G) : |(θ γ * γ x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hθ_norm, AddChar.norm_apply, mul_one])
  have hR_nn (x : G) : 0 ≤ R x := prod_nonneg fun γ _ => by nlinarith [(abs_le.mp (habs_re γ x)).1]
  have hlb : (X.card : ℝ) * Real.exp ((Δ.card : ℝ) / 4) ≤ c ^ Δ.card * ∑ x : G, h x * R x := by
    have havg : (Δ.card : ℝ) / 4 ≤ (X.card : ℝ)⁻¹ * ∑ x ∈ X, (1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re := by
      rw [le_inv_mul_iff₀ hXc, ← mul_sum, sum_comm]
      have := sum_le_sum hθ_sum; simp only [sum_const, nsmul_eq_mul] at this; linarith
    have hj := convexOn_exp.map_sum_le (t := X) (w := fun _ => (X.card : ℝ)⁻¹)
      (p := fun x => (1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re) (fun _ _ => by positivity) (by simp [hX.card_ne_zero]) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj; rw [← mul_sum (s := X) (a := (X.card : ℝ)⁻¹), ← mul_sum (s := X) (a := (X.card : ℝ)⁻¹)] at hj
    have hjen : (X.card : ℝ) * Real.exp ((Δ.card : ℝ) / 4) ≤ ∑ x ∈ X, Real.exp ((1 / 2 : ℝ) * ∑ γ ∈ Δ, (θ γ * γ x).re) :=
      (le_inv_mul_iff₀ hXc).mp ((Real.exp_le_exp.mpr havg).trans hj)
    refine hjen.trans ((sum_le_sum fun x hx => ?_).trans ((mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hh_nn x) (hR_nn x)) (pow_nonneg hc_pos.le _))))
    rw [hh_one x hx, one_mul, mul_sum, Real.exp_sum, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun γ _ => ?_
    set u := (θ γ * γ x).re
    have ⟨h1, h2⟩ := abs_le.mp (habs_re γ x)
    have hc := convexOn_exp.2 (Set.mem_univ (1 / 2 : ℝ)) (Set.mem_univ (-(1 / 2 : ℝ)))
      (show 0 ≤ (1 + u) / 2 by linarith) (show 0 ≤ (1 - u) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    calc Real.exp (1 / 2 * u) = Real.exp ((1 + u) / 2 * (1 / 2) + (1 - u) / 2 * -(1 / 2)) := by ring_nf
      _ ≤ (1 + u) / 2 * Real.exp (1 / 2) + (1 - u) / 2 * Real.exp (-(1 / 2)) := hc
      _ = c * (1 + s * u) := by dsimp [c, s]; rw [Real.cosh_eq, Real.sinh_eq]; field_simp [hc_pos.ne']; ring
  let χs (S U : Finset (AddChar G ℂ)) : AddChar G ℂ := (∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ
  let wt (S U : Finset (AddChar G ℂ)) : ℂ := ((s / 2 : ℝ) : ℂ) ^ S.card * (∏ γ ∈ U, θ γ) * ∏ γ ∈ S \ U, starRingEnd ℂ (θ γ)
  have hub : ∑ x : G, h x * R x ≤ 2 * (Bplus.card : ℝ) := by
    have hR_exp (x : G) : (R x : ℂ) = ∑ S ∈ Δ.powerset, ∑ U ∈ S.powerset, wt S U * χs S U x := by
      have hterm (γ : AddChar G ℂ) : ((1 + s * (θ γ * γ x).re : ℝ) : ℂ) =
          (((s / 2 : ℝ) : ℂ) * θ γ * γ x + ((s / 2 : ℝ) : ℂ) * starRingEnd ℂ (θ γ) * (-γ) x) + 1 := by
        push_cast; rw [Complex.re_eq_add_conj, map_mul, ← AddChar.map_neg_eq_conj, AddChar.neg_apply]; ring
      simp only [R, Complex.ofReal_prod, hterm]; rw [prod_add]
      refine sum_congr rfl fun S _ => ?_; simp only [prod_const_one, mul_one]; rw [prod_add]
      refine sum_congr rfl fun U hU => ?_
      have hcard : U.card + (S \ U).card = S.card := by rw [add_comm]; exact card_sdiff_add_card_eq_card (mem_powerset.mp hU)
      simp only [prod_mul_distrib, prod_const, wt, χs]
      have hneg : ∏ γ ∈ S \ U, (-γ) x = (∏ γ ∈ S \ U, γ x)⁻¹ := by
        rw [← prod_inv_distrib]; exact prod_congr rfl fun _ _ => by rw [AddChar.neg_apply, AddChar.map_neg_eq_inv]
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.sum_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv,
        AddChar.sum_apply, ← hneg, ← hcard, pow_add]; ring
    have hsumC : ((∑ x : G, h x * R x : ℝ) : ℂ) = (Bplus.card : ℂ) +
        ∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, wt S U *
          ((∑ z ∈ Bplus, χs S U z) * ((∑ y ∈ B', χs S U y) / (B'.card : ℂ)) ^ r) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hR_exp, mul_sum]; rw [sum_comm]
      rw [← add_sum_erase _ _ (empty_mem_powerset Δ)]
      congr 1
      · have h0 := hh_char 0; simp [wt, χs] at h0 ⊢
        rw [div_self (Nat.cast_ne_zero.mpr hB'.card_ne_zero : (B'.card : ℂ) ≠ 0), one_pow, mul_one] at h0; exact h0
      · refine sum_congr rfl fun S _ => ?_; rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        rw [← hh_char (χs S U), mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have hnorm : ‖((∑ x : G, h x * R x : ℝ) : ℂ)‖ ≤ 2 * (Bplus.card : ℝ) := by
      rw [hsumC]; refine (norm_add_le _ _).trans ?_; rw [Complex.norm_natCast]
      have h2 : ‖∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, wt S U *
          ((∑ z ∈ Bplus, χs S U z) * ((∑ y ∈ B', χs S U y) / (B'.card : ℂ)) ^ r)‖ ≤ Bplus.card := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ S ∈ Δ.powerset.erase ∅, ‖∑ U ∈ S.powerset, _‖
            ≤ ∑ S ∈ Δ.powerset.erase ∅, ∑ U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r := by
              refine sum_le_sum fun S hS => (norm_sum_le _ _).trans (sum_le_sum fun U hU => ?_)
              simp only [wt, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, hθ_norm,
                Complex.norm_conj, prod_const_one, mul_one, norm_div, Complex.norm_natCast,
                abs_of_pos hs_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hbp : ‖∑ z ∈ Bplus, χs S U z‖ ≤ Bplus.card := (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
              have hbd : ‖∑ y ∈ B', χs S U y‖ / B'.card ≤ 1 / 2 := (div_le_iff₀ hB'c).mpr (by
                simpa [div_eq_inv_mul, mul_comm] using hdissoc S (mem_powerset.mp (mem_of_mem_erase hS))
                  (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS)) U (mem_powerset.mp hU))
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hbp (pow_le_pow_left₀ (by positivity) hbd r) (by positivity) (Nat.cast_nonneg _)) (by positivity)
          _ ≤ ∑ S ∈ Δ.powerset, ∑ _U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity
          _ = (Bplus.card : ℝ) * ((1 + s) ^ Δ.card * (1 / 2 : ℝ) ^ r) := by
              have hin (S : Finset (AddChar G ℂ)) : ∑ _U ∈ S.powerset, (s / 2) ^ S.card * (Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r =
                  s ^ S.card * ((Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r) := by
                rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                have : (2 : ℝ) ^ S.card * (s / 2) ^ S.card = s ^ S.card := by rw [← mul_pow]; congr 1; ring
                linear_combination ((Bplus.card : ℝ) * (1 / 2 : ℝ) ^ r) * this
              rw [sum_congr rfl fun S _ => hin S, ← sum_mul]
              have hp : ∑ S ∈ Δ.powerset, s ^ S.card = (1 + s) ^ Δ.card := by
                simpa [prod_const, add_comm] using (Finset.prod_add (fun _ : AddChar G ℂ => s) (fun _ => (1 : ℝ)) Δ).symm
              rw [hp]; ring
          _ ≤ Bplus.card := by
              refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans_eq (mul_one _)
              calc (1 + s) ^ Δ.card * (1 / 2 : ℝ) ^ r
                  ≤ (2 : ℝ) ^ Δ.card * ((1 / 2 : ℝ) ^ Δ.card) ^ 2 := by
                    rw [show (1 / 2 : ℝ) ^ r = ((1 / 2 : ℝ) ^ Δ.card) ^ 2 by dsimp [r]; rw [mul_comm, pow_mul]]
                    gcongr; linarith
                _ = ((2 * (1 / 2 : ℝ)) ^ Δ.card) * (1 / 2 : ℝ) ^ Δ.card := by rw [mul_pow]; ring
                _ ≤ 1 := by norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => mul_nonneg (hh_nn x) (hR_nn x))] at hnorm
    exact hnorm
  have hc_le : c ^ Δ.card ≤ Real.exp ((Δ.card : ℝ) / 8) :=
    (pow_le_pow_left₀ hc_pos.le (cosh_le_exp_half_sq _) _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hcomb : (X.card : ℝ) * (Real.exp ((Δ.card : ℝ) / 8) * Real.exp ((Δ.card : ℝ) / 8)) ≤
      Real.exp ((Δ.card : ℝ) / 8) * (2 * (Bplus.card : ℝ)) := by
    rw [← Real.exp_add, show (Δ.card : ℝ) / 8 + (Δ.card : ℝ) / 8 = (Δ.card : ℝ) / 4 by ring]
    exact hlb.trans (mul_le_mul hc_le hub (sum_nonneg fun x _ => mul_nonneg (hh_nn x) (hR_nn x)) (Real.exp_pos _).le)
  rw [le_div_iff₀ hXc]
  exact le_of_mul_le_mul_left (by linarith : Real.exp ((Δ.card : ℝ) / 8) * (Real.exp ((Δ.card : ℝ) / 8) * X.card) ≤ _) (Real.exp_pos _)

private noncomputable def spectralDimension {G : Type*} [Fintype G] [AddCommGroup G]
    (B : BohrSet G) (X : Finset G) : ℕ :=
  ⌈8 * (1 + Real.log (2 * B.carrier.card / (X.card : ℝ)))⌉₊ + 1

open scoped Classical in
theorem regular_spectral_refinement {G : Type*} [Fintype G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) (X : Finset G) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (ρ ν : ℝ≥0) (hρ : ρ ≤ 1) (hwidth : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) (hν : ν ≤ 1) :
    ∃ (D : Finset (AddCharacter G)) (R : BohrSet G) (ρ' : ℝ≥0),
      D.card ≤ spectralDimension B X ∧ R.frequencies = B.frequencies ∪ D ∧ R.Regular ∧
      (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (400000 * (max B.rank 1 : ℕ) ^ 2 * (2 * (spectralDimension B X : ℝ≥0) + 1)) ≤ ρ' ∧
      ∀ t ∈ R.carrier, ∀ ψ : AddChar G ℂ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, ψ x‖ → ‖1 - ψ t‖ ≤ ν := by
  classical
  let d : ℝ≥0 := (max B.rank 1 : ℕ); let n := spectralDimension B X
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast le_max_right B.rank 1
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let a : ℝ≥0 := (100 * d * (2 * (n : ℝ≥0) + 1))⁻¹
  obtain ⟨u, hu_lo, hu_hi, hreg'⟩ := (B.dilate a).exists_regular_dilate
  let B' := (B.dilate a).dilate u; let τ : ℝ≥0 := 1 / (100 * d); let Bplus := B.dilate (1 + τ)
  have hBplus : (Bplus.carrier.card : ℝ) ≤ 2 * B.carrier.card := B.card_widen_le_two hB le_rfl
  have hlt_n (Δ : Finset (AddChar G ℂ)) (hsp : ∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖)
      (hdiss : LocalDissoc B'.carrier Δ) : Δ.card < n := by
    by_contra hge; push Not at hge
    obtain ⟨Δ₀, hΔ₀_sub, hΔ₀_card⟩ := exists_subset_card_eq hge
    have hcov : ∀ x ∈ X, ∀ t : Fin (2 * Δ₀.card) → G, (∀ i, t i ∈ B'.carrier) → x - ∑ i, t i ∈ Bplus.carrier := by
      intro x hx t ht; rw [BohrSet.mem_carrier]; intro γ hγ
      have htri : ‖γ (x - ∑ i, t i)‖ ≤ ‖γ x‖ + ∑ i, ‖γ (t i)‖ := by
        rw [map_sub, map_sum]; exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      have hsum_le : ∑ i : Fin (2 * Δ₀.card), ‖γ (t i)‖ ≤ (2 * (n : ℝ)) * ((a * B.width γ : ℝ≥0) : ℝ) := by
        calc _ ≤ ∑ _i : Fin (2 * Δ₀.card), ((u * a * B.width γ : ℝ≥0) : ℝ) := sum_le_sum fun i _ => by
              simpa [B', BohrSet.dilate, mul_assoc] using (B'.mem_carrier (t i)).mp (ht i) γ hγ
          _ = (2 * (n : ℝ)) * ((u * a * B.width γ : ℝ≥0) : ℝ) := by
              rw [sum_const, card_univ, Fintype.card_fin, hΔ₀_card, nsmul_eq_mul]; push_cast; ring
          _ ≤ _ := by
              gcongr; exact_mod_cast (mul_le_of_le_one_left zero_le hu_hi : u * a ≤ a)
      have h2na : (2 * (n : ℝ)) * (a : ℝ) ≤ (τ : ℝ) := by
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
        dsimp [a, τ]; push_cast; rw [one_div, mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hxγ := (B.mem_carrier x).mp (hXB hx) γ hγ
      change ‖γ (x - ∑ i, t i)‖ ≤ (((1 + τ) * B.width γ : ℝ≥0) : ℝ)
      have hm : (2 * (n : ℝ)) * ((a * B.width γ : ℝ≥0) : ℝ) ≤ (τ : ℝ) * (B.width γ : ℝ) := by
        push_cast; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2na (NNReal.coe_nonneg _)
      push_cast; linarith
    have hbd := local_chang_card_bound X B'.carrier Bplus.carrier hX B'.carrier_nonempty Δ₀
      (fun γ hγ => hsp γ (hΔ₀_sub hγ)) (fun S hS hSne U hU => hdiss S (hS.trans hΔ₀_sub) hSne U hU) hcov
    rw [hΔ₀_card] at hbd
    have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have hBc : (0 : ℝ) < B.carrier.card := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
    have hupper : Real.exp ((n : ℝ) / 8) ≤ 4 * (B.carrier.card : ℝ) / X.card :=
      hbd.trans ((div_le_div_iff_of_pos_right hXc).mpr (by linarith))
    have hstrict : 4 * (B.carrier.card : ℝ) / X.card < Real.exp ((n : ℝ) / 8) :=
      calc 4 * (B.carrier.card : ℝ) / X.card = 2 * (2 * (B.carrier.card : ℝ) / X.card) := by ring
        _ < Real.exp 1 * (2 * (B.carrier.card : ℝ) / X.card) := by
            gcongr; linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        _ = Real.exp (1 + Real.log (2 * (B.carrier.card : ℝ) / X.card)) := by rw [Real.exp_add, Real.exp_log (by positivity)]
        _ < Real.exp ((n : ℝ) / 8) := Real.exp_lt_exp.mpr (by
            have := Nat.le_ceil (8 * (1 + Real.log (2 * B.carrier.card / (X.card : ℝ))))
            dsimp [n, spectralDimension]; push_cast; linarith)
    linarith
  let P (k : ℕ) : Prop := ∃ Δ : Finset (AddChar G ℂ), Δ.card = k ∧
    (∀ γ ∈ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖) ∧ LocalDissoc B'.carrier Δ
  let S_k := (range n).filter P
  have hSk_ne : S_k.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ⟨∅, rfl, by simp, fun S hS hSne => by simp [subset_empty.mp hS] at hSne⟩⟩⟩
  obtain ⟨Δ, hΔ_card, hΔ_spec, hΔ_diss⟩ := (mem_filter.mp (max'_mem S_k hSk_ne)).2
  have hΔ_le : Δ.card ≤ n := (hΔ_card.trans_lt (mem_range.mp (mem_filter.mp (max'_mem S_k hSk_ne)).1)).le
  let D := Δ.image toAddCharacter; let σ : ℝ≥0 := ν / (1000 * d); let w : ℝ≥0 := ρ * a * σ / 2
  let base : BohrSet G := ⟨B.frequencies ∪ D, fun _ => w⟩
  obtain ⟨scale, hscale_lo, hscale_hi, hR⟩ := base.exists_regular_dilate
  refine ⟨D, base.dilate scale, scale * w, card_image_le.trans hΔ_le, rfl, hR, fun _ => rfl, ?_, ?_⟩
  · change ρ * ν / (400000 * d ^ 2 * (2 * (n : ℝ≥0) + 1)) ≤ scale * w
    calc _ = (1 / 2 : ℝ≥0) * w := by rw [show w = ρ * a * (ν / (1000 * d)) / 2 from rfl]; dsimp [a]; field_simp; ring
      _ ≤ scale * w := by gcongr
  have hsw : scale * w ≤ w := mul_le_of_le_one_left zero_le hscale_hi
  have hσ_le : σ ≤ 1 / (100 * d) := by
    rw [← NNReal.coe_le_coe]; dsimp [σ]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (ν : ℝ) ≤ 1 by exact_mod_cast hν]
  have hw_phase : 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) ≤ (ν : ℝ) / 2 := by
    have hnw : (n : ℝ) * (w : ℝ) ≤ (ν : ℝ) / 100 := by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hρR : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ
      have hνR : (0 : ℝ) ≤ ν := NNReal.coe_nonneg ν
      have hσR : (σ : ℝ) ≤ ν := by dsimp [σ]; exact div_le_self hνR (by linarith)
      have haR : (a : ℝ) * (100 * (n : ℝ)) ≤ 1 := by
        dsimp [a]; push_cast; rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (n : ℝ) * (w : ℝ) = (n : ℝ) * ((ρ : ℝ) * (a : ℝ) * (σ : ℝ) / 2) := by push_cast [w]; ring
        _ ≤ (n : ℝ) * (1 * (a : ℝ) * (ν : ℝ) / 2) := by gcongr
        _ ≤ (ν : ℝ) / 100 := by nlinarith
    have h1 : (Δ.card : ℝ) * (w : ℝ) ≤ (ν : ℝ) / 100 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ_le) (NNReal.coe_nonneg w)).trans hnw
    nlinarith [Real.pi_lt_four, NNReal.coe_nonneg ν, mul_nonneg (Nat.cast_nonneg (α := ℝ) Δ.card) (NNReal.coe_nonneg w)]
  intro t ht ψ hψ
  have hchar_bd (γ : AddChar G ℂ) (hγ : γ ∈ Δ) : ‖1 - γ t‖ ≤ 2 * Real.pi * (w : ℝ) := by
    have htγ : ‖toAddCharacter γ t‖ ≤ ((scale * w : ℝ≥0) : ℝ) :=
      ((base.dilate scale).mem_carrier t).mp ht _ (mem_union_right _ (mem_image_of_mem _ hγ))
    exact (norm_one_sub_char_le γ t).trans (mul_le_mul_of_nonneg_left (htγ.trans (by exact_mod_cast hsw)) (by positivity))
  by_cases hψΔ : ψ ∈ Δ
  · have h1 : (1 : ℝ) ≤ Δ.card := by exact_mod_cast card_pos.mpr ⟨ψ, hψΔ⟩
    calc ‖1 - ψ t‖ ≤ 2 * Real.pi * (w : ℝ) := hchar_bd ψ hψΔ
      _ ≤ 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (NNReal.coe_nonneg w) h1) (by positivity)
      _ ≤ (ν : ℝ) := by linarith [NNReal.coe_nonneg ν]
  · have hnot_diss : ¬ LocalDissoc B'.carrier (insert ψ Δ) := fun hdiss => by
      have hsp' : ∀ γ ∈ insert ψ Δ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖ := fun γ hγ => by
        rcases mem_insert.mp hγ with rfl | hγ'; exact hψ; exact hΔ_spec γ hγ'
      have hci : (insert ψ Δ).card = S_k.max' hSk_ne + 1 := by rw [card_insert_of_notMem hψΔ, hΔ_card]
      have hmem : S_k.max' hSk_ne + 1 ∈ S_k := mem_filter.mpr ⟨mem_range.mpr (hci ▸ hlt_n _ hsp' hdiss), ⟨_, hci, hsp', hdiss⟩⟩
      exact absurd (le_max' S_k _ hmem) (by omega)
    unfold LocalDissoc at hnot_diss; push Not at hnot_diss
    obtain ⟨S, hS_sub, hS_ne, U, hU_sub, hbig⟩ := hnot_diss
    have hψS : ψ ∈ S := by
      by_contra hnot
      linarith [hΔ_diss S (fun γ hγ => (mem_insert.mp (hS_sub hγ)).resolve_left fun h => hnot (h ▸ hγ)) hS_ne U hU_sub]
    let S' := S.erase ψ
    have hS'Δ : S' ⊆ Δ := fun γ hγ => (mem_insert.mp (hS_sub (mem_of_mem_erase hγ))).resolve_left (ne_of_mem_erase hγ)
    let U' := if ψ ∈ U then U.erase ψ else S' \ U
    have hU'S' : U' ⊆ S' := by dsimp [U']; split_ifs; exact erase_subset_erase ψ hU_sub; exact sdiff_subset
    let χ : AddChar G ℂ := ψ + ((∑ γ ∈ U', γ) - ∑ γ ∈ S' \ U', γ)
    have hχ_big : (B'.carrier.card : ℝ) / 2 < ‖∑ y ∈ B'.carrier, χ y‖ := by
      by_cases hψU : ψ ∈ U
      · have hU'_eq : U' = U.erase ψ := ite_eq_left hψU
        have hdiff_eq : S' \ U' = S \ U := by
          ext γ; simp only [S', hU'_eq, mem_sdiff, mem_erase]
          exact ⟨fun ⟨⟨hne, hγS⟩, hn⟩ => ⟨hγS, fun h => hn ⟨hne, h⟩⟩, fun ⟨hγS, hn⟩ => ⟨⟨fun h => hn (h ▸ hψU), hγS⟩, fun h => hn h.2⟩⟩
        have hχ_eq : χ = (∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ := by
          dsimp [χ]; rw [hdiff_eq, hU'_eq, ← add_sub_assoc, add_sum_erase U (fun γ => γ) hψU]
        rwa [hχ_eq]
      · have hU'_eq : U' = S' \ U := ite_eq_right hψU
        have hdiff_eq : S' \ U' = U := by
          ext γ; simp only [S', hU'_eq, mem_sdiff, mem_erase]
          exact ⟨fun ⟨⟨hne, hγS⟩, hn⟩ => by by_contra h; exact hn ⟨⟨hne, hγS⟩, h⟩,
            fun hγU => ⟨⟨fun e => hψU (e ▸ hγU), hU_sub hγU⟩, fun h => h.2 hγU⟩⟩
        have hSU_eq : (S \ U).erase ψ = S' \ U := by ext γ; simp only [S', mem_erase, mem_sdiff]; tauto
        have hχ_eq : χ = -((∑ γ ∈ U, γ) - ∑ γ ∈ S \ U, γ) := by
          dsimp [χ]; rw [hdiff_eq, hU'_eq, ← hSU_eq, neg_sub, ← add_sub_assoc, add_sum_erase (S \ U) (fun γ => γ) (mem_sdiff.mpr ⟨hψS, hψU⟩)]
        simpa only [hχ_eq, AddChar.neg_apply, AddChar.map_neg_eq_conj, ← map_sum, Complex.norm_conj] using hbig
    have htB' : t ∈ (B'.dilate σ).carrier := by
      rw [BohrSet.mem_carrier]; intro γ hγ
      have htγ : ‖γ t‖ ≤ ((scale * w : ℝ≥0) : ℝ) := ((base.dilate scale).mem_carrier t).mp ht γ (mem_union_left _ hγ)
      refine htγ.trans (NNReal.coe_le_coe.mpr (hsw.trans ?_))
      have hρB := hwidth γ hγ
      change ρ * a * σ / 2 ≤ σ * (u * (a * B.width γ))
      calc ρ * a * σ / 2 = σ * ((1 / 2) * (a * ρ)) := by ring
        _ ≤ σ * (u * (a * B.width γ)) := by gcongr
    have hvar : ∑ y : G, |uniformMass B'.carrier (y - t) - uniformMass B'.carrier y| ≤ 200 * (d : ℝ) * (σ : ℝ) :=
      B'.regular_translate_variation hreg' hσ_le htB'
    have hχ_t : ‖1 - χ t‖ ≤ 400 * (d : ℝ) * (σ : ℝ) := by
      have hB'c : (0 : ℝ) < B'.carrier.card := Nat.cast_pos.mpr B'.carrier_nonempty.card_pos
      have hA : ∑ y : G, (uniformMass B'.carrier y : ℂ) * χ y = (∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ) := by
        simp only [uniformMass, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]
      have hB : ∑ y : G, (uniformMass B'.carrier (y - t) : ℂ) * χ y = χ t * ((∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ)) := by
        rw [← hA, mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun y => ?_
        have hy : χ y = χ (y - t) * χ t := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
        simp only [Equiv.subRight_apply, hy]; ring
      have hmul : ‖1 - χ t‖ * (‖∑ y ∈ B'.carrier, χ y‖ / B'.carrier.card) ≤ 200 * (d : ℝ) * (σ : ℝ) :=
        calc _ = ‖(1 - χ t) * ((∑ y ∈ B'.carrier, χ y) / (B'.carrier.card : ℂ))‖ := by rw [norm_mul, norm_div, Complex.norm_natCast]
          _ = ‖∑ y : G, ((uniformMass B'.carrier y - uniformMass B'.carrier (y - t) : ℝ) : ℂ) * χ y‖ := by
              congr 1; simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, hA, hB]; ring
          _ ≤ ∑ y : G, ‖((uniformMass B'.carrier y - uniformMass B'.carrier (y - t) : ℝ) : ℂ) * χ y‖ := norm_sum_le _ _
          _ = ∑ y : G, |uniformMass B'.carrier (y - t) - uniformMass B'.carrier y| :=
              sum_congr rfl fun y _ => by rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          _ ≤ _ := hvar
      have hhalf : (1 / 2 : ℝ) < ‖∑ y ∈ B'.carrier, χ y‖ / B'.carrier.card := (lt_div_iff₀ hB'c).mpr (by linarith)
      nlinarith [norm_nonneg (1 - χ t)]
    have hψ_prod : ψ t = χ t * ((∏ γ ∈ S' \ U', γ t) * ∏ γ ∈ U', (γ t)⁻¹) := by
      have hχt : χ t = ψ t * (∏ γ ∈ U', γ t) * (∏ γ ∈ S' \ U', γ t)⁻¹ := by
        simp only [χ, AddChar.add_apply, sub_eq_add_neg, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.sum_apply, mul_assoc]
      have hne1 : ∏ γ ∈ U', γ t ≠ 0 := prod_ne_zero_iff.mpr fun γ _ => norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      have hne2 : ∏ γ ∈ S' \ U', γ t ≠ 0 := prod_ne_zero_iff.mpr fun γ _ => norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      rw [hχt, prod_inv_distrib]; field_simp [hne1, hne2]
    have hnorm_p1 : ‖∏ γ ∈ S' \ U', γ t‖ = 1 := by simp [norm_prod, AddChar.norm_apply]
    have h1 := (norm_one_sub_mul_le (b := (∏ γ ∈ S' \ U', γ t) * ∏ γ ∈ U', (γ t)⁻¹) (AddChar.norm_apply χ t)).trans
      (add_le_add_right (norm_one_sub_mul_le (b := ∏ γ ∈ U', (γ t)⁻¹) hnorm_p1) _)
    have hp1 : ‖1 - ∏ γ ∈ S' \ U', γ t‖ ≤ ((S' \ U').card : ℝ) * (2 * Real.pi * (w : ℝ)) :=
      (norm_one_sub_prod_le _ _ fun _ _ => AddChar.norm_apply _ _).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * (w : ℝ)) fun γ hγ => hchar_bd γ (hS'Δ (sdiff_subset hγ))).trans_eq (by simp))
    have hp2 : ‖1 - ∏ γ ∈ U', (γ t)⁻¹‖ ≤ (U'.card : ℝ) * (2 * Real.pi * (w : ℝ)) :=
      (norm_one_sub_prod_le _ _ fun _ _ => by rw [norm_inv, AddChar.norm_apply, inv_one]).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * (w : ℝ)) fun γ hγ => by
          have hne : γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)
          have heq : 1 - (γ t)⁻¹ = -(γ t)⁻¹ * (1 - γ t) := by field_simp [hne]; ring
          rw [heq, norm_mul, norm_neg, norm_inv, AddChar.norm_apply, inv_one, one_mul]
          exact hchar_bd γ (hS'Δ (hU'S' hγ))).trans_eq (by simp))
    have hcard_sum : ((S' \ U').card : ℝ) + U'.card ≤ Δ.card := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU'S').trans_le (card_le_card hS'Δ)
    have h400 : 400 * (d : ℝ) * (σ : ℝ) = 2 * (ν : ℝ) / 5 := by
      dsimp [σ]; have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀.ne'
      field_simp [hdR]; ring
    rw [hψ_prod]
    calc _ ≤ ‖1 - χ t‖ + (‖1 - ∏ γ ∈ S' \ U', γ t‖ + ‖1 - ∏ γ ∈ U', (γ t)⁻¹‖) := h1
      _ ≤ 2 * (ν : ℝ) / 5 + ((S' \ U').card + U'.card : ℝ) * (2 * Real.pi * (w : ℝ)) := by linarith
      _ ≤ 2 * (ν : ℝ) / 5 + 2 * Real.pi * ((Δ.card : ℝ) * (w : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hcard_sum (by positivity : (0 : ℝ) ≤ 2 * Real.pi * w); linarith
      _ ≤ (ν : ℝ) := by linarith [NNReal.coe_nonneg ν]

theorem dft_translated_weight {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (z k : ZMod P) :
    ‖ZMod.dft (fun x => (uniformMass (z +ᵥ S) x : ℂ)) k‖ = ‖∑ x ∈ S, ZMod.stdAddChar (k * x)‖ / S.card := by
  let χ := ZMod.stdAddChar (N := P); let T := z +ᵥ S
  have heq : ZMod.dft (fun x => (uniformMass T x : ℂ)) k = ((T.card : ℂ))⁻¹ * ∑ x ∈ T, χ (-(x * k)) := by
    simp only [ZMod.dft_apply, smul_eq_mul, mul_sum, uniformMass]
    refine sum_congr_of_eq_on_inter (fun _ _ hn => by simp [hn]) (fun x _ hn => (hn (mem_univ x)).elim)
      fun _ _ hx => by simp [hx, χ, mul_comm]
  have hsum : ∑ x ∈ T, χ (-(x * k)) = χ (-(z * k)) * conj (∑ x ∈ S, χ (k * x)) := by
    simp only [T, vadd_finset_def, vadd_eq_add]
    rw [sum_image (fun _ _ _ _ => add_left_cancel (a := z))]
    simp only [add_mul, neg_add, AddChar.map_add_eq_mul, map_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [mul_comm k, AddChar.map_neg_eq_conj]
  rw [heq, hsum, norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, one_mul]
  have cardT : T.card = S.card := by
    simp only [T, vadd_finset_def, vadd_eq_add]
    exact card_image_of_injective _ (fun _ _ => add_left_cancel)
  simp [cardT, χ, div_eq_mul_inv, mul_comm]

noncomputable def sampleDimensionBound {G : Type*} (B C : Finset G) (ε K : ℝ) (r : ℕ) : ℕ :=
  ⌈8 * (1 + Real.log 4 + almostPeriodSamples B C ε r * Real.log K)⌉₊ + 1

open scoped Classical in
theorem asymmetric_structured_sampling {P : ℕ} [NeZero P] (B₀ : BohrSet (ZMod P)) (hB₀ : B₀.Regular)
    (A B C : Finset (ZMod P)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (hsmall : ((A + B₀.carrier).card : ℝ) ≤ K * A.card)
    (r : ℕ) (hr : r ≠ 0) (ρ ν : ℝ≥0) (hρ : ρ ≤ 1) (hν : ν ≤ 1)
    (hwidth : ∀ γ ∈ B₀.frequencies, ρ ≤ B₀.width γ) :
    ∃ (X : Finset (ZMod P)) (D : Finset (AddCharacter (ZMod P))) (R : BohrSet (ZMod P))
      (ρ' : ℝ≥0), X.Nonempty ∧ R.Regular ∧ R.frequencies = B₀.frequencies ∪ D ∧
      D.card ≤ sampleDimensionBound B C ε K r ∧ (∀ γ, R.width γ = ρ') ∧
      ρ * ν / (400000 * (max B₀.rank 1 : ℕ) ^ 2 * (2 * (sampleDimensionBound B C ε K r : ℝ≥0) + 1)) ≤ ρ' ∧
      (∀ t ∈ R.carrier, ∀ k : ZMod P, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass X x : ℂ)) k‖ →
        ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν) ∧
      let F : ZMod P → ℝ := massConv (massConv (uniformMass A) (fun x => if x ∈ B then 1 else 0)) (uniformMass C)
      ∀ x, |smoothMass (uniformMass X) F r x - F x| ≤ ε := by
  classical
  obtain ⟨T, z, hT, hz, hsize, hper⟩ := asymmetric_sampling A B C B₀.carrier hA hB hC B₀.carrier_nonempty hε hK hsmall hr
  have hT₀ : T.Nonempty := ⟨z, hz⟩
  obtain ⟨D, R, ρ', hD, hF, hR, hw, hρ', hphase⟩ := regular_spectral_refinement B₀ hB₀ T hT₀ hT ρ ν hρ hwidth hν
  have hbd : spectralDimension B₀ T ≤ sampleDimensionBound B C ε K r := by
    unfold spectralDimension sampleDimensionBound
    apply Nat.add_le_add_right; apply Nat.ceil_mono
    have ht : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT₀.card_pos
    have hb : (0 : ℝ) < B₀.carrier.card := Nat.cast_pos.mpr B₀.carrier_nonempty.card_pos
    have hraw := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K ^ almostPeriodSamples B C ε r)).mp hsize
    have hlog := Real.log_le_log (by positivity : 0 < 2 * (B₀.carrier.card : ℝ) / T.card)
      ((div_le_iff₀ ht).mpr (by linarith : 2 * (B₀.carrier.card : ℝ) ≤ 4 * K ^ almostPeriodSamples B C ε r * T.card))
    rw [Real.log_mul (by norm_num) (pow_pos hK _).ne', Real.log_pow] at hlog; linarith
  refine ⟨-z +ᵥ T, D, R, ρ', ⟨0, mem_vadd_finset.mpr ⟨z, hz, by simp⟩⟩, hR, hF,
    hD.trans hbd, hw, le_trans (by gcongr) hρ', fun t ht k hk => ?_, hper⟩
  rw [dft_translated_weight T] at hk
  simpa only [AddChar.mulShift_apply, norm_sub_rev] using hphase t ht (ZMod.stdAddChar.mulShift k) (by
    simp only [AddChar.mulShift_apply]; linarith [(le_div_iff₀ (Nat.cast_pos.mpr hT₀.card_pos : (0 : ℝ) < T.card)).mp hk])

theorem sample_mass_transfer {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (U V S X : Finset G) (r : ℕ) {ε : ℝ}
    (h : let F : G → ℝ := massConv (massConv (uniformMass U) (fun x => if x ∈ -S then 1 else 0)) (uniformMass V)
        |smoothMass (uniformMass X) F r 0 - F 0| ≤ ε) :
    let w := massConv (uniformMass U) (uniformMass V)
    (∑ z ∈ S, w z) - ε ≤ ∑ z ∈ S, smoothMass (uniformMass X) w r z := by
  have massConv_assoc (f g h : G → ℝ) : massConv (massConv f g) h = massConv f (massConv g h) := by
    funext x; simp only [massConv, sum_mul, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun z y => f (x - z) * (g (z - y) * h y))]
    refine sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addRight y) _ _ fun a => ?_
    change f (x - y - a) * g a * h y = f (x - (a + y)) * (g (a + y - y) * h y)
    rw [show x - (a + y) = x - y - a by abel, add_sub_cancel_right, mul_assoc]
  have sm_mc (u w g : G → ℝ) (k : ℕ) : smoothMass u (massConv w g) k = massConv (smoothMass u w k) g := by
    induction k with
    | zero => rfl
    | succ k ih => rw [smoothMass, ih, ← massConv_assoc, smoothMass]
  let w := massConv (uniformMass U) (uniformMass V)
  let test : G → ℝ := fun x => if x ∈ -S then 1 else 0
  have heq : massConv (massConv (uniformMass U) test) (uniformMass V) = massConv w test := by
    rw [massConv_assoc, show massConv test (uniformMass V) = massConv (uniformMass V) test from
      funext fun x => massConv_comm test _ x, ← massConv_assoc]
  have href (f : G → ℝ) : massConv f test 0 = ∑ z ∈ S, f z := by
    simp only [massConv, test, zero_sub, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    exact sum_bij (fun y _ => -y) (fun _ hy => by simpa using hy) (fun _ _ _ _ h => neg_injective h)
      (fun z hz => ⟨-z, by simpa using hz, neg_neg z⟩) fun _ _ => rfl
  dsimp only at h ⊢; rw [heq, sm_mc, href, href] at h; linarith [(abs_le.mp h).1]


theorem massConv_probability {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf₁ : ∑ x, f x = 1) (hg₁ : ∑ x, g x = 1) :
    (∀ z, 0 ≤ massConv f g z) ∧ ∑ z, massConv f g z = 1 :=
  ⟨fun _ => sum_nonneg fun y _ => mul_nonneg (hf _) (hg y), by
    simp only [massConv]; rw [sum_comm]; simp_rw [← sum_mul]
    have hsh (y : G) : ∑ z, f (z - y) = ∑ z, f z := Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
    simp [hsh, hf₁, hg₁]⟩

noncomputable def smoothingLength (ν : ℝ) : ℕ := ⌈Real.log (2 / ν) / Real.log 2⌉₊

end Erdos787Beker
