import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash

/-!
# Section 8.1: Multi-Particle Killed Heat Kernel Bounds `(24a)` & `(24b)`

This module establishes the continuous-time killed heat kernel theory on finite lattice boxes
`boxLat d M = [-M, M]^d` for both:
- `Lkill d r M`: the `r`-particle interchange process killed upon exiting `boxLat d M`,
- `Lsep d r M`: the `r`-particle process killed upon exiting `boxLat d M` or upon any two
  particles reaching `ℓ¹`-distance `≤ 1` (where interchange and `r` independent random walks
  have the EXACT SAME generator).

Key results (all uniform in box size `M`):
1. General finite symmetric sub-Markov semigroup properties (`matSemigroup_add`, `matSemigroup_symm`,
   `matSemigroup_nonneg`, `matSemigroup_row_sum_le_one`, `matSemigroup_norm_le_one`) and uniform
   discrete-step Euler/Poisson approximation `discrete_step_pow_error` (`O(β² / K)`).
2. Exact Dirichlet-form identity `quadratic_Lkill_eq_energyXr`:
   `-(∑ x, f x * (Lkill *ᵥ f) x) = energyXr d r (extZero f)`.
3. Nash ODE bound `(24a)` (`Pkill_on_diag_bound`):
   `Pkill d r M t x y ≤ C * (1 + t)^(-(r*d)/2)`.
4. Exponential-tilt ODE & off-diagonal bound `(24b)` (`Pkill_off_diag_bound`,
   `Pkill_small_time_bound`):
   `Pkill d r M β x y ≤ C * β^(-(r*d)/2) * exp(-linfDistXr x y / (2 * √β))` for `β ≥ 1`.
5. 1-particle (`r = 1`) Green Riemann-sum bound (`Pkill_one_green_sum_bound`, `O(R^(2 - d))`)
   and long-loop return tail sum (`Pkill_one_tail_sum_bound`, `O(β^(-d/2) * l^(1 - d/2))`).
-/

namespace TothPTL

open Classical
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-! ## Section 1: General finite symmetric sub-Markov semigroups -/

/-- Continuous-time matrix semigroup `exp(t • L)` in the `ℓ^∞` operator norm. -/
def matSemigroup {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (t : ℝ) :
    Matrix ι ι ℝ :=
  NormedSpace.exp (t • L)

/-- Entry evaluation as a continuous linear map of norm `≤ 1` in the `ℓ^∞` operator norm. -/
def entryCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun A => by
      change ‖A x y‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A x y)

lemma matSemigroup_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) :
    matSemigroup L 0 = 1 := by
  simp [matSemigroup]

lemma matSemigroup_add {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (s t : ℝ) :
    matSemigroup L (s + t) = matSemigroup L s * matSemigroup L t := by
  unfold matSemigroup
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right (Commute.refl L) t) s)

lemma matSemigroup_nsmul {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (n : ℕ)
    (t : ℝ) :
    matSemigroup L ((n : ℝ) * t) = matSemigroup L t ^ n := by
  induction n with
  | zero => simp [matSemigroup_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, matSemigroup_add, ih, pow_succ]

lemma hasDerivAt_matSemigroup_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ)
    (t : ℝ) (x y : ι) :
    HasDerivAt (fun u : ℝ => matSemigroup L u x y) ((matSemigroup L t * L) x y) t := by
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • L)) (NormedSpace.exp (t • L) * L) t :=
    hasDerivAt_exp_smul_const L t
  exact (entryCLM x y).hasFDerivAt.comp_hasDerivAt t h1

lemma hasDerivAt_matSemigroup_apply' {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ)
    (t : ℝ) (x y : ι) :
    HasDerivAt (fun u : ℝ => matSemigroup L u x y) ((L * matSemigroup L t) x y) t := by
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • L)) (L * NormedSpace.exp (t • L)) t :=
    hasDerivAt_exp_smul_const' L t
  exact (entryCLM x y).hasFDerivAt.comp_hasDerivAt t h1

/-- Symmetry of `matSemigroup L t` when `L` is symmetric. -/
lemma matSemigroup_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hSymm : ∀ x y, L x y = L y x) (t : ℝ) (x y : ι) :
    matSemigroup L t x y = matSemigroup L t y x := by
  let f : ℝ → ℝ := fun s => ∑ z : ι, matSemigroup L s x z * matSemigroup L (t - s) y z
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s => by
    have hterm : ∀ z : ι,
        HasDerivAt (fun u => matSemigroup L u x z * matSemigroup L (t - u) y z)
          ((matSemigroup L s * L) x z * matSemigroup L (t - s) y z +
            matSemigroup L s x z * (-(matSemigroup L (t - s) * L) y z)) s := fun z => by
      have h1 := hasDerivAt_matSemigroup_apply L s x z
      have hsub : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      have h2 := (hasDerivAt_matSemigroup_apply L (t - s) y z).comp s hsub
      simpa [mul_neg_one] using h1.fun_mul h2
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun z _ => hterm z
    have hzero : (∑ z : ι,
        ((matSemigroup L s * L) x z * matSemigroup L (t - s) y z +
          matSemigroup L s x z * (-(matSemigroup L (t - s) * L) y z))) = 0 := by
      rw [Finset.sum_add_distrib]
      have hswap : (∑ z : ι, (matSemigroup L s * L) x z * matSemigroup L (t - s) y z) =
          ∑ w : ι, matSemigroup L s x w * (matSemigroup L (t - s) * L) y w := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
        rw [hSymm w z]; ring
      rw [hswap, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun w _ => by ring
    rwa [hzero] at hsum
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
      (fun s => (hf_deriv s).deriv) t 0
  have hft : f t = matSemigroup L t x y := by
    simp only [f, sub_self, matSemigroup_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single y (fun z _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ y) h)]
    simp
  have hf0 : f 0 = matSemigroup L t y x := by
    simp only [f, sub_zero, matSemigroup_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single x (fun z _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ x) h)]
    simp
  rw [← hft, ← hf0, hconst]

/-- Nonnegativity of `exp(B)` for any entrywise nonnegative matrix `B`. -/
lemma exp_nonneg_of_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : ∀ x y, 0 ≤ B x y) (x y : ι) :
    0 ≤ (NormedSpace.exp B : Matrix ι ι ℝ) x y := by
  have hpow : ∀ n : ℕ, ∀ a b : ι, 0 ≤ (B ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih a z) (hB z b)
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (B ^ n))) (NormedSpace.exp B) :=
    NormedSpace.exp_series_hasSum_exp' B
  have hentry : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (B ^ n) x y)
      ((NormedSpace.exp B : Matrix ι ι ℝ) x y) := by
    have h := (entryCLM x y).hasSum hsum
    refine h.congr_fun fun n => ?_
    change ((n.factorial : ℝ)⁻¹ • (B ^ n)) x y = (n.factorial : ℝ)⁻¹ * (B ^ n) x y
    simp
  rw [← hentry.tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow n x y)

/-- Entrywise nonnegativity of `matSemigroup L t` for `t ≥ 0` when off-diagonal entries of `L` are `≥ 0`. -/
lemma matSemigroup_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hOff : ∀ x y, x ≠ y → 0 ≤ L x y) {t : ℝ} (ht : 0 ≤ t) (x y : ι) :
    0 ≤ matSemigroup L t x y := by
  let c : ℝ := 1 + ∑ z : ι, |L z z|
  let B : Matrix ι ι ℝ := L + c • (1 : Matrix ι ι ℝ)
  have hB_nn : ∀ a b : ι, 0 ≤ B a b := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : |L a a| ≤ ∑ z : ι, |L z z| :=
        Finset.single_le_sum (f := fun z : ι => |L z z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      linarith [neg_abs_le (L a a)]
    · simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul,
        mul_zero, add_zero]
      exact hOff a b hab
  have hsplit : t • L = (-(t * c)) • (1 : Matrix ι ι ℝ) + t • B := by
    simp only [B, smul_add, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-(t * c)) • (1 : Matrix ι ι ℝ)) (t • B) :=
    Commute.smul_left (Commute.one_left _) _
  have hexp_eq : matSemigroup L t =
      Real.exp (-(t * c)) • (NormedSpace.exp (t • B) : Matrix ι ι ℝ) := by
    unfold matSemigroup
    have hexp_mul : (NormedSpace.exp ((-(t * c)) • (1 : Matrix ι ι ℝ) + t • B) : Matrix ι ι ℝ) =
        NormedSpace.exp ((-(t * c)) • (1 : Matrix ι ι ℝ)) * NormedSpace.exp (t • B) :=
      NormedSpace.exp_add_of_commute hcomm
    rw [hsplit, hexp_mul]
    have h1 : (NormedSpace.exp ((-(t * c)) • (1 : Matrix ι ι ℝ)) : Matrix ι ι ℝ) =
        Real.exp (-(t * c)) • (1 : Matrix ι ι ℝ) := by
      have hs1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-(t * c)) • (1 : Matrix ι ι ℝ))
      have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * (-(t * c)) ^ n) • (1 : Matrix ι ι ℝ))
          (Real.exp (-(t * c)) • (1 : Matrix ι ι ℝ)) := by
        have hre : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (-(t * c)) ^ n) (Real.exp (-(t * c))) := by
          simpa [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using
            NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-(t * c))
        exact hre.smul_const (1 : Matrix ι ι ℝ)
      refine hs1.unique (hs2.congr_fun fun n => ?_)
      rw [smul_pow, one_pow, smul_smul]
    rw [h1, smul_mul_assoc, one_mul]
  rw [hexp_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg _)
    (exp_nonneg_of_entry_nonneg (fun a b => mul_nonneg ht (hB_nn a b)) x y)

/-- Sub-stochasticity: `∑ y, matSemigroup L t x y ≤ 1` for `t ≥ 0`. -/
lemma matSemigroup_row_sum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hOff : ∀ x y, x ≠ y → 0 ≤ L x y) (hRow : ∀ x, ∑ y : ι, L x y ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (x : ι) :
    ∑ y : ι, matSemigroup L t x y ≤ 1 := by
  let g : ℝ → ℝ := fun u => ∑ y : ι, matSemigroup L u x y
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (∑ z : ι, matSemigroup L u x z * ∑ y : ι, L z y) u := fun u => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hasDerivAt_matSemigroup_apply L u x y
    have hsum : (∑ y : ι, (matSemigroup L u * L) x y) =
        ∑ z : ι, matSemigroup L u x z * ∑ y : ι, L z y := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    rwa [hsum] at h1
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hg_deriv u).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    exact Finset.sum_nonpos fun z _ =>
      mul_nonpos_of_nonneg_of_nonpos (matSemigroup_nonneg hOff hu0 x z) (hRow z)
  have hg0 : g 0 = 1 := by
    simp only [g, matSemigroup_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single x (fun z _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ x) h)]
    simp
  exact (hanti (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hg0

/-- `ℓ^∞` operator norm `‖matSemigroup L t‖ ≤ 1` for `t ≥ 0`. -/
lemma matSemigroup_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hOff : ∀ x y, x ≠ y → 0 ≤ L x y) (hRow : ∀ x, ∑ y : ι, L x y ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖matSemigroup L t‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hle : ((Finset.univ : Finset ι).sup fun x : ι => ∑ y : ι, ‖matSemigroup L t x y‖₊) ≤ 1 :=
    Finset.sup_le fun x _ => by
      rw [← NNReal.coe_le_coe]
      push_cast
      calc ∑ y : ι, ‖matSemigroup L t x y‖
          = ∑ y : ι, matSemigroup L t x y :=
            Finset.sum_congr rfl fun y _ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (matSemigroup_nonneg hOff ht x y)]
        _ ≤ 1 := matSemigroup_row_sum_le_one hOff hRow ht x
  exact_mod_cast hle

/-- Commuting contraction power error: if `a * b = b * a` and `‖a‖ ≤ 1`, `‖b‖ ≤ 1`, then
`‖a ^ K - b ^ K‖ ≤ K * ‖a - b‖`. -/
lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A] {a b : A} (hcomm : Commute a b)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (K : ℕ) :
    ‖a ^ K - b ^ K‖ ≤ (K : ℝ) * ‖a - b‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    cases K with
    | zero => simp
    | succ K =>
      have hrew : a ^ (K + 2) - b ^ (K + 2) =
          a * (a ^ (K + 1) - b ^ (K + 1)) + (a - b) * b ^ (K + 1) := by
        rw [pow_succ', pow_succ, mul_sub, sub_mul]
        have hc : a * b ^ (K + 1) = b ^ (K + 1) * a := (hcomm.pow_right (K + 1)).eq
        rw [hc, pow_succ']
        abel_nf
      have hbp : ‖b ^ (K + 1)‖ ≤ 1 :=
        (norm_pow_le' b (Nat.succ_pos K)).trans (pow_le_one₀ (norm_nonneg b) hb)
      rw [hrew]
      calc ‖a * (a ^ (K + 1) - b ^ (K + 1)) + (a - b) * b ^ (K + 1)‖
          ≤ ‖a * (a ^ (K + 1) - b ^ (K + 1))‖ + ‖(a - b) * b ^ (K + 1)‖ := norm_add_le _ _
        _ ≤ ‖a‖ * ‖a ^ (K + 1) - b ^ (K + 1)‖ + ‖a - b‖ * ‖b ^ (K + 1)‖ := by
            exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ 1 * (((K + 1 : ℕ) : ℝ) * ‖a - b‖) + ‖a - b‖ * 1 := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hbp (norm_nonneg _))
            exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = ((K + 2 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- Second-order Taylor bound for matrix exponential:
`‖exp(X) - (1 + X)‖ ≤ ‖X‖² * exp(‖X‖)`. -/
lemma norm_exp_sub_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ‖(NormedSpace.exp X : Matrix ι ι ℝ) - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum0 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' X
  have htail : HasSum (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ • X ^ (n + 2))
      ((NormedSpace.exp X : Matrix ι ι ℝ) - (1 + X)) := by
    have hfin : ∑ i ∈ Finset.range 2, (i.factorial : ℝ)⁻¹ • X ^ i = 1 + X := by
      simp [Finset.sum_range_succ]
    have hsum' : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n)
        (((NormedSpace.exp X : Matrix ι ι ℝ) - (1 + X)) +
          ∑ i ∈ Finset.range 2, (i.factorial : ℝ)⁻¹ • X ^ i) := by
      rw [hfin, sub_add_cancel]; exact hsum0
    exact (hasSum_nat_add_iff (f := fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) 2).mpr hsum'
  have hterm_le : ∀ n : ℕ, ‖((n + 2).factorial : ℝ)⁻¹ • X ^ (n + 2)‖ ≤
      ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)) := fun n => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : ‖X ^ (n + 2)‖ ≤ ‖X‖ ^ (n + 2) := norm_pow_le' X (by omega)
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (show n ≤ n + 2 by omega)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hinv : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := inv_anti₀ hfac_pos hfac
    calc ((n + 2).factorial : ℝ)⁻¹ * ‖X ^ (n + 2)‖
        ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 2) :=
          mul_le_mul hinv hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)) := by rw [pow_add, div_eq_inv_mul]; ring
  have hdom : HasSum (fun n : ℕ => ‖X‖ ^ 2 * (‖X‖ ^ n / (n.factorial : ℝ)))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have hexp : HasSum (fun n : ℕ => ‖X‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖X‖
    exact hexp.mul_left (‖X‖ ^ 2)
  have hnorm_sum : Summable (fun n : ℕ => ‖((n + 2).factorial : ℝ)⁻¹ • X ^ (n + 2)‖) :=
    hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  rw [← htail.tsum_eq, ← hdom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (Summable.tsum_le_tsum hterm_le hnorm_sum hdom.summable)

/-- Elementary 1D exponential bounds used for the discrete Poisson step matrix. -/
lemma abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - 1| ≤ x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_le]; constructor <;> linarith

lemma abs_exp_neg_mul_one_add_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) * (1 + x) - 1| ≤ x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hlo : 1 - x ^ 2 ≤ Real.exp (-x) * (1 + x) := by
    have hmul : (1 - x) * (1 + x) ≤ Real.exp (-x) * (1 + x) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
  have hhi : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [abs_le]; constructor <;> linarith

/-- **Uniform Euler / Poisson discrete-step approximation**:
for a sub-Markov generator `L` and rate ceiling `N ≥ max_x (-L x x)`, the single-step
at-most-one-bell transition matrix `Q h = e^{-Nh} ((1 + Nh) I + h L)` satisfies
`‖Q(β/K)^K - exp(β L)‖ ≤ C_L * β² / K` for all `K ≥ 1` and `0 ≤ β ≤ K`! -/
theorem discrete_step_pow_error {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hOff : ∀ x y, x ≠ y → 0 ≤ L x y) (hRow : ∀ x, ∑ y : ι, L x y ≤ 0)
    {N : ℝ} (hN0 : 0 ≤ N) (hNdiag : ∀ x, -L x x ≤ N) :
    let Q : ℝ → Matrix ι ι ℝ := fun h =>
      Real.exp (-(N * h)) • ((1 + N * h) • (1 : Matrix ι ι ℝ) + h • L)
    let C_L : ℝ := N ^ 2 * ‖(1 : Matrix ι ι ℝ)‖ + N * ‖L‖ + ‖L‖ ^ 2 * Real.exp ‖L‖
    (∀ h : ℝ, 0 ≤ h → ∀ x y : ι, 0 ≤ Q h x y) ∧
    (∀ h : ℝ, 0 ≤ h → ‖Q h‖ ≤ 1) ∧
    (∀ (K : ℕ), 1 ≤ K → ∀ β : ℝ, 0 ≤ β → β ≤ (K : ℝ) →
      ‖Q (β / (K : ℝ)) ^ K - matSemigroup L β‖ ≤ C_L * β ^ 2 / (K : ℝ)) := by
  intro Q C_L
  have hQ_nn : ∀ h : ℝ, 0 ≤ h → ∀ x y : ι, 0 ≤ Q h x y := fun h hh x y => by
    simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    refine mul_nonneg (Real.exp_nonneg _) ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq, mul_one]
      have h1 : 0 ≤ N + L x x := by linarith [hNdiag x]
      nlinarith
    · simp only [Matrix.one_apply_ne hxy, mul_zero, zero_add]
      exact mul_nonneg hh (hOff x y hxy)
  have hQ_row : ∀ h : ℝ, 0 ≤ h → ∀ x : ι, ∑ y : ι, Q h x y ≤ 1 := fun h hh x => by
    have hsum : (∑ y : ι, Q h x y) = Real.exp (-(N * h)) * (1 + N * h + h * ∑ y : ι, L x y) := by
      simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hone : (∑ y : ι, (1 : Matrix ι ι ℝ) x y) = 1 := by
        simp only [Matrix.one_apply]
        rw [Finset.sum_eq_single x (fun y _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ x) h)]
        simp
      rw [hone, mul_one]
    rw [hsum]
    have h1 : 1 + N * h + h * ∑ y : ι, L x y ≤ 1 + N * h := by
      nlinarith [hRow x]
    have h2 : Real.exp (-(N * h)) * (1 + N * h) ≤ 1 := by
      have hexp : 1 + N * h ≤ Real.exp (N * h) := by linarith [Real.add_one_le_exp (N * h)]
      calc Real.exp (-(N * h)) * (1 + N * h) ≤ Real.exp (-(N * h)) * Real.exp (N * h) :=
            mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans h2
  have hQ_norm : ∀ h : ℝ, 0 ≤ h → ‖Q h‖ ≤ 1 := fun h hh => by
    rw [Matrix.linfty_opNorm_def]
    have hle : ((Finset.univ : Finset ι).sup fun x : ι => ∑ y : ι, ‖Q h x y‖₊) ≤ 1 :=
      Finset.sup_le fun x _ => by
        rw [← NNReal.coe_le_coe]
        push_cast
        calc ∑ y : ι, ‖Q h x y‖ = ∑ y : ι, Q h x y :=
              Finset.sum_congr rfl fun y _ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hQ_nn h hh x y)]
          _ ≤ 1 := hQ_row h hh x
    exact_mod_cast hle
  refine ⟨hQ_nn, hQ_norm, fun K hK β hβ0 hβK => ?_⟩
  let h : ℝ := β / (K : ℝ)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh0 : 0 ≤ h := div_nonneg hβ0 hKpos.le
  have hh1 : h ≤ 1 := (div_le_one hKpos).mpr hβK
  have hcomm : Commute (Q h) (matSemigroup L h) := by
    unfold matSemigroup
    have h1 : Commute ((1 + N * h) • (1 : Matrix ι ι ℝ) + h • L) (h • L) :=
      (Commute.smul_left (Commute.one_left _) _).add_left (Commute.refl _)
    exact (h1.exp_right).smul_left _
  have hstep : ‖Q h - matSemigroup L h‖ ≤ C_L * h ^ 2 := by
    have hQ_diff : Q h - (1 + h • L) =
        (Real.exp (-(N * h)) * (1 + N * h) - 1) • (1 : Matrix ι ι ℝ) +
        ((Real.exp (-(N * h)) - 1) * h) • L := by
      ext x y
      simp only [Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : ‖Q h - (1 + h • L)‖ ≤ (N ^ 2 * ‖(1 : Matrix ι ι ℝ)‖ + N * ‖L‖) * h ^ 2 := by
      rw [hQ_diff]
      calc ‖(Real.exp (-(N * h)) * (1 + N * h) - 1) • (1 : Matrix ι ι ℝ) +
              ((Real.exp (-(N * h)) - 1) * h) • L‖
          ≤ ‖(Real.exp (-(N * h)) * (1 + N * h) - 1) • (1 : Matrix ι ι ℝ)‖ +
            ‖((Real.exp (-(N * h)) - 1) * h) • L‖ := norm_add_le _ _
        _ = |Real.exp (-(N * h)) * (1 + N * h) - 1| * ‖(1 : Matrix ι ι ℝ)‖ +
            |(Real.exp (-(N * h)) - 1) * h| * ‖L‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (N * h) ^ 2 * ‖(1 : Matrix ι ι ℝ)‖ + ((N * h) * h) * ‖L‖ := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (abs_exp_neg_mul_one_add_sub_one_le (mul_nonneg hN0 hh0)) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            rw [abs_mul, abs_of_nonneg hh0]
            exact mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le (mul_nonneg hN0 hh0)) hh0
        _ = (N ^ 2 * ‖(1 : Matrix ι ι ℝ)‖ + N * ‖L‖) * h ^ 2 := by ring
    have h2 : ‖matSemigroup L h - (1 + h • L)‖ ≤ ‖L‖ ^ 2 * Real.exp ‖L‖ * h ^ 2 := by
      have h0 := norm_exp_sub_one_sub_le (h • L)
      have hnorm : ‖h • L‖ = h * ‖L‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh0]
      rw [hnorm] at h0
      have hexp : Real.exp (h * ‖L‖) ≤ Real.exp ‖L‖ :=
        Real.exp_le_exp.mpr (by nlinarith [norm_nonneg L])
      calc ‖matSemigroup L h - (1 + h • L)‖
          ≤ (h * ‖L‖) ^ 2 * Real.exp (h * ‖L‖) := h0
        _ ≤ (h * ‖L‖) ^ 2 * Real.exp ‖L‖ :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = ‖L‖ ^ 2 * Real.exp ‖L‖ * h ^ 2 := by ring
    have htri : Q h - matSemigroup L h = (Q h - (1 + h • L)) - (matSemigroup L h - (1 + h • L)) := by
      abel
    rw [htri]
    calc ‖(Q h - (1 + h • L)) - (matSemigroup L h - (1 + h • L))‖
        ≤ ‖Q h - (1 + h • L)‖ + ‖matSemigroup L h - (1 + h • L)‖ := norm_sub_le _ _
      _ ≤ (N ^ 2 * ‖(1 : Matrix ι ι ℝ)‖ + N * ‖L‖) * h ^ 2 + ‖L‖ ^ 2 * Real.exp ‖L‖ * h ^ 2 := by
          exact add_le_add h1 h2
      _ = C_L * h ^ 2 := by dsimp only [C_L]; ring
  have hpow_eq : matSemigroup L h ^ K = matSemigroup L β := by
    rw [← matSemigroup_nsmul]
    congr 1
    dsimp only [h]
    field_simp [hKpos.ne']
  rw [← hpow_eq]
  calc ‖Q h ^ K - matSemigroup L h ^ K‖
      ≤ (K : ℝ) * ‖Q h - matSemigroup L h‖ :=
        norm_pow_sub_pow_le hcomm (hQ_norm h hh0) (matSemigroup_norm_le_one hOff hRow hh0) K
    _ ≤ (K : ℝ) * (C_L * h ^ 2) := mul_le_mul_of_nonneg_left hstep hKpos.le
    _ = C_L * β ^ 2 / (K : ℝ) := by dsimp only [h]; field_simp [hKpos.ne']

/-! ## Section 2: Finite-box `r`-particle killed generator `Lkill` and separated generator `Lsep` -/

/-- Closed lattice cube `[-M, M]^d ⊂ ℤ^d`. -/
def boxLat (d M : ℕ) : Finset (Lat d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ))

lemma mem_boxLat_iff {d M : ℕ} {x : Lat d} :
    x ∈ boxLat d M ↔ ∀ i : Fin d, -(M : ℤ) ≤ x i ∧ x i ≤ (M : ℤ) := by
  simp [boxLat, Fintype.mem_piFinset, Finset.mem_Icc]

lemma boxLat_mono {d M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : boxLat d M₁ ⊆ boxLat d M₂ := by
  intro x hx
  rw [mem_boxLat_iff] at hx ⊢
  intro i; have := hx i; omega

/-- Finite set of all `r` distinct labelled particles in `boxLat d M`. -/
abbrev SM (d r M : ℕ) := {x : Fin r → {z : Lat d // z ∈ boxLat d M} // Function.Injective x}

def toXr {d r M : ℕ} (x : SM d r M) : Xr d r :=
  ⟨fun u => (x.1 u).1, fun a b hab => x.2 (Subtype.ext hab)⟩

lemma toXr_injective {d r M : ℕ} : Function.Injective (@toXr d r M) := by
  intro x y h
  apply Subtype.ext; funext u; apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) u

def inBox {d r : ℕ} (M : ℕ) (z : Xr d r) : Prop :=
  ∀ u : Fin r, z.1 u ∈ boxLat d M

def ofXr {d r : ℕ} (M : ℕ) (z : Xr d r) (hz : inBox M z) : SM d r M :=
  ⟨fun u => ⟨z.1 u, hz u⟩, fun a b hab => z.2 (congrArg Subtype.val hab)⟩

lemma toXr_ofXr {d r : ℕ} (M : ℕ) (z : Xr d r) (hz : inBox M z) : toXr (ofXr M z hz) = z := by
  ext u i; rfl

lemma ofXr_toXr {d r M : ℕ} (x : SM d r M) (hx : inBox M (toXr x)) : ofXr M (toXr x) hx = x := by
  apply toXr_injective; exact toXr_ofXr M _ _

lemma inBox_toXr {d r M : ℕ} (x : SM d r M) : inBox M (toXr x) :=
  fun u => (x.1 u).2

/-- Finite set of edges covering every edge touching at least one site of `boxLat d M`. -/
def boxEdges (d M : ℕ) : Finset (Edge d) :=
  boxLat d (M + 1) ×ˢ Finset.univ

lemma touches_mem_boxEdges {d M : ℕ} {e : Edge d} {z : Lat d}
    (hz : z ∈ boxLat d M) (ht : edgeTouches e z) : e ∈ boxEdges d M := by
  rw [boxEdges, Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  rw [mem_boxLat_iff] at hz ⊢
  intro i
  rcases ht with rfl | htip
  · have := hz i; omega
  · have h1 := hz i
    have h2 : z i = e.1 i + if i = e.2 then 1 else 0 := congrFun htip i
    split_ifs at h2 <;> omega

lemma swapXr_eq_self_of_not_mem_boxEdges {d r M : ℕ} {e : Edge d} (he : e ∉ boxEdges d M)
    {z : Xr d r} (hz : inBox M z) : swapXr e z = z := by
  apply swapXr_eq_self_of_not_touches
  intro u ht
  exact he (touches_mem_boxEdges (hz u) ht)

/-- Elementary symmetric edge operator matrix on `SM d r M`. -/
def edgeMat (d r M : ℕ) (e : Edge d) : Matrix (SM d r M) (SM d r M) ℝ :=
  fun x y =>
    (if h : inBox M (swapXr e (toXr x)) then if ofXr M (swapXr e (toXr x)) h = y then 1 else 0 else 0) -
    (if x = y then 1 else 0)

lemma edgeMat_symm (d r M : ℕ) (e : Edge d) (x y : SM d r M) :
    edgeMat d r M e x y = edgeMat d r M e y x := by
  unfold edgeMat
  have h1 : (if h : inBox M (swapXr e (toXr x)) then if ofXr M (swapXr e (toXr x)) h = y then (1 : ℝ) else 0 else 0) =
      (if h : inBox M (swapXr e (toXr y)) then if ofXr M (swapXr e (toXr y)) h = x then (1 : ℝ) else 0 else 0) := by
    by_cases hx : inBox M (swapXr e (toXr x)) <;> by_cases hy : inBox M (swapXr e (toXr y))
    · simp only [hx, hy, ↓reduceDIte]
      have hiff : ofXr M (swapXr e (toXr x)) hx = y ↔ ofXr M (swapXr e (toXr y)) hy = x := by
        constructor <;> intro heq
        · apply toXr_injective
          rw [toXr_ofXr, ← heq, toXr_ofXr, swapXr_involutive]
        · apply toXr_injective
          rw [toXr_ofXr, ← heq, toXr_ofXr, swapXr_involutive]
      simp [hiff]
    · simp only [hx, hy, ↓reduceDIte]
      split_ifs with heq
      · exfalso; apply hy
        have : swapXr e (toXr y) = toXr x := by
          rw [← heq, toXr_ofXr, swapXr_involutive]
        rw [this]; exact inBox_toXr x
      · rfl
    · simp only [hx, hy, ↓reduceDIte]
      split_ifs with heq
      · exfalso; apply hx
        have : swapXr e (toXr x) = toXr y := by
          rw [← heq, toXr_ofXr, swapXr_involutive]
        rw [this]; exact inBox_toXr y
      · rfl
    · simp only [hx, hy, ↓reduceDIte]
  rw [h1]; congr 1; simp [eq_comm]

lemma edgeMat_off_nonneg (d r M : ℕ) (e : Edge d) {x y : SM d r M} (hxy : x ≠ y) :
    0 ≤ edgeMat d r M e x y := by
  unfold edgeMat
  simp only [hxy, ↓reduceIte, sub_zero]
  split_ifs <;> norm_num

lemma edgeMat_row_sum_nonpos (d r M : ℕ) (e : Edge d) (x : SM d r M) :
    ∑ y : SM d r M, edgeMat d r M e x y ≤ 0 := by
  unfold edgeMat
  rw [Finset.sum_sub_distrib]
  have h2 : (∑ y : SM d r M, if x = y then (1 : ℝ) else 0) = 1 := by simp
  rw [h2]
  split_ifs with h
  · simp
  · simp

lemma edgeMat_diag_ge (d r M : ℕ) (e : Edge d) (x : SM d r M) :
    -1 ≤ edgeMat d r M e x x := by
  unfold edgeMat
  simp only [↓reduceIte]
  split_ifs <;> norm_num

/-- Finite-box killed `r`-particle interchange generator `Lkill d r M`. -/
def Lkill (d r M : ℕ) : Matrix (SM d r M) (SM d r M) ℝ :=
  ∑ e ∈ boxEdges d M, edgeMat d r M e

/-- Finite-box killed `r`-particle interchange semigroup `Pkill d r M t = exp(t • Lkill)`. -/
def Pkill (d r M : ℕ) (t : ℝ) : Matrix (SM d r M) (SM d r M) ℝ :=
  matSemigroup (Lkill d r M) t

lemma Lkill_symm (d r M : ℕ) (x y : SM d r M) : Lkill d r M x y = Lkill d r M y x := by
  unfold Lkill
  simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun e _ => edgeMat_symm d r M e x y

lemma Lkill_off_nonneg (d r M : ℕ) {x y : SM d r M} (hxy : x ≠ y) : 0 ≤ Lkill d r M x y := by
  unfold Lkill
  simp only [Matrix.sum_apply]
  exact Finset.sum_nonneg fun e _ => edgeMat_off_nonneg d r M e hxy

lemma Lkill_row_sum_nonpos (d r M : ℕ) (x : SM d r M) : ∑ y : SM d r M, Lkill d r M x y ≤ 0 := by
  unfold Lkill
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_nonpos fun e _ => edgeMat_row_sum_nonpos d r M e x

lemma Lkill_diag_ge (d r M : ℕ) (x : SM d r M) : -Lkill d r M x x ≤ ((boxEdges d M).card : ℝ) := by
  unfold Lkill
  simp only [Matrix.sum_apply]
  have h1 : -((boxEdges d M).card : ℝ) ≤ ∑ e ∈ boxEdges d M, edgeMat d r M e x x := by
    calc -((boxEdges d M).card : ℝ) = ∑ _e ∈ boxEdges d M, (-1 : ℝ) := by simp
      _ ≤ ∑ e ∈ boxEdges d M, edgeMat d r M e x x :=
          Finset.sum_le_sum fun e _ => edgeMat_diag_ge d r M e x
  linarith

/-- Zero-extension of `f : SM d r M → ℝ` to `Xr d r`. -/
def extZero {d r M : ℕ} (f : SM d r M → ℝ) (z : Xr d r) : ℝ :=
  if h : inBox M z then f (ofXr M z h) else 0

lemma extZero_toXr {d r M : ℕ} (f : SM d r M → ℝ) (x : SM d r M) :
    extZero f (toXr x) = f x := by
  unfold extZero
  rw [dite_eq_left_of_eq_true (eq_true (inBox_toXr x)), ofXr_toXr]

lemma extZero_finite_support {d r M : ℕ} (f : SM d r M → ℝ) :
    (Function.support (extZero f)).Finite := by
  refine (Set.finite_range (@toXr d r M)).subset fun z hz => ?_
  by_cases h : inBox M z
  · exact ⟨ofXr M z h, toXr_ofXr M z h⟩
  · exfalso; apply hz; simp [extZero, h]

lemma tsum_extZero_sq {d r M : ℕ} (f : SM d r M → ℝ) :
    (∑' z : Xr d r, (extZero f z) ^ 2) = ∑ x : SM d r M, (f x) ^ 2 := by
  let S : Finset (Xr d r) := Finset.univ.image (@toXr d r M)
  rw [tsum_eq_sum (s := S) (fun z hz => by
    have hnot : ¬ inBox M z := fun h => hz (Finset.mem_image.mpr ⟨ofXr M z h, Finset.mem_univ _, toXr_ofXr M z h⟩)
    simp [extZero, hnot])]
  rw [Finset.sum_image (fun a _ b _ h => toXr_injective h)]
  exact Finset.sum_congr rfl fun x _ => by rw [extZero_toXr]

lemma tsum_extZero_abs {d r M : ℕ} (f : SM d r M → ℝ) :
    (∑' z : Xr d r, |extZero f z|) = ∑ x : SM d r M, |f x| := by
  let S : Finset (Xr d r) := Finset.univ.image (@toXr d r M)
  rw [tsum_eq_sum (s := S) (fun z hz => by
    have hnot : ¬ inBox M z := fun h => hz (Finset.mem_image.mpr ⟨ofXr M z h, Finset.mem_univ _, toXr_ofXr M z h⟩)
    simp [extZero, hnot])]
  rw [Finset.sum_image (fun a _ b _ h => toXr_injective h)]
  exact Finset.sum_congr rfl fun x _ => by rw [extZero_toXr]

lemma edgeMat_mulVec {d r M : ℕ} (e : Edge d) (f : SM d r M → ℝ) (x : SM d r M) :
    (edgeMat d r M e *ᵥ f) x = extZero f (swapXr e (toXr x)) - f x := by
  simp only [Matrix.mulVec, dotProduct, edgeMat, sub_mul, Finset.sum_sub_distrib]
  have h2 : (∑ y : SM d r M, (if x = y then (1 : ℝ) else 0) * f y) = f x := by simp
  rw [h2]
  congr 1
  unfold extZero
  split_ifs with h
  · rw [Finset.sum_eq_single (ofXr M (swapXr e (toXr x)) h)
      (fun y _ hne => by simp [Ne.symm hne])
      (fun hmem => absurd (Finset.mem_univ _) hmem)]
    simp
  · simp

/-- **Exact Dirichlet form identity**:
`-(∑ x, f x * (Lkill *ᵥ f) x) = energyXr d r (extZero f)`. -/
theorem quadratic_Lkill_eq_energyXr {d r M : ℕ} (f : SM d r M → ℝ) :
    -(∑ x : SM d r M, f x * (Lkill d r M *ᵥ f) x) = energyXr d r (extZero f) := by
  have h_edge : ∀ e : Edge d,
      -(∑ x : SM d r M, f x * (edgeMat d r M e *ᵥ f) x) =
        (1 / 2 : ℝ) * ∑' z : Xr d r, (extZero f (swapXr e z) - extZero f z) ^ 2 := by
    intro e
    let g := extZero f
    let S : Finset (Xr d r) := Finset.univ.image (@toXr d r M)
    let S' : Finset (Xr d r) := S ∪ S.image (swapXr e)
    have hzero_out : ∀ z : Xr d r, z ∉ S' → (g (swapXr e z) - g z) ^ 2 = 0 := fun z hz => by
      have hzS : z ∉ S := fun h => hz (Finset.mem_union_left _ h)
      have hswS : swapXr e z ∉ S := fun h =>
        hz (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨swapXr e z, h, swapXr_involutive e z⟩))
      have hg1 : g z = 0 := by
        have hnot : ¬ inBox M z := fun h => hzS (Finset.mem_image.mpr ⟨ofXr M z h, Finset.mem_univ _, toXr_ofXr M z h⟩)
        simp [g, extZero, hnot]
      have hg2 : g (swapXr e z) = 0 := by
        have hnot : ¬ inBox M (swapXr e z) := fun h =>
          hswS (Finset.mem_image.mpr ⟨ofXr M (swapXr e z) h, Finset.mem_univ _, toXr_ofXr M _ h⟩)
        simp [g, extZero, hnot]
      rw [hg1, hg2]; ring
    rw [tsum_eq_sum (s := S') hzero_out]
    have hinv_S' : ∀ z ∈ S', swapXr e z ∈ S' := fun z hz => by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, h1, rfl⟩)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        rw [swapXr_involutive]; exact Finset.mem_union_left _ hw
    have hbij : (∑ z ∈ S', g (swapXr e z) ^ 2) = ∑ z ∈ S', g z ^ 2 :=
      Finset.sum_bij (fun z _ => swapXr e z) hinv_S'
        (fun a _ b _ h => by have := congrArg (swapXr e) h; simpa [swapXr_involutive] using this)
        (fun b hb => ⟨swapXr e b, hinv_S' b hb, swapXr_involutive e b⟩)
        (fun _ _ => rfl)
    have hbij2 : (∑ z ∈ S', g (swapXr e z) * g z) = ∑ z ∈ S', g z * g (swapXr e z) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hexp : (∑ z ∈ S', (g (swapXr e z) - g z) ^ 2) =
        2 * ∑ z ∈ S', (g z ^ 2 - g z * g (swapXr e z)) := by
      have h1 : (∑ z ∈ S', (g (swapXr e z) - g z) ^ 2) =
          (∑ z ∈ S', g (swapXr e z) ^ 2) - 2 * (∑ z ∈ S', g z * g (swapXr e z)) + ∑ z ∈ S', g z ^ 2 := by
        calc ∑ z ∈ S', (g (swapXr e z) - g z) ^ 2
            = ∑ z ∈ S', (g (swapXr e z) ^ 2 - 2 * (g z * g (swapXr e z)) + g z ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ z ∈ S', g (swapXr e z) ^ 2) - (∑ z ∈ S', 2 * (g z * g (swapXr e z))) +
              (∑ z ∈ S', g z ^ 2) := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [← Finset.mul_sum]
      rw [h1, hbij, Finset.sum_sub_distrib]; ring
    rw [hexp]
    have hS_eq : (∑ z ∈ S', (g z ^ 2 - g z * g (swapXr e z))) =
        ∑ z ∈ S, (g z ^ 2 - g z * g (swapXr e z)) := by
      refine (Finset.sum_subset Finset.subset_union_left fun z _ hzS => ?_).symm
      have hg0 : g z = 0 := by
        have hnot : ¬ inBox M z := fun h => hzS (Finset.mem_image.mpr ⟨ofXr M z h, Finset.mem_univ _, toXr_ofXr M z h⟩)
        simp [g, extZero, hnot]
      rw [hg0]; ring
    rw [hS_eq, Finset.sum_image (fun a _ b _ h => toXr_injective h)]
    have hL : -(∑ x : SM d r M, f x * (edgeMat d r M e *ᵥ f) x) =
        ∑ x : SM d r M, (f x ^ 2 - f x * g (swapXr e (toXr x))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [edgeMat_mulVec]; dsimp only [g]; ring
    rw [hL]
    have hR : (1 / 2 : ℝ) * (2 * ∑ x : SM d r M, (g (toXr x) ^ 2 - g (toXr x) * g (swapXr e (toXr x)))) =
        ∑ x : SM d r M, (f x ^ 2 - f x * g (swapXr e (toXr x))) := by
      rw [← mul_assoc]; norm_num
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [g, extZero_toXr]
    exact hR.symm
  have hLsum : -(∑ x : SM d r M, f x * (Lkill d r M *ᵥ f) x) =
      ∑ e ∈ boxEdges d M, -(∑ x : SM d r M, f x * (edgeMat d r M e *ᵥ f) x) := by
    have hmv : ∀ x : SM d r M, (Lkill d r M *ᵥ f) x = ∑ e ∈ boxEdges d M, (edgeMat d r M e *ᵥ f) x := fun x => by
      simp only [Lkill, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hmv, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  rw [hLsum]
  simp_rw [h_edge, ← Finset.mul_sum]
  unfold energyXr
  congr 1
  -- Swap `∑' z, ∑' e` into `∑ e ∈ boxEdges d M, ∑' z` using finite support!
  let S : Finset (Xr d r) := Finset.univ.image (@toXr d r M)
  let Sbox : Finset (Xr d r) := S ∪ (boxEdges d M).biUnion (fun e => S.image (swapXr e))
  have hzero_pair : ∀ (z : Xr d r) (e : Edge d),
      (z ∉ Sbox ∨ e ∉ boxEdges d M) → (extZero f (swapXr e z) - extZero f z) ^ 2 = 0 := by
    intro z e hne
    rcases hne with hz | he
    · by_cases he' : e ∈ boxEdges d M
      · have hzS : z ∉ S := fun h => hz (Finset.mem_union_left _ h)
        have hswS : swapXr e z ∉ S := fun h =>
          hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨e, he', Finset.mem_image.mpr ⟨swapXr e z, h, swapXr_involutive e z⟩⟩))
        have hg1 : extZero f z = 0 := by
          have hnot : ¬ inBox M z := fun h => hzS (Finset.mem_image.mpr ⟨ofXr M z h, Finset.mem_univ _, toXr_ofXr M z h⟩)
          simp [extZero, hnot]
        have hg2 : extZero f (swapXr e z) = 0 := by
          have hnot : ¬ inBox M (swapXr e z) := fun h =>
            hswS (Finset.mem_image.mpr ⟨ofXr M (swapXr e z) h, Finset.mem_univ _, toXr_ofXr M _ h⟩)
          simp [extZero, hnot]
        rw [hg1, hg2]; ring
      · by_cases hzin : inBox M z
        · rw [swapXr_eq_self_of_not_mem_boxEdges he' hzin]; ring
        · have hsw_not : ¬ inBox M (swapXr e z) := fun hsw => by
            have heq := swapXr_eq_self_of_not_mem_boxEdges he' hsw
            rw [swapXr_involutive] at heq
            exact hzin (heq.symm ▸ hsw)
          simp [extZero, hzin, hsw_not]
    · by_cases hzin : inBox M z
      · rw [swapXr_eq_self_of_not_mem_boxEdges he hzin]; ring
      · have hsw_not : ¬ inBox M (swapXr e z) := fun hsw => by
          have heq := swapXr_eq_self_of_not_mem_boxEdges he hsw
          rw [swapXr_involutive] at heq
          exact hzin (heq.symm ▸ hsw)
        simp [extZero, hzin, hsw_not]
  have hL1 : (∑ e ∈ boxEdges d M, ∑' z : Xr d r, (extZero f (swapXr e z) - extZero f z) ^ 2) =
      ∑ e ∈ boxEdges d M, ∑ z ∈ Sbox, (extZero f (swapXr e z) - extZero f z) ^ 2 :=
    Finset.sum_congr rfl fun e _ => tsum_eq_sum fun z hz => hzero_pair z e (Or.inl hz)
  have hR1 : (∑' z : Xr d r, ∑' e : Edge d, (extZero f (swapXr e z) - extZero f z) ^ 2) =
      ∑ z ∈ Sbox, ∑ e ∈ boxEdges d M, (extZero f (swapXr e z) - extZero f z) ^ 2 := by
    rw [tsum_eq_sum (s := Sbox) (fun z hz => by
      rw [tsum_eq_sum (s := ∅) (fun e _ => hzero_pair z e (Or.inl hz)), Finset.sum_empty])]
    exact Finset.sum_congr rfl fun z _ => tsum_eq_sum fun e he => hzero_pair z e (Or.inr he)
  rw [hL1, hR1, Finset.sum_comm]

/-! ### Separated killed generator `Lsep` (distance `≥ 2` between all pairs of particles) -/

def isSepBox {d r : ℕ} (M : ℕ) (z : Xr d r) : Prop :=
  inBox M z ∧ ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (z.1 u) (z.1 v)

abbrev Ssep (d r M : ℕ) := {x : SM d r M // ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (x.1 u).1 (x.1 v).1}

def toXrSep {d r M : ℕ} (x : Ssep d r M) : Xr d r := toXr x.1

lemma toXrSep_injective {d r M : ℕ} : Function.Injective (@toXrSep d r M) :=
  fun _ _ h => Subtype.ext (toXr_injective h)

def ofXrSep {d r : ℕ} (M : ℕ) (z : Xr d r) (hz : isSepBox M z) : Ssep d r M :=
  ⟨ofXr M z hz.1, hz.2⟩

lemma toXrSep_ofXrSep {d r : ℕ} (M : ℕ) (z : Xr d r) (hz : isSepBox M z) :
    toXrSep (ofXrSep M z hz) = z := toXr_ofXr M z hz.1

lemma isSepBox_toXrSep {d r M : ℕ} (x : Ssep d r M) : isSepBox M (toXrSep x) :=
  ⟨inBox_toXr x.1, x.2⟩

/-- Elementary edge operator matrix on `Ssep d r M` (killed upon exiting box OR reaching `l1Dist ≤ 1`). -/
def edgeMatSep (d r M : ℕ) (e : Edge d) : Matrix (Ssep d r M) (Ssep d r M) ℝ :=
  fun x y =>
    (if h : isSepBox M (swapXr e (toXrSep x)) then
      if ofXrSep M (swapXr e (toXrSep x)) h = y then 1 else 0 else 0) -
    (if x = y then 1 else 0)

def Lsep (d r M : ℕ) : Matrix (Ssep d r M) (Ssep d r M) ℝ :=
  ∑ e ∈ boxEdges d M, edgeMatSep d r M e

def Psep (d r M : ℕ) (t : ℝ) : Matrix (Ssep d r M) (Ssep d r M) ℝ :=
  matSemigroup (Lsep d r M) t

lemma edgeMatSep_symm (d r M : ℕ) (e : Edge d) (x y : Ssep d r M) :
    edgeMatSep d r M e x y = edgeMatSep d r M e y x := by
  unfold edgeMatSep
  have h1 : (if h : isSepBox M (swapXr e (toXrSep x)) then
      if ofXrSep M (swapXr e (toXrSep x)) h = y then (1 : ℝ) else 0 else 0) =
      (if h : isSepBox M (swapXr e (toXrSep y)) then
      if ofXrSep M (swapXr e (toXrSep y)) h = x then (1 : ℝ) else 0 else 0) := by
    by_cases hx : isSepBox M (swapXr e (toXrSep x)) <;> by_cases hy : isSepBox M (swapXr e (toXrSep y))
    · simp only [hx, hy, ↓reduceDIte]
      have hiff : ofXrSep M (swapXr e (toXrSep x)) hx = y ↔ ofXrSep M (swapXr e (toXrSep y)) hy = x := by
        constructor <;> intro heq
        · apply toXrSep_injective; rw [toXrSep_ofXrSep, ← heq, toXrSep_ofXrSep, swapXr_involutive]
        · apply toXrSep_injective; rw [toXrSep_ofXrSep, ← heq, toXrSep_ofXrSep, swapXr_involutive]
      simp [hiff]
    · simp only [hx, hy, ↓reduceDIte]
      split_ifs with heq
      · exfalso; apply hy
        have : swapXr e (toXrSep y) = toXrSep x := by
          rw [← heq, toXrSep_ofXrSep, swapXr_involutive]
        rw [this]; exact isSepBox_toXrSep x
      · rfl
    · simp only [hx, hy, ↓reduceDIte]
      split_ifs with heq
      · exfalso; apply hx
        have : swapXr e (toXrSep x) = toXrSep y := by
          rw [← heq, toXrSep_ofXrSep, swapXr_involutive]
        rw [this]; exact isSepBox_toXrSep y
      · rfl
    · simp only [hx, hy, ↓reduceDIte]
  rw [h1]; congr 1; simp [eq_comm]

lemma Lsep_symm (d r M : ℕ) (x y : Ssep d r M) : Lsep d r M x y = Lsep d r M y x := by
  unfold Lsep; simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun e _ => edgeMatSep_symm d r M e x y

lemma Lsep_off_nonneg (d r M : ℕ) {x y : Ssep d r M} (hxy : x ≠ y) : 0 ≤ Lsep d r M x y := by
  unfold Lsep; simp only [Matrix.sum_apply]
  refine Finset.sum_nonneg fun e _ => ?_
  unfold edgeMatSep; simp only [hxy, ↓reduceIte, sub_zero]; split_ifs <;> norm_num

lemma Lsep_row_sum_nonpos (d r M : ℕ) (x : Ssep d r M) : ∑ y : Ssep d r M, Lsep d r M x y ≤ 0 := by
  unfold Lsep; simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun e _ => ?_
  unfold edgeMatSep; rw [Finset.sum_sub_distrib]
  have h2 : (∑ y : Ssep d r M, if x = y then (1 : ℝ) else 0) = 1 := by simp
  rw [h2]; split_ifs <;> simp

lemma Lsep_diag_ge_boxEdges (d r M : ℕ) (x : Ssep d r M) :
    -Lsep d r M x x ≤ ((boxEdges d M).card : ℝ) := by
  unfold Lsep; simp only [Matrix.sum_apply]
  have h1 : -((boxEdges d M).card : ℝ) ≤ ∑ e ∈ boxEdges d M, edgeMatSep d r M e x x := by
    calc -((boxEdges d M).card : ℝ) = ∑ _e ∈ boxEdges d M, (-1 : ℝ) := by simp
      _ ≤ ∑ e ∈ boxEdges d M, edgeMatSep d r M e x x :=
          Finset.sum_le_sum fun e _ => by unfold edgeMatSep; simp only [↓reduceIte]; split_ifs <;> norm_num
  linarith

/-- Single-particle step of particle `u` in direction `(i, b) : Fin d × Bool` on `Fin r → Lat d`. -/
def rwStep {d r : ℕ} (u : Fin r) (dir : Fin d × Bool) (x : Fin r → Lat d) : Fin r → Lat d :=
  Function.update x u (fun j => x u j + if j = dir.1 then (if dir.2 then 1 else -1) else 0)

/-- The edge `e : Edge d` corresponding to a particle at `z` stepping in direction `(i, b)`. -/
def edgeOfDir {d : ℕ} (z : Lat d) (dir : Fin d × Bool) : Edge d :=
  if dir.2 then (z, dir.1)
  else (fun j => z j - if j = dir.1 then 1 else 0, dir.1)

lemma edgeOfDir_touches {d : ℕ} (z : Lat d) (dir : Fin d × Bool) :
    edgeTouches (edgeOfDir z dir) z := by
  rcases dir with ⟨i, b⟩
  cases b
  · right; funext j; simp only [edgeOfDir, edgeTip, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
  · left; simp [edgeOfDir]

lemma swapSite_edgeOfDir {d : ℕ} (z : Lat d) (dir : Fin d × Bool) :
    swapSite (edgeOfDir z dir) z =
      fun j => z j + if j = dir.1 then (if dir.2 then 1 else -1) else 0 := by
  rcases dir with ⟨i, b⟩
  cases b
  · have htip : edgeTip (edgeOfDir z (i, false)) = z := by
      funext j; simp only [edgeOfDir, edgeTip, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    have hsw : swapSite (edgeOfDir z (i, false)) z = (edgeOfDir z (i, false)).1 := by
      conv_lhs => rw [swapSite]; arg 2; rw [← htip]
      exact Equiv.swap_apply_right _ _
    rw [hsw]
    funext j; simp only [edgeOfDir, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
  · simp only [edgeOfDir, ↓reduceIte, swapSite, Equiv.swap_apply_left]
    rfl

lemma Lsep_eq_rw_sum (d r M : ℕ) (x y : Ssep d r M) :
    Lsep d r M x y =
      ∑ u : Fin r, ∑ dir : Fin d × Bool,
        edgeMatSep d r M (edgeOfDir ((toXrSep x).1 u) dir) x y := by
  unfold Lsep
  simp only [Matrix.sum_apply]
  have hact_sub : activeEdges (toXrSep x) ⊆ boxEdges d M := by
    intro e he
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp he
    exact touches_mem_boxEdges (inBox_toXr x.1 u) (mem_incidentEdges_iff.mp hu)
  rw [← Finset.sum_subset hact_sub (fun e _ hne => by
    have hself : swapXr e (toXrSep x) = toXrSep x := swapXr_eq_self_of_not_mem_activeEdges hne
    unfold edgeMatSep
    have hsep : isSepBox M (swapXr e (toXrSep x)) := hself.symm ▸ isSepBox_toXrSep x
    simp only [hsep, ↓reduceDIte]
    have heq : ofXrSep M (swapXr e (toXrSep x)) hsep = x :=
      toXrSep_injective (by rw [toXrSep_ofXrSep, hself])
    rw [heq, sub_self])]
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_bij (fun (p : Fin r × (Fin d × Bool)) _ => edgeOfDir ((toXrSep x).1 p.1) p.2)
    (fun p _ => Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
      mem_incidentEdges_iff.mpr (edgeOfDir_touches _ _)⟩)
    (fun p1 _ p2 _ heq => ?_)
    (fun e he => ?_)
    (fun _ _ => rfl)).symm
  · have hu : p1.1 = p2.1 := by
      by_contra hne
      have ht1 : edgeTouches (edgeOfDir ((toXrSep x).1 p1.1) p1.2) ((toXrSep x).1 p1.1) :=
        edgeOfDir_touches _ _
      have ht2 : edgeTouches (edgeOfDir ((toXrSep x).1 p1.1) p1.2) ((toXrSep x).1 p2.1) :=
        heq ▸ edgeOfDir_touches _ _
      have hdist : l1Dist ((toXrSep x).1 p1.1) ((toXrSep x).1 p2.1) ≤ 1 := by
        rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
        · rw [h1, h2, l1Dist_self]; omega
        · rw [h1, h2, l1Dist_comm]
          have := l1Dist_swapSite_le (edgeOfDir ((toXrSep x).1 p1.1) p1.2) (edgeOfDir ((toXrSep x).1 p1.1) p1.2).1
          simpa [swapSite] using this
        · rw [h1, h2]
          have := l1Dist_swapSite_le (edgeOfDir ((toXrSep x).1 p1.1) p1.2) (edgeOfDir ((toXrSep x).1 p1.1) p1.2).1
          simpa [swapSite] using this
        · rw [h1, h2, l1Dist_self]; omega
      have hsep : 2 ≤ l1Dist ((toXrSep x).1 p1.1) ((toXrSep x).1 p2.1) := x.2 p1.1 p2.1 hne
      omega
    rcases p1 with ⟨u1, i1, b1⟩
    rcases p2 with ⟨u2, i2, b2⟩
    dsimp only at hu; subst hu
    have hi : i1 = i2 := by
      have h2 := congrArg Prod.snd heq
      cases b1 <;> cases b2 <;> simpa [edgeOfDir] using h2
    subst hi
    have hb : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · exfalso
        have h1 := congrFun (congrArg Prod.fst heq) i1
        simp [edgeOfDir] at h1
      · exfalso
        have h1 := congrFun (congrArg Prod.fst heq) i1
        simp [edgeOfDir] at h1
        omega
      · rfl
    subst hb; rfl
  · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp he
    rcases mem_incidentEdges_iff.mp hu with h1 | h2
    · refine ⟨(u, e.2, true), Finset.mem_univ _, ?_⟩
      exact Prod.ext h1 rfl
    · refine ⟨(u, e.2, false), Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ rfl
      funext j; simp only [edgeOfDir, Bool.false_eq_true, ↓reduceIte, h2, edgeTip]
      split_ifs <;> ring

lemma swapXr_edgeOfDir_eq_rwStep {d r M : ℕ} (x : Ssep d r M) (u : Fin r) (dir : Fin d × Bool) :
    (swapXr (edgeOfDir ((toXrSep x).1 u) dir) (toXrSep x)).1 = rwStep u dir (toXrSep x).1 := by
  funext v j
  by_cases hv : v = u
  · subst hv
    simp only [rwStep, Function.update_self, swapXr]
    exact congrFun (swapSite_edgeOfDir ((toXrSep x).1 v) dir) j
  · simp only [rwStep, Function.update_of_ne hv, swapXr]
    have hnt : ¬ edgeTouches (edgeOfDir ((toXrSep x).1 u) dir) ((toXrSep x).1 v) := by
      intro htv
      have h1 : l1Dist ((toXrSep x).1 u) ((toXrSep x).1 v) ≤ 1 := by
        rcases edgeOfDir_touches ((toXrSep x).1 u) dir with hu1 | hu2 <;>
        rcases htv with hv1 | hv2
        · rw [hu1, hv1, l1Dist_self]; omega
        · rw [hu1, hv2, l1Dist_comm]
          have := l1Dist_swapSite_le (edgeOfDir ((toXrSep x).1 u) dir) (edgeOfDir ((toXrSep x).1 u) dir).1
          simpa [swapSite] using this
        · rw [hu2, hv1]
          have := l1Dist_swapSite_le (edgeOfDir ((toXrSep x).1 u) dir) (edgeOfDir ((toXrSep x).1 u) dir).1
          simpa [swapSite] using this
        · rw [hu2, hv2, l1Dist_self]; omega
      have h2 : 2 ≤ l1Dist ((toXrSep x).1 u) ((toXrSep x).1 v) := x.2 u v (Ne.symm hv)
      omega
    exact congrFun (swapSite_apply_of_not_touches hnt) j

lemma Lsep_diag_ge_rw (d r M : ℕ) (x : Ssep d r M) :
    -Lsep d r M x x ≤ ((2 * r * d : ℕ) : ℝ) := by
  rw [Lsep_eq_rw_sum]
  have hterm : ∀ (u : Fin r) (dir : Fin d × Bool),
      (-1 : ℝ) ≤ edgeMatSep d r M (edgeOfDir ((toXrSep x).1 u) dir) x x := fun u dir => by
    unfold edgeMatSep; simp only [↓reduceIte]; split_ifs <;> norm_num
  have hsum : -((2 * r * d : ℕ) : ℝ) ≤ ∑ u : Fin r, ∑ dir : Fin d × Bool,
      edgeMatSep d r M (edgeOfDir ((toXrSep x).1 u) dir) x x := by
    calc -((2 * r * d : ℕ) : ℝ) = ∑ _u : Fin r, ∑ _dir : Fin d × Bool, (-1 : ℝ) := by
          simp; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun dir _ => hterm u dir
  linarith

/-! ## Section 3: Nash ODE `(24a)` and Exponential-Tilt Off-Diagonal Bound `(24b)` -/

/-- `ℓ^∞` distance between two configurations in `X_r`. -/
def linfDistXr {d r : ℕ} (x y : Xr d r) : ℕ :=
  Finset.univ.sup fun u : Fin r => linfDist (x.1 u) (y.1 u)

/-- **Nash ODE bound `(24a)`**:
For `d ≥ 3, r ≥ 1`, there exists `C > 0` (independent of `M, x, y, t`) such that
`Pkill d r M t x y ≤ C * (1 + t)^(-(r * d) / 2)` for all `t ≥ 0`. -/
theorem Pkill_on_diag_bound (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (x y : SM d r M) (t : ℝ), 0 ≤ t →
      Pkill d r M t x y ≤ C * (1 + t) ^ (-(((r * d : ℕ) : ℝ) / 2)) := by
  obtain ⟨CN, hCN_pos, hNash⟩ := nash_Xr d r hd hr
  let D : ℝ := ((r * d : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by nlinarith)
  let α : ℝ := 2 / D
  have hα_pos : 0 < α := div_pos (by norm_num) hD_pos
  let c₀ : ℝ := α / CN
  have hc₀_pos : 0 < c₀ := div_pos hα_pos hCN_pos
  let c_min : ℝ := min 1 c₀
  have hc_min_pos : 0 < c_min := lt_min (by norm_num) hc₀_pos
  let C : ℝ := c_min ^ (-(D / 2))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hc_min_pos _
  refine ⟨C, hC_pos, fun M x y t ht => ?_⟩
  -- For any `x₀ : SM d r M`, prove `J(s) := ∑ z, (Pkill s x₀ z)^2 ≤ (1 + 2 c₀ s)^(-D/2)`!
  have hJ_bd : ∀ (x₀ : SM d r M) (s : ℝ), 0 ≤ s →
      ∑ z : SM d r M, (Pkill d r M s x₀ z) ^ 2 ≤ (1 + 2 * c₀ * s) ^ (-(D / 2)) := by
    intro x₀ s hs
    let u : ℝ → SM d r M → ℝ := fun τ z => Pkill d r M τ x₀ z
    let J : ℝ → ℝ := fun τ => ∑ z : SM d r M, (u τ z) ^ 2
    have hJ_pos : ∀ τ : ℝ, 0 < J τ := fun τ => by
      have hne : ∃ z : SM d r M, u τ z ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 : (Pkill d r M τ * Pkill d r M (-τ)) x₀ x₀ = 1 := by
          unfold Pkill; rw [← matSemigroup_add, add_neg_cancel, matSemigroup_zero]; simp
        have h0 : (Pkill d r M τ * Pkill d r M (-τ)) x₀ x₀ = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun z _ => by
            change u τ z * Pkill d r M (-τ) z x₀ = 0
            rw [hall z, zero_mul]
        linarith
      obtain ⟨z₀, hz₀⟩ := hne
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hz₀)
        (Finset.single_le_sum (f := fun z => (u τ z) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z₀))
    have hJ_deriv : ∀ τ : ℝ, HasDerivAt J (-2 * energyXr d r (extZero (u τ))) τ := fun τ => by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun z _ =>
        (hasDerivAt_matSemigroup_apply (Lkill d r M) τ x₀ z).fun_pow 2
      have hder : (∑ z : SM d r M, 2 * (u τ z) ^ (2 - 1) * (Pkill d r M τ * Lkill d r M) x₀ z) =
          -2 * energyXr d r (extZero (u τ)) := by
        have hmv : ∀ z : SM d r M, (Pkill d r M τ * Lkill d r M) x₀ z = (Lkill d r M *ᵥ u τ) z := fun z => by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u]
          refine Finset.sum_congr rfl fun w _ => by rw [Lkill_symm d r M z w]; ring
        have hsum : (∑ z : SM d r M, 2 * (u τ z) ^ (2 - 1) * (Pkill d r M τ * Lkill d r M) x₀ z) =
            2 * ∑ z : SM d r M, u τ z * (Lkill d r M *ᵥ u τ) z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by rw [hmv z]; ring
        rw [hsum, ← quadratic_Lkill_eq_energyXr (u τ)]
        ring
      exact h1.congr_deriv (by simpa [u, Pkill] using hder)
    have hNash_step : ∀ τ : ℝ, 0 ≤ τ →
        (J τ) ^ (1 + α) ≤ CN * energyXr d r (extZero (u τ)) := fun τ hτ => by
      have h1 := hNash (extZero (u τ)) (extZero_finite_support (u τ))
      rw [tsum_extZero_sq (u τ), tsum_extZero_abs (u τ)] at h1
      have hL1 : (∑ z : SM d r M, |u τ z|) ≤ 1 := by
        calc ∑ z : SM d r M, |u τ z| = ∑ z : SM d r M, Pkill d r M τ x₀ z :=
              Finset.sum_congr rfl fun z _ =>
                abs_of_nonneg (matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) hτ x₀ z)
          _ ≤ 1 := matSemigroup_row_sum_le_one (fun _ _ => Lkill_off_nonneg d r M)
              (Lkill_row_sum_nonpos d r M) hτ x₀
      have hL1_nn : 0 ≤ ∑ z : SM d r M, |u τ z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hpow_le : (∑ z : SM d r M, |u τ z|) ^ ((4 : ℝ) / D) ≤ 1 :=
        Real.rpow_le_one hL1_nn hL1 (by positivity)
      have hE_nn : 0 ≤ energyXr d r (extZero (u τ)) := by
        unfold energyXr
        exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)
      exact h1.trans (mul_le_of_le_one_right (mul_nonneg hCN_pos.le hE_nn) hpow_le)
    let H : ℝ → ℝ := fun τ => (J τ) ^ (-α) - 2 * c₀ * τ
    have hH_deriv : ∀ τ : ℝ, HasDerivAt H
        ((-α) * (J τ) ^ (-α - 1) * (-2 * energyXr d r (extZero (u τ))) - 2 * c₀) τ := fun τ => by
      have h1 : HasDerivAt (fun τ => (J τ) ^ (-α))
          ((-α) * (J τ) ^ (-α - 1) * (-2 * energyXr d r (extZero (u τ)))) τ := by
        have hp := (hJ_deriv τ).rpow_const (p := -α) (Or.inl (hJ_pos τ).ne')
        exact hp.congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ => 2 * c₀ * τ) (2 * c₀) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * c₀)
      exact h1.sub h2
    have hH_mono : MonotoneOn H (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun τ _ => (hH_deriv τ).continuousAt.continuousWithinAt)
        (fun τ _ => (hH_deriv τ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => ?_)
      rw [(hH_deriv τ).deriv]
      have hτ0 : 0 ≤ τ := le_of_lt (by simpa [interior_Ici] using hτ)
      have hN := hNash_step τ hτ0
      have hJ_gt : 0 < J τ := hJ_pos τ
      have hpow_mul : (J τ) ^ (-α - 1) * (J τ) ^ (1 + α) = 1 := by
        rw [← Real.rpow_add hJ_gt, show -α - 1 + (1 + α) = 0 by ring, Real.rpow_zero]
      have h2 : 2 * c₀ ≤ 2 * α * (J τ) ^ (-α - 1) * energyXr d r (extZero (u τ)) := by
        have h3 : (J τ) ^ (-α - 1) * (J τ) ^ (1 + α) ≤ (J τ) ^ (-α - 1) * (CN * energyXr d r (extZero (u τ))) :=
          mul_le_mul_of_nonneg_left hN (Real.rpow_pos_of_pos hJ_gt _).le
        rw [hpow_mul] at h3
        have h4 : 1 / CN ≤ (J τ) ^ (-α - 1) * energyXr d r (extZero (u τ)) := by
          rw [div_le_iff₀ hCN_pos]; linarith
        have h5 : 2 * α * (1 / CN) ≤ 2 * α * ((J τ) ^ (-α - 1) * energyXr d r (extZero (u τ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        have hc_eq : 2 * c₀ = 2 * α * (1 / CN) := by dsimp only [c₀]; ring
        linarith
      linarith
    have hH0 : H 0 = 1 := by
      have hJ0 : J 0 = 1 := by
        simp only [J, u, Pkill, matSemigroup_zero, Matrix.one_apply]
        rw [Finset.sum_eq_single x₀ (fun z _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ x₀) h)]
        simp
      simp [H, hJ0]
    have hHs : 1 ≤ H s := hH0 ▸ hH_mono (Set.mem_Ici.mpr le_rfl) hs hs
    have hJ_inv : 1 + 2 * c₀ * s ≤ (J s) ^ (-α) := by dsimp only [H] at hHs; linarith
    have hbase_pos : 0 < 1 + 2 * c₀ * s := by positivity
    have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hJ_inv (show -(D / 2) ≤ 0 by linarith)
    have hrpow_id : ((J s) ^ (-α)) ^ (-(D / 2)) = J s := by
      rw [← Real.rpow_mul (hJ_pos s).le]
      have hexp : (-α) * (-(D / 2)) = 1 := by dsimp only [α]; field_simp [hD_pos.ne']
      rw [hexp, Real.rpow_one]
    rwa [hrpow_id] at h1
  -- Half-time Cauchy-Schwarz: `Pkill t x y = ∑ z, Pkill (t/2) x z * Pkill (t/2) y z`!
  have hsplit : Pkill d r M t x y = ∑ z : SM d r M, Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z := by
    have hadd : t / 2 + t / 2 = t := by ring
    have h1 : Pkill d r M (t / 2 + t / 2) x y =
        ∑ z : SM d r M, Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z := by
      unfold Pkill
      rw [matSemigroup_add, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => by rw [matSemigroup_symm (Lkill_symm d r M) (t / 2) z y]
    rwa [hadd] at h1
  have hcs : Pkill d r M t x y ≤
      Real.sqrt (∑ z : SM d r M, (Pkill d r M (t / 2) x z) ^ 2) *
      Real.sqrt (∑ z : SM d r M, (Pkill d r M (t / 2) y z) ^ 2) := by
    rw [hsplit]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (SM d r M)))
      (fun z => Pkill d r M (t / 2) x z) (fun z => Pkill d r M (t / 2) y z)
    have hnn : 0 ≤ ∑ z : SM d r M, Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z :=
      Finset.sum_nonneg fun z _ =>
        mul_nonneg (matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith) x z)
          (matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith) y z)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have ht2 : 0 ≤ t / 2 := by linarith
  have hJx := hJ_bd x (t / 2) ht2
  have hJy := hJ_bd y (t / 2) ht2
  have h2c : 2 * c₀ * (t / 2) = c₀ * t := by ring
  rw [h2c] at hJx hJy
  have hbase_le : c_min * (1 + t) ≤ 1 + c₀ * t := by
    have h1 : c_min ≤ 1 := min_le_left _ _
    have h2 : c_min ≤ c₀ := min_le_right _ _
    nlinarith
  calc Pkill d r M t x y
      ≤ Real.sqrt ((1 + c₀ * t) ^ (-(D / 2))) * Real.sqrt ((1 + c₀ * t) ^ (-(D / 2))) :=
        hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hJx) (Real.sqrt_le_sqrt hJy) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (1 + c₀ * t) ^ (-(D / 2)) := Real.mul_self_sqrt (Real.rpow_nonneg (by positivity) _)
    _ ≤ (c_min * (1 + t)) ^ (-(D / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
    _ = C * (1 + t) ^ (-(D / 2)) := Real.mul_rpow hc_min_pos.le (by linarith)

/-- Exponential-tilt ODE bound for a single coordinate `(u₀, i₀)` and sign `σ ∈ {1, -1}`. -/
lemma Pkill_exp_tilt_bound {d r M : ℕ} (x₀ : SM d r M) (u₀ : Fin r) (i₀ : Fin d)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {θ t : ℝ} (ht : 0 ≤ t) :
    ∑ z : SM d r M, Pkill d r M t x₀ z *
      Real.exp (θ * σ * (((z.1 u₀).1 i₀ - (x₀.1 u₀).1 i₀ : ℤ) : ℝ)) ≤
      Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * t) := by
  let w : SM d r M → ℝ := fun z =>
    Real.exp (θ * σ * (((z.1 u₀).1 i₀ - (x₀.1 u₀).1 i₀ : ℤ) : ℝ))
  have hw_pos : ∀ z : SM d r M, 0 < w z := fun _ => Real.exp_pos _
  -- Bound `(Lkill *ᵥ w) y ≤ (e^θ + e^{-θ} - 2) * w y` for EVERY `y : SM d r M`!
  have hLw_le : ∀ y : SM d r M, (Lkill d r M *ᵥ w) y ≤ (Real.exp θ + Real.exp (-θ) - 2) * w y := by
    intro y
    have hmv : (Lkill d r M *ᵥ w) y = ∑ e ∈ boxEdges d M, (edgeMat d r M e *ᵥ w) y := by
      simp only [Lkill, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmv]
    let ePlus : Edge d := ((y.1 u₀).1, i₀)
    let eMinus : Edge d := (fun j => (y.1 u₀).1 j - if j = i₀ then 1 else 0, i₀)
    have hne_pm : ePlus ≠ eMinus := by
      intro h
      have h1 := congrFun (congrArg Prod.fst h) i₀
      simp [ePlus, eMinus] at h1
      omega
    have hmem_p : ePlus ∈ boxEdges d M :=
      touches_mem_boxEdges (y.1 u₀).2 (Or.inl rfl)
    have hmem_m : eMinus ∈ boxEdges d M :=
      touches_mem_boxEdges (y.1 u₀).2 (Or.inr (by funext j; dsimp only [eMinus, edgeTip]; split_ifs <;> ring))
    have hother_le : ∀ e ∈ boxEdges d M, e ≠ ePlus → e ≠ eMinus → (edgeMat d r M e *ᵥ w) y ≤ 0 := by
      intro e _ hep hem
      rw [edgeMat_mulVec]
      -- Show `swapSite e ((y.1 u₀).1) i₀ = (y.1 u₀).1 i₀`!
      have hcoord : (swapXr e (toXr y)).1 u₀ i₀ = (y.1 u₀).1 i₀ := by
        change swapSite e ((y.1 u₀).1) i₀ = (y.1 u₀).1 i₀
        by_cases h1 : (y.1 u₀).1 = e.1
        · have hei : e.2 ≠ i₀ := fun he2 => hep (Prod.ext h1.symm he2)
          rw [h1, swapSite, Equiv.swap_apply_left, edgeTip]
          simp [hei.symm]
        · by_cases h2 : (y.1 u₀).1 = edgeTip e
          · have hei : e.2 ≠ i₀ := fun he2 => by
              apply hem; refine Prod.ext ?_ he2
              funext j; dsimp only [eMinus]
              have h3 := congrFun h2 j; simp only [edgeTip, he2] at h3
              split_ifs at h3 ⊢ <;> omega
            have h3 := congrFun h2 i₀
            simp [edgeTip, hei.symm] at h3
            conv_lhs => rw [h2]; rw [swapSite, Equiv.swap_apply_right]
            exact h3.symm
          · rw [swapSite, Equiv.swap_apply_of_ne_of_ne h1 h2]
      unfold extZero
      split_ifs with h
      · have hw_eq : w (ofXr M (swapXr e (toXr y)) h) = w y := by
          dsimp only [w]
          congr 2; congr 1
          change (swapXr e (toXr y)).1 u₀ i₀ - (x₀.1 u₀).1 i₀ = (y.1 u₀).1 i₀ - (x₀.1 u₀).1 i₀
          rw [hcoord]
        rw [hw_eq, sub_self]
      · linarith [hw_pos y]
    have hp_le : (edgeMat d r M ePlus *ᵥ w) y ≤ (Real.exp (θ * σ) - 1) * w y := by
      rw [edgeMat_mulVec]
      unfold extZero
      split_ifs with h
      · have hcoord : (swapXr ePlus (toXr y)).1 u₀ i₀ = (y.1 u₀).1 i₀ + 1 := by
          change swapSite ePlus ((y.1 u₀).1) i₀ = (y.1 u₀).1 i₀ + 1
          simp [ePlus, swapSite, edgeTip]
        have hw_eq : w (ofXr M (swapXr ePlus (toXr y)) h) = Real.exp (θ * σ) * w y := by
          dsimp only [w]
          rw [← Real.exp_add]
          congr 1
          change θ * σ * (((swapXr ePlus (toXr y)).1 u₀ i₀ - (x₀.1 u₀).1 i₀ : ℤ) : ℝ) = _
          rw [hcoord]; push_cast; ring
        rw [hw_eq]; linarith
      · have : 0 ≤ Real.exp (θ * σ) * w y := mul_nonneg (Real.exp_nonneg _) (hw_pos y).le
        linarith
    have hm_le : (edgeMat d r M eMinus *ᵥ w) y ≤ (Real.exp (-(θ * σ)) - 1) * w y := by
      rw [edgeMat_mulVec]
      unfold extZero
      split_ifs with h
      · have htip : edgeTip eMinus = (y.1 u₀).1 := by
          funext j; simp only [eMinus, edgeTip]; split_ifs <;> ring
        have hcoord : (swapXr eMinus (toXr y)).1 u₀ i₀ = (y.1 u₀).1 i₀ - 1 := by
          change swapSite eMinus ((y.1 u₀).1) i₀ = (y.1 u₀).1 i₀ - 1
          have hsw : swapSite eMinus ((y.1 u₀).1) = eMinus.1 := by
            conv_lhs => rw [swapSite]; arg 2; rw [← htip]
            exact Equiv.swap_apply_right _ _
          rw [hsw]; simp [eMinus]
        have hw_eq : w (ofXr M (swapXr eMinus (toXr y)) h) = Real.exp (-(θ * σ)) * w y := by
          dsimp only [w]
          rw [← Real.exp_add]
          congr 1
          change θ * σ * (((swapXr eMinus (toXr y)).1 u₀ i₀ - (x₀.1 u₀).1 i₀ : ℤ) : ℝ) = _
          rw [hcoord]; push_cast; ring
        rw [hw_eq]; linarith
      · have : 0 ≤ Real.exp (-(θ * σ)) * w y := mul_nonneg (Real.exp_nonneg _) (hw_pos y).le
        linarith
    have hsplit_sum : (∑ e ∈ boxEdges d M, (edgeMat d r M e *ᵥ w) y) ≤
        (edgeMat d r M ePlus *ᵥ w) y + (edgeMat d r M eMinus *ᵥ w) y := by
      have hsub : ({ePlus, eMinus} : Finset (Edge d)) ⊆ boxEdges d M := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      have h1 : (∑ e ∈ boxEdges d M, (edgeMat d r M e *ᵥ w) y) =
          (∑ e ∈ ({ePlus, eMinus} : Finset (Edge d)), (edgeMat d r M e *ᵥ w) y) +
          ∑ e ∈ boxEdges d M \ {ePlus, eMinus}, (edgeMat d r M e *ᵥ w) y :=
        (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
      rw [h1, Finset.sum_pair hne_pm]
      have hrest : ∑ e ∈ boxEdges d M \ {ePlus, eMinus}, (edgeMat d r M e *ᵥ w) y ≤ 0 :=
        Finset.sum_nonpos fun e he => by
          have ⟨hm, hnm⟩ := Finset.mem_sdiff.mp he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnm
          exact hother_le e hm hnm.1 hnm.2
      linarith
    have hsym_exp : Real.exp (θ * σ) + Real.exp (-(θ * σ)) = Real.exp θ + Real.exp (-θ) := by
      rcases hσ with rfl | rfl
      · simp
      · simp [add_comm]
    calc ∑ e ∈ boxEdges d M, (edgeMat d r M e *ᵥ w) y
        ≤ (edgeMat d r M ePlus *ᵥ w) y + (edgeMat d r M eMinus *ᵥ w) y := hsplit_sum
      _ ≤ (Real.exp (θ * σ) - 1) * w y + (Real.exp (-(θ * σ)) - 1) * w y := add_le_add hp_le hm_le
      _ = (Real.exp (θ * σ) + Real.exp (-(θ * σ)) - 2) * w y := by ring
      _ = (Real.exp θ + Real.exp (-θ) - 2) * w y := by rw [hsym_exp]
  -- Differential inequality on `g(u) = e^{-λ u} * Φ(u)`!
  let lam : ℝ := Real.exp θ + Real.exp (-θ) - 2
  let Φ : ℝ → ℝ := fun u => ∑ z : SM d r M, Pkill d r M u x₀ z * w z
  let g : ℝ → ℝ := fun u => Real.exp (-(lam * u)) * Φ u
  have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (∑ y : SM d r M, Pkill d r M u x₀ y * (Lkill d r M *ᵥ w) y) u := fun u => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun z _ =>
      (hasDerivAt_matSemigroup_apply (Lkill d r M) u x₀ z).mul_const (w z)
    have hswap : (∑ z : SM d r M, (Pkill d r M u * Lkill d r M) x₀ z * w z) =
        ∑ y : SM d r M, Pkill d r M u x₀ y * (Lkill d r M *ᵥ w) y := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    exact h1.congr_deriv (by simpa [Pkill] using hswap)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g
      (Real.exp (-(lam * u)) * ((∑ y : SM d r M, Pkill d r M u x₀ y * (Lkill d r M *ᵥ w) y) - lam * Φ u)) u := fun u => by
    have he : HasDerivAt (fun u => Real.exp (-(lam * u))) (Real.exp (-(lam * u)) * (-lam)) u := by
      have hlin : HasDerivAt (fun u => -(lam * u)) (-lam) u := by
        simpa using ((hasDerivAt_id u).const_mul lam).fun_neg
      exact hlin.exp
    have hmul := he.mul (hΦ_deriv u)
    convert hmul using 1; ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hg_deriv u).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have hle : (∑ y : SM d r M, Pkill d r M u x₀ y * (Lkill d r M *ᵥ w) y) ≤ lam * Φ u := by
      dsimp only [Φ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hnn := matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) hu0 x₀ y
      calc Pkill d r M u x₀ y * (Lkill d r M *ᵥ w) y
          ≤ Pkill d r M u x₀ y * (lam * w y) := mul_le_mul_of_nonneg_left (hLw_le y) hnn
        _ = lam * (Pkill d r M u x₀ y * w y) := by ring
    linarith
  have hg0 : g 0 = 1 := by
    have hΦ0 : Φ 0 = 1 := by
      simp only [Φ, Pkill, matSemigroup_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single x₀ (fun z _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ x₀) h)]
      simp [w]
    simp [g, hΦ0]
  have hgt : g t ≤ 1 := hg0 ▸ hanti (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [g] at hgt
  have hpos := Real.exp_pos (lam * t)
  calc Φ t = Real.exp (lam * t) * (Real.exp (-(lam * t)) * Φ t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (lam * t) * 1 := mul_le_mul_of_nonneg_left hgt hpos.le
    _ = Real.exp (lam * t) := mul_one _

/-- Elementary bound `e^θ + e^{-θ} - 2 ≤ 2 * θ²` for `0 ≤ θ ≤ 1`. -/
lemma exp_add_exp_neg_sub_two_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp θ + Real.exp (-θ) - 2 ≤ 2 * θ ^ 2 := by
  let f : ℝ → ℝ := fun x => 2 * x ^ 2 + 2 - Real.exp x - Real.exp (-x)
  let f' : ℝ → ℝ := fun x => 4 * x - Real.exp x + Real.exp (-x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x => by
    have h1' : HasDerivAt (fun x : ℝ => 2 * x ^ 2 + 2) (4 * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul 2).add_const 2
      convert this using 1; ring
    have h2' : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have := (h1'.sub (Real.hasDerivAt_exp x)).sub h2'
    convert this using 1; dsimp only [f']; ring
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (4 - Real.exp x - Real.exp (-x)) x := fun x => by
    have h1' : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    have h2' : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have := (h1'.sub (Real.hasDerivAt_exp x)).add h2'
    convert this using 1
  have hf'_mono : MonotoneOn f' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (hf'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hf'_deriv x).deriv]
    rw [interior_Icc] at hx
    have he1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2.le
    have he2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    have he1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hf_deriv x).deriv]
    rw [interior_Icc] at hx
    have hf'0 : f' 0 = 0 := by simp [f']
    exact hf'0 ▸ hf'_mono ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
  have hf0 : f 0 = 0 := by simp [f]; ring
  have hfθ : 0 ≤ f θ := hf0 ▸ hf_mono ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  dsimp only [f] at hfθ; linarith

/-- Half-time AM-GM tilting reduction: for any `M, x, y, t ≥ 0, θ ≥ 0`,
`Pkill t x y ≤ 2 * (sup_{a,b} Pkill (t/2) a b) * exp((e^θ + e^{-θ} - 2) * t / 2) * exp(-θ * linfDistXr x y / 2)`. -/
lemma Pkill_half_time_tilt {d r M : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (x y : SM d r M)
    {t θ K : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hK : ∀ a b : SM d r M, Pkill d r M (t / 2) a b ≤ K) :
    Pkill d r M t x y ≤
      2 * K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2)) *
        Real.exp (-(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) := by
  have hK_nn : 0 ≤ K :=
    (matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith) x x).trans (hK x x)
  -- Pick `(u₀, i₀)` achieving `linfDistXr (toXr x) (toXr y)`!
  have hu_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup _ hu_ne
    (fun u : Fin r => linfDist ((toXr x).1 u) ((toXr y).1 u))
  have hi_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup _ hi_ne
    (fun i : Fin d => (((toXr x).1 u₀ i - (toXr y).1 u₀ i).natAbs))
  let diff : ℤ := (y.1 u₀).1 i₀ - (x.1 u₀).1 i₀
  have hdiff_abs : (linfDistXr (toXr x) (toXr y) : ℝ) = |(diff : ℝ)| := by
    have h1 : linfDistXr (toXr x) (toXr y) = diff.natAbs := by
      unfold linfDistXr
      rw [hu₀]; unfold linfDist; rw [hi₀]
      change ((x.1 u₀).1 i₀ - (y.1 u₀).1 i₀).natAbs = ((y.1 u₀).1 i₀ - (x.1 u₀).1 i₀).natAbs
      rw [← Int.natAbs_neg, neg_sub]
    rw [h1, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  let σ : ℝ := if 0 ≤ (diff : ℝ) then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_diff : σ * (diff : ℝ) = (linfDistXr (toXr x) (toXr y) : ℝ) := by
    rw [hdiff_abs]; dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  -- Split `Pkill t x y = ∑ z, Pkill (t/2) x z * Pkill (t/2) y z` and apply AM-GM!
  have hsplit : Pkill d r M t x y = ∑ z : SM d r M, Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z := by
    have hadd : t / 2 + t / 2 = t := by ring
    have h1 : Pkill d r M (t / 2 + t / 2) x y =
        ∑ z : SM d r M, Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z := by
      unfold Pkill
      rw [matSemigroup_add, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => by rw [matSemigroup_symm (Lkill_symm d r M) (t / 2) z y]
    rwa [hadd] at h1
  have hmul : Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) * Pkill d r M t x y ≤
      2 * K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2)) := by
    rw [hsplit, Finset.mul_sum]
    have hpt : ∀ z : SM d r M,
        Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) *
          (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z) ≤
        K * (Pkill d r M (t / 2) x z * Real.exp (θ * σ * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ))) +
        K * (Pkill d r M (t / 2) y z * Real.exp (θ * (-σ) * (((z.1 u₀).1 i₀ - (y.1 u₀).1 i₀ : ℤ) : ℝ))) := by
      intro z
      let a : ℝ := σ * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ)
      let b : ℝ := (-σ) * (((z.1 u₀).1 i₀ - (y.1 u₀).1 i₀ : ℤ) : ℝ)
      have hab : a + b = (linfDistXr (toXr x) (toXr y) : ℝ) := by
        rw [← hσ_diff]; dsimp only [a, b, diff]; push_cast; ring
      have hamgm : Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) ≤
          Real.exp (θ * a) + Real.exp (θ * b) := by
        rw [← hab]
        have h1 : Real.exp ((θ / 2) * (a + b)) = Real.exp ((θ / 2) * a) * Real.exp ((θ / 2) * b) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsq1 : Real.exp ((θ / 2) * a) ^ 2 = Real.exp (θ * a) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq2 : Real.exp ((θ / 2) * b) ^ 2 = Real.exp (θ * b) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : 0 ≤ (Real.exp ((θ / 2) * a) - Real.exp ((θ / 2) * b)) ^ 2 := sq_nonneg _
        nlinarith [Real.exp_pos (θ * a), Real.exp_pos (θ * b)]
      have hpx : 0 ≤ Pkill d r M (t / 2) x z :=
        matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith : 0 ≤ t / 2) x z
      have hpy : 0 ≤ Pkill d r M (t / 2) y z :=
        matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith : 0 ≤ t / 2) y z
      have hmul1 : Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) *
            (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z) ≤
          (Real.exp (θ * a) + Real.exp (θ * b)) * (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z) :=
        mul_le_mul_of_nonneg_right hamgm (mul_nonneg hpx hpy)
      have h1 : Real.exp (θ * a) * (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z) ≤
          K * (Pkill d r M (t / 2) x z * Real.exp (θ * a)) := by
        have := mul_le_mul_of_nonneg_left (hK y z) (mul_nonneg hpx (Real.exp_nonneg (θ * a)))
        linarith
      have h2 : Real.exp (θ * b) * (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z) ≤
          K * (Pkill d r M (t / 2) y z * Real.exp (θ * b)) := by
        have := mul_le_mul_of_nonneg_left (hK x z) (mul_nonneg hpy (Real.exp_nonneg (θ * b)))
        linarith
      have h3 : Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) *
            (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z) ≤
          K * (Pkill d r M (t / 2) x z * Real.exp (θ * a)) +
          K * (Pkill d r M (t / 2) y z * Real.exp (θ * b)) := by linarith
      have ha_eq : θ * a = θ * σ * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ) := by dsimp only [a]; ring
      have hb_eq : θ * b = θ * (-σ) * (((z.1 u₀).1 i₀ - (y.1 u₀).1 i₀ : ℤ) : ℝ) := by dsimp only [b]; ring
      rw [ha_eq, hb_eq] at h3
      exact h3
    calc ∑ z : SM d r M, Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) *
            (Pkill d r M (t / 2) x z * Pkill d r M (t / 2) y z)
        ≤ ∑ z : SM d r M,
            (K * (Pkill d r M (t / 2) x z * Real.exp (θ * σ * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ))) +
             K * (Pkill d r M (t / 2) y z * Real.exp (θ * (-σ) * (((z.1 u₀).1 i₀ - (y.1 u₀).1 i₀ : ℤ) : ℝ)))) :=
          Finset.sum_le_sum fun z _ => hpt z
      _ = K * (∑ z : SM d r M, Pkill d r M (t / 2) x z * Real.exp (θ * σ * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ))) +
          K * (∑ z : SM d r M, Pkill d r M (t / 2) y z * Real.exp (θ * (-σ) * (((z.1 u₀).1 i₀ - (y.1 u₀).1 i₀ : ℤ) : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2)) +
          K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2)) := by
          have hσ_neg : -σ = 1 ∨ -σ = -1 := by rcases hσ_cases with h | h <;> simp [h]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Pkill_exp_tilt_bound x u₀ i₀ hσ_cases (by linarith)) hK_nn)
            (mul_le_mul_of_nonneg_left (Pkill_exp_tilt_bound y u₀ i₀ hσ_neg (by linarith)) hK_nn)
      _ = 2 * K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2)) := by ring
  have hpos := Real.exp_pos (-(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ))
  calc Pkill d r M t x y
      = Real.exp (-(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) *
          (Real.exp ((θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) * Pkill d r M t x y) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : -(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ) +
            θ / 2 * (linfDistXr (toXr x) (toXr y) : ℝ) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) *
          (2 * K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2))) :=
        mul_le_mul_of_nonneg_left hmul hpos.le
    _ = 2 * K * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (t / 2)) *
          Real.exp (-(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ)) := by ring

/-- **Exponential off-diagonal bound `(24b)`**:
For `d ≥ 3, r ≥ 1`, there exists `C > 0` (uniform in `M, x, y, β ≥ 1`) such that
`Pkill d r M β x y ≤ C * β^(-(r*d)/2) * exp(-linfDistXr x y / (2 * √β))`. -/
theorem Pkill_off_diag_bound (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (x y : SM d r M) (β : ℝ), 1 ≤ β →
      Pkill d r M β x y ≤
        C * β ^ (-(((r * d : ℕ) : ℝ) / 2)) *
          Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / (2 * Real.sqrt β))) := by
  obtain ⟨C₁, hC₁_pos, h24a⟩ := Pkill_on_diag_bound d r hd hr
  let D : ℝ := ((r * d : ℕ) : ℝ)
  let C : ℝ := 2 * Real.exp 1 * C₁ * (2 : ℝ) ^ (D / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M x y β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  let θ : ℝ := 1 / Real.sqrt β
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hsq_pos).mpr (by rw [Real.one_le_sqrt]; exact hβ)
  have hK : ∀ a b : SM d r M, Pkill d r M (β / 2) a b ≤ C₁ * (β / 2) ^ (-(D / 2)) := fun a b => by
    refine (h24a M a b (β / 2) (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
  have h1 := Pkill_half_time_tilt (by omega) hr x y hβ0.le hθ0 hK
  have hexp_le : (Real.exp θ + Real.exp (-θ) - 2) * (β / 2) ≤ 1 := by
    have h2 := exp_add_exp_neg_sub_two_le hθ0 hθ1
    have hθsq : θ ^ 2 = 1 / β := by
      dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
    calc (Real.exp θ + Real.exp (-θ) - 2) * (β / 2)
        ≤ (2 * θ ^ 2) * (β / 2) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = (2 * (1 / β)) * (β / 2) := by rw [hθsq]
      _ = 1 := by field_simp [hβ0.ne']
  have hpow_eq : (β / 2) ^ (-(D / 2)) = (2 : ℝ) ^ (D / 2) * β ^ (-(D / 2)) := by
    rw [Real.div_rpow hβ0.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have harg_eq : -(θ / 2) * (linfDistXr (toXr x) (toXr y) : ℝ) =
      -((linfDistXr (toXr x) (toXr y) : ℝ) / (2 * Real.sqrt β)) := by
    dsimp only [θ]; ring
  rw [harg_eq] at h1
  calc Pkill d r M β x y
      ≤ 2 * (C₁ * (β / 2) ^ (-(D / 2))) * Real.exp ((Real.exp θ + Real.exp (-θ) - 2) * (β / 2)) *
          Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / (2 * Real.sqrt β))) := h1
    _ ≤ 2 * (C₁ * (β / 2) ^ (-(D / 2))) * Real.exp 1 *
          Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / (2 * Real.sqrt β))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) ?_) (Real.exp_nonneg _)
        positivity
    _ = C * β ^ (-(D / 2)) * Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / (2 * Real.sqrt β))) := by
        rw [hpow_eq]; dsimp only [C]; ring

/-- Small-time exponential off-diagonal bound (`0 ≤ t ≤ 1`). -/
lemma Pkill_small_time_bound {d r M : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (x y : SM d r M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Pkill d r M t x y ≤
      2 * Real.exp 1 * Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / 2)) := by
  have hK : ∀ a b : SM d r M, Pkill d r M (t / 2) a b ≤ 1 := fun a b => by
    have hnn := matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith : 0 ≤ t / 2) a b
    exact (Finset.single_le_sum (f := fun z => Pkill d r M (t / 2) a z)
      (fun z _ => matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) (by linarith) a z)
      (Finset.mem_univ b)).trans
      (matSemigroup_row_sum_le_one (fun _ _ => Lkill_off_nonneg d r M) (Lkill_row_sum_nonpos d r M) (by linarith) a)
  have h1 := Pkill_half_time_tilt hd hr x y ht0 (by norm_num : (0 : ℝ) ≤ 1) hK
  have hexp_le : (Real.exp 1 + Real.exp (-1) - 2) * (t / 2) ≤ 1 := by
    have h2 := exp_add_exp_neg_sub_two_le (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    nlinarith
  have harg : -((1 : ℝ) / 2) * (linfDistXr (toXr x) (toXr y) : ℝ) =
      -((linfDistXr (toXr x) (toXr y) : ℝ) / 2) := by ring
  rw [harg] at h1
  calc Pkill d r M t x y
      ≤ 2 * 1 * Real.exp ((Real.exp 1 + Real.exp (-1) - 2) * (t / 2)) *
          Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / 2)) := h1
    _ ≤ 2 * Real.exp 1 * Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / 2)) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
          (Real.exp_nonneg _)

/-! ## Section 4: 1-Particle Green Riemann-Sum Bound and Long-Loop Return Tail Sum -/

/-- Elementary MVT inequality for `t ↦ t^(-d/2)` (`d ≥ 3`): for `0 < a < b`,
`(b - a) * b^(-d/2) ≤ (2 / (d - 2)) * (a^(1 - d/2) - b^(1 - d/2))`. -/
lemma step_rpow_le_diff (d : ℕ) (hd : 3 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) * b ^ (-((d : ℝ) / 2)) ≤
      (2 / ((d : ℝ) - 2)) * (a ^ (1 - (d : ℝ) / 2) - b ^ (1 - (d : ℝ) / 2)) := by
  let p : ℝ := 1 - (d : ℝ) / 2
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let g : ℝ → ℝ := fun t => (2 / ((d : ℝ) - 2)) * t ^ p
  have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (-(t ^ (-((d : ℝ) / 2)))) t := fun t ht => by
    have ht0 : 0 < t := lt_trans ha ht.1
    have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')).const_mul (2 / ((d : ℝ) - 2))
    convert h1 using 1
    have hp1 : p - 1 = -((d : ℝ) / 2) := by dsimp only [p]; ring
    have hc : (2 / ((d : ℝ) - 2)) * p = -1 := by dsimp only [p]; field_simp [hd2.ne']; ring
    rw [hp1, ← mul_assoc, hc]; ring
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')).continuousAt.const_mul _).continuousWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (fun t => -(t ^ (-((d : ℝ) / 2)))) hab hg_cont hg_deriv
  have h1 : g a - g b = (b - a) * c ^ (-((d : ℝ) / 2)) := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have := (eq_div_iff hba).mp hmv
    linarith
  have hcb : b ^ (-((d : ℝ) / 2)) ≤ c ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) hc.2.le (neg_nonpos.mpr (by positivity))
  have h2 : (b - a) * b ^ (-((d : ℝ) / 2)) ≤ g a - g b := by
    rw [h1]; exact mul_le_mul_of_nonneg_left hcb (by linarith)
  simpa [g, mul_sub] using h2

/-- Elementary exponential-vs-polynomial decay: for `x > 0` and `d : ℕ`,
`exp(-x) ≤ d! / x^d`. -/
lemma exp_neg_le_factorial_div_pow (d : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (d.factorial : ℝ) / x ^ d := by
  have h1 : x ^ d / (d.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx.le d
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hpow : (0 : ℝ) < x ^ d := pow_pos hx d
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (div_pos hfac hpow), inv_div]
  exact h1

/-- **1-Particle Green Riemann-sum bound** (`d ≥ 3`, uniform in `M, K, Δ ≤ 1/2`):
for `4 ≤ R ≤ ‖x - y‖_∞`,
`Δ * ∑_{k=0}^{K-1} Pkill_1 M (2 k Δ) x y ≤ C * R^(2 - d)`. -/
theorem Pkill_one_green_sum_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (x y : SM d 1 M) (R : ℕ), 4 ≤ R →
      R ≤ linfDistXr (toXr x) (toXr y) →
      ∀ (K : ℕ) (Δ : ℝ), 0 < Δ → Δ ≤ 1 / 2 →
        Δ * ∑ k ∈ Finset.range K, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤
          C * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, h24b⟩ := Pkill_off_diag_bound d 1 hd le_rfl
  obtain ⟨C₁, hC₁_pos, h24a⟩ := Pkill_on_diag_bound d 1 hd le_rfl
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let A₁ : ℝ := 2 * Real.exp 1 * (d.factorial : ℝ) * (2 : ℝ) ^ d
  let A₂ : ℝ := C₂ * (d.factorial : ℝ) * (2 : ℝ) ^ d
  let A₃ : ℝ := C₁ * (1 / ((d : ℝ) - 2)) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)
  let C : ℝ := A₁ + A₂ + A₃
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M x y R hR4 hRdist K Δ hΔ0 hΔ1 => ?_⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
  have hR_le_dist : (R : ℝ) ≤ (linfDistXr (toXr x) (toXr y) : ℝ) := by exact_mod_cast hRdist
  -- Partition `range K` into 3 regimes:
  -- `S1`: `2 k Δ ≤ 1`, `S2`: `1 < 2 k Δ ≤ R²`, `S3`: `R² < 2 k Δ`
  let S1 : Finset ℕ := (Finset.range K).filter (fun k : ℕ => 2 * (k : ℝ) * Δ ≤ 1)
  let S2 : Finset ℕ := (Finset.range K).filter (fun k : ℕ => 1 < 2 * (k : ℝ) * Δ ∧ 2 * (k : ℝ) * Δ ≤ (R : ℝ) ^ 2)
  let S3 : Finset ℕ := (Finset.range K).filter (fun k : ℕ => (R : ℝ) ^ 2 < 2 * (k : ℝ) * Δ)
  have hpart : (∑ k ∈ Finset.range K, Pkill d 1 M (2 * (k : ℝ) * Δ) x y) =
      (∑ k ∈ S1, Pkill d 1 M (2 * (k : ℝ) * Δ) x y) +
      (∑ k ∈ S2, Pkill d 1 M (2 * (k : ℝ) * Δ) x y) +
      (∑ k ∈ S3, Pkill d 1 M (2 * (k : ℝ) * Δ) x y) := by
    have h12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have h12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun k hk h3 => by
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp hk with h1 | h2
      · have h1' := (Finset.mem_filter.mp h1).2
        nlinarith
      · have h2' := (Finset.mem_filter.mp h2).2
        linarith
    have hunion : (S1 ∪ S2) ∪ S3 = Finset.range K := by
      ext k; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : 2 * (k : ℝ) * Δ ≤ 1
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · by_cases h2 : 2 * (k : ℝ) * Δ ≤ (R : ℝ) ^ 2
          · exact Or.inl (Or.inr ⟨h, not_le.mp h1, h2⟩)
          · exact Or.inr ⟨h, not_le.mp h2⟩
    rw [← hunion, Finset.sum_union h12_3, Finset.sum_union h12]
  -- Regime 1 (`2 k Δ ≤ 1`): each term `≤ A₁ * R^(-d)`, and `Δ * S1.card ≤ 1`!
  have hS1 : Δ * ∑ k ∈ S1, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ A₁ * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
    have hterm : ∀ k ∈ S1, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ A₁ / (R : ℝ) ^ d := fun k hk => by
      have hk1 : 2 * (k : ℝ) * Δ ≤ 1 := (Finset.mem_filter.mp hk).2
      have hsmall := Pkill_small_time_bound (by omega) le_rfl x y (by positivity) hk1
      have hexp : Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / 2)) ≤ Real.exp (-((R : ℝ) / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hfac := exp_neg_le_factorial_div_pow d (show 0 < (R : ℝ) / 2 by positivity)
      calc Pkill d 1 M (2 * (k : ℝ) * Δ) x y
          ≤ 2 * Real.exp 1 * Real.exp (-((R : ℝ) / 2)) :=
            hsmall.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        _ ≤ 2 * Real.exp 1 * ((d.factorial : ℝ) / ((R : ℝ) / 2) ^ d) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = A₁ / (R : ℝ) ^ d := by dsimp only [A₁]; rw [div_pow]; field_simp [hR_pos.ne']
    have hcard : Δ * (S1.card : ℝ) ≤ 1 := by
      have hsub : S1 ⊆ Finset.range (Nat.floor (1 / (2 * Δ)) + 1) := by
        intro k hk
        have hk1 : 2 * (k : ℝ) * Δ ≤ 1 := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; linarith)
      have hle : (S1.card : ℝ) ≤ (Nat.floor (1 / (2 * Δ)) : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      have hfl : (Nat.floor (1 / (2 * Δ)) : ℝ) ≤ 1 / (2 * Δ) := Nat.floor_le (by positivity)
      calc Δ * (S1.card : ℝ) ≤ Δ * (1 / (2 * Δ) + 1) := by nlinarith
        _ = 1 / 2 + Δ := by field_simp [hΔ0.ne']
        _ ≤ 1 := by linarith
    have hrpow : 1 / (R : ℝ) ^ d ≤ (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc Δ * ∑ k ∈ S1, Pkill d 1 M (2 * (k : ℝ) * Δ) x y
        ≤ Δ * ∑ _k ∈ S1, (A₁ / (R : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hΔ0.le
      _ = (Δ * (S1.card : ℝ)) * (A₁ / (R : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (A₁ / (R : ℝ) ^ d) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A₁ * (1 / (R : ℝ) ^ d) := by ring
      _ ≤ A₁ * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := mul_le_mul_of_nonneg_left hrpow (by positivity)
  -- Regime 2 (`1 < 2 k Δ ≤ R²`): each term `≤ A₂ / R^d` (`(2 k Δ)^(-d/2)` cancels `(2 √(2 k Δ))^d`!),
  -- and `Δ * S2.card ≤ R²`!
  have hS2 : Δ * ∑ k ∈ S2, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ A₂ * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
    have hterm : ∀ k ∈ S2, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ A₂ / (R : ℝ) ^ d := fun k hk => by
      have ⟨hk_gt, _⟩ := (Finset.mem_filter.mp hk).2
      let t := 2 * (k : ℝ) * Δ
      have ht1 : 1 ≤ t := hk_gt.le
      have ht0 : 0 < t := by linarith
      have hbd := h24b M x y t ht1
      have h1d : (((1 * d : ℕ) : ℝ) / 2) = (d : ℝ) / 2 := by simp
      rw [h1d] at hbd
      have hexp1 : Real.exp (-((linfDistXr (toXr x) (toXr y) : ℝ) / (2 * Real.sqrt t))) ≤
          Real.exp (-((R : ℝ) / (2 * Real.sqrt t))) :=
        Real.exp_le_exp.mpr (by
          rw [neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hR_le_dist (by positivity))
      have hfac := exp_neg_le_factorial_div_pow d (show 0 < (R : ℝ) / (2 * Real.sqrt t) by positivity)
      have hcancel : t ^ (-((d : ℝ) / 2)) * ((2 * Real.sqrt t) ^ d) = (2 : ℝ) ^ d := by
        rw [mul_pow, ← Real.rpow_natCast (Real.sqrt t) d, Real.sqrt_eq_rpow,
          ← Real.rpow_mul ht0.le]
        have h1 : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
        rw [h1, mul_comm ((2 : ℝ) ^ d), ← mul_assoc, ← Real.rpow_add ht0, neg_add_cancel,
          Real.rpow_zero, one_mul]
      calc Pkill d 1 M t x y
          ≤ C₂ * t ^ (-((d : ℝ) / 2)) * Real.exp (-((R : ℝ) / (2 * Real.sqrt t))) :=
            hbd.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
        _ ≤ C₂ * t ^ (-((d : ℝ) / 2)) * ((d.factorial : ℝ) / ((R : ℝ) / (2 * Real.sqrt t)) ^ d) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = C₂ * (d.factorial : ℝ) * (t ^ (-((d : ℝ) / 2)) * (2 * Real.sqrt t) ^ d) / (R : ℝ) ^ d := by
            rw [div_pow]; field_simp [hR_pos.ne']
        _ = A₂ / (R : ℝ) ^ d := by rw [hcancel]
    have hcard : Δ * (S2.card : ℝ) ≤ (R : ℝ) ^ 2 := by
      have hsub : S2 ⊆ Finset.range (Nat.floor ((R : ℝ) ^ 2 / (2 * Δ)) + 1) := by
        intro k hk
        have hk2 : 2 * (k : ℝ) * Δ ≤ (R : ℝ) ^ 2 := (Finset.mem_filter.mp hk).2.2
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; linarith)
      have hle : (S2.card : ℝ) ≤ (Nat.floor ((R : ℝ) ^ 2 / (2 * Δ)) : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      have hfl : (Nat.floor ((R : ℝ) ^ 2 / (2 * Δ)) : ℝ) ≤ (R : ℝ) ^ 2 / (2 * Δ) :=
        Nat.floor_le (by positivity)
      calc Δ * (S2.card : ℝ) ≤ Δ * ((R : ℝ) ^ 2 / (2 * Δ) + 1) := by nlinarith
        _ = (R : ℝ) ^ 2 / 2 + Δ := by field_simp [hΔ0.ne']
        _ ≤ (R : ℝ) ^ 2 := by nlinarith
    have hrpow : (R : ℝ) ^ 2 / (R : ℝ) ^ d = (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
      rw [Real.rpow_sub hR_pos, Real.rpow_two, Real.rpow_natCast]
    calc Δ * ∑ k ∈ S2, Pkill d 1 M (2 * (k : ℝ) * Δ) x y
        ≤ Δ * ∑ _k ∈ S2, (A₂ / (R : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hΔ0.le
      _ = (Δ * (S2.card : ℝ)) * (A₂ / (R : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (R : ℝ) ^ 2 * (A₂ / (R : ℝ) ^ d) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A₂ * ((R : ℝ) ^ 2 / (R : ℝ) ^ d) := by ring
      _ = A₂ * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by rw [hrpow]
  -- Regime 3 (`2 k Δ > R²`): telescope with `step_rpow_le_diff`!
  have hS3 : Δ * ∑ k ∈ S3, Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤ A₃ * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
    by_cases hne : S3.Nonempty
    · let k0 : ℕ := S3.min' hne
      have hk0_mem : k0 ∈ S3 := Finset.min'_mem S3 hne
      have hk0_gt : (R : ℝ) ^ 2 < 2 * (k0 : ℝ) * Δ := (Finset.mem_filter.mp hk0_mem).2
      have hk0_pos : 1 ≤ k0 := by
        by_contra h0; have : k0 = 0 := by omega
        rw [this] at hk0_gt; simp at hk0_gt; nlinarith
      have hsub : S3 ⊆ Finset.Ico k0 K := by
        intro k hk
        rw [Finset.mem_Ico]
        exact ⟨Finset.min'_le S3 k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
      have hstep_le : ∀ k ∈ Finset.Ico k0 K,
          Δ * Pkill d 1 M (2 * (k : ℝ) * Δ) x y ≤
            C₁ * (1 / ((d : ℝ) - 2)) *
              ((2 * ((k - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
               (2 * (k : ℝ) * Δ) ^ (1 - (d : ℝ) / 2)) := by
        intro k hk
        have hk_ge : k0 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk1 : 1 ≤ k := le_trans hk0_pos hk_ge
        have hka : (2 * ((k - 1 : ℕ) : ℝ) * Δ) + 2 * Δ = 2 * (k : ℝ) * Δ := by
          have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
          nlinarith
        have ha_pos : 0 < 2 * ((k - 1 : ℕ) : ℝ) * Δ := by
          have hk0_le : 2 * (k0 : ℝ) * Δ ≤ 2 * (k : ℝ) * Δ := by
            have : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
            nlinarith
          nlinarith
        have hab : 2 * ((k - 1 : ℕ) : ℝ) * Δ < 2 * (k : ℝ) * Δ := by linarith
        have hmv := step_rpow_le_diff d hd ha_pos hab
        have hdiff : 2 * (k : ℝ) * Δ - 2 * ((k - 1 : ℕ) : ℝ) * Δ = 2 * Δ := by linarith
        rw [hdiff] at hmv
        have h24 := h24a M x y (2 * (k : ℝ) * Δ) (by positivity)
        have h1d : (((1 * d : ℕ) : ℝ) / 2) = (d : ℝ) / 2 := by simp
        rw [h1d] at h24
        have hpow_le : (1 + 2 * (k : ℝ) * Δ) ^ (-((d : ℝ) / 2)) ≤ (2 * (k : ℝ) * Δ) ^ (-((d : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
        calc Δ * Pkill d 1 M (2 * (k : ℝ) * Δ) x y
            ≤ Δ * (C₁ * (2 * (k : ℝ) * Δ) ^ (-((d : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left (h24.trans (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le)) hΔ0.le
          _ = (C₁ / 2) * ((2 * Δ) * (2 * (k : ℝ) * Δ) ^ (-((d : ℝ) / 2))) := by ring
          _ ≤ (C₁ / 2) * ((2 / ((d : ℝ) - 2)) *
                ((2 * ((k - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
                 (2 * (k : ℝ) * Δ) ^ (1 - (d : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hmv (by positivity)
          _ = C₁ * (1 / ((d : ℝ) - 2)) *
                ((2 * ((k - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
                 (2 * (k : ℝ) * Δ) ^ (1 - (d : ℝ) / 2)) := by ring
      have htele : ∀ n : ℕ,
          ∑ k ∈ Finset.Ico k0 (k0 + n),
            ((2 * ((k - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
             (2 * (k : ℝ) * Δ) ^ (1 - (d : ℝ) / 2)) =
          (2 * ((k0 - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
            (2 * ((k0 + n - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show k0 + (n + 1) = (k0 + n) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : k0 ≤ k0 + n), ih]
          have h1 : k0 + n + 1 - 1 = k0 + n := by omega
          have h2 : k0 + n - 1 + 1 = k0 + n := by omega
          rw [h1]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · ring
      have hk0_lt : k0 ≤ K := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1)
      have hIco_eq : Finset.Ico k0 K = Finset.Ico k0 (k0 + (K - k0)) := by
        congr 1; omega
      have ha0_ge : (R : ℝ) ^ 2 / 2 ≤ 2 * ((k0 - 1 : ℕ) : ℝ) * Δ := by
        have h1 : ((k0 - 1 : ℕ) : ℝ) + 1 = (k0 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk0_pos
        nlinarith
      have hpow0 : (2 * ((k0 - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) ≤
          ((R : ℝ) ^ 2 / 2) ^ (1 - (d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ha0_ge (by linarith)
      have hpow_simp : ((R : ℝ) ^ 2 / 2) ^ (1 - (d : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_mul hR_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        congr 2 <;> ring
      calc Δ * ∑ k ∈ S3, Pkill d 1 M (2 * (k : ℝ) * Δ) x y
          ≤ Δ * ∑ k ∈ Finset.Ico k0 K, Pkill d 1 M (2 * (k : ℝ) * Δ) x y :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d 1 M) (by positivity) x y) hΔ0.le
        _ = ∑ k ∈ Finset.Ico k0 K, Δ * Pkill d 1 M (2 * (k : ℝ) * Δ) x y := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.Ico k0 K, C₁ * (1 / ((d : ℝ) - 2)) *
              ((2 * ((k - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
               (2 * (k : ℝ) * Δ) ^ (1 - (d : ℝ) / 2)) := Finset.sum_le_sum hstep_le
        _ = C₁ * (1 / ((d : ℝ) - 2)) *
              ((2 * ((k0 - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) -
               (2 * ((k0 + (K - k0) - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2)) := by
            rw [← Finset.mul_sum, hIco_eq, htele]
        _ ≤ C₁ * (1 / ((d : ℝ) - 2)) * (2 * ((k0 - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnn : 0 ≤ (2 * ((k0 + (K - k0) - 1 : ℕ) : ℝ) * Δ) ^ (1 - (d : ℝ) / 2) :=
              Real.rpow_nonneg (by positivity) _
            linarith
        _ ≤ C₁ * (1 / ((d : ℝ) - 2)) * ((R : ℝ) ^ 2 / 2) ^ (1 - (d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow0 (by positivity)
        _ = A₃ * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by rw [hpow_simp]; dsimp only [A₃]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty, mul_zero]
      positivity
  rw [hpart, mul_add, mul_add]
  dsimp only [C]
  linarith

/-- **1-Particle long-loop return tail sum** (`d ≥ 3`, uniform in `M, β ≥ 1, l ≥ 1, L`):
`∑_{k=l}^{l+L-1} Pkill_1 M ((k + 1) * β) x x ≤ C * β^(-d/2) * l^(1 - d/2)`. -/
theorem Pkill_one_tail_sum_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (x : SM d 1 M) (β : ℝ), 1 ≤ β →
      ∀ (l L : ℕ), 1 ≤ l →
        ∑ k ∈ Finset.Ico l (l + L), Pkill d 1 M (((k + 1 : ℕ) : ℝ) * β) x x ≤
          C * β ^ (-((d : ℝ) / 2)) * (l : ℝ) ^ (1 - (d : ℝ) / 2) := by
  obtain ⟨C₁, hC₁_pos, h24a⟩ := Pkill_on_diag_bound d 1 hd le_rfl
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let C : ℝ := C₁ * (2 / ((d : ℝ) - 2))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M x β hβ l L hl => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hterm : ∀ k ∈ Finset.Ico l (l + L),
      Pkill d 1 M (((k + 1 : ℕ) : ℝ) * β) x x ≤
        C * β ^ (-((d : ℝ) / 2)) *
          ((k : ℝ) ^ (1 - (d : ℝ) / 2) - ((k + 1 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2)) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hl (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmv := step_rpow_le_diff d hd hk_pos hlt
    have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul] at hmv
    have h24 := h24a M x x (((k + 1 : ℕ) : ℝ) * β) (by positivity)
    have h1d : (((1 * d : ℕ) : ℝ) / 2) = (d : ℝ) / 2 := by simp
    rw [h1d] at h24
    have hle1 : (1 + ((k + 1 : ℕ) : ℝ) * β) ^ (-((d : ℝ) / 2)) ≤
        (((k + 1 : ℕ) : ℝ) * β) ^ (-((d : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (by positivity))
    rw [Real.mul_rpow (by positivity) hβ0.le] at hle1
    calc Pkill d 1 M (((k + 1 : ℕ) : ℝ) * β) x x
        ≤ C₁ * (((k + 1 : ℕ) : ℝ) ^ (-((d : ℝ) / 2)) * β ^ (-((d : ℝ) / 2))) :=
          h24.trans (mul_le_mul_of_nonneg_left hle1 hC₁_pos.le)
      _ = C₁ * β ^ (-((d : ℝ) / 2)) * ((k + 1 : ℕ) : ℝ) ^ (-((d : ℝ) / 2)) := by ring
      _ ≤ C₁ * β ^ (-((d : ℝ) / 2)) *
            ((2 / ((d : ℝ) - 2)) * ((k : ℝ) ^ (1 - (d : ℝ) / 2) - ((k + 1 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hmv (by positivity)
      _ = C * β ^ (-((d : ℝ) / 2)) *
            ((k : ℝ) ^ (1 - (d : ℝ) / 2) - ((k + 1 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2)) := by
          dsimp only [C]; ring
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.Ico l (l + n),
        ((k : ℝ) ^ (1 - (d : ℝ) / 2) - ((k + 1 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2)) =
      (l : ℝ) ^ (1 - (d : ℝ) / 2) - ((l + n : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show l + (n + 1) = (l + n) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : l ≤ l + n), ih]
      ring
  calc ∑ k ∈ Finset.Ico l (l + L), Pkill d 1 M (((k + 1 : ℕ) : ℝ) * β) x x
      ≤ ∑ k ∈ Finset.Ico l (l + L), C * β ^ (-((d : ℝ) / 2)) *
          ((k : ℝ) ^ (1 - (d : ℝ) / 2) - ((k + 1 : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = C * β ^ (-((d : ℝ) / 2)) * ((l : ℝ) ^ (1 - (d : ℝ) / 2) - ((l + L : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2)) := by
        rw [← Finset.mul_sum, htele]
    _ ≤ C * β ^ (-((d : ℝ) / 2)) * (l : ℝ) ^ (1 - (d : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ ((l + L : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith

end
end TothPTL
