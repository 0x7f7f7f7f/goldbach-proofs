import Mathlib
-- One-dimensional adaptation of Mesh12, SM12.Gaussian (b327aa10).
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace AntiThree
private def gd (j : ℤ) : ℝ := 1 / (1 + |(j : ℝ)|)^2

private lemma gd_summable : Summable gd := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hx := (summable_nat_add_iff 1).mpr hs
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [gd, add_comm] using hx
  · simpa [gd, add_comm] using hx

private def gD : ℝ := 1 + ∑' j : ℤ, gd j

private lemma gd_nonneg (j : ℤ) : 0 ≤ gd j := by
  unfold gd
  positivity

private lemma gD_pos : 0 < gD := by
  have hp : 0 ≤ ∑' j : ℤ, gd j := tsum_nonneg gd_nonneg
  unfold gD
  linarith

private lemma gd_sum (n j : ℕ) : ∑ i ∈ Finset.range n, gd ((j : ℤ) - (i : ℤ)) ≤ gD := by
  let a : ℕ → ℤ := fun i => (j : ℤ) - (i : ℤ)
  have hi : Function.Injective a := by
    intro k l hk
    dsimp [a] at hk
    omega
  calc
    _ = ∑ d ∈ (Finset.range n).image a, gd d := (Finset.sum_image hi.injOn).symm
    _ ≤ ∑' d : ℤ, gd d := gd_summable.sum_le_tsum _ (fun i _ => gd_nonneg i)
    _ ≤ gD := by unfold gD; linarith

private def wave (t x : ℝ) : ℂ := Complex.exp (Complex.I * ((t*x : ℝ) : ℂ))

private def kernel (D : Finset ℕ) (L x : ℝ) : ℝ :=
  ‖∑ i ∈ D, wave (i*L) x‖^2

private lemma wave_sub (L x : ℝ) (i j : ℕ) :
    wave (i*L) x * conj (wave (j*L) x) = wave (((i:ℝ)-j)*L) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private lemma kernel_eq (D : Finset ℕ) (L x : ℝ) :
    kernel D L x = ∑ i ∈ D, ∑ j ∈ D, (wave (((i:ℝ)-j)*L) x).re := by
  have hx := congrArg Complex.re (Complex.mul_conj (∑ i ∈ D, wave (i*L) x))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, map_sum, Finset.sum_mul_sum] at hx
  unfold kernel
  rw [← hx]
  simp only [Complex.re_sum, wave_sub]

private lemma kernel_lower (n : ℕ) (L r x : ℝ) (hL : 0 < L) (hr : 0 < r)
    (hn : (n:ℝ) ≤ 1/(L*r)) (hx : |x| ≤ r) :
    ((Finset.range (n+1)).card:ℝ)^2 / 4 ≤ kernel (Finset.range (n+1)) L x := by
  let D := Finset.range (n+1)
  have hw (i : ℕ) (hi : i ∈ D) : 1/2 ≤ (wave (i*L) x).re := by
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hu := (le_div_iff₀ (mul_pos hL hr)).mp ((Nat.cast_le.mpr hi').trans hn)
    have hb : |(i:ℝ)*L*x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*L)]
      exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (by rwa [mul_assoc])
    unfold wave
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    nlinarith [sq_le_sq.mpr (hb.trans (le_abs_self (1:ℝ)))]
  have h1 : (D.card:ℝ) / 2 ≤ ‖∑ i ∈ D, wave (i*L) x‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    have h := Finset.sum_le_sum (s := D) hw
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using h
  change (D.card:ℝ)^2 / 4 ≤ ‖∑ i ∈ D, wave (i*L) x‖^2
  nlinarith [pow_le_pow_left₀ (by positivity) h1 2]

private lemma freq_le (L : ℝ) (hL : 0 < L) (i j : ℕ) :
    1/(1+((((i:ℝ)-j)*L)/L)^2) ≤ 2 * gd ((i:ℤ)-j) := by
  rw [mul_div_cancel_right₀ _ hL.ne']
  unfold gd
  push_cast
  generalize (i:ℝ) - j = a
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_abs a, sq_nonneg (|a|-1)]

variable {d : ℕ} {F : (Fin d → ℝ) → ℝ} {L : ℝ}

private lemma shifted (u : ℝ)
    (he : ∀ t : ℝ, ‖∫ x in Icc (0 : Fin d → ℝ) 1, wave t (F x)‖ ≤ 1/(1+(t/L)^2))
    (t : ℝ) :
    ‖∫ x in Icc (0 : Fin d → ℝ) 1, wave t (F x-u)‖ ≤ 1/(1+(t/L)^2) := by
  have h (x : ℝ) : wave t (x-u) = wave t x * wave t (-u) := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_mul_const, norm_mul, show ‖wave t (-u)‖ = 1 by
    unfold wave
    rw [Complex.norm_exp]
    simp, mul_one]
  exact he t

private lemma kernel_top (hf : Continuous F) (hL : 0 < L)
    (he : ∀ t : ℝ, ‖∫ x in Icc (0 : Fin d → ℝ) 1, wave t (F x)‖ ≤ 1/(1+(t/L)^2))
    (n : ℕ) :
    (∫ x in Icc (0 : Fin d → ℝ) 1, kernel (Finset.range n) L (F x)) ≤
      ((Finset.range n).card:ℝ) * (2*gD) := by
  let D := Finset.range n
  let B := Icc (0 : Fin d → ℝ) 1
  let e (i j : ℕ) (x : Fin d → ℝ) := wave (((i:ℝ)-j)*L) (F x)
  have h0 (i j : ℕ) : Integrable (e i j) (volume.restrict B) := by
    have h : Continuous (e i j) := by unfold e wave; fun_prop
    exact h.continuousOn.integrableOn_compact isCompact_Icc
  have h1 (i : ℕ) : Integrable (fun x => ∑ j ∈ D, (e i j x).re)
      (volume.restrict B) :=
    integrable_finsetSum _ (fun j _ => (h0 i j).re)
  simp_rw [kernel_eq]
  change (∫ x in B, ∑ i ∈ D, ∑ j ∈ D, (e i j x).re) ≤ (D.card:ℝ) * (2*gD)
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  calc
    _ ≤ ∑ _i ∈ D, 2 * gD := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum D (f := fun j x => (e i j x).re) (fun j _ => (h0 i j).re)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (gd_sum n i) (by norm_num : (0:ℝ) ≤ 2))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have h2 := integral_re (h0 i j)
      change (∫ x in B, (e i j x).re) = (∫ x in B, e i j x).re at h2
      rw [h2]
      exact (Complex.re_le_norm _).trans ((he _).trans (freq_le L hL i j))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma finish_count (P m L r : ℝ) (hP : 0 < P) (hN : 1 ≤ P*(L*r))
    (hm : m * (P^2/4) ≤ P * (2*gD)) :
    m ≤ 8*gD*r*L := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < P^2/4)
  refine hm.trans ?_
  have h := mul_le_mul_of_nonneg_left hN (mul_nonneg hP.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) gD_pos.le))
  nlinarith only [h]

theorem small : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (F : (Fin d → ℝ) → ℝ) (L : ℝ),
    Continuous F → 0 < L →
    (∀ t : ℝ, ‖∫ x in Set.Icc (0 : Fin d → ℝ) 1,
      Complex.exp (Complex.I * ((t * F x : ℝ) : ℂ))‖ ≤ 1/(1+(t/L)^2)) →
    ∀ u r : ℝ, 0 < r →
      MeasureTheory.IntegrableOn (fun y => if |F y-u| ≤ r then (1:ℝ) else 0) (Set.Icc (0 : Fin d → ℝ) 1) ∧
      (∫ y in Set.Icc (0 : Fin d → ℝ) 1, if |F y-u| ≤ r then (1:ℝ) else 0) ≤ C*r*L := by
  refine ⟨8*gD, mul_pos (by norm_num) gD_pos, ?_⟩
  intro d F L hf hL he u r hr
  let B := Icc (0 : Fin d → ℝ) 1
  let f (y : Fin d → ℝ) := F y - u
  let w (y : Fin d → ℝ) := if |f y| ≤ r then (1:ℝ) else 0
  have hc : Continuous f := hf.sub continuous_const
  have hw : Integrable w (volume.restrict B) := by
    have h : Integrable (fun _ : Fin d → ℝ => (1:ℝ)) (volume.restrict B) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hs : MeasurableSet {y | |f y| ≤ r} := (isClosed_le hc.abs continuous_const).measurableSet
    refine (h.indicator hs).congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : |f y| ≤ r <;> simp [w, Set.indicator, hy]
  refine ⟨hw, ?_⟩
  let n := ⌊1/(L*r)⌋₊
  let D := Finset.range (n+1)
  have hn : (n:ℝ) ≤ 1/(L*r) := Nat.floor_le (by positivity)
  have hp : 0 < (D.card:ℝ) := by simp [D]; positivity
  have hN : 1 ≤ (D.card:ℝ)*(L*r) := by
    apply (div_le_iff₀ (mul_pos hL hr)).mp
    simpa only [D, n, Finset.card_range, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (1/(L*r))).le
  have hk : Integrable (fun y => kernel D L (f y)) (volume.restrict B) := by
    have h : Continuous (fun y => kernel D L (f y)) := by unfold kernel wave; fun_prop
    exact h.continuousOn.integrableOn_compact isCompact_Icc
  apply finish_count _ (∫ y in B, w y) L r hp hN
  rw [← integral_mul_const]
  refine le_trans (integral_mono (hw.mul_const _) hk ?_) (kernel_top hc hL (shifted u he) (n+1))
  intro y
  change w y * _ ≤ kernel D L (f y)
  unfold w
  split
  · rename_i hy
    rw [one_mul]
    exact kernel_lower n L r _ hL hr hn hy
  · rw [zero_mul]
    exact sq_nonneg _

end AntiThree
