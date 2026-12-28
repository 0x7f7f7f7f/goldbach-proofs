import Mathlib

namespace ConeGF

open Polynomial Filter Topology

private theorem reduceFrac (R : ℝ) (F : ℝ → ℝ) (P Q : Polynomial ℚ) (hR : 0 < R)
    (h : ∀ t : ℝ, 0 ≤ t → t < R → aeval t Q ≠ 0 ∧ F t = aeval t P / aeval t Q) :
    ∃ U W : Polynomial ℚ, IsCoprime U W ∧ W ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → t < R → aeval t W ≠ 0 ∧ F t = aeval t U / aeval t W := by
  have hQ : Q ≠ 0 := by
    intro e
    exact (h 0 le_rfl hR).1 (by rw [e, map_zero])
  let D := GCDMonoid.gcd P Q
  have hd : D ≠ 0 := gcd_ne_zero_of_right hQ
  have ep : D * (P / D) = P := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)
  have eq : D * (Q / D) = Q := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)
  refine ⟨P / D, Q / D, isCoprime_div_gcd_div_gcd hQ, right_div_gcd_ne_zero hQ, ?_⟩
  intro t ht hr
  obtain ⟨hqt, he⟩ := h t ht hr
  rw [← eq, map_mul] at hqt
  obtain ⟨hdt, hwt⟩ := mul_ne_zero_iff.mp hqt
  refine ⟨hwt, ?_⟩
  rw [← ep, ← eq, map_mul, map_mul, mul_div_mul_left _ _ hdt] at he
  exact he

private theorem realFactor (R : ℝ) (W : Polynomial ℚ) (hw : W ≠ 0) :
    ∃ (m : ℕ) (B : Polynomial ℝ), B.eval R ≠ 0 ∧
      ∀ t : ℝ, aeval t W = (R - t)^m * B.eval t := by
  let V := W.map (algebraMap ℚ ℝ)
  let m := V.rootMultiplicity R
  obtain ⟨T, hT, hn⟩ := V.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Polynomial.map_ne_zero hw) R
  have ht : T.eval R ≠ 0 := fun e => hn (dvd_iff_isRoot.mpr e)
  refine ⟨m, Polynomial.C ((-1 : ℝ)^m) * T, ?_, ?_⟩
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (by positivity) ht
  intro t
  have eq : aeval t W = V.eval t := by rw [aeval_def]; exact (eval_map _ _).symm
  rw [eq, hT, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_mul, eval_C,
    ← mul_assoc, ← mul_pow, mul_neg_one, neg_sub]

private theorem compareExp (R C : ℝ) (A B : ℝ → ℝ) (a b : ℕ)
    (hA : Continuous A) (hB : Continuous B) (hn : A R ≠ 0)
    (h : ∀ᶠ t in 𝓝[<] R, |A t| * (R - t)^a ≤ C * |B t| * (R - t)^b) :
    b ≤ a := by
  by_contra! hab
  have lim : |A R| ≤ C * |B R| * (R - R)^(b - a) := by
    have hc : Continuous fun t => C * |B t| * (R - t)^(b - a) :=
      (continuous_const.mul hB.abs).mul ((continuous_const.sub continuous_id).pow _)
    apply le_of_tendsto_of_tendsto
      (hA.abs.continuousWithinAt (s := Set.Iio R) (x := R)) hc.continuousWithinAt
    filter_upwards [h, Ioo_mem_nhdsLT (show R-1 < R by linarith)] with t ht htr
    apply (mul_le_mul_iff_left₀ (pow_pos (sub_pos.mpr htr.2) a)).mp
    rw [mul_assoc (C * |B t|), ← pow_add, Nat.sub_add_cancel hab.le]
    exact ht
  rw [sub_self, zero_pow (by omega), mul_zero] at lim
  exact (abs_pos.mpr hn).not_ge lim

private theorem sandwichAbs {x y s b F C : ℝ} (hy : y ≠ 0) (he : F = x / y)
    (hc : 1 ≤ C) (hs : 0 ≤ s) (hb : |y| = b)
    (h : F * s ≤ C ∧ 1 ≤ C * F * s) :
    b ≤ C * |x| * s ∧ |x| * s ≤ C * b := by
  have hl : 1 ≤ C * (F * s) := by rw [← mul_assoc]; exact h.2
  have hz : 0 ≤ F * s := by
    by_contra! hn
    exact (not_lt.mpr hl) (lt_trans (mul_neg_of_pos_of_neg (by linarith : 0 < C) hn)
      zero_lt_one)
  have hi : F * s * |y| = |x| * s := by
    rw [← abs_of_nonneg hz, ← abs_mul, mul_right_comm, he, div_mul_cancel₀ _ hy,
      abs_mul, abs_of_nonneg hs]
  rw [← hb, mul_assoc C, ← hi]
  constructor
  · rw [← mul_assoc C]
    exact le_mul_of_one_le_left (abs_nonneg _) hl
  exact mul_le_mul_of_nonneg_right h.1 (abs_nonneg _)

private theorem rationalSum (U : Polynomial ℚ) (t : ℝ) :
    ∑ i ∈ Finset.range (U.natDegree + 1), (U.coeff i : ℝ) * t^i = aeval t U := by
  conv_rhs => rw [U.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
  simp [map_sum]

private theorem realSum (B : Polynomial ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range (B.natDegree + 1), B.coeff i * t^i = B.eval t := by
  conv_rhs => rw [B.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
  simp [eval_finsetSum]

theorem pole : ∀ (a : ℕ) (R : ℝ) (F : ℝ → ℝ) (P Q : Polynomial ℚ), 0 < a → 0 < R →
 (∀ t : ℝ, 0 ≤ t → t < R → Polynomial.aeval t Q ≠ 0 ∧
    F t = Polynomial.aeval t P / Polynomial.aeval t Q) →
 (∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, R-δ < t → t < R →
    F t * (R-t)^a ≤ C ∧ 1 ≤ C * F t * (R-t)^a) →
   let univ := fun (d : ℕ) (b : ℕ → ℝ) (t : ℝ) =>
     ∑ i ∈ Finset.range d, b i * t^i
   ∃ (d e f : ℕ) (u v : ℕ → ℚ) (B' : ℕ → ℝ),
     let U := univ d (fun i => (u i : ℝ))
     let W := univ e (fun i => (v i : ℝ))
     U R ≠ 0 ∧ univ f B' R ≠ 0 ∧
     (∀ t, W t = (R-t)^a * univ f B' t) ∧
     ∀ t : ℝ, 0 ≤ t → t < R → W t ≠ 0 ∧ F t = U t / W t := by
  intro a R F P Q ha hR h hbound
  obtain ⟨C, δ, hc, hd, hest⟩ := hbound
  obtain ⟨U, W, hcop, hw, hfrac⟩ := reduceFrac R F P Q hR h
  obtain ⟨m, B, hb, hfac⟩ := realFactor R W hw
  have hs : ∀ᶠ t in 𝓝[<] R,
      (|B.eval t| * (R-t)^m ≤ C * |aeval t U| * (R-t)^a ∧
       |aeval t U| * (R-t)^a ≤ C * |B.eval t| * (R-t)^m) := by
    filter_upwards [Ioo_mem_nhdsLT hR, Ioo_mem_nhdsLT (show R-δ < R by linarith)]
      with t ht ht'
    obtain ⟨hn, he⟩ := hfrac t ht.1.le ht.2
    have hx : 0 < R - t := sub_pos.mpr ht.2
    have hy : |aeval t W| = |B.eval t| * (R-t)^m := by
      rw [hfac, abs_mul, abs_of_pos (pow_pos hx _), mul_comm]
    rw [mul_assoc C |B.eval t|]
    exact sandwichAbs hn he hc (pow_nonneg hx.le a) hy (hest t ht'.1 ht.2)
  have ham : a ≤ m := compareExp R C _ _ m a B.continuous U.continuous_aeval hb
    (hs.mono fun _ h' => h'.1)
  have hz : aeval R W = 0 := by
    rw [hfac, sub_self, zero_pow (by omega), zero_mul]
  have hu : aeval R U ≠ 0 :=
    (hcop.map (aeval R).toRingHom).ne_zero_or_ne_zero.resolve_right (not_not.mpr hz)
  have hma : m ≤ a := compareExp R C _ _ a m U.continuous_aeval B.continuous hu
    (hs.mono fun _ h' => h'.2)
  have em := le_antisymm hma ham
  subst m
  refine ⟨U.natDegree + 1, W.natDegree + 1, B.natDegree + 1, U.coeff, W.coeff,
    B.coeff, ?_⟩
  dsimp only
  simp only [rationalSum, realSum]
  exact ⟨hu, hb, hfac, hfrac⟩

end ConeGF
