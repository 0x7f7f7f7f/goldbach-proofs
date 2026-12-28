import Mathlib

open Finset

namespace BV

private theorem rolle_step {r : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {T : Finset ℝ} (hT : ∀ x ∈ T, |x| ≤ r ∧ g x = 0) :
    ∃ U : Finset ℝ, T.card ≤ U.card + 1 ∧ ∀ x ∈ U, |x| ≤ r ∧ deriv g x = 0 := by
  let Z := {x : ℝ | |x| ≤ r ∧ deriv g x = 0}
  by_cases h : Z.Finite
  · refine ⟨h.toFinset, ?_, fun _ hx => h.mem_toFinset.mp hx⟩
    refine le_trans (card_le_sdiff_of_interleaved (s := T) (t := h.toFinset) ?_)
      (Nat.add_le_add_right (card_le_card sdiff_subset) 1)
    intro x hx y hy hxy _
    obtain ⟨z, hz, hzero⟩ := exists_deriv_eq_zero hxy hg.continuousOn
      ((hT x hx).2.trans (hT y hy).2.symm)
    exact ⟨z, h.mem_toFinset.mpr ⟨abs_le.mpr
      ⟨(abs_le.mp (hT x hx).1).1.trans hz.1.le,
       hz.2.le.trans (abs_le.mp (hT y hy).1).2⟩, hzero⟩, hz⟩
  · obtain ⟨U, hU, hc⟩ := Set.Infinite.exists_subset_card_eq h T.card
    exact ⟨U, by omega, fun _ hx => hU hx⟩

private theorem rolle_bound {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (d : ℕ)
    (g : ℝ → ℝ) (hg : ContDiff ℝ d g)
    (hb : ∀ x : ℝ, |x| ≤ r → |iteratedDeriv d g x| ≤ B)
    (T : Finset ℝ) (hc : d ≤ T.card) (hT : ∀ x ∈ T, |x| ≤ r ∧ g x = 0)
    (k : ℕ) (hk : k ≤ d) (x : ℝ) (hx : |x| ≤ r) :
    |iteratedDeriv k g x| ≤ (2 * r) ^ (d - k) * B := by
  induction d generalizing g T k x with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa using hb x hx
  | succ d ih =>
    obtain ⟨U, hU, hz⟩ := rolle_step hg.continuous hT
    have hdg : ContDiff ℝ d (deriv g) := ContDiff.deriv' (by simpa using hg)
    rw [iteratedDeriv_succ'] at hb
    have step := ih (deriv g) hdg hb U (by omega) hz
    cases k with
    | succ k =>
      rw [iteratedDeriv_succ', Nat.succ_sub_succ_eq_sub]
      exact step k (by omega) x hx
    | zero =>
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < T.card by omega)
      have diff := hg.differentiable (by norm_cast)
      have bnd : ∀ t ∈ Set.Icc (-r) r, ‖deriv g t‖ ≤ (2 * r)^d * B := by
        intro t ht
        simpa only [iteratedDeriv_zero, Real.norm_eq_abs, Nat.sub_zero] using
          step 0 (Nat.zero_le _) t (abs_le.mpr ht)
      have ineq := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => diff t) bnd (abs_le.mp (hT y hy).1) (abs_le.mp hx)
      rw [(hT y hy).2, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at ineq
      have dist : |x - y| ≤ 2 * r := by
        have h := abs_sub_le x 0 y
        rw [sub_zero, zero_sub, abs_neg] at h
        linarith [(hT y hy).1]
      rw [iteratedDeriv_zero, Nat.sub_zero, pow_succ, mul_right_comm _ (2 * r) B]
      exact ineq.trans (mul_le_mul_of_nonneg_left dist (by positivity))

private theorem polyIter (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) =
      fun x => (Polynomial.derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun _ => Polynomial.deriv _

theorem interpolate (d : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r B : ℝ), 0 < r → r ≤ 1 → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContDiff ℝ d f →
      (∀ z : ℝ, |z| ≤ r → |iteratedDeriv d f z| ≤ B) →
      ∀ S : Finset ℝ, S.card ≤ d → (∀ z ∈ S, |z| ≤ r) →
      ∃ a : ℕ → ℝ, (∀ z ∈ S, f z = ∑ k ∈ range d, a k * z^k) ∧
        ∀ k : ℕ, k < d →
          |a k - iteratedDeriv k f 0 / (k.factorial : ℝ)| ≤ K * r * B := by
  refine ⟨2^d, by positivity, ?_⟩
  intro r B hr hr1 hB f hf hb S hc hs
  obtain ⟨V, hv, hvc⟩ := (Set.Icc_infinite (show -r < r by linarith)).exists_subset_card_eq d
  obtain ⟨T, hST, ht, htc⟩ := exists_subsuperset_card_eq
    (show S ⊆ S ∪ V from subset_union_left) hc
    (hvc.ge.trans (card_le_card subset_union_right))
  have ht' : ∀ x ∈ T, |x| ≤ r := by
    intro x hx
    rcases mem_union.mp (ht hx) with h | h
    · exact hs x h
    · exact abs_le.mpr (hv h)
  let p := Lagrange.interpolate T id f
  have hp : p.degree < ↑d := by
    simpa only [htc] using Lagrange.degree_interpolate_lt f (Set.injOn_id (T : Set ℝ))
  have hpn : p.natDegree < d := by
    by_cases h : p = 0
    · simpa [h] using hd
    · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr hp
  have hpT : ∀ x ∈ T, p.eval x = f x :=
    fun _ hx => Lagrange.eval_interpolate_at_node f (Set.injOn_id (T : Set ℝ)) hx
  refine ⟨p.coeff, ?_, ?_⟩
  · intro z hz
    exact (hpT z (hST hz)).symm.trans (Polynomial.eval_eq_sum_range' hpn z)
  have smooth : ContDiff ℝ d (fun x => p.eval x) := by
    simp_rw [Polynomial.eval_eq_sum_range' hpn]
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (contDiff_id.pow i)
  let g := f - (fun x => p.eval x)
  have hg : ContDiff ℝ d g := hf.sub smooth
  have hgT : ∀ x ∈ T, |x| ≤ r ∧ g x = 0 := by
    intro x hx
    exact ⟨ht' x hx, sub_eq_zero.mpr (hpT x hx).symm⟩
  have eqg (k : ℕ) (hk : k ≤ d) (x : ℝ) :
      iteratedDeriv k g x = iteratedDeriv k f x - (Polynomial.derivative^[k] p).eval x := by
    rw [← congrFun (polyIter p k) x]
    exact iteratedDeriv_sub (hf.of_le (Nat.cast_le.mpr hk)).contDiffAt
      (smooth.of_le (Nat.cast_le.mpr hk)).contDiffAt
  have hgb : ∀ z : ℝ, |z| ≤ r → |iteratedDeriv d g z| ≤ B := by
    intro z hz
    rw [eqg d le_rfl, Polynomial.iterate_derivative_eq_zero_of_degree_lt hp,
      Polynomial.eval_zero, sub_zero]
    exact hb z hz
  intro k hk
  have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpos : (0 : ℝ) < k.factorial := zero_lt_one.trans_le hfac
  have heq : iteratedDeriv k g 0 = iteratedDeriv k f 0 - (k.factorial : ℝ) * p.coeff k := by
    rw [eqg k hk.le, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  calc
    _ = |iteratedDeriv k g 0| / (k.factorial : ℝ) := by
      rw [heq, abs_sub_comm, ← abs_of_pos hpos, ← abs_div, abs_of_pos hpos,
        sub_div, mul_div_cancel_left₀ _ hpos.ne']
    _ ≤ |iteratedDeriv k g 0| := div_le_self (abs_nonneg _) hfac
    _ ≤ (2 * r) ^ (d - k) * B :=
      rolle_bound hr hB d g hg hgb T htc.ge hgT k hk.le 0 (by simpa using hr.le)
    _ ≤ 2^d * r * B := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d k))
          (pow_le_of_le_one hr.le hr1 (by omega)) (by positivity) (by positivity)) hB

end BV
