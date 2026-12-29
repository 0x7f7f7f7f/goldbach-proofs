import Conjectures.TriangleLogSaving.Zk04.Defs

noncomputable section
open MeasureTheory ZE Filter Set
open scoped Real Topology
namespace Causal

private theorem kernel_le {a : ℂ} (ha : a.re ≤ -1) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x:ℂ)^m * Complex.exp (a*x)‖ ≤ x^m * Real.exp (-x) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx _)

private theorem kernel_int {a : ℂ} (ha : a.re ≤ -1) (m : ℕ) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^m * Complex.exp (a*x)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x^m * Real.exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul, one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]) zero_lt_one zero_lt_one
  exact Integrable.mono' h (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => kernel_le ha m (le_of_lt hx))

private theorem kernel_eval {a : ℂ} (ha : a.re ≤ -1) (m : ℕ) :
    (∫ x : ℝ in Ioi 0, (x:ℂ)^m * Complex.exp (a*x)) =
      (m.factorial:ℂ) / (-a)^(m+1) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  induction m with
  | zero =>
    simp [div_eq_mul_inv, integral_exp_mul_complex_Ioi (show a.re < 0 by linarith)]
  | succ m ih =>
    let f (k : ℕ) (x : ℝ) := (x:ℂ)^k * Complex.exp (a*x)
    have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (f (m+1))
        (((m:ℂ)+1)*f m x + a*f (m+1) x) x := by
      intro x _
      have h : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
      convert (h.pow (m+1)).mul (h.const_mul a).cexp using 1
      simp [f]
      ring
    have ht : Tendsto (f (m+1)) atTop (𝓝 0) :=
      squeeze_zero_norm' ((eventually_ge_atTop (0:ℝ)).mono fun _ hx => kernel_le ha _ hx)
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero _)
    have h1 : IntegrableOn (fun x => ((m:ℂ)+1)*f m x) (Ioi 0) :=
      (kernel_int ha m).const_mul _
    have h2 : IntegrableOn (fun x => a*f (m+1) x) (Ioi 0) :=
      (kernel_int ha (m+1)).const_mul _
    have eq := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f' := fun x => ((m:ℂ)+1)*f m x + a*f (m+1) x) hd (h1.add h2) ht
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      show f (m+1) 0 = 0 by simp [f]] at eq
    unfold f at eq
    rw [ih] at eq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (-a) (m+1)]
    field_simp at eq ⊢
    linear_combination eq

private theorem pulse_lap {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n)
    (z : ℂ) (hz : |z.re| < 1) : lap (pulse T n) z = gen T n z := by
  have ha : (z - T).re ≤ -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [(abs_lt.mp hz).2]
  have hfact : ((n-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  unfold lap
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)]
  · calc
      _ = ∫ x : ℝ in Ioi 0, ((T:ℂ)^n / ((n-1).factorial:ℂ)) *
          ((x:ℂ)^(n-1) * Complex.exp ((z-T)*x)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            simp only [pulse, ite_eq_left (show 0 ≤ x from le_of_lt hx)]
            push_cast
            rw [sub_mul, sub_eq_add_neg, Complex.exp_add]
            ring
      _ = gen T n z := by
            rw [integral_const_mul, kernel_eval ha, neg_sub,
              Nat.sub_add_cancel (by omega : 1 ≤ n), gen, div_pow]
            field_simp
  · intro x hx
    have hx' : x ≤ 0 := le_of_not_gt hx
    rcases hx'.eq_or_lt with rfl | h
    · simp [pulse, zero_pow (by omega : n-1 ≠ 0)]
    · simp [pulse, not_le.mpr h]

private theorem pulse_nn {T : ℝ} (hT : 0 < T) (n : ℕ) (x : ℝ) :
    0 ≤ pulse T n x := by
  unfold pulse
  split
  · positivity
  · exact le_rfl

private theorem pulse_fast {T : ℝ} (hT : 10 ≤ T) {n : ℕ} (hn : 2 ≤ n) :
    fast 3 (pulse T n) := by
  have hT' : 0 < T := by linarith
  constructor
  · unfold pulse
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id
    intro x hx
    change 0 = x at hx
    simp [← hx, zero_pow (by omega : n-1 ≠ 0)]
  refine ⟨T^n, by positivity, ?_⟩
  intro x
  rw [abs_of_nonneg (pulse_nn hT' n x)]
  unfold pulse
  split
  next hx =>
    rw [abs_of_nonneg hx]
    calc
      _ = T^n * (x^(n-1) / ((n-1).factorial:ℝ) * Real.exp (-(T*x))) := by ring
      _ ≤ T^n * (Real.exp x * Real.exp (-(T*x))) := by
        gcongr
        exact Real.pow_div_factorial_le_exp x hx _
      _ ≤ _ := by
        rw [← Real.exp_add]
        gcongr
        nlinarith
  · positivity

private theorem fact_est (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial:ℝ) ≤ (k:ℝ)^(k+1) * Real.exp (1-k) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h := Real.one_sub_div_pow_le_exp_neg (n := k+1) (t := 1) (by push_cast; linarith)
    rw [show (1:ℝ) - 1 / ((k+1:ℕ):ℝ) = k / ((k+1:ℕ):ℝ) by
      push_cast
      field_simp
      ring, div_pow] at h
    have hpow := (div_le_iff₀ (by positivity : 0 < ((k+1:ℕ):ℝ)^(k+1))).mp h
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc
      _ ≤ ((k+1:ℕ):ℝ) * ((Real.exp (-1) * ((k+1:ℕ):ℝ)^(k+1)) * Real.exp (1-k)) :=
        mul_le_mul_of_nonneg_left (ih.trans
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)) (by positivity)
      _ = _ := by
        rw [show (1:ℝ) - ((k+1:ℕ):ℝ) = -1 + (1-k) by push_cast; ring,
          Real.exp_add, pow_succ _ (k+1)]
        ring

private theorem fact_scale {n : ℕ} (hn : 2 ≤ n) :
    ((n-1).factorial:ℝ) * Real.exp n ≤ 10 * (((n-1:ℕ):ℝ))^n := by
  have h := fact_est (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  calc
    _ ≤ (((n-1:ℕ):ℝ))^n * Real.exp (1-((n-1:ℕ):ℝ)) * Real.exp n := by
      gcongr
    _ = Real.exp 1 * Real.exp 1 * (((n-1:ℕ):ℝ))^n := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 1 - ((n-1:ℕ):ℝ) + (n:ℝ) = 1+1 by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring, mul_comm]
    _ ≤ _ := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul he he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)) (by positivity)

private theorem saddle_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : 0 < x) :
    let σ := T-(n:ℝ)/x
    (T-σ)/(10*n) * (T/(T-σ))^n * Real.exp (-(σ*x)) ≤ pulse T n x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : x^n = x^(n-1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  dsimp only
  rw [sub_sub_cancel, show -((T-n/x)*x) = (n:ℝ) + -(T*x) by field_simp; ring,
    Real.exp_add]
  calc
    _ = T^n * x^(n-1) * Real.exp (-(T*x)) * (Real.exp n / (10 * (n:ℝ)^n)) := by
      rw [div_pow, div_pow, hp]
      field_simp
    _ ≤ pulse T n x := by
      simp only [pulse, ite_eq_left hx.le]
      rw [div_eq_mul_inv (T^n*x^(n-1)*_)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact (fact_scale hn).trans (by gcongr; omega)

private theorem edge_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hl : ((n:ℝ)-1)/T ≤ x) (hu : x ≤ (n:ℝ)/T) :
    T/(100*n) ≤ pulse T n x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : ((n-1:ℕ):ℝ) ≤ T*x := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_comm]
    exact (div_le_iff₀ hT).mp hl
  have hu' : T*x ≤ n := by rw [mul_comm]; exact (le_div_iff₀ hT).mp hu
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hk) hT
  have hb : ((n-1).factorial:ℝ) * Real.exp (T*x) ≤
      (100 * (n:ℝ)) * (T*x)^(n-1) := by
    calc
      _ ≤ ((n-1).factorial:ℝ) * Real.exp n := by gcongr
      _ ≤ 10 * ((n-1:ℕ):ℝ)^n := fact_scale hn
      _ = (10 * ((n-1:ℕ):ℝ)) * ((n-1:ℕ):ℝ)^(n-1) := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ ≤ _ := by
        have hkn : ((n-1:ℕ):ℝ) ≤ n := hk.trans hu'
        exact mul_le_mul (mul_le_mul (by norm_num) hkn (by positivity) (by norm_num))
          (pow_le_pow_left₀ (by positivity) hk _) (by positivity) (by positivity)
  simp only [pulse, ite_eq_left hx, Real.exp_neg]
  have hp : T^n = T * T^(n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hp]
  rw [mul_pow] at hb
  have hf : 0 < ((n-1).factorial:ℝ) := by positivity
  field_simp
  linarith

theorem gamma : ∀ T : ℝ, 10 ≤ T → ∀ n : ℕ, 2 ≤ n →
    fast 3 (pulse T n) ∧ posSupp (pulse T n) ∧ (∀ x, 0 ≤ pulse T n x) ∧
    (∀ z : ℂ, |z.re| < 1 → lap (pulse T n) z = gen T n z) ∧
    (∀ x : ℝ, 0 < x → x ≤ (n:ℝ)/T →
      let σ := T-(n:ℝ)/x
      (T-σ)/(10*n) * (T/(T-σ))^n * Real.exp (-(σ*x)) ≤ pulse T n x) ∧
    (∀ x : ℝ, ((n:ℝ)-1)/T ≤ x → x ≤ (n:ℝ)/T → T/(100*n) ≤ pulse T n x) := by
  intro T hT n hn
  have hp : 0 < T := by linarith
  exact ⟨pulse_fast hT hn, fun x hx => by simp [pulse, not_le.mpr hx],
    pulse_nn hp n, pulse_lap hT hn, fun _ hx _ => saddle_le hp hn hx,
    fun _ hl hu => edge_le hp hn hl hu⟩

end Causal
