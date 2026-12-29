import Conjectures.TriangleLogSaving.Zk04.Defs

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal

private lemma eval_real {T : ℝ} {n : ℕ} {B : ℂ → ℂ} {f : ℝ → ℝ}
    (heq : ∀ z : ℂ, |z.re| < 1 → lap f z = B z * gen T n z * (1 + 1/(T*(2-z))))
    (a : ℝ) (ha : |a| < 1) :
    (∫ x : ℝ, Real.exp (a*x) * f x) =
      (B a).re * (T/(T-a))^n * (1+1/(T*(2-a))) := by
  have h₁ : lap f a = ((∫ x : ℝ, Real.exp (a*x) * f x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [lap,Complex.ofReal_exp]
  have h₂ : gen T n a = (((T/(T-a))^n : ℝ) : ℂ) := by simp [gen]
  have h₃ : 1 + 1/((T:ℂ)*(2-(a:ℂ))) = ((1+1/(T*(2-a)) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq a (by simpa using ha),h₂,h₃] at h₁
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re h₁.symm

private lemma real_close {T : ℝ} (hT : 10000 ≤ T) {B : ℂ → ℂ}
    (hclose : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (T-z.re)/4 → ‖B z - 1‖ ≤ 3/T^8)
    (a : ℝ) (ha : a ≤ 1) : |(B a).re - 1| ≤ 1/(4*T) := by
  have h := (Complex.abs_re_le_norm _).trans
    (hclose a (by simp; linarith) (by simp; linarith))
  have h' : 12*T ≤ T^8 := by
    calc
      _ ≤ T^2 := by nlinarith
      _ ≤ T^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have : 3/T^8 ≤ 1/(4*T) := by
    have ht : 0 < T := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact (by simpa using h : |(B a).re - 1| ≤ 3/T^8).trans this

private lemma mass_le {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} {B : ℂ → ℂ} {f : ℝ → ℝ}
    (hclose : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (T-z.re)/4 → ‖B z - 1‖ ≤ 3/T^8)
    (heq : ∀ z : ℂ, |z.re| < 1 → lap f z = B z * gen T n z * (1 + 1/(T*(2-z)))) :
    1 ≤ ∫ x : ℝ, f x := by
  have ht : 0 < T := by linarith
  have h := (abs_le.mp (real_close hT hclose 0 (by norm_num))).1
  have h' := eval_real heq 0 (by norm_num)
  simp only [zero_mul,Real.exp_zero,one_mul,sub_zero,div_self ht.ne',one_pow,mul_one] at h'
  rw [h']
  refine le_trans (b := (1-1/(4*T))*(1+1/(T*2))) ?_
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  field_simp
  linarith

private lemma gamma_small {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : (n:ℝ) ≤ T) :
    (T/(T-1/2))^n ≤ 1+2*(n/T) := by
  have ht : 0 < T := by linarith
  have hd : 0 < T - 1/2 := by linarith
  have h : T/(T-1/2) ≤ Real.exp (1/T) := by
    refine le_trans (b := 1/T+1) ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hd]
    field_simp
    linarith
  have h' := pow_le_pow_left₀ (by positivity) h n
  rw [← Real.exp_nat_mul, mul_one_div] at h'
  have he : |(n:ℝ)/T| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one ht]
    exact hn
  have hh := (abs_le.mp (Real.abs_exp_sub_one_le he)).2
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/T)] at hh
  linarith

private lemma moment_le {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} (hn : 2 ≤ n)
    (hn' : (n:ℝ) ≤ T) {B : ℂ → ℂ} {f : ℝ → ℝ}
    (hclose : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (T-z.re)/4 → ‖B z - 1‖ ≤ 3/T^8)
    (heq : ∀ z : ℂ, |z.re| < 1 → lap f z = B z * gen T n z * (1 + 1/(T*(2-z)))) :
    (∫ x : ℝ, Real.exp (x/2) * f x) ≤ 1+1000*((n:ℝ)/T) := by
  have ht : 0 < T := by linarith
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 1/T ≤ (n:ℝ)/T := by gcongr; linarith
  have hq : (n:ℝ)/T ≤ 1 := (div_le_one ht).mpr hn'
  have hA : (B ((1/2:ℝ):ℂ)).re ≤ 1+n/T := by
    have h := (abs_le.mp (real_close hT hclose (1/2) (by norm_num))).2
    have : 1/(4*T) ≤ 1/T := by gcongr; linarith
    linarith
  have hD : 0 < T-1/2 := by linarith
  have hE : 0 < T*(2-1/2) := by positivity
  have hC : 1+1/(T*(2-1/2)) ≤ 1+n/T := by
    have : 1/(T*(2-1/2)) ≤ 1/T := by gcongr; linarith
    linarith
  have h := eval_real heq (1/2) (by norm_num)
  simp_rw [show ∀ x : ℝ, 1/2*x = x/2 by intro x; ring] at h
  rw [h]
  refine (mul_le_mul (mul_le_mul hA (gamma_small hT hn') (by positivity) (by positivity))
    hC (by positivity) (by positivity)).trans ?_
  generalize he : (n:ℝ)/T = t at hq ⊢
  have ht' : 0 ≤ t := by
    rw [← he]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hq ht',mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

private lemma normalized_kills {T : ℝ} (hT : 10000 ≤ T) {n : ℕ} {B : ℂ → ℂ}
    (hzero : ∀ a : ℂ, zero a → T < |a.im| → 0 < ord a ∧ divAt B (a-1/2) (ord a))
    {f : ℝ → ℝ} (hf : fast 2 f)
    (heq : ∀ z : ℂ, |z.re| < 1 → lap f z = B z * gen T n z * (1 + 1/(T*(2-z))))
    (m : ℝ) (a : ℂ) (ha : zero a) (hi : T < |a.im|) : kills (fun x => f x * m) a := by
  obtain ⟨ho,g,hg,he⟩ := hzero a ha hi
  have hw : |(a-1/2).re| < 1 := by
    norm_num
    exact abs_lt.mpr ⟨by linarith [ha.1],by linarith [ha.2.1]⟩
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast (by linarith : T ≠ 0)
  have hr := (abs_lt.mp hw).2
  have hd : (T:ℂ)-(a-1/2) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    rw [Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at this
    linarith
  have hd' : 2-(a-1/2) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    rw [Complex.sub_re,Complex.re_ofNat,Complex.zero_re] at this
    linarith
  have hmul : (T:ℂ)*(2-(a-1/2)) ≠ 0 := mul_ne_zero ht hd'
  have h : kills f a := by
    apply ZE.yields hf ha ho
    refine ⟨fun z => g z * gen T n z * (1+1/(T*(2-z))),?_,?_⟩
    · unfold gen
      fun_prop (disch := first | exact hd | exact hmul)
    · filter_upwards [he, (isOpen_lt Complex.continuous_re.abs
        (continuous_const (y := 1))).mem_nhds hw] with z hz hw'
      rw [heq z hw',hz]
      unfold ord
      ring
  refine ⟨h.1,fun j hj => ?_⟩
  have hJ := h.2 j hj
  unfold J at *
  simp only [Complex.ofReal_mul, ← mul_assoc,integral_mul_const,hJ,zero_mul]

theorem normalize (T : ℝ) (hT : 10000 ≤ T) (n : ℕ) (hn : 2 ≤ n) (hn' : (n:ℝ) ≤ T)
    (B : ℂ → ℂ) (hb : analyticLeft B)
    (hzero : ∀ a : ℂ, zero a → T < |a.im| → 0 < ord a ∧ divAt B (a-1/2) (ord a))
    (hclose : ∀ z : ℂ, z.re ≤ 3 → |z.im| ≤ (T-z.re)/4 → ‖B z - 1‖ ≤ 3/T^8)
    (f : ℝ → ℝ) (hf : fast 2 f) (hp : posSupp f) (hnn : ∀ x, 0 ≤ f x)
    (heq : ∀ z : ℂ, |z.re| < 1 → lap f z = B z * gen T n z * (1 + 1/(T*(2-z)))) :
    ∃ v ∈ values T, T*v ≤ 1000*(n:ℝ) := by
  have _ := hb
  have hm := mass_le hT hclose heq
  let m := ∫ x : ℝ, f x
  have hm1 : 1 ≤ m := hm
  have hm0 : 0 < m := by linarith
  have hi : Integrable f := Integrable.of_integral_ne_zero hm0.ne'
  let g := fun x => f x * m⁻¹
  have hfast : fast 2 g := by
    obtain ⟨hc,C,hC,hb⟩ := hf
    refine ⟨hc.mul continuous_const,C*m⁻¹,by positivity,?_⟩
    intro x
    unfold g
    rw [abs_mul,abs_of_pos (inv_pos.mpr hm0),mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (hb x) (by positivity)
  have hprob : prob g := by
    refine ⟨fun x => mul_nonneg (hnn x) (by positivity),hi.mul_const _,?_⟩
    unfold g
    rw [integral_mul_const]
    exact mul_inv_cancel₀ hm0.ne'
  refine ⟨_, ⟨g,hfast,hprob,fun x hx => by simp [g,hp x hx],
    normalized_kills hT hzero hf heq m⁻¹,rfl⟩, ?_⟩
  unfold g
  simp_rw [← mul_assoc,integral_mul_const]
  have hw := moment_le hT hn hn' hclose heq
  have ht : 0 < T := by linarith
  have hb := mul_le_mul hw (inv_le_one_of_one_le₀ hm1) (inv_nonneg.mpr hm0.le)
    (by positivity)
  rw [mul_one] at hb
  calc
    _ ≤ T*(1+1000*((n:ℝ)/T)-1) := by gcongr
    _ = _ := by field_simp; ring

end Causal
