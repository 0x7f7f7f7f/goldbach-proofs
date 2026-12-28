import Mathlib

open MeasureTheory Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace Spin

def Reg (G : ℂ → ℂ) := ∀ w : ℂ, 0 < w.re →
  DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

variable {G : ℂ → ℂ}
lemma beta {s : ℂ} {h : ℝ} :
    ‖Complex.betaIntegral s h‖ ≤ ‖Complex.betaIntegral s.re h‖ := by
  simp only [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo]
  apply (norm_integral_le_integral_norm _).trans
  let f := fun x : ℝ => ‖(x:ℂ)^(s-1)*(1-(x:ℂ))^((h:ℂ)-1)‖
  have he : (∫ x in Set.Ioo (0:ℝ) 1, (x:ℂ)^((s.re:ℂ)-1)*(1-(x:ℂ))^((h:ℂ)-1)) =
      Complex.ofReal (∫ x in Set.Ioo (0:ℝ) 1, f x) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := f) (μ := volume.restrict (Set.Ioo (0:ℝ) 1)))
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp [f]
    have hp : 0 < 1-x := sub_pos.mpr hx.2
    rw [norm_mul,show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow hp.le]
    simp
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

lemma gamma_step (hg : Reg G) {s : ℂ} (hs : 0 < s.re) {h : ℝ} (hh : 0 < h) :
    (G ((s.re:ℂ)+h)).re - (G s.re).re ≤ (G (s+h)).re - (G s).re := by
  have he : ∀ z : ℂ, 0 < z.re → ‖Complex.Gamma z‖ = Real.exp (G z).re := by
    intro z hz
    rw [← (hg _ hz).2,Complex.norm_exp]
  have b := beta (s := s) (h := h)
  rw [Complex.betaIntegral_eq_Gamma_mul_div s h hs hh,Complex.betaIntegral_eq_Gamma_mul_div (s.re:ℂ) h hs hh,
    norm_div,norm_div,norm_mul,norm_mul,he s hs, he s.re hs, he (h:ℂ) hh,
    he (s+h) (by simp; linarith),he ((s.re:ℂ)+h) (by simp;linarith),
    ← Real.exp_add,← Real.exp_sub,← Real.exp_add,← Real.exp_sub,Real.exp_le_exp] at b
  linarith

lemma gd (hg : Reg G) {s : ℂ} (hs : 0 < s.re) : HasDerivAt G (Complex.digamma s) s := by
  have eq : (fun z => Complex.exp (G z)) =ᶠ[𝓝 s] Complex.Gamma := by
    filter_upwards [(Complex.continuous_re.continuousAt (x := s)).eventually (lt_mem_nhds hs)] with z hz
    exact (hg z hz).2
  have h := ((hg s hs).1.hasDerivAt.cexp.congr_of_eventuallyEq eq.symm).deriv
  rw [Complex.digamma_def,logDeriv_apply,h,← (hg s hs).2,mul_comm,mul_div_cancel_right₀ _
    (Complex.exp_ne_zero _)]
  exact (hg s hs).1.hasDerivAt

lemma gbound (hg : Reg G) {s : ℂ} (hs : 0 < s.re) :
    (Complex.digamma (s.re:ℂ)).re ≤ (Complex.digamma s).re := by
  have h : ∀ z : ℂ, 0 < z.re →
      HasDerivAt (fun t : ℝ => (G (z+t)).re) (Complex.digamma z).re 0 := by
    intro z hz
    apply HasDerivAt.real_of_complex (e := fun t : ℂ => G (z+t))
    have e : HasDerivAt G (Complex.digamma z) (z+((0:ℝ):ℂ)) := by simpa using gd hg hz
    simpa only [mul_one] using! e.comp _ ((hasDerivAt_id' ((0:ℝ):ℂ)).const_add z)
  apply le_of_tendsto_of_tendsto (h (s.re:ℂ) hs).tendsto_slope_zero_right (h s hs).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [zero_add,Complex.ofReal_zero,add_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (gamma_step hg hs ht') (by positivity)

lemma right_ne {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m:ℂ) := by
  intro m e
  rw [e,Complex.neg_re,Complex.natCast_re] at hs
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma large_real (C : ℝ) :
    ∃ N : ℕ, C + 1 ≤ (Complex.digamma ((1:ℂ)/4+N)).re := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (C+1-(Complex.digamma (1/4)).re))
  obtain ⟨N,hN⟩ := h.exists
  refine ⟨N,?_⟩
  rw [Complex.digamma_apply_add_nat (right_ne (by norm_num)),Complex.add_re,Complex.re_sum]
  rw [← sub_le_iff_le_add']
  refine hN.trans (Finset.sum_le_sum fun k _ => ?_)
  rw [show (1:ℂ)/4+k = ((1/4+(k:ℝ):ℝ):ℂ) by push_cast;ring,← Complex.ofReal_inv,Complex.ofReal_re,
    ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma high_bound (C : ℝ) :
    ∃ N : ℕ, ∀ G : ℂ → ℂ, Reg G → ∀ z : ℂ, z.re = 1/4 → N+1 ≤ |z.im| → C ≤ (Complex.digamma z).re := by
  obtain ⟨N,hN⟩ := large_real C
  refine ⟨N,?_⟩
  intro G hg z hz hi
  have hr : 0 < z.re := by rw [hz]; norm_num
  have hc := gbound hg (s := z+N) (by simp; positivity)
  rw [Complex.add_re,Complex.natCast_re,hz] at hc
  push_cast at hc
  rw [Complex.digamma_apply_add_nat (right_ne hr),Complex.add_re,Complex.re_sum] at hc
  have h : ∑ k ∈ Finset.range N, ((z+(k:ℂ))⁻¹).re ≤ ∑ _k ∈ Finset.range N, (1:ℝ)/(N+1) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_inv,← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact hi.trans (by simpa using Complex.abs_im_le_norm (z+(k:ℂ)))
  have h' : ∑ _k ∈ Finset.range N, (1:ℝ)/(N+1) ≤ 1 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  linarith

def theta (G : ℂ → ℂ) (z : ℂ) :=
  (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I) - z*(Real.log Real.pi:ℂ)/2

lemma deriv_step (a b c : ℂ) :
    (a * (Complex.I * 1 / 2) - b * -(Complex.I * 1 / 2))/(2*Complex.I) - (1*c)/2 =
      (a+b)/4-c/2 := by field_simp [Complex.I_ne_zero]; ring

lemma re_step (a b : ℂ) (c : ℝ) :
    ((a+b)/4-(c:ℂ)/2).re = (a.re+b.re)/4 - c/2 := by
  rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
  rw [Complex.sub_re,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re]

lemma theta_add (hg : Reg G) (u : ℝ) :
    HasDerivAt (fun z : ℂ => G (1/4+Complex.I*z/2))
      (Complex.digamma (1/4+Complex.I*u/2) * (Complex.I * 1 / 2)) (u:ℂ) := by
  have h := (((hasDerivAt_id' (u:ℂ)).const_mul Complex.I).div_const 2).const_add (1/4)
  have he : 0 < ((1:ℂ)/4+Complex.I*u/2).re := by norm_num [Complex.mul_re]
  exact (gd hg he).comp (u:ℂ) h

lemma theta_sub (hg : Reg G) (u : ℝ) :
    HasDerivAt (fun z : ℂ => G (1/4-Complex.I*z/2))
      (Complex.digamma (1/4-Complex.I*u/2) * -(Complex.I * 1 / 2)) (u:ℂ) := by
  have h := (((hasDerivAt_id' (u:ℂ)).const_mul Complex.I).div_const 2).const_sub (1/4)
  have he : 0 < ((1:ℂ)/4-Complex.I*u/2).re := by norm_num [Complex.mul_re]
  exact (gd hg he).comp (u:ℂ) h

lemma theta_eq (hg : Reg G) (u : ℝ) :
    (deriv (theta G) (u:ℂ)).re = ((Complex.digamma (1/4+Complex.I*u/2)).re +
      (Complex.digamma (1/4-Complex.I*u/2)).re)/4 - Real.log Real.pi/2 := by
  have h₁ := theta_add hg u
  have h₂ := theta_sub hg u
  have h₃ := ((hasDerivAt_id' (u:ℂ)).mul_const (Real.log Real.pi:ℂ)).div_const 2
  have hd := (((h₁.sub h₂).div_const (2*Complex.I)).sub h₃).deriv
  rw [deriv_step] at hd
  exact (congrArg Complex.re hd).trans (re_step _ _ (Real.log Real.pi))

def span (t : ℝ) := 2*Real.sqrt t
def window (K : ℕ) (t : ℝ) := ∀ u ∈ Set.Icc t (t+span t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K
def height (G : ℂ → ℂ) (t : ℝ) := 2*(deriv (theta G) ((t+span t/2:ℝ):ℂ)).re + 11/5

lemma highWindow : ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ K : ℕ, ∀ t : ℝ, K₀ ≤ K → 0 < t →
    window K t → ∀ G, Reg G → 4 ≤ height G t := by
  obtain ⟨N,hN⟩ := high_bound (Real.log Real.pi+2)
  refine ⟨N+100,by omega,?_⟩
  intro K t hk ht hw G hg
  have hk' : (N:ℝ)+100 ≤ K := by exact_mod_cast hk
  have hp : 0 ≤ span t := by unfold span; positivity
  have hm : ↑K ≤ Real.sqrt (t/(2*Real.pi)) := by
    rw [← hw t ⟨le_rfl,by linarith⟩]
    exact Nat.floor_le (by positivity)
  have hh : (N:ℝ)+1 ≤ t/2 := by
    have h' : (N:ℝ)+1 ≤ t/(2*Real.pi) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ t/(2*Real.pi) by positivity), Nat.cast_nonneg (α := ℝ) N]
    rw [le_div_iff₀ (by positivity)] at h'
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) N]
  let u := t+span t/2
  have hu : (N:ℝ)+1 ≤ u/2 := by unfold u; linarith
  have e₁ := hN G hg (1/4+Complex.I*u/2) (by norm_num [Complex.mul_re]) (by
    norm_num [Complex.mul_re,Complex.mul_im]
    exact hu.trans (le_abs_self _))
  have e₂ := hN G hg (1/4-Complex.I*u/2) (by norm_num [Complex.mul_re]) (by
    norm_num [Complex.mul_re,Complex.mul_im]
    exact hu.trans (le_abs_self _))
  change 4 ≤ 2 * (deriv (theta G) (u:ℂ)).re + 11/5
  rw [theta_eq hg]
  linarith

def den (p : ℂ) := Complex.cos (2*(Real.pi:ℂ)*p)
def num (p : ℂ) := Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))
def rat (p : ℂ) := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else num p / den p

lemma cosRoot {p : ℂ} (h : den p = 0) : ∃ k : ℤ, p = (2*(k:ℂ)+1)/4 := by
  obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp h
  refine ⟨k,?_⟩
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ hπ
  linear_combination hk / 2

lemma denAna (p : ℂ) : AnalyticAt ℂ den p := by
  unfold den
  fun_prop

lemma numAna (p : ℂ) : AnalyticAt ℂ num p := by
  unfold num
  fun_prop

lemma denData {p : ℂ} (hp : p = 1/4 ∨ p = 3/4) :
    den p = 0 ∧ num p = 0 ∧ deriv den p ≠ 0 ∧ deriv num p = 1/2 * deriv den p := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := (((hasDerivAt_id' p).const_mul (2*(Real.pi:ℂ))).ccos).deriv
  have hn := ((((((hasDerivAt_id' p).pow 2).sub (hasDerivAt_id' p)).sub_const (1/16)).const_mul
    (2*(Real.pi:ℂ))).ccos).deriv
  simp only [Pi.sub_apply,Pi.pow_apply] at hn
  unfold den num
  rw [hd,hn]
  rcases hp with rfl|rfl
  · rw [show 2*(Real.pi:ℂ)*(1/4) = (Real.pi:ℂ)/2 by ring,
        show 2*(Real.pi:ℂ)*((1/4)^2-1/4-1/16) = -((Real.pi:ℂ)/2) by ring]
    simp [Complex.cos_pi_div_two,Complex.sin_pi_div_two,hπ]
    ring
  · rw [show 2*(Real.pi:ℂ)*(3/4) = (Real.pi:ℂ)/2+Real.pi by ring,
        show 2*(Real.pi:ℂ)*((3/4)^2-3/4-1/16) = -((Real.pi:ℂ)/2) by ring]
    simp [Complex.cos_add_pi,Complex.sin_add_pi,Complex.cos_pi_div_two,Complex.sin_pi_div_two,hπ]
    ring

lemma ratAna {p : ℂ} (h : den p = 0 → p = 1/4 ∨ p = 3/4) :
    AnalyticAt ℂ rat p := by
  by_cases hp : den p = 0
  · obtain ⟨_,hn,hd,he⟩ := denData (h hp)
    have hh : dslope den p p ≠ 0 := by rwa [dslope_same]
    apply (((numAna p).dslope p).div ((denAna p).dslope p) hh).congr
    filter_upwards [(((denAna p).dslope p).continuousAt.eventually_ne hh)] with z hz
    rw [Pi.div_apply]
    by_cases e : z = p
    · subst z
      rw [rat,ite_eq_left (h hp),dslope_same,dslope_same,he,mul_div_cancel_right₀ _ hd]
    rw [dslope_of_ne _ e,slope_def_field,hp,sub_zero] at hz
    have hd' : den z ≠ 0 := by
      intro he'
      simp [he'] at hz
    have h' : ¬ (z = 1/4 ∨ z = 3/4) := fun he' => hd' (denData he').1
    rw [rat,ite_eq_right h',dslope_of_ne _ e,dslope_of_ne _ e,slope_def_field,slope_def_field,
      hp,hn,sub_zero,sub_zero]
    field_simp [sub_ne_zero.mpr e]
  · apply ((numAna p).div (denAna p) hp).congr
    filter_upwards [(denAna p).continuousAt.eventually_ne hp] with z hz
    have h' : ¬ (z = 1/4 ∨ z = 3/4) := fun he' => hz (denData he').1
    simp only [rat,ite_eq_right h',Pi.div_apply]

def y (z : ℂ) := z/(2*(Real.pi:ℂ))
def p (K : ℕ) (z : ℂ) := (y z)^(1/2:ℂ)-(K:ℂ)
def pref (K : ℕ) (z : ℂ) := (-1:ℂ)^(K-1) * (y z)^(-1/4:ℂ)
def rem (K : ℕ) (z : ℂ) := pref K z * rat (p K z)

lemma y_re (z : ℂ) : (y z).re = z.re / (2*Real.pi) := by
  unfold y
  rw [show 2*(Real.pi:ℂ) = ((2*Real.pi:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re]

lemma y_slit {z : ℂ} (h : 0 < z.re) : y z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [y_re];positivity))

lemma cp_sq (z : ℂ) : ((y z)^(1/2:ℂ))^2 = y z := by
  rw [← Complex.cpow_mul_nat,show (1/2:ℂ) * ((2:ℕ):ℂ) = 1 by norm_num,Complex.cpow_one]

lemma rect_root {K : ℕ} {t : ℝ} {z : ℂ} (hw : window K t)
    (hz : z.re ∈ Set.Icc t (t+span t)) (h : den (p K z) = 0) :
    p K z = 1/4 ∨ p K z = 3/4 := by
  obtain ⟨k,hk⟩ := cosRoot h
  let r := (2*(k:ℝ)+1)/4
  have he : p K z = (r:ℂ) := by unfold r; push_cast;exact hk
  have he' : y z ^ (1/2:ℂ) = ((r + K : ℝ):ℂ) := by
    unfold p at he
    push_cast
    exact sub_eq_iff_eq_add.mp he
  have hy : y z = (((r + K:ℝ)^2:ℝ):ℂ) := by
    rw [← cp_sq z,he']
    push_cast
    rfl
  have hp : Real.sqrt (z.re/(2*Real.pi)) = r + K := by
    rw [← y_re,hy,Complex.ofReal_re,Real.sqrt_eq_rpow]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_cpow (sq_nonneg _)]
    push_cast at he' ⊢
    rw [hy] at he'
    push_cast at he'
    exact he'
  have hlo := Nat.floor_le (Real.sqrt_nonneg (z.re/(2*Real.pi)))
  have hhi := Nat.lt_floor_add_one (Real.sqrt (z.re/(2*Real.pi)))
  rw [hw _ hz,hp] at hlo hhi
  unfold r at hlo hhi
  have h1 : 0 ≤ 2*k+1 := by exact_mod_cast (show (0:ℝ) ≤ 2*k+1 by linarith)
  have h2 : 2*k+1 < 4 := by exact_mod_cast (show 2*(k:ℝ)+1 < 4 by linarith)
  rcases (show k = 0 ∨ k = 1 by omega) with e|e <;> rw [hk,e] <;> norm_num

def strip := {z : ℂ | |z.im| < 1/2}
def domain := {z : ℂ | 0 < z.re ∧ z ∈ strip}
lemma doma_connect : IsPreconnected domain := by
  have he : domain = {z : ℂ | 0 < z.re} ∩
     ({z : ℂ | -(1/2:ℝ) < z.im} ∩ {z : ℂ | z.im < 1/2}) := by
    ext z; simp [domain,strip,abs_lt]
  rw [he]
  exact ((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
    ((convex_halfSpace_gt Complex.imLm.isLinear _).inter (convex_halfSpace_lt Complex.imLm.isLinear _))).isPreconnected

lemma y_ana (z : ℂ) : AnalyticAt ℂ y z := by unfold y; fun_prop
lemma p_ana (K : ℕ) {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (p K) z :=
  ((y_ana z).cpow analyticAt_const (y_slit hz)).sub analyticAt_const
lemma rem_ana (K : ℕ) {z : ℂ} (hz : 0 < z.re)
    (hs : den (p K z) = 0 → p K z = 1/4 ∨ p K z = 3/4) : AnalyticAt ℂ (rem K) z :=
  (analyticAt_const.mul ((y_ana z).cpow analyticAt_const (y_slit hz))).mul
    ((ratAna hs).comp (p_ana K hz))

lemma theta_ana (hg : Reg G) {z : ℂ} (hz : z ∈ strip) : AnalyticAt ℂ (theta G) z := by
  have h : ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ G u := by
    intro u hu
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hu)] with w hw
    exact (hg w hw).1
  have ht : |z.im| < 1/2 := hz
  have h₁ := h (1/4+Complex.I*z/2) (by norm_num [Complex.mul_re];linarith [(abs_lt.mp ht).2])
  have h₂ := h (1/4-Complex.I*z/2) (by norm_num [Complex.mul_re];linarith [(abs_lt.mp ht).1])
  have a₁ : AnalyticAt ℂ (fun u : ℂ => G (1/4+Complex.I*u/2)) z :=
    h₁.comp (f := fun u : ℂ => 1/4+Complex.I*u/2) (by fun_prop)
  have a₂ : AnalyticAt ℂ (fun u : ℂ => G (1/4-Complex.I*u/2)) z :=
    h₂.comp (f := fun u : ℂ => 1/4-Complex.I*u/2) (by fun_prop)
  exact ((a₁.sub a₂).div analyticAt_const (by exact mul_ne_zero two_ne_zero Complex.I_ne_zero)).sub
    (show AnalyticAt ℂ (fun u : ℂ => u*(Real.log Real.pi:ℂ)/2) z by fun_prop)

abbrev Ph (K : ℕ) := Fin (K+1) → ℝ
def F (K : ℕ) (x : Ph K) (z : ℂ) :=
  ∑ n ∈ Finset.Icc 1 K,
    Complex.exp (Complex.I * ((∑ i : Fin (K+1), (n.factorization i.val:ℝ) *
      (if K < i.val^2 then 2*Real.pi*x i else 0) : ℝ):ℂ)) * (n:ℂ)^(-1/2-Complex.I*z)

lemma F_diff (K : ℕ) (x : Ph K) : Differentiable ℂ (F K x) := by
  apply Differentiable.fun_sum
  intro n hn
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  have h : (n:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; positivity))
  apply Differentiable.const_mul
  exact (differentiable_const _).cpow (by fun_prop) fun _ => h

lemma F_cont (K : ℕ) : Continuous (fun q : Ph K × ℂ => F K q.1 q.2) := by
  unfold F
  apply continuous_finsetSum
  intro n hn
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnz : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  apply Continuous.mul
  · apply Continuous.cexp
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    apply continuous_finsetSum
    intro i _
    split <;> fun_prop
  · exact Continuous.const_cpow (by fun_prop) (Or.inl hnz)

def A (K : ℕ) (G : ℂ → ℂ) (x : Ph K) (z : ℂ) :=
  Complex.exp (Complex.I * theta G z) * F K x z +
    Complex.exp (-Complex.I * theta G z) * star (F K x (star z))
def Y (K : ℕ) (G : ℂ → ℂ) (x : Ph K) (z : ℂ) :=
  rem K z + Complex.exp (Complex.I * theta G z) * F K x z +
    Complex.exp (-Complex.I * theta G z) * star (F K x (star z))

lemma A_ana (K : ℕ) (hg : Reg G) (x : Ph K) {z : ℂ} (hz : z ∈ strip) :
    AnalyticAt ℂ (A K G x) z := by
  have h : Differentiable ℂ (fun u : ℂ => star (F K x (star u))) := by
    intro u
    have e := ((F_diff K x) (conj u)).conj_conj
    rw [Complex.conj_conj] at e
    exact e
  have e := theta_ana hg hz
  exact (((analyticAt_const.mul e).cexp).mul ((F_diff K x).analyticAt z)).add
    (((analyticAt_const.mul e).cexp).mul (h.analyticAt z))

lemma Yeq (K : ℕ) (G : ℂ → ℂ) (x : Ph K) : Y K G x = rem K + A K G x := by
  funext z; simp [Y,A,add_assoc]

lemma pullSnd {K : ℕ} {f : ℂ → ℂ} {z : ℂ} (x : Ph K) (hf : ContinuousAt f z) :
    ContinuousAt (fun q : Ph K × ℂ => f q.2) (x,z) :=
  hf.comp (f := Prod.snd) (x := (x,z)) continuousAt_snd

lemma AcontAux {T : Type} [TopologicalSpace T] {f g t : T → ℂ} {a : T}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (ht : ContinuousAt t a) :
    ContinuousAt (fun q => Complex.exp (Complex.I * t q) * f q +
      Complex.exp (-Complex.I * t q) * star (g q)) a := by
  fun_prop

lemma Acont (K : ℕ) (hg : Reg G) (x : Ph K) {z : ℂ} (hz : z ∈ strip) :
    ContinuousAt (fun q : Ph K × ℂ => A K G q.1 q.2) (x,z) := by
  have hf' : Continuous (fun q : Ph K × ℂ => F K q.1 (star q.2)) :=
    (F_cont K).comp (f := fun q : Ph K × ℂ => (q.1,star q.2)) (by fun_prop)
  exact AcontAux (F_cont K).continuousAt hf'.continuousAt (pullSnd x (theta_ana hg hz).continuousAt)

lemma Ycont (K : ℕ) (hg : Reg G) (x : Ph K) {z : ℂ} (hz : z ∈ strip)
    (hr : AnalyticAt ℂ (rem K) z) :
    ContinuousAt (fun q : Ph K × ℂ => Y K G q.1 q.2) (x,z) := by
  simp_rw [Yeq]
  exact (pullSnd x hr.continuousAt).add (Acont K hg x hz)

def Z (K : ℕ) (G : ℂ → ℂ) (x : Ph K) (z : ℂ) :=
  den (p K z) * ((-1:ℂ)^(K-1)*num (p K z) + den (p K z)*y z^(1/4:ℂ)*A K G x z)

lemma Zana (K : ℕ) (hg : Reg G) (x : Ph K) : AnalyticOnNhd ℂ (Z K G x) domain := by
  intro z hz
  have h := p_ana K hz.1
  have d := (denAna _).comp h
  have n := (numAna _).comp h
  have b := (y_ana z).cpow (g := fun _ => (1/4:ℂ)) analyticAt_const (y_slit hz.1)
  exact d.mul ((analyticAt_const.mul n).add ((d.mul b).mul (A_ana K hg x hz.2)))

lemma Zzero (K : ℕ) (G : ℂ → ℂ) (x : Ph K) {z : ℂ} (hz : 0 < z.re)
    (he : Y K G x z = 0) : Z K G x z = 0 := by
  by_cases hd : den (p K z) = 0
  · simp [Z,hd]
  have hd' : ¬ (p K z = 1/4 ∨ p K z = 3/4) := fun e => hd (denData e).1
  have hne : y z ≠ 0 := by
    have h : 0 < (y z).re := by rw [y_re]; positivity
    intro e; simp [e] at h
  have hm : y z^(1/4:ℂ) * y z^(-1/4:ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hne,show (1/4:ℂ)+ -1/4 = 0 by ring, Complex.cpow_zero]
  rw [Yeq,Pi.add_apply,rem,pref,rat,ite_eq_right hd'] at he
  unfold Z
  have ee := congrArg (fun a => den (p K z)*y z^(1/4:ℂ)*a) he
  simp only [mul_zero,mul_add] at ee
  rw [show den (p K z) * y z^(1/4:ℂ) * ((-1:ℂ)^(K-1) * y z^(-1/4:ℂ) * (num (p K z)/den (p K z))) =
      (-1:ℂ)^(K-1) * num (p K z) * (y z^(1/4:ℂ)*y z^(-1/4:ℂ)) by field_simp,hm,mul_one] at ee
  rw [ee,mul_zero]

lemma den0 (K : ℕ) : den (-(K:ℂ)) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := cosRoot h
  have h' : -4*(K:ℂ) = 2*m+1 := by linear_combination 4*hm
  have : -4*(K:ℤ) = 2*m+1 := by exact_mod_cast h'
  omega

lemma num0 (K : ℕ) : num (-(K:ℂ)) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := cosRoot (p := (-(K:ℂ))^2- -K-1/16) h
  have h' : 16*((K:ℂ)^2+K)-1 = 4*(2*m+1) := by linear_combination 16*hm
  have h'' : 16*((K:ℤ)^2+K)-1 = 4*(2*m+1) := by exact_mod_cast h'
  omega

lemma Z0 (K : ℕ) (G : ℂ → ℂ) (x : Ph K) : Z K G x 0 ≠ 0 := by
  have he : p K 0 = -(K:ℂ) := by simp [p,y]
  rw [Z,he,show y 0 = 0 by simp [y],Complex.zero_cpow (by norm_num : (1/4:ℂ) ≠ 0),
    mul_zero,zero_mul,add_zero]
  exact mul_ne_zero (den0 K) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (num0 K))

lemma Zcont0 (K : ℕ) (hg : Reg G) (x : Ph K) : ContinuousAt (Z K G x) 0 := by
  have h : ∀ w : ℂ, 0 < w.re → ContinuousAt (fun u => y u^w) 0 := by
    intro w hw
    exact (Complex.continuousAt_cpow_const_of_re_pos (z := y 0)
      (Or.inl (by simp [y])) hw).comp (f := y) (x := 0) (y_ana 0).continuousAt
  have hp : ContinuousAt (p K) 0 := (h (1/2) (by norm_num)).sub continuousAt_const
  have hn := (numAna (p K 0)).continuousAt.comp (f := p K) (x := 0) hp
  have hd := (denAna (p K 0)).continuousAt.comp (f := p K) (x := 0) hp
  have ha := (A_ana K hg x (z := 0) (by norm_num [strip])).continuousAt
  exact hd.mul ((continuousAt_const.mul hn).add ((hd.mul (h (1/4) (by norm_num))).mul ha))

lemma Ynonzero (K : ℕ) (hg : Reg G) (x : Ph K) {z : ℂ} (hz : z ∈ domain) :
    ¬ ∀ᶠ w in 𝓝 z, Y K G x w = 0 := by
  intro he
  have heq : Z K G x =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [he,Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz.1)] with w hw hw'
    exact Zzero K G x hw' hw
  have eq := (Zana K hg x).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const doma_connect hz heq
  have h0 : ∀ᶠ u : ℝ in 𝓝[>] 0, Z K G x (u:ℂ) ≠ 0 := by
    have h' : ContinuousAt (fun u : ℝ => Z K G x (u:ℂ)) 0 := by
      have hx : ContinuousAt (Z K G x) ((0:ℝ):ℂ) := by simpa using Zcont0 K hg x
      exact hx.comp (f := Complex.ofReal) (x := 0) Complex.continuous_ofReal.continuousAt
    exact (h'.eventually_ne (by simpa using Z0 K G x)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hne⟩ := (eventually_mem_nhdsWithin.and h0).exists
  exact hne (eq (show (u:ℂ) ∈ domain from ⟨hu,by norm_num [strip]⟩))

section Count

lemma toOrder {f : ℂ → ℂ} {S : Set ℂ} (h : AnalyticOnNhd ℂ f S) {z : ℂ} (hz : z ∈ S) :
    MeromorphicOn.divisor f S z = (analyticOrderNatAt f z : ℤ) := by
  rw [h.meromorphicOn.divisor_apply hz, (h z hz).meromorphicOrderAt_eq]
  unfold analyticOrderNatAt
  cases e : analyticOrderAt f z
  · simp
  · simp

lemma jbound {f : ℂ → ℂ} {c : ℂ} {r R M a : ℝ} (hr : 0 < r) (hd : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (ha : 0 < a) (he : a ≤ ‖f c‖)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) ≤ Real.log (M/a) / Real.log (R/r) := by
  let D := MeromorphicOn.divisor f (closedBall c r)
  have hD := D.finiteSupport (isCompact_closedBall _ _)
  have hfr := hf.mono (closedBall_subset_closedBall hd.le)
  have hh := AnalyticOnNhd.sum_divisor_le (f := f) (c := c) (r := r) (R := R)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr,abs_of_pos (hr.trans hd)]) hM
    (by rwa [abs_of_pos (hr.trans hd)]) (norm_pos_iff.mp (ha.trans_le he))
    (by rwa [abs_of_pos (hr.trans hd)])
  rw [abs_of_pos hr] at hh
  have hle : ∑ z ∈ s, (analyticOrderNatAt f z:ℤ) ≤ ∑ᶠ z, D z := by
    classical
    let u := s ∪ hD.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := u) (by simp [u])]
    have eq : (∑ z ∈ s, (analyticOrderNatAt f z:ℤ)) = ∑ z ∈ s, D z :=
      Finset.sum_congr rfl fun z hz => (toOrder hfr (hs _ hz)).symm
    rw [eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro z _ _
    by_cases hz : z ∈ closedBall c r
    · change 0 ≤ MeromorphicOn.divisor f (closedBall c r) z
      rw [toOrder hfr hz]; positivity
    · rw [D.apply_eq_zero_of_notMem hz]
  have hl : (∑ z ∈ s, (analyticOrderNatAt f z:ℝ)) ≤ ((∑ᶠ z, D z : ℤ):ℝ) := by exact_mod_cast hle
  refine hl.trans (hh.trans ?_)
  apply div_le_div_of_nonneg_right _ (Real.log_pos ((one_lt_div hr).mpr hd)).le
  apply Real.log_le_log (div_pos (by linarith) (ha.trans_le he))
  exact div_le_div_of_nonneg_left (by linarith) ha he

variable {X : Type} {F₀ : X → ℂ → ℂ}

def pack (F₀ : X → ℂ → ℂ) (U : Set (X × ℂ)) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ s : Finset ℂ, (∀ z ∈ s, (x,z) ∈ U) →
    ∑ z ∈ s, (analyticOrderNatAt (F₀ x) z : ℝ) ≤ C

lemma pack_mono {U W : Set (X × ℂ)} (h : U ⊆ W) (p : pack F₀ W) : pack F₀ U := by
  obtain ⟨C,hC,hp⟩ := p
  exact ⟨C,hC,fun x s hs => hp x s fun z hz => h (hs z hz)⟩

lemma pack_union {U W : Set (X × ℂ)} (h : pack F₀ U) (p : pack F₀ W) : pack F₀ (U ∪ W) := by
  classical
  obtain ⟨C,hC,hp⟩ := p
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨D+C,add_nonneg hD hC,?_⟩
  intro x s hs
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z => (x,z) ∈ U)]
  exact add_le_add (hd x _ fun _ hz => (Finset.mem_filter.mp hz).2) (hp x _ fun z hz =>
    (hs z (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2)

lemma pack_compact [TopologicalSpace X] {U : Set X} {B : Set ℂ} (hu : IsCompact U) (hb : IsCompact B)
    (h : ∀ z ∈ B, ∀ᶠ w in 𝓝 z, ∀ x : X, AnalyticAt ℂ (F₀ x) w ∧
      ContinuousAt (fun q : X × ℂ => F₀ q.1 q.2) (x,w))
    (hn : ∀ x ∈ U, ∀ z ∈ B, ¬ ∀ᶠ w in 𝓝 z, F₀ x w = 0) :
    pack F₀ (U ×ˢ B) := by
  apply (hu.prod hb).induction_on (p := pack F₀)
  · refine ⟨0,le_rfl,?_⟩
    intro x s hs
    have e : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => hs z hz
    simp [e]
  · exact fun _ _ a b => pack_mono a b
  · exact fun _ _ a b => pack_union a b
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (h z hz)
  obtain ⟨c,hc,he⟩ := ((show ∃ᶠ w in 𝓝 z, F₀ x w ≠ 0 by
    exact fun h0 => hn x hx z hz (h0.mono fun _ hh => not_not.mp hh)).and_eventually
      (show ∀ᶠ w in 𝓝 z, dist w z < d/4 from ball_mem_nhds _ (by positivity))).exists
  let r := d/3
  let R := d/2
  have hr : 0 < r := by unfold r; positivity
  have hR : r < R := by unfold R r; linarith
  have hw : ∀ w ∈ closedBall c R, ∀ x : X, AnalyticAt ℂ (F₀ x) w ∧
      ContinuousAt (fun q : X × ℂ => F₀ q.1 q.2) (x,w) := by
    intro w h'
    apply hd'
    rw [mem_closedBall] at h'
    rw [mem_ball]
    unfold R at h'
    linarith [dist_triangle w c z]
  have hct : ContinuousOn (fun q : X × ℂ => F₀ q.1 q.2) (U ×ˢ closedBall c R) :=
    fun q hq => (hw _ hq.2 q.1).2.continuousWithinAt
  obtain ⟨M,hM⟩ := (hu.prod (isCompact_closedBall c R)).exists_bound_of_continuousOn hct
  let a := ‖F₀ x c‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hc)
  have hcc := (hw c (mem_closedBall_self (hr.trans hR).le) x).2
  have hp : ContinuousAt (fun q : X × ℂ => ‖F₀ q.1 c‖) (x,z) :=
    hcc.norm.comp (f := fun q : X × ℂ => (q.1,c)) (x := (x,z)) (by fun_prop)
  let T := {q : X × ℂ | q.1 ∈ U ∧ a ≤ ‖F₀ q.1 c‖ ∧ q.2 ∈ closedBall c r}
  refine ⟨T,?_,?_⟩
  · have hrz : z ∈ ball c r := by rw [mem_ball,dist_comm]; unfold r; linarith
    have h' : ∀ᶠ q : X × ℂ in 𝓝 (x,z), a < ‖F₀ q.1 c‖ :=
      hp.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hc)))
    filter_upwards [self_mem_nhdsWithin, h'.filter_mono nhdsWithin_le_nhds,
      (continuousAt_snd.eventually (isOpen_ball.eventually_mem hrz)).filter_mono nhdsWithin_le_nhds]
      with q hq he' he''
    exact ⟨hq.1,he'.le,ball_subset_closedBall he''⟩
  let C := Real.log (max M 1/a)/Real.log (R/r)
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro y s hs
  rcases s.eq_empty_or_nonempty with e|⟨w,hw'⟩
  · simp [e]
  obtain ⟨hy,hlo,_⟩ := hs w hw'
  apply le_trans _ (le_max_right _ _)
  exact jbound hr hR (le_max_right _ _) (fun z hz => (hw z hz y).1)
    ha hlo (fun z hz => (hM (y,z) ⟨hy,sphere_subset_closedBall hz⟩).trans (le_max_left _ _))
    s (fun z hz => (hs z hz).2.2)

end Count

def box (t L : ℝ) := {z : ℂ | t ≤ z.re ∧ z.re ≤ t+span t ∧ |z.im| ≤ 1/L}

lemma box_compact (t L : ℝ) (ht : 0 < t) : IsCompact (box t L) := by
  have hc : IsClosed (box t L) :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  apply (isCompact_closedBall (0:ℂ) (t+span t+1/L)).of_isClosed_subset hc
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_pos (ht.trans_le hz.1)]
  exact add_le_add hz.2.1 hz.2.2

lemma inbox {t L : ℝ} (ht : 0 < t) (hl : 4 ≤ L) {z : ℂ} (hz : z ∈ box t L) :
    z ∈ domain := by
  refine ⟨ht.trans_le hz.1,hz.2.2.trans_lt ?_⟩
  change 1 / L < (1:ℝ) / 2
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

def cube (K : ℕ) := Set.Icc (0:Ph K) 1
lemma packY {K : ℕ} {t L : ℝ} (ht : 0 < t) (hw : window K t) (hg : Reg G) (hl : 4 ≤ L) :
    pack (Y K G) (cube K ×ˢ box t L) := by
  apply pack_compact isCompact_Icc (box_compact _ _ ht)
  · intro z hz
    have hd := inbox ht hl hz
    have hr := rem_ana K hd.1 (rect_root hw ⟨hz.1,hz.2.1⟩)
    have ho : IsOpen strip := isOpen_lt Complex.continuous_im.abs continuous_const
    filter_upwards [hr.eventually_analyticAt,ho.eventually_mem hd.2] with w he he'
    intro x
    exact ⟨by rw [Yeq]; exact he.add (A_ana K hg x he'),Ycont K hg x he' he⟩
  · exact fun x _ z hz => Ynonzero K hg x (inbox ht hl hz)

def W (t L : ℝ) (w : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (j : ℕ) :=
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+span t ∧ |z.im| ≤ 1/L then (analyticOrderNatAt f z:ℂ)*w j z else 0

lemma box_bound {K : ℕ} {t L : ℝ} (hp : pack (Y K G) (cube K ×ˢ box t L))
    (w : ℕ → ℂ → ℂ) (hw : ∀ j z, z ∈ box t L → ‖w j z‖ ≤ Real.cosh 1)
    (J : Finset ℕ) :
    ∃ M : ℝ, ∀ x ∈ cube K, (∑ j ∈ J, ‖W t L w (Y K G x) j‖^2) ≤ M := by
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨∑ _j ∈ J, (C*Real.cosh 1)^2,?_⟩
  intro x hx
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  let v := fun z : ℂ => if t ≤ z.re ∧ z.re ≤ t+span t ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt (Y K G x) z:ℂ)*w j z else 0
  change ‖∑ᶠ z, v z‖ ≤ _
  by_cases hs : (Function.support v).Finite
  · let s := hs.toFinset
    have hz : ∀ z ∈ s, z ∈ box t L := by
      intro z hzs
      have hn : v z ≠ 0 := hs.mem_toFinset.mp hzs
      by_contra he
      exact hn (ite_eq_right he)
    rw [finsum_eq_sum_of_support_subset _ (s := s) (by simp [s])]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (h x s fun z h' => ⟨hx,hz _ h'⟩) (Real.cosh_pos _).le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z h'
    have hm : v z = (analyticOrderNatAt (Y K G x) z:ℂ)*w j z := ite_eq_left (hz _ h')
    rw [hm,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hw j z (hz z h')) (by positivity)
  · rw [finsum_of_infinite_support hs,norm_zero]
    exact mul_nonneg hC (Real.cosh_pos _).le

def bump (x : ℝ) := if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
lemma bump_le (x : ℝ) : ‖bump x‖ ≤ 1 := by
  unfold bump
  split
  · rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  · simp

lemma weight_bound {t L : ℝ} (hl : 4 ≤ L) (a : ℝ) (c : ℕ → ℝ) (j : ℕ) (z : ℂ)
    (hz : z ∈ box t L) :
    ‖((bump ((z.re-c j)/a) * (Real.cosh (L*z.im) * bump (max 0 (2*|L*z.im|-1))) : ℝ):ℂ) *
       Complex.exp (Complex.I * ((L*z.re:ℝ):ℂ))‖ ≤ Real.cosh 1 := by
  have hu : |L*z.im| ≤ 1 := by
    rw [abs_mul,abs_of_pos (show 0 < L by linarith),mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < L)).mp hz.2.2
  rw [norm_mul,mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    norm_mul,norm_mul,Real.norm_eq_abs (Real.cosh _),abs_of_pos (Real.cosh_pos _)]
  have he : Real.cosh (L*z.im) ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.mpr (by rwa [abs_one])
  exact (mul_le_mul (bump_le _) (mul_le_mul he (bump_le _) (norm_nonneg _) (Real.cosh_pos _).le)
    (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)) zero_le_one).trans (by simp)

end Spin
end

open MeasureTheory Filter UnitAddTorus Finset
open scoped ComplexConjugate Topology
noncomputable section
namespace Dyadic
local instance dyCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance dyHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance dyProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : ℕ}
abbrev Rn (d : ℕ) := Fin d → ℝ
abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)
abbrev Ix (d : ℕ) := Fin d → ℤ
def B (d : ℕ) := Set.Icc (0 : Rn d) 1
def πT (x : Rn d) : Tor d := fun i => (x i : UnitAddCircle)
def rep (t : Tor d) : Rn d := (measurableEquivPiIoc (0 : Rn d) t).val
def τ (p : Fin d) (a : ℝ) (x : Rn d) := Function.update x p (x p + a)
def per (f : Rn d → ℝ) := ∀ x i, f (τ i 1 x) = f x
def liftF (f : Rn d → ℝ) (t : Tor d) : ℂ := f (rep t)


lemma rep_mp : MeasurePreserving (rep (d := d)) volume (volume.restrict (B d)) := by
  have hev := measurePreserving_equivPiIoc (0 : Rn d)
  have hmeas : MeasurableSet {x : Rn d | ∀ i, x i ∈ Set.Ioc ((0 : Rn d) i) ((0 : Rn d) i + 1)} :=
    MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
  have h := (measurePreserving_subtype_coe hmeas).comp hev
  have heq : {x : Rn d | ∀ i, x i ∈ Set.Ioc ((0 : Rn d) i) ((0 : Rn d) i + 1)} =
      Set.univ.pi (fun i => Set.Ioc ((0 : Rn d) i) ((1 : Rn d) i)) := by
    ext x
    simp [Set.mem_pi]
  have hm := Measure.restrict_congr_set
    (μ := (volume : Measure (Rn d))) (s := Set.univ.pi
      (fun i => Set.Ioc ((0 : Rn d) i) ((1 : Rn d) i))) (t := B d)
    (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Rn d)) (g := (1 : Rn d)))
  rw [← hm, ← heq]
  exact h

lemma rep_embed : MeasurableEmbedding (rep (d := d)) := by
  have hmeas : MeasurableSet {x : Rn d | ∀ i, x i ∈ Set.Ioc ((0 : Rn d) i) ((0 : Rn d) i + 1)} :=
    MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
  exact (MeasurableEmbedding.subtype_coe hmeas).comp
    (measurableEquivPiIoc (0 : Rn d)).measurableEmbedding

lemma rep_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Rn d → E) :
    (∫ t : Tor d, g (rep t)) = ∫ x in B d, g x :=
  rep_mp.integral_comp rep_embed g

lemma rep_eq (t : Tor d) : πT (rep t) = t := by
  exact (measurableEquivPiIoc (0 : Rn d)).symm_apply_apply t


def D (p : Fin d) (f : Rn d → ℝ) (x : Rn d) : ℝ :=
  deriv (fun u => f (Function.update x p u)) (x p)


lemma per_D {f : Rn d → ℝ} (hf : per f) (p : Fin d) : per (D p f) := by
  intro x i
  by_cases e : i = p
  · subst i
    let g := fun t : ℝ => f (Function.update x p t)
    have e : (fun t => g (t+1)) = g := by
      funext t
      simpa only [g,τ,Function.update_self,Function.update_idem] using hf (Function.update x p t) p
    simp only [D,τ,Function.update_self,Function.update_idem]
    change deriv g (x p+1) = deriv g (x p)
    rw [← deriv_comp_add_const,e]
  · have h (t : ℝ) : f (Function.update (τ i 1 x) p t) = f (Function.update x p t) := by
      unfold τ
      rw [Function.update_comm e]
      simpa only [τ,Function.update_of_ne e] using hf (Function.update x p t) i
    unfold D
    simp_rw [h]
    rw [τ,Function.update_of_ne (Ne.symm e)]

lemma lift_mem {f : Rn d → ℝ} (hf : MemLp f 2 (volume.restrict (B d))) :
    MemLp (liftF f) 2 volume :=
  (hf.ofReal (K := ℂ)).comp_measurePreserving rep_mp

def eT (p : Fin d) (a : ℝ) : Tor d := Pi.single p (a : UnitAddCircle)

lemma lift_shift {f : Rn d → ℝ} (hf : per f) (t : Tor d) (p : Fin d) (a : ℝ) :
    liftF f (t + eT p a) = (f (τ p a (rep t)) : ℂ) := by
  let g := fun u : ℝ => f (Function.update (rep t) p u)
  have hg : Function.Periodic g 1 := by
    intro u
    simpa only [g, τ, Function.update_self, Function.update_idem] using
      hf (Function.update (rep t) p u) p
  have h1 : rep (t + eT p a) = Function.update (rep t) p (rep (t + eT p a) p) := by
    funext i
    by_cases hi : i = p
    · subst i; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
      change (AddCircle.equivIoc 1 0 ((t + eT p a) i)).val =
        (AddCircle.equivIoc 1 0 (t i)).val
      simp [eT, hi]
  have h2 : (rep (t + eT p a) p : UnitAddCircle) = ((rep t p + a : ℝ) : UnitAddCircle) := by
    have h3 : (rep t p : UnitAddCircle) = t p := congrFun (rep_eq t) p
    have h4 : (rep (t + eT p a) p : UnitAddCircle) = (t+eT p a) p :=
      congrFun (rep_eq _) p
    rw [h4, QuotientAddGroup.mk_add, h3]
    simp [eT]
  have h3 := congrArg (hg.lift) h2
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe] at h3
  unfold liftF
  rw [h1]
  exact congrArg Complex.ofReal h3

def ω (p : Fin d) (n : Ix d) : ℝ := 2 * Real.pi * (n p : ℝ)
def phase (b x : ℝ) : ℂ := Complex.exp ((b*x:ℝ) * Complex.I)
def h (r : ℕ) : ℝ := 1 / (2:ℝ)^r
def mlt (b : ℝ) (r : ℕ) : ℂ := (phase b (h (r+1)) - 1)^2

lemma phase_add (b x y : ℝ) : phase b (x+y) = phase b x * phase b y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_zero (b : ℝ) : phase b 0 = 1 := by simp [phase]
lemma phase_unit (b t : ℝ) : ‖phase b t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
lemma phase_one (p : Fin d) (n : Ix d) : phase (ω p n) 1 = 1 := by
  unfold phase ω
  convert Complex.exp_int_mul_two_pi_mul_I (n p) using 2
  push_cast
  ring
lemma phase_diff (b : ℝ) : HasDerivAt (phase b) ((b:ℂ) * Complex.I) 0 := by
  have hc := (((hasDerivAt_id' (0:ℝ)).const_mul b).ofReal_comp.mul_const Complex.I).cexp
  unfold phase
  simpa [Function.comp_def] using hc
lemma step_id (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(z-1)^2‖^2 = 4*‖z-1‖^2 - ‖z*z-1‖^2 := by
  have ha : ‖z+1‖^2 + ‖z-1‖^2 = 4 := by
    have h0 := Complex.normSq_eq_norm_sq z
    rw [hz] at h0
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, Complex.sub_re, Complex.sub_im] at *
    nlinarith
  rw [show z*z-1 = (z+1)*(z-1) by ring, norm_mul, norm_pow, mul_pow]
  nlinarith [congrArg (fun t : ℝ => t * ‖z - 1‖^2) ha]

lemma scalar (p : Fin d) (n : Ix d) :
    HasSum (fun r => (4:ℝ)^r * ‖mlt (ω p n) r‖^2) (ω p n ^ 2) := by
  let b := ω p n
  have H (r : ℕ) : (∑ j ∈ range r, (4:ℝ)^j * ‖mlt b j‖^2) =
      (4:ℝ)^r * ‖phase b (h r) - 1‖^2 := by
    induction r with
    | zero => simp [b, h, phase_one]
    | succ r ih =>
      have he : phase b (h r) = phase b (h (r+1)) * phase b (h (r+1)) := by
        rw [← phase_add]
        congr 1
        unfold h
        rw [pow_succ]
        field_simp
        ring
      rw [sum_range_succ, ih, he, pow_succ]
      unfold mlt
      rw [step_id _ (phase_unit _ _)]
      ring
  have ht : Tendsto h atTop (𝓝[≠] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · unfold h
      simpa [one_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1))
    · exact Eventually.of_forall fun i => show h i ≠ 0 by unfold h; positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg (by intro i; positivity)]
  change Tendsto (fun r => ∑ j ∈ range r, (4:ℝ)^j * ‖mlt b j‖^2) atTop (𝓝 (b^2))
  simp_rw [H]
  have hi := (((phase_diff b).tendsto_slope_zero.comp ht).norm.pow 2)
  have hk : ‖(b:ℂ) * Complex.I‖^2 = b^2 := by simp
  rw [hk] at hi
  apply hi.congr'
  filter_upwards with r
  simp only [Function.comp_apply, zero_add, phase_zero, norm_smul, h, one_div, inv_inv,
    norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_pow]
  rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
  norm_num

def angle (n : Ix d) (x : Rn d) : ℝ := ∑ i, ω i n * x i
lemma angle_update (n : Ix d) (p : Fin d) (x : Rn d) (a : ℝ) :
    angle n (Function.update x p a) = angle n x + ω p n * (a - x p) := by
  unfold angle
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ (fun i => ω i n * x i) (mem_univ p)]
  have hh : (∑ i ∈ univ.erase p, ω i n * Function.update x p a i) =
      ∑ i ∈ univ.erase p, ω i n * x i := by
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hh, Function.update_self]
  ring

lemma angle_shift (n : Ix d) (p : Fin d) (x : Rn d) (a : ℝ) :
    angle n (τ p a x) = angle n x + ω p n * a := by
  rw [τ, angle_update]
  ring

lemma unit_shift (n : Ix d) (p : Fin d) (x : Rn d) :
    angle n (τ p 1 x) = angle n x + (n p : ℝ) * (2 * Real.pi) := by
  rw [angle_shift, ω]
  ring

lemma char_eq (n : Ix d) (x : Rn d) : mFourier n (πT x) =
    Complex.exp ((angle n x : ℂ) * Complex.I) := by
  unfold angle
  rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp only [mFourier, ContinuousMap.coe_mk]
  apply prod_congr rfl
  intro i _
  rw [show (πT x) i = (x i : UnitAddCircle) by rfl, fourier_coe_apply]
  unfold ω
  push_cast
  congr 1
  ring

lemma char_translate (n : Ix d) (t : Tor d) (p : Fin d) (a : ℝ) :
    mFourier n (t + eT p a) = mFourier n t * phase (ω p n) a := by
  have heq : πT (τ p a (rep t)) = t + eT p a := by
    funext i
    have h0 : (rep t i : UnitAddCircle) = t i := congrFun (rep_eq t) i
    by_cases hi : i = p
    · subst i
      simp only [πT, τ, Function.update_self, QuotientAddGroup.mk_add,
        h0, Pi.add_apply, eT, Pi.single_eq_same]
    · simp [πT, τ, hi, eT, h0]
  rw [← heq, char_eq, angle_shift, Complex.ofReal_add,
    show ((angle n (rep t) : ℂ) + (↑(ω p n * a) : ℂ)) * Complex.I =
      ↑(angle n (rep t)) * Complex.I + ↑(ω p n * a)*Complex.I by ring, Complex.exp_add]
  have hh := char_eq n (rep t)
  rw [rep_eq] at hh
  rw [hh]
  rfl

lemma fourier_translate (F : Tor d → ℂ) (n : Ix d) (p : Fin d) (a : ℝ) :
    mFourierCoeff (fun t => F (t + eT p a)) n =
      phase (ω p n) a * mFourierCoeff F n := by
  change (∫ t, mFourier (-n) t * F (t + eT p a)) =
    phase (ω p n) a * (∫ t, mFourier (-n) t * F t)
  rw [← integral_add_right_eq_self (fun t => mFourier (-n) t * F t) (eT p a),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [char_translate]
  have eh : phase (ω p n) a * phase (ω p (-n)) a = 1 := by
    unfold phase ω
    rw [← Complex.exp_add]
    apply (congrArg Complex.exp _).trans Complex.exp_zero
    simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  linear_combination -mFourier (-n) t * F (t + eT p a) * eh

lemma angle_deriv (n : Ix d) (p : Fin d) (x : Rn d) :
    HasDerivAt (fun z => angle n (Function.update x p z)) (ω p n) (x p) := by
  simp_rw [angle_update]
  simpa using (((hasDerivAt_id' (x p)).sub_const (x p)).const_mul (ω p n)).const_add (angle n x)

lemma angle_smooth (n : Ix d) : ContDiff ℝ 1 (angle n) := by unfold angle; fun_prop

def Weak (p : Fin d) (f u : Rn d → ℝ) : Prop :=
  per f ∧ MemLp f 2 (volume.restrict (B d)) ∧ MemLp u 2 (volume.restrict (B d)) ∧
  ∀ test : Rn d → ℝ, ContDiff ℝ 1 test → per test →
    (∫ x in B d, f x * D p test x) = -(∫ x in B d, u x * test x)

lemma coeff_parts (n : Ix d) {f : Rn d → ℝ} (hf : MemLp f 2 (volume.restrict (B d))) :
    (mFourierCoeff (liftF f) n).re = (∫ x in B d, f x * Real.cos (angle (-n) x)) ∧
    (mFourierCoeff (liftF f) n).im = (∫ x in B d, f x * Real.sin (angle (-n) x)) := by
  let J := fun x : Rn d => Complex.exp ((angle (-n) x : ℂ) * Complex.I) * (f x : ℂ)
  have hbox : IsCompact (B d) := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (B d)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbox.measure_lt_top⟩
  have hJ : IntegrableOn J (B d) := by
    have h0 := (hf.ofReal (K := ℂ)).integrable (by norm_num)
    have hh : Continuous (fun x => Complex.exp ((angle (-n) x : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.comp (angle_smooth (-n)).continuous).mul continuous_const).cexp
    exact IntegrableOn.continuousOn_mul hh.continuousOn h0 hbox
  have he : mFourierCoeff (liftF f) n = ∫ x in B d, J x := by
    rw [← rep_int]
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards with t
    change mFourier (-n) t * (f (rep t) : ℂ) = _
    unfold J
    rw [← char_eq, rep_eq]
  rw [he]
  constructor
  · change RCLike.re (∫ x in B d, J x) = _
    rw [← integral_re hJ]
    apply integral_congr_ae
    filter_upwards with x
    change (J x).re = _
    simp [J, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    ring
  · change RCLike.im (∫ x in B d, J x) = _
    rw [← integral_im hJ]
    apply integral_congr_ae
    filter_upwards with x
    change (J x).im = _
    simp [J, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    ring

lemma weak_coeff {p : Fin d} {f u : Rn d → ℝ} (hf : Weak p f u) (n : Ix d) :
    mFourierCoeff (liftF u) n =
      -((ω p (-n):ℝ) : ℂ) * Complex.I * mFourierCoeff (liftF f) n := by
  let k := -n
  have hcos : per (fun x => Real.cos (angle k x)) := by
    intro x j
    dsimp only
    rw [unit_shift]
    exact Real.cos_add_int_mul_two_pi _ _
  have hsin : per (fun x => Real.sin (angle k x)) := by
    intro x j
    dsimp only
    rw [unit_shift]
    exact Real.sin_add_int_mul_two_pi _ _
  have a := hf.2.2.2 _ (angle_smooth k).cos hcos
  have b := hf.2.2.2 _ (angle_smooth k).sin hsin
  have h1 (x : Rn d) : f x * D p (fun y => Real.cos (angle k y)) x =
      -(ω p k) * (f x * Real.sin (angle k x)) := by
    rw [D, (angle_deriv k p x).cos.deriv, Function.update_eq_self]
    ring
  have h2 (x : Rn d) : f x * D p (fun y => Real.sin (angle k y)) x =
      (ω p k) * (f x * Real.cos (angle k x)) := by
    rw [D, (angle_deriv k p x).sin.deriv, Function.update_eq_self]
    ring
  simp_rw [h1] at a
  simp_rw [h2] at b
  rw [integral_const_mul] at a b
  obtain ⟨afr,afi⟩ := coeff_parts n hf.2.1
  obtain ⟨aur,aui⟩ := coeff_parts n hf.2.2.1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, aur, afr, afi]
    dsimp [k] at a
    linarith
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, aui, afr, afi]
    dsimp [k] at b
    linarith
def shift (F : Tor d → ℂ) (p : Fin d) (a : ℝ) (t : Tor d) := F (t+eT p a)
lemma shift_mem {F : Tor d → ℂ} (hF : MemLp F 2 volume) (p : Fin d) (a : ℝ) :
    MemLp (shift F p a) 2 volume := hF.comp_measurePreserving (measurePreserving_add_right volume _)

lemma char_int {F : Tor d → ℂ} (hF : MemLp F 2 volume) (n : Ix d) :
    Integrable (fun t => mFourier (-n) t * F t) volume := by
  have hm : MemLp (fun t => mFourier (-n) t) 2 volume :=
    ContinuousMap.memLp volume ℂ _
  exact hm.integrable_mul hF

lemma parseval {F G : Tor d → ℂ} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    HasSum (fun n : Ix d => conj (mFourierCoeff F n) * mFourierCoeff G n)
      (∫ t, conj (F t) * G t) := by
  have aux {U : Tor d → ℂ} (hu : MemLp U 2 volume) (n : Ix d) :
      mFourierCoeff (hu.toLp U) n = mFourierCoeff U n := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with t ht
    rw [ht]
  have hp := hasSum_prod_mFourierCoeff (hF.toLp F) (hG.toLp G)
  have he : (∫ t, conj (hF.toLp F t) * hG.toLp G t) = (∫ t, conj (F t) * G t) := by
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with t ht hs
    rw [ht, hs]
  rw [he] at hp
  exact hp.congr_fun fun n => by rw [aux hF, aux hG]

lemma realprod (f g : Rn d → ℝ) :
    (∫ t, conj (liftF f t) * liftF g t) = Complex.ofReal (∫ x in B d, f x * g x) := by
  rw [← integral_complex_ofReal, ← rep_int]
  simp [liftF]


def freq (p : Fin d) (n : Ix d) : ℂ := (ω p n:ℂ)*Complex.I
def symb (b a : ℝ) : ℂ := ((a⁻¹:ℝ):ℂ)*(phase b a - 1)
def Q (p : Fin d) (f : Tor d → ℝ) (a : ℝ) (t : Tor d) :=
  a⁻¹*(f (t+eT p a) - f t)
def ft (f : Tor d → ℝ) (n : Ix d) : ℂ := mFourierCoeff (fun t => (f t:ℂ)) n
def TL (f : Tor d → ℝ) := MemLp f 2 volume
def grad (p : Fin d) (f g : Tor d → ℝ) := ∀ n, ft g n = freq p n * ft f n

lemma Q_lp {f : Tor d → ℝ} (hf : TL f) (p : Fin d) (a : ℝ) : TL (Q p f a) :=
  (((show MemLp f 2 volume from hf).comp_measurePreserving
    (measurePreserving_add_right volume (eT p a))).sub hf).const_mul _

lemma ft_Q {f : Tor d → ℝ} (hf : TL f) (p : Fin d) (a : ℝ) (n : Ix d) :
    ft (Q p f a) n = symb (ω p n) a * ft f n := by
  let F := fun t => (f t:ℂ)
  have hF : MemLp F 2 volume := (show MemLp f 2 volume from hf).ofReal
  have e : ft (Q p f a) n =
      (↑(a⁻¹):ℂ)*(mFourierCoeff (shift F p a) n - mFourierCoeff F n) := by
    unfold ft mFourierCoeff
    simp only [smul_eq_mul]
    rw [← integral_sub (char_int (shift_mem hF p a) n) (char_int hF n),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Q,shift,F,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have u : mFourierCoeff (shift F p a) n = phase (ω p n) a * mFourierCoeff F n :=
    fourier_translate F n p a
  rw [e,u]
  unfold symb ft F
  ring

lemma limsym (b : ℝ) : Tendsto (symb b) (𝓝[≠] 0) (𝓝 ((b:ℂ)*Complex.I)) := by
  apply (phase_diff b).tendsto_slope_zero.congr'
  filter_upwards with a
  simp only [zero_add,phase_zero,symb,Complex.real_smul]

lemma sym_bound (b a : ℝ) : ‖symb b a‖ ≤ ‖(b:ℂ)*Complex.I‖ := by
  have h (x : ℝ) : HasDerivAt (phase b) (phase b x * ((b:ℂ)*Complex.I)) x := by
    have hc := (((hasDerivAt_id' x).const_mul b).ofReal_comp.mul_const Complex.I).cexp
    unfold phase
    simpa [Function.comp_def] using hc
  have hi : ‖phase b a - phase b 0‖ ≤ ‖(b:ℂ)*Complex.I‖ * ‖a - 0‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (h x).hasDerivWithinAt) (fun x _ => by rw [norm_mul,phase_unit]; linarith)
      (Set.mem_univ _) (Set.mem_univ _)
  rw [phase_zero,sub_zero] at hi
  rw [symb,norm_mul,Complex.norm_real,norm_inv]
  by_cases ha : a = 0
  · simp [ha]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ha)]
  exact hi.trans_eq (by ring)

lemma parse_real {f g : Tor d → ℝ} (hf : TL f) (hg : TL g) :
    HasSum (fun n => conj (ft f n) * ft g n) (Complex.ofReal (∫ t, f t*g t)) := by
  unfold TL at hf hg
  have H : MemLp (fun t => (f t:ℂ)) 2 volume := hf.ofReal
  have G : MemLp (fun t => (g t:ℂ)) 2 volume := hg.ofReal
  have h := parseval H G
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul, integral_complex_ofReal] at h
  exact h

lemma paired {p : Fin d} {f u : Tor d → ℝ} (hf : TL f) (hu : TL u)
    (hg : grad p f u) {w : Tor d → ℝ} (hw : TL w) :
    Tendsto (fun a => ∫ t, w t * Q p f a t) (𝓝[≠] 0) (𝓝 (∫ t, w t * u t)) := by
  have h := parse_real hw hu
  have hq (a : ℝ) := parse_real hw (Q_lp hf p a)
  let F := fun a n => conj (ft w n) * ft (Q p f a) n
  have h1 (n : Ix d) : Tendsto (fun a => F a n) (𝓝[≠] 0) (𝓝 (conj (ft w n) * ft u n)) := by
    simp only [F,ft_Q hf,hg n]
    exact ((limsym (ω p n)).mul_const _).const_mul _
  have h2 (a : ℝ) (n : Ix d) : ‖F a n‖ ≤ ‖conj (ft w n) * ft u n‖ := by
    simp only [F,ft_Q hf,hg n,norm_mul]
    gcongr
    exact sym_bound _ _
  have ht := tendsto_tsum_of_dominated_convergence (f := F) h.summable.norm h1
    (Eventually.of_forall h2)
  have he : Tendsto (fun a => Complex.ofReal (∫ t, w t * Q p f a t)) (𝓝[≠] 0)
      (𝓝 (Complex.ofReal (∫ t, w t*u t))) := by
    rw [← h.tsum_eq]
    exact ht.congr' (Eventually.of_forall fun a => (hq a).tsum_eq)
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp he


def prim (s x : ℝ) := if s = 0 then x else 2*(Real.exp (s*x/2)-1)/s
def wt (s x : ℝ) := Real.exp (s*x/2)

lemma support (s : ℝ) (hs : 0 ≤ s) (x y : ℝ) :
    wt s x * (y-x) ≤ prim s y - prim s x := by
  by_cases e : s = 0
  · simp [e,wt,prim]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*y/2-s*x/2))
    (Real.exp_pos (s*x/2)).le
  rw [← Real.exp_add,add_sub_cancel] at h
  unfold wt prim
  simp only [ite_eq_right e,← sub_div]
  rw [le_div_iff₀ (lt_of_le_of_ne hs (Ne.symm e))]
  linarith

lemma convex_pair {p : Fin d} {f u : Tor d → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : TL f) (hu : TL u) (hg : grad p f u)
    (hv : TL (fun t => prim s (f t))) {w : Tor d → ℝ}
    (hw : TL w) (hn : ∀ t, 0 ≤ w t) (ht : TL (fun t => w t * wt s (f t)))
    {z : ℝ}
    (hz : Tendsto (fun a => ∫ t, w t * Q p (fun r => prim s (f r)) a t) (𝓝[≠] 0) (𝓝 z)) :
    (∫ t, w t * (wt s (f t) * u t)) = z := by
  rw [show (fun t => w t * (wt s (f t) * u t)) = (fun t => w t * wt s (f t) * u t) by
      funext t; ring]
  have h := paired hf hu hg ht
  have hi (a) := (show MemLp _ 2 volume from ht).integrable_mul
    (show MemLp _ 2 volume from Q_lp hf p a)
  have hj (a) := (show MemLp _ 2 volume from hw).integrable_mul
    (show MemLp _ 2 volume from Q_lp hv p a)
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (h.mono_left (nhdsGT_le_nhdsNE _))
      (hz.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin] with a ha
    apply integral_mono (hi a) (hj a)
    intro t
    have e := mul_le_mul_of_nonneg_left
      (support s hs (f t) (f (t+eT p a))) (mul_nonneg (hn t) (inv_nonneg.mpr
      (show 0 < a from ha).le))
    simp only [Pi.mul_apply,Q]
    linarith
  · apply le_of_tendsto_of_tendsto (hz.mono_left (nhdsLT_le_nhdsNE _))
      (h.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin] with a ha
    apply integral_mono (hj a) (hi a)
    intro t
    have e := mul_le_mul_of_nonpos_left
      (support s hs (f t) (f (t+eT p a))) (mul_nonpos_of_nonneg_of_nonpos (hn t)
        (inv_nonpos.mpr (show a < 0 from ha).le))
    simp only [Pi.mul_apply,Q]
    linarith

lemma ft_lim {f : Tor d → ℝ} (hf : TL f) (p : Fin d) (n : Ix d) :
    Tendsto (fun a => ft (Q p f a) n) (𝓝[≠] 0) (𝓝 (freq p n * ft f n)) := by
  simp_rw [ft_Q hf]
  exact (limsym _).mul_const _

lemma Q_zero {f : Tor d → ℝ} (hf : TL f) (p : Fin d) (a : ℝ) :
    (∫ t, Q p f a t) = 0 := by
  have h := (show MemLp f 2 volume from hf).integrable (by norm_num)
  have hi : Integrable (fun t => f (t+eT p a)) volume :=
    ((show MemLp f 2 volume from hf).comp_measurePreserving (measurePreserving_add_right volume (eT p a))).integrable (by norm_num)
  unfold Q
  rw [integral_const_mul,integral_sub hi h,integral_add_right_eq_self,sub_self,mul_zero]


lemma charSize (n : Ix d) (t : Tor d) : ‖mFourier n t‖ = 1 := by
  have h := char_eq n (rep t)
  rw [rep_eq] at h
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma projected (n : Ix d) (L : ℂ →L[ℝ] ℝ) {v : Tor d → ℝ} (hv : TL v) :
    (∫ t, (1+L (mFourier (-n) t))*v t) = (∫ t, v t) + L (ft v n) := by
  have h : MemLp (fun t => (v t:ℂ)) 2 volume := (show MemLp _ 2 volume from hv).ofReal
  have h1 := char_int h n
  have h2 := (show MemLp _ 2 volume from hv).integrable (by norm_num)
  have he : ft v n = ∫ t, mFourier (-n) t * (v t:ℂ) := by rfl
  rw [he,← L.integral_comp_comm h1,← integral_add h2 (L.integrable_comp h1)]
  apply integral_congr_ae
  filter_upwards with t
  have eq : mFourier (-n) t * (v t:ℂ) = v t • mFourier (-n) t := by
    rw [Complex.real_smul]
    ring
  simp only [eq, map_smul,smul_eq_mul]
  ring

lemma tilt {p : Fin d} {f u : Tor d → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : TL f) (hu : TL u) (hg : grad p f u)
    (hv : TL (fun t => prim s (f t)))
    (he : MemLp (fun t => wt s (f t)) ⊤ volume) :
    grad p (fun t => prim s (f t)) (fun t => wt s (f t)*u t) := by
  let v := fun t => prim s (f t)
  let y := fun t => wt s (f t)*u t
  have hy : TL y := he.fun_mul hu
  have h0 : (∫ t, y t) = 0 := by
    have l : Tendsto (fun a => ∫ t, (1:ℝ)*Q p v a t) (𝓝[≠] 0) (𝓝 0) := by
      have z (a) : (∫ t, Q p v a t) = 0 := Q_zero hv p a
      simp [z]
    have w : TL (fun _ : Tor d => (1:ℝ)) := memLp_const 1
    have hw : TL (fun t => (1:ℝ)*wt s (f t)) := by
      simpa [TL] using he.mono_exponent (show (2:ENNReal) ≤ ⊤ from le_top)
    simpa [y] using convex_pair hs hf hu hg hv w (fun _ => by norm_num) hw l
  intro n
  have aux (L : ℂ →L[ℝ] ℝ) (hl : ∀ z, |L z| ≤ ‖z‖) :
      L (ft y n) = L (freq p n * ft v n) := by
    let w := fun t => 1+L (mFourier (-n) t)
    have h1 (t) : |L (mFourier (-n) t)| ≤ 1 := (hl _).trans_eq (charSize _ _)
    have hn (t) : 0 ≤ w t := by unfold w; linarith [(abs_le.mp (h1 t)).1]
    have hw : MemLp w 2 volume := by
      have hc : Continuous w := continuous_const.add (L.continuous.comp (mFourier (-n)).continuous)
      apply MemLp.of_bound hc.aestronglyMeasurable 2
      filter_upwards with t
      rw [Real.norm_of_nonneg (hn t)]
      unfold w
      linarith [(abs_le.mp (h1 t)).2]
    have ht : TL (fun t => w t * wt s (f t)) := hw.fun_mul he
    have lim : Tendsto (fun a => ∫ t, w t * Q p v a t) (𝓝[≠] 0)
        (𝓝 (L (freq p n * ft v n))) := by
      apply ((L.continuous.tendsto _).comp (ft_lim hv p n)).congr'
      filter_upwards with a
      change L (ft (Q p v a) n) = _
      rw [show (∫ t, w t * Q p v a t) = _ from projected n L (Q_lp hv p a)]
      rw [Q_zero hv,zero_add]
    have h := convex_pair hs hf hu hg hv hw hn ht lim
    change (∫ t, (1+L (mFourier (-n) t))*y t) = _ at h
    rw [projected n L hy,h0,zero_add] at h
    exact h
  exact Complex.ext (aux Complex.reCLM Complex.abs_re_le_norm)
    (aux Complex.imCLM Complex.abs_im_le_norm)


def LP (f : Rn d → ℝ) := MemLp f 2 (volume.restrict (B d))
def cf (f : Rn d → ℝ) (n : Ix d) := mFourierCoeff (liftF f) n
def wave (n : Ix d) (x : Rn d) := Complex.exp
  (Complex.I * ((-2*Real.pi*(∑ i, (n i:ℝ)*x i) : ℝ):ℂ))

lemma wavecf (f : Rn d → ℝ) (n : Ix d) :
    cf f n = ∫ x in B d, (f x:ℂ) * wave n x := by
  rw [← rep_int]
  unfold cf mFourierCoeff
  apply integral_congr_ae
  filter_upwards with t
  change mFourier (-n) t * (f (rep t):ℂ) = _
  have e := char_eq (-n) (rep t)
  rw [rep_eq] at e
  have he : angle (-n) (rep t) = -2*Real.pi*(∑ i, (n i:ℝ)*rep t i) := by
    unfold angle ω
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  rw [he] at e
  rw [e]
  unfold wave
  rw [show ∀ z : ℂ, z * Complex.I = Complex.I * z from fun z => by ring]
  ring

lemma cf_sum {ι : Type} {J : Finset ι} {u : ι → Rn d → ℝ} (hu : ∀ j ∈ J, LP (u j))
    (n : Ix d) : cf (fun x => ∑ j ∈ J, u j x) n = ∑ j ∈ J, cf (u j) n := by
  unfold cf mFourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_finsetSum J (fun j hj => char_int (lift_mem (hu j hj)) n)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [liftF,Complex.ofReal_sum,mul_sum]

lemma cf_scale (f : Rn d → ℝ) (a : ℝ) (n : Ix d) :
    cf (fun x => a*f x) n = (a:ℂ)*cf f n := by
  rw [wavecf,wavecf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul]
  ring

lemma cf_grad {f g : Rn d → ℝ} {p : Fin d} (hf : Weak p f g) (n : Ix d) :
    cf g n = freq p n * cf f n := by
  unfold cf freq
  rw [weak_coeff hf,show ω p (-n) = -ω p n by simp [ω]]
  push_cast
  ring

lemma cf_hasSum {f : Rn d → ℝ} (hf : LP f) :
    HasSum (fun n => ‖cf f n‖^2) (∫ x in B d, (f x)^2) := by
  apply Complex.hasSum_ofReal.mp
  simp_rw [pow_two (f _)]
  rw [← realprod]
  apply (parseval (lift_mem hf) (lift_mem hf)).congr_fun
  intro n
  unfold cf
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

def size (n : Ix d) : ℝ := Real.sqrt (∑ p, (n p:ℝ)^2)
def pr (n : Ix d) (b : Fin d → ℂ) : ℂ :=
  (∑ p, ((n p:ℝ):ℂ)*b p)/(size n:ℂ)

lemma size_sq (n : Ix d) : size n ^ 2 = ∑ p, (n p:ℝ)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma pr_le (n : Ix d) (b : Fin d → ℂ) : ‖pr n b‖^2 ≤ ∑ p, ‖b p‖^2 := by
  by_cases h : size n = 0
  · simpa [pr,h] using (show 0 ≤ ∑ p, ‖b p‖^2 from sum_nonneg fun _ _ => sq_nonneg _)
  unfold pr
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,sq_abs,
    div_le_iff₀ (sq_pos_of_ne_zero h),size_sq]
  have he : ‖∑ p, ((n p:ℝ):ℂ)*b p‖ ≤ ∑ p, |(n p:ℝ)| * ‖b p‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sum_le univ (fun p => ((n p:ℝ):ℂ)*b p)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  have hq := sum_mul_sq_le_sq_mul_sq univ (fun p => |(n p:ℝ)|) (fun p => ‖b p‖)
  simp only [sq_abs] at hq
  exact hq.trans_eq (by ring)


lemma pr_exact (n : Ix d) (b : Fin d → ℂ) (c : ℂ)
    (h : ∀ p, b p = freq p n * c) :
    pr n b = (↑(2*Real.pi*size n:ℝ):ℂ)*Complex.I*c ∧
    ‖pr n b‖^2 = ∑ p, ‖b p‖^2 := by
  have e : pr n b = (↑(2*Real.pi*size n:ℝ):ℂ)*Complex.I*c := by
    by_cases hn : size n = 0
    · simp [pr,hn]
    rw [pr,div_eq_iff (by exact_mod_cast hn : (size n:ℂ) ≠ 0)]
    calc
      _ = ((↑((∑ p, (n p:ℝ)^2):ℝ)):ℂ)*(↑(2*Real.pi:ℝ)*Complex.I*c) := by
        rw [Complex.ofReal_sum,sum_mul]
        refine sum_congr rfl ?_
        intro p _
        rw [h,freq,ω]
        push_cast
        ring
      _ = _ := by rw [← size_sq]; push_cast; ring
  refine ⟨e,?_⟩
  rw [e]
  simp only [h,freq,ω,norm_mul,Complex.norm_I, Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  rw [size_sq]
  simp only [mul_sum,sum_mul]

def fieldCF (V : Rn d → Fin d → ℝ) (n : Ix d) (p : Fin d) :=
  cf (fun x => V x p) n
def cost (V : Rn d → Fin d → ℝ) := ∫ x in B d, ∑ p, (V x p)^2
def sqV (V : Rn d → Fin d → ℝ) (n : Ix d) := ∑ p, ‖fieldCF V n p‖^2
def proj (V : Rn d → Fin d → ℝ) (n : Ix d) := pr n (fieldCF V n)
def Grad (f : Rn d → ℝ) (V : Rn d → Fin d → ℝ) :=
  ∀ p n, fieldCF V n p = freq p n * cf f n

lemma costSum {V : Rn d → Fin d → ℝ} (h : ∀ p, LP (fun x => V x p)) :
    HasSum (sqV V) (cost V) := by
  have hi : ∀ p ∈ (univ : Finset (Fin d)),
      Integrable (fun x => (V x p)^2) (volume.restrict (B d)) :=
    fun p _ => (show MemLp _ 2 _ from h p).integrable_sq
  rw [cost,integral_finsetSum _ hi]
  exact hasSum_sum (f := fun p n => ‖fieldCF V n p‖^2) (fun p _ => cf_hasSum (h p))

lemma proj_exact {f : Rn d → ℝ} {V : Rn d → Fin d → ℝ} (h : Grad f V) (n : Ix d) :
    proj V n = (↑(2*Real.pi*size n:ℝ):ℂ)*Complex.I*cf f n ∧
    ‖proj V n‖^2 = sqV V n := pr_exact n _ (cf f n) (fun p => h p n)

lemma proj_sum {J : Finset ℕ} {V : ℕ → Rn d → Fin d → ℝ}
    (h : ∀ j ∈ J, ∀ p, LP (fun x => V j x p)) (n : Ix d) :
    proj (fun x p => ∑ j ∈ J, V j x p) n = ∑ j ∈ J, proj (V j) n := by
  unfold proj pr fieldCF
  have e (p : Fin d) : cf (fun x => ∑ j ∈ J, V j x p) n =
      ∑ j ∈ J, cf (fun x => V j x p) n :=
    cf_sum (u := fun j x => V j x p) (fun j hj => h j hj p) n
  simp_rw [e,mul_sum]
  rw [sum_comm, sum_div]

lemma proj_int (W : Rn d → ℝ) (U : Rn d → Fin d → ℝ)
    (h : ∀ p, LP (fun x => W x*U x p)) (n : Ix d) :
    (∫ x in B d, (↑(W x*(∑ p, (n p:ℝ)*U x p)/size n:ℝ):ℂ)*wave n x) =
    proj (fun x p => W x*U x p) n := by
  let u := fun p x => (n p:ℝ)*(W x*U x p)
  have hi (p) (_ : p ∈ univ) : LP (u p) := (show MemLp _ 2 _ from h p).const_mul _
  have e : (fun x => W x*(∑ p, (n p:ℝ)*U x p)/size n) =
      (fun x => (size n)⁻¹ * (∑ p, u p x)) := by
    funext x
    rw [mul_sum]
    have he : (∑ p, W x * ((n p:ℝ)*U x p)) = ∑ p, u p x := by
      apply sum_congr rfl
      intro p _
      unfold u
      ring
    rw [he]
    ring
  rw [← wavecf (fun x => W x*(∑ p, (n p:ℝ)*U x p)/size n) n,e,
    cf_scale,cf_sum hi]
  simp only [u,cf_scale,proj,pr,fieldCF,Complex.ofReal_inv]
  ring


def mix (J : Finset ℕ) (V : ℕ → Rn d → Fin d → ℝ) (x : Rn d) (p : Fin d) :=
  ∑ j ∈ J, V j x p
def tot (J : Finset ℕ) (X : Rn d → ℕ → ℝ) (x : Rn d) := ∑ j ∈ J, X x j
def scaled (s : ℝ) (f : Rn d → ℝ) (V : ℕ → Rn d → Fin d → ℝ)
    (j : ℕ) (x : Rn d) (p : Fin d) := wt s (f x)*V j x p
def adm (J : Finset ℕ) (X : Rn d → ℕ → ℝ) (U : ℕ → Rn d → Fin d → ℝ) :=
  (∀ j ∈ J, LP (fun x => X x j)) ∧
  ∀ j ∈ J, ∀ p, Weak p (fun x => X x j) (fun x => U j x p)

lemma w_top {f : Rn d → ℝ} {s : ℝ} (hf : LP f) (hs : 0 ≤ s)
    (hbd : ∃ M, ∀ x ∈ B d, f x ≤ M) :
    MemLp (fun x => wt s (f x)) ⊤ (volume.restrict (B d)) := by
  obtain ⟨M,hM⟩ := hbd
  have h : Continuous (fun x => Real.exp (s*x/2)) := by fun_prop
  apply memLp_top_of_bound
    (h.comp_aestronglyMeasurable (show MemLp _ 2 _ from hf).aestronglyMeasurable)
    (Real.exp (s*M/2))
  filter_upwards [ae_restrict_mem (show MeasurableSet (B d) from measurableSet_Icc)] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [hM x hx])

lemma prim_lp {f : Rn d → ℝ} {s : ℝ} (hf : LP f)
    (he : MemLp (fun x => wt s (f x)) ⊤ (volume.restrict (B d))) :
    LP (fun x => prim s (f x)) := by
  by_cases hs : s = 0
  · simp only [prim,hs,↓reduceIte]
    exact hf
  have : IsFiniteMeasure (volume.restrict (B d)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (show IsCompact (B d) from isCompact_Icc).measure_lt_top⟩
  have h := he.mono_exponent (show (2:ENNReal) ≤ ⊤ from le_top)
  have ee : (fun x => prim s (f x)) = (fun x => (2/s)*(wt s (f x)-1)) := by
    funext x
    simp only [prim,wt,ite_eq_right hs]
    ring
  rw [ee]
  exact (h.sub (memLp_const 1)).const_mul _

lemma lift_LP {f : Rn d → ℝ} (hf : LP f) : TL (fun t => f (rep t)) :=
  (show MemLp _ 2 _ from hf).comp_measurePreserving rep_mp

lemma mix_lp {J : Finset ℕ} {V : ℕ → Rn d → Fin d → ℝ}
    (h : ∀ j ∈ J, ∀ p, LP (fun x => V j x p)) (p) : LP (fun x => mix J V x p) :=
  memLp_finsetSum J (fun j hj => (show MemLp _ 2 _ from h j hj p))

lemma agg {J : Finset ℕ} {X : Rn d → ℕ → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (ha : adm J X U) : Grad (tot J X) (mix J U) := by
  intro p n
  unfold fieldCF mix tot
  rw [cf_sum (u := fun j x => U j x p) (fun j hj => (ha.2 j hj p).2.2.1),
    cf_sum (u := fun j x => X x j) ha.1,mul_sum]
  exact sum_congr rfl fun j hj => cf_grad (ha.2 j hj p) n

lemma mix_scaled (J : Finset ℕ) (U : ℕ → Rn d → Fin d → ℝ)
    (f : Rn d → ℝ) (s : ℝ) (x : Rn d) (p : Fin d) :
    mix J (scaled s f U) x p = wt s (f x)*mix J U x p := by
  simp only [mix,scaled,mul_sum]

lemma cf_ft (f : Rn d → ℝ) (n : Ix d) : cf f n = ft (fun t => f (rep t)) n := by
  unfold cf ft liftF
  rfl

lemma gr_ft {f : Rn d → ℝ} {V : Rn d → Fin d → ℝ} :
    Grad f V ↔ ∀ p, grad p (fun t => f (rep t)) (fun t => V (rep t) p) := by
  unfold Grad fieldCF grad
  simp_rw [cf_ft]

lemma wt_lift {f : Rn d → ℝ} {s : ℝ}
    (he : MemLp (fun x => wt s (f x)) ⊤ (volume.restrict (B d))) :
    MemLp (fun t => wt s (f (rep t))) ⊤ volume :=
  he.comp_measurePreserving rep_mp

lemma topU {V : Rn d → Fin d → ℝ} {p : Fin d} (h : LP (fun x => V x p)) :
    TL (fun t => V (rep t) p) :=
  (show MemLp (fun x => V x p) 2 _ from h).comp_measurePreserving rep_mp

lemma topV {f : Rn d → ℝ} {s : ℝ} (h : LP (fun x => prim s (f x))) :
    TL (fun t => prim s (f (rep t))) :=
  (show MemLp (fun x => prim s (f x)) 2 _ from h).comp_measurePreserving rep_mp

lemma lift_tilt {f : Rn d → ℝ} {V : Rn d → Fin d → ℝ}
    (hf : LP f) (hu : ∀ p, LP (fun x => V x p)) (hg : Grad f V) {s : ℝ}
    (hs : 0 ≤ s) (he : MemLp (fun x => wt s (f x)) ⊤ (volume.restrict (B d))) :
    Grad (fun x => prim s (f x)) (fun x p => wt s (f x)*V x p) :=
  gr_ft.mpr fun p =>
    tilt (f := fun t => f (rep t)) (u := fun t => V (rep t) p)
      hs (lift_LP hf) (topU (hu p)) (gr_ft.mp hg p)
      (topV (prim_lp hf he)) (wt_lift he)

lemma agg_s {J : Finset ℕ} {X : Rn d → ℕ → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (ha : adm J X U) {s : ℝ} (hs : 0 ≤ s)
    (hbd : ∃ M, ∀ x ∈ B d, tot J X x ≤ M) :
    let f := tot J X
    let V := scaled s f U
    LP (fun x => prim s (f x)) ∧
    (∀ j ∈ J, ∀ p, LP (fun x => V j x p)) ∧
    Grad (fun x => prim s (f x)) (mix J V) := by
  intro f V
  have hf : LP f := memLp_finsetSum J
    (fun j hj => (show MemLp (fun x => X x j) 2 _ from ha.1 j hj))
  have he := w_top hf hs hbd
  have hv := prim_lp hf he
  have hu : ∀ j ∈ J, ∀ p, LP (fun x => U j x p) := fun j hj p => (ha.2 j hj p).2.2.1
  refine ⟨hv,fun j hj p => he.fun_mul (hu j hj p),?_⟩
  rw [show mix J V = (fun x p => wt s (f x)*mix J U x p) from
    funext fun x => funext fun p => mix_scaled J U f s x p]
  exact lift_tilt hf (mix_lp hu) (agg ha) hs he

lemma mean_zero {f : Rn d → ℝ} {V : Rn d → Fin d → ℝ} (h : Grad f V) (p : Fin d) :
    (∫ x in B d, V x p) = 0 := by
  have e : cf (fun x => V x p) 0 = 0 := by
    rw [show cf (fun x => V x p) 0 = _ from h p 0]
    simp [freq,ω]
  rw [wavecf] at e
  simpa [wave,integral_complex_ofReal] using e


def coef (s : ℝ) (f : Rn d → ℝ) (U : ℕ → Rn d → Fin d → ℝ) (n : Ix d) (j : ℕ) :=
  ∫ x in B d, (↑(wt s (f x)*(∑ p, (n p:ℝ)*U j x p)/size n:ℝ):ℂ)*wave n x

def diag (J : Finset ℕ) (U : ℕ → Rn d → Fin d → ℝ) (x : Rn d) :=
  ∑ j ∈ J, ∑ p, (U j x p)^2
def sqf (V : Rn d → Fin d → ℝ) (x : Rn d) := ∑ p, (V x p)^2
def T (s : ℝ) (f g : Rn d → ℝ) := ∫ x in B d, g x * Real.exp (s*f x)
def powr (J : Finset ℕ) (s : ℝ) (f : Rn d → ℝ) (U : ℕ → Rn d → Fin d → ℝ) (n : Ix d) :=
  ‖∑ j ∈ J, coef s f U n j‖^2
def mass (J : Finset ℕ) (s : ℝ) (f : Rn d → ℝ) (U : ℕ → Rn d → Fin d → ℝ) (n : Ix d) :=
  ∑ j ∈ J, ‖coef s f U n j‖^2

lemma factor (u v : ℝ) : (Real.exp (u/2)*v)^2 = v^2 * Real.exp u := by
  rw [mul_pow,pow_two,← Real.exp_add,add_halves]
  ring

lemma total_cost (J : Finset ℕ) (s : ℝ) (f : Rn d → ℝ) (U : ℕ → Rn d → Fin d → ℝ) :
    cost (mix J (scaled s f U)) = T s f (sqf (mix J U)) := by
  unfold cost T sqf
  simp only [mix_scaled,wt,factor,sum_mul]

lemma diag_cost {J : Finset ℕ} {s : ℝ} {f : Rn d → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (h : ∀ j ∈ J, ∀ p, LP (fun x => scaled s f U j x p)) :
    (∑ j ∈ J, cost (scaled s f U j)) = T s f (diag J U) := by
  have hi : ∀ j ∈ J, Integrable (fun x => ∑ p, (scaled s f U j x p)^2) (volume.restrict (B d)) :=
    fun j hj => integrable_finsetSum _ fun p _ => (show MemLp _ 2 _ from h j hj p).integrable_sq
  unfold cost T diag
  rw [← integral_finsetSum J hi]
  simp only [scaled,wt,factor,sum_mul]

lemma total_proj {J : Finset ℕ} {s : ℝ} {f : Rn d → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (h : ∀ j ∈ J, ∀ p, LP (fun x => scaled s f U j x p)) (n) :
    (∑ j ∈ J, coef s f U n j) = proj (mix J (scaled s f U)) n := by
  rw [show proj (mix J (scaled s f U)) n = _ from proj_sum h n]
  exact sum_congr rfl fun j hj => proj_int (fun x => wt s (f x)) (U j) (h j hj) n

lemma power_eq {J : Finset ℕ} {X : Rn d → ℕ → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (ha : adm J X U) {s : ℝ} (hs : 0 ≤ s)
    (hbd : ∃ M, ∀ x ∈ B d, tot J X x ≤ M) (n : Ix d) :
    powr J s (tot J X) U n = sqV (mix J (scaled s (tot J X) U)) n := by
  obtain ⟨_,h,hg⟩ := agg_s ha hs hbd
  rw [powr,total_proj h n]
  exact (proj_exact hg n).2

lemma powerSum {J : Finset ℕ} {X : Rn d → ℕ → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (ha : adm J X U) {s : ℝ} (hs : 0 ≤ s)
    (hbd : ∃ M, ∀ x ∈ B d, tot J X x ≤ M) :
    HasSum (powr J s (tot J X) U) (T s (tot J X) (sqf (mix J U))) := by
  rw [← total_cost]
  exact (costSum (mix_lp (agg_s ha hs hbd).2.1)).congr_fun (power_eq ha hs hbd)

lemma per_eq {f : Rn d → ℝ} (hf : per f) {x y : Rn d} (h : πT x = πT y) : f x = f y := by
  suffices aux : ∀ s : Finset (Fin d), ∀ z, πT z = πT y → (∀ i, i ∉ s → z i = y i) → f z = f y by
    exact aux univ x h fun i hi => (hi (mem_univ i)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ e
    rw [show z = y from funext (fun i => e i (by simp))]
  | @insert i s hi ih =>
    intro z e he
    let g := fun u : ℝ => f (Function.update z i u)
    have hg : Function.Periodic g 1 := by
      intro u
      simpa only [g,τ,Function.update_self,Function.update_idem] using hf (Function.update z i u) i
    have h1 : (z i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun e i
    have h2 := congrArg hg.lift h1
    rw [Function.Periodic.lift_coe,Function.Periodic.lift_coe] at h2
    unfold g at h2
    rw [Function.update_eq_self] at h2
    rw [h2]
    apply ih
    · funext j
      by_cases hj : j = i
      · subst j; simp [πT]
      · simp only [πT,Function.update_of_ne hj]
        exact congrFun e j
    · intro j hj
      by_cases hij : j = i
      · subst j; simp
      · rw [Function.update_of_ne hij]
        exact he j (by simp [hij,hj])

lemma πT_mp : MeasurePreserving (πT (d := d)) (volume.restrict (B d)) volume := by
  have hm : Measurable (πT (d := d)) := by unfold πT; fun_prop
  refine ⟨hm,?_⟩
  rw [← (rep_mp (d := d)).map_eq,Measure.map_map hm rep_mp.measurable]
  rw [show πT ∘ (rep (d := d)) = id from funext rep_eq,Measure.map_id]

lemma shift_eq {f : Rn d → ℝ} (hf : per f) (b : Rn d) :
    (fun x => f (x+b)) = (f ∘ rep) ∘ (fun t => t+πT b) ∘ πT := by
  funext x
  apply per_eq hf
  rw [Function.comp_apply, rep_eq]
  funext i
  rfl

lemma shift_lp {f : Rn d → ℝ} (hf : per f) (hl : MemLp f 2 (volume.restrict (B d)))
    (b : Rn d) : MemLp (fun x => f (x+b)) 2 (volume.restrict (B d)) := by
  rw [shift_eq hf b]
  exact (hl.comp_measurePreserving rep_mp).comp_measurePreserving
    ((measurePreserving_add_right volume _).comp πT_mp)

lemma shift_integral {f : Rn d → ℝ} (hf : per f) (b : Rn d) :
    (∫ x in B d, f (x+b)) = ∫ x in B d, f x := by
  rw [← rep_int (fun x => f (x+b)),← rep_int f,
    ← integral_add_right_eq_self (fun t => f (rep t)) (πT b)]
  apply integral_congr_ae
  filter_upwards with t
  apply per_eq hf
  rw [rep_eq]
  have he : πT (rep t+b) = πT (rep t) + πT b := by
    funext i
    rfl
  rw [he,rep_eq]


def off (d : ℕ) (a : ℝ) (p : Fin d) : ℝ :=
  -((1:ℕ):ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)
def rot (a : ℝ) (n : Ix d) :=
  Complex.exp (Complex.I * ((-a*∑ p, (n p:ℝ)*Real.log (p.val:ℝ) : ℝ):ℂ))
def jump (V : Rn d → Fin d → ℝ) (b : Rn d) (x : Rn d) (p : Fin d) :=
  V x p - V (x+b) p

lemma char_off (a : ℝ) (n : Ix d) (t : Tor d) :
    rot a n * mFourier (-n) (t+πT (off d a)) = mFourier (-n) t := by
  have h : πT (rep t + off d a) = t+πT (off d a) := by
    calc
      _ = πT (rep t) + πT (off d a) := by funext p; rfl
      _ = _ := by rw [rep_eq]
  have e := char_eq (-n) (rep t + off d a)
  have e' := char_eq (-n) (rep t)
  rw [h] at e
  rw [rep_eq] at e'
  rw [e,e',rot,← Complex.exp_add]
  have eq : (-a*∑ p, (n p:ℝ)*Real.log (p.val:ℝ)) + angle (-n) (rep t + off d a) =
      angle (-n) (rep t) := by
    unfold angle ω
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.neg_apply,Int.cast_neg,off,Nat.cast_one]
    field_simp [Real.pi_ne_zero]
    ring
  apply congrArg Complex.exp
  conv_rhs => rw [← eq]
  push_cast
  ring

lemma cf_off {f : Rn d → ℝ} (hf : per f) (a : ℝ) (n : Ix d) :
    cf (fun x => f (x+off d a)) n = rot a n * cf f n := by
  let b := off d a
  change (∫ t, mFourier (-n) t * (f (rep t+b):ℂ)) =
    rot a n * (∫ t, mFourier (-n) t * (f (rep t):ℂ))
  rw [← integral_add_right_eq_self (fun t => mFourier (-n) t * (f (rep t):ℂ)) (πT b),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have e : f (rep (t+πT b)) = f (rep t+b) := by
    apply per_eq hf
    rw [rep_eq]
    conv_lhs => rw [← rep_eq t]
    funext i
    rfl
  rw [e,← char_off a n t]
  unfold b
  ring

lemma cf_jump {f : Rn d → ℝ} (hf : per f) (hl : LP f) (a : ℝ) (n : Ix d) :
    cf (fun x => f x - f (x+off d a)) n = (1-rot a n)*cf f n := by
  have he : cf (fun x => f x - f (x+off d a)) n =
      cf f n - cf (fun x => f (x+off d a)) n := by
    unfold cf mFourierCoeff
    simp only [smul_eq_mul]
    rw [← integral_sub (char_int (lift_mem hl) n)
      (char_int (lift_mem (shift_lp hf hl (off d a))) n)]
    apply integral_congr_ae
    filter_upwards with t
    simp only [liftF,Complex.ofReal_sub]
    ring
  rw [he,cf_off hf]
  ring

lemma jumpSum {V : Rn d → Fin d → ℝ} (hp : ∀ p, per (fun x => V x p))
    (hl : ∀ p, LP (fun x => V x p)) (a : ℝ) :
    HasSum (fun n => ‖1-rot a n‖^2 * sqV V n) (cost (jump V (off d a))) := by
  have h (p) : LP (fun x => jump V (off d a) x p) :=
    (show MemLp _ 2 _ from hl p).sub (shift_lp (hp p) (hl p) (off d a))
  apply (costSum h).congr_fun
  intro n
  rw [sqV,sqV,mul_sum]
  apply sum_congr rfl
  intro p _
  unfold fieldCF jump
  rw [cf_jump (hp p) (hl p) a n,norm_mul,mul_pow]


lemma split_freq {ι : Type} (r P : ι → ℝ) (η A H D : ℝ) (hη : 0 < η)
    (hn : ∀ k, 0 ≤ P k) (hp : HasSum P H)
    (hd : HasSum (fun k => r k ^ 2 * P k) D)
    (he : ∀ E : Finset ι, (∀ k ∈ E, r k < η) → ∑ k ∈ E, P k ≤ A) :
    η^2 * H ≤ η^2 * A + D := by
  apply le_of_tendsto (hp.const_mul (η^2))
  filter_upwards with E
  let I := E.filter (fun k => r k < η)
  let O := E.filter (fun k => ¬r k < η)
  have h1 := he I fun k hk => (mem_filter.mp hk).2
  have h2 : η^2 * ∑ k ∈ O, P k ≤ D := by
    rw [mul_sum]
    calc
      _ ≤ ∑ k ∈ O, r k ^ 2 * P k := by
        apply sum_le_sum
        intro k hk
        have e : η ≤ r k := le_of_not_gt (mem_filter.mp hk).2
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le e _) (hn k)
      _ ≤ D := (hd.summable.sum_le_tsum O (fun k _ =>
        mul_nonneg (sq_nonneg _) (hn k))).trans_eq hd.tsum_eq
  change η^2 * (∑ k ∈ E, P k) ≤ _
  have eq : (∑ k ∈ I, P k) + (∑ k ∈ O, P k) = ∑ k ∈ E, P k :=
    sum_filter_add_sum_filter_not E _ _
  rw [← eq]
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg η)]

lemma arithmetic (η A H M D n E c₁ c₂ c₃ : ℝ) (hη : 0 < η)
    (h : η^2*H ≤ η^2*(c₁*A) + D)
    (hd : D ≤ 2*M + (η^2/8)*H + 2*n*E)
    (hm : M ≤ c₂*η^2*A) (he : n*E ≤ c₃*η^2*A) :
    7*H ≤ 8*(c₁+2*c₂+2*c₃)*A := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hη)
  linarith


def err (η w v A : ℝ) : ℝ :=
  @ite ℝ (4*|w-v| > η*v) (Classical.propDecidable _) ((w-v)^2*A) 0
def costJ (w : Rn d → ℝ) (g : Rn d → Fin d → ℝ) (b : Rn d) (x : Rn d) :=
  (w x)^2 * (∑ p, (g x p-g (x+b) p)^2)
def errJ (η : ℝ) (w A : Rn d → ℝ) (b : Rn d) (x : Rn d) :=
  err η (w x) (w (x+b)) (A (x+b))
def mulV (w : Rn d → ℝ) (g : Rn d → Fin d → ℝ) (x : Rn d) (p : Fin d) :=
  w x*g x p

lemma point_jump (η w v n A : ℝ) (g G : Fin d → ℝ) (hn : ∑ p, (G p)^2 ≤ n*A) :
    (∑ p, (w*g p - v*G p)^2) ≤
    2*(w^2*(∑ p, (g p-G p)^2)) + (η^2/8)*(∑ p, (v*G p)^2) + 2*n*err η w v A := by
  have h (p) : (w*g p - v*G p)^2 ≤
      2*(w^2*(g p-G p)^2)+2*(w-v)^2*(G p)^2 := by
    linarith [sq_nonneg (w*(g p-G p) - (w-v)*G p)]
  have e := sum_le_sum (s := univ) (fun p _ => h p)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at e
  have eq : (∑ p, (v*G p)^2) = v^2*∑ p, (G p)^2 := by simp only [mul_pow,mul_sum]
  rw [eq]
  have hn' : 0 ≤ ∑ p, (G p)^2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases he : 4*|w-v| > η*v
  · have h2 := mul_le_mul_of_nonneg_left hn (sq_nonneg (w-v))
    unfold err
    rw [ite_eq_left he]
    linarith [show 0 ≤ (η^2/8)*(v^2*∑ p, (G p)^2) by positivity]
  · have h2 : 4*|w-v| ≤ η*v := le_of_not_gt he
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow,sq_abs,mul_pow] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hn'
    unfold err
    rw [ite_eq_right he]
    linarith

lemma mix_diag (J : Finset ℕ) (U : ℕ → Rn d → Fin d → ℝ) (x : Rn d) :
    ∑ p, (mix J U x p)^2 ≤ (J.card:ℝ)*diag J U x := by
  unfold diag
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro p _
  simpa [mix] using (sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun j => U j x p))

lemma per_mix {J : Finset ℕ} {U : ℕ → Rn d → Fin d → ℝ}
    (h : ∀ j ∈ J, ∀ p, per (fun x => U j x p)) (p) : per (fun x => mix J U x p) := by
  intro x i
  exact sum_congr rfl fun j hj => h j hj p x i

lemma per_mul {w : Rn d → ℝ} {g : Rn d → Fin d → ℝ} (hw : per w)
    (hg : ∀ p, per (fun x => g x p)) (p) : per (fun x => mulV w g x p) := by
  intro x i
  exact congrArg₂ (· * ·) (hw x i) (hg p x i)

lemma lp_mul {w : Rn d → ℝ} {g : Rn d → Fin d → ℝ}
    (hw : MemLp w ⊤ (volume.restrict (B d))) (hg : ∀ p, LP (fun x => g x p)) (p) :
    LP (fun x => mulV w g x p) := hw.fun_mul (hg p)

lemma shift_top {w : Rn d → ℝ} (hw : per w)
    (hl : MemLp w ⊤ (volume.restrict (B d))) (b : Rn d) :
    MemLp (fun x => w (x+b)) ⊤ (volume.restrict (B d)) := by
  rw [shift_eq hw b]
  exact (hl.comp_measurePreserving rep_mp).comp_measurePreserving
    ((measurePreserving_add_right volume _).comp πT_mp)

lemma sqf_int {g : Rn d → Fin d → ℝ} (hg : ∀ p, LP (fun x => g x p)) :
    Integrable (sqf g) (volume.restrict (B d)) :=
  integrable_finsetSum _ fun p _ => (show MemLp _ 2 _ from hg p).integrable_sq

lemma err_int {J : Finset ℕ} {U : ℕ → Rn d → Fin d → ℝ} {w : Rn d → ℝ}
    (hw : per w) (hl : MemLp w ⊤ (volume.restrict (B d)))
    (hp : ∀ j ∈ J, ∀ p, per (fun x => U j x p))
    (hu : ∀ j ∈ J, ∀ p, LP (fun x => U j x p)) (η) (b : Rn d) :
    Integrable (errJ η w (diag J U) b) (volume.restrict (B d)) := by
  let v := fun x => w (x+b)
  let S := {x | η*v x < 4*|w x - v x|}
  have hv := shift_top hw hl b
  have hsub : MemLp (fun x => w x-v x) ⊤ (volume.restrict (B d)) := hl.sub hv
  have hs : NullMeasurableSet S (volume.restrict (B d)) :=
    nullMeasurableSet_lt (aemeasurable_const.mul hv.aemeasurable)
      (aemeasurable_const.mul hsub.aemeasurable.abs)
  let R := fun x => (w x-v x)^2*diag J U (x+b)
  have hi : Integrable R (volume.restrict (B d)) := by
    unfold R diag
    simp only [mul_sum,← mul_pow]
    exact integrable_finsetSum J fun j hj => integrable_finsetSum _ fun p _ =>
      (show MemLp _ 2 _ from hsub.fun_mul (shift_lp (hp _ hj p) (hu _ hj p) b)).integrable_sq
  have eq : errJ η w (diag J U) b = S.indicator R := by
    funext x
    by_cases hx : x ∈ S
    · exact (ite_eq_left (show 4*|w x-w (x+b)| > η*w (x+b) from hx)).trans
        (Set.indicator_of_mem hx R).symm
    · exact (ite_eq_right (show ¬4*|w x-w (x+b)| > η*w (x+b) from hx)).trans
        (Set.indicator_of_notMem hx R).symm
  rw [eq]
  exact hi.indicator₀ hs


lemma jump_bound {J : Finset ℕ} {U : ℕ → Rn d → Fin d → ℝ} {w : Rn d → ℝ}
    (hw : per w) (hl : MemLp w ⊤ (volume.restrict (B d)))
    (hp : ∀ j ∈ J, ∀ p, per (fun x => U j x p))
    (hu : ∀ j ∈ J, ∀ p, LP (fun x => U j x p)) (η) (b : Rn d) :
    let g := mix J U
    let V := mulV w g
    cost (jump V b) ≤ 2*(∫ x in B d, costJ w g b x) + (η^2/8)*cost V +
      2*(J.card:ℝ)*(∫ x in B d, errJ η w (diag J U) b x) := by
  intro g V
  have pg : ∀ p, per (fun x => g x p) := per_mix hp
  have lg : ∀ p, LP (fun x => g x p) := mix_lp hu
  have pv : ∀ p, per (fun x => V x p) := per_mul hw pg
  have lv : ∀ p, LP (fun x => V x p) := lp_mul hl lg
  have shift (p) : LP (fun x => V (x+b) p) := shift_lp (pv p) (lv p) b
  have il : Integrable (sqf (jump V b)) (volume.restrict (B d)) :=
    sqf_int fun p => (show MemLp _ 2 _ from lv p).sub (shift p)
  have iM : Integrable (costJ w g b) (volume.restrict (B d)) := by
    unfold costJ
    simp only [mul_sum,← mul_pow]
    apply integrable_finsetSum
    intro p _
    have hsub : MemLp (fun x => g x p-g (x+b) p) 2 (volume.restrict (B d)) :=
      (show MemLp _ 2 _ from lg p).sub (shift_lp (pg p) (lg p) b)
    exact (show MemLp _ 2 _ from hl.fun_mul hsub).integrable_sq
  have iH : Integrable (fun x => sqf V (x+b)) (volume.restrict (B d)) :=
    sqf_int (g := fun x p => V (x+b) p) shift
  have he : (∫ x in B d, sqf V (x+b)) = cost V := by
    have pp : per (sqf V) := by
      intro x i
      exact sum_congr rfl fun p _ => congrArg (fun z : ℝ => z^2) (pv p x i)
    exact shift_integral pp _
  have iE := err_int hw hl hp hu η b
  have h (x) : sqf (jump V b) x ≤ 2*costJ w g b x+(η^2/8)*sqf V (x+b)+
      2*(J.card:ℝ)*errJ η w (diag J U) b x :=
    point_jump η (w x) (w (x+b)) _ _ (g x) (g (x+b)) (mix_diag J U (x+b))
  have h0 := integral_mono il
    (((iM.const_mul 2).add (iH.const_mul (η^2/8))).add (iE.const_mul (2*(J.card:ℝ)))) h
  have ir : Integrable (fun x => 2*costJ w g b x+(η^2/8)*sqf V (x+b))
      (volume.restrict (B d)) := (iM.const_mul 2).add (iH.const_mul (η^2/8))
  simp only [Pi.add_apply] at h0
  rw [integral_add ir (iE.const_mul (2*(J.card:ℝ))),
    integral_add (iM.const_mul 2) (iH.const_mul (η^2/8)),
    integral_const_mul,integral_const_mul,integral_const_mul,he] at h0
  exact h0


lemma weighted_jump {J : Finset ℕ} {U : ℕ → Rn d → Fin d → ℝ} {w : Rn d → ℝ}
    (hw : per w) (hl : MemLp w ⊤ (volume.restrict (B d)))
    (hp : ∀ j ∈ J, ∀ p, per (fun x => U j x p))
    (hu : ∀ j ∈ J, ∀ p, LP (fun x => U j x p)) (a η C : ℝ) (hη : 0 < η) :
    let g := mix J U
    let V := mulV w g
    let b := off d a
    (∀ E : Finset (Ix d), (∀ k ∈ E, ‖1-rot a k‖ < η) → (∑ k ∈ E, sqV V k) ≤ C) →
    η^2*cost V ≤ η^2*C + cost (jump V b) := by
  intro g V b h
  have pv : ∀ p, per (fun x => V x p) := per_mul hw (per_mix hp)
  have lv : ∀ p, LP (fun x => V x p) := lp_mul hl (mix_lp hu)
  exact split_freq (fun k => ‖1-rot a k‖) (sqV V) η C _ _ hη
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (costSum lv) (jumpSum pv lv a) h

lemma off_eq (a : ℝ) (x : Rn d) :
    (fun p => x p - ((1:ℕ):ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)) = x + off d a := by
  funext p
  simp only [Pi.add_apply,off]
  ring


lemma outcome {J : Finset ℕ} {X : Rn d → ℕ → ℝ} {U : ℕ → Rn d → Fin d → ℝ}
    (ha : adm J X U) {s : ℝ} (hs : 0 ≤ s)
    (hbd : ∃ M, ∀ x ∈ B d, tot J X x ≤ M)
    (hper : per (tot J X)) (hp : ∀ j ∈ J, ∀ p, per (fun x => U j x p)) (a : ℝ) :
    let f := tot J X
    let w := fun x => wt s (f x)
    let g := mix J U
    let A := diag J U
    let H := sqf g
    let b := off d a
    ∀ η c₁ c₂ c₃ : ℝ, 0 < η →
    (∀ E : Finset (Ix d), (∀ k ∈ E, ‖1-rot a k‖ < η) →
      (∑ k ∈ E, powr J s f U k) ≤ c₁*T s f A) →
    (∫ x in B d, costJ w g b x) ≤ c₂*η^2*T s f A →
    (J.card:ℝ)*(∫ x in B d, errJ η w A b x) ≤ c₃*η^2*T s f A →
    7*T s f H ≤ 8*(c₁+2*c₂+2*c₃)*T s f A := by
  intro f w g A H b η c₁ c₂ c₃ hη hE hm he
  have hw : per w := fun x i => congrArg (wt s) (hper x i)
  have hf : LP f := memLp_finsetSum J
    (fun j hj => (show MemLp (fun x => X x j) 2 _ from ha.1 j hj))
  have hl : MemLp w ⊤ (volume.restrict (B d)) := w_top hf hs hbd
  have hu : ∀ j ∈ J, ∀ p, LP (fun x => U j x p) := fun j hj p => (ha.2 j hj p).2.2.1
  have eq : mix J (scaled s f U) = mulV w g :=
    funext fun x => funext fun p => mix_scaled J U f s x p
  have hq (k : Ix d) : powr J s f U k = sqV (mulV w g) k := by
    rw [← eq]
    exact power_eq ha hs hbd _
  have hH : cost (mulV w g) = T s f H := by
    rw [← eq]
    exact total_cost _ _ _ _
  have h1 := weighted_jump hw hl hp hu a η (c₁*T s f A) hη (by
    intro E h
    exact (le_of_eq (sum_congr rfl fun k _ => (hq k).symm)).trans (hE E h))
  have h2 := jump_bound hw hl hp hu η b
  rw [← hH]
  exact arithmetic _ _ _ _ _ _ _ _ _ _ hη h1 h2 hm he

end Dyadic
end


namespace Dyadic
noncomputable section

lemma primePhase (K n : ℕ) (x : Rn (K+1)) (q : Fin (K+1)) :
    let phaseAt := fun z : Rn (K+1) =>
      ∑ p : Fin (K+1), (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*z p else 0)
    Complex.exp (Complex.I * (phaseAt (Function.update x q (x q + 1)) : ℂ)) =
      Complex.exp (Complex.I * (phaseAt x : ℂ)) := by
  intro phaseAt
  unfold phaseAt
  rw [Complex.ofReal_sum, Complex.ofReal_sum, mul_sum, mul_sum,
    Complex.exp_sum, Complex.exp_sum]
  apply prod_congr rfl
  intro p _
  by_cases h : p = q
  · subst p
    rw [Function.update_self]
    split_ifs
    · let m := n.factorization q.val
      have he := Complex.exp_int_mul_two_pi_mul_I (m : ℤ)
      push_cast at he
      have ht :
          Complex.I * ↑((n.factorization q.val : ℝ) * (2 * Real.pi * (x q + 1))) =
          Complex.I * ↑((n.factorization q.val : ℝ) * (2 * Real.pi * x q)) +
            (m:ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [m]
        push_cast
        ring
      rw [ht, Complex.exp_add, he]
      simp
    · rfl
  · rw [Function.update_of_ne h]

end
end Dyadic


theorem Conjectures.TriangleLogSaving.Zh06 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let H : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ p : Fin (K+1), (∑ j ∈ J, U j x p)^2
let T := fun (s : ℝ) (V : (Fin (K+1) → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let size := fun k : Fin (K+1) → ℤ => Real.sqrt (∑ p, (k p:ℝ)^2)
let phase := fun (k : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) =>
  e (-2*Real.pi*(∑ p, (k p:ℝ)*x p))
let coeff := fun (s : ℝ) (k : Fin (K+1) → ℤ) (j : ℕ) =>
  ∫ x in B, ((Real.exp (s*Φ x/2) * (∑ p, (k p:ℝ)*U j x p) / size k : ℝ) : ℂ) * phase k x
let power := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ‖∑ j ∈ J, coeff s k j‖^2
let rot := fun k : Fin (K+1) → ℤ =>
  e (-a*∑ p : Fin (K+1), (k p:ℝ)*Real.log (p.val:ℝ))
let τ := fun (l : ℕ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) =>
  x p - (l:ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
let w := fun x => Real.exp (s*Φ x/2)
let g := fun (x : Fin (K+1) → ℝ) (p : Fin (K+1)) => ∑ j ∈ J, U j x p
let M := ∫ x in B, (w x)^2 * (∑ p : Fin (K+1), (g x p-g (τ 1 x) p)^2)
∀ η c₁ c₂ c₃ : ℝ, 0 < η → η ≤ 2 → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
let bad := fun x => 4*|w x - w (τ 1 x)| > η*w (τ 1 x)
let E₀ := ∫ x in B, @ite ℝ (bad x) (Classical.propDecidable _)
  ((w x-w (τ 1 x))^2 * A (τ 1 x)) 0
(∀ E : Finset (Fin (K+1) → ℤ), (∀ k ∈ E, ‖1-rot k‖ < η) →
  (∑ k ∈ E, power s k) ≤ c₁*T s A) →
M ≤ c₂*η^2*T s A →
((K-2:ℕ):ℝ)*E₀ ≤ c₃*η^2*T s A →
7*T s H ≤ 8*(c₁+2*c₂+2*c₃)*T s A) := by
  obtain ⟨K₀,hK₀,hgt⟩ := Spin.highWindow
  refine ⟨K₀,hK₀,?_⟩
  intro K t hK ht l hw G _ hg θ v a R e F Y g L J c h w W X Φ B D U weak A H T size phase coeff power rot τ hweak s hs _
  have hl : 4 ≤ L := hgt K t hK ht hw G hg
  have hpk := Spin.packY (K := K) (G := G) ht hw hg hl
  have hbd : ∃ M : ℝ, ∀ x ∈ B, Φ x ≤ M :=
    Spin.box_bound hpk w (Spin.weight_bound hl a c) J
  have hF (x : Fin (K+1) → ℝ) (q : Fin (K+1)) :
      F (Function.update x q (x q+1)) = F x := by
    funext z
    apply sum_congr rfl
    intro n _
    exact congrArg (fun b : ℂ => b * (n:ℂ)^(-1/2-Complex.I*z)) (Dyadic.primePhase K n x q)
  have hX (j : ℕ) : Dyadic.per (fun x => X x j) := by
    intro x q
    have he : Y (Function.update x q (x q+1)) = Y x := by
      funext z
      dsimp only [Y]
      rw [hF]
    change ‖W (Y (Function.update x q (x q+1))) j‖^2 = ‖W (Y x) j‖^2
    rw [he]
  have ha : Dyadic.adm J X U := by
    refine ⟨fun j hj => (hweak j hj).1,?_⟩
    intro j hj p
    exact ⟨hX j,(hweak j hj).1,(hweak j hj).2 p⟩
  have hΦ : Dyadic.per Φ := by
    intro x q
    exact Finset.sum_congr rfl fun j _ => hX j x q
  have hU : ∀ j ∈ J, ∀ p, Dyadic.per (fun x => U j x p) :=
    fun j _ p => Dyadic.per_D (hX j) p
  intro W₀ g₀ M η c₁ c₂ c₃ hη _ _ _ _ bad E₀ hE hm he
  have hcard : J.card = K-2 := by simp [J,Nat.card_Icc]
  have htau : τ 1 = (fun x => x+Dyadic.off (K+1) a) := funext (Dyadic.off_eq a)
  unfold M at hm
  unfold E₀ bad at he
  rw [htau] at hm he
  refine Dyadic.outcome ha hs hbd hΦ hU a η c₁ c₂ c₃ hη hE hm ?_
  rw [hcard]
  exact he
