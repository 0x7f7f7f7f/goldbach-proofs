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

end Dyadic
end
open MeasureTheory Filter Finset Topology
noncomputable section
namespace Drift

def J (n : ℕ) := Finset.Icc 1 n
def w (m l : ℕ) := ((m:ℝ)-1-l)/m
variable {n m : ℕ}

lemma top (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ J n, f j) = (∑ j ∈ Ico 1 n, f j) + f n := by
  rw [← sum_Ico_succ_top hn]
  simp [J,← Ico_succ_right_eq_Icc]

lemma plain (hn : 1 ≤ n) (f g : ℕ → ℝ) :
    (∑ j ∈ Ico 1 n, (f (j+1) - g j)) =
      (∑ j ∈ J n, f j) - (∑ j ∈ J n, g j) - f 1 + g n := by
  have h := sum_Ico_sub f hn
  rw [sum_sub_distrib] at h
  rw [sum_sub_distrib,top hn f,top hn g]
  linarith

lemma down (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ Ico 1 n, (((n:ℝ)-j)/n)*(f (j+1) - f j)) =
     (∑ j ∈ J n, f j)/(n:ℝ) - f 1 := by
  let g := fun j : ℕ => ((n:ℝ)-j+1)*f j
  have e : ∀ j : ℕ, (((n:ℝ)-j)/n)*(f (j+1) - f j) = (g (j+1)-g j+f j)/n := by
    intro j
    dsimp only [g]
    push_cast
    ring
  simp_rw [e]
  rw [← Finset.sum_div,sum_add_distrib,sum_Ico_sub g hn,top hn]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  dsimp only [g]
  push_cast
  field_simp
  ring

lemma up (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ Ico 1 n, ((j:ℝ)/n)*(f (j+1) - f j)) =
     f n - (∑ j ∈ J n, f j)/(n:ℝ) := by
  have e : ∀ j : ℕ, ((j:ℝ)/n)*(f (j+1) - f j) = (f (j+1)-f j) -
      (((n:ℝ)-j)/n)*(f (j+1)-f j) := by
    intro j
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_Ico_sub f hn,down hn]
  ring

lemma outer (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∑ l ∈ range m, w m l * (f l - f (l+1))) = f 0 - (∑ l ∈ range m, f l)/(m:ℝ) := by
  let g := fun j : ℕ => ((m:ℝ)-j)*f j
  have e : ∀ l, w m l * (f l - f (l+1)) = (g l - g (l+1) - f l)/m := by
    intro l; unfold w g; push_cast; ring
  have h := sum_range_sub g m
  rw [sum_sub_distrib] at h
  simp_rw [e]
  rw [← Finset.sum_div,sum_sub_distrib,sum_sub_distrib]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [show (∑ j ∈ range m, g j) - ∑ j ∈ range m, g (j+1) = (m:ℝ) * f 0 by
    rw [← neg_sub, h]; simp [g]]
  field_simp

def Y (n : ℕ) (V : ℕ → ℤ → ℝ) (l : ℤ) := ∑ j ∈ J n, V j l
def R (V : ℕ → ℤ → ℝ) (j : ℕ) (l : ℤ) := V (j+1) l - V j (l+1)
def H (n : ℕ) (V : ℕ → ℤ → ℝ) (l : ℤ) :=
  ∑ j ∈ Ico 1 n, (R V j l - (((n:ℝ)-j)/n)*R V j (l-j) - ((j:ℝ)/n)*R V j (l+n-j))
def err (n : ℕ) (V : ℕ → ℤ → ℝ) (l : ℤ) :=
   (∑ j ∈ J n, (V j (l-j+1) - V j (l+n-j+1)))/(n:ℝ)

lemma inner (hn : 1 ≤ n) (V : ℕ → ℤ → ℝ) (l : ℤ) :
    H n V l = Y n V l - Y n V (l+1) - err n V l := by
  let f := fun j : ℕ => V j (l-j+1)
  let g := fun j : ℕ => V j (l+n-j+1)
  have e : ∀ j : ℕ, R V j (l-j) = f (j+1)-f j := by
    intro j; dsimp [R,f]; rw [show l-((j:ℤ)+1)+1 = l-j by omega]
  have e' : ∀ j : ℕ, R V j (l+n-j) = g (j+1)-g j := by
    intro j; dsimp [R,g]; rw [show l+n-((j:ℤ)+1)+1 = l+n-j by omega]
  have h : (∑ j ∈ Ico 1 n, R V j l) = Y n V l - Y n V (l+1) - f 1 + g n := by
    simpa [Y,R,f,g] using plain hn (fun j => V j l) (fun j => V j (l+1))
  unfold H
  rw [sum_sub_distrib,sum_sub_distrib,h]
  simp_rw [e,e']
  rw [down hn,up hn]
  change _ = _ - (∑ j ∈ J n, (f j-g j))/(n:ℝ)
  rw [sum_sub_distrib]
  ring

def avg (n m : ℕ) (V : ℕ → ℤ → ℝ) := (∑ i ∈ range m, Y n V i)/(m:ℝ)
def cor (n m : ℕ) (V : ℕ → ℤ → ℝ) := ∑ i ∈ range m, w m i * H n V i
lemma residual (hn : 1 ≤ n) (hm : 1 ≤ m) (V : ℕ → ℤ → ℝ) :
    Y n V 0 - avg n m V - cor n m V = ∑ i ∈ range m, w m i * err n V i := by
  have h := outer hm (fun i => Y n V i)
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at h
  unfold cor avg
  simp_rw [inner hn,mul_sub _ (_ - _) (err _ _ _)]
  rw [sum_sub_distrib,h]
  ring

lemma weights (hm : 1 ≤ m) : (∑ l ∈ range m, w m l) = ((m:ℝ)-1)/2 := by
  have h : (∑ l ∈ range m, (l:ℝ)) * 2 = (m:ℝ)*((m:ℝ)-1) := by
    have e := sum_range_id_mul_two m
    have e' := congrArg (fun z : ℕ => (z:ℝ)) e
    push_cast [Nat.cast_sub hm] at e'
    exact e'
  simp only [w,← Finset.sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma wpos (l : ℕ) (hl : l ∈ range m) : 0 ≤ w m l := by
  have hh : (l:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hl
  exact div_nonneg (by linarith) (by positivity)

section L2
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
def en (μ : Measure X) (f : X → ℝ) := ∫ x, (f x)^2 ∂μ

lemma en_nn (f : X → ℝ) : 0 ≤ en μ f := integral_nonneg fun _ => sq_nonneg _

lemma multi (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → X → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    en μ (fun x => ∑ i ∈ s, w i * f i x) ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * en μ (f i) := by
  let S := ∑ i ∈ s, w i
  have hs : 0 ≤ S := sum_nonneg hw
  have h : ∀ x, (∑ i ∈ s, w i * f i x)^2 ≤ S * ∑ i ∈ s, w i * (f i x)^2 := by
    intro x
    have hc := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i)*f i x)
    have h₁ : (∑ i ∈ s, Real.sqrt (w i)*(Real.sqrt (w i)*f i x)) = ∑ i ∈ s, w i * f i x := by
      exact sum_congr rfl fun i hi => by rw [← mul_assoc,← pow_two,Real.sq_sqrt (hw _ hi)]
    have h₂ : (∑ i ∈ s, Real.sqrt (w i)^2) = S :=
      sum_congr rfl fun i hi => Real.sq_sqrt (hw _ hi)
    have h₃ : (∑ i ∈ s, (Real.sqrt (w i)*f i x)^2) = ∑ i ∈ s, w i * (f i x)^2 :=
      sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hw _ hi)]
    rwa [h₁,h₂,h₃] at hc
  have hi : ∀ i ∈ s, Integrable (fun x => w i * (f i x)^2) μ :=
    fun i hi => (hf i hi).integrable_sq.const_mul _
  have hl := (memLp_finsetSum s (fun i hi => (hf i hi).const_mul (w i))).integrable_sq
  have hu := (integrable_finsetSum s hi).const_mul S
  apply le_trans (integral_mono hl hu h)
  rw [integral_const_mul,integral_finsetSum _ hi]
  simp_rw [integral_const_mul]
  exact le_rfl

lemma enMean (s : Finset ℕ) (a : ℕ) (ha : 1 ≤ a) (hc : s.card = a)
    (f : ℕ → X → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    en μ (fun x => (∑ i ∈ s, f i x)/(a:ℝ)) ≤ (∑ i ∈ s, en μ (f i))/(a:ℝ) := by
  have ha' : (a:ℝ) ≠ 0 := by positivity
  have e := multi s (fun _ => (a:ℝ)⁻¹) f (fun _ _ => by positivity) hf
  simp only [← mul_sum,sum_const,nsmul_eq_mul,hc,mul_inv_cancel₀ ha',one_mul] at e
  simpa only [div_eq_inv_mul] using e

lemma lpMean (s : Finset ℕ) (a : ℕ) (f : ℕ → X → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => (∑ i ∈ s, f i x)/(a:ℝ)) 2 μ := by
  simp only [div_eq_inv_mul]
  exact (memLp_finsetSum s hf).const_mul _

lemma two {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    en μ (fun x => f x-g x) ≤ 2*(en μ f + en μ g) := by
  unfold en
  rw [← integral_add hf.integrable_sq hg.integrable_sq,← integral_const_mul]
  apply integral_mono (hf.sub hg).integrable_sq ((hf.integrable_sq.add hg.integrable_sq).const_mul _)
  intro x
  change (f x-g x)^2 ≤ 2*((f x)^2+(g x)^2)
  nlinarith [sq_nonneg (f x+g x)]

lemma three {y b e : X → ℝ} {A₀ : ℝ} (hy : MemLp y 2 μ) (hb : MemLp b 2 μ)
    (he : MemLp e 2 μ) (hB : en μ b ≤ en μ y) (hE : en μ e ≤ A₀) :
    let d := fun x => y x-b x-e x
    MemLp d 2 μ ∧ en μ b + en μ d ≤ 9*en μ y + 2*A₀ ∧ en μ y ≤ 3*(en μ b + en μ d + A₀) := by
  intro d
  have hd : MemLp d 2 μ := (hy.sub hb).sub he
  refine ⟨hd,?_,?_⟩
  · have h := two (hy.sub hb) he
    change en μ d ≤ 2*(en μ (fun x => y x-b x)+en μ e) at h
    linarith [two hy hb]
  · apply le_trans (b := 3*(en μ b + en μ d + en μ e)) _ (by linarith)
    unfold en
    rw [← integral_add hb.integrable_sq hd.integrable_sq,← integral_add (f := fun x => b x ^ 2 + d x ^ 2)
      (hb.integrable_sq.add hd.integrable_sq) he.integrable_sq,← integral_const_mul]
    apply integral_mono hy.integrable_sq (((hb.integrable_sq.add hd.integrable_sq).add
      he.integrable_sq).const_mul _)
    intro x
    change y x ^ 2 ≤ 3*(b x ^ 2 + d x ^ 2 + e x ^ 2)
    have eq : y x = b x+d x+e x := by dsimp [d];ring
    rw [eq]
    nlinarith [sq_nonneg (b x-d x),sq_nonneg (b x-e x),sq_nonneg (d x-e x)]

variable {V : X → ℕ → ℤ → ℝ}
def sumE (μ : Measure X) (n : ℕ) (V : X → ℕ → ℤ → ℝ) :=
  ∑ j ∈ J n, en μ (fun x => V x j 0)

lemma err_step (hn : 1 ≤ n)
    (hV : ∀ j ∈ J n, ∀ r, MemLp (fun x => V x j r) 2 μ)
    (hE : ∀ j ∈ J n, ∀ r, en μ (fun x => V x j r) = en μ (fun x => V x j 0)) (l : ℤ) :
    MemLp (fun x => err n (V x) l) 2 μ ∧
    en μ (fun x => err n (V x) l) ≤ 4 * sumE μ n V / (n:ℝ) := by
  let f := fun j : ℕ => fun x => V x j (l-j+1) - V x j (l+n-j+1)
  have hf : ∀ j ∈ J n, MemLp (f j) 2 μ := fun j hj => (hV j hj _).sub (hV j hj _)
  have hc : (J n).card = n := by simp [J,Nat.card_Icc]
  refine ⟨lpMean _ n f hf,(enMean _ n hn hc f hf).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  unfold sumE
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have he := two (hV j hj (l-j+1)) (hV j hj (l+n-j+1))
  rw [hE j hj (l-j+1),hE j hj (l+n-j+1)] at he
  exact he.trans (by apply le_of_eq;ring)

lemma finish (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : ((m:ℝ)-1)^2 ≤ n)
    (hV : ∀ j ∈ J n, ∀ r, MemLp (fun x => V x j r) 2 μ)
    (hE : ∀ j ∈ J n, ∀ r, en μ (fun x => V x j r) = en μ (fun x => V x j 0))
    (hY : ∀ r, en μ (fun x => Y n (V x) r) = en μ (fun x => Y n (V x) 0)) :
    let y := fun x => Y n (V x) 0
    let b := fun x => avg n m (V x)
    let d := fun x => cor n m (V x)
    let e := fun x => y x - b x - d x
    MemLp y 2 μ ∧ MemLp b 2 μ ∧ MemLp d 2 μ ∧ MemLp e 2 μ ∧
    en μ e ≤ sumE μ n V ∧ en μ b + en μ d ≤ 9*en μ y + 2*sumE μ n V ∧
    en μ y ≤ 3*(en μ b + en μ d + sumE μ n V) := by
  intro y b d e
  have hy (l : ℤ) : MemLp (fun x => Y n (V x) l) 2 μ :=
    memLp_finsetSum _ (fun j hj => hV j hj l)
  let f := fun i : ℕ => fun x => Y n (V x) i
  have hf : ∀ i ∈ range m, MemLp (f i) 2 μ := fun i _ => hy _
  have hb : MemLp b 2 μ := lpMean _ _ f hf
  have hB : en μ b ≤ en μ y := by
    apply (enMean _ _ hm (card_range m) f hf).trans
    dsimp only [f]
    have hm' : (m:ℝ) ≠ 0 := by positivity
    simp_rw [hY]
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ hm']
  let g := fun l : ℕ => fun x => err n (V x) l
  have hg : ∀ l ∈ range m, MemLp (g l) 2 μ := fun l _ => (err_step hn hV hE l).1
  have eq : e = fun x => ∑ l ∈ range m, w m l * g l x := funext fun x => residual hn hm (V x)
  have he : MemLp e 2 μ := by
    rw [eq];exact memLp_finsetSum _ fun i hi => (hg i hi).const_mul _
  have hE' : en μ e ≤ sumE μ n V := by
    rw [eq]
    apply (multi _ _ g wpos hg).trans
    have hw : 0 ≤ ∑ l ∈ range m, w m l := sum_nonneg wpos
    let B := 4 * sumE μ n V / (n:ℝ)
    have hle : (∑ i ∈ range m, w m i * en μ (g i)) ≤ (∑ i ∈ range m, w m i)*B := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (err_step hn hV hE i).2 (wpos _ hi)
    apply (mul_le_mul_of_nonneg_left hle hw).trans
    rw [weights hm,← mul_assoc,← pow_two]
    have hn' : 0 < (n:ℝ) := by positivity
    have hpos : 0 ≤ sumE μ n V := sum_nonneg fun _ _ => en_nn _
    unfold B
    rw [← mul_div_assoc,div_le_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_right hs hpos]
  have hh := three (hy 0) hb he hB hE'
  change MemLp (fun x => y x - b x - e x) 2 μ ∧ _ at hh
  have ed : (fun x => y x - b x - e x) = d := by funext x; unfold e;ring
  dsimp only [y] at ed
  dsimp only [y] at hh
  rw [ed] at hh
  exact ⟨hy 0,hb,hh.1,he,hE',hh.2⟩

end L2
open Dyadic

def adr {d : ℕ} (a : ℝ) (r : ℤ) (p : Fin d) : ℝ :=
  -((r:ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi))

def sh {d : ℕ} (a : ℝ) (r : ℤ) (x : Rn d) (p : Fin d) : ℝ :=
  x p - (r:ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)

variable {d : ℕ}

lemma sh0 (a : ℝ) (x : Rn d) : sh a 0 x = x := by funext i; simp [sh]
lemma sh1 (a : ℝ) (x : Rn d) (r : ℤ) : sh a 1 (sh a r x) = sh a (r+1) x := by
  funext i; unfold sh;push_cast;ring

lemma shEq (a : ℝ) (r : ℤ) (x : Rn d) : sh a r x = x + adr a r := by
  funext i; rfl

def E (f : Rn d → ℝ) := en (volume.restrict (B d)) f
lemma shE {f : Rn d → ℝ} (h : per f) (a : ℝ) (r : ℤ) :
    E (fun x => f (sh a r x)) = E f := by
  have hp : per (fun x => f x ^ 2) := fun x i => by dsimp only; rw [h]
  simp_rw [shEq]
  exact shift_integral hp _

def Orbit (a : ℝ) (V : ℕ → Rn d → Fin d → ℝ) (p : Fin d) (x : Rn d) (j : ℕ) (r : ℤ) :=
  V j (sh a r x) p

def EL (n : ℕ) (V : ℕ → Rn d → Fin d → ℝ) (p : Fin d) :=
  ∑ j ∈ J n, E (fun x => V j x p)
def LP (f : Rn d → ℝ) := MemLp f 2 (volume.restrict (B d))

lemma coord (hn : 1 ≤ n) (V : ℕ → Rn d → Fin d → ℝ)
    (hp : ∀ j ∈ J n, ∀ p, per (fun x => V j x p))
    (hl : ∀ j ∈ J n, ∀ p, LP (fun x => V j x p)) (a : ℝ) (p : Fin d) :
    let m := Nat.sqrt n+1
    let y := fun x => ∑ j ∈ J n, V j x p
    let b := fun x => avg n m (Orbit a V p x)
    let c := fun x => cor n m (Orbit a V p x)
    let e := fun x => y x - b x - c x
    LP y ∧ LP b ∧ LP c ∧ LP e ∧
    E e ≤ EL n V p ∧ E b + E c ≤ 9*E y + 2*EL n V p ∧
    E y ≤ 3*(E b + E c + EL n V p) := by
  intro m y b c e
  let F := Orbit a V p
  have h0 (j : ℕ) (x) : F x j 0 = V j x p := by simp [F,Orbit,sh0]
  have hv (j) (hj : j ∈ J n) (r : ℤ) : LP (fun x => F x j r) := by
    dsimp only [F,Orbit]
    simp_rw [shEq]
    exact shift_lp (hp j hj p) (hl j hj p) _
  have he (j) (hj : j ∈ J n) (r : ℤ) : E (fun x => F x j r) = E (fun x => F x j 0) := by
    simp_rw [h0]
    exact shE (hp j hj p) a r
  have hY (r : ℤ) : E (fun x => Y n (F x) r) = E (fun x => Y n (F x) 0) := by
    have hpy : per y := by
      intro x i
      exact sum_congr rfl fun j hj => hp j hj p x i
    dsimp only [Y]
    simp_rw [h0]
    exact shE hpy a r
  have hm : ((m:ℝ)-1)^2 ≤ n := by
    unfold m
    push_cast
    rw [add_sub_cancel_right,pow_two]
    exact_mod_cast Nat.sqrt_le n
  have h := finish (μ := volume.restrict (B d)) (V := F) hn (m := m) (by unfold m;omega) hm hv he hY
  have eq : (fun x => Y n (F x) 0) = y := by simp [Y,h0,y]
  have eq' : sumE (volume.restrict (B d)) n F = EL n V p := by simp [sumE,EL,E,h0]
  dsimp only at h
  rw [eq,eq'] at h
  have eqe : (fun x => Y n (F x) 0 - avg n m (F x) - cor n m (F x)) = e := by
    funext x
    rw [show Y n (F x) 0 = y x from congrFun eq x]
  rw [eqe] at h
  exact h

def cost (f : Rn d → Fin d → ℝ) :=
  ∫ x in B d, ∑ p : Fin d, (f x p)^2

lemma cost_eq {f : Rn d → Fin d → ℝ} (h : ∀ p, LP (fun x => f x p)) :
    cost f = ∑ p, E (fun x => f x p) :=
  integral_finsetSum _ fun p _ => (show MemLp _ 2 _ from h p).integrable_sq

lemma evaluate (hn : 1 ≤ n) (V : ℕ → Rn d → Fin d → ℝ)
    (hp : ∀ j ∈ J n, ∀ p, per (fun x => V j x p))
    (hl : ∀ j ∈ J n, ∀ p, LP (fun x => V j x p)) (a : ℝ) :
    let m := Nat.sqrt n+1
    let y := fun x p => ∑ j ∈ J n, V j x p
    let b := fun x p => avg n m (Orbit a V p x)
    let c := fun x p => cor n m (Orbit a V p x)
    let e := fun x p => y x p - b x p - c x p
    let A := ∑ p, EL n V p
    cost e ≤ A ∧ cost b + cost c ≤ 9*cost y + 2*A ∧ cost y ≤ 3*(cost b + cost c + A) := by
  intro m y b c e A
  have h := coord hn V hp hl a
  rw [cost_eq (f := y) (fun p => (h p).1), cost_eq (f := b) (fun p => (h p).2.1),
    cost_eq (f := c) (fun p => (h p).2.2.1), cost_eq (f := e) (fun p => (h p).2.2.2.1)]
  unfold A
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact ⟨sum_le_sum fun p _ => (h p).2.2.2.2.1,
    sum_le_sum fun p _ => (h p).2.2.2.2.2.1,
    sum_le_sum fun p _ => (h p).2.2.2.2.2.2⟩

lemma diagonal (V : ℕ → Rn d → Fin d → ℝ)
    (hl : ∀ j ∈ J n, ∀ p, LP (fun x => V j x p)) :
    (∫ x in B d, ∑ j ∈ J n, ∑ p, (V j x p)^2) = ∑ p, EL n V p := by
  unfold EL
  rw [sum_comm]
  have hint : ∀ j ∈ J n, Integrable (fun x => ∑ p, (V j x p)^2) (volume.restrict (B d)) :=
    fun j hj => integrable_finsetSum _ fun p _ => (show MemLp _ 2 _ from hl j hj p).integrable_sq
  rw [integral_finsetSum _ hint]
  exact sum_congr rfl fun j hj => cost_eq (hl j hj)

lemma factor (u v : ℝ) : (Real.exp (u/2)*v)^2 = v^2 * Real.exp u := by
  rw [mul_pow,pow_two,← Real.exp_add,add_halves]
  ring

lemma weighted (J₀ : Finset ℕ) (Φ : Rn d → ℝ) (U : ℕ → Rn d → Fin d → ℝ) (s : ℝ)
    (hf : per Φ) (hf' : AEStronglyMeasurable Φ (volume.restrict (B d)))
    (hbd : ∃ M, ∀ x ∈ B d, Φ x ≤ M) (hs : 0 ≤ s)
    (hU : ∀ j ∈ J₀, ∀ p, per (fun x => U j x p))
    (hu : ∀ j ∈ J₀, ∀ p, LP (fun x => U j x p)) :
    let V := fun j x p => Real.exp (s*Φ x/2) * U j x p
    (∀ j ∈ J₀, ∀ p, per (fun x => V j x p)) ∧ (∀ j ∈ J₀, ∀ p, LP (fun x => V j x p)) := by
  intro V
  have he : MemLp (fun x => Real.exp (s*Φ x/2)) ⊤ (volume.restrict (B d)) := by
    obtain ⟨M,hM⟩ := hbd
    have h : Continuous (fun x => Real.exp (s*x/2)) := by fun_prop
    apply memLp_top_of_bound (h.comp_aestronglyMeasurable hf') (Real.exp (s*M/2))
    filter_upwards [ae_restrict_mem (show MeasurableSet (B d) from measurableSet_Icc)] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [hM x hx])
  constructor
  · intro j hj p x i
    dsimp only [V]
    have h' : U j (Dyadic.τ i 1 x) p = U j x p := hU _ hj _ x i
    rw [h',hf]
  · exact fun j hj p => he.fun_mul (hu j hj p)

lemma result (hn : 1 ≤ n) (Φ : Rn d → ℝ) (U : ℕ → Rn d → Fin d → ℝ) (s a : ℝ)
    (hf : per Φ) (hf' : AEStronglyMeasurable Φ (volume.restrict (B d)))
    (hbd : ∃ M, ∀ x ∈ B d, Φ x ≤ M) (hs : 0 ≤ s)
    (hU : ∀ j ∈ J n, ∀ p, per (fun x => U j x p))
    (hu : ∀ j ∈ J n, ∀ p, LP (fun x => U j x p)) :
    let B := B d
    let J := J n
let A : (Fin d → ℝ) → ℝ := fun x => ∑ j ∈ J, ∑ p : Fin d, (U j x p)^2
let H : (Fin d → ℝ) → ℝ := fun x => ∑ p : Fin d, (∑ j ∈ J, U j x p)^2
let T := fun (s : ℝ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let m := Nat.sqrt n + 1
let τ := fun (r : ℤ) (x : Fin d → ℝ) (p : Fin d) =>
  x p - (r:ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)
let V := fun (j : ℕ) (x : Fin d → ℝ) (p : Fin d) =>
  Real.exp (s*Φ x/2)*U j x p
let Y₀ := fun x p => ∑ j ∈ J, V j x p
let R₀ := fun (j : ℕ) x p => V (j+1) x p - V j (τ 1 x) p
let B₀ := fun x p => (∑ l ∈ Finset.range m, Y₀ (τ (l:ℤ) x) p)/(m:ℝ)
let D₀ := fun x p => ∑ l ∈ Finset.range m,
  (((m:ℝ)-1-l)/(m:ℝ)) * ∑ j ∈ Finset.Ico 1 n,
    (R₀ j (τ (l:ℤ) x) p -
    (((n:ℝ)-j)/(n:ℝ))*R₀ j (τ ((l:ℤ)-j) x) p -
    ((j:ℝ)/(n:ℝ))*R₀ j (τ ((l:ℤ)+n-j) x) p)
let cost := fun f : (Fin d → ℝ) → Fin d → ℝ =>
  ∫ x in B, ∑ p : Fin d, (f x p)^2
cost (fun x p => Y₀ x p-B₀ x p-D₀ x p) ≤ T s A ∧
cost B₀ + cost D₀ ≤ 9*T s H + 2*T s A ∧
T s H ≤ 3*(cost B₀+cost D₀+T s A) := by
  intro B₀' J₀ A H₀ T m τ V Y₀ R₀ B₀ D₀ cost₀
  obtain ⟨hp,hl⟩ := weighted (J n) Φ U s hf hf' hbd hs hU hu
  have h := evaluate hn V hp hl a
  have ha : T s A = ∑ p, EL n V p := by
    rw [← diagonal V hl]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [A,V,J₀]
    simp only [factor,sum_mul]
  have ht : T s H₀ = cost Y₀ := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [Y₀,V,H₀,J₀]
    rw [sum_mul]
    exact sum_congr rfl fun p _ => by rw [← mul_sum,factor]
  have hr : ∀ j x r p, R₀ j (τ r x) p = R (Orbit a V p x) j r := by
    intro j x r p
    change V (j+1) (sh a r x) p - V j (sh a 1 (sh a r x)) p = _
    rw [sh1]
    rfl
  have hc : D₀ = fun x p => cor n m (Orbit a V p x) := by
    funext x p
    dsimp only [D₀]
    simp_rw [hr]
    rfl
  rw [ha,ht,hc]
  exact h

end Drift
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


theorem Conjectures.TriangleLogSaving.Zi09 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
let n := K-2
let m := Nat.sqrt n + 1
let τ := fun (r : ℤ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) =>
  x p - (r:ℝ)*a*Real.log (p.val:ℝ)/(2*Real.pi)
let V := fun (j : ℕ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) =>
  Real.exp (s*Φ x/2)*U j x p
let Y₀ := fun x p => ∑ j ∈ J, V j x p
let R₀ := fun (j : ℕ) x p => V (j+1) x p - V j (τ 1 x) p
let B₀ := fun x p => (∑ l ∈ Finset.range m, Y₀ (τ (l:ℤ) x) p)/(m:ℝ)
let D₀ := fun x p => ∑ l ∈ Finset.range m,
  (((m:ℝ)-1-l)/(m:ℝ)) * ∑ j ∈ Finset.Ico 1 n,
    (R₀ j (τ (l:ℤ) x) p -
    (((n:ℝ)-j)/(n:ℝ))*R₀ j (τ ((l:ℤ)-j) x) p -
    ((j:ℝ)/(n:ℝ))*R₀ j (τ ((l:ℤ)+n-j) x) p)
let cost := fun f : (Fin (K+1) → ℝ) → Fin (K+1) → ℝ =>
  ∫ x in B, ∑ p : Fin (K+1), (f x p)^2
cost (fun x p => Y₀ x p-B₀ x p-D₀ x p) ≤ T s A ∧
cost B₀ + cost D₀ ≤ 9*T s H + 2*T s A ∧
T s H ≤ 3*(cost B₀+cost D₀+T s A)) := by
  obtain ⟨K₀,hK₀,hgt⟩ := Spin.highWindow
  refine ⟨K₀,hK₀,?_⟩
  intro K t hK ht l hw G _ hg θ v a R e F Y g L J c h w W X Φ B D U weak A H T hweak s hs _
  have hl : 4 ≤ L := hgt K t hK ht hw G hg
  have hpk := Spin.packY (K := K) (G := G) ht hw hg hl
  have hbd : ∃ M : ℝ, ∀ x ∈ B, Φ x ≤ M :=
    Spin.box_bound hpk w (Spin.weight_bound hl a c) J
  have hmeas : AEStronglyMeasurable Φ (volume.restrict B) :=
    (memLp_finsetSum J (fun j hj => (hweak j hj).1)).aestronglyMeasurable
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
  have hΦ : Dyadic.per Φ := by
    intro x q
    exact Finset.sum_congr rfl fun j _ => hX j x q
  have hU : ∀ j ∈ J, ∀ p, Dyadic.per (fun x => U j x p) :=
    fun j _ p => Dyadic.per_D (hX j) p
  have hn : 1 ≤ K-2 := by omega
  exact Drift.result hn Φ U s a hΦ hmeas hbd hs hU (fun j hj p => ((hweak j hj).2 p).1)
