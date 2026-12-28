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

open MeasureTheory Filter Finset

private lemma exp_truncated (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ m) :
    (∑ r ∈ range (2*m+1), x^r / (Nat.factorial r:ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤ 2 * (∑ r ∈ range (2*m+1), x^r / (Nat.factorial r:ℝ)) := by
  let a := fun r : ℕ => x^r / (Nat.factorial r:ℝ)
  have ha : ∀ r, 0 ≤ a r := by intro r; unfold a; positivity
  have hs : HasSum a (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  refine ⟨Real.sum_le_exp_of_nonneg hx _, ?_⟩
  have half (r : ℕ) (hr : 2*m ≤ r) : 2 * a (r+1) ≤ a r := by
    have hr' : (2:ℝ)*m ≤ r := by exact_mod_cast hr
    have e : ((r:ℝ)+1) * a (r+1) = x * a r := by
      unfold a
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have := Nat.factorial_pos r
      field_simp
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
    rw [mul_left_comm, e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (ha _)
  have h (r : ℕ) (hr : 2*m ≤ r) :
      (∑ k ∈ range (r+1), a k) + a r ≤ 2 * ∑ k ∈ range (2*m+1), a k := by
    induction r, hr using Nat.le_induction with
    | base =>
      have h0 : 0 ≤ ∑ k ∈ range (2*m), a k := sum_nonneg fun k _ => ha k
      rw [sum_range_succ]
      linarith
    | succ r hr ih =>
      rw [sum_range_succ _ (r+1)]
      linarith [half r hr]
  apply le_of_tendsto hs.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (2*m+1)] with n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (le_add_of_nonneg_right (ha r)).trans (h r (by omega))


namespace Dyadic
noncomputable section

def far (J : Finset ℕ) (Q : ℕ → ℕ → ℝ) := ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), Q j k
def diag (J : Finset ℕ) (Q : ℕ → ℕ → ℝ) := ∑ j ∈ J, Q j j
def whole (J : Finset ℕ) (Q : ℕ → ℕ → ℝ) := ∑ j ∈ J, ∑ k ∈ J, Q j k

lemma band (J : Finset ℕ) (Q : ℕ → ℕ → ℝ)
    (hp : ∀ j ∈ J, 0 ≤ Q j j) (hs : ∀ j k, Q j k = Q k j)
    (hc : ∀ j ∈ J, ∀ k ∈ J, ∀ s : ℝ, |s| = 1 → s * (2 * Q j k) ≤ Q j j + Q k k) :
    2 * far J Q ≤ whole J Q + diag J Q ∧ whole J Q ≤ 3 * diag J Q + 2 * far J Q := by
  classical
  let adj : ℕ → ℕ → Prop := fun j k : ℕ => j+1 = k ∨ k+1 = j
  let E := fun j k => if adj j k then Q j k else 0
  let A := fun j k => if adj j k then Q j j else 0
  let L := fun j k => if j+1 < k then Q j k else 0
  let D := fun j k => if j = k then Q j k else 0
  have ha : whole J A ≤ 2 * diag J Q := by
    unfold whole diag
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hc0 : (J.filter (adj j)).card ≤ 2 := by
      apply le_trans (b := ({j-1,j+1} : Finset ℕ).card)
      · apply card_le_card
        intro i hi
        have hh := (mem_filter.mp hi).2
        dsimp [adj] at hh
        simp only [mem_insert, mem_singleton]
        omega
      · exact le_of_eq (card_pair (by omega : j-1 ≠ j+1))
    dsimp only [A]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc0) (hp j hj)
  have he (s : ℝ) (hsg : |s| = 1) : s * whole J E ≤ 2 * diag J Q := by
    have hh : s * (2 * whole J E) ≤ whole J A + whole J A := by
      calc
        _ ≤ ∑ j ∈ J, ∑ k ∈ J, (A j k + A k j) := by
          unfold whole
          simp only [mul_sum]
          refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
          have hre : adj k j ↔ adj j k := or_comm
          dsimp only [A, E]
          simp only [hre]
          by_cases had : adj j k
          · simpa only [ite_eq_left had] using hc j hj k hk s hsg
          · simp [had]
        _ = _ := by
          simp only [sum_add_distrib, whole]
          rw [sum_comm (f := fun j k => A k j)]
    linarith
  have hD : whole J D = diag J Q := by
    exact sum_congr rfl fun j hj => sum_ite_eq_of_mem J j (Q j) hj
  have hL : whole J L = far J Q := by simp only [whole, far, L, sum_filter]
  have hQ : whole J Q = whole J D + whole J E + whole J L + whole J L := by
    have e : ∀ j k, Q j k = D j k + E j k + L j k + L k j := by
      intro j k
      dsimp only [D, E, L, adj]
      by_cases h : j = k
      · subst k; simp
      by_cases h1 : j+1 = k ∨ k+1 = j
      · rw [ite_eq_right h, ite_eq_left h1, ite_eq_right (by omega : ¬ j+1 < k), ite_eq_right (by omega : ¬ k+1 < j)]
        ring
      rw [ite_eq_right h, ite_eq_right h1]
      by_cases h2 : j+1 < k
      · rw [ite_eq_left h2, ite_eq_right (by omega : ¬ k+1 < j)]
        ring
      rw [ite_eq_right h2, ite_eq_left (by omega : k+1 < j), hs k j]
      ring
    have hl : (∑ j ∈ J, ∑ k ∈ J, L k j) = whole J L := sum_comm
    calc
      _ = ∑ j ∈ J, ∑ k ∈ J, (D j k + E j k + L j k + L k j) :=
        sum_congr rfl fun j _ => sum_congr rfl fun k _ => e j k
      _ = _ := by
        simp only [sum_add_distrib, hl]
        rfl
  rw [hD,hL] at hQ
  constructor <;> linarith [he 1 (by norm_num), he (-1) (by norm_num)]

end
end Dyadic

namespace Grid

lemma usable {d m : ℕ} {b : ℝ} {Φ V : (Fin d → ℝ) → ℝ}
    (hmeas : AEStronglyMeasurable Φ (volume.restrict (Set.Icc 0 1)))
    (hbd : ∀ x ∈ Set.Icc 0 1, 0 ≤ Φ x ∧ Φ x ≤ (m:ℝ)*b)
    (hv : IntegrableOn V (Set.Icc 0 1)) {Q : ℝ → ℝ} (hq : Continuous Q) :
    IntegrableOn (fun x => V x * Q (Φ x)) (Set.Icc 0 1) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 ((m:ℝ)*b)) hq.continuousOn
  refine Integrable.mul_bdd hv (hq.comp_aestronglyMeasurable hmeas) (c := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC _ (hbd x hx)

lemma bridge : (∀ (d : ℕ) (b : ℝ) (m : ℕ), 0 < b → 1 ≤ m →
let B := Set.Icc (0:(Fin d → ℝ)) 1
∀ Φ f g : (Fin d → ℝ) → ℝ, AEStronglyMeasurable Φ (volume.restrict B) →
(∀ x ∈ B, 0 ≤ Φ x ∧ Φ x ≤ (m:ℝ)*b) →
MeasureTheory.IntegrableOn f B → MeasureTheory.IntegrableOn g B →
(∀ x ∈ B, 0 ≤ f x ∧ 0 ≤ g x) →
let P := fun (m q : ℕ) (x : Fin d → ℝ) =>
  ∑ r ∈ Finset.range (2*m+1), (((q:ℝ)*Φ x/((m:ℝ)*b))^r)/(Nat.factorial r:ℝ)
let T := fun (s : ℝ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let M := fun (q : ℕ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * P m q x
let full := fun c : ℝ => ∀ s : ℝ, 0 ≤ s → s ≤ 1/b → T s f ≤ c*T s g
let grid := fun c : ℝ => ∀ q : ℕ, q ≤ m → M q f ≤ c*M q g
∀ c : ℝ, 0 ≤ c →
  (full c → grid (2*c)) ∧ (grid c → full (2*Real.exp 1*c))) := by
  intro d b m hb hm B Φ f g hΦ hbd hf hg hfg P T M full grid c hc
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmb : 0 < (m:ℝ)*b := by positivity
  have hmeas : MeasurableSet B := measurableSet_Icc
  let s₀ := fun q : ℕ => (q:ℝ)/((m:ℝ)*b)
  have hs₀ (q : ℕ) (hq : q ≤ m) : 0 ≤ s₀ q ∧ s₀ q ≤ 1/b := by
    have hq' : (q:ℝ) ≤ m := by exact_mod_cast hq
    unfold s₀
    exact ⟨by positivity, (div_le_div_iff₀ hmb hb).mpr (by nlinarith)⟩
  have hcont (q : ℕ) {V} (hv : IntegrableOn V B) :
      IntegrableOn (fun x => V x * P m q x) B := by
    exact usable hΦ hbd hv (Q := fun v => ∑ r ∈ range (2*m+1),
      ((q:ℝ)*v/((m:ℝ)*b))^r/(Nat.factorial r:ℝ)) (by fun_prop)
  have hexp (s : ℝ) {V} (hv : IntegrableOn V B) :
      IntegrableOn (fun x => V x * Real.exp (s*Φ x)) B :=
    usable hΦ hbd hv (Q := fun v => Real.exp (s*v)) (by fun_prop)
  have hpair (q : ℕ) (hq : q ≤ m) (x) (hx : x ∈ B) :
      P m q x ≤ Real.exp (s₀ q * Φ x) ∧ Real.exp (s₀ q * Φ x) ≤ 2 * P m q x := by
    obtain ⟨h0,h1⟩ := hbd x hx
    have eq : s₀ q * Φ x = (q:ℝ)*Φ x/((m:ℝ)*b) := by unfold s₀; ring
    have hu : s₀ q * Φ x ≤ m := by
      calc
        _ ≤ 1/b * ((m:ℝ)*b) := mul_le_mul (hs₀ q hq).2 h1 h0 (by positivity)
        _ = _ := by field_simp
    have e := exp_truncated m _ (mul_nonneg (hs₀ q hq).1 h0) hu
    rw [eq] at e ⊢
    exact e
  have compare (V : (Fin d → ℝ) → ℝ) (hV : IntegrableOn V B)
      (hpos : ∀ x ∈ B, 0 ≤ V x) (q : ℕ) (hq : q ≤ m) :
      M q V ≤ T (s₀ q) V ∧ T (s₀ q) V ≤ 2 * M q V := by
    have hP := hcont q hV
    have hE := hexp (s₀ q) hV
    constructor
    · exact setIntegral_mono_on hP hE hmeas fun x hx =>
        mul_le_mul_of_nonneg_left (hpair q hq x hx).1 (hpos x hx)
    · unfold M
      rw [← integral_const_mul]
      apply setIntegral_mono_on hE (hP.const_mul 2) hmeas
      intro x hx
      change V x * Real.exp (s₀ q * Φ x) ≤ 2 * (V x * P m q x)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hpair q hq x hx).2 (hpos x hx)
  have hfp := fun x hx => (hfg x hx).1
  have hgp := fun x hx => (hfg x hx).2
  constructor
  · intro h q hq
    calc
      _ ≤ T (s₀ q) f := (compare f hf hfp q hq).1
      _ ≤ c * T (s₀ q) g := h _ (hs₀ q hq).1 (hs₀ q hq).2
      _ ≤ c * (2 * M q g) := mul_le_mul_of_nonneg_left (compare g hg hgp q hq).2 hc
      _ = _ := by ring
  · intro h s hs hu
    let q := ⌊s*((m:ℝ)*b)⌋₊
    have hq : q ≤ m := by
      apply Nat.floor_le_of_le
      calc
        _ ≤ 1/b * ((m:ℝ)*b) := mul_le_mul_of_nonneg_right hu hmb.le
        _ = _ := by field_simp
    have hs1 : s₀ q ≤ s := (div_le_iff₀ hmb).mpr (Nat.floor_le (by positivity))
    have hsc : T s f ≤ Real.exp 1 * T (s₀ q) f := by
      unfold T
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hexp s hf)
        ((hexp (s₀ q) hf).const_mul _) hmeas
      intro x hx
      change f x * Real.exp (s * Φ x) ≤ Real.exp 1 * (f x * Real.exp (s₀ q * Φ x))
      rw [mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (hfp x hx)
      apply Real.exp_le_exp.mpr
      have hl : s * ((m:ℝ)*b) < (q:ℝ) + 1 := Nat.lt_floor_add_one _
      have he : s₀ q * ((m:ℝ)*b) = q := div_mul_cancel₀ _ hmb.ne'
      have hk := mul_le_mul_of_nonneg_left (hbd x hx).2 (sub_nonneg.mpr hs1)
      nlinarith
    have hgc : T (s₀ q) g ≤ T s g := by
      apply setIntegral_mono_on (hexp (s₀ q) hg)
        (hexp s hg) hmeas
      intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hs1 (hbd x hx).1)) (hgp x hx)
    calc
      _ ≤ Real.exp 1 * T (s₀ q) f := hsc
      _ ≤ Real.exp 1 * (2 * M q f) := by
        exact mul_le_mul_of_nonneg_left (compare f hf hfp q hq).2 (Real.exp_pos _).le
      _ = (Real.exp 1 * 2) * M q f := by ring
      _ ≤ (Real.exp 1 * 2) * (c * M q g) := mul_le_mul_of_nonneg_left (h _ hq) (by positivity)
      _ = 2 * Real.exp 1 * c * M q g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((compare g hg hgp q hq).1.trans hgc) (by positivity)

lemma gram (d : ℕ) (J : Finset ℕ) (v : ℕ → Fin d → ℝ) :
    let D := ∑ j ∈ J, ∑ p, (v j p)^2
    let H := ∑ p, (∑ j ∈ J, v j p)^2
    let R := ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), ∑ p, v j p * v k p
    2*R ≤ H+D ∧ H ≤ 3*D + 2*R := by
  intro D H R
  let Q := fun j k => ∑ p, v j p*v k p
  have he : Dyadic.whole J Q = H := by
    dsimp only [Dyadic.whole,Q,H]
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
  have hd : Dyadic.diag J Q = D := by simp [Dyadic.diag,Q,D,pow_two]
  rw [← he,← hd]
  apply Dyadic.band
  · exact fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  · intro j k; exact sum_congr rfl fun p _ => mul_comm _ _
  intro j _ k _ s hs
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at hs
    rw [hs];nlinarith [sq_nonneg (v j p-v k p)]
  · rw [abs_of_nonpos h] at hs
    rw [show s = -1 by linarith];nlinarith [sq_nonneg (v j p+v k p)]

lemma close (d : ℕ) (J : Finset ℕ) (b : ℝ) (hb : 0 < b)
    (Φ : (Fin d → ℝ) → ℝ) (U : ℕ → (Fin d → ℝ) → Fin d → ℝ) :
    let B := Set.Icc (0:Fin d → ℝ) 1
    AEStronglyMeasurable Φ (volume.restrict B) →
    (∀ x ∈ B, 0 ≤ Φ x) →
    (∃ M : ℝ, ∀ x ∈ B, Φ x ≤ M) →
    (∀ j ∈ J, ∀ p, MemLp (fun x => U j x p) 2 (volume.restrict B)) →
let A : (Fin d → ℝ) → ℝ := fun x => ∑ j ∈ J, ∑ p : Fin d, (U j x p)^2
let H : (Fin d → ℝ) → ℝ := fun x => ∑ p : Fin d, (∑ j ∈ J, U j x p)^2
let Rfar := fun x => ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k),
  ∑ p : Fin d, U j x p * U k x p
let P := fun (m q : ℕ) (x : Fin d → ℝ) =>
  ∑ r ∈ Finset.range (2*m+1), (((q:ℝ)*Φ x/((m:ℝ)*b))^r)/(Nat.factorial r:ℝ)
let M := fun (m q : ℕ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * P m q x
let T := fun (s : ℝ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let cap := fun m : ℕ => 1 ≤ m ∧ ∀ x ∈ B, Φ x ≤ (m:ℝ)*b
let G := fun (m : ℕ) (c : ℝ) => ∀ q : ℕ, q ≤ m → M m q Rfar ≤ c*M m q A
let Z := fun c : ℝ => ∀ s : ℝ, 0 ≤ s → s ≤ 1/b →
  MeasureTheory.IntegrableOn (fun x => Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => H x*Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => A x*Real.exp (s*Φ x)) B ∧
  T s H ≤ c*T s A
(∃ m : ℕ, cap m) ∧
  ∀ (m : ℕ), cap m → ∀ c : ℝ, 0 ≤ c →
    (Z c → G m (c+1)) ∧ (G m c → Z (2*Real.exp 1*(3+2*c))) := by
  intro B hΦ h0 hbd hu A H R P M T cap G Z
  have ha : IntegrableOn A B :=
    integrable_finsetSum J fun j hj => integrable_finsetSum univ fun p _ => (hu j hj p).integrable_sq
  have hh : IntegrableOn H B := integrable_finsetSum univ fun p _ =>
    (memLp_finsetSum J (fun j hj => hu j hj p)).integrable_sq
  have hr : IntegrableOn R B := by
    refine integrable_finsetSum J (fun j hj => integrable_finsetSum _ (fun k hk =>
      integrable_finsetSum univ (fun p _ => ?_)))
    exact (hu j hj p).integrable_mul (hu k (mem_filter.mp hk).1 p)
  have hpos (x) (_ : x ∈ B) : 0 ≤ H x ∧ 0 ≤ A x :=
    ⟨sum_nonneg fun _ _ => sq_nonneg _,sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _⟩
  constructor
  · obtain ⟨L,hL⟩ := hbd
    obtain ⟨m,hm⟩ := exists_nat_gt (L/b)
    refine ⟨m+1,by omega,?_⟩
    intro x hx
    have e := (div_lt_iff₀ hb).mp hm
    push_cast
    linarith [hL x hx]
  intro m hm c hc
  have hbd' := fun x hx => And.intro (h0 x hx) (hm.2 x hx)
  have eh (q : ℕ) {V} (hv : IntegrableOn V B) :
      IntegrableOn (fun x => V x * P m q x) B :=
    usable hΦ hbd' hv (Q := fun v => ∑ r ∈ range (2*m+1),
      ((q:ℝ)*v/((m:ℝ)*b))^r/(Nat.factorial r:ℝ)) (by fun_prop)
  have ep (q : ℕ) (x) (hx : x ∈ B) : 0 ≤ P m q x := by
    apply sum_nonneg
    intro i _
    have hnn := h0 x hx
    positivity
  have wh (q : ℕ) : 2 * M m q R ≤ M m q H + M m q A ∧
      M m q H ≤ 3 * M m q A + 2 * M m q R := by
    have h1 := eh q hr
    have h2 := eh q hh
    have h3 := eh q ha
    unfold M
    rw [← integral_const_mul,← integral_add h2 h3,← integral_const_mul,← integral_add
      (h3.const_mul (3:ℝ)) (h1.const_mul (2:ℝ))]
    constructor
    · apply setIntegral_mono_on (h1.const_mul _) (h2.add h3) measurableSet_Icc
      intro x hx
      have h' : 2*R x ≤ H x + A x := (gram d J (fun j => U j x)).1
      simp only [Pi.add_apply]
      linarith [mul_le_mul_of_nonneg_right h' (ep q x hx)]
    · apply setIntegral_mono_on h2 ((h3.const_mul _).add (h1.const_mul _)) measurableSet_Icc
      intro x hx
      have h' : H x ≤ 3*A x + 2*R x := (gram d J (fun j => U j x)).2
      simp only [Pi.add_apply]
      linarith [mul_le_mul_of_nonneg_right h' (ep q x hx)]
  have it (s : ℝ) {V} (hv : IntegrableOn V B) :
      IntegrableOn (fun x => V x * Real.exp (s*Φ x)) B :=
    usable hΦ hbd' hv (Q := fun v => Real.exp (s*v)) (by fun_prop)
  constructor
  · intro hz q hq
    have hh' : M m q H ≤ 2*c*M m q A :=
      (bridge d b m hb hm.1 Φ H A hΦ hbd' hh ha hpos c hc).1 (fun s hs hl => (hz s hs hl).2.2.2) q hq
    have hma : 0 ≤ M m q A := setIntegral_nonneg measurableSet_Icc fun x hx =>
      mul_nonneg (hpos x hx).2 (ep q x hx)
    linarith [(wh q).1]
  · intro h s hs hl
    have hi : IntegrableOn (fun x => Real.exp (s*Φ x)) B := by
      have hconst : IntegrableOn (fun _ => (1:ℝ)) B := continuousOn_const.integrableOn_Icc
      simpa only [one_mul] using it s hconst
    refine ⟨hi,it s hh,it s ha,?_⟩
    apply (bridge d b m hb hm.1 Φ H A hΦ hbd' hh ha hpos (3+2*c) (by positivity)).2 _ s hs hl
    intro q hq
    change M m q H ≤ (3+2*c)*M m q A
    linarith [(wh q).2,h q hq]

end Grid

theorem Conjectures.TriangleLogSaving.Zy06 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let b := Real.log K^2
let Rfar := fun x => ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k),
  ∑ p : Fin (K+1), U j x p * U k x p
let P := fun (m q : ℕ) (x : Fin (K+1) → ℝ) =>
  ∑ r ∈ Finset.range (2*m+1), (((q:ℝ)*Φ x/((m:ℝ)*b))^r)/(Nat.factorial r:ℝ)
let M := fun (m q : ℕ) (V : (Fin (K+1) → ℝ) → ℝ) => ∫ x in B, V x * P m q x
let T := fun (s : ℝ) (V : (Fin (K+1) → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let cap := fun m : ℕ => 1 ≤ m ∧ ∀ x ∈ B, Φ x ≤ (m:ℝ)*b
let G := fun (m : ℕ) (c : ℝ) => ∀ q : ℕ, q ≤ m → M m q Rfar ≤ c*M m q A
let Z := fun c : ℝ => ∀ s : ℝ, 0 ≤ s → s ≤ 1/b →
  MeasureTheory.IntegrableOn (fun x => Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => H x*Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => A x*Real.exp (s*Φ x)) B ∧
  T s H ≤ c*T s A
weak → (∃ m : ℕ, cap m) ∧
  ∀ (m : ℕ), cap m → ∀ c : ℝ, 0 ≤ c →
    (Z c → G m (c+1)) ∧ (G m c → Z (2*Real.exp 1*(3+2*c)))) := by
  obtain ⟨K₀,hK₀,hgt⟩ := Spin.highWindow
  refine ⟨K₀,hK₀,?_⟩
  intro K t hK ht l hw G _ hg θ v a R e F Y g L J c h w W X Φ B D U weak A H b Rfar P M T cap test Z hweak
  have hl : 4 ≤ L := hgt K t hK ht hw G hg
  have hpk := Spin.packY (K := K) (G := G) ht hw hg hl
  have hbd : ∃ M : ℝ, ∀ x ∈ B, Φ x ≤ M :=
    Spin.box_bound hpk w (Spin.weight_bound hl a c) J
  have hmeas : AEStronglyMeasurable Φ (volume.restrict B) :=
    (memLp_finsetSum J (fun j hj => (hweak j hj).1)).aestronglyMeasurable
  have hpos : ∀ x ∈ B, 0 ≤ Φ x := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hb : 0 < b := pow_pos (Real.log_pos hk) _
  exact Grid.close (K+1) J b hb Φ U hmeas hpos hbd (fun j hj p => ((hweak j hj).2 p).1)
