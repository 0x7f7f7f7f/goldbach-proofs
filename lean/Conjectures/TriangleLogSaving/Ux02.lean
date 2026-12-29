import Mathlib
import Conjectures.TriangleLogSaving.Ux01.Part6
noncomputable section
namespace Ux02PartA
open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof Ux01Proof Real HalfLog.Regular HalfLog.Modular
open ArithmeticFunction (moebius abs_moebius_le_one)
open Complex (I I_re I_im I_sq I_mul_I I_ne_zero)
open scoped Classical Real
private lemma kernel_norm_le_inv_sqrt {z:ℂ} (hz:0<z.im):‖kernel z‖≤ 3/sqrt z.im:=by
  by_cases h1:1≤ z.im
  · have hb:=kernel_bound 1 le_rfl hz;simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one] at hb
    rw [le_div_iff₀ (sqrt_pos.mpr hz)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg z.im,sq_sqrt hz.le]:sqrt z.im≤ z.im) (norm_nonneg _)).trans (by linarith)
  · push Not at h1;set y:ℝ:=z.im with hy_def;set w₀:ℂ:=I*(y:ℂ) with hw₀_def
    have hw₀:0<w₀.im:=by simp [hw₀_def,hz]
    have htn:∀ n:ℕ,‖Complex.exp ((π:ℂ)*I*((n:ℂ)+1)^2*z)‖=exp (-π*((n:ℝ)+1)^2*y):=fun n=>by
      rw [Complex.norm_exp];congr 1
      rw [show ((n:ℂ)+1)^2=((((n:ℝ)+1)^2:ℝ):ℂ) by push_cast;ring]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im];rw [← hy_def];ring
    have htw:∀ n:ℕ,Complex.exp ((π:ℂ)*I*((n:ℂ)+1)^2*w₀)=((exp (-π*((n:ℝ)+1)^2*y):ℝ):ℂ):=fun n=>by
      rw [Complex.ofReal_exp];congr 1;rw [hw₀_def];push_cast
      linear_combination (π:ℂ)*(((n:ℂ)+1)^2)*(y:ℂ)*I_mul_I
    have hlt:exp (-π*y)<1:=exp_lt_one_iff.mpr (by nlinarith [pi_pos])
    have hsr:Summable (fun n:ℕ=>exp (-π*((n:ℝ)+1)^2*y)):=
      Summable.of_nonneg_of_le (fun _=>(exp_pos _).le) (fun n=>by
        rw [← exp_nat_mul,← exp_add];apply exp_le_exp.mpr
        have:(1:ℝ)+(n:ℝ)≤ ((n:ℝ)+1)^2:=by nlinarith
        nlinarith [mul_pos pi_pos hz])
        ((summable_geometric_of_lt_one (exp_pos _).le hlt).mul_left (exp (-π*y)))
    have hle:‖kernel z‖≤ ‖kernel w₀‖:=by
      unfold kernel;rw [jacobiTheta_eq_tsum_nat hz,jacobiTheta_eq_tsum_nat hw₀,add_sub_cancel_left,add_sub_cancel_left,norm_mul,norm_mul]
      gcongr
      have h1':=norm_tsum_le_tsum_norm (f:=fun n:ℕ=>Complex.exp ((π:ℂ)*I*((n:ℂ)+1)^2*z)) (by simpa [htn] using hsr)
      simp_rw [htn] at h1'
      have h2':∑' n:ℕ,Complex.exp ((π:ℂ)*I*((n:ℂ)+1)^2*w₀)=(((∑' n:ℕ,exp (-π*((n:ℝ)+1)^2*y)):ℝ):ℂ):=by
        simp_rw [htw];exact (Complex.ofRealCLM.map_tsum hsr).symm
      rw [h2',Complex.norm_real,norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _=>(exp_pos _).le)];exact h1'
    have hinv:-1/w₀=I*((y⁻¹:ℝ):ℂ):=by
      rw [hw₀_def,div_eq_iff (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'))]
      have hc:((y⁻¹:ℝ):ℂ)*(y:ℂ)=1:=by rw [← Complex.ofReal_mul,inv_mul_cancel₀ hz.ne',Complex.ofReal_one]
      calc (-1:ℂ)=(I*I)*(((y⁻¹:ℝ):ℂ)*(y:ℂ)):=by rw [I_mul_I,hc,mul_one]
        _=_:=by ring
    have hti:‖jacobiTheta (-1/w₀)‖≤ 2:=(theta_high_bounds (w:=-1/w₀) (by rw [hinv];simp;exact (by norm_num:(2⁻¹:ℝ)≤ 1).trans ((one_le_inv₀ hz).mpr h1.le))).2
    have hfn:‖factor w₀‖=sqrt y:=by
      have hsq:‖factor w₀‖^2=y:=by
        rw [← norm_pow,factor_sq,hw₀_def,show -I*(I*(y:ℂ))=(y:ℂ) by linear_combination -(y:ℂ)*I_mul_I,
          Complex.norm_real,norm_eq_abs,abs_of_pos hz]
      nlinarith [norm_nonneg (factor w₀),sqrt_nonneg y,sq_sqrt hz.le]
    have htw0:‖jacobiTheta w₀‖≤ 2/sqrt y:=by
      rw [le_div_iff₀ (sqrt_pos.mpr hz),mul_comm,← hfn,← norm_mul,← theta_S hw₀];exact hti
    refine hle.trans ?_;unfold kernel
    have htri:‖jacobiTheta w₀ - 1‖≤ ‖jacobiTheta w₀‖+1:=by simpa using norm_sub_le (jacobiTheta w₀) 1
    have h1l:1≤ 1/sqrt y:=(one_le_div (sqrt_pos.mpr hz)).mpr (by simpa using sqrt_le_sqrt h1.le)
    linarith [show 2/sqrt y+1/sqrt y=3/sqrt y by ring]
private lemma kernel_deriv_small_im (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ z:ℂ,0<z.im→‖iteratedDeriv l kernel z‖*z.im^l*sqrt z.im≤ C:=by
  refine ⟨(l.factorial:ℝ)*3*2^(l+1),by positivity,fun z hz=>?_⟩
  have hr:0<z.im/2:=half_pos hz
  have hh:∀ w∈Metric.closedBall z (z.im/2),z.im/2≤ w.im:=fun w hw=>by
    have h:=(abs_le.mp (Complex.abs_im_le_norm (w - z))).1;rw [Complex.sub_im] at h;rw [Metric.mem_closedBall,dist_eq_norm] at hw;linarith
  have hc:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hr
    (kernel_diff.diffContOnCl_ball fun _ hw=>hr.trans_le (hh _ hw))
    (fun w hw=>(kernel_norm_le_inv_sqrt (hr.trans_le (hh w (Metric.sphere_subset_closedBall hw)))).trans
      (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hr) (sqrt_le_sqrt (hh w (Metric.sphere_subset_closedBall hw)))))
  have hs:sqrt z.im/sqrt (z.im/2)≤ 2:=by
    rw [div_le_iff₀ (sqrt_pos.mpr hr)];nlinarith [sq_sqrt hz.le,sq_sqrt hr.le,sqrt_nonneg z.im,sqrt_nonneg (z.im/2)]
  calc ‖iteratedDeriv l kernel z‖*z.im^l*sqrt z.im
      ≤ ((l.factorial:ℝ)*(3/sqrt (z.im/2))/(z.im/2)^l)*z.im^l*sqrt z.im:=by gcongr
    _=(l.factorial:ℝ)*3*2^l*(sqrt z.im/sqrt (z.im/2)):=by rw [div_pow];field_simp [pow_ne_zero l hz.ne',(sqrt_pos.mpr hr).ne']
    _≤ (l.factorial:ℝ)*3*2^l*2:=by gcongr
    _=_:=by rw [pow_succ];ring
private lemma waveDeriv_sharp_bound (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ z:ℂ,0<z.im→∀ x:ℝ,
      ‖waveDeriv l z x‖≤ C*(‖z‖/z.im)^l*z.im^(-(3/4:ℝ))*exp (-x):=by
  obtain ⟨C1,hC1,hb1⟩:=kernel_deriv_small_im l;obtain ⟨C2,hC2,hb2⟩:=kernel_deriv_bound 1 l le_rfl
  refine ⟨max C1 C2,lt_of_lt_of_le hC1 (le_max_left _ _),fun z hz x=>?_⟩
  set t:ℝ:=z.im*exp (2*x) with ht_def;have ht:0<t:=by positivity
  have hsi:(scale z x).im=t:=scale_im z x
  have hkt:‖iteratedDeriv l kernel (scale z x)‖*t^l*t^(3/4:ℝ)≤ max C1 C2:=by
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1:=hb1 (scale z x) (hsi.symm ▸ ht);rw [hsi] at h1
      have hp:t^(3/4:ℝ)≤ sqrt t:=by rw [sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (h1.trans (le_max_left _ _))
    · have h2:=hb2 (scale z x) (hsi.symm ▸ ht);rw [hsi,pow_add,pow_one] at h2
      have hp:t^(3/4:ℝ)≤ t:=(rpow_le_rpow_of_exponent_le ht1.le (by norm_num:(3/4:ℝ)≤ 1)).trans_eq (rpow_one t)
      exact (by linarith [mul_le_mul_of_nonneg_left hp (by positivity:0≤ ‖iteratedDeriv l kernel (scale z x)‖*t^l)] :
        _≤ ‖iteratedDeriv l kernel (scale z x)‖*(t*t^l)).trans (h2.trans (le_max_right _ _))
  have hei:exp (x/2)*exp (2*x)^l=(exp (2*x)^l*t^(3/4:ℝ))*z.im^(-(3/4:ℝ))*exp (-x):=by
    have ht34:t^(3/4:ℝ)=z.im^(3/4:ℝ)*exp (3*x/2):=by
      rw [ht_def,mul_rpow hz.le (exp_pos _).le,← exp_mul];congr 2;ring
    have hzc:z.im^(3/4:ℝ)*z.im^(-(3/4:ℝ))=1:=by rw [← rpow_add hz,add_neg_cancel,rpow_zero]
    have hec:exp (3*x/2)*exp (-x)=exp (x/2):=by rw [← exp_add];congr 1;ring
    rw [ht34];calc _=(exp (3*x/2)*exp (-x))*exp (2*x)^l*(z.im^(3/4:ℝ)*z.im^(-(3/4:ℝ))):=by rw [hec,hzc,mul_one]
      _=_:=by ring
  unfold waveDeriv
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _),norm_mul,norm_pow,
    show ‖scale z x‖=‖z‖*exp (2*x) by unfold scale;rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)],mul_pow]
  have hrew:exp (x/2)*(‖z‖^l*exp (2*x)^l*‖iteratedDeriv l kernel (scale z x)‖) =
      (‖iteratedDeriv l kernel (scale z x)‖*t^l*t^(3/4:ℝ))*(‖z‖/z.im)^l*z.im^(-(3/4:ℝ))*exp (-x):=by
    have hpd:(‖z‖/z.im)^l*z.im^l=‖z‖^l:=by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero l hz.ne')]
    calc _=(exp (x/2)*exp (2*x)^l)*‖z‖^l*‖iteratedDeriv l kernel (scale z x)‖:=by ring
      _=((exp (2*x)^l*t^(3/4:ℝ))*z.im^(-(3/4:ℝ))*exp (-x))*((‖z‖/z.im)^l*z.im^l)*‖iteratedDeriv l kernel (scale z x)‖:=by rw [hei,hpd]
      _=(‖iteratedDeriv l kernel (scale z x)‖*(z.im^l*exp (2*x)^l)*t^(3/4:ℝ))*(‖z‖/z.im)^l*z.im^(-(3/4:ℝ))*exp (-x):=by ring
      _=_:=by rw [show t^l=z.im^l*exp (2*x)^l by rw [ht_def,mul_pow]]
  rw [hrew];gcongr
private lemma factor_norm_sq (v:ℂ):‖factor v‖^2=‖v‖:=by
  rw [← norm_pow,factor_sq,norm_mul,norm_neg,Complex.norm_I,one_mul]
private lemma factor_norm_ge {v:ℂ} (hv:0<v.im):sqrt v.im≤ ‖factor v‖:=by
  have h1:sqrt v.im^2≤ ‖factor v‖^2:=by rw [sq_sqrt hv.le,factor_norm_sq];exact Complex.im_le_norm v
  nlinarith [sqrt_nonneg v.im,norm_nonneg (factor v)]
private lemma factor_norm_le {v:ℂ} (hv:0<v.im) (hva:|v.re|≤ v.im):‖factor v‖≤ 2*sqrt v.im:=by
  have hnv:‖v‖≤ 2*v.im:=by have h:=Complex.norm_le_abs_re_add_abs_im v;rw [abs_of_pos hv] at h;linarith
  have h1:‖factor v‖^2≤ (2*sqrt v.im)^2:=by rw [factor_norm_sq,mul_pow,sq_sqrt hv.le];linarith
  nlinarith [sqrt_nonneg v.im,norm_nonneg (factor v)]
private lemma hz_sqrt_rat {y:ℝ} (hy:0<y):(8*y*sqrt y)*(y^2)⁻¹=8*(sqrt y)⁻¹:=by
  field_simp [hy.ne',(sqrt_pos.mpr hy).ne'];exact sq_sqrt hy.le
private lemma K_cone_z_setup :
    ∃ a₁ a₂ d₁ Cc:ℝ,0<a₁∧0<a₂∧0<d₁∧0<Cc ∧
      (∀ v:ℂ,0<v.im→v.im≤ 1→|v.re|≤ v.im →
        ‖jacobiTheta (1+v)‖≤ a₂*exp (-π*(-1/v).im/4)/‖factor v‖ ∧
        d₁*exp (-2*π*(-1/v).im)≤ ‖hMod (1+v)‖) ∧
      ∀ z:ℂ,inFund z→z.im<3/4 →
        ∃ Yz:ℝ,1/(2*z.im)≤ Yz∧Yz≤ 1/z.im ∧
          a₁^3*exp (-3*π*Yz/4)/(8*z.im*sqrt z.im)≤ ‖jacobiTheta z‖^3 ∧
          d₁*exp (-2*π*Yz)≤ ‖hMod z‖∧‖deriv hMod z‖≤ Cc*(z.im^2)⁻¹*exp (-2*π*Yz):=by
  obtain ⟨a₁,a₂,_,_,d₁,_,ha₁,ha₂,_,_,hd₁,_,hcone⟩:=hMod_cone_exact
  obtain ⟨Cc,hCc,hdc⟩:=deriv_hMod_cone_bound
  refine ⟨a₁,a₂,d₁,Cc,ha₁,ha₂,hd₁,hCc,
    fun v hv hle hre=>⟨(hcone v hv hle hre).1.2,(hcone v hv hle hre).2.2.1⟩,fun z hz hzlo=>?_⟩
  have hzi:0<z.im:=hz.2.2
  obtain ⟨vz,hvi,hvr,hte,hhe,hde⟩:=cone_shift_both hzi ((inFund_cases hz).resolve_left (not_le.mpr hzlo)).2
  have hvp:0<vz.im:=hvi.symm ▸ hzi
  obtain ⟨⟨htl,_⟩,_,⟨hhl,_⟩⟩:=hcone vz hvp (by rw [hvi];linarith) hvr
  have hdu:=hdc vz hvp (by rw [hvi];linarith) hvr;rw [← hde,hvi] at hdu
  have hYb:=cone_inv_im hvp hvr;rw [hvi] at hYb
  have htl':a₁*exp (-π*(-1/vz).im/4)/(2*sqrt z.im)≤ ‖jacobiTheta z‖:=by
    rw [hte];exact (div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr (factor_ne hvp))
      (by rw [← hvi];exact factor_norm_le hvp hvr)).trans htl
  have ht3:a₁^3*exp (-3*π*(-1/vz).im/4)/(8*z.im*sqrt z.im)≤ ‖jacobiTheta z‖^3:=by
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) htl' 3)
    rw [div_pow,mul_pow,mul_pow,← exp_nat_mul,
      show sqrt z.im^3=z.im*sqrt z.im by rw [show (3:ℕ)=2+1 by rfl,pow_add,pow_one,sq_sqrt hzi.le],
      show (2:ℝ)^3=8 by norm_num]
    congr 1;· congr 2;push_cast;ring
    · ring
  exact ⟨(-1/vz).im,hYb.1,hYb.2,ht3,hhe.symm ▸ hhl,hdu⟩
private lemma K_bound_cone_high_sharp :
    ∃ C:ℝ,0<C∧∀ z τ:ℂ,inFund z→z.im<3/4→1≤ τ.im →
      (hMod τ).im=0→(hMod τ).re*(hMod z).re≤ 0→‖K τ z‖≤ C*exp (-π*τ.im):=by
  obtain ⟨a₁,_,_,Cc,ha₁,_,_,hCc,_,hsetup⟩:=K_cone_z_setup
  obtain ⟨e₁,_,he₁,_,hhigh⟩:=hMod_high_exact
  refine ⟨64*Cc/(π*a₁^3*e₁),by positivity,fun z τ hz hzlo hτhi him hopp=>?_⟩
  have hpi:=pi_pos;have hzi:0<z.im:=hz.2.2
  obtain ⟨Yz,hYl,_,ht3z,_,hdu⟩:=hsetup z hz hzlo
  have htτ:‖jacobiTheta τ‖^3≤ 8:=by
    have h2:=pow_le_pow_left₀ (norm_nonneg _) (theta_high_bounds (by linarith:1/2≤ τ.im)).2 3;norm_num at h2;exact h2
  have hhτ:e₁*exp (π*τ.im)≤ ‖hMod τ - hMod z‖:=((hhigh τ (by linarith)).1).trans (norm_sub_ge_of_opp_re him hopp).1
  have hdz:(sqrt z.im)⁻¹*exp (-5*π*Yz/4)≤ 1:=by
    have h1:exp (-5*π*Yz/4)≤ exp (-(1/z.im)):=exp_le_exp.mpr (by
      have h2:=mul_le_mul_of_nonneg_left hYl (by positivity:(0:ℝ)≤ 5*π/4)
      have h3:1/z.im≤ 5*π/(8*z.im):=by rw [div_le_div_iff₀ hzi (by positivity)];nlinarith [pi_gt_three]
      linarith [show 5*π/4*(1/(2*z.im))=5*π/(8*z.im) by ring,show 5*π/4*Yz=5*π*Yz/4 by ring])
    have h2:(sqrt z.im)⁻¹≤ 1/z.im:=by rw [one_div];exact inv_anti₀ hzi (by nlinarith [sq_sqrt hzi.le,sqrt_nonneg z.im])
    have h3:(1/z.im)*exp (-(1/z.im))≤ 1:=by rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)];linarith [add_one_le_exp (1/z.im)]
    exact (mul_le_mul h2 h1 (exp_pos _).le (by positivity)).trans h3
  rw [K_norm_eq,mul_div_assoc]
  refine (mul_le_mul (div_le_div₀ (by norm_num) htτ (by positivity) ht3z)
    (div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hdu hpi.le) (by positivity) hhτ) (by positivity) (by positivity)).trans ?_
  have hez:exp (-2*π*Yz)/exp (-3*π*Yz/4)=exp (-5*π*Yz/4):=by rw [← exp_sub];congr 1;ring
  have het:(exp (π*τ.im))⁻¹=exp (-π*τ.im):=by rw [← exp_neg];congr 1;ring
  have hs:(8/(a₁^3*exp (-3*π*Yz/4)/(8*z.im*sqrt z.im))) *
      ((Cc*(z.im^2)⁻¹*exp (-2*π*Yz)/π)/(e₁*exp (π*τ.im))) =
      (64*Cc/(π*a₁^3*e₁))*((sqrt z.im)⁻¹*exp (-5*π*Yz/4))*exp (-π*τ.im):=by
    rw [div_div_eq_mul_div,← hez,← het]
    calc _=(8*Cc/(π*a₁^3*e₁))*((8*z.im*sqrt z.im)*(z.im^2)⁻¹) *
            (exp (-2*π*Yz)/exp (-3*π*Yz/4))*(exp (π*τ.im))⁻¹:=by ring
      _=_:=by rw [hz_sqrt_rat hzi];ring
  rw [hs];calc _≤ (64*Cc/(π*a₁^3*e₁))*1*exp (-π*τ.im):=by gcongr
    _=_:=by ring
private lemma K_bound_cone_cone_ux02 :
    ∃ C:ℝ,0<C∧∀ z τ:ℂ,inFund z→z.im<3/4 →
      0<τ.im→τ.im≤ 1→(|τ.re - 1|≤ τ.im∨|τ.re+1|≤ τ.im) →
      (hMod τ).im=0→(hMod τ).re*(hMod z).re≤ 0 →
      ‖K τ z‖≤ C*(sqrt z.im)⁻¹*(τ.im*sqrt τ.im)⁻¹ ∧
      (τ.im≤ z.im/4→‖K τ z‖≤ C*(sqrt z.im)⁻¹*(τ.im*sqrt τ.im)⁻¹*exp (-(3*π/16)/τ.im)):=by
  obtain ⟨a₁,a₂,d₁,Cc,ha₁,ha₂,hd₁,hCc,hvbd,hsetup⟩:=K_cone_z_setup
  refine ⟨8*a₂^3*Cc/(π*a₁^3*d₁),by positivity,fun z τ hz hzlo hτ hτle hca him hopp=>?_⟩
  have hpi:=pi_pos;have hzi:0<z.im:=hz.2.2
  obtain ⟨Yz,_,hYh,ht3z,hhz,hdu⟩:=hsetup z hz hzlo
  obtain ⟨vτ,hvi,hvr,htτe,hhτe,_⟩:=cone_shift_both hτ hca
  have hvp:0<vτ.im:=hvi.symm ▸ hτ
  obtain ⟨htτu,hhτl⟩:=hvbd vτ hvp (hvi.symm ▸ hτle) hvr
  have hsep:=norm_sub_ge_of_opp_re him hopp
  have htτu':‖jacobiTheta τ‖≤ a₂*exp (-π*(-1/vτ).im/4)/sqrt τ.im:=by
    rw [htτe];exact htτu.trans (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hτ) (by rw [← hvi];exact factor_norm_ge hvp))
  have ht3τ:‖jacobiTheta τ‖^3≤ a₂^3*exp (-3*π*(-1/vτ).im/4)/(τ.im*sqrt τ.im):=by
    refine (pow_le_pow_left₀ (norm_nonneg _) htτu' 3).trans_eq ?_
    rw [div_pow,mul_pow,← exp_nat_mul,show sqrt τ.im^3=τ.im*sqrt τ.im by rw [show (3:ℕ)=2+1 by rfl,pow_add,pow_one,sq_sqrt hτ.le]]
    congr 2;push_cast;ring
  have hdl:d₁*exp (-2*π*min (-1/vτ).im Yz)≤ ‖hMod τ - hMod z‖:=by
    rcases le_total (-1/vτ).im Yz with hle | hle
    · rw [min_eq_left hle];exact (hhτe.symm ▸ hhτl).trans hsep.1
    · rw [min_eq_right hle];exact hhz.trans hsep.2.1
  have hbase:‖K τ z‖≤ (8*a₂^3*Cc/(π*a₁^3*d₁))*(sqrt z.im)⁻¹*(τ.im*sqrt τ.im)⁻¹ *
      exp (-(3*π/4)*|(-1/vτ).im - Yz|):=by
    rw [K_norm_eq,mul_div_assoc]
    refine (mul_le_mul (div_le_div₀ (by positivity) ht3τ (by positivity) ht3z)
      (div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hdu hpi.le) (by positivity) hdl) (by positivity) (by positivity)).trans ?_
    have hel:exp (-3*π*(-1/vτ).im/4)*exp (-2*π*Yz) /
        (exp (-3*π*Yz/4)*exp (-2*π*min (-1/vτ).im Yz))≤ exp (-(3*π/4)*|(-1/vτ).im - Yz|):=by
      rw [← exp_add,← exp_add,← exp_sub];apply exp_le_exp.mpr
      rcases le_total (-1/vτ).im Yz with hle | hle
      · rw [min_eq_left hle,abs_of_nonpos (sub_nonpos.mpr hle)];have:=mul_nonneg hpi.le (sub_nonneg.mpr hle);linarith
      · rw [min_eq_right hle,abs_of_nonneg (sub_nonneg.mpr hle)];linarith
    have hs:((a₂^3*exp (-3*π*(-1/vτ).im/4)/(τ.im*sqrt τ.im)) /
          (a₁^3*exp (-3*π*Yz/4)/(8*z.im*sqrt z.im))) *
        ((Cc*(z.im^2)⁻¹*exp (-2*π*Yz)/π)/(d₁*exp (-2*π*min (-1/vτ).im Yz))) =
        (8*a₂^3*Cc/(π*a₁^3*d₁))*(sqrt z.im)⁻¹*(τ.im*sqrt τ.im)⁻¹ *
          (exp (-3*π*(-1/vτ).im/4)*exp (-2*π*Yz)/(exp (-3*π*Yz/4)*exp (-2*π*min (-1/vτ).im Yz))):=by
      rw [div_div_eq_mul_div]
      calc _=(a₂^3*Cc/(π*a₁^3*d₁))*((8*z.im*sqrt z.im)*(z.im^2)⁻¹)*(τ.im*sqrt τ.im)⁻¹ *
              (exp (-3*π*(-1/vτ).im/4)*exp (-2*π*Yz)/(exp (-3*π*Yz/4)*exp (-2*π*min (-1/vτ).im Yz))):=by ring
        _=_:=by rw [hz_sqrt_rat hzi];ring
    rw [hs];gcongr
  refine ⟨hbase.trans (by simpa using mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _))) (by positivity:0≤ (8*a₂^3*Cc/(π*a₁^3*d₁))*(sqrt z.im)⁻¹*(τ.im*sqrt τ.im)⁻¹)),
    fun hsm=>hbase.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))⟩
  have hYτ:=(cone_inv_im hvp hvr).1;rw [hvi] at hYτ
  have hYz:Yz≤ 1/(4*τ.im):=hYh.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hd:1/(4*τ.im)≤ |(-1/vτ).im - Yz|:=
    (by have:1/(2*τ.im) - 1/(4*τ.im)=1/(4*τ.im):=by field_simp [hτ.ne'];ring
        linarith:1/(4*τ.im)≤ (-1/vτ).im - Yz).trans (le_abs_self _)
  have hm:=mul_le_mul_of_nonneg_left hd (by positivity:(0:ℝ)≤ 3*π/4)
  rw [show -(3*π/16)/τ.im=-(3*π/4*(1/(4*τ.im))) by ring,
    show -(3*π/4)*|(-1/vτ).im - Yz|=-(3*π/4*|(-1/vτ).im - Yz|) by ring];exact neg_le_neg hm
private lemma small_im_exp_kill (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ s:ℝ,0<s→s≤ 1 →
      (s*sqrt s)⁻¹*(1/s)^l*s^(-(3/4:ℝ))*exp (-(3*π/16)/s)≤ C:=by
  let m:ℕ:=l+3
  refine ⟨(m.factorial:ℝ)/(3*π/16)^m,by positivity,fun s hs hs1=>?_⟩
  have hc:(s*sqrt s)⁻¹*(1/s)^l*s^(-(3/4:ℝ))=s^(-((l:ℝ)+9/4)):=by
    have h1:(s*sqrt s)⁻¹=s^(-(3/2:ℝ)):=by rw [sqrt_eq_rpow,← rpow_one_add' hs.le (by norm_num),← rpow_neg hs.le];congr 1;norm_num
    have h2:(1/s)^l=s^(-(l:ℝ)):=by rw [one_div,inv_pow,← rpow_natCast s l,← rpow_neg hs.le]
    rw [h1,h2,← rpow_add hs,← rpow_add hs];congr 1;ring
  have hp:s^(-((l:ℝ)+9/4))≤ (s^m)⁻¹:=by
    rw [← rpow_natCast s m,← rpow_neg hs.le];exact rpow_le_rpow_of_exponent_ge hs hs1 (by dsimp [m];push_cast;linarith)
  rw [hc]
  calc s^(-((l:ℝ)+9/4))*exp (-(3*π/16)/s)
      ≤ (s^m)⁻¹*((m.factorial:ℝ)*(s/(3*π/16))^m):=mul_le_mul hp (exp_neg_inv_le_pow (3*π/16) (by positivity) m hs) (exp_pos _).le (by positivity)
    _=_:=by rw [div_pow];field_simp [pow_ne_zero m hs.ne',pow_ne_zero m (by positivity:(3*π/16:ℝ)≠0)]
private lemma mid_im_split_bound (l:ℕ) {s y c:ℝ} (hs:0<s) (hy:0<y) (hc:0<c) (hsy:c*y≤ s) :
    (sqrt y)⁻¹*((s*sqrt s)⁻¹*(1/s)^l*s^(-(3/4:ℝ))) ≤
      c^(-((l:ℝ)+1/4))*y^(-((l:ℝ)+3/4))*(s^2)⁻¹:=by
  have h1:(s*sqrt s)⁻¹=s^(-(3/2:ℝ)):=by rw [sqrt_eq_rpow,← rpow_one_add' hs.le (by norm_num),← rpow_neg hs.le];congr 1;norm_num
  have h2:(1/s)^l=s^(-(l:ℝ)):=by rw [one_div,inv_pow,← rpow_natCast s l,← rpow_neg hs.le]
  have h3:(s^2)⁻¹=s^(-(2:ℝ)):=by rw [← rpow_natCast s 2,← rpow_neg hs.le];norm_num
  have hc':(s*sqrt s)⁻¹*(1/s)^l*s^(-(3/4:ℝ))=s^(-((l:ℝ)+1/4))*(s^2)⁻¹:=by
    rw [h1,h2,h3,← rpow_add hs,← rpow_add hs,← rpow_add hs];congr 1;ring
  have hsy':s^(-((l:ℝ)+1/4))≤ c^(-((l:ℝ)+1/4))*y^(-((l:ℝ)+1/4)):=by
    have h:=rpow_le_rpow_of_nonpos (mul_pos hc hy) hsy (by linarith [Nat.cast_nonneg (α:=ℝ) l]:-((l:ℝ)+1/4)≤ 0)
    rwa [mul_rpow hc.le hy.le] at h
  have hyc:(sqrt y)⁻¹*y^(-((l:ℝ)+1/4))=y^(-((l:ℝ)+3/4)):=by
    rw [sqrt_eq_rpow,← rpow_neg hy.le,← rpow_add hy];congr 1;ring
  rw [hc'];calc _≤ (sqrt y)⁻¹*(c^(-((l:ℝ)+1/4))*y^(-((l:ℝ)+1/4))*(s^2)⁻¹):=by gcongr
    _=c^(-((l:ℝ)+1/4))*((sqrt y)⁻¹*y^(-((l:ℝ)+1/4)))*(s^2)⁻¹:=by ring
    _=_:=by rw [hyc]
private lemma pow_im_canc (l:ℕ) {s:ℝ} (hs:0<s) (hs1:s≤ 1) :
    s^(l+2)*((1/s)^l*s^(-(3/4:ℝ)))≤ 1:=by
  have h1:s^(l+2)*(1/s)^l=s^2:=by rw [one_div,inv_pow,pow_add];field_simp [pow_ne_zero l hs.ne']
  rw [← mul_assoc,h1,← rpow_natCast s 2,← rpow_add hs];exact rpow_le_one hs.le hs1 (by norm_num)
private lemma inv_sqrt_le_rpow (l:ℕ) {y:ℝ} (hy:0<y) (hy1:y≤ 1) :
    (sqrt y)⁻¹≤ y^(-((l:ℝ)+7/4)):=by
  rw [sqrt_eq_rpow,← rpow_neg hy.le];exact rpow_le_rpow_of_exponent_ge hy hy1 (by linarith [Nat.cast_nonneg (α:=ℝ) l])
private lemma rpow_inv_comb (l:ℕ) {y c:ℝ} (hy:0<y) :
    y^(-((l:ℝ)+3/4))*(c*y)⁻¹=c⁻¹*y^(-((l:ℝ)+7/4)):=by
  rw [mul_inv,← rpow_neg_one y];calc _=c⁻¹*(y^(-((l:ℝ)+3/4))*y^(-1:ℝ)):=by ring
    _=_:=by rw [← rpow_add hy];congr 2;ring
private lemma int_const_Ioo {f:ℝ→ℂ} {a b M L:ℝ} (hc:ContinuousOn f (Set.Ioo a b))
    (hM:0≤ M) (hL0:0≤ L) (hb:∀ t∈Set.Ioo a b,‖f t‖≤ M) (hL:b - a≤ L) :
    IntegrableOn f (Set.Ioo a b)∧‖∫ t in Set.Ioo a b,f t‖≤ M*L:=by
  refine ⟨(integrableOn_const (C:=M) measure_Ioo_lt_top.ne).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo hb),?_⟩
  have h:=norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Ioo_lt_top hb
  rw [volume_real_Ioo] at h;exact h.trans (mul_le_mul_of_nonneg_left (max_le hL hL0) hM)
private lemma int_const_Ioc {f:ℝ→ℂ} {a b M L:ℝ} (hc:ContinuousOn f (Set.Ioc a b))
    (hM:0≤ M) (hL0:0≤ L) (hb:∀ t∈Set.Ioc a b,‖f t‖≤ M) (hL:b - a≤ L) :
    IntegrableOn f (Set.Ioc a b)∧‖∫ t in Set.Ioc a b,f t‖≤ M*L:=by
  refine ⟨(integrableOn_const (C:=M) measure_Ioc_lt_top.ne).mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hb),?_⟩
  have h:=norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Ioc_lt_top hb
  rw [volume_real_Ioc] at h;exact h.trans (mul_le_mul_of_nonneg_left (max_le hL hL0) hM)
private lemma int_lin_inv_sq_Ioc {f:ℝ→ℂ} {a b c sgn M d:ℝ} (hsgn:sgn=1∨sgn=-1)
    (hab:a≤ b) (hd:0<d) (hM:0≤ M) (hpos:∀ t∈Set.Icc a b,d≤ c+sgn*t)
    (hc:ContinuousOn f (Set.Ioc a b)) (hb:∀ t∈Set.Ioc a b,‖f t‖≤ M*((c+sgn*t)^2)⁻¹) :
    IntegrableOn f (Set.Ioc a b)∧‖∫ t in Set.Ioc a b,f t‖≤ M*d⁻¹:=by
  have hcg:ContinuousOn (fun t:ℝ=>((c+sgn*t)^2)⁻¹) (Set.Icc a b):=
    fun t ht=>by fun_prop (disch:=exact pow_ne_zero 2 (lt_of_lt_of_le hd (hpos t ht)).ne')
  have hig:IntegrableOn (fun t:ℝ=>M*((c+sgn*t)^2)⁻¹) (Set.Ioc a b):=
    (hcg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul M
  have hif:IntegrableOn f (Set.Ioc a b):=
    hig.mono' (hc.aestronglyMeasurable measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc hb)
  refine ⟨hif,?_⟩
  have hftc:(∫ t in Set.Ioc a b,((c+sgn*t)^2)⁻¹)≤ d⁻¹:=by
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv:∀ u∈Set.uIcc a b,HasDerivAt (fun t:ℝ=>-(sgn*(c+sgn*t)⁻¹)) ((c+sgn*u)^2)⁻¹ u:=fun u hu=>by
      rw [Set.uIcc_of_le hab] at hu
      have h1:HasDerivAt (fun t:ℝ=>c+sgn*t) sgn u:=by simpa using (hasDerivAt_const u c).fun_add ((hasDerivAt_id u).const_mul sgn)
      have h2:=(h1.inv (lt_of_lt_of_le hd (hpos u hu)).ne').const_mul sgn
      convert h2.fun_neg using 1;rcases hsgn with rfl | rfl <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcg.intervalIntegrable_of_Icc hab)]
    have hpa:=hpos a ⟨le_rfl,hab⟩;have hpb:=hpos b ⟨hab,le_rfl⟩
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hpa hpb ⊢;linarith [inv_anti₀ hd hpa,inv_pos.mpr (lt_of_lt_of_le hd hpb)]
    · simp only [neg_one_mul,neg_neg] at hpa hpb ⊢;linarith [inv_anti₀ hd hpb,inv_pos.mpr (lt_of_lt_of_le hd hpa)]
  calc ‖∫ t in Set.Ioc a b,f t‖≤ ∫ t in Set.Ioc a b,‖f t‖:=norm_integral_le_integral_norm _
    _≤ ∫ t in Set.Ioc a b,M*((c+sgn*t)^2)⁻¹:=setIntegral_mono_on hif.norm hig measurableSet_Ioc hb
    _=M*∫ t in Set.Ioc a b,((c+sgn*t)^2)⁻¹:=integral_const_mul ..
    _≤ M*d⁻¹:=by gcongr
private lemma A_ker_inFund_ux02 (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ z:ℂ,inFund z→(hMod z).re≤ 0→∀ x:ℝ,0≤ x →
      ‖A_ker l z x‖≤ C*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
  obtain ⟨CKh,hCKh,hKhi⟩:=K_bound_high;obtain ⟨CKc,hCKc,hKcc⟩:=K_bound_cone_cone_ux02
  obtain ⟨Cw,hCw,hwb⟩:=waveDeriv_sharp_bound l;obtain ⟨Cth,hCth,hth⟩:=theta_cone_superdecay (l+2)
  obtain ⟨Cek,hCek,hek⟩:=small_im_exp_kill l
  let C1:ℝ:=4*CKh*Cth*Cw;let Csm:ℝ:=2*CKc*Cw*Cek
  let Cmid:ℝ:=8*CKc*Cw*(1/16:ℝ)^(-((l:ℝ)+1/4));let C2:ℝ:=2*Csm+16*Cmid
  refine ⟨max C1 C2,by positivity,fun z hz hre x _=>?_⟩
  have hzi:0<z.im:=hz.2.2
  rcases le_or_gt (3/4:ℝ) z.im with hhi | hlo
  · have hpt:∀ t∈Set.Ioo (-1:ℝ) 1,‖speed t*K (arc t) z*waveDeriv l (arc t) x‖≤ (C1/2)*exp (-x):=fun t ht=>by
      have hp:=arc_pos ht;have hm1:(arc t).im≤ 1:=by rw [arc_im,div_le_one (by positivity)];nlinarith
      have hh:=hMod_arc_pos_real ht
      have hK1:=hKhi z (arc t) hhi hh.1 (mul_nonpos_of_nonneg_of_nonpos hh.2.le hre)
      have hth1:=hth (arc t) hp hm1 (arc_cone ht);have hw1:=hwb (arc t) hp x;rw [arc_norm] at hw1;rw [norm_mul,norm_mul]
      calc _≤ 2*(CKh*(Cth*(arc t).im^(l+2)))*(Cw*(1/(arc t).im)^l*(arc t).im^(-(3/4:ℝ))*exp (-x)):=by
            gcongr;· exact speed_bound t
            · exact hK1.trans (mul_le_mul_of_nonneg_left hth1 hCKh.le)
        _=(2*CKh*Cth*Cw)*((arc t).im^(l+2)*((1/(arc t).im)^l*(arc t).im^(-(3/4:ℝ))))*exp (-x):=by ring
        _≤ (2*CKh*Cth*Cw)*1*exp (-x):=by gcongr;exact pow_im_canc l hp hm1
        _=(C1/2)*exp (-x):=by dsimp [C1];ring
    unfold A_ker
    have hbd:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Set.Ioo (-1:ℝ) 1) measure_Ioo_lt_top hpt
    rw [volume_real_Ioo,show max ((1:ℝ) - (-1)) 0=2 by norm_num] at hbd
    have h1:C1≤ max C1 C2:=le_max_left _ _;have h2:(1:ℝ)≤ 1+z.im^(-((l:ℝ)+7/4)):=by linarith [rpow_nonneg hzi.le (-((l:ℝ)+7/4))]
    calc _≤ (C1/2)*exp (-x)*2:=hbd
      _=C1*1*exp (-x):=by ring
      _≤ _:=by gcongr
  · let y:ℝ:=z.im;let a:ℝ:=1 - y/8
    have ha0:0<a:=by dsimp [a,y];linarith
    have ha1:a<1:=by dsimp [a,y];linarith
    let f:ℝ→ℂ:=fun t=>speed t*K (arc t) z*waveDeriv l (arc t) x
    have hfc:ContinuousOn f (Set.Ioo (-1:ℝ) 1):=fun t ht=>by
      have hp:=arc_pos ht;have hh:=hMod_arc_pos_real ht
      have hdn:hMod (arc t) - hMod z≠0:=fun h0=>by
        have hph:0<‖hMod (arc t)‖:=norm_pos_iff.mpr fun h1=>by have:=hh.2;rw [h1,Complex.zero_re] at this;linarith
        have hle:=(norm_sub_ge_of_opp_re hh.1 (mul_nonpos_of_nonneg_of_nonpos hh.2.le hre)).1;rw [h0,norm_zero] at hle;linarith
      have hc1:ContinuousAt speed t:=by unfold speed;fun_prop (disch:=exact pow_ne_zero 2 fun h0=>by have:=congrArg Complex.re h0;simp at this)
      have hc2:ContinuousAt (fun u=>K (arc u) z) t:=by
        unfold K;exact ((((continuousAt_jacobiTheta hp).comp arc_cont.continuousAt).pow 3 |>.div_const _).mul continuousAt_const).div
          (((hMod_diff hp).continuousAt.comp arc_cont.continuousAt).sub continuousAt_const) hdn
      exact ((hc1.mul hc2).mul ((waveDeriv_diff_z l hp x).continuousAt.comp arc_cont.continuousAt)).continuousWithinAt
    have him:∀ t∈Set.Ioo (-1:ℝ) 1,(1 - |t|)/2≤ (arc t).im∧(arc t).im≤ 2*(1 - |t|):=fun t ht=>by
      have habs:=abs_lt.mpr ht;have ht2:0<1+t^2:=by positivity
      rw [arc_im,show 1 - t^2=(1 - |t|)*(1+|t|) by rw [← sq_abs t];ring]
      refine ⟨by rw [div_le_div_iff₀ zero_lt_two ht2]
                 nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_abs t,abs_nonneg t]:1+t^2≤ 2*(1+|t|)) (show 0≤ 1 - |t| by linarith)],
        by rw [div_le_iff₀ ht2];nlinarith [abs_nonneg t,sq_nonneg t]⟩
    have hsm:∀ t∈Set.Ioo (-1:ℝ) 1,1 - |t|≤ y/8→‖f t‖≤ Csm*y^(-((l:ℝ)+7/4))*exp (-x):=fun t ht hd=>by
      have hp:=arc_pos ht;have hm1:(arc t).im≤ 1:=by rw [arc_im,div_le_one (by positivity)];nlinarith
      have hh:=hMod_arc_pos_real ht
      have hK:=(hKcc z (arc t) hz hlo hp hm1 (arc_cone ht) hh.1 (mul_nonpos_of_nonneg_of_nonpos hh.2.le hre)).2 (by linarith [(him t ht).2])
      have hw:=hwb (arc t) hp x;rw [arc_norm] at hw
      have he:=hek (arc t).im hp hm1;have hsq:=inv_sqrt_le_rpow l hzi (by linarith)
      dsimp only [f];rw [norm_mul,norm_mul]
      calc _≤ 2*(CKc*(sqrt y)⁻¹*((arc t).im*sqrt (arc t).im)⁻¹*exp (-(3*π/16)/(arc t).im)) *
              (Cw*(1/(arc t).im)^l*(arc t).im^(-(3/4:ℝ))*exp (-x)):=by gcongr;exact speed_bound t
        _=(2*CKc*Cw)*(sqrt y)⁻¹*(((arc t).im*sqrt (arc t).im)⁻¹*(1/(arc t).im)^l*(arc t).im^(-(3/4:ℝ))*exp (-(3*π/16)/(arc t).im))*exp (-x):=by ring
        _≤ (2*CKc*Cw)*y^(-((l:ℝ)+7/4))*Cek*exp (-x):=by gcongr
        _=_:=by dsimp [Csm];ring
    have hmd:∀ t∈Set.Ioo (-1:ℝ) 1,y/8≤ 1 - |t|→‖f t‖≤ Cmid*y^(-((l:ℝ)+3/4))*exp (-x)*((1 - |t|)^2)⁻¹:=fun t ht hd=>by
      have hp:=arc_pos ht;have hm1:(arc t).im≤ 1:=by rw [arc_im,div_le_one (by positivity)];nlinarith
      have hh:=hMod_arc_pos_real ht
      have hK:=(hKcc z (arc t) hz hlo hp hm1 (arc_cone ht) hh.1 (mul_nonpos_of_nonneg_of_nonpos hh.2.le hre)).1
      have hw:=hwb (arc t) hp x;rw [arc_norm] at hw
      have hge:=mid_im_split_bound l hp hzi (by norm_num:(0:ℝ)<1/16) (by linarith [(him t ht).1])
      have hsq:((arc t).im^2)⁻¹≤ 4*((1 - |t|)^2)⁻¹:=by
        have hdp:0<1 - |t|:=by linarith [abs_lt.mpr ht]
        exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (him t ht).1 2)).trans_eq (by rw [div_pow,inv_div];field_simp [hdp.ne'];ring)
      dsimp only [f];rw [norm_mul,norm_mul]
      calc _≤ 2*(CKc*(sqrt y)⁻¹*((arc t).im*sqrt (arc t).im)⁻¹)*(Cw*(1/(arc t).im)^l*(arc t).im^(-(3/4:ℝ))*exp (-x)):=by gcongr;exact speed_bound t
        _=(2*CKc*Cw)*((sqrt y)⁻¹*(((arc t).im*sqrt (arc t).im)⁻¹*(1/(arc t).im)^l*(arc t).im^(-(3/4:ℝ))))*exp (-x):=by ring
        _≤ (2*CKc*Cw)*((1/16:ℝ)^(-((l:ℝ)+1/4))*y^(-((l:ℝ)+3/4))*((arc t).im^2)⁻¹)*exp (-x):=by gcongr
        _≤ (2*CKc*Cw)*((1/16:ℝ)^(-((l:ℝ)+1/4))*y^(-((l:ℝ)+3/4))*(4*((1 - |t|)^2)⁻¹))*exp (-x):=by gcongr
        _=_:=by dsimp [Cmid];ring
    have hP1:=int_const_Ioo (a:=-1) (b:=-a) (hfc.mono (Set.Ioo_subset_Ioo le_rfl (by linarith))) (by positivity) zero_le_one
      (fun t ht=>hsm t (Set.Ioo_subset_Ioo le_rfl (by linarith) ht) (by rw [abs_of_neg (by linarith [ht.2])];have h2:=ht.2;dsimp [a] at h2;linarith)) (by dsimp [a,y];linarith)
    have hP4:=int_const_Ioo (a:=a) (b:=1) (hfc.mono (Set.Ioo_subset_Ioo (by linarith) le_rfl)) (by positivity) zero_le_one
      (fun t ht=>hsm t (Set.Ioo_subset_Ioo (by linarith) le_rfl ht) (by rw [abs_of_pos (by linarith [ht.1])];have h1:=ht.1;dsimp [a] at h1;linarith)) (by dsimp [a,y];linarith)
    have hP2:=int_lin_inv_sq_Ioc (a:=-a) (b:=0) (c:=1) (M:=Cmid*y^(-((l:ℝ)+3/4))*exp (-x)) (Or.inl rfl) (by linarith:-a≤ 0) (by positivity:0<(1/8:ℝ)*y) (by dsimp [Cmid,y];positivity)
      (fun t ht=>by have h1:=ht.1;dsimp [a] at h1;linarith) (hfc.mono fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (fun t ht=>by simpa [abs_of_nonpos ht.2,sub_neg_eq_add] using hmd t ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by rw [abs_of_nonpos ht.2];have h1:=ht.1;dsimp [a] at h1;linarith))
    have hP3:=int_lin_inv_sq_Ioc (a:=0) (b:=a) (c:=1) (M:=Cmid*y^(-((l:ℝ)+3/4))*exp (-x)) (Or.inr rfl) ha0.le (by positivity:0<(1/8:ℝ)*y) (by dsimp [Cmid,y];positivity)
      (fun t ht=>by have h2:=ht.2;dsimp [a] at h2;linarith) (hfc.mono fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (fun t ht=>by simpa [abs_of_pos ht.1,sub_eq_add_neg] using hmd t ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by rw [abs_of_pos ht.1];have h2:=ht.2;dsimp [a] at h2;linarith))
    have hP2b:‖∫ t in Set.Ioc (-a) 0,f t‖≤ 8*Cmid*y^(-((l:ℝ)+7/4))*exp (-x):=
      hP2.2.trans_eq (by rw [show Cmid*y^(-((l:ℝ)+3/4))*exp (-x)*((1/8:ℝ)*y)⁻¹=Cmid*(y^(-((l:ℝ)+3/4))*((1/8:ℝ)*y)⁻¹)*exp (-x) by ring,rpow_inv_comb l hzi];ring)
    have hP3b:‖∫ t in Set.Ioc 0 a,f t‖≤ 8*Cmid*y^(-((l:ℝ)+7/4))*exp (-x):=
      hP3.2.trans_eq (by rw [show Cmid*y^(-((l:ℝ)+3/4))*exp (-x)*((1/8:ℝ)*y)⁻¹=Cmid*(y^(-((l:ℝ)+3/4))*((1/8:ℝ)*y)⁻¹)*exp (-x) by ring,rpow_inv_comb l hzi];ring)
    have hP1':IntegrableOn f (Set.Ioc (-1:ℝ) (-a)):=(integrableOn_Ioc_iff_integrableOn_Ioo).mpr hP1.1
    have hu1:Set.Ioo (-1:ℝ) 1=(Set.Ioc (-1:ℝ) (-a) ∪ Set.Ioc (-a) 0) ∪ (Set.Ioc 0 a ∪ Set.Ioo a 1):=by
      ext t;simp only [Set.mem_Ioo,Set.mem_union,Set.mem_Ioc]
      refine ⟨fun ⟨h1,h2⟩=>?_,by rintro ((⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)) <;> constructor <;> linarith⟩
      rcases le_or_gt t (-a) with ha' | ha';· exact Or.inl (Or.inl ⟨h1,ha'⟩)
      · rcases le_or_gt t 0 with h0 | h0;· exact Or.inl (Or.inr ⟨ha',h0⟩)
        · rcases le_or_gt t a with hb' | hb';· exact Or.inr (Or.inl ⟨h0,hb'⟩)
          · exact Or.inr (Or.inr ⟨hb',h2⟩)
    unfold A_ker;change ‖∫ t in Set.Ioo (-1:ℝ) 1,f t‖≤ _
    rw [hu1,
      setIntegral_union (Set.disjoint_left.mpr fun t h1 h2=>by rcases h1 with ⟨_,h1⟩ | ⟨_,h1⟩ <;> rcases h2 with ⟨h2,_⟩ | ⟨h2,_⟩ <;> linarith)
        (measurableSet_Ioc.union measurableSet_Ioo) (hP1'.union hP2.1) (hP3.1.union hP4.1),
      setIntegral_union (Set.disjoint_left.mpr fun t (h1:t∈Set.Ioc (-1:ℝ) (-a)) (h2:t∈Set.Ioc (-a) 0)=>not_lt.mpr h1.2 h2.1) measurableSet_Ioc hP1' hP2.1,
      setIntegral_union (Set.disjoint_left.mpr fun t (h1:t∈Set.Ioc (0:ℝ) a) (h2:t∈Set.Ioo a 1)=>not_lt.mpr h1.2 h2.1) measurableSet_Ioo hP3.1 hP4.1,
      integral_Ioc_eq_integral_Ioo]
    have htri:‖((∫ t in Set.Ioo (-1:ℝ) (-a),f t)+∫ t in Set.Ioc (-a) 0,f t)+((∫ t in Set.Ioc 0 a,f t)+∫ t in Set.Ioo a 1,f t)‖≤ C2*y^(-((l:ℝ)+7/4))*exp (-x):=by
      have h1:=norm_add_le ((∫ t in Set.Ioo (-1:ℝ) (-a),f t)+∫ t in Set.Ioc (-a) 0,f t) ((∫ t in Set.Ioc 0 a,f t)+∫ t in Set.Ioo a 1,f t)
      have h2:=norm_add_le (∫ t in Set.Ioo (-1:ℝ) (-a),f t) (∫ t in Set.Ioc (-a) 0,f t)
      have h3:=norm_add_le (∫ t in Set.Ioc 0 a,f t) (∫ t in Set.Ioo a 1,f t)
      dsimp only [C2];linarith [hP1.2,hP2b,hP3b,hP4.2]
    have hle1:C2≤ max C1 C2:=le_max_right _ _;have hle2:y^(-((l:ℝ)+7/4))≤ 1+y^(-((l:ℝ)+7/4)):=by linarith
    exact htri.trans (by gcongr)
private lemma B_ker_inFund_ux02 (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ z:ℂ,inFund z→0≤ (hMod z).re→∀ x:ℝ,0≤ x →
      ‖B_ker l z x‖≤ C*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
  obtain ⟨CKh,hCKh,hKhi⟩:=K_bound_high;obtain ⟨CKch,hCKch,hKch⟩:=K_bound_cone_high_sharp
  obtain ⟨CKc,hCKc,hKcc⟩:=K_bound_cone_cone_ux02;obtain ⟨Cw,hCw,hwb⟩:=waveDeriv_sharp_bound l
  obtain ⟨Cw2,hCw2,hwb2⟩:=waveDeriv_bound 2 l (by norm_num);obtain ⟨Cth,hCth,hth⟩:=theta_cone_superdecay (l+2)
  obtain ⟨Cek,hCek,hek⟩:=small_im_exp_kill l
  let Cr:ℝ:=2*Cw*(7/3)^l*2+2*Cw*2^l;let C1:ℝ:=2*CKh*Cth*Cw*2^l
  let Csm:ℝ:=2*CKc*Cw*2^l*Cek;let Cmid:ℝ:=2*CKc*Cw*2^l*(1/4:ℝ)^(-((l:ℝ)+1/4))
  let C2:ℝ:=Csm+4*Cmid;let C3:ℝ:=2*max (8*CKh) CKch*Cw2*2^l
  refine ⟨Cr+max C1 C2+C3,by positivity,fun z hz hre x hx=>?_⟩
  have hzi:0<z.im:=hz.2.2
  have hres:‖2*waveDeriv l z x‖≤ Cr*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
    rw [norm_mul,Complex.norm_ofNat];have hw:=hwb z hzi x
    rcases le_or_gt (3/4:ℝ) z.im with hhi | hlo
    · have hr:‖z‖/z.im≤ 7/3:=by rw [div_le_iff₀ hzi];have h1:=Complex.norm_le_abs_re_add_abs_im z;rw [abs_of_pos hzi] at h1;linarith [hz.1]
      have hi:z.im^(-(3/4:ℝ))≤ 2:=(rpow_le_rpow_of_nonpos (by norm_num) hhi (by norm_num)).trans (by
        rw [rpow_neg (by norm_num),inv_le_comm₀ (by positivity) zero_lt_two]
        exact (by norm_num:(2⁻¹:ℝ)≤ (3/4:ℝ)^(1:ℝ)).trans (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)))
      have h1:‖waveDeriv l z x‖≤ Cw*(7/3)^l*2*exp (-x):=hw.trans (by gcongr)
      have hle1:2*Cw*(7/3)^l*2≤ Cr:=by dsimp [Cr];linarith [show (0:ℝ)≤ 2*Cw*2^l by positivity]
      have hle2:(1:ℝ)≤ 1+z.im^(-((l:ℝ)+7/4)):=by linarith [rpow_nonneg hzi.le (-((l:ℝ)+7/4))]
      calc _≤ (2*Cw*(7/3)^l*2)*1*exp (-x):=by linarith
        _≤ _:=by gcongr
    · have hr:‖z‖/z.im≤ 2/z.im:=div_le_div_of_nonneg_right (by have h1:=Complex.norm_le_abs_re_add_abs_im z;rw [abs_of_pos hzi] at h1;linarith [hz.1]) hzi.le
      have hpe:(2/z.im)^l*z.im^(-(3/4:ℝ))=2^l*z.im^(-((l:ℝ)+3/4)):=by
        rw [div_pow,← rpow_natCast z.im l,div_eq_mul_inv,← rpow_neg hzi.le,mul_assoc,← rpow_add hzi];congr 2;ring
      have hpl:z.im^(-((l:ℝ)+3/4))≤ z.im^(-((l:ℝ)+7/4)):=rpow_le_rpow_of_exponent_ge hzi (by linarith) (by linarith)
      have h2:‖waveDeriv l z x‖≤ Cw*(2/z.im)^l*z.im^(-(3/4:ℝ))*exp (-x):=hw.trans (by gcongr)
      rw [mul_assoc Cw,hpe] at h2
      have h3:Cw*(2^l*z.im^(-((l:ℝ)+3/4)))*exp (-x)≤ Cw*(2^l*z.im^(-((l:ℝ)+7/4)))*exp (-x):=by gcongr
      have hle1:2*Cw*2^l≤ Cr:=by dsimp [Cr];linarith [show (0:ℝ)≤ 2*Cw*(7/3)^l*2 by positivity]
      have hle2:z.im^(-((l:ℝ)+7/4))≤ 1+z.im^(-((l:ℝ)+7/4)):=by linarith
      exact (by linarith:2*‖waveDeriv l z x‖≤ (2*Cw*2^l)*z.im^(-((l:ℝ)+7/4))*exp (-x)).trans (by gcongr)
  let F:ℝ→ℂ:=fun s=>K (1+I*(s:ℂ)) z*(waveDeriv l (1+I*(s:ℂ)) x - waveDeriv l (-1+I*(s:ℂ)) x)
  have hFc:ContinuousOn F (Set.Ioi (0:ℝ)):=fun s (hs:0<s)=>by
    have hv:=hMod_vert_neg_real hs
    have hdn:hMod (1+I*(s:ℂ)) - hMod z≠0:=fun h0=>by
      have hph:0<‖hMod (1+I*(s:ℂ))‖:=norm_pos_iff.mpr fun h1=>by have:=hv.2;rw [h1,Complex.zero_re] at this;linarith
      have hle:=(norm_sub_ge_of_opp_re hv.1 (mul_nonpos_of_nonpos_of_nonneg hv.2.le hre)).1;rw [h0,norm_zero] at hle;linarith
    have hcp:ContinuousAt (fun u:ℝ=>(1:ℂ)+I*(u:ℂ)) s:=by fun_prop
    have hcm:ContinuousAt (fun u:ℝ=>(-1:ℂ)+I*(u:ℂ)) s:=by fun_prop
    have hip:0<((1:ℂ)+I*(s:ℂ)).im:=by simp [hs]
    have him:0<((-1:ℂ)+I*(s:ℂ)).im:=by simp [hs]
    have hcK:ContinuousAt (fun u:ℝ=>K (1+I*(u:ℂ)) z) s:=by
      unfold K;exact (((((continuousAt_jacobiTheta hip).comp (f:=fun u:ℝ=>(1:ℂ)+I*(u:ℂ)) hcp).pow 3).div_const _).mul continuousAt_const).div
        (((hMod_diff hip).continuousAt.comp (f:=fun u:ℝ=>(1:ℂ)+I*(u:ℂ)) hcp).sub continuousAt_const) hdn
    exact (hcK.mul (((waveDeriv_diff_z l hip x).continuousAt.comp (f:=fun u:ℝ=>(1:ℂ)+I*(u:ℂ)) hcp).sub
      ((waveDeriv_diff_z l him x).continuousAt.comp (f:=fun u:ℝ=>(-1:ℂ)+I*(u:ℂ)) hcm))).continuousWithinAt
  have hwds:∀ s:ℝ,0<s→s≤ 1 →
      ‖waveDeriv l (1+I*(s:ℂ)) x - waveDeriv l (-1+I*(s:ℂ)) x‖≤ 2*Cw*2^l*(1/s)^l*s^(-(3/4:ℝ))*exp (-x):=fun s hs hs1=>by
    have h1:∀ σ:ℂ,σ.im=0→‖σ‖=1→‖waveDeriv l (σ+I*(s:ℂ)) x‖≤ Cw*2^l*(1/s)^l*s^(-(3/4:ℝ))*exp (-x):=fun σ hσi hσn=>by
      have hw:=hwb (σ+I*(s:ℂ)) (by simp [hσi,hs]) x;rw [show (σ+I*(s:ℂ)).im=s by simp [hσi]] at hw
      have hn:‖σ+I*(s:ℂ)‖≤ 2:=(norm_add_le _ _).trans (by rw [hσn,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_eq_abs,abs_of_pos hs];linarith)
      have hr:‖σ+I*(s:ℂ)‖/s≤ 2*(1/s):=by rw [mul_one_div];exact div_le_div_of_nonneg_right hn hs.le
      exact (hw.trans (by gcongr:_≤ Cw*(2*(1/s))^l*s^(-(3/4:ℝ))*exp (-x))).trans_eq (by rw [mul_pow];ring)
    exact (norm_sub_le _ _).trans (by linarith [h1 1 (by simp) norm_one,h1 (-1) (by simp) (by simp)])
  have hIoc01:IntegrableOn F (Set.Ioc (0:ℝ) 1) volume∧‖∫ s in Set.Ioc (0:ℝ) 1,F s‖≤ max C1 C2*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
    rcases le_or_gt (3/4:ℝ) z.im with hhi | hlo
    · have hP:=int_const_Ioc (a:=0) (b:=1) (M:=C1*exp (-x)) (hFc.mono Set.Ioc_subset_Ioi_self) (by dsimp [C1];positivity) zero_le_one (fun s hs=>by
        have hs0:0<s:=hs.1;have hv:=hMod_vert_neg_real hs0
        have hK1:=hKhi z (1+I*(s:ℂ)) hhi hv.1 (mul_nonpos_of_nonpos_of_nonneg hv.2.le hre)
        have hth1:=hth (1+I*(s:ℂ)) (by simp [hs0]) (by simp [hs.2]) (Or.inl (by simp;exact hs0.le))
        rw [show ((1:ℂ)+I*(s:ℂ)).im=s by simp] at hth1
        dsimp only [F];rw [norm_mul]
        calc _≤ (CKh*(Cth*s^(l+2)))*(2*Cw*2^l*(1/s)^l*s^(-(3/4:ℝ))*exp (-x)):=
              mul_le_mul (hK1.trans (mul_le_mul_of_nonneg_left hth1 hCKh.le)) (hwds s hs0 hs.2) (norm_nonneg _) (by positivity)
          _=C1*(s^(l+2)*((1/s)^l*s^(-(3/4:ℝ))))*exp (-x):=by dsimp [C1];ring
          _≤ C1*1*exp (-x):=by gcongr;exact pow_im_canc l hs0 hs.2
          _=C1*exp (-x):=by ring) (by norm_num)
      have h1:C1≤ max C1 C2:=le_max_left _ _;have h2:(1:ℝ)≤ 1+z.im^(-((l:ℝ)+7/4)):=by linarith [rpow_nonneg hzi.le (-((l:ℝ)+7/4))]
      exact ⟨hP.1,hP.2.trans (by rw [mul_one];calc _=C1*1*exp (-x):=by ring
        _≤ _:=by gcongr)⟩
    · let y:ℝ:=z.im;have hy0:0<y:=hzi;let c:ℝ:=(1/4:ℝ)*y
      have hc0:0<c:=by dsimp [c,y];linarith
      have hc1:c<1:=by dsimp [c,y];linarith
      have hP1:=int_const_Ioc (a:=0) (b:=c) (M:=Csm*y^(-((l:ℝ)+7/4))*exp (-x)) (hFc.mono Set.Ioc_subset_Ioi_self) (by dsimp [Csm,y];positivity) zero_le_one (fun s hs=>by
        have hs0:0<s:=hs.1;have hs1:s≤ 1:=hs.2.trans hc1.le;have hv:=hMod_vert_neg_real hs0
        have hK:=(hKcc z (1+I*(s:ℂ)) hz hlo (by simp [hs0]) (by simp [hs1]) (Or.inl (by simp;exact hs0.le))
          hv.1 (mul_nonpos_of_nonpos_of_nonneg hv.2.le hre)).2 (by simp;have h2:=hs.2;dsimp [c] at h2;linarith)
        rw [show ((1:ℂ)+I*(s:ℂ)).im=s by simp] at hK
        have he:=hek s hs0 hs1;have hsq:=inv_sqrt_le_rpow l hzi (by linarith)
        dsimp only [F];rw [norm_mul]
        calc _≤ (CKc*(sqrt y)⁻¹*(s*sqrt s)⁻¹*exp (-(3*π/16)/s))*(2*Cw*2^l*(1/s)^l*s^(-(3/4:ℝ))*exp (-x)):=
              mul_le_mul hK (hwds s hs0 hs1) (norm_nonneg _) (by positivity)
          _=(2*CKc*Cw*2^l)*(sqrt y)⁻¹*((s*sqrt s)⁻¹*(1/s)^l*s^(-(3/4:ℝ))*exp (-(3*π/16)/s))*exp (-x):=by ring
          _≤ (2*CKc*Cw*2^l)*y^(-((l:ℝ)+7/4))*Cek*exp (-x):=by gcongr
          _=_:=by dsimp [Csm];ring) (by linarith)
      have hP2:=int_lin_inv_sq_Ioc (a:=c) (b:=1) (c:=0) (M:=Cmid*y^(-((l:ℝ)+3/4))*exp (-x)) (Or.inl rfl) hc1.le hc0 (by dsimp [Cmid,y];positivity)
        (fun s hs=>by simp [hs.1]) (hFc.mono fun s hs=>lt_trans hc0 hs.1) (fun s hs=>by
          have hsp:0<s:=lt_trans hc0 hs.1;have hv:=hMod_vert_neg_real hsp
          have hK:=(hKcc z (1+I*(s:ℂ)) hz hlo (by simp [hsp]) (by simp [hs.2]) (Or.inl (by simp;exact hsp.le))
            hv.1 (mul_nonpos_of_nonpos_of_nonneg hv.2.le hre)).1
          rw [show ((1:ℂ)+I*(s:ℂ)).im=s by simp] at hK
          have hge:=mid_im_split_bound l hsp hzi (by norm_num:(0:ℝ)<1/4) (by have h1:=hs.1;dsimp [c] at h1;linarith)
          dsimp only [F];rw [norm_mul,zero_add,one_mul]
          calc _≤ (CKc*(sqrt y)⁻¹*(s*sqrt s)⁻¹)*(2*Cw*2^l*(1/s)^l*s^(-(3/4:ℝ))*exp (-x)):=
                mul_le_mul hK (hwds s hsp hs.2) (norm_nonneg _) (by positivity)
            _=(2*CKc*Cw*2^l)*((sqrt y)⁻¹*((s*sqrt s)⁻¹*(1/s)^l*s^(-(3/4:ℝ))))*exp (-x):=by ring
            _≤ (2*CKc*Cw*2^l)*((1/4:ℝ)^(-((l:ℝ)+1/4))*y^(-((l:ℝ)+3/4))*(s^2)⁻¹)*exp (-x):=by gcongr
            _=_:=by dsimp [Cmid];ring)
      have hP2b:‖∫ s in Set.Ioc c 1,F s‖≤ 4*Cmid*y^(-((l:ℝ)+7/4))*exp (-x):=
        hP2.2.trans_eq (by dsimp [c];rw [show Cmid*y^(-((l:ℝ)+3/4))*exp (-x)*((1/4:ℝ)*y)⁻¹=Cmid*(y^(-((l:ℝ)+3/4))*((1/4:ℝ)*y)⁻¹)*exp (-x) by ring,rpow_inv_comb l hzi];ring)
      have hu:Set.Ioc (0:ℝ) 1=Set.Ioc 0 c ∪ Set.Ioc c 1:=(Set.Ioc_union_Ioc_eq_Ioc hc0.le hc1.le).symm
      refine ⟨hu ▸ hP1.1.union hP2.1,?_⟩
      rw [hu,setIntegral_union (Set.disjoint_left.mpr fun s (h1:s∈Set.Ioc 0 c) (h2:s∈Set.Ioc c 1)=>not_lt.mpr h1.2 h2.1) measurableSet_Ioc hP1.1 hP2.1]
      have htri:‖(∫ s in Set.Ioc 0 c,F s)+∫ s in Set.Ioc c 1,F s‖≤ C2*y^(-((l:ℝ)+7/4))*exp (-x):=by
        dsimp only [C2];linarith [norm_add_le (∫ s in Set.Ioc 0 c,F s) (∫ s in Set.Ioc c 1,F s),hP1.2,hP2b]
      have hle1:C2≤ max C1 C2:=le_max_right _ _;have hle2:y^(-((l:ℝ)+7/4))≤ 1+y^(-((l:ℝ)+7/4)):=by linarith
      exact htri.trans (by gcongr)
  have hIoi1:IntegrableOn F (Set.Ioi (1:ℝ)) volume∧‖∫ s in Set.Ioi (1:ℝ),F s‖≤ C3*exp (-x):=by
    have hpt:∀ s∈Set.Ioi (1:ℝ),‖F s‖≤ C3*exp (-x)*s^(-2:ℝ):=fun s (hs1:1<s)=>by
      have hs:0<s:=by linarith
      have hv:=hMod_vert_neg_real hs;have hopp:=mul_nonpos_of_nonpos_of_nonneg hv.2.le hre
      have hKb:‖K (1+I*(s:ℂ)) z‖≤ max (8*CKh) CKch:=by
        rcases le_or_gt (3/4:ℝ) z.im with hhi | hlo
        · have hth:‖jacobiTheta (1+I*(s:ℂ))‖^3≤ 8:=by
            have h2:=pow_le_pow_left₀ (norm_nonneg _) (theta_high_bounds (w:=1+I*(s:ℂ)) (by simp;linarith)).2 3;norm_num at h2;exact h2
          exact ((hKhi z _ hhi hv.1 hopp).trans ((mul_le_mul_of_nonneg_left hth hCKh.le).trans_eq (mul_comm _ _))).trans (le_max_left _ _)
        · exact ((hKch z (1+I*(s:ℂ)) hz hlo (by simp;linarith) hv.1 hopp).trans (by
            simpa using mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by simp;nlinarith [pi_pos])) hCKch.le)).trans (le_max_right _ _)
      have hwd:‖waveDeriv l (1+I*(s:ℂ)) x - waveDeriv l (-1+I*(s:ℂ)) x‖≤ 2*Cw2*2^l*s^(-2:ℝ)*exp (-x):=by
        have h1:∀ σ:ℂ,σ.im=0→‖σ‖=1→‖waveDeriv l (σ+I*(s:ℂ)) x‖≤ Cw2*2^l*s^(-2:ℝ)*exp (-x):=fun σ hσi hσn=>by
          have hw:=hwb2 (σ+I*(s:ℂ)) (by simp [hσi,hs]) x
          rw [show (σ+I*(s:ℂ)).im=s by simp [hσi],show (s^2)⁻¹=s^(-2:ℝ) by rw [show (-2:ℝ)=-((2:ℕ):ℝ) by norm_num,rpow_neg hs.le,rpow_natCast]] at hw
          have hr:‖σ+I*(s:ℂ)‖/s≤ 2:=by rw [div_le_iff₀ hs];refine (norm_add_le _ _).trans ?_;rw [hσn,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_eq_abs,abs_of_pos hs];linarith
          have hex:exp ((1/2 - 2*((2:ℕ):ℝ))*x)≤ exp (-x):=exp_le_exp.mpr (by push_cast;linarith)
          exact hw.trans (by gcongr)
        exact (norm_sub_le _ _).trans (by linarith [h1 1 (by simp) norm_one,h1 (-1) (by simp) (by simp)])
      dsimp only [F];rw [norm_mul];exact (mul_le_mul hKb hwd (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C3];ring)
    have hpi:IntegrableOn (fun s:ℝ=>C3*exp (-x)*s^(-2:ℝ)) (Set.Ioi (1:ℝ)) volume:=(integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    have hint:IntegrableOn F (Set.Ioi (1:ℝ)) volume:=hpi.mono' ((hFc.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    refine ⟨hint,?_⟩
    calc ‖∫ s in Set.Ioi (1:ℝ),F s‖≤ ∫ s in Set.Ioi (1:ℝ),‖F s‖:=norm_integral_le_integral_norm _
      _≤ ∫ s in Set.Ioi (1:ℝ),C3*exp (-x)*s^(-2:ℝ):=setIntegral_mono_on hint.norm hpi measurableSet_Ioi hpt
      _=C3*exp (-x)*∫ s in Set.Ioi (1:ℝ),s^(-2:ℝ):=integral_const_mul ..
      _=_:=by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one];norm_num
  have hJ:‖J_ker l z x‖≤ (max C1 C2+C3)*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
    unfold J_ker;rw [norm_mul,norm_neg,Complex.norm_I,one_mul];change ‖∫ s in Set.Ioi (0:ℝ),F s‖≤ _
    rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,setIntegral_union (Set.disjoint_left.mpr fun s (h1:s∈Set.Ioc 0 1) (h2:s∈Set.Ioi 1)=>not_lt.mpr h1.2 h2) measurableSet_Ioi hIoc01.1 hIoi1.1]
    have hle:C3*exp (-x)≤ C3*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
      have h1:(1:ℝ)≤ 1+z.im^(-((l:ℝ)+7/4)):=by linarith [rpow_nonneg hzi.le (-((l:ℝ)+7/4))]
      calc C3*exp (-x)=C3*1*exp (-x):=by ring
        _≤ _:=by gcongr
    exact (norm_add_le _ _).trans (by linarith [hIoc01.2,hIoi1.2])
  unfold B_ker;exact (norm_add_le _ _).trans (by linarith)
private lemma Phi_bound_ux02 (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ z₀:ℂ,0<z₀.im→z₀.im≤ 1→∀ x:ℝ,0≤ x →
      ‖Phi l z₀ x‖≤ C*z₀.im^(-((l:ℝ)+7/4))*exp (-x):=by
  obtain ⟨CA,hCA,hAbd⟩:=A_ker_inFund_ux02 l;obtain ⟨CB,hCB,hBbd⟩:=B_ker_inFund_ux02 l
  obtain ⟨Cw,hCw,hwb⟩:=waveDeriv_sharp_bound l
  let Cf:ℝ:=max CA CB;have hCf:0<Cf:=lt_of_lt_of_le hCA (le_max_left _ _)
  refine ⟨2*Cf+40*Cw,by positivity,fun z₀ hz₀ hz₀1 x hx=>?_⟩
  set y₀:ℝ:=z₀.im with hy₀_def
  have h1y:(1/y₀)^l*y₀^(-(1/2:ℝ))=y₀^(-((l:ℝ)+1/2)):=by
    rw [one_div,inv_pow,← rpow_natCast y₀ l,← rpow_neg hz₀.le,← rpow_add hz₀];congr 1;ring
  have hwd_im:∀ v:ℂ,0<v.im→‖v‖/v.im≤ 1/y₀→y₀≤ v.im →
      ‖waveDeriv l v x‖*v.im^(1/4:ℝ)≤ Cw*y₀^(-((l:ℝ)+1/2))*exp (-x):=fun v hv hrat hlo=>by
    have him:=rpow_le_rpow_of_nonpos hz₀ hlo (by norm_num:-(1/2:ℝ)≤ 0)
    calc _≤ (Cw*(‖v‖/v.im)^l*v.im^(-(3/4:ℝ))*exp (-x))*v.im^(1/4:ℝ):=by gcongr;exact hwb v hv x
      _=Cw*(‖v‖/v.im)^l*(v.im^(-(3/4:ℝ))*v.im^(1/4:ℝ))*exp (-x):=by ring
      _=Cw*(‖v‖/v.im)^l*v.im^(-(1/2:ℝ))*exp (-x):=by rw [← rpow_add hv];congr 3;norm_num
      _≤ Cw*(1/y₀)^l*y₀^(-(1/2:ℝ))*exp (-x):=by gcongr
      _=_:=by rw [mul_assoc Cw,h1y]
  have hind:∀ N:ℕ,∀ z:ℂ,latticeCount z=N→0<z.im →
      (∃ a b c d:ℤ,a*d - b*c=1∧z=((a:ℂ)*z₀+(b:ℂ))/((c:ℂ)*z₀+(d:ℂ))∧‖(c:ℂ)*z₀+(d:ℂ)‖≤ 1) →
      ‖Phi l z x‖*z.im^(1/4:ℝ)≤ (2*Cf*y₀^(-((l:ℝ)+3/2))+4*Cw*(N:ℝ)*y₀^(-((l:ℝ)+1/2)))*exp (-x):=by
    intro N;induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro z hN hz ⟨a,b,c,d,hdet,hzeq,hden1⟩
      obtain ⟨hz_lo,hz_hi⟩:=sl2_im_bounds hdet hz₀ hz₀1 hzeq hden1
      set w:ℂ:=shiftZ z with hw_def;have hwi:w.im=z.im:=shiftZ_im z;have hwp:0<w.im:=hwi.symm ▸ hz
      by_cases hge1:1≤ ‖w‖
      · have hwi':inFund w:=⟨abs_le.mpr ⟨(shiftZ_re z).1,(shiftZ_re z).2.le⟩,hge1,hwp⟩
        have hP:‖Phi l z x‖≤ Cf*(1+z.im^(-((l:ℝ)+7/4)))*exp (-x):=by
          rw [Phi_of_inFund l hz hge1];split_ifs with hre
          · have h1:=hAbd w hwi' hre x hx;rw [hwi] at h1;exact h1.trans (by have:CA≤ Cf:=le_max_left _ _;gcongr)
          · push Not at hre;have h1:=hBbd w hwi' hre.le x hx;rw [hwi] at h1;exact h1.trans (by have:CB≤ Cf:=le_max_right _ _;gcongr)
        have h1:z.im^(1/4:ℝ)≤ y₀^(-((l:ℝ)+3/2)):=
          (rpow_le_rpow hz.le hz_hi (by norm_num)).trans ((by rw [inv_rpow hz₀.le,← rpow_neg hz₀.le]:(y₀⁻¹)^(1/4:ℝ)=y₀^(-(1/4:ℝ))).trans_le
            (rpow_le_rpow_of_exponent_ge hz₀ hz₀1 (by linarith [Nat.cast_nonneg (α:=ℝ) l])))
        have h2:z.im^(-((l:ℝ)+7/4))*z.im^(1/4:ℝ)≤ y₀^(-((l:ℝ)+3/2)):=by
          rw [← rpow_add hz,show -((l:ℝ)+7/4)+1/4=-((l:ℝ)+3/2) by ring]
          exact rpow_le_rpow_of_nonpos hz₀ hz_lo (by linarith [Nat.cast_nonneg (α:=ℝ) l])
        have hnn:0≤ 4*Cw*(N:ℝ)*y₀^(-((l:ℝ)+1/2)):=by positivity
        calc _≤ Cf*(z.im^(1/4:ℝ)+z.im^(-((l:ℝ)+7/4))*z.im^(1/4:ℝ))*exp (-x):=by
              have hm:=mul_le_mul_of_nonneg_right hP (rpow_nonneg hz.le (1/4:ℝ));linarith
          _≤ Cf*(y₀^(-((l:ℝ)+3/2))+y₀^(-((l:ℝ)+3/2)))*exp (-x):=by gcongr
          _≤ _:=by nlinarith [exp_pos (-x)]
      · push Not at hge1;set u:ℂ:=-1/w;have hwn:0<‖w‖:=norm_pos_iff.mpr (nz hwp)
        have hui:u.im=w.im/‖w‖^2:=by dsimp [u];rw [neg_div,one_div w,Complex.neg_im,Complex.inv_im,← neg_div,neg_neg,Complex.sq_norm]
        have hup:0<u.im:=by rw [hui];exact div_pos hwp (pow_pos hwn 2)
        have hfi:‖factor w‖⁻¹*w.im^(1/4:ℝ)=u.im^(1/4:ℝ):=by
          have hfn:‖factor w‖=‖w‖^(1/2:ℝ):=by rw [← sqrt_eq_rpow,← factor_norm_sq w,sqrt_sq (norm_nonneg _)]
          rw [hfn,hui,div_rpow hwp.le (sq_nonneg _),← rpow_natCast ‖w‖ 2,← rpow_mul hwn.le,show ((2:ℕ):ℝ)*(1/4:ℝ)=1/2 by norm_num];ring
        let k:ℤ:=shiftInt z;let a':ℤ:=a+2*k*c;let b':ℤ:=b+2*k*d
        have hdn:(c:ℂ)*z₀+(d:ℂ)≠0:=fun h0=>by rw [h0,div_zero] at hzeq;rw [hzeq,Complex.zero_im] at hz;exact lt_irrefl _ hz
        have hweq:w=((a':ℂ)*z₀+(b':ℂ))/((c:ℂ)*z₀+(d:ℂ)):=by
          rw [eq_div_iff hdn,hw_def];unfold shiftZ;rw [show shiftInt z=k from rfl,hzeq,add_mul,div_mul_cancel₀ _ hdn];dsimp only [a',b'];push_cast;ring
        have hnn:(a':ℂ)*z₀+(b':ℂ)≠0:=fun h0=>by rw [h0,zero_div] at hweq;exact nz hwp hweq
        have hueq:u=((-c:ℤ)*z₀+(-d:ℤ))/((a':ℂ)*z₀+(b':ℂ)):=by dsimp [u];rw [hweq];push_cast;field_simp [hdn,hnn];ring
        have hdu:‖(a':ℂ)*z₀+(b':ℂ)‖≤ 1:=by
          have h2:‖(a':ℂ)*z₀+(b':ℂ)‖=‖w‖*‖(c:ℂ)*z₀+(d:ℂ)‖:=by rw [hweq,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdn)]
          rw [h2];nlinarith [norm_nonneg ((c:ℂ)*z₀+(d:ℂ))]
        have hlc:latticeCount u<N:=by
          rw [← hN,show latticeCount z=latticeCount w by rw [hw_def];unfold shiftZ;exact (latticeCount_shift hz _).symm]
          exact latticeCount_inv_lt hwp hge1
        have hih:=ih (latticeCount u) hlc u rfl hup ⟨-c,-d,a',b',by dsimp only [a',b'];linear_combination hdet,hueq,hdu⟩
        have hNg:(latticeCount u:ℝ)+1≤ (N:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hlc
        have hrw:‖w‖/w.im≤ 1/y₀:=by rw [div_le_div_iff₀ hwp hz₀];nlinarith [hz_lo,hwi]
        have hru:‖u‖/u.im=‖w‖/w.im:=by dsimp [u];rw [norm_div,norm_neg,norm_one,hui];field_simp [hwn.ne',hwp.ne']
        have hwu:w.im≤ u.im:=by
          rw [hui,le_div_iff₀ (pow_pos hwn 2)]
          have:‖w‖^2≤ 1:=by nlinarith [norm_nonneg w]
          nlinarith
        have hw_bd:=hwd_im w hwp hrw (hwi.symm ▸ hz_lo)
        have hu_bd:=hwd_im u hup (hru.symm ▸ hrw) ((hwi.symm ▸ hz_lo).trans hwu)
        have htri:‖Phi l z x‖*z.im^(1/4:ℝ)≤ ‖Phi l u x‖*u.im^(1/4:ℝ)+2*‖waveDeriv l w x‖*w.im^(1/4:ℝ)+2*‖waveDeriv l u x‖*u.im^(1/4:ℝ):=by
          rw [Phi_of_lt_one l hz hge1 x,← hwi]
          have h1:=norm_add_le (-(factor w)⁻¹*Phi l u x) (2*(waveDeriv l w x+(factor w)⁻¹*waveDeriv l u x))
          have h2:=norm_add_le (waveDeriv l w x) ((factor w)⁻¹*waveDeriv l u x)
          rw [norm_mul,norm_neg,norm_inv,norm_mul,Complex.norm_ofNat] at h1;rw [norm_mul,norm_inv] at h2
          calc _≤ (‖factor w‖⁻¹*‖Phi l u x‖+2*‖waveDeriv l w x‖+2*(‖factor w‖⁻¹*‖waveDeriv l u x‖))*w.im^(1/4:ℝ):=
                mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg hwp.le _)
            _=‖Phi l u x‖*(‖factor w‖⁻¹*w.im^(1/4:ℝ))+2*‖waveDeriv l w x‖*w.im^(1/4:ℝ)+2*‖waveDeriv l u x‖*(‖factor w‖⁻¹*w.im^(1/4:ℝ)):=by ring
            _=_:=by rw [hfi]
        calc _≤ (2*Cf*y₀^(-((l:ℝ)+3/2))+4*Cw*((latticeCount u:ℝ)+1)*y₀^(-((l:ℝ)+1/2)))*exp (-x):=by linarith
          _≤ _:=by gcongr
  have hm:=hind (latticeCount z₀) z₀ rfl hz₀ ⟨1,0,0,1,by omega,by simp,by simp⟩
  have hlc:=latticeCount_le hz₀ hz₀1
  have hyp:(10/y₀)*y₀^(-((l:ℝ)+1/2))=10*y₀^(-((l:ℝ)+3/2)):=by
    rw [div_eq_mul_inv,← rpow_neg_one y₀];calc _=10*(y₀^(-1:ℝ)*y₀^(-((l:ℝ)+1/2))):=by ring
      _=_:=by rw [← rpow_add hz₀];congr 2;ring
  have hcb:‖Phi l z₀ x‖*y₀^(1/4:ℝ)≤ (2*Cf+40*Cw)*y₀^(-((l:ℝ)+3/2))*exp (-x):=
    calc _≤ (2*Cf*y₀^(-((l:ℝ)+3/2))+4*Cw*(10/y₀)*y₀^(-((l:ℝ)+1/2)))*exp (-x):=hm.trans (by gcongr)
      _=(2*Cf*y₀^(-((l:ℝ)+3/2))+4*Cw*((10/y₀)*y₀^(-((l:ℝ)+1/2))))*exp (-x):=by ring
      _=_:=by rw [hyp];ring
  calc ‖Phi l z₀ x‖=‖Phi l z₀ x‖*y₀^(1/4:ℝ)*y₀^(-(1/4:ℝ)):=by rw [mul_assoc,← rpow_add hz₀,add_neg_cancel,rpow_zero,mul_one]
    _≤ (2*Cf+40*Cw)*y₀^(-((l:ℝ)+3/2))*exp (-x)*y₀^(-(1/4:ℝ)):=mul_le_mul_of_nonneg_right hcb (rpow_nonneg hz₀.le _)
    _=(2*Cf+40*Cw)*(y₀^(-((l:ℝ)+3/2))*y₀^(-(1/4:ℝ)))*exp (-x):=by ring
    _=_:=by rw [← rpow_add hz₀];congr 3;ring
private lemma G_form_moment_ux02 (l:ℕ) :
    ∃ C:ℝ,0<C∧∀ n:ℕ,1≤ n→∀ x:ℝ,0≤ x →
      |moment (G_form n) l x|≤ C*(n:ℝ)^((l:ℝ)+7/4)*exp (-x):=by
  obtain ⟨Cp,hCp,hPbd⟩:=Phi_bound_ux02 l;obtain ⟨Y,hY,hdom⟩:=exists_Y_dom_arc;obtain ⟨Cw,hCw,hwb⟩:=waveDeriv_bound 2 l (by norm_num)
  refine ⟨exp π*Cp,by positivity,fun n hn x hx=>?_⟩
  have hme:moment (G_form n) l x=(∫ t:ℝ in Set.Ioo (-1:ℝ) 1,speed t*G_form n (arc t)*waveDeriv l (arc t) x).re:=by
    unfold moment integralTerm density HalfLog.weight waveDeriv;rw [← Complex.re_ofReal_mul,← integral_const_mul]
    exact congrArg Complex.re (setIntegral_congr_fun measurableSet_Ioo fun t _=>by ring)
  have hfub:=K_arc_fubini_high n hY hdom (g:=fun τ=>waveDeriv l τ x) (fun τ hτ=>(waveDeriv_diff_z l hτ x).continuousAt.continuousWithinAt)
    (m:=l+2) (Cg:=Cw*exp ((1/2 - 2*((2:ℕ):ℝ))*x)) (by positivity)
    (fun t ht=>by have hw:=hwb (arc t) (arc_pos ht) x;rw [arc_norm] at hw;refine hw.trans_eq ?_;rw [one_div,inv_pow,pow_add,mul_inv];ring)
  have hpe:(∫ u:ℝ in (-1:ℝ)..1,(∫ t:ℝ in Set.Ioo (-1:ℝ) 1,speed t*K (arc t) ((u:ℂ)+(Y:ℂ)*I)*waveDeriv l (arc t) x) *
        Complex.exp (-(π:ℂ)*I*(n:ℂ)*((u:ℂ)+(Y:ℂ)*I))) =
      ∫ u:ℝ in (-1:ℝ)..1,Phi l ((u:ℂ)+I*(Y:ℂ)) x*Complex.exp (-(π:ℂ)*I*(n:ℂ)*((u:ℂ)+I*(Y:ℂ))):=
    intervalIntegral.integral_congr fun u _=>by rw [show (u:ℂ)+(Y:ℂ)*I=(u:ℂ)+I*(Y:ℂ) by ring,Phi_eq_A_ker_high l (by simp;linarith) x];rfl
  let Fh:ℂ→ℂ:=fun z=>Phi l z x*Complex.exp (-(π:ℂ)*I*(n:ℂ)*z)
  have hFd:∀ z:ℂ,0<z.im→DifferentiableAt ℂ Fh z:=fun z hz=>(Phi_diff l x z hz).mul ((differentiableAt_id.const_mul _).cexp)
  have hFp:∀ z:ℂ,0<z.im→Fh (2+z)=Fh z:=fun z hz=>by
    dsimp only [Fh];rw [Phi_period l hz x];congr 1
    rw [show -(π:ℂ)*I*(n:ℂ)*(2+z)=-((n:ℂ)*(2*(π:ℂ)*I))+-(π:ℂ)*I*(n:ℂ)*z by ring,
      Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,inv_one,one_mul]
  have hnp:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hyp:(0:ℝ)<(n:ℝ)⁻¹:=inv_pos.mpr hnp
  rw [hme,hfub,hpe];change |((1/2:ℂ)*∫ u:ℝ in (-1:ℝ)..1,Fh ((u:ℂ)+I*(Y:ℂ))).re|≤ _
  rw [← HalfLog.Contour.horizontal_eq hFd hFp hyp (by linarith:0<Y)]
  refine (Complex.abs_re_le_norm _).trans ?_;rw [norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have hpt:∀ u∈Set.uIoc (-1:ℝ) 1,‖Fh ((u:ℂ)+I*(((n:ℝ)⁻¹:ℝ):ℂ))‖≤ exp π*Cp*(n:ℝ)^((l:ℝ)+7/4)*exp (-x):=fun u _=>by
    dsimp only [Fh]
    have h1:=hPbd ((u:ℂ)+I*(((n:ℝ)⁻¹:ℝ):ℂ)) (by simp [hyp]) (by simp [(inv_le_one₀ hnp).mpr (by exact_mod_cast hn)]) x hx
    rw [show ((u:ℂ)+I*(((n:ℝ)⁻¹:ℝ):ℂ)).im=(n:ℝ)⁻¹ by simp,rpow_neg hyp.le,inv_rpow hnp.le,inv_inv] at h1
    have h2:‖Complex.exp (-(π:ℂ)*I*(n:ℂ)*((u:ℂ)+I*(((n:ℝ)⁻¹:ℝ):ℂ)))‖=exp π:=by
      rw [Complex.norm_exp];congr 1
      simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,Complex.natCast_re,Complex.natCast_im,Complex.add_re,Complex.add_im]
      field_simp [hnp.ne'];ring
    rw [norm_mul,h2];linarith [mul_le_mul_of_nonneg_right h1 (exp_pos π).le]
  have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const hpt;rw [show |(1:ℝ) - (-1)|=2 by norm_num] at hbd;linarith
private lemma G_form_moment_iterDeriv_ux02 (j:ℕ) :
    ∀ l:ℕ,∃ C:ℝ,0<C∧∀ n:ℕ,1≤ n→∀ x:ℝ,0≤ x →
      |iteratedDeriv j (moment (G_form n) l) x|≤ C*(n:ℝ)^(((l+j:ℕ):ℝ)+7/4)*exp (-x):=by
  induction j with
  | zero=>intro l;obtain ⟨C,hC,hbd⟩:=G_form_moment_ux02 l;exact ⟨C,hC,fun n hn x hx=>by simpa only [iteratedDeriv_zero,add_zero] using hbd n hn x hx⟩
  | succ j ih =>
    intro l;obtain ⟨A,hA,ha⟩:=ih l;obtain ⟨B,hB,hb⟩:=ih (l+1)
    refine ⟨|rate l| * A+2*B,by positivity,fun n hn x hx=>?_⟩
    have hg:=G_form_flat hn
    rw [iteratedDeriv_succ',deriv_moment hg,
      iteratedDeriv_fun_add (contDiff_const.mul (moment_smooth hg j l)).contDiffAt (contDiff_const.mul (moment_smooth hg j (l+1))).contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
    have hpl:(n:ℝ)^(((l+j:ℕ):ℝ)+7/4)≤ (n:ℝ)^(((l+(j+1):ℕ):ℝ)+7/4):=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast;linarith)
    refine (abs_add_le _ _).trans ?_;rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
    have h1:|rate l| * |iteratedDeriv j (moment (G_form n) l) x|≤ |rate l| * A*(n:ℝ)^(((l+(j+1):ℕ):ℝ)+7/4)*exp (-x):=
      calc _≤ |rate l| * (A*(n:ℝ)^(((l+j:ℕ):ℝ)+7/4)*exp (-x)):=mul_le_mul_of_nonneg_left (ha n hn x hx) (abs_nonneg _)
        _≤ |rate l| * (A*(n:ℝ)^(((l+(j+1):ℕ):ℝ)+7/4)*exp (-x)):=by gcongr
        _=_:=by ring
    have h2:2*|iteratedDeriv j (moment (G_form n) (l+1)) x|≤ 2*B*(n:ℝ)^(((l+(j+1):ℕ):ℝ)+7/4)*exp (-x):=by
      have h:=hb n hn x hx;rw [show (((l+1+j:ℕ):ℝ)+7/4)=(((l+(j+1):ℕ):ℝ)+7/4) by push_cast;ring] at h
      exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)
    linarith
private lemma G_form_packet_iterDeriv_ux02 (j:ℕ) :
    ∃ C:ℝ,0<C∧∀ n:ℕ,1≤ n→∀ x:ℝ,
      |iteratedDeriv j (HalfLog.packet (G_form n)) x|≤ C*(n:ℝ)^((j:ℝ)+7/4)*exp (-|x|):=by
  obtain ⟨C,hC,hbd⟩:=G_form_moment_iterDeriv_ux02 j 0
  refine ⟨C,hC,fun n hn x=>?_⟩
  have hae:|iteratedDeriv j (HalfLog.packet (G_form n)) x|=|iteratedDeriv j (HalfLog.packet (G_form n)) (|x|)|:=by
    rcases le_total 0 x with hx | hx;· rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx];have hr:=iteratedDeriv_comp_neg j (HalfLog.packet (G_form n)) x
      rw [show (fun y=>HalfLog.packet (G_form n) (-y))=HalfLog.packet (G_form n) from funext (G_form_packet_rapidKer hn).1.1,smul_eq_mul] at hr
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using congrArg abs hr
  rw [hae,packet_eq];simpa only [zero_add] using hbd n hn |x| (abs_nonneg x)
private lemma sum_inv_sq_le_two (n:ℕ):∑ d∈Finset.Icc 1 n,((d:ℝ)^2)⁻¹≤ 2:=by
  have ht:∀ k:ℕ,1≤ k→∑ d∈Finset.Icc 1 k,((d:ℝ)^2)⁻¹≤ 2 - (k:ℝ)⁻¹:=fun k hk=>by
    induction k with
    | zero=>omega
    | succ k ih =>
      by_cases hk0:k=0;· subst hk0;simp;norm_num
      · rw [show Finset.Icc 1 (k+1)=insert (k+1) (Finset.Icc 1 k) by ext x;simp only [mem_Icc,mem_insert];omega,sum_insert (by simp)]
        have hkp:(0:ℝ)<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
        have hs:(((k+1:ℕ):ℝ)^2)⁻¹≤ (k:ℝ)⁻¹ - ((k+1:ℕ):ℝ)⁻¹:=by
          rw [show (k:ℝ)⁻¹ - ((k+1:ℕ):ℝ)⁻¹=((k:ℝ)*((k+1:ℕ):ℝ))⁻¹ by field_simp [hkp.ne',(by positivity:((k+1:ℕ):ℝ)≠0)];push_cast;ring]
          exact inv_anti₀ (by positivity) (by push_cast;nlinarith)
        linarith [ih (by omega)]
  by_cases hn:n=0;· subst hn;simp
  · linarith [ht n (by omega),show (0:ℝ)≤ (n:ℝ)⁻¹ by positivity]
lemma cardFun_ux02_bound (j:ℕ) :
    ∃ C:ℝ,0<C∧∀ n:ℕ,1≤ n→∀ x:ℝ,
      exp |x| * |iteratedDeriv j (cardFun n) x|≤ C*(n:ℝ)^((j:ℝ)+3/2):=by
  obtain ⟨Cg,hCg,hbd⟩:=G_form_packet_iterDeriv_ux02 j
  refine ⟨Cg,hCg,fun n hn x=>?_⟩
  have hnp:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [cardFun_eq_mobius hn]
  let S:Finset ℕ:=(Finset.Icc 1 n).filter (fun d=>d^2 ∣ n)
  have hdp:∀ d∈S,1≤ n/d^2:=fun d hd=>Nat.div_pos (Nat.le_of_dvd (by omega) (mem_filter.mp hd).2) (by have:=(mem_Icc.mp (mem_filter.mp hd).1).1;positivity)
  have hmul:iteratedDeriv j ((4*exp (node n/2))⁻¹ • ∑ d∈S,((moebius d:ℤ):ℝ) • HalfLog.packet (G_form (n/d^2))) x =
      (4*exp (node n/2))⁻¹*∑ d∈S,((moebius d:ℤ):ℝ)*iteratedDeriv j (HalfLog.packet (G_form (n/d^2))) x:=by
    change iteratedDeriv j (fun y=>(4*exp (node n/2))⁻¹*(∑ d∈S,((moebius d:ℤ):ℝ) • HalfLog.packet (G_form (n/d^2))) y) x=_
    rw [iteratedDeriv_const_mul_field];congr 1
    rw [show (∑ d∈S,((moebius d:ℤ):ℝ) • HalfLog.packet (G_form (n/d^2)))=∑ d∈S,(fun y=>((moebius d:ℤ):ℝ)*HalfLog.packet (G_form (n/d^2)) y) from
      sum_congr rfl fun d _=>by ext y;simp [smul_eq_mul],
      iteratedDeriv_finset_sum S _ j fun d hd=>contDiff_const.mul ((G_form_packet_rapidKer (hdp d hd)).1.2.1.1 j)]
    exact sum_congr rfl fun d _=>iteratedDeriv_const_mul_field _ _
  rw [hmul,abs_mul,abs_of_pos (by positivity:0<(4*exp (node n/2))⁻¹)]
  have hsl:|∑ d∈S,((moebius d:ℤ):ℝ)*iteratedDeriv j (HalfLog.packet (G_form (n/d^2))) x|≤ 2*Cg*(n:ℝ)^((j:ℝ)+7/4)*exp (-|x|):=by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _≤ ∑ d∈S,((d:ℝ)^2)⁻¹*(Cg*(n:ℝ)^((j:ℝ)+7/4)*exp (-|x|)):=sum_le_sum fun d hd=>by
          have hm:=mem_filter.mp hd;have hd1_n:1≤ d:=(mem_Icc.mp hm.1).1;have hd1:(1:ℝ)≤ (d:ℝ):=by exact_mod_cast hd1_n
          have hmu:|((moebius d:ℤ):ℝ)|≤ 1:=by exact_mod_cast abs_moebius_le_one (n:=d)
          have hpl:((n/d^2:ℕ):ℝ)^((j:ℝ)+7/4)≤ ((d:ℝ)^2)⁻¹*(n:ℝ)^((j:ℝ)+7/4):=by
            rw [show ((n/d^2:ℕ):ℝ)=(n:ℝ)/(d:ℝ)^2 by rw [Nat.cast_div hm.2 (by positivity),Nat.cast_pow],div_rpow hnp.le (sq_nonneg _),div_eq_inv_mul]
            gcongr;exact (rpow_one ((d:ℝ)^2)).symm.trans_le (rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
          rw [abs_mul]
          calc _≤ 1*(Cg*((n/d^2:ℕ):ℝ)^((j:ℝ)+7/4)*exp (-|x|)):=mul_le_mul hmu (hbd (n/d^2) (hdp d hd) x) (abs_nonneg _) zero_le_one
            _≤ Cg*(((d:ℝ)^2)⁻¹*(n:ℝ)^((j:ℝ)+7/4))*exp (-|x|):=by rw [one_mul];gcongr
            _=_:=by ring
      _=(∑ d∈S,((d:ℝ)^2)⁻¹)*(Cg*(n:ℝ)^((j:ℝ)+7/4)*exp (-|x|)):=(sum_mul ..).symm
      _≤ (∑ d∈Finset.Icc 1 n,((d:ℝ)^2)⁻¹)*(Cg*(n:ℝ)^((j:ℝ)+7/4)*exp (-|x|)):=by gcongr;exact filter_subset _ _
      _≤ 2*(Cg*(n:ℝ)^((j:ℝ)+7/4)*exp (-|x|)):=by gcongr;exact sum_inv_sq_le_two n
      _=_:=by ring
  have h1:exp |x| * ((4*exp (node n/2))⁻¹*|∑ d∈S,((moebius d:ℤ):ℝ)*iteratedDeriv j (HalfLog.packet (G_form (n/d^2))) x|) ≤
      (1/2:ℝ)*Cg*(n:ℝ)^((j:ℝ)+3/2):=by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl (by positivity:0≤ (4*exp (node n/2))⁻¹)) (exp_pos |x|).le).trans_eq ?_
    rw [show exp (node n/2)=(n:ℝ)^(1/4:ℝ) by unfold node;rw [rpow_def_of_pos hnp];congr 1;ring,mul_inv]
    have hec:exp |x| * exp (-|x|)=1:=by rw [← exp_add,add_neg_cancel,exp_zero]
    have hrc:((n:ℝ)^(1/4:ℝ))⁻¹*(n:ℝ)^((j:ℝ)+7/4)=(n:ℝ)^((j:ℝ)+3/2):=by rw [← rpow_neg hnp.le,← rpow_add hnp];congr 1;ring
    calc _=(1/2:ℝ)*Cg*(((n:ℝ)^(1/4:ℝ))⁻¹*(n:ℝ)^((j:ℝ)+7/4))*(exp |x| * exp (-|x|)):=by ring
      _=_:=by rw [hrc,hec,mul_one]
  exact h1.trans (by linarith [show 0≤ Cg*(n:ℝ)^((j:ℝ)+3/2) by positivity])
end Ux02PartA
namespace Ux02Comb
open Finset Real
open scoped Classical
private abbrev P2 (N:ℕ):=Fin N × Fin N
private abbrev G2 (N:ℕ):=Finset (P2 N)
private def nE {N:ℕ} (p:P2 N):P2 N:=if p.1≤ p.2 then (p.1,p.2) else (p.2,p.1)
private lemma nE_symm {N:ℕ} (u v:Fin N):nE (u,v)=nE (v,u):=by
  unfold nE;rcases lt_trichotomy u v with h | rfl | h
  · simp [h.le,not_le.mpr h]
  · simp
  · simp [h.le,not_le.mpr h]
private lemma nE_lt {N:ℕ} {p:P2 N} (h:p.1≠p.2):(nE p).1<(nE p).2:=by
  unfold nE;split_ifs with hle;exacts [lt_of_le_of_ne hle h,not_le.mp hle]
private lemma nE_eq_of_lt {N:ℕ} {e:P2 N} (h:e.1<e.2):nE e=e:=by unfold nE;simp [h.le]
private lemma nE_eq_iff {N:ℕ} {p q:P2 N}:nE p=nE q↔q=p∨q=(p.2,p.1):=by
  rcases p with ⟨p1,p2⟩;rcases q with ⟨q1,q2⟩
  refine ⟨fun h=>?_,?_⟩
  · unfold nE at h;split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · exact Or.inl (Prod.ext h.1.symm h.2.symm)
    · exact Or.inr (Prod.ext h.2.symm h.1.symm)
    · exact Or.inr (Prod.ext h.1.symm h.2.symm)
    · exact Or.inl (Prod.ext h.2.symm h.1.symm)
  · rintro (h | h);· rw [h]
    · rw [h];exact nE_symm p1 p2
private def cN {k:ℕ} (hk:0<k) (r:Fin k):Fin k:=⟨(r.val+1) % k,Nat.mod_lt _ hk⟩
private lemma cycEdge_inj {N k:ℕ} (hk:3≤ k) {v:Fin k→Fin N} (hv:Function.Injective v) :
    Function.Injective (fun r:Fin k=>nE (v r,v (cN (by omega) r))):=by
  intro r s heq;rw [nE_eq_iff] at heq;rcases heq with h | h <;> simp only [Prod.mk.injEq] at h
  · exact (hv h.1).symm
  · have hv1:s.val=(r.val+1) % k:=congrArg Fin.val (hv h.1)
    have hv2:(s.val+1) % k=r.val:=congrArg Fin.val (hv h.2)
    have hm:∀ a<k,(a+1) % k=if a+1=k then 0 else a+1:=fun a ha=>by
      split_ifs with h';exacts [h' ▸ Nat.mod_self k,Nat.mod_eq_of_lt (by omega)]
    rw [hm r.val r.isLt] at hv1;rw [hm s.val s.isLt] at hv2;split_ifs at hv1 hv2 <;> omega
private lemma pw_prod {α:Type*} [DecidableEq α] (F:Finset α) (p:ℝ) (a:α→ℝ) :
    ∑ H∈F.powerset,p^H.card*(1 - p)^(F.card - H.card)*∏ e∈H,a e=∏ e∈F,(1 - p+p*a e):=by
  induction F using Finset.induction_on with
  | empty=>simp
  | insert x s hx ih =>
    rw [powerset_insert,sum_union,prod_insert hx]
    · have h1:∑ H∈s.powerset,p^H.card*(1 - p)^((insert x s).card - H.card)*∏ e∈H,a e =
          (1 - p)*∑ H∈s.powerset,p^H.card*(1 - p)^(s.card - H.card)*∏ e∈H,a e:=by
        rw [mul_sum];refine sum_congr rfl fun H hH=>?_
        have hle:H.card≤ s.card:=card_le_card (mem_powerset.mp hH)
        rw [card_insert_of_notMem hx,show s.card+1 - H.card=(s.card - H.card)+1 by omega,pow_succ];ring
      have h2:∑ H∈s.powerset.image (insert x),p^H.card*(1 - p)^((insert x s).card - H.card)*∏ e∈H,a e =
          p*a x*∑ H∈s.powerset,p^H.card*(1 - p)^(s.card - H.card)*∏ e∈H,a e:=by
        rw [sum_image (fun A hA B hB hab=>by rw [← erase_insert (fun h=>hx (mem_powerset.mp hA h)),← erase_insert (fun h=>hx (mem_powerset.mp hB h)),hab]),mul_sum]
        refine sum_congr rfl fun H hH=>?_
        have hHx:x∉H:=fun h=>hx (mem_powerset.mp hH h)
        rw [card_insert_of_notMem hHx,card_insert_of_notMem hx,prod_insert hHx,Nat.add_sub_add_right,pow_succ];ring
      rw [h1,h2,ih];ring
    · exact disjoint_left.mpr fun H h1 h2=>by obtain ⟨A,_,rfl⟩:=mem_image.mp h2;exact hx (mem_powerset.mp h1 (mem_insert_self x A))
private lemma pw_one {α:Type*} [DecidableEq α] (F:Finset α) (p:ℝ) :
    ∑ H∈F.powerset,p^H.card*(1 - p)^(F.card - H.card)=1:=by
  have h:=pw_prod F p (fun _=>1);simp only [prod_const_one,mul_one,sub_add_cancel] at h;exact h
private lemma pw_sub {α:Type*} [DecidableEq α] {F C:Finset α} (hCF:C⊆F) (p:ℝ) :
    ∑ H∈F.powerset.filter (fun H=>C⊆H),p^H.card*(1 - p)^(F.card - H.card)=p^C.card:=by
  have heq:F.powerset.filter (fun H=>C⊆H)=(F \ C).powerset.image (fun H'=>H' ∪ C):=by
    ext H;simp only [mem_filter,mem_powerset,mem_image]
    exact ⟨fun ⟨hHF,hCH⟩=>⟨H \ C,fun e he=>mem_sdiff.mpr ⟨hHF (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩,sdiff_union_of_subset hCH⟩,
      fun ⟨H',hH',hE⟩=>hE ▸ ⟨union_subset (hH'.trans sdiff_subset) hCF,subset_union_right⟩⟩
  rw [heq,sum_image]
  · have hsum:∑ H'∈(F \ C).powerset,p^(H' ∪ C).card*(1 - p)^(F.card - (H' ∪ C).card) =
        p^C.card*∑ H'∈(F \ C).powerset,p^H'.card*(1 - p)^((F \ C).card - H'.card):=by
      rw [mul_sum];refine sum_congr rfl fun H' hH'=>?_
      rw [card_union_of_disjoint (disjoint_of_subset_left (mem_powerset.mp hH') sdiff_disjoint),card_sdiff_of_subset hCF,pow_add,
        show F.card - (H'.card+C.card)=F.card - C.card - H'.card by omega];ring
    rw [hsum,pw_one,mul_one]
  · intro A hA B hB hab;dsimp only at hab
    rw [← union_sdiff_cancel_right (disjoint_of_subset_left (mem_powerset.mp hA) sdiff_disjoint),
      ← union_sdiff_cancel_right (disjoint_of_subset_left (mem_powerset.mp hB) sdiff_disjoint),hab]
private lemma two_col {N L:ℕ} (G:G2 N) (hG:∀ e∈G,e.1<e.2)
    (hnc:∀ (k:ℕ) (hk:3≤ k),k≤ L→¬ ∃ v:Fin k→Fin N,Function.Injective v∧∀ r:Fin k,nE (v r,v (cN (by omega) r))∈G) :
    ∀ U:Finset (Fin N),U.card≤ L→∃ col:Fin N→Bool,∀ e∈G,e.1∈U→e.2∈U→col e.1≠col e.2:=by
  have hdeg:∀ U:Finset (Fin N),U.Nonempty→U.card≤ L→∃ x∈U,(U.filter (fun y=>nE (x,y)∈G)).card≤ 1:=fun U hUne hUL=>by
    by_contra hno;push Not at hno
    let valid:List (Fin N)→Prop:=fun P=>P≠[]∧P.Nodup∧(∀ u∈P,u∈U)∧∀ i (hi:i+1<P.length),nE (P[i],P[i+1])∈G
    let Pex:ℕ→Prop:=fun m=>∃ P:List (Fin N),valid P∧P.length=m
    have hP1:Pex 1:=by obtain ⟨u₀,hu₀⟩:=hUne;exact ⟨[u₀],⟨by simp,List.nodup_singleton u₀,by simpa using hu₀,fun _ hi=>by simp at hi⟩,rfl⟩
    have hlen:∀ P:List (Fin N),valid P→P.length≤ U.card:=fun P hP=>by
      rw [(List.toFinset_card_of_nodup hP.2.1).symm];exact card_le_card fun u hu=>hP.2.2.1 u (List.mem_toFinset.mp hu)
    let m:ℕ:=Nat.findGreatest Pex U.card
    have hm1:1≤ m:=Nat.le_findGreatest (card_pos.mpr hUne) hP1
    have hml:m≤ U.card:=Nat.findGreatest_le U.card
    have hns:¬ Pex (m+1):=fun ⟨P,hP,hPl⟩=>by have:=hlen P hP;rw [hPl] at this;exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) this ⟨P,hP,hPl⟩
    obtain ⟨P,⟨_,hPnd,hPU,hPe⟩,hPl⟩:=Nat.findGreatest_spec (by omega:1≤ U.card) hP1
    let x:Fin N:=P[m - 1]'(by omega)
    have hdx:2≤ (U.filter (fun y=>nE (x,y)∈G)).card:=hno x (hPU x (List.getElem_mem _))
    have hext:∀ y∈U,nE (x,y)∈G→y∉P→Pex (m+1):=fun y hyU hxy hyP=>by
      refine ⟨P ++ [y],⟨by simp,?_,fun u hu=>?_,fun i hi=>?_⟩,by simp [hPl];rfl⟩
      · rw [List.nodup_append];exact ⟨hPnd,List.nodup_singleton y,fun a ha b hb hab=>by simp at hb;subst hb;subst hab;exact hyP ha⟩
      · rcases List.mem_append.mp hu with h1 | h2;exacts [hPU u h1,(by simpa using h2:u=y) ▸ hyU]
      · have hil:i+1<P.length+1:=by simpa using hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hil) with hlt | heq
        · rw [List.getElem_append_left (by omega:i<P.length),List.getElem_append_left hlt];exact hPe i hlt
        · rw [List.getElem_append_left (by omega:i<P.length),List.getElem_append_right (by omega:P.length≤ i+1)]
          simp only [show i+1 - P.length=0 by omega,List.getElem_singleton];convert hxy using 2;simp [x,show i=m - 1 by omega]
    have hmy:∃ y∈U,nE (x,y)∈G∧(2≤ m→y≠P[m - 2]'(by omega)):=by
      by_cases hm2:2≤ m
      · set pv:Fin N:=P[m - 2]'(by omega)
        have hpos:0<((U.filter (fun y=>nE (x,y)∈G)).erase pv).card:=by
          have:=pred_card_le_card_erase (s:=U.filter (fun y=>nE (x,y)∈G)) (a:=pv);omega
        obtain ⟨y,hy⟩:=card_pos.mp hpos
        obtain ⟨hne,hyf⟩:=mem_erase.mp hy;obtain ⟨hyU,hxy⟩:=mem_filter.mp hyf;exact ⟨y,hyU,hxy,fun _=>hne⟩
      · obtain ⟨y,hyf⟩:=card_pos.mp (by omega:0<(U.filter (fun y=>nE (x,y)∈G)).card)
        obtain ⟨hyU,hxy⟩:=mem_filter.mp hyf;exact ⟨y,hyU,hxy,fun h=>absurd h hm2⟩
    obtain ⟨y,hyU,hxy,hyp⟩:=hmy
    have hyP:y∈P:=by by_contra h;exact hns (hext y hyU hxy h)
    obtain ⟨j,hjl,hPj⟩:=List.mem_iff_getElem.mp hyP
    have hne1:j≠m - 1:=fun h=>by have hlt:=hG _ hxy;rw [show y=x by rw [← hPj];simp [x,h]] at hlt;unfold nE at hlt;simp at hlt
    have hj2:j+2≤ m - 1:=by
      by_cases hm2:2≤ m
      · have:j≠m - 2:=fun h=>hyp hm2 (by rw [← hPj];simp [h]);omega
      · omega
    let k:ℕ:=m - j;apply hnc k (by omega) (by omega)
    refine ⟨fun r=>P[j+r.val]'(by omega),fun r s hrs=>Fin.ext (by have:=(List.Nodup.getElem_inj_iff hPnd).mp hrs;omega),fun r=>?_⟩
    dsimp only;by_cases hr:r.val+1<k
    · have hn:j+(cN (by omega:0<k) r).val=j+r.val+1:=by dsimp [cN];rw [Nat.mod_eq_of_lt hr];omega
      simpa only [hn] using hPe (j+r.val) (by omega)
    · have hn:(cN (by omega:0<k) r).val=0:=by dsimp [cN];rw [show r.val+1=k by omega,Nat.mod_self]
      rw [show P[j+r.val]'(by omega)=x by dsimp [x];congr 1;omega,
        show P[j+(cN (by omega:0<k) r).val]'(by omega)=y by simpa [show j+(cN (by omega:0<k) r).val=j by omega] using hPj]
      exact hxy
  intro U hUL;induction hc:U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hU:U=∅;· subst hU;exact ⟨fun _=>false,by simp⟩
    · have hUne:=nonempty_iff_ne_empty.mpr hU
      obtain ⟨x,hxU,hxd⟩:=hdeg U hUne (hc ▸ hUL)
      have hlt:(U.erase x).card<n:=by rw [card_erase_of_mem hxU,hc];have:=card_pos.mpr hUne;omega
      obtain ⟨col',hcol'⟩:=ih (U.erase x).card hlt (U.erase x) (by omega) rfl
      set Nx:=U.filter (fun y=>nE (x,y)∈G)
      let cx:Bool:=if h:Nx.Nonempty then !(col' h.choose) else false
      refine ⟨fun u=>if u=x then cx else col' u,fun e he he1 he2=>?_⟩
      have hne:=(hG e he).ne
      by_cases h1x:e.1=x
      · have h2x:e.2≠x:=fun h=>hne (h1x.trans h.symm)
        have hm:e.2∈Nx:=mem_filter.mpr ⟨he2,by rw [← h1x,nE_eq_of_lt (hG e he)];exact he⟩
        have hnx:Nx.Nonempty:=⟨e.2,hm⟩
        simp only [h1x,h2x,↓reduceIte,cx,hnx,↓reduceDIte]
        rw [card_le_one.mp hxd e.2 hm hnx.choose hnx.choose_spec];cases col' hnx.choose <;> decide
      · by_cases h2x:e.2=x
        · have hm:e.1∈Nx:=mem_filter.mpr ⟨he1,by rw [← h2x,nE_symm,nE_eq_of_lt (hG e he)];exact he⟩
          have hnx:Nx.Nonempty:=⟨e.1,hm⟩
          simp only [h1x,h2x,↓reduceIte,cx,hnx,↓reduceDIte]
          rw [card_le_one.mp hxd e.1 hm hnx.choose hnx.choose_spec];cases col' hnx.choose <;> decide
        · simp only [h1x,h2x,↓reduceIte];exact hcol' e he (mem_erase.mpr ⟨h1x,he1⟩) (mem_erase.mpr ⟨h2x,he2⟩)
private lemma nat_le_two_pow_div140 {d:ℕ} (hd:512<d):(d:ℝ)≤ (2:ℝ)^d/(2:ℝ)^140:=by
  rw [le_div_iff₀ (by positivity:(0:ℝ)<(2:ℝ)^140)]
  have hnat:∀ n:ℕ,150≤ n→n*2^140≤ 2^n:=fun n hn=>by
    induction n with
    | zero=>omega
    | succ k ih =>
      by_cases hk:150≤ k
      · calc (k+1)*2^140≤ (k+k)*2^140:=Nat.mul_le_mul_right _ (by omega)
          _=2*(k*2^140):=by ring
          _≤ 2*2^k:=Nat.mul_le_mul_left 2 (ih hk)
          _=2^(k+1):=by rw [pow_succ']
      · have hk149:k=149:=by omega
        subst hk149
        calc 150*2^140≤ 2^8*2^140:=Nat.mul_le_mul_right _ (by decide)
          _=2^148:=by rw [← pow_add]
          _≤ 2^150:=Nat.pow_le_pow_right (by decide) (by decide)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ).mpr (hnat d (by omega)))
private lemma exists_good_graph_fin {N:ℕ} (hN:3000≤ N) :
    let L:=⌊log (N:ℝ)/(4*log 128)⌋₊
    ∃ G:G2 N,(∀ e∈G,e.1<e.2)∧G.card≤ 46*N∧(∀ v:Fin N,(G.filter fun e=>e.1=v∨e.2=v).card≤ 512) ∧
      (∀ U:Finset (Fin N),U.card≤ L→∃ col:Fin N→Bool,∀ e∈G,e.1∈U→e.2∈U→col e.1≠col e.2) ∧
      (∀ σ:Fin N→Bool,5*N≤ (G.filter fun e=>σ e.1=σ e.2).card):=by
  intro L
  have hNp:(0:ℝ)<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hN3:(3000:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
  let Eall:G2 N:=(univ:G2 N).filter fun e=>e.1<e.2
  have hEc:(Eall.card:ℝ)≤ (N:ℝ)^2/2:=by
    let Egt:G2 N:=(univ:G2 N).filter fun e=>e.2<e.1
    have hdj:Disjoint Eall Egt:=disjoint_left.mpr fun e h1 h2=>lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsw:Eall.image Prod.swap=Egt:=by
      ext ⟨a,b⟩;simp only [Eall,Egt,mem_image,mem_filter,mem_univ,true_and,Prod.swap]
      exact ⟨fun ⟨⟨c,d⟩,hlt,h⟩=>by simp at h;rw [← h.1,← h.2];exact hlt,fun hlt=>⟨(b,a),hlt,rfl⟩⟩
    have heq:Eall.card=Egt.card:=by rw [← hsw,card_image_of_injective _ Prod.swap_injective]
    have hu:Eall.card+Egt.card≤ N*N:=by rw [← card_union_of_disjoint hdj];exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod,Fintype.card_fin])
    have hc:((Eall.card+Eall.card:ℕ):ℝ)≤ ((N*N:ℕ):ℝ):=by exact_mod_cast (show Eall.card+Eall.card≤ N*N by omega)
    push_cast at hc;linarith [show (N:ℝ)*(N:ℝ)=(N:ℝ)^2 by ring]
  let p:ℝ:=60/(N:ℝ);have hp0:0≤ p:=by positivity
  have hp1:p≤ 1:=by dsimp [p];rw [div_le_one hNp];linarith
  let W:G2 N→ℝ:=fun H=>p^H.card*(1 - p)^(Eall.card - H.card)
  have hWn:∀ H,0≤ W H:=fun H=>mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  let vD:Fin N→G2 N→ℕ:=fun v H=>(H.filter fun e=>e.1=v∨e.2=v).card
  let hiD:G2 N→ℕ:=fun H=>∑ v:Fin N,if 512<vD v H then vD v H else 0
  let cyc:(k:ℕ)→(hk:3≤ k)→G2 N→Finset (Fin k→Fin N):=fun k hk H =>
    (univ:Finset (Fin k→Fin N)).filter fun v=>Function.Injective v∧∀ r:Fin k,nE (v r,v (cN (by omega) r))∈H
  let del:G2 N→G2 N:=fun H=>(Finset.Icc 3 L).biUnion fun k =>
    if hk:3≤ k then (cyc k hk H).image fun v=>nE (v ⟨0,by omega⟩,v ⟨1,by omega⟩) else ∅
  let bM:Finset (G2 N):=(univ:Finset (Fin N→Bool)).biUnion fun σ=>Eall.powerset.filter fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N
  have hbM:∑ H∈bM,W H≤ 1/4:=by
    have hper:∀ σ:Fin N→Bool,∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H≤ (1/8:ℝ)^N:=fun σ=>by
      let Mσ:G2 N:=Eall.filter fun e=>σ e.1=σ e.2
      have hMσ:(24/100:ℝ)*(N:ℝ)^2≤ (Mσ.card:ℝ):=by
        let Q:G2 N:=(univ:G2 N).filter fun e=>σ e.1=σ e.2
        have hQg:(N:ℝ)^2/2≤ (Q.card:ℝ):=by
          let c:ℝ:=∑ v:Fin N,if σ v then (1:ℝ) else 0;let d:ℝ:=∑ v:Fin N,if σ v then (0:ℝ) else 1
          have hcd:c+d=(N:ℝ):=by dsimp only [c,d];rw [← sum_add_distrib];simp_rw [show ∀ v:Fin N,(if σ v then (1:ℝ) else 0)+(if σ v then 0 else 1)=1 from fun v=>by cases σ v <;> norm_num];simp
          have hQe:(Q.card:ℝ)=c^2+d^2:=by
            dsimp only [Q];rw [← sum_boole,Fintype.sum_prod_type]
            simp_rw [show ∀ u v:Fin N,(if σ u=σ v then (1:ℝ) else 0)=(if σ u then (1:ℝ) else 0)*(if σ v then (1:ℝ) else 0)+(if σ u then (0:ℝ) else 1)*(if σ v then (0:ℝ) else 1) from fun u v=>by cases σ u <;> cases σ v <;> norm_num,sum_add_distrib,← mul_sum,← sum_mul,sq];rfl
          rw [hQe];nlinarith [sq_nonneg (c - d)]
        have hQl:Q.card≤ N+2*Mσ.card:=by
          have hs:Q⊆((univ:Finset (Fin N)).image fun v=>(v,v)) ∪ (Mσ ∪ Mσ.image Prod.swap):=fun e he=>by
            have hsig:=(mem_filter.mp he).2
            rcases lt_trichotomy e.1 e.2 with h | h | h
            · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ e,h⟩,hsig⟩))
            · exact mem_union_left _ (mem_image.mpr ⟨e.1,mem_univ _,Prod.ext rfl h⟩)
            · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(e.2,e.1),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hsig.symm⟩,rfl⟩))
          have h1:=(card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))))
          rw [card_univ,Fintype.card_fin] at h1;omega
        have hc:(Q.card:ℝ)≤ (N:ℝ)+2*(Mσ.card:ℝ):=by exact_mod_cast hQl
        nlinarith
      let a:P2 N→ℝ:=fun e=>if σ e.1=σ e.2 then 1/2 else 1
      have hpH:∀ H∈Eall.powerset,∏ e∈H,a e=(1/2:ℝ)^(H.filter fun e=>σ e.1=σ e.2).card:=fun H _=>by
        rw [← prod_filter_mul_prod_filter_not H (fun e=>σ e.1=σ e.2),
          prod_congr rfl (fun e he=>by simp [a,(mem_filter.mp he).2]:∀ e∈H.filter _,a e=(1/2:ℝ)),
          prod_const,prod_eq_one fun e he=>by simp [a,(mem_filter.mp he).2],mul_one]
      have hpE:∏ e∈Eall,(1 - p+p*a e)=(1 - p/2)^Mσ.card:=by
        rw [← prod_filter_mul_prod_filter_not Eall (fun e=>σ e.1=σ e.2)]
        have h1:∏ e∈Mσ,(1 - p+p*a e)=∏ _e∈Mσ,(1 - p/2):=prod_congr rfl fun e he=>by simp [a,(mem_filter.mp he).2];ring
        have h2:∏ e∈Eall.filter (fun e=>¬ σ e.1=σ e.2),(1 - p+p*a e)=1:=prod_eq_one fun e he=>by simp [a,(mem_filter.mp he).2]
        change (∏ e∈Mσ,(1 - p+p*a e))*(∏ e∈Eall.filter (fun e=>¬ σ e.1=σ e.2),(1 - p+p*a e))=_
        rw [h1,prod_const,h2,mul_one]
      have hmom:∑ H∈Eall.powerset,W H*(1/2:ℝ)^(H.filter fun e=>σ e.1=σ e.2).card≤ exp (-7*(N:ℝ)):=by
        rw [← sum_congr rfl fun H hH=>congrArg (W H*·) (hpH H hH),pw_prod,hpE]
        calc (1 - p/2)^Mσ.card≤ (exp (-(p/2)))^Mσ.card:=pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(p/2))]) _
          _=exp ((Mσ.card:ℝ)*(-(p/2))):=by rw [← exp_nat_mul]
          _≤ exp (-7*(N:ℝ)):=exp_le_exp.mpr (by
              have h1:(Mσ.card:ℝ)*(p/2) ≥ (24/100:ℝ)*(N:ℝ)^2*(30/(N:ℝ)):=by
                rw [show p/2=30/(N:ℝ) by dsimp [p];ring];exact mul_le_mul_of_nonneg_right hMσ (by positivity)
              have h2:(24/100:ℝ)*(N:ℝ)^2*(30/(N:ℝ))=(72/10:ℝ)*(N:ℝ):=by field_simp [hNp.ne'];ring
              linarith)
      have hmk:(∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H)*(1/2:ℝ)^(6*N)≤ exp (-7*(N:ℝ)):=
        calc _=∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H*(1/2:ℝ)^(6*N):=sum_mul ..
          _≤ ∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H*(1/2:ℝ)^(H.filter fun e=>σ e.1=σ e.2).card:=
              sum_le_sum fun H hH=>mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hH).2.le) (hWn H)
          _≤ ∑ H∈Eall.powerset,W H*(1/2:ℝ)^(H.filter fun e=>σ e.1=σ e.2).card:=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun H _ _=>mul_nonneg (hWn H) (by positivity)
          _≤ _:=hmom
      have he7:(2:ℝ)^9≤ exp 7:=by
        have h1:(2.5:ℝ)^7≤ (exp 1)^7:=pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 7
        rw [← exp_nat_mul] at h1;norm_num at h1;linarith
      have hc:(2:ℝ)^(6*N)*exp (-7*(N:ℝ))≤ (1/8:ℝ)^N:=by
        rw [pow_mul,show -7*(N:ℝ)=((N:ℕ):ℝ)*(-7:ℝ) by ring,exp_nat_mul,← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ N
        rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos 7)];linarith [show (2:ℝ)^6*8=(2:ℝ)^9 by norm_num]
      have hm:=mul_le_mul_of_nonneg_left hmk (by positivity:(0:ℝ)≤ (2:ℝ)^(6*N))
      rw [show (2:ℝ)^(6*N)*((∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H)*(1/2:ℝ)^(6*N)) =
        ∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H by rw [mul_left_comm,← mul_pow];norm_num] at hm
      exact hm.trans hc
    have hbiU:∑ H∈bM,W H≤ ∑ σ:Fin N→Bool,∑ H∈Eall.powerset.filter (fun H=>(H.filter fun e=>σ e.1=σ e.2).card<6*N),W H:=by
      have hg:∀ (S:Finset (Fin N→Bool)) (F:(Fin N→Bool)→Finset (G2 N)),∑ H∈S.biUnion F,W H≤ ∑ σ∈S,∑ H∈F σ,W H:=fun S F=>by
        induction S using Finset.induction_on with
        | empty=>simp
        | insert a s ha ih=>rw [biUnion_insert,sum_insert ha];have hu:=sum_union_inter (s₁:=F a) (s₂:=s.biUnion F) (f:=W);have hn:0≤ ∑ H∈F a ∩ s.biUnion F,W H:=sum_nonneg fun H _=>hWn H;linarith
      exact hg univ _
    calc _≤ ∑ _σ:Fin N→Bool,(1/8:ℝ)^N:=hbiU.trans (sum_le_sum fun σ _=>hper σ)
      _=(2:ℝ)^N*(1/8:ℝ)^N:=by rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul];push_cast;rfl
      _=(1/4:ℝ)^N:=by rw [← mul_pow];norm_num
      _≤ 1/4:=(pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega:1≤ N)).trans_eq (pow_one _)
  let bC:Finset (G2 N):=Eall.powerset.filter fun H=>46*N<H.card
  have hbC:∑ H∈bC,W H≤ 1/4:=by
    have hmom:∑ H∈Eall.powerset,W H*(2:ℝ)^H.card≤ exp (30*(N:ℝ)):=by
      have h:=pw_prod Eall p (fun _=>(2:ℝ));simp only [prod_const,show 1 - p+p*2=1+p by ring] at h;rw [h]
      calc (1+p)^Eall.card≤ (exp p)^Eall.card:=pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp p]) _
        _=exp ((Eall.card:ℝ)*p):=by rw [← exp_nat_mul]
        _≤ exp (30*(N:ℝ)):=exp_le_exp.mpr (by
            have h1:=mul_le_mul_of_nonneg_right hEc hp0
            have h2:(N:ℝ)^2/2*p=30*(N:ℝ):=by dsimp [p];field_simp [hNp.ne'];ring
            linarith)
    have hmk:(∑ H∈bC,W H)*(2:ℝ)^(46*N)≤ exp (30*(N:ℝ)):=
      calc _=∑ H∈bC,W H*(2:ℝ)^(46*N):=sum_mul ..
        _≤ ∑ H∈bC,W H*(2:ℝ)^H.card:=sum_le_sum fun H hH=>mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hH).2.le) (hWn H)
        _≤ ∑ H∈Eall.powerset,W H*(2:ℝ)^H.card:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun H _ _=>mul_nonneg (hWn H) (by positivity)
        _≤ _:=hmom
    have he30:exp 30≤ (2:ℝ)^45:=by
      have h6:exp 6≤ (2:ℝ)^9:=by have h1:(exp 1)^6≤ (2.72:ℝ)^6:=pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) 6;rw [← exp_nat_mul] at h1;norm_num at h1;linarith
      have h5:=pow_le_pow_left₀ (exp_pos 6).le h6 5;rw [← exp_nat_mul,← pow_mul] at h5
      simpa only [show ((5:ℕ):ℝ)*6=30 by norm_num,show 9*5=45 by rfl] using h5
    have hdiv:exp (30*(N:ℝ))/(2:ℝ)^(46*N)≤ 1/4:=by
      rw [show 30*(N:ℝ)=((N:ℕ):ℝ)*30 by ring,exp_nat_mul,pow_mul,← div_pow]
      have hs:exp 30/(2:ℝ)^46≤ 1/2:=by rw [div_le_iff₀ (by positivity),show (1/2:ℝ)*(2:ℝ)^46=(2:ℝ)^45 by norm_num];exact he30
      exact (pow_le_pow_left₀ (by positivity) hs N).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega:2≤ N)).trans (by norm_num))
    rw [← le_div_iff₀ (by positivity:(0:ℝ)<(2:ℝ)^(46*N))] at hmk;exact hmk.trans hdiv
  have hhiD:∑ H∈Eall.powerset,W H*(hiD H:ℝ)≤ (N:ℝ)/1000:=by
    have hpv:∀ v:Fin N,∑ H∈Eall.powerset,W H*(if 512<vD v H then (vD v H:ℝ) else 0)≤ 1/1000:=fun v=>by
      let Iv:G2 N:=Eall.filter fun e=>e.1=v∨e.2=v
      have hIc:Iv.card≤ N:=by
        let f:P2 N→Fin N:=fun e=>if e.1=v then e.2 else e.1
        have hi:Set.InjOn f (Iv:Set (P2 N)):=fun e₁ h1 e₂ h2 hf=>by
          have h1l:=(mem_filter.mp (mem_filter.mp h1).1).2;have h1v:=(mem_filter.mp h1).2
          have h2l:=(mem_filter.mp (mem_filter.mp h2).1).2;have h2v:=(mem_filter.mp h2).2
          dsimp only [f] at hf;split_ifs at hf with a1 a2 a2
          · exact Prod.ext (a1.trans a2.symm) hf
          · exact absurd (lt_trans (a1 ▸ h1l) (hf ▸ (h2v.resolve_left a2) ▸ h2l)) (lt_irrefl v)
          · exact absurd (lt_trans (a2 ▸ h2l) (hf.symm ▸ (h1v.resolve_left a1) ▸ h1l)) (lt_irrefl v)
          · exact Prod.ext hf ((h1v.resolve_left a1).trans (h2v.resolve_left a2).symm)
        exact (card_le_card_of_injOn f (fun _ _=>mem_univ _) hi).trans_eq (by rw [card_univ,Fintype.card_fin])
      let a:P2 N→ℝ:=fun e=>if e∈Iv then 2 else 1
      have hpH:∀ H∈Eall.powerset,∏ e∈H,a e=(2:ℝ)^(vD v H):=fun H hH=>by
        rw [← prod_filter_mul_prod_filter_not H (fun e=>e∈Iv)]
        have hfeq:H.filter (fun e=>e∈Iv)=H.filter (fun e=>e.1=v∨e.2=v):=by
          ext e;simp only [mem_filter,Iv];exact ⟨fun ⟨h1,h2⟩=>⟨h1,h2.2⟩,fun ⟨h1,h2⟩=>⟨h1,mem_powerset.mp hH h1,h2⟩⟩
        rw [prod_congr rfl (fun e he=>by simp [a,(mem_filter.mp he).2]:∀ e∈H.filter _,a e=(2:ℝ)),
          prod_const,hfeq,prod_eq_one fun e he=>by simp [a,(mem_filter.mp he).2],mul_one]
      have hpE:∏ e∈Eall,(1 - p+p*a e)=(1+p)^Iv.card:=by
        rw [← prod_filter_mul_prod_filter_not Eall (fun e=>e∈Iv)]
        have hfeq:Eall.filter (fun e=>e∈Iv)=Iv:=by ext e;simp [Iv]
        rw [show ∏ e∈Eall.filter (fun e=>e∈Iv),(1 - p+p*a e)=∏ _e∈Iv,(1+p) by rw [hfeq];exact prod_congr rfl fun e he=>by simp [a,he];ring,
          prod_const,prod_eq_one fun e he=>by simp [a,(mem_filter.mp he).2],mul_one]
      have hmom:∑ H∈Eall.powerset,W H*(2:ℝ)^(vD v H)≤ (2:ℝ)^120:=by
        rw [← sum_congr rfl fun H hH=>congrArg (W H*·) (hpH H hH),pw_prod,hpE]
        calc (1+p)^Iv.card≤ (exp p)^Iv.card:=pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp p]) _
          _=exp ((Iv.card:ℝ)*p):=by rw [← exp_nat_mul]
          _≤ exp 60:=exp_le_exp.mpr (by
              have h1:(Iv.card:ℝ)≤ (N:ℝ):=by exact_mod_cast hIc
              have h2:=mul_le_mul_of_nonneg_right h1 hp0
              have h3:(N:ℝ)*p=60:=by dsimp [p];field_simp [hNp.ne']
              linarith)
          _=(exp 1)^60:=by rw [← exp_nat_mul];norm_num
          _≤ (4:ℝ)^60:=pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) 60
          _=(2:ℝ)^120:=by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,← pow_mul]
      calc _≤ ∑ H∈Eall.powerset,W H*((2:ℝ)^(vD v H)/(2:ℝ)^140):=sum_le_sum fun H _ =>
              mul_le_mul_of_nonneg_left (by split_ifs with h;exacts [nat_le_two_pow_div140 h,by positivity]) (hWn H)
        _=(∑ H∈Eall.powerset,W H*(2:ℝ)^(vD v H))/(2:ℝ)^140:=by rw [sum_div];exact sum_congr rfl fun H _=>by ring
        _≤ (2:ℝ)^120/(2:ℝ)^140:=div_le_div_of_nonneg_right hmom (by positivity)
        _≤ 1/1000:=by rw [show (140:ℕ)=120+20 by rfl,pow_add,← div_div,div_self (by positivity)];norm_num
    simp_rw [show ∀ H,W H*(hiD H:ℝ)=∑ v:Fin N,W H*(if 512<vD v H then (vD v H:ℝ) else 0) from fun H=>by dsimp only [hiD];push_cast;rw [mul_sum]]
    rw [sum_comm];exact (sum_le_sum fun v _=>hpv v).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring)
  have hdel:∑ H∈Eall.powerset,W H*((del H).card:ℝ)≤ (N:ℝ)/10:=by
    have hpk:∀ k∈Finset.Icc 3 L,∀ hk:3≤ k,∑ H∈Eall.powerset,W H*((cyc k hk H).card:ℝ)≤ (60:ℝ)^k:=fun k _ hk=>by
      let InjV:Finset (Fin k→Fin N):=univ.filter Function.Injective
      have hrew:∀ H,W H*((cyc k hk H).card:ℝ)=∑ v∈InjV,if (∀ r:Fin k,nE (v r,v (cN (by omega) r))∈H) then W H else 0:=fun H=>by
        rw [show cyc k hk H=InjV.filter (fun v=>∀ r:Fin k,nE (v r,v (cN (by omega) r))∈H) by ext v;simp [cyc,InjV],sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm]
      simp_rw [hrew];rw [sum_comm]
      have hpv:∀ v∈InjV,∑ H∈Eall.powerset,(if (∀ r:Fin k,nE (v r,v (cN (by omega) r))∈H) then W H else 0)=p^k:=fun v hv=>by
        have hvi:Function.Injective v:=(mem_filter.mp hv).2
        let Cv:G2 N:=univ.image fun r:Fin k=>nE (v r,v (cN (by omega) r))
        have hCc:Cv.card=k:=by rw [card_image_of_injective _ (cycEdge_inj hk hvi),card_univ,Fintype.card_fin]
        have hCs:Cv⊆Eall:=fun e he=>by
          obtain ⟨r,_,rfl⟩:=mem_image.mp he;refine mem_filter.mpr ⟨mem_univ _,nE_lt fun h=>?_⟩
          have hv':r.val=(r.val+1) % k:=congrArg Fin.val (hvi h);have hr:=r.isLt
          by_cases h1:r.val+1=k;· rw [h1,Nat.mod_self] at hv';omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv';omega
        have hiff:∀ H,(∀ r:Fin k,nE (v r,v (cN (by omega) r))∈H)↔Cv⊆H:=fun H =>
          ⟨fun h e he=>by obtain ⟨r,_,rfl⟩:=mem_image.mp he;exact h r,fun h r=>h (mem_image.mpr ⟨r,mem_univ r,rfl⟩)⟩
        simp_rw [hiff,sum_ite,sum_const_zero,add_zero];rw [← hCc];exact pw_sub hCs p
      calc _=∑ _v∈InjV,p^k:=sum_congr rfl hpv
        _=(InjV.card:ℝ)*p^k:=by rw [sum_const,nsmul_eq_mul]
        _≤ (N:ℝ)^k*p^k:=by gcongr;exact_mod_cast ((card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]))
        _=(60:ℝ)^k:=by rw [← mul_pow];dsimp [p];field_simp [hNp.ne']
    have hdl:∀ H,W H*((del H).card:ℝ)≤ ∑ k∈Finset.Icc 3 L,if hk:3≤ k then W H*((cyc k hk H).card:ℝ) else 0:=fun H=>by
      have h1:(del H).card≤ ∑ k∈Finset.Icc 3 L,if hk:3≤ k then (cyc k hk H).card else 0:=
        card_biUnion_le.trans (sum_le_sum fun k _=>by split_ifs;exacts [card_image_le,by simp])
      have h2:((del H).card:ℝ)≤ ∑ k∈Finset.Icc 3 L,if hk:3≤ k then ((cyc k hk H).card:ℝ) else 0:=
        (Nat.cast_le.mpr h1).trans_eq (by push_cast;exact sum_congr rfl fun k _=>by split_ifs <;> rfl)
      exact (mul_le_mul_of_nonneg_left h2 (hWn H)).trans_eq (by rw [mul_sum];exact sum_congr rfl fun k _=>by split_ifs <;> simp)
    have hgm:∑ k∈Finset.Icc 3 L,(60:ℝ)^k≤ 2*(60:ℝ)^L:=by
      have h1:∑ k∈Finset.Icc 3 L,(60:ℝ)^k≤ ∑ k∈Finset.range (L+1),(60:ℝ)^k:=
        sum_le_sum_of_subset_of_nonneg (fun k hk=>mem_range.mpr (by have:=(mem_Icc.mp hk).2;omega)) fun _ _ _=>by positivity
      have h2:(∑ k∈Finset.range (L+1),(60:ℝ)^k)*59=(60:ℝ)^(L+1) - 1:=by have:=geom_sum_mul (60:ℝ) (L+1);linarith
      rw [pow_succ] at h2;linarith [show (0:ℝ)≤ (60:ℝ)^L by positivity]
    have hpl:2*(60:ℝ)^L≤ (N:ℝ)/10:=by
      have h60:(60:ℝ)^L≤ (128:ℝ)^L:=pow_le_pow_left₀ (by norm_num) (by norm_num) L
      have h128:(128:ℝ)^L≤ (N:ℝ)^(1/4:ℝ):=by
        have hl128:0<log 128:=log_pos (by norm_num)
        have hLl:(L:ℝ)≤ log (N:ℝ)/(4*log 128):=Nat.floor_le (div_nonneg (log_nonneg (by exact_mod_cast (show 1≤ N by omega))) (by positivity))
        have hm:(L:ℝ)*log 128≤ (1/4:ℝ)*log (N:ℝ):=by have:=(le_div_iff₀ (by positivity:(0:ℝ)<4*log 128)).mp hLl;linarith
        rw [← rpow_natCast (128:ℝ) L,rpow_def_of_pos (by norm_num:(0:ℝ)<128),rpow_def_of_pos hNp,mul_comm (log 128),mul_comm (log (N:ℝ))]
        exact exp_le_exp.mpr hm
      have hN14:2*(N:ℝ)^(1/4:ℝ)≤ (N:ℝ)/10:=by
        have h20:(20:ℝ)^4≤ (N:ℝ)^3:=(by norm_num:(20:ℝ)^4≤ (3000:ℝ)^3).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
        have h4:(2*(N:ℝ)^(1/4:ℝ))^4≤ ((N:ℝ)/10)^4:=by
          rw [mul_pow,← rpow_natCast ((N:ℝ)^(1/4:ℝ)) 4,← rpow_mul hNp.le];norm_num;rw [div_pow,le_div_iff₀ (by norm_num)]
          calc 16*(N:ℝ)*10^4=(20:ℝ)^4*(N:ℝ):=by ring
            _≤ (N:ℝ)^3*(N:ℝ):=mul_le_mul_of_nonneg_right h20 hNp.le
            _=_:=by ring
        exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (by positivity) h4
      linarith
    calc _≤ ∑ H∈Eall.powerset,∑ k∈Finset.Icc 3 L,if hk:3≤ k then W H*((cyc k hk H).card:ℝ) else 0:=sum_le_sum fun H _=>hdl H
      _=∑ k∈Finset.Icc 3 L,∑ H∈Eall.powerset,if hk:3≤ k then W H*((cyc k hk H).card:ℝ) else 0:=sum_comm
      _≤ ∑ k∈Finset.Icc 3 L,(60:ℝ)^k:=sum_le_sum fun k hk=>by have hk3:=(mem_Icc.mp hk).1;simp only [hk3,↓reduceDIte];exact hpk k hk hk3
      _≤ _:=hgm.trans hpl
  let bS:Finset (G2 N):=Eall.powerset.filter fun H=>N≤ hiD H+(del H).card
  have hbS:∑ H∈bS,W H≤ 1/4:=by
    have hmk:(∑ H∈bS,W H)*(N:ℝ)≤ (N:ℝ)/4:=
      calc _=∑ H∈bS,W H*(N:ℝ):=sum_mul ..
        _≤ ∑ H∈bS,W H*((hiD H:ℝ)+((del H).card:ℝ)):=sum_le_sum fun H hH=>mul_le_mul_of_nonneg_left (by have:=(mem_filter.mp hH).2;exact_mod_cast this) (hWn H)
        _≤ ∑ H∈Eall.powerset,W H*((hiD H:ℝ)+((del H).card:ℝ)):=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun H _ _=>mul_nonneg (hWn H) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _=(∑ H∈Eall.powerset,W H*(hiD H:ℝ))+∑ H∈Eall.powerset,W H*((del H).card:ℝ):=by simp_rw [mul_add,sum_add_distrib]
        _≤ (N:ℝ)/4:=by linarith only [hhiD,hdel,hNp]
    exact le_of_mul_le_mul_right (by linarith only [hmk]:(∑ H∈bS,W H)*(N:ℝ)≤ (1/4)*(N:ℝ)) hNp
  have hex:∃ H∈Eall.powerset,H∉bM∧H∉bC∧H∉bS:=by
    by_contra hall;push Not at hall
    have hsub:Eall.powerset⊆bM ∪ (bC ∪ bS):=fun H hH=>by
      by_cases h1:H∈bM;· exact mem_union_left _ h1
      · by_cases h2:H∈bC;exacts [mem_union_right _ (mem_union_left _ h2),mem_union_right _ (mem_union_right _ (hall H hH h1 h2))]
    have h1:(1:ℝ)≤ ∑ H∈bM ∪ (bC ∪ bS),W H:=by rw [← pw_one Eall p];exact sum_le_sum_of_subset_of_nonneg hsub fun H _ _=>hWn H
    have hu1:=sum_union_inter (s₁:=bM) (s₂:=bC ∪ bS) (f:=W);have hu2:=sum_union_inter (s₁:=bC) (s₂:=bS) (f:=W)
    have hn1:0≤ ∑ H∈bM ∩ (bC ∪ bS),W H:=sum_nonneg fun H _=>hWn H
    have hn2:0≤ ∑ H∈bC ∩ bS,W H:=sum_nonneg fun H _=>hWn H
    linarith only [h1,hu1,hu2,hn1,hn2,hbM,hbC,hbS]
  obtain ⟨H,hHp,hHm,hHc,hHs⟩:=hex
  have hHE:H⊆Eall:=mem_powerset.mp hHp
  have hHC:H.card≤ 46*N:=by by_contra h;push Not at h;exact hHc (mem_filter.mpr ⟨hHp,h⟩)
  have hbl:hiD H+(del H).card<N:=by by_contra h;push Not at h;exact hHs (mem_filter.mpr ⟨hHp,h⟩)
  have hmg:∀ σ:Fin N→Bool,6*N≤ (H.filter fun e=>σ e.1=σ e.2).card:=fun σ=>by
    by_contra h;push Not at h;exact hHm (mem_biUnion.mpr ⟨σ,mem_univ σ,mem_filter.mpr ⟨hHp,h⟩⟩)
  let G:G2 N:=(H.filter fun e=>vD e.1 H≤ 512∧vD e.2 H≤ 512) \ del H
  have hGH:G⊆H:=sdiff_subset.trans (filter_subset _ _)
  have hGl:∀ e∈G,e.1<e.2:=fun e he=>(mem_filter.mp (hHE (hGH he))).2
  refine ⟨G,hGl,(card_le_card hGH).trans hHC,fun v=>?_,?_,fun σ=>?_⟩
  · by_cases hne:(G.filter fun e=>e.1=v∨e.2=v).Nonempty
    · obtain ⟨e₀,he₀⟩:=hne;obtain ⟨he₀G,he₀v⟩:=mem_filter.mp he₀
      have hvd:vD v H≤ 512:=by have hb:=(mem_filter.mp (mem_sdiff.mp he₀G).1).2;rcases he₀v with rfl | rfl;exacts [hb.1,hb.2]
      exact (card_le_card fun e he=>mem_filter.mpr ⟨hGH (mem_filter.mp he).1,(mem_filter.mp he).2⟩).trans hvd
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty];omega
  · refine two_col G hGl fun k hk3 hkL ⟨v,hvi,hve⟩=>?_
    have he0d:nE (v ⟨0,by omega⟩,v ⟨1,by omega⟩)∈del H:=by
      refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk3,hkL⟩,?_⟩;simp only [hk3,↓reduceDIte]
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ v,hvi,fun r=>hGH (hve r)⟩,rfl⟩
    have he0G:nE (v ⟨0,by omega⟩,v ⟨1,by omega⟩)∈G:=by
      have h:=hve ⟨0,by omega⟩;rw [show cN (by omega:0<k) ⟨0,by omega⟩=⟨1,by omega⟩ from Fin.ext (by dsimp [cN];exact Nat.mod_eq_of_lt (by omega))] at h;exact h
    exact (mem_sdiff.mp he0G).2 he0d
  · let HD:=(univ:Finset (Fin N)).filter fun v=>512<vD v H
    have hsub:H.filter (fun e=>σ e.1=σ e.2)⊆(G.filter fun e=>σ e.1=σ e.2) ∪ (del H ∪ HD.biUnion fun v=>H.filter fun e=>e.1=v∨e.2=v):=fun e he=>by
      obtain ⟨heH,hsig⟩:=mem_filter.mp he
      by_cases h1:e∈del H;· exact mem_union_right _ (mem_union_left _ h1)
      · by_cases hd1:512<vD e.1 H
        · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨e.1,mem_filter.mpr ⟨mem_univ _,hd1⟩,mem_filter.mpr ⟨heH,Or.inl rfl⟩⟩))
        · by_cases hd2:512<vD e.2 H
          · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,hd2⟩,mem_filter.mpr ⟨heH,Or.inr rfl⟩⟩))
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heH,by omega,by omega⟩,h1⟩,hsig⟩)
    have hHD:(HD.biUnion fun v=>H.filter fun e=>e.1=v∨e.2=v).card≤ hiD H:=
      card_biUnion_le.trans_eq (by dsimp only [hiD,HD,vD];rw [sum_filter])
    have hle:=(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left hHD _)) _))
    have h6:=hmg σ;omega
lemma exists_good_graph_Ioc {N:ℕ} (hN:3000≤ N) :
    let I:=Finset.Ioc N (2*N)
    ∃ G:Finset (ℕ × ℕ),(∀ e∈G,e.1∈I∧e.2∈I∧e.1<e.2) ∧
      (∀ i∈I,(G.filter fun e=>e.1=i∨e.2=i).card≤ 512) ∧
      (∀ U:Finset ℕ,U⊆I→U.card≤ ⌊log (N:ℝ)/(4*log 128)⌋₊ →
        ∃ col:ℕ→Bool,∀ e∈G,e.1∈U→e.2∈U→col e.1≠col e.2) ∧
      (∀ (y:ℕ→ℝ) (δ:ℝ),0<δ →
        I.card+G.card≤ 6000*((I.filter fun i=>3*δ^2/4≤ |(y i)^2 - δ^2|).card +
          (G.filter fun e=>3*δ^2/4≤ (y e.1+y e.2)^2).card)):=by
  intro I;obtain ⟨Gf,hGl,hGc,hGd,hGcol,hGm⟩:=exists_good_graph_fin hN
  let emb:Fin N→ℕ:=fun k=>N+1+k.val
  have hei:Function.Injective emb:=fun a b h=>Fin.ext (by dsimp [emb] at h;omega)
  have hem:∀ k:Fin N,emb k∈I:=fun k=>mem_Ioc.mpr ⟨by dsimp [emb];omega,by dsimp [emb];omega⟩
  let G:Finset (ℕ × ℕ):=Gf.image fun e=>(emb e.1,emb e.2)
  have hGC:G.card=Gf.card:=card_image_of_injective _ fun _ _ h=>by simp only [Prod.mk.injEq] at h;exact Prod.ext (hei h.1) (hei h.2)
  have hGe:∀ e∈G,e.1∈I∧e.2∈I∧e.1<e.2:=fun e he=>by
    obtain ⟨ef,hef,rfl⟩:=mem_image.mp he;exact ⟨hem ef.1,hem ef.2,by dsimp [emb];exact Nat.add_lt_add_left (hGl ef hef) _⟩
  have hGdeg:∀ i∈I,(G.filter fun e=>e.1=i∨e.2=i).card≤ 512:=fun i hi=>by
    have hi1:=(mem_Ioc.mp hi).1;have hi2:=(mem_Ioc.mp hi).2;let v:Fin N:=⟨i - (N+1),by omega⟩
    have hve:emb v=i:=by dsimp [emb,v];omega
    have hsub:G.filter (fun e=>e.1=i∨e.2=i)⊆(Gf.filter fun ef=>ef.1=v∨ef.2=v).image fun ef=>(emb ef.1,emb ef.2):=fun e he=>by
      obtain ⟨heG,hei'⟩:=mem_filter.mp he;obtain ⟨ef,hef,rfl⟩:=mem_image.mp heG
      refine mem_image.mpr ⟨ef,mem_filter.mpr ⟨hef,?_⟩,rfl⟩
      rcases hei' with h1 | h2;exacts [Or.inl (hei (h1.trans hve.symm)),Or.inr (hei (h2.trans hve.symm))]
    exact ((card_le_card hsub).trans card_image_le).trans (hGd v)
  refine ⟨G,hGe,hGdeg,?_,?_⟩
  · intro U hUI hUc
    let Uf:Finset (Fin N):=(univ:Finset (Fin N)).filter fun k=>emb k∈U
    have hUfc:Uf.card≤ U.card:=by rw [(card_image_of_injective _ hei).symm];exact card_le_card fun n hn=>by obtain ⟨k,hk,rfl⟩:=mem_image.mp hn;exact (mem_filter.mp hk).2
    obtain ⟨colf,hcolf⟩:=hGcol Uf (hUfc.trans hUc)
    refine ⟨fun n=>if h:N<n∧n≤ 2*N then colf ⟨n - (N+1),by omega⟩ else false,fun e he he1 he2=>?_⟩
    obtain ⟨ef,hef,rfl⟩:=mem_image.mp he
    have hb1:=mem_Ioc.mp (hem ef.1);have hb2:=mem_Ioc.mp (hem ef.2)
    have hf1:(⟨emb ef.1 - (N+1),by omega⟩:Fin N)=ef.1:=Fin.ext (by dsimp [emb];omega)
    have hf2:(⟨emb ef.2 - (N+1),by omega⟩:Fin N)=ef.2:=Fin.ext (by dsimp [emb];omega)
    simp only [hb1,hb2,hf1,hf2];exact hcolf ef hef (mem_filter.mpr ⟨mem_univ _,he1⟩) (mem_filter.mpr ⟨mem_univ _,he2⟩)
  · intro y δ hδ
    let σ:Fin N→Bool:=fun k=>decide (0≤ y (emb k));let col:ℕ→Bool:=fun n=>decide (0≤ y n)
    let BV:=I.filter fun i=>3*δ^2/4≤ |(y i)^2 - δ^2|;let BE:=G.filter fun e=>3*δ^2/4≤ (y e.1+y e.2)^2
    let Mono:=G.filter fun e=>col e.1=col e.2
    have hMg:5*N≤ Mono.card:=by
      have hs:(Gf.filter fun ef=>σ ef.1=σ ef.2).image (fun ef=>(emb ef.1,emb ef.2))⊆Mono:=fun e he=>by
        obtain ⟨ef,hef,rfl⟩:=mem_image.mp he;obtain ⟨hefG,hsig⟩:=mem_filter.mp hef;exact mem_filter.mpr ⟨mem_image.mpr ⟨ef,hefG,rfl⟩,hsig⟩
      have hc:((Gf.filter fun ef=>σ ef.1=σ ef.2).image (fun ef=>(emb ef.1,emb ef.2))).card=(Gf.filter fun ef=>σ ef.1=σ ef.2).card:=
        card_image_of_injective _ fun _ _ h=>by simp only [Prod.mk.injEq] at h;exact Prod.ext (hei h.1) (hei h.2)
      exact (hGm σ).trans (hc ▸ card_le_card hs)
    have hMs:Mono⊆BE ∪ BV.biUnion (fun i=>G.filter fun e=>e.1=i∨e.2=i):=fun e he=>by
      obtain ⟨heG,hcol⟩:=mem_filter.mp he;have heI:=hGe e heG
      by_cases h1:e.1∈BV;· exact mem_union_right _ (mem_biUnion.mpr ⟨e.1,h1,mem_filter.mpr ⟨heG,Or.inl rfl⟩⟩)
      · by_cases h2:e.2∈BV;· exact mem_union_right _ (mem_biUnion.mpr ⟨e.2,h2,mem_filter.mpr ⟨heG,Or.inr rfl⟩⟩)
        · refine mem_union_left _ (mem_filter.mpr ⟨heG,?_⟩)
          have ha:|(y e.1)^2 - δ^2|<3*δ^2/4:=by by_contra h;push Not at h;exact h1 (mem_filter.mpr ⟨heI.1,h⟩)
          have hb:|(y e.2)^2 - δ^2|<3*δ^2/4:=by by_contra h;push Not at h;exact h2 (mem_filter.mpr ⟨heI.2.1,h⟩)
          have ha2:δ^2/4<(y e.1)^2:=by linarith [(abs_lt.mp ha).1]
          have hb2:δ^2/4<(y e.2)^2:=by linarith [(abs_lt.mp hb).1]
          have hpn:0≤ y e.1*y e.2:=by
            dsimp only [col] at hcol
            by_cases hy1:0≤ y e.1
            · simp only [hy1,decide_true] at hcol;exact mul_nonneg hy1 (of_decide_eq_true hcol.symm)
            · simp only [hy1,decide_false] at hcol;have hy2:=of_decide_eq_false hcol.symm;push Not at hy1 hy2;exact mul_nonneg_of_nonpos_of_nonpos hy1.le hy2.le
          have hpg:δ^2/4<y e.1*y e.2:=by
            have:(0:ℝ)<δ^2/4:=by positivity
            have:(δ^2/4)^2<(y e.1*y e.2)^2:=by rw [mul_pow];nlinarith
            nlinarith [sq_nonneg (y e.1*y e.2 - δ^2/4)]
          nlinarith
    have hMl:Mono.card≤ BE.card+512*BV.card:=
      calc _≤ BE.card+(BV.biUnion (fun i=>G.filter fun e=>e.1=i∨e.2=i)).card:=(card_le_card hMs).trans (card_union_le _ _)
        _≤ BE.card+∑ i∈BV,(G.filter fun e=>e.1=i∨e.2=i).card:=Nat.add_le_add_left card_biUnion_le _
        _≤ BE.card+∑ _i∈BV,512:=Nat.add_le_add_left (sum_le_sum fun i hi=>hGdeg i (mem_filter.mp hi).1) _
        _=_:=by rw [sum_const,smul_eq_mul,mul_comm]
    have hIc:I.card=N:=by dsimp only [I];rw [Nat.card_Ioc];omega
    change I.card+G.card≤ 6000*(BV.card+BE.card);omega
end Ux02Comb
section Ux02Main
open MeasureTheory Finset Real ZetaWindow HalfLog Uz03Proof Ux01Proof
open scoped Classical
private lemma pow_exp_int (m:ℕ):Integrable (fun x:ℝ=>|x|^m*exp (-|x|)):=by
  have hh:Integrable (fun x:ℝ=>exp (-|x|/2)):=by
    rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ))]
    exact ((integrableOn_exp_mul_Iic (by norm_num:(0:ℝ)<1/2) 0).congr_fun (fun x hx=>by rw [abs_of_nonpos hx];ring_nf) measurableSet_Iic).union
      ((integrableOn_exp_mul_Ioi (by norm_num:-(1/2:ℝ)<0) 0).congr_fun (fun x hx=>by rw [abs_of_pos hx];ring_nf) measurableSet_Ioi)
  have hf:(0:ℝ)<(m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
  refine (hh.const_mul ((2:ℝ)^m*(m.factorial:ℝ))).mono'
    ((continuous_abs.pow m).mul (continuous_exp.comp continuous_abs.neg)).aestronglyMeasurable (ae_of_all _ fun x=>?_)
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  have hp:=pow_div_factorial_le_exp (x:=|x|/2) (by positivity) m
  rw [div_pow,div_le_iff₀ hf,div_le_iff₀ (by positivity:(0:ℝ)<(2:ℝ)^m)] at hp
  rw [show exp (-|x|)=exp (-|x|/2)*exp (-|x|/2) by rw [← exp_add];congr 1;ring]
  have hc:exp (|x|/2)*exp (-|x|/2)=1:=by rw [← exp_add];ring_nf;exact exp_zero
  calc |x|^m*(exp (-|x|/2)*exp (-|x|/2))=(|x|^m*exp (-|x|/2))*exp (-|x|/2):=by ring
    _≤ ((exp (|x|/2)*(m.factorial:ℝ)*(2:ℝ)^m)*exp (-|x|/2))*exp (-|x|/2):=by gcongr
    _=(exp (|x|/2)*exp (-|x|/2))*((2:ℝ)^m*(m.factorial:ℝ)*exp (-|x|/2)):=by ring
    _=_:=by rw [hc,one_mul]
theorem Conjectures.TriangleLogSaving.Ux02 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
let mom := fun j (f : ℝ → ℝ) => ∫ x : ℝ, x^(2*(j:ℕ))*f x
let pos := fun f => ker f ∧ (∀ x, 0 < f x) ∧ mom 0 f = 1
∀ r s : ℕ, ∃ B : Finset ℕ, B.card = r+1 ∧ (∀ n ∈ B, 1 ≤ n) ∧
∃ f₀, pos f₀ ∧ ∀ A : ℝ, (s:ℝ)+3/2 < A → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let I := Finset.Ioc N (2*N)
let δ := (N:ℝ)^(-A)
let ok := fun f : ℝ → ℝ => pos f ∧ (∀ x, f₀ x/2 ≤ f x ∧ f x ≤ 3*f₀ x/2) ∧
 (∀ j : ℕ, j ≤ r → mom j f = mom j f₀) ∧
 (∀ n : ℕ, 1 ≤ n → n ∉ B ∪ I → f (node n) = f₀ (node n)) ∧
 (∀ j : ℕ, j ≤ s → ∀ x : ℝ, Real.exp |x| * |iteratedDeriv j (f-f₀) x| ≤ 1)
let y := fun (f : ℝ → ℝ) (i : ℕ) => f (node i)-f₀ (node i)
∃ G : Finset (ℕ × ℕ), (∀ e ∈ G, e.1 ∈ I ∧ e.2 ∈ I ∧ e.1 < e.2) ∧
 (∀ i ∈ I, (G.filter fun e => e.1=i ∨ e.2=i).card ≤ 512) ∧
 (∀ U : Finset ℕ, U ⊆ I → U.card ≤ ⌊Real.log N/(4*Real.log 128)⌋₊ →
   ∃ f, ok f ∧ (∀ i ∈ U, (y f i)^2 = δ^2) ∧
   (∀ e ∈ G, e.1 ∈ U → e.2 ∈ U → (y f e.1+y f e.2)^2 = 0)) ∧
 (∀ f, ok f →
   I.card + G.card ≤ 6000*((I.filter fun i => 3*δ^2/4 ≤ |(y f i)^2-δ^2|).card+
    (G.filter fun e => 3*δ^2/4 ≤ (y f e.1+y f e.2)^2).card))) := by
  intro _ _ _ _ _ _ _ _ _ r s;obtain ⟨B,hBc,hB1,hBli⟩:=exists_linIndep_nodes r (r+1) le_rfl
  let Lmap:(↥B→ℝ) →ₗ[ℝ] (Fin (r+1)→ℝ):=
    { toFun:=fun w j=>∑ k:↥B,w k*mom j.val (cardFun k.1)
      map_add':=fun _ _=>by ext j;simp [add_mul,sum_add_distrib]
      map_smul':=fun _ _=>by ext j;simp [mul_sum,mul_assoc] }
  have hLi:Function.Injective Lmap:=by
    rw [injective_iff_map_eq_zero];intro w hw
    have h0:=(linearIndependent_iff'.mp hBli) univ w (by ext j;simpa [Lmap,Finset.sum_apply] using congrFun hw j)
    ext k;exact h0 k (mem_univ k)
  let e:(↥B→ℝ) ≃ₗ[ℝ] (Fin (r+1)→ℝ):=
    LinearEquiv.ofBijective Lmap ⟨hLi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hBc])).mp hLi⟩
  let MB:ℝ:=(∑ k:↥B,∑ j:Fin (r+1),|e.symm (Pi.single j 1) k|)+1
  have hMB:0<MB:=by have:0≤ ∑ k:↥B,∑ j:Fin (r+1),|e.symm (Pi.single j 1) k|:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _;linarith
  have heb:∀ (v:Fin (r+1)→ℝ) (k:↥B),|e.symm v k|≤ MB*∑ j:Fin (r+1),|v j|:=fun v k=>by
    have hv:v=∑ j:Fin (r+1),v j • Pi.single j (1:ℝ):=by ext i;simp [Pi.single_apply]
    have hs:e.symm v k=∑ j:Fin (r+1),v j*e.symm (Pi.single j 1) k:=by
      conv_lhs=>rw [hv]
      rw [map_sum,Finset.sum_apply];exact sum_congr rfl fun j _=>by rw [map_smul,Pi.smul_apply,smul_eq_mul]
    rw [hs];refine (abs_sum_le_sum_abs _ _).trans ?_;rw [mul_sum]
    refine sum_le_sum fun j _=>?_;rw [abs_mul,mul_comm |v j|]
    have h1:=single_le_sum (f:=fun j':Fin (r+1)=>|e.symm (Pi.single j' 1) k|) (fun _ _=>abs_nonneg _) (mem_univ j)
    have h2:=single_le_sum (f:=fun k':↥B=>∑ j':Fin (r+1),|e.symm (Pi.single j' 1) k'|) (fun _ _=>sum_nonneg fun _ _=>abs_nonneg _) (mem_univ k)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  obtain ⟨g₀,hg₀k,cg,hcg,hgl⟩:=HalfLog.positive_kernel
  have hg₀p:∀ x:ℝ,0<g₀ x:=fun x=>lt_of_lt_of_le (mul_pos hcg (exp_pos _)) (hgl x)
  have hI0:0<∫ x:ℝ,g₀ x:=integral_pos_of_integrable_nonneg_ne_zero (hg₀k.2.1.1 0).continuous (HalfLog.Collision.integrable hg₀k) (fun x=>(hg₀p x).le) (hg₀p 0).ne'
  let f₀:ℝ→ℝ:=(∫ x:ℝ,g₀ x)⁻¹ • g₀
  have hf₀p:pos f₀:=⟨ker_smul _ hg₀k,fun x=>mul_pos (inv_pos.mpr hI0) (hg₀p x),by
    unfold mom f₀;simp only [mul_zero,pow_zero,one_mul,Pi.smul_apply,smul_eq_mul,integral_const_mul];exact inv_mul_cancel₀ hI0.ne'⟩
  let c₀:ℝ:=(∫ x:ℝ,g₀ x)⁻¹*cg;have hc₀:0<c₀:=mul_pos (inv_pos.mpr hI0) hcg
  have hf₀l:∀ x:ℝ,c₀*exp (-|x|)≤ f₀ x:=fun x=>by
    change (∫ y:ℝ,g₀ y)⁻¹*cg*exp (-|x|)≤ (∫ y:ℝ,g₀ y)⁻¹*g₀ x;rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hgl x) (inv_pos.mpr hI0).le
  refine ⟨B,hBc,hB1,f₀,hf₀p,fun A hA=>?_⟩
  choose Cfun hCp hCb using Ux02PartA.cardFun_ux02_bound
  let Cm:ℝ:=(∑ j∈Finset.range (s+1),Cfun j)+1
  have hCmp:0<Cm:=by have:0≤ ∑ j∈Finset.range (s+1),Cfun j:=sum_nonneg fun j _=>(hCp j).le;linarith
  have hCl:∀ j:ℕ,j≤ s→Cfun j≤ Cm:=fun j hj=>by have:=single_le_sum (f:=Cfun) (fun i _=>(hCp i).le) (mem_range.mpr (Nat.lt_succ_of_le hj));linarith
  let Im:ℝ:=(∑ m:Fin (r+1),∫ x:ℝ,|x|^(2*m.val)*exp (-|x|))+1
  have hImp:0<Im:=by
    have:0≤ ∑ m:Fin (r+1),∫ x:ℝ,|x|^(2*m.val)*exp (-|x|):=sum_nonneg fun _ _=>integral_nonneg fun _=>by positivity
    linarith
  have hmc:∀ (m:Fin (r+1)) (n:ℕ),1≤ n→|mom m.val (cardFun n)|≤ Cm*(n:ℝ)^(3/2:ℝ)*Im:=fun m n hn=>by
    have h0:∀ x:ℝ,|cardFun n x|≤ Cfun 0*(n:ℝ)^(3/2:ℝ)*exp (-|x|):=fun x=>by
      have hb:=hCb 0 n hn x;simp only [iteratedDeriv_zero,Nat.cast_zero,zero_add] at hb
      have hc:exp (-|x|)*exp |x|=1:=by rw [← exp_add,neg_add_cancel,exp_zero]
      calc |cardFun n x|=exp (-|x|)*(exp |x| * |cardFun n x|):=by rw [← mul_assoc,hc,one_mul]
        _≤ exp (-|x|)*(Cfun 0*(n:ℝ)^(3/2:ℝ)):=mul_le_mul_of_nonneg_left hb (exp_pos _).le
        _=_:=by ring
    unfold mom;refine abs_integral_le_integral_abs.trans ?_
    have hpt:∀ x:ℝ,|x^(2*m.val)*cardFun n x|≤ Cfun 0*(n:ℝ)^(3/2:ℝ)*(|x|^(2*m.val)*exp (-|x|)):=fun x=>by
      rw [abs_mul,abs_pow];exact (mul_le_mul_of_nonneg_left (h0 x) (by positivity)).trans_eq (by ring)
    have hi1:Integrable (fun x:ℝ=>|x^(2*m.val)*cardFun n x|):=
      ((pow_exp_int (2*m.val)).const_mul _).mono' (((continuous_pow (2*m.val)).mul ((cardFun_rapidKer hn).1.2.1.1 0).continuous).abs).aestronglyMeasurable
        (ae_of_all _ fun x=>by rw [norm_eq_abs,abs_abs];exact hpt x)
    have hIl:(∫ x:ℝ,|x|^(2*m.val)*exp (-|x|))≤ Im:=by
      have:=single_le_sum (f:=fun m':Fin (r+1)=>∫ x:ℝ,|x|^(2*m'.val)*exp (-|x|)) (fun _ _=>integral_nonneg fun _=>by positivity) (mem_univ m);linarith
    have hC0:=hCl 0 (Nat.zero_le s);have hnnI:0≤ ∫ x:ℝ,|x|^(2*m.val)*exp (-|x|):=integral_nonneg fun _=>by positivity
    calc _≤ ∫ x:ℝ,Cfun 0*(n:ℝ)^(3/2:ℝ)*(|x|^(2*m.val)*exp (-|x|)):=integral_mono hi1 ((pow_exp_int (2*m.val)).const_mul _) hpt
      _=Cfun 0*(n:ℝ)^(3/2:ℝ)*∫ x:ℝ,|x|^(2*m.val)*exp (-|x|):=integral_const_mul ..
      _≤ _:=by gcongr
  let KB:ℝ:=(∑ k:↥B,Cm*(k.1:ℝ)^((s:ℝ)+3/2))+1
  have hKB:0<KB:=by
    have:0≤ ∑ k:↥B,Cm*(k.1:ℝ)^((s:ℝ)+3/2):=sum_nonneg fun _ _=>by positivity
    linarith
  let Kt:ℝ:=(1+KB*MB*((r+1:ℕ):ℝ)*Im)*Cm*(2:ℝ)^((s:ℝ)+3/2)
  have hKt:0<Kt:=by positivity
  let ε:ℝ:=A - ((s:ℝ)+3/2);have hε:0<ε:=sub_pos.mpr hA
  let τ:ℝ:=min 1 (c₀/2);have hτ:0<τ:=lt_min zero_lt_one (half_pos hc₀)
  obtain ⟨N₂,hN₂⟩:=exists_nat_gt ((Kt/(ε/2)/τ)^(2/ε))
  let N₀:ℕ:=max 3000 (max (B.sup id+1) (max N₂ 1))
  refine ⟨N₀,by dsimp [N₀];omega,fun N hN=>?_⟩;intro I δ ok y
  have hN3:3000≤ N:=le_trans (le_max_left _ _) hN
  have hNp:(0:ℝ)<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hN1:(1:ℝ)≤ (N:ℝ):=by exact_mod_cast (show 1≤ N by omega)
  have hBN:∀ k∈B,k≤ N:=fun k hk=>by have h1:k≤ B.sup id:=le_sup (f:=id) hk;have h2:B.sup id+1≤ N₀:=(le_max_left _ _).trans (le_max_right _ _);omega
  have hN2:N₂≤ N:=le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hN
  have hsm:Kt*log (N:ℝ)*(N:ℝ)^(-ε)≤ τ:=by
    have hll:log (N:ℝ)≤ (2/ε)*(N:ℝ)^(ε/2):=by
      have h1:(ε/2)*log (N:ℝ)≤ (N:ℝ)^(ε/2):=by rw [rpow_def_of_pos hNp,mul_comm (log (N:ℝ))];linarith [add_one_le_exp ((ε/2)*log (N:ℝ))]
      have h3:=mul_le_mul_of_nonneg_left h1 (by positivity:0≤ 2/ε)
      rwa [show (2/ε)*((ε/2)*log (N:ℝ))=log (N:ℝ) by field_simp [hε.ne']] at h3
    have hpg:Kt/(ε/2)/τ≤ (N:ℝ)^(ε/2):=by
      have h1:=rpow_le_rpow (by positivity) (hN₂.le.trans (Nat.cast_le.mpr hN2)) (by positivity:0≤ ε/2)
      rwa [← rpow_mul (by positivity),show (2/ε)*(ε/2)=1 by field_simp [hε.ne'],rpow_one] at h1
    have hrc:(N:ℝ)^(ε/2)*(N:ℝ)^(-ε)=((N:ℝ)^(ε/2))⁻¹:=by rw [← rpow_add hNp,show ε/2+-ε=-(ε/2) by ring,rpow_neg hNp.le]
    calc _≤ Kt*((2/ε)*(N:ℝ)^(ε/2))*(N:ℝ)^(-ε):=by gcongr
      _=(Kt/(ε/2))*((N:ℝ)^(ε/2)*(N:ℝ)^(-ε)):=by field_simp [hε.ne']
      _=(Kt/(ε/2))*((N:ℝ)^(ε/2))⁻¹:=by rw [hrc]
      _≤ (Kt/(ε/2))*(Kt/(ε/2)/τ)⁻¹:=by gcongr
      _=_:=by field_simp [hKt.ne',hε.ne',hτ.ne']
  obtain ⟨G,hGe,hGd,hGc,hGv⟩:=Ux02Comb.exists_good_graph_Ioc hN3
  refine ⟨G,hGe,hGd,?_,fun f _=>hGv (y f) δ (rpow_pos_of_pos hNp (-A))⟩
  intro U hUI hUc;obtain ⟨col,hcol⟩:=hGc U hUI hUc
  let σ:ℕ→ℝ:=fun i=>if col i then 1 else -1
  have hσa:∀ i,|σ i|=1:=fun i=>by dsimp [σ];split_ifs <;> norm_num
  have hσ2:∀ i,(σ i)^2=1:=fun i=>by dsimp [σ];split_ifs <;> norm_num
  let H:ℝ→ℝ:=∑ i∈U,(σ i*δ) • cardFun i
  have hU1:∀ i∈U,1≤ i:=fun i hi=>by have:=(mem_Ioc.mp (hUI hi)).1;omega
  have hHk:ker H:=ker_finset_sum U _ fun i hi=>ker_smul _ (cardFun_rapidKer (hU1 i hi)).1
  let w:↥B→ℝ:=e.symm (fun m:Fin (r+1)=>mom m.val H)
  let D:ℝ→ℝ:=H - ∑ k:↥B,w k • cardFun k.1
  have hBk:ker (∑ k:↥B,w k • cardFun k.1):=ker_finset_sum univ _ fun k _=>ker_smul _ (cardFun_rapidKer (hB1 k.1 k.2)).1
  have hDk:ker D:=ker_sub hHk hBk
  have hUl:(U.card:ℝ)≤ log (N:ℝ):=by
    have hl128:(1:ℝ)<log 128:=by rw [← log_exp 1];exact log_lt_log (exp_pos 1) (by linarith [exp_one_lt_d9])
    have h1:(U.card:ℝ)≤ (⌊log (N:ℝ)/(4*log 128)⌋₊:ℝ):=by exact_mod_cast hUc
    have h2:=Nat.floor_le (div_nonneg (log_nonneg hN1) (by positivity:0≤ 4*log 128))
    have h3:log (N:ℝ)/(4*log 128)≤ log (N:ℝ):=by rw [div_le_iff₀ (by positivity)];nlinarith [log_nonneg hN1]
    linarith
  have hNcb:(N:ℝ)^(-A)*(N:ℝ)^((s:ℝ)+3/2)=(N:ℝ)^(-ε):=by rw [← rpow_add hNp];congr 1;dsimp [ε];ring
  have hHd:∀ j:ℕ,j≤ s→∀ x:ℝ,exp |x| * |iteratedDeriv j H x|≤ (U.card:ℝ)*Cm*(2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^(-ε):=fun j hj x=>by
    rw [show H=∑ i∈U,fun z=>(σ i*δ)*cardFun i z from sum_congr rfl fun i _=>by ext z;simp [smul_eq_mul],
      iteratedDeriv_finset_sum U _ j fun i hi=>contDiff_const.mul ((cardFun_rapidKer (hU1 i hi)).1.2.1.1 j)]
    calc _≤ exp |x| * ∑ i∈U,|iteratedDeriv j (fun z=>(σ i*δ)*cardFun i z) x|:=mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le
      _=∑ i∈U,exp |x| * |iteratedDeriv j (fun z=>(σ i*δ)*cardFun i z) x|:=mul_sum ..
      _≤ ∑ _i∈U,Cm*(2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^(-ε):=sum_le_sum fun i hi=>by
          rw [iteratedDeriv_const_mul_field,abs_mul,abs_mul,hσa i,one_mul,abs_of_pos (rpow_pos_of_pos hNp (-A))]
          have hi2:(i:ℝ)≤ 2*(N:ℝ):=by exact_mod_cast (mem_Ioc.mp (hUI hi)).2
          have hi1:(1:ℝ)≤ (i:ℝ):=by exact_mod_cast hU1 i hi
          have hp:(i:ℝ)^((j:ℝ)+3/2)≤ (2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^((s:ℝ)+3/2):=
            (rpow_le_rpow_of_exponent_le hi1 (add_le_add (Nat.cast_le.mpr hj) le_rfl)).trans
              ((rpow_le_rpow (by positivity) hi2 (by positivity)).trans_eq (mul_rpow (by norm_num) hNp.le))
          have hC:=hCl j hj;have hb:=hCb j i (hU1 i hi) x
          calc exp |x| * (δ*|iteratedDeriv j (cardFun i) x|)=δ*(exp |x| * |iteratedDeriv j (cardFun i) x|):=by ring
            _≤ δ*(Cfun j*(i:ℝ)^((j:ℝ)+3/2)):=mul_le_mul_of_nonneg_left hb (by positivity)
            _≤ δ*(Cm*((2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^((s:ℝ)+3/2))):=by gcongr
            _=Cm*(2:ℝ)^((s:ℝ)+3/2)*((N:ℝ)^(-A)*(N:ℝ)^((s:ℝ)+3/2)):=by dsimp [δ];ring
            _=_:=by rw [hNcb]
      _=_:=by rw [sum_const,nsmul_eq_mul];ring
  have hmH:∀ m:Fin (r+1),|mom m.val H|≤ (U.card:ℝ)*Cm*Im*(2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^(-ε):=fun m=>by
    dsimp only [H];rw [mom_finset_sum U _ m.val fun i hi=>ker_smul _ (cardFun_rapidKer (hU1 i hi)).1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _≤ ∑ _i∈U,Cm*Im*(2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^(-ε):=sum_le_sum fun i hi=>by
          rw [mom_smul,abs_mul,abs_mul,hσa i,one_mul,abs_of_pos (rpow_pos_of_pos hNp (-A))]
          have hi2:(i:ℝ)≤ 2*(N:ℝ):=by exact_mod_cast (mem_Ioc.mp (hUI hi)).2
          have hi1:(1:ℝ)≤ (i:ℝ):=by exact_mod_cast hU1 i hi
          have hp:(i:ℝ)^(3/2:ℝ)≤ (2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^((s:ℝ)+3/2):=
            (rpow_le_rpow_of_exponent_le hi1 (by linarith [Nat.cast_nonneg (α:=ℝ) s])).trans
              ((rpow_le_rpow (by positivity) hi2 (by positivity)).trans_eq (mul_rpow (by norm_num) hNp.le))
          calc δ*|mom m.val (cardFun i)|≤ δ*(Cm*(i:ℝ)^(3/2:ℝ)*Im):=mul_le_mul_of_nonneg_left (hmc m i (hU1 i hi)) (by positivity)
            _≤ δ*(Cm*((2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^((s:ℝ)+3/2))*Im):=by gcongr
            _=Cm*Im*(2:ℝ)^((s:ℝ)+3/2)*((N:ℝ)^(-A)*(N:ℝ)^((s:ℝ)+3/2)):=by dsimp [δ];ring
            _=_:=by rw [hNcb]
      _=_:=by rw [sum_const,nsmul_eq_mul];ring
  set Wb:ℝ:=MB*((r+1:ℕ):ℝ)*(U.card:ℝ)*Cm*Im*(2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^(-ε)
  have hwb:∀ k:↥B,|w k|≤ Wb:=fun k=>(heb _ k).trans (by
    have hs:∑ m:Fin (r+1),|mom m.val H|≤ ((r+1:ℕ):ℝ)*((U.card:ℝ)*Cm*Im*(2:ℝ)^((s:ℝ)+3/2)*(N:ℝ)^(-ε)):=
      (sum_le_sum fun m _=>hmH m).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hs hMB.le).trans_eq (by dsimp [Wb];ring))
  have hBd:∀ j:ℕ,j≤ s→∀ x:ℝ,exp |x| * |iteratedDeriv j (∑ k:↥B,w k • cardFun k.1) x|≤ KB*Wb:=fun j hj x=>by
    rw [show (∑ k:↥B,w k • cardFun k.1)=∑ k:↥B,fun z=>w k*cardFun k.1 z from sum_congr rfl fun k _=>by ext z;simp [smul_eq_mul],
      iteratedDeriv_finset_sum univ _ j fun k _=>contDiff_const.mul ((cardFun_rapidKer (hB1 k.1 k.2)).1.2.1.1 j)]
    have hWnn:0≤ Wb:=by positivity
    calc _≤ exp |x| * ∑ k:↥B,|iteratedDeriv j (fun z=>w k*cardFun k.1 z) x|:=mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le
      _=∑ k:↥B,exp |x| * |iteratedDeriv j (fun z=>w k*cardFun k.1 z) x|:=mul_sum ..
      _≤ ∑ k:↥B,Wb*(Cm*(k.1:ℝ)^((s:ℝ)+3/2)):=sum_le_sum fun k _=>by
          rw [iteratedDeriv_const_mul_field,abs_mul]
          have hk1:(1:ℝ)≤ (k.1:ℝ):=by exact_mod_cast hB1 k.1 k.2
          have hp:(k.1:ℝ)^((j:ℝ)+3/2)≤ (k.1:ℝ)^((s:ℝ)+3/2):=
            rpow_le_rpow_of_exponent_le hk1 (add_le_add (Nat.cast_le.mpr hj) le_rfl)
          have hC:=hCl j hj
          calc exp |x| * (|w k| * |iteratedDeriv j (cardFun k.1) x|)=|w k| * (exp |x| * |iteratedDeriv j (cardFun k.1) x|):=by ring
            _≤ Wb*(Cfun j*(k.1:ℝ)^((j:ℝ)+3/2)):=mul_le_mul (hwb k) (hCb j k.1 (hB1 k.1 k.2) x) (by positivity) hWnn
            _≤ _:=by gcongr
      _=Wb*∑ k:↥B,Cm*(k.1:ℝ)^((s:ℝ)+3/2):=(mul_sum ..).symm
      _≤ Wb*KB:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hWnn
      _=_:=by ring
  have hDd:∀ j:ℕ,j≤ s→∀ x:ℝ,exp |x| * |iteratedDeriv j D x|≤ τ:=fun j hj x=>by
    have hsub:iteratedDeriv j D x=iteratedDeriv j H x - iteratedDeriv j (∑ k:↥B,w k • cardFun k.1) x:=
      iteratedDeriv_fun_sub (hHk.2.1.1 j).contDiffAt (hBk.2.1.1 j).contDiffAt
    rw [hsub]
    have htri:exp |x| * |iteratedDeriv j H x - iteratedDeriv j (∑ k:↥B,w k • cardFun k.1) x| ≤
        exp |x| * |iteratedDeriv j H x|+exp |x| * |iteratedDeriv j (∑ k:↥B,w k • cardFun k.1) x|:=
      (mul_le_mul_of_nonneg_left (abs_sub _ _) (exp_pos |x|).le).trans_eq (mul_add ..)
    exact (htri.trans ((add_le_add (hHd j hj x) (hBd j hj x)).trans_eq (by dsimp [Kt,Wb];ring))).trans
      ((by gcongr:Kt*(U.card:ℝ)*(N:ℝ)^(-ε)≤ Kt*log (N:ℝ)*(N:ℝ)^(-ε)).trans hsm)
  have hDm:∀ j:ℕ,j≤ r→mom j D=0:=fun j hj=>by
    have hsm':mom j (∑ k:↥B,w k • cardFun k.1)=mom j H:=by
      rw [mom_finset_sum univ _ j fun k _=>ker_smul _ (cardFun_rapidKer (hB1 k.1 k.2)).1];simp_rw [mom_smul]
      exact congrFun (e.apply_symm_apply _) ⟨j,Nat.lt_succ_of_le hj⟩
    change mom j (H+-(∑ k:↥B,w k • cardFun k.1))=0
    rw [mom_add hHk (ker_neg hBk) j,show -(∑ k:↥B,w k • cardFun k.1)=(-1:ℝ) • (∑ k:↥B,w k • cardFun k.1) by ext z;simp,mom_smul,hsm'];ring
  let f:ℝ→ℝ:=f₀+D
  have hfb:∀ x:ℝ,f₀ x/2≤ f x∧f x≤ 3*f₀ x/2:=fun x=>by
    have h0:=hDd 0 (Nat.zero_le s) x;rw [iteratedDeriv_zero] at h0
    have hle:|D x|≤ f₀ x/2:=by
      have hc:exp (-|x|)*exp |x|=1:=by rw [← exp_add,neg_add_cancel,exp_zero]
      have h3:|D x|≤ c₀*exp (-|x|)/2:=
        calc |D x|=exp (-|x|)*(exp |x| * |D x|):=by rw [← mul_assoc,hc,one_mul]
          _≤ exp (-|x|)*(c₀/2):=mul_le_mul_of_nonneg_left (h0.trans (min_le_right _ _)) (exp_pos _).le
          _=_:=by ring
      exact h3.trans (div_le_div_of_nonneg_right (hf₀l x) zero_le_two)
    have h:=abs_le.mp hle;change f₀ x/2≤ f₀ x+D x∧f₀ x+D x≤ 3*f₀ x/2
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hfm:∀ j:ℕ,j≤ r→mom j f=mom j f₀:=fun j hj=>by change mom j (f₀+D)=mom j f₀;rw [mom_add hf₀p.1 hDk j,hDm j hj,add_zero]
  have hfok:ok f:=by
    refine ⟨⟨ker_add hf₀p.1 hDk,fun x=>lt_of_lt_of_le (half_pos (hf₀p.2.1 x)) (hfb x).1,(hfm 0 (Nat.zero_le r)).trans hf₀p.2.2⟩,hfb,hfm,?_,fun j hj x=>by rw [add_sub_cancel_left];exact (hDd j hj x).trans (min_le_left _ _)⟩
    intro n hn hnBI
    have hnB:n∉B:=fun h=>hnBI (mem_union_left _ h);have hnU:n∉U:=fun h=>hnBI (mem_union_right _ (hUI h))
    change f₀ (node n)+(H (node n) - (∑ k:↥B,w k • cardFun k.1) (node n))=f₀ (node n)
    have hHn:H (node n)=0:=by dsimp only [H];rw [Finset.sum_apply,sum_eq_zero];intro i hi;simp [cardFun_off (hU1 i hi) hn (fun h=>hnU (h ▸ hi))]
    have hBn:(∑ k:↥B,w k • cardFun k.1) (node n)=0:=by rw [Finset.sum_apply,sum_eq_zero];intro k _;simp [cardFun_off (hB1 k.1 k.2) hn (fun h=>hnB (h ▸ k.2))]
    rw [hHn,hBn,sub_self,add_zero]
  have hyv:∀ i∈U,y f i=σ i*δ:=fun i hi=>by
    have hi1:=hU1 i hi
    rw [show y f i=D (node i) by change (f₀ (node i)+D (node i)) - f₀ (node i)=D (node i);ring]
    change H (node i) - (∑ k:↥B,w k • cardFun k.1) (node i)=σ i*δ
    have hHi:H (node i)=σ i*δ:=by
      dsimp only [H];rw [Finset.sum_apply,sum_eq_single i]
      · simp [cardFun_diag hi1]
      · intro m hm hmi;simp [cardFun_off (hU1 m hm) hi1 (Ne.symm hmi)]
      · exact fun h=>absurd hi h
    have hBi:(∑ k:↥B,w k • cardFun k.1) (node i)=0:=by
      rw [Finset.sum_apply,sum_eq_zero];intro k _
      simp [cardFun_off (hB1 k.1 k.2) hi1 (by have:=hBN k.1 k.2;have:=(mem_Ioc.mp (hUI hi)).1;omega)]
    rw [hHi,hBi,sub_zero]
  refine ⟨f,hfok,fun i hi=>by rw [hyv i hi,mul_pow,hσ2 i,one_mul],fun e he he1 he2=>?_⟩
  rw [hyv e.1 he1,hyv e.2 he2];have hne:=hcol e he he1 he2
  have hs0:σ e.1+σ e.2=0:=by dsimp only [σ];cases h1:col e.1 <;> cases h2:col e.2 <;> simp [h1,h2] at hne ⊢
  calc (σ e.1*δ+σ e.2*δ)^2=((σ e.1+σ e.2)*δ)^2:=by ring
    _=0:=by rw [hs0,zero_mul,zero_pow two_ne_zero]
end Ux02Main
