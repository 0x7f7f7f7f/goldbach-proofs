import Mathlib

section
namespace R45
open scoped Classical
noncomputable section
def Rational (p : ℕ → ℝ) : Prop :=
      ∃ (d : ℕ) (u v : ℕ → ℝ), v 0 ≠ 0 ∧ 0 < d ∧
        ∀ t : ℝ, |t| < 1 →
        (∑ i ∈ Finset.range d, v i*t^i) * (∑' n, p n*t^n) =
        ∑ i ∈ Finset.range d, u i*t^i
def Pole (p : ℕ → ℝ) (R : ℝ) (a : ℕ) : Prop :=
      (∀ t : ℝ, 0 ≤ t → t < R → Summable (fun n => p n*t^n)) ∧
      ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ < R ∧ ∀ t : ℝ, R-δ < t → t < R →
        let F := (R-t)^a * ∑' n, p n*t^n
        F ≤ C ∧ 1 ≤ C*F
def Osc (p:ℕ→ℝ) (R:ℝ) (a:ℕ) : Prop :=
  (∃ (S : Finset ℂ) (A : ℂ → ℂ) (C : ℝ) (k : ℕ),
        1 ∈ S ∧ (∀ z ∈ S, ‖z‖ = 1) ∧ 0 < (A 1).re ∧ (A 1).im = 0 ∧
        0 < C ∧ 0 < k ∧
        let f := fun n : ℕ => ∑ z ∈ S, A z*z^n
        (∀ n : ℕ, 1 ≤ n →
          ‖((p n*R^n/(n:ℝ)^(a-1) : ℝ) : ℂ) - f n‖ ≤ C/n) ∧
        ∀ n : ℕ, ‖(∑ j ∈ Finset.range k, (f (n+1+j) - A 1))‖ <
          k*(A 1).re/2)
def Tail (p:ℕ→ℝ) (R:ℝ) (a:ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        let b := (∑' j : ℕ, p (n+1+j))*R^n
        b ≤ C*(n:ℝ)^(a-1) ∧ (n:ℝ)^(a-1) ≤ C*b
def Main : Prop :=
  ∀ (p : ℕ → ℝ) (R : ℝ) (a : ℕ), 1 < R → 0 < a →
    (∀ n, 0 ≤ p n) → HasSum p 1 → Rational p → Pole p R a → Osc p R a ∧ Tail p R a
end
end R45
end

section
namespace R45
noncomputable section
open Polynomial Filter Topology

variable {p : ℕ → ℝ} {R:ℝ} {a:ℕ}
def circleGen (p:ℕ→ℝ) (R:ℝ) (z:ℂ) : ℂ := ∑' n, (↑(p n*R^n):ℂ)*z^n

theorem normMajor (hn:∀ n, 0 ≤ p n) (hp:Pole p R a) (z:ℂ) (hz:‖z‖<R) :
    ‖∑' n, (p n:ℂ)*z^n‖ ≤ ∑' n, p n*‖z‖^n := by
  have he (n:ℕ) : ‖(p n:ℂ)*z^n‖ = p n*‖z‖^n := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n)]
  have h := hp.1 ‖z‖ (norm_nonneg z) hz
  refine (norm_tsum_le_tsum_norm (f:=fun n => (p n:ℂ)*z^n) ?_).trans ?_
  · simpa only [he] using h
  · exact le_of_eq (tsum_congr he)

theorem genNorm (hr:1<R) (hn:∀ n, 0 ≤ p n) (z:ℂ) (n:ℕ) :
    ‖(↑(p n*R^n):ℂ)*z^n‖ = p n*(R*‖z‖)^n := by
  have hr' : 0<R := by linarith
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (hn n) (pow_nonneg hr'.le _)),mul_pow,mul_assoc]

theorem genSum (hr:1<R) (hn:∀ n, 0 ≤ p n) (hp:Pole p R a) (z:ℂ) (hz:‖z‖<1) :
    HasSum (fun n => (↑(p n*R^n):ℂ)*z^n) (circleGen p R z) := by
  have hr' : 0<R := by linarith
  have h := hp.1 _ (mul_nonneg hr'.le (norm_nonneg z)) (mul_lt_of_lt_one_right hr' hz)
  exact (h.of_norm_bounded (fun n => (genNorm hr hn z n).le)).hasSum

theorem genAnalytic (hr:1<R) (hn:∀ n,0 ≤ p n) (hp:Pole p R a) :
    AnalyticOnNhd ℂ (circleGen p R) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  obtain ⟨r,hz',hl⟩ := exists_between hz
  have hr' : 0<R := by linarith
  have hr0 : 0<r := lt_of_le_of_lt (norm_nonneg _) hz'
  have h := hp.1 _ (mul_nonneg hr'.le hr0.le) (mul_lt_of_lt_one_right hr' hl)
  have hd : DifferentiableOn ℂ (circleGen p R) (Metric.ball (0:ℂ) r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun n (z:ℂ) => (↑(p n*R^n):ℂ)*z^n) h (fun i => ?_) Metric.isOpen_ball ?_
    · fun_prop
    intro n w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    rw [genNorm hr hn]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw.le hr'.le) n) (hn n)
  exact hd.analyticOnNhd Metric.isOpen_ball z (by simpa using hz')

def poly (R:ℝ) (d:ℕ) (u:ℕ→ℝ) : ℂ[X] :=
  ∑ i ∈ Finset.range d, C (u i:ℂ) * (C (R:ℂ) * X)^i

theorem polyReal (R x:ℝ) (d:ℕ) (u:ℕ→ℝ) :
    (poly R d u).eval (x:ℂ) = (↑(∑ i ∈ Finset.range d, u i*(R*x)^i):ℂ) := by
  simp [poly,eval_finsetSum]

theorem genReal (p:ℕ→ℝ) (R x:ℝ) :
    circleGen p R (x:ℂ) = (↑(∑' n, p n*(R*x)^n):ℂ) := by
  simp [circleGen,Complex.ofReal_tsum,mul_pow,mul_assoc]
set_option maxHeartbeats 600000 in
theorem ratio (hr:1<R) (hn:∀ n,0 ≤ p n) (hp:Pole p R a) (hq:Rational p) :
    ∃ P Q:ℂ[X], Q ≠ 0 ∧ (∀ z:ℂ, Q.eval z=0 → P.eval z≠0) ∧
      ∀ z:ℂ, ‖z‖<1 → Q.eval z * circleGen p R z=P.eval z := by
  obtain ⟨d,u,v,hv,hd,he⟩ := hq
  have h0 : (poly R d v).eval 0 ≠ 0 := by
    rw [← Complex.ofReal_zero,polyReal,Complex.ofReal_zero,Complex.ofReal_ne_zero,Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr hd)]
    · simpa using hv
    intro i _ hi
    simp [zero_pow hi]
  obtain ⟨P,Q,hP,hQ,hg⟩ := extract_gcd (poly R d u) (poly R d v)
  let D := gcd (poly R d u) (poly R d v)
  have hD : D.eval 0 ≠ 0 := by
    rw [hQ,eval_mul] at h0
    exact left_ne_zero_of_mul h0
  refine ⟨P,Q,?_,?_,?_⟩
  · intro h
    rw [hQ,h,mul_zero,eval_zero] at h0
    exact h0 rfl
  · intro z hz h
    have hu : IsUnit (X-C z) := isUnit_of_dvd_unit
      (dvd_gcd (dvd_iff_isRoot.mpr h) (dvd_iff_isRoot.mpr hz)) hg
    have hnz := (hu.map (evalRingHom z)).ne_zero
    simp at hnz
  · have ht : Tendsto (fun x:ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hf : ∃ᶠ z:ℂ in 𝓝[≠] 0, Q.eval z * circleGen p R z = P.eval z := by
      apply ht.frequently
      apply Eventually.frequently
      have hd0 : ∀ᶠ x:ℝ in 𝓝[>] 0, D.eval (x:ℂ) ≠ 0 :=
        ht.mono_right nhdsWithin_le_nhds |>.eventually
          ((D.continuous.tendsto 0).eventually (eventually_ne_nhds hD))
      have hl : ∀ᶠ x:ℝ in 𝓝[>] 0, |R*x| < 1 :=
        ((continuous_const.mul continuous_id').abs.continuousAt.eventually
          (gt_mem_nhds (by simp : |R*(0:ℝ)| < 1))).filter_mono nhdsWithin_le_nhds
      filter_upwards [hd0,hl] with x hdx hx
      have h1 : (poly R d v).eval (x:ℂ) * circleGen p R (x:ℂ) = (poly R d u).eval (x:ℂ) := by
        rw [polyReal,genReal,polyReal,← Complex.ofReal_mul,he (R*x) hx]
      change poly R d u = D * P at hP
      change poly R d v = D * Q at hQ
      rw [hP,hQ,eval_mul,eval_mul,mul_assoc] at h1
      exact mul_left_cancel₀ hdx h1
    have hQan : AnalyticOnNhd ℂ (fun z => Q.eval z) (Metric.ball 0 1) :=
      (AnalyticOnNhd.eval_polynomial Q).mono (Set.subset_univ _)
    have hPan : AnalyticOnNhd ℂ (fun z => P.eval z) (Metric.ball 0 1) :=
      (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
    intro z hz
    exact (hQan.mul (genAnalytic hr hn hp)).eqOn_of_preconnected_of_frequently_eq hPan
      (convex_ball (0:ℂ) 1).isPreconnected
      (Metric.mem_ball_self zero_lt_one) hf (by simpa using hz : z ∈ Metric.ball 0 1)
end
end R45
end

section
namespace R45
noncomputable section
open Polynomial Filter Topology
variable {p : ℕ → ℝ} {R:ℝ} {a:ℕ}

theorem radial (hr:1<R) (hn:∀ n,0 ≤ p n) (hp:Pole p R a) :
    ∃ K D:ℝ, 0<D ∧ ∀ᶠ t:ℝ in 𝓝[<] 1, 0<t ∧ t<1 ∧
      (∀ w:ℂ, ‖w‖=1 → (1-t)^a * ‖circleGen p R (w * t)‖ ≤ K) ∧
      1 ≤ D * ((1-t)^a * (circleGen p R (t:ℂ)).re) := by
  have hr' : 0<R := by linarith
  obtain ⟨C,δ,hc,hd,_,hh⟩ := hp.2
  refine ⟨C/R^a,C*R^a,by positivity,?_⟩
  have hlt : Tendsto (fun t:ℝ => R*t) (𝓝[<] 1) (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x:=R)).mul
      (show Tendsto (fun t:ℝ => t) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    hlt.eventually (lt_mem_nhds (show R-δ<R by linarith))] with t ht ht0 ht'
  change t<1 at ht
  have htR := mul_lt_of_lt_one_right hr' ht
  obtain ⟨h1,h2⟩ := hh (R*t) ht' htR
  rw [show R-R*t = R*(1-t) by ring, mul_pow] at h1 h2
  refine ⟨ht0,ht,?_,?_⟩
  · intro w hw
    have hi : ‖w*(t:ℂ)‖ = t := by
      rw [norm_mul,hw,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    have he : ‖circleGen p R (w*t)‖ ≤ ∑' n,p n * (R*t)^n := by
      have h : Summable fun n => ‖(↑(p n*R^n):ℂ)*(w*(t:ℂ))^n‖ :=
        (genSum hr hn hp _ (hi.trans_lt ht)).summable.norm
      simpa only [circleGen,genNorm hr hn,hi] using norm_tsum_le_tsum_norm h
    refine (mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr ht.le) a)).trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm _ (R^a),← mul_assoc]
    exact h1
  · rw [genReal,Complex.ofReal_re,mul_assoc,← mul_assoc (R^a)]
    exact h2

theorem rootsOutside {P Q:ℂ[X]} (hq:Q≠0) (hnz:∀ z:ℂ, Q.eval z=0 → P.eval z≠0)
    (he:∀ z:ℂ, ‖z‖<1 → Q.eval z * circleGen p R z=P.eval z) :
    ∀ z ∈ Q.roots, 1≤‖z‖ := by
  intro z hz
  have h : Q.eval z = 0 := (mem_roots hq).mp hz
  by_contra! h0
  exact hnz z h ((he z h0).symm.trans (by rw [h,zero_mul]))

theorem multiplicity {P Q:ℂ[X]} (hr:1<R) (hn:∀ n,0 ≤ p n) (hp:Pole p R a)
    (hq:Q≠0) (hnz:∀ z:ℂ, Q.eval z=0 → P.eval z≠0)
    (he:∀ z:ℂ, ‖z‖<1 → Q.eval z * circleGen p R z=P.eval z) (w:ℂ) (hw:‖w‖=1) :
    Q.rootMultiplicity w ≤ a := by
  obtain ⟨K,D,_,hb⟩ := radial hr hn hp
  by_contra! h
  have h0 : Q.eval w = 0 := (rootMultiplicity_pos hq).mp (by omega)
  obtain ⟨U,hU⟩ := (le_rootMultiplicity_iff hq (a:=w) (n:=a+1)).mp h
  have hwt : Tendsto (fun t:ℝ => w*t) (𝓝[<] 1) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x:=w)).mul
      ((Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ))))
  have hP := ((P.continuous.tendsto w).comp hwt).norm
  have hU' := ((U.continuous.tendsto w).comp hwt).norm
  have hsmall : Tendsto (fun t:ℝ => (1-t)*‖U.eval (w*t)‖*K) (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun t:ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa [Function.comp_def] using ((tendsto_const_nhds (x:=1) |>.sub ht).mul hU').mul_const K
  apply (norm_pos_iff.mpr (hnz w h0)).not_ge
  refine le_of_tendsto_of_tendsto hP hsmall ?_
  filter_upwards [hb] with t ht
  obtain ⟨ht0,ht1,hb,_⟩ := ht
  have hwt' : ‖w*(t:ℂ)‖ < 1 := by
    rwa [norm_mul,hw,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
  have hi : ‖w*(t:ℂ)-w‖ = 1-t := by
    rw [← mul_sub_one,norm_mul,hw,one_mul,norm_sub_rev,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht1)]
  change ‖P.eval (w*t)‖ ≤ _
  rw [← he (w*t) hwt',hU,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
    norm_mul,norm_mul,norm_pow,hi,pow_succ]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hb w hw)
    (mul_nonneg (sub_nonneg.mpr ht1.le) (norm_nonneg (U.eval (w*t)))))
end
end R45
end

section
namespace R45
noncomputable section
open Polynomial Filter Topology
open scoped Classical
variable {p : ℕ → ℝ} {R:ℝ} {a:ℕ}

theorem realUp : Tendsto (fun t:ℝ => (t:ℂ)) (𝓝[<] 1) (𝓝 1) := by
  simpa using (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))

theorem dropPow {j:ℕ} (hj:0<j) :
    Tendsto (fun t:ℝ => (1-(t:ℂ))^j) (𝓝[<] 1) (𝓝 0) := by
  simpa [zero_pow hj.ne'] using ((tendsto_const_nhds (x:=(1:ℂ))).sub realUp).pow j

theorem termLimit (ha:0<a) (w b:ℂ) (j:ℕ) (hm:w=1 → j<a) :
    Tendsto (fun t:ℝ => (1-(t:ℂ))^a * (b / (1 - w⁻¹*t)^(j+1))) (𝓝[<] 1)
      (𝓝 (if w=1 ∧ j+1=a then b else 0)) := by
  by_cases hw : w=1
  · subst w
    have hj := hm rfl
    simp only [inv_one,one_mul, true_and]
    have hs : (fun t:ℝ => b * (1-(t:ℂ))^(a-(j+1))) =ᶠ[𝓝[<] 1]
        fun t:ℝ => (1-(t:ℂ))^a*(b/(1-(t:ℂ))^(j+1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : 1-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (by
        rw [Ne,← Complex.ofReal_one,Complex.ofReal_inj]
        exact (ne_of_gt ht))
      rw [pow_sub₀ _ hne hj,div_eq_mul_inv]
      ac_rfl
    refine Tendsto.congr' hs ?_
    split
    · next he => simp [he]
    · next he =>
        simpa using (dropPow (show 0<a-(j+1) by omega)).const_mul b
  · simp only [hw, false_and, ite_false]
    have hne : 1-w⁻¹*(1:ℂ)≠0 := by
      rw [mul_one,ne_eq,sub_eq_zero,eq_comm,inv_eq_one];exact hw
    have hd := ((tendsto_const_nhds (x:=(1:ℂ))).sub (realUp.const_mul w⁻¹)).pow (j+1)
    simpa using (dropPow ha).mul ((tendsto_const_nhds (x:=b)).div hd (pow_ne_zero _ hne))

theorem leadingLimit (ha:0<a) (S:Finset ℂ) (m:ℂ→ℕ) (U:ℂ[X]) (B:ℂ→ℕ→ℂ) (hm:m 1≤a)
    (he:∀ z:ℂ, ‖z‖<1 → circleGen p R z =
      U.eval z + ∑ w∈S,∑ j∈Finset.range (m w),B w j/(1-w⁻¹*z)^(j+1)) :
    Tendsto (fun t:ℝ => (1-(t:ℂ))^a * circleGen p R t) (𝓝[<] 1)
      (𝓝 (if 1∈S ∧ m 1=a then B 1 (a-1) else 0)) := by
  have ht := tendsto_finsetSum S (fun w _ =>
    tendsto_finsetSum (Finset.range (m w)) (fun j hj => termLimit ha w (B w j) j (by
      intro hw
      subst w
      exact (Finset.mem_range.mp hj).trans_le hm)))
  have hz := ((dropPow ha).mul ((U.continuous.tendsto 1).comp realUp)).add ht
  rw [zero_mul,zero_add] at hz
  have h1 : (∑ w∈S, ∑ j∈Finset.range (m w),
      if w=1 ∧ j+1=a then B w j else 0) = if 1∈S ∧ m 1=a then B 1 (a-1) else 0 := by
    by_cases hs : (1:ℂ) ∈ S
    · rw [Finset.sum_eq_single_of_mem 1 hs]
      · simp only [hs,true_and,show ∀ j:ℕ, j+1=a ↔ j=a-1 from fun j => by omega,
          Finset.sum_ite_eq',Finset.mem_range]
        split <;> split <;> first | rfl | omega
      · intro w _ hw
        simp [hw]
    · simp only [hs,false_and,ite_false]
      exact Finset.sum_eq_zero fun w hw => by
        have h : w≠1 := by rintro rfl; contradiction
        simp [h]
  rw [h1] at hz
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with t ht ht0
  have hi : ‖(t:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact ht
  simp only [Function.comp_apply,he _ hi,mul_add,Finset.mul_sum]

theorem positiveLead (hr:1<R) (ha:0<a) (hn:∀ n,0 ≤ p n) (hp:Pole p R a)
    (S:Finset ℂ) (m:ℂ→ℕ) (U:ℂ[X]) (B:ℂ→ℕ→ℂ) (hm:m 1≤a)
    (he:∀ z:ℂ, ‖z‖<1 → circleGen p R z =
      U.eval z + ∑ w∈S,∑ j∈Finset.range (m w),B w j/(1-w⁻¹*z)^(j+1)) :
    1 ∈ S ∧ m 1 = a ∧ 0 < (B 1 (a-1)).re ∧ (B 1 (a-1)).im=0 := by
  let L := if 1∈S ∧ m 1=a then B 1 (a-1) else 0
  have hl := leadingLimit ha S m U B hm he
  obtain ⟨K,D,hd,hb⟩ := radial hr hn hp
  have h1 : 1 ≤ D*L.re := by
    refine ge_of_tendsto (((Complex.continuous_re.tendsto L).comp hl).const_mul D) ?_
    filter_upwards [hb] with t ht
    simpa only [Function.comp_apply,← Complex.ofReal_one,← Complex.ofReal_sub,
        ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using ht.2.2.2
  have h2 : L.im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto L).comp hl) ?_
    simp only [Function.comp_def,genReal,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_im]
    exact tendsto_const_nhds
  have hpos : 0<L.re := pos_of_mul_pos_right (by linarith : 0<D * L.re) hd.le
  by_cases h : 1∈S ∧ m 1=a
  · simp only [L,h] at hpos h2
    exact ⟨h.1,h.2,hpos,h2⟩
  · simp [L,h] at hpos
end
end R45
end

section
namespace R45
open Polynomial
open scoped Classical

theorem partFrac (P Q : ℂ[X]) (hq : Q ≠ 0) (hb : ∀ z ∈ Q.roots, 1 ≤ ‖z‖) :
    ∃ (U : ℂ[X]) (B : ℂ → ℕ → ℂ), ∀ z : ℂ, ‖z‖ < 1 →
      P.eval z / Q.eval z = U.eval z +
        ∑ w ∈ Q.roots.toFinset, ∑ j ∈ Finset.range (Q.rootMultiplicity w),
          B w j / (1 - w⁻¹*z)^(j+1) := by
  let D := {z : ℂ // ‖z‖ < 1}
  let E : ℂ[X] →+* D → ℂ := RingHom.pi (fun z : D => evalRingHom z.val)
  let _ : Algebra ℂ[X] (D → ℂ) := E.toAlgebra
  have ev (p : ℂ[X]) (z : D) : (algebraMap ℂ[X] (D → ℂ) p) z = p.eval z.val := rfl
  let S := Q.roots.toFinset
  let g : ℂ → ℂ[X] := fun w => X - C w
  let gi : ℂ → D → ℂ := fun w z => (z.val - w)⁻¹
  have hb' (w : ℂ) (hw : w ∈ S) := hb w (Multiset.mem_toFinset.mp hw)
  have hi (w : ℂ) (hw : w ∈ S) : gi w * algebraMap ℂ[X] (D → ℂ) (g w) = 1 := by
    funext z
    have hz : z.val ≠ w := fun h => (z.property.trans_le (hb' w hw)).ne (congrArg norm h)
    simp only [Pi.mul_apply, Pi.one_apply, ev, gi, g, eval_sub, eval_X, eval_C]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hz)
  have hg (w : ℂ) (_ : w ∈ S) : (g w).Monic := monic_X_sub_C _
  have hgg : Set.Pairwise (S : Set ℂ) (fun w v => IsCoprime (g w) (g v)) :=
    fun _ _ _ _ h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  obtain ⟨U,r,hr,he⟩ := mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (C Q.leadingCoeff⁻¹ * P) hg hgg (fun w => Q.rootMultiplicity w) hi
  let B : ℂ → ℕ → ℂ := fun w j =>
    if hj : j < Q.rootMultiplicity w then (r w ⟨j,hj⟩).coeff 0 / (-w)^(j+1) else 0
  refine ⟨U,B,fun z hz => ?_⟩
  have h := congrFun he (⟨z,hz⟩ : D)
  simp only [Pi.mul_apply, Pi.add_apply, Finset.prod_apply, Finset.sum_apply, Pi.pow_apply,
    ev, gi, eval_mul, eval_C] at h
  have hqz : Q.eval z = Q.leadingCoeff * ∏ w ∈ S, (z-w)^(Q.rootMultiplicity w) := by
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots, Finset.prod_multiset_map_count]
    simp only [count_roots, S]
  rw [hqz, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
  simp only [← inv_pow]
  rw [show P.eval z * (Q.leadingCoeff⁻¹ * ∏ w ∈ S, (z-w)⁻¹ ^ Q.rootMultiplicity w) =
          Q.leadingCoeff⁻¹ * P.eval z * ∏ w ∈ S, (z-w)⁻¹ ^ Q.rootMultiplicity w by
        field_simp [leadingCoeff_ne_zero.mpr hq], h]
  refine congrArg (U.eval z + ·) (Finset.sum_congr rfl fun w hw => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j => B w j / (1 - w⁻¹*z)^(j+1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr' := hr w hw j
  rw [show g w = X - C w by rfl, degree_X_sub_C] at hr'
  have hc := degree_le_zero_iff.mp (Nat.WithBot.lt_one_iff_le_zero.mp hr')
  have hw' : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hb' w hw))
  have hzw : z-w = (-w)*(1-w⁻¹*z) := by field_simp; ring
  rw [hc, eval_C, hzw, inv_pow, mul_pow]
  simp only [B, dite_eq_left j.isLt, mul_inv, div_eq_mul_inv, mul_assoc]

open FormalMultilinearSeries
open scoped NNReal

private theorem hasSeries {s : ℕ → ℂ} {f : ℂ → ℂ}
    (he : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => s n*z^n) (f z)) :
    HasFPowerSeriesAt f (ofScalars ℂ s) 0 := by
  let r : ℝ≥0 := 1/2
  have hr : (r:ℝ) < 1 := by norm_num [r]
  have h : ‖((r:ℝ):ℂ)‖ = (r:ℝ) := by simp
  refine ⟨r, le_radius_of_summable _ ?_, by norm_num [r], ?_⟩
  · simpa only [ofScalars_norm, norm_mul, norm_pow, h] using
      (he ((r:ℝ):ℂ) (h.trans_lt hr)).summable.norm
  · intro z hz
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hz
    simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using he z (hz.trans hr)

theorem coefficients (s : ℕ → ℂ) (S : Finset ℂ) (m : ℂ → ℕ) (U : ℂ[X])
    (B : ℂ → ℕ → ℂ) (hb : ∀ w ∈ S, 1 ≤ ‖w‖)
    (he : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => s n*z^n)
      (U.eval z + ∑ w ∈ S, ∑ j ∈ Finset.range (m w), B w j / (1-w⁻¹*z)^(j+1))) :
    ∀ n : ℕ, s n = U.coeff n +
      ∑ w ∈ S, ∑ j ∈ Finset.range (m w), B w j * (↑((n+j).choose j):ℂ) * (w⁻¹)^n := by
  let b := fun w j n => B w j * (↑((n+j).choose j):ℂ) * (w⁻¹)^n
  let u : ℕ → ℂ := fun n => U.coeff n + ∑ w ∈ S, ∑ j ∈ Finset.range (m w), b w j n
  suffices h : s = u from fun n => congrFun h n
  apply ofScalars_series_injective ℂ ℂ
  refine (hasSeries he).eq_formalMultilinearSeries (hasSeries ?_)
  intro z hz
  have hu : HasSum (fun n => U.coeff n * z^n) (U.eval z) := by
    rw [eval_eq_sum_range]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), zero_mul]
  have h (w : ℂ) (hw : w ∈ S) (j : ℕ) (_ : j ∈ Finset.range (m w)) :
      HasSum (fun n => b w j n * z^n) (B w j / (1-w⁻¹*z)^(j+1)) := by
    have h' : ‖w⁻¹*z‖ < 1 := by
      rw [norm_mul, norm_inv]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hb w hw))) hz
    simpa only [b, mul_pow, mul_assoc, one_mul, div_eq_mul_inv] using
      (hasSum_choose_mul_geometric_of_norm_lt_one j h').mul_left (B w j)
  simpa only [u, add_mul, Finset.sum_mul] using hu.add (hasSum_sum fun w hw => hasSum_sum (h w hw))
end R45
end

section
namespace R45
open scoped Classical

private theorem binomBound (j n : ℕ) (hn : 1 ≤ n) :
    (((n+j).choose j:ℕ):ℝ) ≤ 2^j * (n:ℝ)^j := by
  have h : (n+j).choose j ≤ 2^j*n^j := by
    rw [← mul_pow]
    exact (Nat.choose_add_le_add_one_pow n j).trans (Nat.pow_le_pow_left (by omega) j)
  exact_mod_cast h

private theorem binomError (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(↑((n+j).choose j):ℂ) / (n:ℂ)^j - 1 / (j.factorial:ℂ)‖ ≤ C/n := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, fun n hn => ?_⟩
    simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one,
      sub_self, norm_zero]
    positivity
  | succ j ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨C + 2^j, by positivity, fun n hn => ?_⟩
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hd : ((j+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have he : (↑((n+(j+1)).choose (j+1)):ℂ) =
        ((n:ℂ) + ↑(j+1:ℕ)) * ↑((n+j).choose j) / ↑(j+1:ℕ) := by
      apply (eq_div_iff hd).mpr
      exact_mod_cast (by rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, Nat.add_assoc])
    have hstep : (↑((n+(j+1)).choose (j+1)):ℂ) / (n:ℂ)^(j+1) -
        1 / (↑((j+1).factorial):ℂ) =
        ((↑((n+j).choose j):ℂ) / (n:ℂ)^j - 1 / (j.factorial:ℂ)) / ↑(j+1:ℕ) +
        (↑((n+j).choose j):ℂ) / (n:ℂ)^j / n := by
      rw [he, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
      ring
    rw [hstep, add_div]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by simp)).trans (h n hn)
    · rw [norm_div, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (binomBound j n hn))
        (by positivity)

private theorem smallMode {j d : ℕ} {w : ℂ} (hw : 1 ≤ ‖w‖) (hd : ‖w‖ = 1 → j < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(↑((n+j).choose j):ℂ) * (w⁻¹)^n / (n:ℂ)^d‖ ≤ C/n := by
  have hb : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      (n:ℝ)^(j+1) * ‖w⁻¹‖^n ≤ D * (n:ℝ)^d := by
    rcases hw.eq_or_lt with h | h
    · refine ⟨1,one_pos,fun n hn => ?_⟩
      rw [norm_inv, ← h, inv_one, one_pow, mul_one, one_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hn) (hd h.symm)
    · have hr : ‖‖w⁻¹‖‖ < 1 := by rw [norm_norm, norm_inv]; exact inv_lt_one_of_one_lt₀ h
      let f := fun n : ℕ => (n:ℝ)^(j+1) * ‖w⁻¹‖^n
      have hs : Summable f := summable_pow_mul_geometric_of_norm_lt_one (j+1) hr
      have hf (n : ℕ) : 0 ≤ f n := by unfold f; positivity
      have hD : 0 ≤ ∑' n, f n := tsum_nonneg hf
      refine ⟨(∑' n, f n) + 1, by positivity, fun n hn => ?_⟩
      apply (hs.le_tsum n (fun l _ => hf l)).trans
      exact le_trans (by linarith : (∑' n, f n) ≤ (∑' n, f n)+1)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hn)))
  obtain ⟨D,hD,hu⟩ := hb
  refine ⟨2^j*D,by positivity,fun n hn => ?_⟩
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2^j * (n:ℝ)^j) * ‖w⁻¹‖^n * n := by gcongr; exact binomBound j n hn
    _ = 2^j * ((n:ℝ)^(j+1) * ‖w⁻¹‖^n) := by ring
    _ ≤ 2^j * (D * (n:ℝ)^d) := mul_le_mul_of_nonneg_left (hu n hn) (by positivity)
    _ = _ := by ring

theorem errorBound (a m : ℕ) (w : ℂ) (B : ℕ → ℂ) (ha : 0 < a) (hw : 1 ≤ ‖w‖)
    (hm : ‖w‖ = 1 → m ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(∑ j ∈ Finset.range m, B j * (↑((n+j).choose j):ℂ) * (w⁻¹)^n) / (n:ℂ)^(a-1) -
        (if ‖w‖ = 1 ∧ m = a then B (a-1) / (↑((a-1).factorial):ℂ) else 0) * (w⁻¹)^n‖ ≤ C/n := by
  let c := if ‖w‖ = 1 ∧ m = a then B (a-1) / (↑((a-1).factorial):ℂ) else 0
  let M : ℕ → ℂ := fun j => if j = a-1 then c else 0
  have hs : (∑ j ∈ Finset.range m, M j) = c := by
    simp only [M, Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · unfold c
      rw [ite_eq_right (by omega)]
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ‖B j * (↑((n+j).choose j):ℂ) * (w⁻¹)^n / (n:ℂ)^(a-1) - M j * (w⁻¹)^n‖ ≤ C/n := by
    by_cases hp : ‖w‖ = 1 ∧ m = a ∧ j = a-1
    · rcases hp with ⟨hw',hm',rfl⟩
      obtain ⟨C,hC,he⟩ := binomError (a-1)
      refine ⟨‖B (a-1)‖*C, by positivity, fun n hn => ?_⟩
      have hM : M (a-1) = B (a-1) / (↑((a-1).factorial):ℂ) := by simp [M,c,hw',hm']
      rw [hM, show B (a-1) * (↑((n+(a-1)).choose (a-1)):ℂ) * (w⁻¹)^n / (n:ℂ)^(a-1) -
            B (a-1) / (↑((a-1).factorial):ℂ) * (w⁻¹)^n =
            B (a-1) * ((↑((n+(a-1)).choose (a-1)):ℂ) / (n:ℂ)^(a-1) -
              1 / (↑((a-1).factorial):ℂ)) * (w⁻¹)^n by ring,
          norm_mul, norm_mul, norm_pow, norm_inv, hw', inv_one, one_pow, mul_one, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (he n hn) (norm_nonneg _)
    · have hM : M j = 0 := by
        unfold M c
        split_ifs with h₁ h₂
        · exact (hp ⟨h₂.1,h₂.2,h₁⟩).elim
        · rfl
        · rfl
      have hd (h : ‖w‖ = 1) : j < a-1 := by
        have := hm h
        rw [Finset.mem_range] at hj
        by_contra h'
        exact hp ⟨h,by omega,by omega⟩
      obtain ⟨C,hC,he⟩ := smallMode hw hd
      refine ⟨‖B j‖*C,by positivity,fun n hn => ?_⟩
      rw [hM, zero_mul, sub_zero, mul_assoc, mul_div_assoc, norm_mul, mul_div_assoc ‖B j‖]
      exact mul_le_mul_of_nonneg_left (he n hn) (norm_nonneg (B j))
  choose! C hC he using hterm
  have hc : 0 ≤ ∑ j ∈ Finset.range m, C j := Finset.sum_nonneg hC
  refine ⟨(∑ j ∈ Finset.range m, C j) + 1, by positivity, fun n hn => ?_⟩
  change ‖_ - c * (w⁻¹)^n‖ ≤ _
  rw [← hs, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun j hj => he j hj n hn))
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
end R45
end

section
namespace R45

theorem cancel (S : Finset ℂ) (A : ℂ → ℂ) (h1 : 1 ∈ S) (hn : ∀ z ∈ S, ‖z‖ = 1)
    (hp : 0 < (A 1).re) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ,
      ‖∑ j ∈ Finset.range k, ((∑ z ∈ S, A z*z^(n+1+j)) - A 1)‖ < k*(A 1).re/2 := by
  classical
  let B := ∑ z ∈ S.erase 1, ‖A z‖ * (2/‖z-1‖)
  have hb : 0 ≤ B := Finset.sum_nonneg fun z _ => by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (B / ((A 1).re/2))
  have hk0 : 0 < (k:ℝ) := (by positivity : 0 ≤ B/((A 1).re/2)).trans_lt hk
  refine ⟨k,by exact_mod_cast hk0,?_⟩
  intro n
  have he (j : ℕ) : (∑ z ∈ S, A z*z^(n+1+j)) - A 1 =
      ∑ z ∈ S.erase 1, A z*z^(n+1)*z^j := by
    rw [Finset.sum_erase_eq_sub h1]
    simp only [pow_add _ (n+1) j, mul_assoc, one_pow, mul_one]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine lt_of_le_of_lt (le_trans (norm_sum_le _ _) (show _ ≤ B from ?_)) ?_
  · apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz1,hzs⟩ := Finset.mem_erase.mp hz
    rw [← Finset.mul_sum, geom_sum_eq hz1,norm_mul,norm_mul,norm_pow,hn z hzs,one_pow,
      mul_one,norm_div]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_pow,hn z hzs,one_pow,norm_one];norm_num)
  · rw [mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mp hk

end R45
end

section
namespace R45
noncomputable section
open Polynomial Filter Topology
open scoped Classical
variable {p : ℕ → ℝ} {R:ℝ} {a:ℕ}

def wave (a:ℕ) (m:ℂ→ℕ) (B:ℂ→ℕ→ℂ) (w:ℂ) :=
  if ‖w‖=1 ∧ m w=a then B w (a-1) / (↑((a-1).factorial):ℂ) else 0

theorem polynomialSmall (U:ℂ[X]) (d:ℕ) : ∃ C:ℝ, 0<C ∧ ∀ n:ℕ, 1≤n →
    ‖U.coeff n / (n:ℂ)^d‖ ≤ C/n := by
  let f (n:ℕ) := ‖U.coeff n / (n:ℂ)^d‖ * (n:ℝ)
  have h0 (n:ℕ) : 0 ≤ f n := by unfold f;positivity
  have hh : 0 ≤ ∑ n∈U.support,f n := Finset.sum_nonneg fun i _ => h0 i
  refine ⟨(∑ n∈U.support,f n)+1,by linarith,fun n hn => ?_⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr
  by_cases he : n∈U.support
  · exact le_trans (Finset.single_le_sum (fun i _ => h0 i) he) (by linarith)
  · rw [mem_support_iff,not_not] at he
    rw [he,zero_div,norm_zero,zero_mul]
    linarith

theorem summing (ha:0<a) (S:Finset ℂ) (m:ℂ→ℕ) (U:ℂ[X]) (B:ℂ→ℕ→ℂ)
    (hb:∀ w∈S,1≤‖w‖) (hm:∀ w:ℂ, ‖w‖=1 → m w≤a)
    (he:∀ z:ℂ, ‖z‖<1 → circleGen p R z =
      U.eval z + ∑ w∈S,∑ j∈Finset.range (m w),B w j/(1-w⁻¹*z)^(j+1))
    (hr:1<R) (hn:∀ n,0≤p n) (hp:Pole p R a) :
    ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,1≤n →
      ‖(↑(p n*R^n/(n:ℝ)^(a-1)):ℂ) - ∑ w∈S,wave a m B w * (w⁻¹)^n‖ ≤ C/n := by
  have hc := coefficients (fun n => (↑(p n*R^n):ℂ)) S m U B hb (fun z hz =>
    (he z hz) ▸ genSum hr hn hp z hz)
  have hE (w:ℂ) (hw:w∈S) := errorBound a (m w) w (B w) ha (hb w hw) (hm w)
  choose! D hD hE' using hE
  have hsum : 0 ≤ ∑ w∈S,D w := Finset.sum_nonneg fun w hw => (hD w hw).le
  obtain ⟨K,hK,hk⟩ := polynomialSmall U (a-1)
  refine ⟨K+∑ w∈S,D w,by positivity,fun n h => ?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,hc n,add_div,
    Finset.sum_div,add_sub_assoc,← Finset.sum_sub_distrib,add_div]
  refine (norm_add_le _ _).trans (add_le_add (hk n h) ?_)
  rw [Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => hE' w hw n h)

theorem reindex (S:Finset ℂ) (m:ℂ→ℕ) (B:ℂ→ℕ→ℂ) (a n:ℕ) :
    (∑ z∈(S.filter fun w => ‖w‖=1).image Inv.inv,wave a m B z⁻¹ * z^n) =
      ∑ w∈S,wave a m B w * (w⁻¹)^n := by
  rw [Finset.sum_image (fun i _ j _ h => inv_injective h)]
  simp only [inv_inv,Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ => by
    by_cases h:‖w‖=1 <;> simp [wave,h]
theorem oscillation (hr:1<R) (ha:0<a) (hn:∀ n,0≤p n) (hq:Rational p)
    (hp:Pole p R a) : Osc p R a := by
  obtain ⟨P,Q,hQ,hnz,hPQ⟩ := ratio hr hn hp hq
  have hb := rootsOutside hQ hnz hPQ
  have hm := multiplicity hr hn hp hQ hnz hPQ
  obtain ⟨U,B,hB⟩ := partFrac P Q hQ hb
  let S := Q.roots.toFinset
  let m := fun w => Q.rootMultiplicity w
  have he (z:ℂ) (hz:‖z‖<1) : circleGen p R z =
      U.eval z + ∑ w∈S,∑ j∈Finset.range (m w),B w j/(1-w⁻¹*z)^(j+1) := by
    have h0 : Q.eval z ≠ 0 := fun h => hz.not_ge (hb z ((mem_roots hQ).mpr h))
    rw [← hB z hz,← hPQ z hz,mul_div_cancel_left₀ _ h0]
  obtain ⟨h1,hma,hpos,him⟩ := positiveLead hr ha hn hp S m U B (hm 1 norm_one) he
  obtain ⟨C,hC,hap⟩ := summing ha S m U B
    (fun w hw => hb w (Multiset.mem_toFinset.mp hw)) hm he hr hn hp
  let T := (S.filter fun w => ‖w‖=1).image Inv.inv
  let A (z:ℂ) := wave a m B z⁻¹
  have hA : A 1 = B 1 (a-1) / (↑((a-1).factorial):ℂ) := by simp [A,wave,hma]
  have hT : 1∈T := Finset.mem_image.mpr ⟨1,Finset.mem_filter.mpr ⟨h1,norm_one⟩,inv_one⟩
  have hu : ∀ z∈T, ‖z‖=1 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    rw [norm_inv,(Finset.mem_filter.mp hw).2,inv_one]
  have hB1 : B 1 (a-1) = ((B 1 (a-1)).re:ℂ) :=
    Complex.ext (by simp) (by simp [him])
  have heq : A 1 = (↑((B 1 (a-1)).re / (↑((a-1).factorial):ℝ)):ℂ) := by
    rw [hA,Complex.ofReal_div,Complex.ofReal_natCast,← hB1]
  have hp1 : 0<(A 1).re := by rw [heq,Complex.ofReal_re];positivity
  obtain ⟨k,hk,hk'⟩ := cancel T A hT hu hp1
  refine ⟨T,A,C,k,hT,hu,hp1,by rw [heq,Complex.ofReal_im],hC,hk,?_,hk'⟩
  intro n h
  unfold T A
  simp only [reindex]
  exact hap n h
end
end R45
end

section
namespace R45

private theorem block {f : ℕ → ℂ} {a : ℂ} {k : ℕ} (n : ℕ)
    (h : ‖∑ j ∈ Finset.range k, (f (n+1+j)-a)‖ < k*a.re/2) :
    ∃ j < k, a.re/2 ≤ (f (n+1+j)).re := by
  by_contra! hbad
  have hh := (neg_le_abs _).trans_lt ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.re_sum] at hh
  have hsum : (∑ j ∈ Finset.range k, (f (n+1+j)-a).re) ≤
      ∑ _j ∈ Finset.range k, -(a.re/2) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Complex.sub_re]
    linarith [hbad j (Finset.mem_range.mp hj)]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  linarith

private theorem bounds (p : ℕ → ℝ) (R : ℝ) (a : ℕ) (ho : Osc p R a) :
    (∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → p n*R^n ≤ M * (n:ℝ)^(a-1)) ∧
    ∃ u : ℝ, 0 < u ∧ ∃ L : ℕ, ∀ n : ℕ, ∃ j < L,
      u * (n:ℝ)^(a-1) ≤ p (n+1+j)*R^(n+1+j) := by
  obtain ⟨S,A,C,k,_,hz,ha,_,hc,_,happrox,hblock⟩ := ho
  let f := fun n : ℕ => ∑ z ∈ S, A z*z^n
  let b := fun n : ℕ => p n * R^n / (n:ℝ)^(a-1)
  have herr (n : ℕ) (hn : 1 ≤ n) : |b n - (f n).re| ≤ C/n := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm ((b n:ℂ) - f n)).trans (happrox n hn)
  constructor
  · let M := ∑ z ∈ S, ‖A z‖
    have hm : 0 ≤ M := Finset.sum_nonneg fun z _ => norm_nonneg _
    refine ⟨C+M,by positivity,?_⟩
    intro n hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^(a-1))).mp
    have hnf : (f n).re ≤ M := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      apply Finset.sum_le_sum
      intro z h
      rw [norm_mul,norm_pow,hz z h,one_pow,mul_one]
    change b n ≤ _
    linarith [(abs_le.mp (herr n hn)).2, div_le_self hc.le hn1]
  · obtain ⟨N,hN⟩ := exists_nat_gt (C/( (A 1).re/4))
    refine ⟨(A 1).re/4,by positivity,N+k,?_⟩
    intro n
    obtain ⟨j,hj,hbig⟩ := block (f:=f) (a:=A 1) (k:=k) (n+N) (hblock _)
    let m := n+1+(N+j)
    have hm : 1 ≤ m := by unfold m;omega
    have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
    have hNm : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by unfold m;omega)
    have hb : C/m ≤ (A 1).re/4 := by
      rw [div_le_iff₀ hmr,mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp (hN.trans_le hNm) |>.le
    rw [show n+N+1+j = m by unfold m;omega] at hbig
    have hlow : (A 1).re/4 ≤ b m := by linarith [(abs_le.mp (herr m hm)).1]
    refine ⟨N+j,by omega,?_⟩
    apply le_trans _ ((le_div_iff₀ (by positivity : 0 < (m:ℝ)^(a-1))).mp hlow)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show n ≤ m by unfold m;omega)) _) (by positivity)

private theorem upperTerm (p : ℕ → ℝ) (R M : ℝ) (d : ℕ) (hr0 : 0 < R) (hM : 0 < M)
    (hm : ∀ n : ℕ, 1 ≤ n → p n*R^n ≤ M*(n:ℝ)^d)
    (n : ℕ) (hn1 : 1 ≤ (n:ℝ)) (j : ℕ) :
    p (n+1+j)*R^n ≤ M*2^d*(n:ℝ)^d*(((j+1:ℕ):ℝ)^d*R⁻¹^(j+1)) := by
  let m := n+1+j
  have hmn : (m:ℝ) ≤ 2*n*((j+1:ℕ):ℝ) := by
    dsimp [m]
    push_cast
    nlinarith only [hn1,show 0 ≤ (j:ℝ) by positivity]
  calc
    _ = p m*R^m*R⁻¹^(j+1) := by
      change p (n+1+j)*_ = p (n+1+j)*R^(n+1+j)*_
      rw [show n+1+j = n+(j+1) by omega,pow_add,inv_pow, mul_assoc,mul_assoc,
        mul_inv_cancel₀ (by positivity),mul_one]
    _ ≤ M*(2*n*((j+1:ℕ):ℝ))^d*R⁻¹^(j+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (hm m (by unfold m;omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmn _) hM.le)
    _ = _ := by rw [mul_pow,mul_pow];ring

theorem sumTail (p : ℕ → ℝ) (R : ℝ) (a : ℕ) (hr : 1 < R)
    (hn : ∀ n, 0 ≤ p n) (hs : Summable p) (ho : Osc p R a) : Tail p R a := by
  obtain ⟨⟨M,hM,hm⟩,u,hu,L,hl⟩ := bounds p R a ho
  have hr0 := zero_lt_one.trans hr
  let d := a-1
  let w := fun j : ℕ => ((j+1:ℕ):ℝ)^d * R⁻¹^(j+1)
  have hw : Summable w :=
    (summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^d * R⁻¹^j) 1).mpr (summable_pow_mul_geometric_of_norm_lt_one d
      (show ‖R⁻¹‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos (by positivity)];exact inv_lt_one_of_one_lt₀ hr))
  let D := M*2^d*(∑' j, w j)
  let E := R^L/u
  refine ⟨max 1 (max D E),le_max_left _ _,?_⟩
  intro n h1 b
  let g := fun j => p (n+1+j)
  have hg : Summable g := by
    simpa only [g, Nat.add_comm (n+1)] using (summable_nat_add_iff (f:=p) (n+1)).mpr hs
  have hg0 (j : ℕ) : 0 ≤ g j := hn _
  have hb : 0 ≤ b := mul_nonneg (tsum_nonneg hg0) (by positivity)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show D ≤ max 1 (max D E) from (le_max_left _ _).trans (le_max_right _ _))
      (show 0 ≤ (n:ℝ)^d by positivity))
    have hterm (j : ℕ) : g j*R^n ≤ M*2^d*(n:ℝ)^d*w j :=
      upperTerm p R M d hr0 hM hm n hn1 j
    calc
      _ = ∑' j, g j * R^n := (hg.tsum_mul_right (R^n)).symm
      _ ≤ ∑' j, M*2^d*(n:ℝ)^d*w j :=
        (hg.mul_right (R^n)).tsum_le_tsum hterm (hw.mul_left (M*2^d*(n:ℝ)^d))
      _ = _ := by rw [hw.tsum_mul_left];unfold D;ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show E ≤ max 1 (max D E) from (le_max_right _ _).trans (le_max_right _ _)) hb)
    obtain ⟨j,hj,hjl⟩ := hl n
    have hlow : u*(n:ℝ)^d ≤ b * R^L := by
      calc
        _ ≤ g j * R^(n+1+j) := hjl
        _ ≤ (∑' j, g j) * R^(n+L) :=
          mul_le_mul (hg.le_tsum j (fun k _ => hg0 k))
            (pow_le_pow_right₀ hr.le (by omega)) (by positivity) (tsum_nonneg hg0)
        _ = _ := by rw [pow_add,← mul_assoc]
    unfold E
    rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm _ u,mul_comm (R^L)]
    exact hlow

theorem tail (p : ℕ → ℝ) (R : ℝ) (a : ℕ) (hr : 1 < R) (_ha : 0 < a)
    (hn : ∀ n, 0 ≤ p n) (hs : HasSum p 1) (ho : Osc p R a) : Tail p R a :=
  sumTail p R a hr hn hs.summable ho

end R45
end

section
namespace R45
noncomputable section

private theorem weighted {p : ℕ → ℝ} {q c : ℝ} {a : ℕ} (hq : 1 < q) (hc : 0 < c)
    (hn : ∀ n, 0 ≤ p n) (hs : Summable p) (ho : Osc p (q^c) a) :
    let f := fun n => p n/q^n
    (∀ n, 0 ≤ f n) ∧ Summable f ∧ Tail f (q^(1+c)) a := by
  intro f
  have hq0 := zero_lt_one.trans hq
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg (hn n) (by positivity)
  have hfs : Summable f := Summable.of_nonneg_of_le hf
    (fun n => div_le_self (hn n) (one_le_pow₀ hq.le)) hs
  refine ⟨hf,hfs,sumTail f _ _ (Real.one_lt_rpow hq (by positivity)) hf hfs ?_⟩
  obtain ⟨S,A,C,k,h1,h2,h3,h4,h5,h6,h7,h8⟩ := ho
  refine ⟨S,A,C,k,h1,h2,h3,h4,h5,h6,?_,h8⟩
  intro n hn'
  have he : f n * (q^(1+c))^n = p n * (q^c)^n := by
    unfold f
    rw [Real.rpow_add hq0,Real.rpow_one,mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [he]
  exact h7 n hn'

private def cut (f : ℕ → ℝ) (q W T : ℝ) : ℝ :=
  ∑' j, if T < W*q^j then f j else 0

private theorem findPower (q W T : ℝ) (hq : 1 < q) (hw : 0 < W) :
    ∃ m : ℕ, T < W*q^(m+1) ∧ (1 ≤ m → W*q^m ≤ T) := by
  have h : ∃ m : ℕ, T < W*q^(m+1) := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (T/W) hq
    refine ⟨m,?_⟩
    rw [mul_comm W]
    exact (div_lt_iff₀ hw).mp (hm.trans_le (pow_le_pow_right₀ hq.le (by omega)))
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  intro hm
  have hn := le_of_not_gt (Nat.find_min h (show Nat.find h-1 < Nat.find h by omega))
  rwa [Nat.sub_add_cancel hm] at hn

private theorem cutBounds {f : ℕ → ℝ} {q W : ℝ}
    (hq : 1 < q) (hw : 0 < W) (hn : ∀ n, 0 ≤ f n) (hs : Summable f)
    (T : ℝ) (m : ℕ) (hT : T < W*q^(m+1)) (hl : 1 ≤ m → W*q^m ≤ T) :
    (∑' j, f (m+1+1+j)) ≤ cut f q W T ∧ cut f q W T ≤ ∑' j, f j ∧
    (1 ≤ m → cut f q W T = ∑' j, f (m+1+j)) := by
  let g := fun j => if T < W*q^j then f j else 0
  have h0 (j : ℕ) : 0 ≤ g j := by unfold g;split;exact hn _;exact le_rfl
  have h1 (j : ℕ) : g j ≤ f j := by unfold g;split;exact le_rfl;exact hn _
  have hg := Summable.of_nonneg_of_le h0 h1 hs
  have htail (k : ℕ) (hk : m+1 ≤ k) :
      (∑ j ∈ Finset.range k, g j) + ∑' j, f (k+j) = cut f q W T := by
    have he (j : ℕ) : g (j+k) = f (k+j) := by
      have hbig := hT.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq.le (show m+1 ≤ j+k by omega)) hw.le)
      rw [show g (j+k) = f (j+k) from ite_eq_left hbig,Nat.add_comm j k]
    simpa only [he] using! hg.sum_add_tsum_nat_add k
  refine ⟨?_,hg.tsum_le_tsum h1 hs,?_⟩
  · rw [← htail (m+1+1) (by omega)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => h0 _)
  · intro hm
    have hz : (∑ j ∈ Finset.range (m+1), g j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hw.le).trans (hl hm)
      exact ite_eq_right (not_lt.mpr hle)
    rw [← htail (m+1) le_rfl,hz,zero_add]

private theorem discrete {f : ℕ → ℝ} {q W R : ℝ} {a : ℕ}
    (hq : 1 < q) (hw : 0 < W) (hr : 1 < R) (hn : ∀ n, 0 ≤ f n)
    (hs : Summable f) (ht : Tail f R a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ T : ℝ, 2 ≤ T → ∃ n : ℕ, 1 ≤ n ∧ T ≤ W*q^n ∧
      q^n ≤ (q+q/W)*T ∧ cut f q W T * R^n ≤ B*(n:ℝ)^(a-1) ∧
      (n:ℝ)^(a-1) ≤ B*(cut f q W T * R^n) := by
  obtain ⟨C,hc,hc'⟩ := ht
  let B := max (C*R) ((∑' j, f j)*R)
  have hr0 := zero_lt_one.trans hr
  have hq0 := zero_lt_one.trans hq
  have hCR : C*R ≤ B := le_max_left _ _
  have hC : C ≤ B := (le_mul_of_one_le_right (by linarith : 0 ≤ C) hr.le).trans hCR
  refine ⟨B,hc.trans hC,?_⟩
  intro T hT
  have ht0 : 0 < T := by linarith
  obtain ⟨m,hup,hlo⟩ := findPower q W T hq hw
  obtain ⟨h1,h2,h3⟩ := cutBounds hq hw hn hs T m hup hlo
  refine ⟨m+1,by omega,hup.le,?_,?_,?_⟩
  · by_cases hm : 1 ≤ m
    · calc
        _ = q^m*q := pow_succ _ _
        _ ≤ T/W*q := mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hw).mpr (by rw [mul_comm];exact hlo hm)) hq0.le
        _ = q/W*T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hq0.le) ht0.le
    · rw [show m = 0 by omega,zero_add,pow_one]
      exact (le_mul_of_one_le_right hq0.le (show 1 ≤ T by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht0.le)
  · by_cases hm : 1 ≤ m
    · rw [h3 hm,pow_succ,← mul_assoc]
      calc
        _ ≤ C*(m:ℝ)^(a-1)*R := mul_le_mul_of_nonneg_right (hc' m hm).1 hr0.le
        _ = C*R*(m:ℝ)^(a-1) := by ring
        _ ≤ _ := mul_le_mul hCR (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.le_succ m) _) (by positivity) (by linarith)
    · rw [show m = 0 by omega,zero_add,pow_one,Nat.cast_one,one_pow,mul_one]
      exact (mul_le_mul_of_nonneg_right h2 hr0.le).trans (le_max_right _ _)
  · have h0 : 0 ≤ ∑' j, f (m+1+1+j) := tsum_nonneg fun _ => hn _
    exact (hc' (m+1) (by omega)).2.trans
      (mul_le_mul hC (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_nonneg h0 (by positivity)) (by linarith))

private theorem scaleBound {q W K r : ℝ} (hq : 1 < q) (hw : 0 < W) (hk : 0 < K)
    (hr : 0 < r) (d : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ T : ℝ, 2 ≤ T → ∀ n : ℕ, 1 ≤ n →
      T ≤ W*q^n → q^n ≤ K*T →
      let Y := ((n:ℝ)^d)/((q^r)^n)
      let Z := (1+Real.log T)^d/T^r
      Y ≤ B*Z ∧ Z ≤ A*Y := by
  let U := 1+|Real.log W|+Real.log q
  let V := (1+|Real.log K|)/Real.log q
  have hq0 := zero_lt_one.trans hq
  have hlq := Real.log_pos hq
  have hu : 0 < U := by unfold U;positivity
  have hv : 0 < V := by unfold V;positivity
  refine ⟨U^d*K^r,V^d*W^r,by positivity,by positivity,?_⟩
  intro T ht n hn hup hlo Y Z
  have ht0 : 0 < T := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlt := Real.log_nonneg (show 1 ≤ T by linarith)
  have hu' : 1+Real.log T ≤ U*n := by
    have hh := Real.log_le_log ht0 hup
    rw [Real.log_mul hw.ne' (by positivity),Real.log_pow] at hh
    have hle := le_mul_of_one_le_right
      (show 0 ≤ 1+|Real.log W| by positivity) hn1
    unfold U
    linarith only [hle,hh,le_abs_self (Real.log W)]
  have hv' : (n:ℝ) ≤ V*(1+Real.log T) := by
    have hh := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow,Real.log_mul hk.ne' ht0.ne'] at hh
    unfold V
    rw [div_mul_eq_mul_div,le_div_iff₀ hlq]
    nlinarith only [hh,le_abs_self (Real.log K),mul_nonneg (abs_nonneg (Real.log K)) hlt]
  have he : (q^n)^r = (q^r)^n := by
    rw [← Real.rpow_natCast_mul hq0.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hq0.le]
  have ht' := Real.rpow_le_rpow ht0.le hup hr.le
  have hn' := Real.rpow_le_rpow (by positivity) hlo hr.le
  rw [Real.mul_rpow hw.le (by positivity),he] at ht'
  rw [Real.mul_rpow hk.le ht0.le,he] at hn'
  constructor
  · unfold Y Z
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hv' d) ht'
      (by positivity) (by positivity))
    rw [mul_pow]
    exact le_of_eq (by ring)
  · unfold Y Z
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hu' d) hn'
      (by positivity) (by positivity))
    rw [mul_pow]
    exact le_of_eq (by ring)

theorem volume (p : ℕ → ℝ) (q c W D : ℝ) (a : ℕ) (hq : 1 < q) (hc : 0 < c)
    (hw : 0 < W) (hd : 0 < D) (_ha : 0 < a) (hn : ∀ n, 0 ≤ p n) (hs : HasSum p 1)
    (ho : Osc p (q^c) a) :
    let vol := fun T : ℝ => D * ∑' n, if T < W*q^n then p n/q^n else 0
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      let b := T^(-1-c) * (1+Real.log T)^(a-1)
      vol T ≤ C*b ∧ b ≤ C*vol T := by
  intro vol
  let f := fun n => p n/q^n
  let r := 1+c
  have hr : 0 < r := by unfold r;positivity
  have hq0 := zero_lt_one.trans hq
  have hqr := Real.one_lt_rpow hq hr
  obtain ⟨hf,hfs,ht⟩ := weighted hq hc hn hs.summable ho
  obtain ⟨C,hC,hbound⟩ := discrete hq hw hqr hf hfs ht
  obtain ⟨A,B,hA,hB,hscale⟩ := scaleBound hq hw (show 0 < q+q/W by positivity) hr (a-1)
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨max 1 (max (D*C*B) (A*C/D)),le_max_left _ _,?_⟩
  intro T hT b
  obtain ⟨n,hn1,hu,hv,hhi,hlo⟩ := hbound T hT
  have hR : 0 < (q^r)^n := pow_pos (zero_lt_one.trans hqr) n
  have hT0 : 0 < T := by linarith
  have hl := Real.log_nonneg (show 1 ≤ T by linarith)
  have hb : 0 ≤ b := by unfold b;positivity
  have hv0 : 0 ≤ vol T := by
    apply mul_nonneg hd.le
    exact tsum_nonneg fun n => by split;exact hf n;exact le_rfl
  let Y := (n:ℝ)^(a-1)/(q^r)^n
  have he : (1+Real.log T)^(a-1)/T^r = b := by
    unfold b r
    rw [show -1-c = -(1+c) by ring,Real.rpow_neg hT0.le,div_eq_mul_inv,mul_comm]
  obtain ⟨hy,hz⟩ := hscale T hT n hn1 hu hv
  rw [he] at hy hz
  have hupper : cut f q W T ≤ C*Y := by
    unfold Y
    rw [← mul_div_assoc,le_div_iff₀ hR]
    exact hhi
  have hlower : Y ≤ C*cut f q W T := by
    unfold Y
    rw [div_le_iff₀ hR,mul_assoc]
    exact hlo
  constructor
  · calc
      _ ≤ D*(C*(B*b)) := mul_le_mul_of_nonneg_left
        (hupper.trans (mul_le_mul_of_nonneg_left hy hC0.le)) hd.le
      _ = D*C*B*b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hb
  · calc
      _ ≤ A*(C*cut f q W T) := hz.trans (mul_le_mul_of_nonneg_left hlower hA.le)
      _ = A*C/D * vol T := by
        change _ = A*C/D * (D * cut f q W T)
        rw [← mul_assoc (A*C/D) D,div_mul_cancel₀ _ hd.ne',mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hv0

end
end R45
end

section
namespace R45
noncomputable section
open Set
open scoped Classical

abbrev Vars (d : ℕ) := Fin d → ℝ
abbrev Expr (d : ℕ) := ℝ → Vars d → ℝ
variable {d : ℕ}

inductive Poly : Expr d → Prop
| const (c : ℝ) : Poly (fun _ _ => c)
| first : Poly (fun z _ => z)
| coord (i : Fin d) : Poly (fun _ t => t i)
| add {f g} : Poly f → Poly g → Poly (fun z t => f z t + g z t)
| mul {f g} : Poly f → Poly g → Poly (fun z t => f z t * g z t)

lemma Poly.sub {f g : Expr d} (hf : Poly f) (hg : Poly g) : Poly (fun z t => f z t - g z t) := by
  simpa [sub_eq_add_neg] using hf.add ((Poly.const (-1)).mul hg)

lemma Poly.pow {f : Expr d} (hf : Poly f) (n : ℕ) : Poly (fun z t => f z t ^ n) := by
  induction n with
  | zero => simpa using (Poly.const (d:=d) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Poly.prod {ι : Type} (s : Finset ι) (f : ι → Expr d) (h : ∀ i, Poly (f i)) :
    Poly (fun z t => ∏ i ∈ s, f i z t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (d:=d) 1)
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

lemma Poly.sum {ι : Type} (s : Finset ι) (f : ι → Expr d) (h : ∀ i, Poly (f i)) :
    Poly (fun z t => ∑ i ∈ s, f i z t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (d:=d) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma Poly.cont {f : Expr d} (hf : Poly f) (z : ℝ) : Continuous (f z) := by
  induction hf with
  | const | first => exact continuous_const
  | coord i => exact continuous_apply i
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

def plug (i : Fin d) (t : Vars d) (s : ℝ) : Vars d := fun j => if j = i then s else t j

lemma Poly.slice {f : Expr d} (hf : Poly f) (i : Fin d) :
    Poly (fun z t => f z (plug i t 0)) ∧
    ∃ f' : Expr d, Poly f' ∧ ∀ z t, f z t = f z (plug i t 0) + t i * f' z t := by
  induction hf with
  | const c => exact ⟨.const c,_,.const 0,fun z t => by ring⟩
  | first => exact ⟨.first,_,.const 0,fun z t => by ring⟩
  | coord j =>
    by_cases h : j = i
    · subst j
      exact ⟨by simpa [plug] using (Poly.const (d:=d) 0),_,.const 1,fun z t => by simp [plug]⟩
    · exact ⟨by simpa [plug,h] using Poly.coord j,_,.const 0,fun z t => by simp [plug,h]⟩
  | @add f g _ _ h k =>
    obtain ⟨hf,f',hf',ef⟩ := h
    obtain ⟨hg,g',hg',eg⟩ := k
    exact ⟨hf.add hg,_,hf'.add hg',fun z t => by dsimp only; rw [ef z t,eg z t]; ring⟩
  | @mul f g hF hG h k =>
    obtain ⟨hf,f',hf',ef⟩ := h
    obtain ⟨hg,g',hg',eg⟩ := k
    refine ⟨hf.mul hg,_,(hf'.mul hG).add (hf.mul hg'),fun z t => ?_⟩
    dsimp only; rw [ef z t,eg z t]
    ring

def Frac (G : Expr d) : Prop :=
  ∃ N D : Expr d, Poly N ∧ Poly D ∧ D 0 0 ≠ 0 ∧
    ∀ z t, |z| < 1 → (∀ i, |t i| < 1) → D z t * G z t = N z t

def cube (d : ℕ) := {t : Vars d | ∀ i, |t i| ≤ 1}

lemma passZero (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (he : ∀ s, 0 < s → s < 1 → f s = g s) : f 0 = g 0 := by
  have h : EqOn f g (Ioo 0 1) := fun s hs => he _ hs.1 hs.2
  exact h.of_subset_closure hf hg Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]) (left_mem_Icc.mpr zero_le_one)

lemma Frac.step {G H : Expr d} (hg : Frac G) (i : Fin d)
    (hc : ∀ z, |z| < 1 → ContinuousOn (H z) (cube d))
    (he : ∀ z t, |z| < 1 → (∀ j, |t j| < 1) →
      G z t = G z (plug i t 0) + t i * H z t) : Frac H := by
  obtain ⟨N,D,hN,hD,hD0,eq⟩ := hg
  obtain ⟨hn,N',hN',en⟩ := hN.slice i
  obtain ⟨hd,D',hD',ed⟩ := hD.slice i
  let U := fun z t => N' z t * D z (plug i t 0) - D' z t * N z (plug i t 0)
  let V := fun z t => D z t * D z (plug i t 0)
  have hU : Poly U := (hN'.mul hd).sub (hD'.mul hn)
  have hV : Poly V := hD.mul hd
  have hp : plug i 0 0 = 0 := by ext; simp [plug]
  refine ⟨U,V,hU,hV,by simpa only [V,hp] using mul_ne_zero hD0 hD0,?_⟩
  intro z t hz ht
  have aux (u : Vars d) (hu : ∀ j, |u j| < 1) (hi : u i ≠ 0) : V z u * H z u = U z u := by
    have h0 := eq z (plug i u 0) hz (by
      intro j; by_cases h : j = i <;> simp [plug,h,hu])
    have h1 := eq z u hz hu
    rw [he z u hz hu,en z u] at h1
    apply mul_left_cancel₀ hi
    unfold V U
    linear_combination D z (plug i u 0) * h1 -
      (D z (plug i u 0) + u i * D' z u) * h0 -
      D z (plug i u 0) * G z (plug i u 0) * ed z u
  by_cases hi : t i ≠ 0
  · exact aux _ ht hi
  have h0 : plug i t 0 = t := by
    ext j; by_cases hj : j = i <;> simp [plug,hj,not_ne_iff.mp hi]
  have hu : Continuous (plug i t) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i <;> simp [plug,hj] <;> fun_prop
  have hm : MapsTo (plug i t) (Icc 0 1) (cube d) := by
    intro s hs j
    by_cases hj : j = i
    · simpa [plug,hj,abs_of_nonneg hs.1] using hs.2
    simpa [plug,hj] using (ht j).le
  have hh := passZero (fun s => V z (plug i t s) * H z (plug i t s))
    (fun s => U z (plug i t s)) (((hV.cont z).comp hu).continuousOn.mul
      ((hc z hz).comp hu.continuousOn hm)) ((hU.cont z).comp hu).continuousOn
    (fun s hs hs' => aux _ (by
      intro j; by_cases hj : j = i <;> simp [plug,hj,ht,abs_of_pos hs,hs'])
      (by simp [plug,hs.ne']))
  rwa [h0] at hh
end
end R45
end

section
namespace R45
open scoped Classical
noncomputable section
variable {d : ℕ} {I : Type} (μ : I → ℝ) (Y : I → ℕ) (B : I → Fin d → ℕ)
  (L : Fin d → ℕ)

def keep (μ : I → ℝ) (B : I → Fin d → ℕ) (L : Fin d → ℕ) (x : I) : ℝ :=
  if ∀ i, L i ≤ B x i then μ x else 0

def piece (x : I) (z : ℝ) (t : Vars d) : ℝ :=
  keep μ B L x * (z ^ Y x * ∏ j, t j ^ (B x j - L j))

def gen : Expr d := fun z t => ∑' x, piece μ Y B L x z t

lemma kept_le (x : I) : ‖keep μ B L x‖ ≤ ‖μ x‖ := by
  unfold keep
  split <;> simp

lemma piece_le (x : I) (z : ℝ) (t : Vars d) (hz : |z| ≤ 1) (ht : t ∈ cube d) :
    ‖piece μ Y B L x z t‖ ≤ ‖μ x‖ := by
  have hp : ‖∏ j, t j ^ (B x j - L j)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => by rw [norm_pow,Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (ht i))
  unfold piece
  rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs z]
  have h1 := pow_le_one₀ (abs_nonneg z) hz (n:=Y x)
  calc
    _ ≤ ‖keep μ B L x‖ * (1*1) := by gcongr
    _ ≤ _ := by simpa using kept_le μ B L x

lemma gen_cont (hm : Summable μ) (z : ℝ) (hz : |z| ≤ 1) :
    ContinuousOn (gen μ Y B L z) (cube d) :=
  continuousOn_tsum (fun x => by unfold piece; fun_prop) hm.norm
    (fun x t ht => piece_le μ Y B L x z t hz ht)

lemma gen_contZ (hm : Summable μ) (t : Vars d) (ht : t ∈ cube d) :
    ContinuousOn (fun z => gen μ Y B L z t) (Set.Icc 0 1) :=
  continuousOn_tsum (f := fun x z => piece μ Y B L x z t)
    (fun x => by unfold piece; fun_prop) hm.norm
    (fun x z hz => piece_le μ Y B L x z t (by simpa [abs_of_nonneg hz.1] using hz.2) ht)

lemma piece_sum (hm : Summable μ) (z : ℝ) (t : Vars d) (hz : |z| ≤ 1) (ht : t ∈ cube d) :
    Summable (fun x => piece μ Y B L x z t) :=
  .of_norm_bounded hm.norm (fun x => piece_le μ Y B L x z t hz ht)

lemma piece_shift (i : Fin d) (x : I) (z : ℝ) (t : Vars d) :
    piece μ Y B L x z t = piece μ Y B L x z (plug i t 0) +
      t i * piece μ Y B (L + Pi.single i 1) x z t := by
  unfold piece
  by_cases hi : L i < B x i
  · have h0 : ∏ j, plug i t 0 j ^ (B x j - L j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [show plug i t 0 i = 0 by simp [plug],zero_pow (by omega)])
    have hk : keep μ B (L + Pi.single i 1) x = keep μ B L x := by
      have he : (∀ j, (L + Pi.single i 1 : Fin d → ℕ) j ≤ B x j) ↔ ∀ j, L j ≤ B x j := by
        apply forall_congr'
        intro j
        by_cases h : j = i
        · subst j; simp; omega
        simp [h]
      simp only [keep,he]
    have hq : ∏ j, t j ^ (B x j - L j) =
        t i * ∏ j, t j ^ (B x j - (L + Pi.single i 1 : Fin d → ℕ) j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [← mul_assoc]
      congr 1
      · rw [Pi.add_apply,Pi.single_eq_same,← pow_succ']
        congr 1
        omega
      exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [h0,hq,hk]
    ring
  · have hk : keep μ B (L + Pi.single i 1) x = 0 := by
      unfold keep
      exact ite_eq_right (fun h => hi (by simpa using h i))
    have hq : ∏ j, plug i t 0 j ^ (B x j - L j) = ∏ j, t j ^ (B x j - L j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; simp [Nat.sub_eq_zero_of_le (le_of_not_gt hi)]
      simp [plug,h]
    rw [hq,hk]
    ring

lemma gen_shift (hm : Summable μ) (i : Fin d) (hg : Frac (gen μ Y B L)) :
    Frac (gen μ Y B (L + Pi.single i 1)) := by
  refine hg.step i (fun z hz => gen_cont μ Y B _ hm z hz.le) ?_
  intro z t hz ht
  have hs := piece_sum μ Y B (L + Pi.single i 1) hm z t hz.le (fun j => (ht j).le)
  have hs' := piece_sum μ Y B L hm z (plug i t 0) hz.le (by
    intro j; by_cases h : j = i <;> simp [plug,h,(ht j).le])
  unfold gen
  rw [← tsum_mul_left,← hs'.tsum_add (hs.mul_left _)]
  exact tsum_congr fun x => piece_shift μ Y B L i x z t

lemma gen_truncate (hm : Summable μ) (hg : Frac (gen μ Y B 0)) :
    Frac (gen μ Y B L) := by
  induction L using (measure (fun t : Fin d → ℕ => ∑ i, t i)).wf.induction with
  | h L ih =>
    by_cases h : L = 0
    · rwa [h]
    obtain ⟨i,hi⟩ : ∃ i, L i ≠ 0 := by
      by_contra! hh; exact h (funext hh)
    let K := L - Pi.single i 1
    have he : K + Pi.single i 1 = L := by
      ext j
      by_cases hj : j = i
      · subst j; simp [K]; omega
      simp [K,hj]
    have hlt : ∑ j, K j < ∑ j, L j := by
      nth_rw 1 [← he]
      simp [Finset.sum_add_distrib]
    rw [← he]
    exact gen_shift μ Y B K hm i (ih K hlt)

end
end R45
end

section
namespace R45
open Set Polynomial
noncomputable section
variable {d : ℕ}

abbrev Bi := Polynomial (Polynomial ℝ)
def run (q : Bi) (z s : ℝ) := (q.eval (C s)).eval z

lemma Poly.line {f : Expr d} (hf : Poly f) :
    ∃ q : Bi, ∀ z s : ℝ, run q z s = f z (fun _ => 1-s) := by
  induction hf with
  | const c => exact ⟨C (C c),fun z s => by simp [run]⟩
  | first => exact ⟨C X,fun z s => by simp [run]⟩
  | coord i => exact ⟨1-X,fun z s => by simp [run]⟩
  | @add f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b,fun z s => ?_⟩
    simpa only [run,eval_add] using congrArg₂ (· + ·) (ha z s) (hb z s)
  | @mul f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a*b,fun z s => ?_⟩
    simpa only [run,eval_mul] using congrArg₂ (· * ·) (ha z s) (hb z s)

lemma run_cont (q : Bi) (z : ℝ) : Continuous (run q z) := by
  unfold run
  simp only [eval_eq_sum_range (p:=q),eval_finsetSum,eval_mul,eval_pow,eval_C]
  fun_prop

lemma run_zero (q : Bi) (z : ℝ) : run q z 0 = (q.coeff 0).eval z := by
  rw [run,map_zero,coeff_zero_eq_eval_zero]

lemma biBoundary (G : ℝ → ℝ → ℝ) (hc : ∀ z, |z| < 1 → ContinuousOn (G z) (Icc 0 1))
    (N D : Bi) (hd : D ≠ 0)
    (he : ∀ z, |z| < 1 → ∀ s, 0 < s → s < 1 → run D z s * G z s = run N z s) :
    ∃ p q : ℝ[X], q ≠ 0 ∧ ∀ z, |z| < 1 → q.eval z * G z 0 = p.eval z := by
  induction D using (measure (fun D : Bi => D.natDegree)).wf.induction generalizing N with
  | h D ih =>
    have h0 (z : ℝ) (hz : |z| < 1) : (D.coeff 0).eval z * G z 0 = (N.coeff 0).eval z := by
      rw [← run_zero,← run_zero]
      exact passZero (fun s => run D z s * G z s) (run N z)
        ((run_cont D z).continuousOn.mul (hc z hz)) (run_cont N z).continuousOn (he z hz)
    by_cases h : D.coeff 0 = 0
    · have hn : N.coeff 0 = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)).mono
        intro z hz
        change (N.coeff 0).eval z = 0
        rw [← h0 z (by simpa [abs_of_pos hz.1] using hz.2),h,eval_zero,zero_mul]
      obtain ⟨D',hD⟩ := X_dvd_iff.mpr h
      obtain ⟨N',hN⟩ := X_dvd_iff.mpr hn
      have hd' : D' ≠ 0 := by intro hh; exact hd (by rw [hD,hh,mul_zero])
      have hl : D'.natDegree < D.natDegree := by rw [hD,natDegree_X_mul hd']; omega
      apply ih D' hl N' hd'
      intro z hz s hs hs'
      specialize he z hz s hs hs'
      rw [hD,hN] at he
      simp only [run,eval_mul,eval_X,eval_C,mul_assoc] at he
      exact mul_left_cancel₀ hs.ne' he
    exact ⟨_,_,h,h0⟩

lemma removeZero (G : ℝ → ℝ) (hc : ContinuousOn G (Icc 0 1))
    (N D : ℝ[X]) (hd : D ≠ 0)
    (he : ∀ z, |z| < 1 → D.eval z * G z = N.eval z) :
    ∃ p q : ℝ[X], q.coeff 0 ≠ 0 ∧ ∀ z, |z| < 1 → q.eval z * G z = p.eval z := by
  induction D using (measure (fun D : ℝ[X] => D.natDegree)).wf.induction generalizing N with
  | h D ih =>
    by_cases h : D.coeff 0 = 0
    · have hn : N.coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero,← he 0 (by norm_num),← coeff_zero_eq_eval_zero,h,zero_mul]
      obtain ⟨D',hD⟩ := X_dvd_iff.mpr h
      obtain ⟨N',hN⟩ := X_dvd_iff.mpr hn
      have hd' : D' ≠ 0 := by intro hh; exact hd (by rw [hD,hh,mul_zero])
      have hl : D'.natDegree < D.natDegree := by rw [hD,natDegree_X_mul hd']; omega
      apply ih D' hl N' hd'
      have aux (z : ℝ) (hz : |z| < 1) (hz' : z ≠ 0) : D'.eval z * G z = N'.eval z := by
        specialize he z hz
        rw [hD,hN,eval_mul,eval_X,eval_mul,eval_X,mul_assoc] at he
        exact mul_left_cancel₀ hz' he
      intro z hz
      by_cases hz' : z = 0
      · subst z
        exact passZero (fun s => D'.eval s * G s) (fun s => N'.eval s)
          (D'.continuous.continuousOn.mul hc) N'.continuous.continuousOn
          (fun s hs hs' => aux s (by simpa [abs_of_pos hs] using hs') hs.ne')
      exact aux z hz hz'
    exact ⟨N,D,h,he⟩

lemma Frac.boundary {G : Expr d} (hg : Frac G)
    (hc : ∀ z, |z| < 1 → ContinuousOn (G z) (cube d))
    (hz : ContinuousOn (fun z => G z 1) (Icc 0 1)) :
    ∃ p q : ℝ[X], q.coeff 0 ≠ 0 ∧ ∀ z, |z| < 1 → q.eval z * G z 1 = p.eval z := by
  obtain ⟨N,D,hN,hD,hD0,he⟩ := hg
  obtain ⟨P,hP⟩ := hN.line
  obtain ⟨Q,hQ⟩ := hD.line
  have hn : Q ≠ 0 := by
    intro e
    specialize hQ 0 1
    rw [e,run,eval_zero,eval_zero,show (fun _ : Fin d => (1:ℝ)-1) = 0 by ext; simp] at hQ
    exact hD0 hQ.symm
  let f := fun s : ℝ => fun _ : Fin d => 1-s
  have hf : MapsTo f (Icc 0 1) (cube d) := by
    intro s hs i
    change |1-s| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  have hh (z : ℝ) (hz : |z| < 1) : ContinuousOn (fun s => G z (f s)) (Icc 0 1) :=
    (hc z hz).comp (by unfold f; fun_prop) hf
  obtain ⟨p,q,hq,hpq⟩ := biBoundary (fun z s => G z (f s)) hh P Q hn (by
    intro z h s hs hs'
    rw [hP,hQ]
    exact he z (f s) h (by
      intro i
      change |1-s| < 1
      rw [abs_lt]
      constructor <;> linarith))
  apply removeZero (fun z => G z 1) hz p q hq
  intro z h
  specialize hpq z h
  rwa [show f 0 = 1 by ext; simp [f]] at hpq
end
end R45
end

section
namespace R45
open scoped Classical
noncomputable section
lemma regroup {d : ℕ} {I : Type} (μ : I → ℝ) (Y : I → ℕ) (B : I → Fin d → ℕ)
    (L : Fin d → ℕ) (hm : Summable μ) (z : ℝ) (hz : |z| ≤ 1) :
    HasSum (fun n => (∑' x, if Y x = n ∧ (∀ i, L i ≤ B x i) then μ x else 0)*z^n)
      (gen μ Y B L z 1) := by
  have h := (piece_sum μ Y B L hm z 1 hz (fun i => by simp)).hasSum.tsum_fiberwise Y
  apply h.congr_fun
  intro n
  rw [tsum_subtype (Y ⁻¹' {n}) (fun x => piece μ Y B L x z 1),← tsum_mul_right]
  apply tsum_congr
  intro x
  by_cases hy : Y x = n
  · simp [Set.indicator,piece,keep,hy,ite_mul]
  · simp [Set.indicator,hy]

theorem extract (r d h : ℕ) (μ : ((Fin r → ℕ) × (Fin d → ℕ)) → ℝ)
    (_hr : 0 < r) (_hd : 0 < d) (_hh : 0 < h) (hnon : ∀ x, 0 ≤ μ x) (hsum : HasSum μ 1) :
      let Y := fun x : (Fin r → ℕ) × (Fin d → ℕ) => ∑ i, x.1 i
      let mon := fun (z : ℝ) (t : Fin d → ℝ) (n : ℕ) (b : Fin d → ℕ) =>
        z^n * ∏ i, t i ^ b i
      let poly := fun (S : Finset (ℕ × (Fin d → ℕ))) (u : ℕ × (Fin d → ℕ) → ℝ)
          (z : ℝ) (t : Fin d → ℝ) => ∑ x ∈ S, u x * mon z t x.1 x.2
      (∃ S u v, poly S v 0 0 ≠ 0 ∧ ∀ z t, |z| < 1 → (∀ i, |t i| < 1) →
        poly S v z t * (∑' x, μ x * mon z t (Y x) x.2) = poly S u z t) →
      let m := fun n : ℕ => ∑' x, if Y x = n ∧ (∀ i, h ≤ x.2 i) then μ x else 0
      0 < ∑' n, m n →
      let p := fun n => m n / ∑' j, m j
      Rational p ∧ (∀ n, 0 ≤ p n) ∧ HasSum p 1 := by
  intro Y mon poly hrat m hm p
  let B := fun x : (Fin r → ℕ) × (Fin d → ℕ) => x.2
  let L := fun _ : Fin d => h
  have ht (z : ℝ) (hz : |z| ≤ 1) : HasSum (fun n => m n*z^n) (gen μ Y B L z 1) :=
    regroup μ Y B L hsum.summable z hz
  have hs : Summable m := by
    simpa using (ht 1 (by norm_num)).summable
  refine ⟨?_,fun n => div_nonneg (tsum_nonneg fun x => ?_) hm.le,?_⟩
  · have hpoly (S : Finset (ℕ × (Fin d → ℕ))) (u : ℕ × (Fin d → ℕ) → ℝ) :
        Poly (poly S u) := by
      apply Poly.sum S (fun x z t => u x * mon z t x.1 x.2)
      intro x
      exact (Poly.const (u x)).mul ((Poly.first.pow x.1).mul
        (Poly.prod Finset.univ (fun i _ t => t i ^ x.2 i) (fun i => (Poly.coord i).pow _)))
    obtain ⟨S,u,v,hv,he⟩ := hrat
    have hinit : Frac (gen μ Y B 0) := by
      refine ⟨_,_,hpoly S u,hpoly S v,hv,?_⟩
      intro z t hz ht'
      simpa [gen,piece,keep,mon,B] using he z t hz ht'
    have hg := gen_truncate μ Y B L hsum.summable hinit
    obtain ⟨U,V,hV,hUV⟩ := hg.boundary
      (fun z hz => gen_cont μ Y B L hsum.summable z hz.le)
      (gen_contZ μ Y B L hsum.summable 1 (fun i => by simp))
    let N := max U.natDegree V.natDegree + 1
    have hu : U.natDegree < N := Nat.lt_succ_of_le (le_max_left ..)
    have hv' : V.natDegree < N := Nat.lt_succ_of_le (le_max_right ..)
    refine ⟨N,fun i => U.coeff i / ∑' j, m j,V.coeff,hV,Nat.succ_pos _,?_⟩
    intro z hz
    have hp : ∑' n, p n * z^n = (gen μ Y B L z 1) / ∑' j, m j := by
      simpa only [p,div_mul_eq_mul_div] using ((ht z hz.le).div_const (∑' j, m j)).tsum_eq
    rw [← Polynomial.eval_eq_sum_range' hv',hp,← mul_div_assoc,hUV z hz,
      Polynomial.eval_eq_sum_range' hu,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (div_mul_eq_mul_div _ _ _).symm
  · split
    · exact hnon x
    exact le_rfl
  · simpa only [div_self hm.ne'] using hs.hasSum.div_const (∑' j, m j)
end
end R45
end

section
namespace R45
theorem weight (p : ℕ → ℝ) (D q : ℝ) (hq : 1 < q) (hr : Rational p) :
    Rational (fun n => D*p n/q^n) := by
  obtain ⟨d,u,v,hv,hd,he⟩ := hr
  refine ⟨d,fun i => D*u i/q^i,fun i => v i/q^i,by simpa using hv,hd,?_⟩
  intro t ht
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hz : |t/q| < 1 := by
    rw [abs_div,abs_of_pos hq0,div_lt_one hq0]
    exact ht.trans hq
  have hV : ∑ i ∈ Finset.range d, v i/q^i*t^i =
      ∑ i ∈ Finset.range d, v i*(t/q)^i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div]
  have hU (x : ℝ) (n : ℕ) : D*x/q^n*t^n = D*(x*(t/q)^n) := by
    rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc,mul_assoc]
  simp only [hV,hU,tsum_mul_left,← Finset.mul_sum]
  rw [mul_left_comm,he _ hz]
end R45
end

theorem Conjectures.EdgePublic.HcRationalSeriesTailsAndFlagWeight : (by
  classical
  exact (let rational := fun (p : ℕ → ℝ) =>
      ∃ (d : ℕ) (u v : ℕ → ℝ), v 0 ≠ 0 ∧ 0 < d ∧
        ∀ t : ℝ, |t| < 1 →
        (∑ i ∈ Finset.range d, v i*t^i) * (∑' n, p n*t^n) =
        ∑ i ∈ Finset.range d, u i*t^i
    let pole := fun (p : ℕ → ℝ) (R : ℝ) (a : ℕ) =>
      (∀ t : ℝ, 0 ≤ t → t < R → Summable (fun n => p n*t^n)) ∧
      ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ < R ∧ ∀ t : ℝ, R-δ < t → t < R →
        let F := (R-t)^a * ∑' n, p n*t^n
        F ≤ C ∧ 1 ≤ C*F
    (∀ (p : ℕ → ℝ) (R : ℝ) (a : ℕ), 1 < R → 0 < a →
      (∀ n, 0 ≤ p n) → HasSum p 1 → rational p → pole p R a →
      (∀ z : ℂ, ‖z‖ < R →
        ‖∑' n, (p n : ℂ)*z^n‖ ≤ ∑' n, p n*‖z‖^n) ∧
      (∃ (S : Finset ℂ) (A : ℂ → ℂ) (C : ℝ) (k : ℕ),
        1 ∈ S ∧ (∀ z ∈ S, ‖z‖ = 1) ∧ 0 < (A 1).re ∧ (A 1).im = 0 ∧
        0 < C ∧ 0 < k ∧
        let f := fun n : ℕ => ∑ z ∈ S, A z*z^n
        (∀ n : ℕ, 1 ≤ n →
          ‖((p n*R^n/(n:ℝ)^(a-1) : ℝ) : ℂ) - f n‖ ≤ C/n) ∧
        ∀ n : ℕ, ‖(∑ j ∈ Finset.range k, (f (n+1+j) - A 1))‖ <
          k*(A 1).re/2) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        let b := (∑' j : ℕ, p (n+1+j))*R^n
        b ≤ C*(n:ℝ)^(a-1) ∧ (n:ℝ)^(a-1) ≤ C*b) ∧
    ∀ (r d h : ℕ) (μ : ((Fin r → ℕ) × (Fin d → ℕ)) → ℝ),
      0 < r → 0 < d → 0 < h → (∀ x, 0 ≤ μ x) → HasSum μ 1 →
      let Y := fun x : (Fin r → ℕ) × (Fin d → ℕ) => ∑ i, x.1 i
      let mon := fun (z : ℝ) (t : Fin d → ℝ) (n : ℕ) (b : Fin d → ℕ) =>
        z^n * ∏ i, t i ^ b i
      let poly := fun (S : Finset (ℕ × (Fin d → ℕ))) (u : ℕ × (Fin d → ℕ) → ℝ)
          (z : ℝ) (t : Fin d → ℝ) => ∑ x ∈ S, u x * mon z t x.1 x.2
      (∃ S u v, poly S v 0 0 ≠ 0 ∧ ∀ z t, |z| < 1 → (∀ i, |t i| < 1) →
        poly S v z t * (∑' x, μ x * mon z t (Y x) x.2) = poly S u z t) →
      let m := fun n : ℕ => ∑' x, if Y x = n ∧ (∀ i, h ≤ x.2 i) then μ x else 0
      0 < ∑' n, m n →
      let p := fun n => m n / ∑' j, m j
      ∀ (q c W D : ℝ) (a : ℕ), 1 < q → 0 < c → 0 < W → 0 < D → 0 < a →
      pole p (q^c) a →
      let vol := fun T : ℝ => D * ∑' n, if T < W*q^n then p n/q^n else 0
      rational p ∧ rational (fun n => D*p n/q^n) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
        let b := T^(-1-c) * (1+Real.log T)^(a-1)
        vol T ≤ C*b ∧ b ≤ C*vol T)) := by
  classical
  intro rational pole
  constructor
  · intro p R a hr ha hn hs hq hp
    have ho := R45.oscillation hr ha hn hq hp
    exact ⟨R45.normMajor hn hp,ho,R45.tail p R a hr ha hn hs ho⟩
  · intro r d h μ hr hd hh hn hs Y mon poly hrat m hm p q c W D a hq hc hw hD ha hp vol
    obtain ⟨hrp,hnp,hsp⟩ := R45.extract r d h μ hr hd hh hn hs hrat hm
    have ho := R45.oscillation (Real.one_lt_rpow hq hc) ha hnp hrp hp
    exact ⟨hrp,R45.weight p D q hq hrp,R45.volume p q c W D a hq hc hw hD ha hnp hsp ho⟩
