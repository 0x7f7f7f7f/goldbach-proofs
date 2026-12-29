import Mathlib

namespace Rem128

open Filter Topology

theorem ratio (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (c : ℂ) (hc : G c ≠ 0) (C : ℝ) (hb : ∀ z, ‖F z / G z‖ ≤ C) :
    ∃ b : ℂ, ∀ z, F z = b * G z := by
  let q (z : ℂ) := F z / G z
  have hp (z : ℂ) : ∀ᶠ y in 𝓝[≠] z, G y ≠ 0 := by
    by_contra! h
    have ha : AnalyticOnNhd ℂ G Set.univ := fun x _ => hG.analyticAt x
    exact hc (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ c))
  have hq {z} (hz : G z ≠ 0) : DifferentiableAt ℂ q z := (hF z).div (hG z) hz
  let U (z : ℂ) := limUnder (𝓝[≠] z) q
  have ht (z : ℂ) : Tendsto q (𝓝[≠] z) (𝓝 (U z)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    · exact (hp z).mono fun _ hy => hq hy
    · exact isBoundedUnder_of_eventually_le (a := C + ‖q z‖)
        (Eventually.of_forall fun y => (norm_sub_le _ _).trans (add_le_add_left (hb y) _))
  have he {z} (hz : G z ≠ 0) : U z = q z :=
    tendsto_nhds_unique (ht z) (continuousAt_iff_punctured_nhds.mp (hq hz).continuousAt)
  have hU : Differentiable ℂ U := by
    intro z
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hp z] with y hy
      apply (hq hy).congr_of_eventuallyEq
      filter_upwards [(hG y).continuousAt.eventually_ne hy] with w hw
      exact he hw
    · apply continuousAt_iff_punctured_nhds.mpr
      exact (ht z).congr' ((hp z).mono fun _ hy => (he hy).symm)
  have hbU : Bornology.IsBounded (Set.range U) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact le_of_tendsto' (ht z).norm hb
  obtain ⟨b,hb'⟩ := hU.exists_const_forall_eq_of_bounded hbU
  refine ⟨b, fun z => ?_⟩
  rw [← hb' z]
  apply tendsto_nhds_unique_of_eventuallyEq
    (continuousAt_iff_punctured_nhds.mp (hF z).continuousAt)
    ((ht z).mul (continuousAt_iff_punctured_nhds.mp (hG z).continuousAt))
  filter_upwards [hp z] with y hy
  exact (div_mul_cancel₀ _ hy).symm

theorem affine (F H : ℂ → ℂ) (c : ℂ) (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) (hfc : F c ≠ 0) (hz : H c = 0) (hd : deriv H c ≠ 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ε ≤ ‖z-c‖ → ‖F z / H z‖ ≤ C) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, (z-c)*F z = (a+b*(z-c))*H z := by
  let G := dslope H c
  have hG : Differentiable ℂ G :=
    fun z => ((hH.analyticAt z).dslope c).differentiableAt
  have hc : G c ≠ 0 := by simpa [G] using hd
  have fac (z : ℂ) : (z-c)*G z = H z := by
    simpa only [smul_eq_mul, hz, sub_zero] using sub_smul_dslope H c z
  let a := F c / G c
  have ha : a ≠ 0 := div_ne_zero hfc hc
  let M (z : ℂ) := F z - a*G z
  have hM : Differentiable ℂ M := hF.sub (hG.const_mul a)
  have hm : M c = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hc).symm
  let N := dslope M c
  have hN : Differentiable ℂ N :=
    fun z => ((hM.analyticAt z).dslope c).differentiableAt
  have fac' (z : ℂ) : (z-c)*N z = F z - a*G z := by
    simpa only [smul_eq_mul, hm, sub_zero] using sub_smul_dslope M c z
  have localBound : ∀ᶠ z in 𝓝 c, ‖N z / G z‖ < ‖N c / G c‖ + 1 :=
    ((hN c).continuousAt.div (hG c).continuousAt hc).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp localBound
  obtain ⟨C,hC⟩ := hb ε hε
  let B := max (‖N c / G c‖ + 1) (C + ‖a‖ / ε)
  have hbound (z : ℂ) : ‖N z / G z‖ ≤ B := by
    rcases lt_or_ge ‖z-c‖ ε with h | h
    · exact (hsmall (show dist z c < ε by rwa [dist_eq_norm])).le.trans (le_max_left _ _)
    by_cases hg : G z = 0
    · rw [hg, div_zero, norm_zero]
      exact le_trans (by positivity : 0 ≤ ‖N c / G c‖ + 1) (le_max_left _ _)
    have hne : z-c ≠ 0 := norm_pos_iff.mp (hε.trans_le h)
    have he : N z / G z = F z / H z - a / (z-c) := by
      rw [← fac]
      field_simp
      linear_combination fac' z
    rw [he]
    refine (norm_sub_le _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [norm_div a]
    exact add_le_add (hC z h) (div_le_div_of_nonneg_left (norm_nonneg _) hε h)
  obtain ⟨b,he⟩ := ratio N G hN hG c hc B hbound
  refine ⟨a,b,ha,fun z => ?_⟩
  have hz' := fac' z
  rw [he z] at hz'
  rw [← fac]
  linear_combination -(z-c)*hz'

end Rem128

namespace Refl128

open scoped ComplexConjugate
open Set Filter Topology

theorem identity (F G : ℂ → ℂ) (c : ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hfc : F c ≠ 0)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, z ≠ c ∧ ‖z-c‖ < ε ∧ F z ≠ 0 ∧ G z = conj z * F z) :
    ∀ z : ℂ, F z ≠ 0 → conj (G (conj (G z / F z))) = z * conj (F (conj (G z / F z))) := by
  let Z := {z | F z = 0}
  have hfa : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  have hne : Zᶜ ∈ codiscreteWithin univ :=
    (hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      (fun he => hfc (he (mem_univ c)))
  have hdisc : IsDiscrete Z := by simpa using isDiscrete_of_codiscreteWithin hne
  have hcl : IsClosed Z := isClosed_eq hF.continuous continuous_const
  have hcnt := hcl.isLindelof.countable_of_isDiscrete hdisc
  have hcon : IsPreconnected Zᶜ :=
    (hcnt.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).2
  let φ := fun z => G z / F z
  let F' := fun z : ℂ => conj (F (conj z))
  let G' := fun z : ℂ => conj (G (conj z))
  have hF' : Differentiable ℂ F' := fun z => differentiableAt_conj_conj_iff.mpr (hF (conj z))
  have hG' : Differentiable ℂ G' := fun z => differentiableAt_conj_conj_iff.mpr (hG (conj z))
  have hφ (z : ℂ) (hz : z ∈ Zᶜ) : AnalyticAt ℂ φ z :=
    (hG.analyticAt z).div (hF.analyticAt z) hz
  have hu : AnalyticOnNhd ℂ (fun z => G' (φ z)) Zᶜ :=
    fun z hz => (hG'.analyticAt (φ z)).comp (hφ z hz)
  have hv : AnalyticOnNhd ℂ (fun z => z * F' (φ z)) Zᶜ :=
    fun z hz => analyticAt_id.mul ((hF'.analyticAt (φ z)).comp (hφ z hz))
  have hacc : c ∈ closure ({z | G' (φ z) = z * F' (φ z)} \ {c}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzc, hz, hfn, hgz⟩ := hp ε hε
    refine ⟨z, ⟨?_, hzc⟩, ?_⟩
    · have hzφ : φ z = conj z := by
        dsimp only [φ]
        rw [hgz, mul_div_cancel_right₀ _ hfn]
      change G' (φ z) = z * F' (φ z)
      dsimp only [G', F']
      rw [hzφ, Complex.conj_conj, hgz, map_mul, Complex.conj_conj]
    · rw [dist_comm, dist_eq_norm]
      exact hz
  exact fun _ hz => hu.eqOn_of_preconnected_of_mem_closure hv hcon (show c ∈ Zᶜ from hfc) hacc hz

theorem bound (F G : ℂ → ℂ) (c : ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hfc : F c ≠ 0) (hgc : G c = conj c * F c)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, z ≠ c ∧ ‖z-c‖ < ε ∧ F z ≠ 0 ∧ G z = conj z * F z) :
    let H := fun z => G z - conj c * F z
    deriv H c ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ε ≤ ‖z-c‖ → ‖F z / H z‖ ≤ C := by
  intro H
  let φ := fun z => G z / F z
  let F' := fun z : ℂ => conj (F (conj z))
  let G' := fun z : ℂ => conj (G (conj z))
  let ψ := fun z => G' z / F' z
  have hφc : φ c = conj c := by dsimp only [φ]; rw [hgc, mul_div_cancel_right₀ _ hfc]
  have hfc' : F' (φ c) ≠ 0 := by
    dsimp only [F']
    rw [hφc, Complex.conj_conj, map_ne_zero]
    exact hfc
  have hF' : Differentiable ℂ F' := fun z => differentiableAt_conj_conj_iff.mpr (hF (conj z))
  have hG' : Differentiable ℂ G' := fun z => differentiableAt_conj_conj_iff.mpr (hG (conj z))
  have hφ : DifferentiableAt ℂ φ c := (hG c).div (hF c) hfc
  have hψ : DifferentiableAt ℂ ψ (φ c) := (hG' _).div (hF' _) hfc'
  have hinv (z : ℂ) (hfz : F z ≠ 0) (hz : F' (φ z) ≠ 0) : ψ (φ z) = z :=
    (div_eq_iff hz).mpr (identity F G c hF hG hfc hp z hfz)
  have hnear : ∀ᶠ w in 𝓝 (φ c), F' w ≠ 0 := (hF' _).continuousAt.eventually_ne hfc'
  constructor
  · have he : id =ᶠ[𝓝 c] ψ ∘ φ := by
      filter_upwards [(hF c).continuousAt.eventually_ne hfc,
        hφ.continuousAt.tendsto.eventually hnear] with z hz hz'
      exact (hinv z hz hz').symm
    have hcomp := (hψ.hasDerivAt.comp c hφ.hasDerivAt).congr_of_eventuallyEq he
    have heq := hcomp.unique (hasDerivAt_id c)
    have hd : deriv φ c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      exact zero_ne_one heq
    have heH : H =ᶠ[𝓝 c] fun z => (φ z - conj c) * F z := by
      filter_upwards [(hF c).continuousAt.eventually_ne hfc] with z hz
      dsimp only [H, φ]
      rw [sub_mul, div_mul_cancel₀ _ hz]
    have hh := ((hφ.hasDerivAt.sub_const (conj c)).mul (hF c).hasDerivAt).congr_of_eventuallyEq heH
    rw [hh.deriv, hφc, sub_self, zero_mul, add_zero]
    exact mul_ne_zero hd hfc
  · intro ε hε
    have hball : ∀ᶠ w in 𝓝 (φ c), F' w ≠ 0 ∧ dist (ψ w) c < ε := by
      refine hnear.and ?_
      have h := hψ.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (ψ (φ c)) hε)
      rw [hinv c hfc hfc'] at h
      exact h
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hball
    refine ⟨δ⁻¹, ?_⟩
    intro z hz
    by_cases hfz : F z = 0
    · rw [hfz, zero_div, norm_zero]
      positivity
    have haway : δ ≤ ‖φ z - conj c‖ := by
      by_contra! h
      have hmem : φ z ∈ Metric.ball (φ c) δ := by
        rw [Metric.mem_ball, hφc, dist_eq_norm]
        exact h
      obtain ⟨hne, hl⟩ := hd hmem
      rw [hinv z hfz hne, dist_eq_norm] at hl
      exact hz.not_gt hl
    have he : φ z - conj c = H z / F z := by
      dsimp only [φ, H]
      rw [div_sub' hfz, mul_comm (F z)]
    rw [← inv_div, ← he, norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le haway) hδ).mpr haway

end Refl128

namespace Peak128

open scoped ComplexConjugate

noncomputable def u (f : ℂ → ℂ) (z : ℂ) := ‖f z‖ * Real.exp (-Real.pi*‖z‖^2/2)

theorem square (f : ℂ → ℂ) (z : ℂ) :
    u f z ^ 2 = ‖f z‖^2 * Real.exp (-Real.pi*‖z‖^2) := by
  rw [u, mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem realPart (a z d v : ℂ) :
    ((d - conj z * a * (Real.pi:ℂ)) * conj a * v).re =
      (d*v*conj a).re - Real.pi*‖a‖^2*(v*conj z).re := by
  rw [show (d - conj z * a * (Real.pi:ℂ)) * conj a * v =
    d*v*conj a - (v*conj z)*(a*conj a)*(Real.pi:ℂ) by ring,
    Complex.sub_re, Complex.mul_conj, Complex.re_mul_ofReal,
    Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
  ring

theorem path (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (γ : ℝ → ℂ) (t : ℝ) (v : ℂ) (hd : HasDerivAt γ v t) :
    HasDerivAt (fun s => u f (γ s)^2)
      (2 * ((deriv f (γ t) - conj (γ t) * f (γ t) * (Real.pi:ℂ)) * conj (f (γ t)) * v).re *
        Real.exp (-Real.pi*‖γ t‖^2)) t := by
  have h1 := ((hf (γ t)).hasDerivAt.comp t hd).norm_sq
  have h2 := (hd.norm_sq.const_mul (-Real.pi)).exp
  simp only [square, realPart]
  convert h1.mul h2 using 1
  · rfl
  simp only [Function.comp_apply, Complex.inner]
  ring

theorem atPeak (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) (hz : 0 < u f z)
    (hm : ∀ w, u f w ≤ u f z) :
    deriv f z / (Real.pi:ℂ) = conj z * f z := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfz : f z ≠ 0 := by
    intro he
    simp [u, he] at hz
  let b := (deriv f z - conj z * f z * (Real.pi:ℂ)) * conj (f z)
  let γ := fun t : ℝ => z + t • conj b
  have hg : γ 0 = z := by simp [γ]
  have hd : HasDerivAt γ (conj b) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (conj b)).const_add z)
  have hmax : IsLocalMax (fun s => u f (γ s)^2) 0 := by
    apply Filter.Eventually.of_forall
    intro x
    change u f (γ x)^2 ≤ u f (γ 0)^2
    rw [hg]
    exact pow_le_pow_left₀ (by unfold u; positivity) (hm _) _
  have h := hmax.hasDerivAt_eq_zero (path f hf γ 0 (conj b) hd)
  rw [hg] at h
  change 2 * (b * conj b).re * Real.exp (-Real.pi*‖z‖^2) = 0 at h
  rw [Complex.mul_conj, Complex.ofReal_re] at h
  have hb : b = 0 := by
    have he := (mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne'
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))
  apply (div_eq_iff hπ).mpr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (by simpa using hfz))

theorem along (f : ℂ → ℂ) (hf : Differentiable ℂ f) (γ : ℝ → ℂ) (hd : Differentiable ℝ γ)
    (he : ∀ t, deriv f (γ t) / (Real.pi:ℂ) = conj (γ t) * f (γ t)) (s t : ℝ) :
    u f (γ s) = u f (γ t) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp (x : ℝ) : HasDerivAt (fun y => u f (γ y)^2) 0 x := by
    have h := path f hf γ x _ (hd x).hasDerivAt
    rw [(div_eq_iff hπ).mp (he x), sub_self, zero_mul, zero_mul, Complex.zero_re,
      mul_zero, zero_mul] at h
    exact h
  have hsq : u f (γ s)^2 = u f (γ t)^2 :=
    is_const_of_deriv_eq_zero (fun x => (hp x).differentiableAt) (fun x => (hp x).deriv) s t
  have hn (x : ℝ) : 0 ≤ u f (γ x) := by unfold u; positivity
  nlinarith [hn s, hn t]

end Peak128

namespace Geo128

open scoped ComplexConjugate

theorem relation (a b w : ℂ) (hw : w ≠ 0) (h : w = (a+b*w)*conj w) :
    1 - a*conj a = (b + a*conj b) * conj w := by
  have h' := congrArg (conj : ℂ → ℂ) h
  simp only [map_mul, map_add, starRingEnd_self_apply] at h'
  apply mul_left_cancel₀ hw
  linear_combination h + a * h'

theorem line (a v : ℂ) (hv : v ≠ 0) (he : v = a*conj v) (w : ℂ) :
    w = a * conj w ↔ ∃ t : ℝ, w = t • v := by
  constructor
  · intro h
    have hq : conj (w/v) = w/v := by
      rw [map_div₀, div_eq_div_iff (show conj v ≠ 0 by simpa using hv) hv]
      linear_combination (conj w)*he - (conj v)*h
    exact ⟨(w/v).re, by rw [Complex.real_smul, Complex.conj_eq_iff_re.mp hq, div_mul_cancel₀ _ hv]⟩
  · rintro ⟨t,rfl⟩
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
    linear_combination (t:ℂ)*he

theorem circle (a b : ℂ) (hb : b ≠ 0) (he : b + a * conj b = 0) (w : ℂ) :
    w = (a+b*w)*conj w ↔ ‖w - (conj b)⁻¹‖ = ‖(conj b)⁻¹‖ := by
  have hb' : conj b ≠ 0 := by simpa using hb
  have ha : a = -b/conj b := (eq_div_iff hb').2 (by linear_combination he)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, ← Complex.mul_conj, ← Complex.mul_conj,
    map_sub, map_inv₀, starRingEnd_self_apply, ha]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination -h
  · intro h
    field_simp at h ⊢
    linear_combination -h

theorem describe (a b c : ℂ) (S : ℂ → Prop)
    (hc : S c)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ z, z ≠ c ∧ ‖z-c‖ < ε ∧ S z)
    (hs : ∀ z : ℂ, S z → z-c = (a+b*(z-c))*conj (z-c))
    (hcurve : ∀ γ : ℝ → ℂ, Differentiable ℝ γ →
      (∀ t, γ t-c = (a+b*(γ t-c))*conj (γ t-c)) →
      ∀ s t : ℝ, S (γ s) → S (γ t)) :
    (∃ x v : ℂ, v ≠ 0 ∧ ∀ z, S z ↔ ∃ t : ℝ, z = x + t • v) ∨
    (∃ x : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ z, S z ↔ ‖z-x‖ = r) := by
  obtain ⟨y,hy,_,hyS⟩ := hp 1 one_pos
  have hyv := sub_ne_zero.mpr hy
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, add_zero] at hs hcurve
    have hiff (z : ℂ) : z-c = a * conj (z-c) ↔ ∃ t : ℝ, z = c + t • (y-c) := by
      rw [line a (y-c) hyv (hs y hyS)]
      exact exists_congr fun t => sub_eq_iff_eq_add'
    left
    refine ⟨c,y-c,hyv, fun z => ⟨fun hz => (hiff z).1 (hs z hz),?_⟩⟩
    rintro ⟨t,rfl⟩
    let γ : ℝ → ℂ := fun u => c + u • (y-c)
    have hd : Differentiable ℝ γ := by unfold γ; fun_prop
    exact hcurve γ hd (fun u => (hiff _).2 ⟨u,rfl⟩) 0 t (by simpa [γ] using hc)
  obtain ⟨z,hz,hzy,hzS⟩ := hp ‖y-c‖ (norm_pos_iff.mpr hyv)
  have hdif : conj (y-c) ≠ conj (z-c) := by
    intro h
    have he : y-c = z-c := by simpa using congrArg (conj : ℂ → ℂ) h
    exact hzy.ne (congrArg norm he.symm)
  have hrel := (relation _ _ _ hyv (hs y hyS)).symm.trans
    (relation _ _ _ (sub_ne_zero.mpr hz) (hs z hzS))
  have hzero : b + a * conj b = 0 := by
    by_contra h
    exact hdif (mul_left_cancel₀ h hrel)
  let p := (conj b)⁻¹
  have hpn : p ≠ 0 := by simpa [p] using hb
  have heq (x : ℂ) : x-c = (a+b*(x-c))*conj (x-c) ↔ ‖x-(c+p)‖ = ‖p‖ := by
    rw [circle a b hb hzero, ← sub_sub]
  right
  refine ⟨c+p, ‖p‖, norm_pos_iff.mpr hpn, fun x => ⟨fun hx => (heq x).1 (hs x hx),?_⟩⟩
  intro hx
  let γ : ℝ → ℂ := fun t => c+p + (‖p‖:ℂ) * Complex.exp (t*Complex.I)
  have hd : Differentiable ℝ γ := by unfold γ; fun_prop
  have hr (t : ℝ) : ‖γ t - (c+p)‖ = ‖p‖ := by
    simp [γ, Complex.norm_exp_ofReal_mul_I]
  have hit (w : ℂ) (hw : ‖w - (c+p)‖ = ‖p‖) : γ (w-(c+p)).arg = w := by
    unfold γ
    rw [← hw, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hc' := hit c ((heq c).1 (hs c hc))
  have hx' := hit x hx
  have h := hcurve γ hd (fun t => (heq _).2 (hr t)) (c-(c+p)).arg (x-(c+p)).arg (hc'.symm ▸ hc)
  rwa [hx'] at h

end Geo128

open scoped ComplexConjugate

theorem Conjectures.EdgePublic.GeoGaussianPeakSets : (by
  classical
  exact (∀ f : ℂ → ℂ, Differentiable ℂ f →
let u := fun z : ℂ => ‖f z‖*Real.exp (-Real.pi*‖z‖^2/2)
∀ M : ℝ, 0 < M → (∀ z, u z ≤ M) →
 (∃ p : ℂ, ∀ ε : ℝ, 0 < ε → ∃ z, z ≠ p ∧ ‖z-p‖ < ε ∧ u z = M) →
 (∃ a b : ℂ, b ≠ 0 ∧ ∀ z, u z = M ↔ ∃ t : ℝ, z = a+t•b) ∨
 (∃ a : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ z, u z = M ↔ ‖z-a‖ = r))) := by
  classical
  intro f hf u M hM hm hacc
  obtain ⟨c,hp⟩ := hacc
  have hu : Continuous u := by
    unfold u
    have hc := hf.continuous
    fun_prop
  have hc : u c = M := by
    by_contra h
    have hd := dist_pos.mpr (Ne.symm h)
    obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x:=c)) _ hd
    obtain ⟨z,_,hz,he⟩ := hp δ hδ
    have hl := hc' (x:=z) (by rwa [dist_eq_norm])
    rw [he] at hl
    exact lt_irrefl _ hl
  let G := fun z => deriv f z / (Real.pi:ℂ)
  let H := fun z => G z - conj c * f z
  have hG : Differentiable ℂ G := hf.deriv.div_const _
  have hH : Differentiable ℂ H := hG.sub (hf.const_mul _)
  have main (z : ℂ) (hz : u z = M) : f z ≠ 0 ∧ G z = conj z * f z := by
    have hpz : 0 < u z := hz.symm ▸ hM
    refine ⟨?_, Peak128.atPeak f hf z hpz (fun w => (hm w).trans_eq hz.symm)⟩
    intro hh
    simp [u,hh] at hpz
  obtain ⟨hfc,hgc⟩ := main c hc
  have hb := Refl128.bound f G c hf hG hfc hgc (by
    intro ε he
    obtain ⟨z,hne,hz,heq⟩ := hp ε he
    exact ⟨z,hne,hz,main z heq⟩)
  have hz : H c = 0 := sub_eq_zero.mpr hgc
  obtain ⟨a,b,ha,hab⟩ := Rem128.affine f H c hf hH hfc hz hb.1 hb.2
  apply Geo128.describe a b c (fun z => u z = M) hc hp
  · intro z hz'
    obtain ⟨hn,he⟩ := main z hz'
    apply mul_right_cancel₀ hn
    rw [hab, map_sub]
    unfold H
    rw [he]
    ring
  · intro γ hd hs s t hsM
    have he (r : ℝ) : G (γ r) = conj (γ r) * f (γ r) := by
      have hn : a + b * (γ r-c) ≠ 0 := by
        intro h
        have h0 := hs r
        rw [h, zero_mul] at h0
        rw [h0, mul_zero, add_zero] at h
        exact ha h
      have h1 : H (γ r) = conj (γ r-c) * f (γ r) := by
        apply mul_left_cancel₀ hn
        rw [← hab, ← mul_assoc, ← hs r]
      unfold H at h1
      rw [map_sub] at h1
      linear_combination h1
    exact (Peak128.along f hf γ hd he t s).trans hsM
