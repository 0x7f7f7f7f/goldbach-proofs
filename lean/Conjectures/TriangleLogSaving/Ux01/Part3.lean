import Conjectures.TriangleLogSaving.Ux01.Part2

noncomputable section

namespace Ux01Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof
open scoped Classical Real

lemma hMod_arg_principle_nonreal {w : ℂ} (hw : w.im ≠ 0) :
    ∃ p : ℂ, fundOpen p ∧ hMod p = w ∧ deriv hMod p ≠ 0 ∧
      ∀ q : ℂ, fundOpen q → hMod q = w → q = p := by
  have hw_pos : 0 < |w.im| := abs_pos.mpr hw
  have hw_norm_pos : 0 < ‖w‖ := lt_of_lt_of_le hw_pos (Complex.abs_im_le_norm w)
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨_, _, _, _, _, d₂, _, _, _, _, _, hd₂, hcone⟩ := hMod_cone_exact
  obtain ⟨Y₀_nat, hY₀_nat⟩ := exists_nat_gt ((‖w‖ + 1) / (e₁ * π) + 3)
  let Y₀ : ℝ := (Y₀_nat : ℝ)
  have hY₀_gt2 : 2 < Y₀ := by
    dsimp only [Y₀]; linarith [show (0 : ℝ) ≤ (‖w‖ + 1) / (e₁ * π) by positivity]
  have hhigh_ne : ∀ z : ℂ, Y₀ ≤ z.im → hMod z ≠ w := by
    intro z hz h0
    have hbd := (hhigh z (by linarith)).1
    rw [h0] at hbd
    have hexp : π * z.im ≤ Real.exp (π * z.im) := by linarith [Real.add_one_le_exp (π * z.im)]
    have h1 : e₁ * (π * Y₀) ≤ ‖w‖ := by
      have h2 : e₁ * (π * Y₀) ≤ e₁ * (π * z.im) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz Real.pi_pos.le) he₁.le
      exact h2.trans ((mul_le_mul_of_nonneg_left hexp he₁.le).trans hbd)
    have h3 : (‖w‖ + 1) / (e₁ * π) < Y₀ := by dsimp only [Y₀]; linarith
    have h4 := (div_lt_iff₀ (by positivity : 0 < e₁ * π)).mp h3
    linarith
  let δ₀ : ℝ := min (1 / 2) (π * ‖w‖ / (2 * d₂ + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hlow_ne : ∀ z : ℂ, inFund z → z.im ≤ δ₀ → hMod z ≠ w := by
    intro z hz hzim h0
    have hlt34 : z.im < 3 / 4 := lt_of_le_of_lt (hzim.trans (min_le_left _ _)) (by norm_num)
    have hca := ((inFund_cases hz).resolve_left (not_le.mpr hlt34)).2
    obtain ⟨v, hvim, hvre, _, hheq, _⟩ := cone_shift_both hz.2.2 hca
    have hv_pos : 0 < v.im := by rw [hvim]; exact hz.2.2
    have hv_le1 : v.im ≤ 1 := by rw [hvim]; linarith
    have hh := (hcone v hv_pos hv_le1 hvre).2.2.2
    rw [← hheq, h0] at hh
    have hY_lo : 1 / (2 * z.im) ≤ (-1 / v).im := by rw [← hvim]; exact (cone_inv_im hv_pos hvre).1
    have hexp_le : Real.exp (-2 * π * (-1 / v).im) ≤ Real.exp (-π / z.im) := by
      apply Real.exp_le_exp.mpr
      have h1 : 2 * π * (1 / (2 * z.im)) = π / z.im := by field_simp [hz.2.2.ne' ]
      have h2 := mul_le_mul_of_nonneg_left hY_lo (by positivity : (0 : ℝ) ≤ 2 * π)
      have ha1 : -2 * π * (-1 / v).im = -(2 * π * (-1 / v).im) := by ring
      have ha2 : -π / z.im = -(π / z.im) := by ring
      linarith
    have he1 := exp_neg_inv_le_pow π Real.pi_pos 1 hz.2.2
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at he1
    have hle_d : δ₀ ≤ π * ‖w‖ / (2 * d₂ + 1) := min_le_right _ _
    have h1 : d₂ * (z.im / π) ≤ ‖w‖ / 2 := by
      have h2 : d₂ * (z.im / π) ≤ d₂ * (δ₀ / π) := by gcongr
      refine h2.trans ?_
      have h3 : δ₀ / π ≤ ‖w‖ / (2 * d₂ + 1) := by
        rw [div_le_iff₀ Real.pi_pos]
        calc δ₀ ≤ π * ‖w‖ / (2 * d₂ + 1) := hle_d
          _ = ‖w‖ / (2 * d₂ + 1) * π := by ring
      have h4 : d₂ * (δ₀ / π) ≤ d₂ * (‖w‖ / (2 * d₂ + 1)) := mul_le_mul_of_nonneg_left h3 hd₂.le
      refine h4.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hfin := hh.trans ((mul_le_mul_of_nonneg_left (hexp_le.trans he1) hd₂.le).trans h1)
    linarith
  have hbdry_ne : ∀ z : ℂ, inFund z → (|z.re| = 1 ∨ ‖z‖ = 1) → hMod z ≠ w := by
    intro z hz hbd h0
    rcases hbd with hre | hnorm
    · have him0 : (hMod z).im = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hre with hr1 | hrm1
        · have heq : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hr1]
          rw [heq]; exact (hMod_vert_neg_real hz.2.2).1
        · have heq : 2 + z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hrm1]; ring
          rw [← hMod_period hz.2.2, heq]; exact (hMod_vert_neg_real hz.2.2).1
      rw [h0] at him0; exact hw him0
    · have hre_lt : |z.re| < 1 := by
        have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h1 : ‖z‖ ^ 2 = 1 := by rw [hnorm]; norm_num
          rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
        have h2 : z.re ^ 2 < 1 := by nlinarith [hz.2.2]
        rw [← sq_abs] at h2
        nlinarith [abs_nonneg z.re]
      obtain ⟨t, ht1, ht2, htre, htim⟩ := arc_re_surj (abs_lt.mp hre_lt).1 (abs_lt.mp hre_lt).2
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h1 : ‖z‖ ^ 2 = 1 := by rw [hnorm]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
      have hzim_eq : z.im = Real.sqrt (1 - z.re ^ 2) := by
        rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hz.2.2.le]
      have hz_arc : z = arc t := by apply Complex.ext <;> simp [htre, htim, hzim_eq]
      have him0 := (hMod_arc_pos_real ⟨ht1, ht2⟩).1
      rw [← hz_arc, h0] at him0; exact hw him0
  let Zset : Set ℂ := {z : ℂ | fundOpen z ∧ hMod z = w}
  have hZ_fin : Zset.Finite := by
    let K : Set ℂ := {z : ℂ | |z.re| ≤ 1 ∧ 1 ≤ ‖z‖ ∧ δ₀ ≤ z.im ∧ z.im ≤ Y₀}
    have hK_comp : IsCompact K := by
      have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) (1 + Y₀) := fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos (lt_of_lt_of_le hδ₀_pos hz.2.2.1)] at hle
        linarith [hz.1, hz.2.2.2]
      have hK_cl : IsClosed K := by
        refine IsClosed.inter (isClosed_le (Complex.continuous_re.abs) continuous_const)
          (IsClosed.inter (isClosed_le continuous_const continuous_norm)
            (IsClosed.inter (isClosed_le continuous_const Complex.continuous_im)
              (isClosed_le Complex.continuous_im continuous_const)))
      exact (isCompact_closedBall _ _).of_isClosed_subset hK_cl hK_sub
    have hZ_eq : Zset = K ∩ {z : ℂ | hMod z = w} := by
      ext z
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hwz⟩
        have hinf : inFund z := ⟨h1.le, h2.le, h3⟩
        have hlo : δ₀ ≤ z.im := by
          by_contra hlt; push Not at hlt; exact hlow_ne z hinf hlt.le hwz
        have hhi : z.im ≤ Y₀ := by
          by_contra hlt; push Not at hlt; exact hhigh_ne z hlt.le hwz
        exact ⟨⟨h1.le, h2.le, hlo, hhi⟩, hwz⟩
      · rintro ⟨⟨h1, h2, hlo, hhi⟩, hwz⟩
        have hz_pos : 0 < z.im := lt_of_lt_of_le hδ₀_pos hlo
        have hinf : inFund z := ⟨h1, h2, hz_pos⟩
        have h1' : |z.re| < 1 := lt_of_le_of_ne h1 fun heq => hbdry_ne z hinf (Or.inl heq) hwz
        have h2' : 1 < ‖z‖ := lt_of_le_of_ne h2 fun heq => hbdry_ne z hinf (Or.inr heq.symm) hwz
        exact ⟨⟨h1', h2', hz_pos⟩, hwz⟩
    have hZ_comp : IsCompact Zset := by
      rw [hZ_eq]
      have hcont : ContinuousOn hMod K := fun z hz =>
        (hMod_diff (lt_of_lt_of_le hδ₀_pos hz.2.2.1)).continuousAt.continuousWithinAt
      have hcl : IsClosed (K ∩ {z : ℂ | hMod z = w}) :=
        hcont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_singleton
      exact hK_comp.of_isClosed_subset hcl Set.inter_subset_left
    have hZ_isol : ∀ p ∈ Zset, ∃ r > 0, Metric.ball p r ∩ Zset ⊆ {p} := by
      intro p hp
      have han : AnalyticAt ℂ (fun ζ => hMod ζ - w) p := (hMod_analyticAt hp.1.2.2).sub analyticAt_const
      obtain ⟨g, hg_an, hg_ne, hfg⟩ := han.analyticOrderAt_ne_top.mp (hMod_order_ne_top w hp.1.2.2)
      have hne_ev : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hg_an.continuousAt.eventually_ne hg_ne
      obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hfg.and hne_ev)
      refine ⟨r, hr, fun z ⟨hzb, hzZ⟩ => ?_⟩
      obtain ⟨hfeq, hgne⟩ := hr_sub (by simpa [Metric.mem_ball] using hzb)
      have h0 : hMod z - w = 0 := sub_eq_zero.mpr hzZ.2
      dsimp only at hfeq
      rw [h0, smul_eq_mul] at hfeq
      have hpow0 : (z - p) ^ analyticOrderNatAt (fun ζ => hMod ζ - w) p = 0 :=
        (mul_eq_zero.mp hfeq.symm).resolve_right hgne
      exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp (by by_contra h; exact pow_ne_zero _ h hpow0))
    choose r hr_pos hr_sub using hZ_isol
    have hcov : Zset ⊆ ⋃ p : Zset, Metric.ball p.1 (r p.1 p.2) :=
      fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos p hp)⟩
    obtain ⟨F, hF⟩ := hZ_comp.elim_finite_subcover (fun p : Zset => Metric.ball p.1 (r p.1 p.2))
      (fun _ => Metric.isOpen_ball) hcov
    refine (F.image Subtype.val).finite_toSet.subset fun z hz => ?_
    have hmem := hF hz
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨p, hpF, hzp⟩ := hmem
    have hzp_eq : z = p.1 := Set.mem_singleton_iff.mp (hr_sub p.1 p.2 ⟨hzp, hz⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hpF, hzp_eq.symm⟩)
  let S : Finset ℂ := hZ_fin.toFinset
  have hS_mem : ∀ p : ℂ, p ∈ S ↔ fundOpen p ∧ hMod p = w := by
    intro p; simp [S, Zset]
  let mult : ℂ → ℕ := fun p => analyticOrderNatAt (fun ζ => hMod ζ - w) p
  have hmult_pos : ∀ p ∈ S, 1 ≤ mult p := by
    intro p hp
    have hp' := (hS_mem p).mp hp
    have han : AnalyticAt ℂ (fun ζ => hMod ζ - w) p := (hMod_analyticAt hp'.1.2.2).sub analyticAt_const
    have hne0 : analyticOrderAt (fun ζ => hMod ζ - w) p ≠ 0 :=
      han.analyticOrderAt_ne_zero.mpr (sub_eq_zero.mpr hp'.2)
    have hntop := hMod_order_ne_top w hp'.1.2.2
    have hcast : (mult p : ℕ∞) ≠ 0 := by rwa [Nat.cast_analyticOrderNatAt hntop]
    have hm0 : mult p ≠ 0 := fun h0 => hcast (by simp [h0])
    omega
  have hsum_eq : (∑ p ∈ S, (mult p : ℂ)) = 1 := by
    let U : Set ℂ := {z : ℂ | 0 < z.im ∧ (hMod z = w → z ∈ S)}
    have hFreg_exists : ∃ Freg : ℂ → ℂ, DifferentiableOn ℂ Freg U ∧
        ∀ z ∈ U, z ∉ S → deriv hMod z / (hMod z - w) = Freg z + ∑ p ∈ S, (mult p : ℂ) * (z - p)⁻¹ := by
      let raw : ℂ → ℂ := fun z => deriv hMod z / (hMod z - w) - ∑ p ∈ S, (mult p : ℂ) * (z - p)⁻¹
      have hlocal : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
          ∀ᶠ z in 𝓝[≠] p, raw z = g z := by
        intro p hp
        have hp' := (hS_mem p).mp hp
        have han : AnalyticAt ℂ (fun ζ => hMod ζ - w) p := (hMod_analyticAt hp'.1.2.2).sub analyticAt_const
        obtain ⟨u, hu_an, hu_ne, hfu⟩ := han.analyticOrderAt_ne_top.mp (hMod_order_ne_top w hp'.1.2.2)
        let g : ℂ → ℂ := fun z => deriv u z / u z - ∑ q ∈ S.erase p, (mult q : ℂ) * (z - q)⁻¹
        have hg_an : AnalyticAt ℂ g p := by
          have h1 : AnalyticAt ℂ (fun z => deriv u z / u z) p := hu_an.deriv.div hu_an hu_ne
          have h2 : AnalyticAt ℂ (fun z => ∑ q ∈ S.erase p, (mult q : ℂ) * (z - q)⁻¹) p := by
            have hsum_eq : (fun z : ℂ => ∑ q ∈ S.erase p, (mult q : ℂ) * (z - q)⁻¹) =
                ∑ q ∈ S.erase p, fun z : ℂ => (mult q : ℂ) * (z - q)⁻¹ := by
              ext z; simp
            rw [hsum_eq]
            refine Finset.analyticAt_sum (S.erase p) fun q hq => ?_
            have hqp : p ≠ q := (Finset.mem_erase.mp hq).1.symm
            have hsub : AnalyticAt ℂ (fun z : ℂ => z - q) p :=
              (analyticAt_id (𝕜 := ℂ) (z := p)).sub analyticAt_const
            exact (analyticAt_const (v := (mult q : ℂ))).mul (hsub.inv (sub_ne_zero.mpr hqp))
          exact h1.sub h2
        refine ⟨g, hg_an, ?_⟩
        have hopen_ev : ∀ᶠ z in 𝓝 p, hMod z - w = (z - p) ^ mult p * u z := by
          filter_upwards [hfu] with z hz
          simpa only [smul_eq_mul, mult] using hz
        have hopen_u : ∀ᶠ z in 𝓝 p, u z ≠ 0 := hu_an.continuousAt.eventually_ne hu_ne
        have hopen_du : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ u z :=
          hu_an.eventually_analyticAt.mono fun _ h => h.differentiableAt
        have hderiv_ev : ∀ᶠ z in 𝓝 p, deriv hMod z =
            (mult p : ℂ) * (z - p) ^ (mult p - 1) * u z + (z - p) ^ mult p * deriv u z := by
          filter_upwards [eventually_eventually_nhds.mpr hopen_ev, hopen_du] with z hze hdu
          have hder1 : HasDerivAt (fun ζ => (ζ - p) ^ mult p * u ζ)
              ((mult p : ℂ) * (z - p) ^ (mult p - 1) * u z + (z - p) ^ mult p * deriv u z) z := by
            have ha : HasDerivAt (fun ζ => (ζ - p) ^ mult p) ((mult p : ℂ) * (z - p) ^ (mult p - 1)) z := by
              have h := ((hasDerivAt_id z).sub_const p).pow (mult p)
              rw [mul_one] at h
              exact h
            exact ha.mul hdu.hasDerivAt
          have hder2 : deriv (fun ζ => hMod ζ - w) z = deriv hMod z := deriv_sub_const w
          rw [← hder2, (hder1.congr_of_eventuallyEq hze).deriv]
        filter_upwards [nhdsWithin_le_nhds hopen_ev, nhdsWithin_le_nhds hopen_u,
          nhdsWithin_le_nhds hderiv_ev, self_mem_nhdsWithin] with z hze hu0 hde hz_ne
        have hsub_ne : z - p ≠ 0 := sub_ne_zero.mpr hz_ne
        have hm1 := hmult_pos p hp
        have hpow_ne : (z - p) ^ mult p ≠ 0 := pow_ne_zero _ hsub_ne
        have hpow_split : (z - p) ^ mult p = (z - p) ^ (mult p - 1) * (z - p) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
        have hquot : deriv hMod z / (hMod z - w) = (mult p : ℂ) * (z - p)⁻¹ + deriv u z / u z := by
          rw [hze, hde, add_div]
          congr 1
          · rw [hpow_split]; field_simp [hsub_ne, hu0, pow_ne_zero (mult p - 1) hsub_ne]
          · field_simp [hpow_ne, hu0]
        dsimp only [raw, g]
        rw [hquot, ← Finset.add_sum_erase S (fun q => (mult q : ℂ) * (z - q)⁻¹) hp]
        ring
      let Freg : ℂ → ℂ := fun z => if hz : z ∈ S then (hlocal z hz).choose z else raw z
      refine ⟨Freg, fun z hz => ?_, fun z _ hznot => ?_⟩
      · by_cases hmem : z ∈ S
        · obtain ⟨hg_an, hgev⟩ := (hlocal z hmem).choose_spec
          have hfeq : Freg =ᶠ[𝓝 z] (hlocal z hmem).choose := by
            have hnot_other : ∀ᶠ ζ in 𝓝 z, ∀ q ∈ S.erase z, ζ ≠ q := by
              have hfin : (↑(S.erase z) : Set ℂ).Finite := (S.erase z).finite_toSet
              have hcl : IsClosed (↑(S.erase z) : Set ℂ) := hfin.isClosed
              have hnotin : z ∉ (↑(S.erase z) : Set ℂ) := by simp
              filter_upwards [hcl.isOpen_compl.mem_nhds hnotin] with ζ hζ q hq h0
              exact hζ (h0 ▸ Finset.mem_coe.mpr hq)
            rw [eventually_nhdsWithin_iff] at hgev
            filter_upwards [hgev, hnot_other] with ζ hζeq hζother
            by_cases hζz : ζ = z
            · subst hζz; simp [Freg, hmem]
            · have hζnot : ζ ∉ S := fun hζS => hζother ζ (Finset.mem_erase.mpr ⟨hζz, hζS⟩) rfl
              simp only [Freg, hζnot, ↓reduceDIte]
              exact hζeq hζz
          exact (hg_an.differentiableAt.congr_of_eventuallyEq hfeq).differentiableWithinAt
        · have hnotS : ∀ᶠ ζ in 𝓝 z, ζ ∉ S := by
            have hcl : IsClosed (↑S : Set ℂ) := S.finite_toSet.isClosed
            exact hcl.isOpen_compl.mem_nhds (by simpa using hmem)
          have hfeq : Freg =ᶠ[𝓝 z] raw := hnotS.mono fun ζ hζ => by simp [Freg, hζ]
          have hdiff_raw : DifferentiableAt ℂ raw z := by
            have hne_w : hMod z - w ≠ 0 := sub_ne_zero.mpr fun h0 => hmem (hz.2 h0)
            have h1 : DifferentiableAt ℂ (fun ζ => deriv hMod ζ / (hMod ζ - w)) z :=
              ((hMod_analyticAt hz.1).deriv.differentiableAt).div ((hMod_diff hz.1).sub_const w) hne_w
            have h2 : DifferentiableAt ℂ (fun ζ => ∑ q ∈ S, (mult q : ℂ) * (ζ - q)⁻¹) z := by
              refine DifferentiableAt.fun_sum fun q hq => ?_
              have hzq : z - q ≠ 0 := sub_ne_zero.mpr fun h0 => hmem (h0 ▸ hq)
              exact differentiableAt_const _ |>.mul ((differentiableAt_id.sub_const q).inv hzq)
            exact h1.sub h2
          exact (hdiff_raw.congr_of_eventuallyEq hfeq).differentiableWithinAt
      · simp only [Freg, hznot, ↓reduceDIte, raw]; ring
    obtain ⟨Freg, hFreg_diff, hFreg_eq⟩ := hFreg_exists
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      by_cases hmem : z ∈ S
      · have hopen_im : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
        have han : AnalyticAt ℂ (fun ζ => hMod ζ - w) z := (hMod_analyticAt hz.1).sub analyticAt_const
        obtain ⟨g, hg_an, hg_ne, hfg⟩ := han.analyticOrderAt_ne_top.mp (hMod_order_ne_top w hz.1)
        filter_upwards [hopen_im.mem_nhds hz.1, hfg, hg_an.continuousAt.eventually_ne hg_ne] with ζ hζim hζeq hg0
        refine ⟨hζim, fun hwζ => ?_⟩
        have h0 : hMod ζ - w = 0 := sub_eq_zero.mpr hwζ
        rw [h0, smul_eq_mul] at hζeq
        have hpow0 := (mul_eq_zero.mp hζeq.symm).resolve_right hg0
        have hζz : ζ = z := sub_eq_zero.mp (by by_contra h; exact pow_ne_zero _ h hpow0)
        exact hζz ▸ hmem
      · have hopen_im : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
        have hne : hMod z ≠ w := fun h0 => hmem (hz.2 h0)
        filter_upwards [hopen_im.mem_nhds hz.1, (hMod_diff hz.1).continuousAt.eventually_ne hne] with ζ hζim hζne
        exact ⟨hζim, fun hwζ => absurd hwζ hζne⟩
    have hU_sub : ∀ {y Y : ℝ}, 0 < y → 1 + y < Y →
        ∀ z : ℂ, |z.re| ≤ 1 → Real.sqrt (1 - z.re ^ 2) + y ≤ z.im → z.im ≤ Y → z ∈ U := by
      intro y Y hy hY z hre him1 him2
      have hz_pos : 0 < z.im := lt_of_lt_of_le hy (by linarith [Real.sqrt_nonneg (1 - z.re ^ 2)])
      refine ⟨hz_pos, fun hwz => (hS_mem z).mpr ⟨⟨?_, ?_, hz_pos⟩, hwz⟩⟩
      · have hnorm_ge : 1 ≤ ‖z‖ := by
          have hsq : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
            have h1 : 1 - z.re ^ 2 ≤ z.im ^ 2 := by
              have h2 : Real.sqrt (1 - z.re ^ 2) ≤ z.im := by linarith
              have h3 : 0 ≤ 1 - z.re ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
              have h4 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - z.re ^ 2)]) h2
              rwa [Real.sq_sqrt h3] at h4
            linarith
          have h2 : (1 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
          nlinarith [norm_nonneg z]
        exact lt_of_le_of_ne hre fun h1 => hbdry_ne z ⟨hre, hnorm_ge, hz_pos⟩ (Or.inl h1) hwz
      · have hsq : 1 < z.re ^ 2 + z.im ^ 2 := by
          have h1 : Real.sqrt (1 - z.re ^ 2) < z.im := by linarith
          have h2 : 0 ≤ 1 - z.re ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
          have h3 : 1 - z.re ^ 2 < z.im ^ 2 := by
            rw [← Real.sq_sqrt h2]
            exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - z.re ^ 2)]) h1
          linarith
        have h2 : (1 : ℝ) ^ 2 < ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
        nlinarith [norm_nonneg z]
    have hmargin : ∃ y₁ > 0, ∀ p ∈ S, Real.sqrt (1 - p.re ^ 2) + y₁ < p.im := by
      by_cases hSne : S.Nonempty
      · let m : ℝ := S.inf' hSne fun p => p.im - Real.sqrt (1 - p.re ^ 2)
        have hm : 0 < m := (Finset.lt_inf'_iff hSne).mpr fun p hp => by
          have hp' := ((hS_mem p).mp hp).1
          have h2 : 0 ≤ 1 - p.re ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg p.re, hp'.1]
          have hsq : 1 < p.re ^ 2 + p.im ^ 2 := by
            have h1 : (1 : ℝ) ^ 2 < ‖p‖ ^ 2 := pow_lt_pow_left₀ hp'.2.1 zero_le_one two_ne_zero
            rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
          have hlt : Real.sqrt (1 - p.re ^ 2) < p.im := by
            rw [Real.sqrt_lt' hp'.2.2]; linarith
          linarith
        refine ⟨m / 2, half_pos hm, fun p hp => ?_⟩
        have hle : m ≤ p.im - Real.sqrt (1 - p.re ^ 2) := Finset.inf'_le _ hp
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        exact ⟨1 / 2, by norm_num, fun p hp => by simp [hSne] at hp⟩
    obtain ⟨y₁, hy₁_pos, hy₁_bd⟩ := hmargin
    have hformula : ∀ y : ℝ, 0 < y → y ≤ min y₁ (1 / 2) → ∀ Y : ℝ, Y₀ + 1 ≤ Y →
        (∫ t : ℝ in (-1 : ℝ)..1, speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
          (hMod (arc t + (y : ℂ) * Complex.I) - w))) -
        (∫ u : ℝ in (-1 : ℝ)..1, deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I) /
          (hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w)) =
        2 * (π : ℂ) * Complex.I * ∑ p ∈ S, (mult p : ℂ) := by
      intro y hy hy_le Y hY_ge
      have hres := fund_residue_formula hU_open hFreg_diff hy (by linarith [min_le_right y₁ (1 / 2)])
        (hU_sub hy (by linarith [min_le_right y₁ (1 / 2)])) S (fun p => (mult p : ℂ))
        (fun p hp => by
          have hp' := (hS_mem p).mp hp
          have hre := abs_lt.mp hp'.1.1
          have hltY : p.im < Y := by
            by_contra hge; push Not at hge
            exact hhigh_ne p (by linarith) hp'.2
          exact ⟨hre.1, hre.2, by linarith [hy₁_bd p hp, min_le_left y₁ (1 / 2)], hltY⟩)
        hFreg_eq
      have hv_cancel : (∫ s : ℝ in y..Y, deriv hMod ((1 : ℂ) + (s : ℂ) * Complex.I) /
            (hMod ((1 : ℂ) + (s : ℂ) * Complex.I) - w)) =
          ∫ s : ℝ in y..Y, deriv hMod ((-1 : ℂ) + (s : ℂ) * Complex.I) /
            (hMod ((-1 : ℂ) + (s : ℂ) * Complex.I) - w) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith [min_le_right y₁ (1 / 2)])] at hs
        have hs_pos : 0 < ((-1 : ℂ) + (s : ℂ) * Complex.I).im := by simp; linarith [hs.1]
        have heq : (1 : ℂ) + (s : ℂ) * Complex.I = 2 + ((-1 : ℂ) + (s : ℂ) * Complex.I) := by ring
        rw [heq, deriv_hMod_period hs_pos, hMod_period hs_pos]
      rw [hv_cancel] at hres
      linear_combination hres
    have htop_tendsto : Tendsto (fun Y : ℝ => ∫ u : ℝ in (-1 : ℝ)..1,
        deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I) /
          (hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w))
        atTop (𝓝 (-2 * (π : ℂ) * Complex.I)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlog := Metric.tendsto_nhds.mp (hMod_logDeriv_tendsto_high w) (ε / 4) (by positivity)
      obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp (eventually_comap.mp hlog)
      refine Filter.eventually_atTop.mpr ⟨max Y₁ (Y₀ + 1), fun Y hY => ?_⟩
      have hconst : (-2 * (π : ℂ) * Complex.I) = ∫ _ : ℝ in (-1 : ℝ)..1, (-((π : ℂ) * Complex.I)) := by
        rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
      rw [dist_eq_norm, hconst]
      have hint : IntervalIntegrable (fun u : ℝ => deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I) /
          (hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w)) volume (-1) 1 := by
        refine ContinuousOn.intervalIntegrable fun u _ => ?_
        have him : 0 < ((u : ℂ) + (Y : ℂ) * Complex.I).im := by simp; linarith [le_max_right Y₁ (Y₀ + 1)]
        have hne : hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w ≠ 0 :=
          sub_ne_zero.mpr (hhigh_ne _ (by simp; linarith [le_max_right Y₁ (Y₀ + 1)]))
        have hc : ContinuousAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) u :=
          Complex.continuous_ofReal.continuousAt.add continuousAt_const
        have hd_dh := ((hMod_analyticAt him).deriv.continuousAt).comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
        have hd_h := ((hMod_diff him).continuousAt).comp (f := fun x : ℝ => (x : ℂ) + (Y : ℂ) * Complex.I) hc
        exact (hd_dh.div (hd_h.sub continuousAt_const) hne).continuousWithinAt
      rw [← intervalIntegral.integral_sub hint intervalIntegrable_const]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4) fun u _ => ?_).trans_lt ?_
      · have hle := hY₁ Y (le_trans (le_max_left Y₁ (Y₀ + 1)) hY) ((u : ℂ) + (Y : ℂ) * Complex.I) (by simp)
        rw [dist_eq_norm] at hle; exact hle.le
      · norm_num; linarith
    have hconst_val : ∀ Y : ℝ, Y₀ + 1 ≤ Y →
        -(∫ u : ℝ in (-1 : ℝ)..1, deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I) /
          (hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w)) =
        2 * (π : ℂ) * Complex.I * ∑ p ∈ S, (mult p : ℂ) := by
      intro Y hY
      have hlim := hMod_arc_lifted_logDeriv_tendsto hw
      have hev : ∀ᶠ y : ℝ in 𝓝[>] 0,
          (∫ t : ℝ in (-1 : ℝ)..1, speed t * (deriv hMod (arc t + (y : ℂ) * Complex.I) /
            (hMod (arc t + (y : ℂ) * Complex.I) - w))) =
          2 * (π : ℂ) * Complex.I * ∑ p ∈ S, (mult p : ℂ) +
            (∫ u : ℝ in (-1 : ℝ)..1, deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I) /
              (hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w)) := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hy₁_pos (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
        linear_combination hformula y hy.1 hy.2.le Y hY
      have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      linear_combination h0
    have hfin : 2 * (π : ℂ) * Complex.I * ∑ p ∈ S, (mult p : ℂ) = 2 * (π : ℂ) * Complex.I := by
      have hneg := htop_tendsto.neg
      rw [show -(-2 * (π : ℂ) * Complex.I) = 2 * (π : ℂ) * Complex.I by ring] at hneg
      have hev : ∀ᶠ Y : ℝ in atTop,
          -(∫ u : ℝ in (-1 : ℝ)..1, deriv hMod ((u : ℂ) + (Y : ℂ) * Complex.I) /
            (hMod ((u : ℂ) + (Y : ℂ) * Complex.I) - w)) =
          2 * (π : ℂ) * Complex.I * ∑ p ∈ S, (mult p : ℂ) :=
        Filter.eventually_atTop.mpr ⟨Y₀ + 1, hconst_val⟩
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hneg
    have hpi_ne : (2 : ℂ) * (π : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    exact mul_left_cancel₀ hpi_ne (by simpa using hfin)
  have hsum_nat : ∑ p ∈ S, mult p = 1 := by
    have h1 : ((∑ p ∈ S, mult p : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      simpa [Nat.cast_sum] using hsum_eq
    exact Nat.cast_injective h1
  have hcard1 : S.card = 1 := by
    have hle : S.card ≤ ∑ p ∈ S, mult p := by
      calc S.card = ∑ _p ∈ S, 1 := by simp
        _ ≤ ∑ p ∈ S, mult p := Finset.sum_le_sum hmult_pos
    have hge : 1 ≤ S.card := by
      by_contra h0
      have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [he] at hsum_nat
    omega
  obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hcard1
  have hp_mem : fundOpen p ∧ hMod p = w := (hS_mem p).mp (hpS ▸ Finset.mem_singleton_self p)
  have hmult1 : mult p = 1 := by simpa [hpS] using hsum_nat
  have hderiv_ne : deriv hMod p ≠ 0 := by
    have han : AnalyticAt ℂ (fun ζ => hMod ζ - w) p := (hMod_analyticAt hp_mem.1.2.2).sub analyticAt_const
    obtain ⟨u, hu_an, hu_ne, hfu⟩ := han.analyticOrderAt_ne_top.mp (hMod_order_ne_top w hp_mem.1.2.2)
    have hfeq : (fun ζ => hMod ζ - w) =ᶠ[𝓝 p] fun ζ => (ζ - p) * u ζ := by
      filter_upwards [hfu] with ζ hζ
      have hζ' : hMod ζ - w = (ζ - p) ^ mult p * u ζ := by
        simpa only [smul_eq_mul, mult] using hζ
      rwa [hmult1, pow_one] at hζ'
    have hd1 : HasDerivAt (fun ζ => (ζ - p) * u ζ) (1 * u p + (p - p) * deriv u p) p :=
      ((hasDerivAt_id p).sub_const p).mul hu_an.differentiableAt.hasDerivAt
    have hd2 : deriv (fun ζ => hMod ζ - w) p = deriv hMod p := deriv_sub_const w
    have heq := (hd1.congr_of_eventuallyEq hfeq).deriv
    rw [hd2, sub_self, zero_mul, add_zero, one_mul] at heq
    rw [heq]; exact hu_ne
  refine ⟨p, hp_mem.1, hp_mem.2, hderiv_ne, fun q hq1 hq2 => ?_⟩
  have hqS : q ∈ S := (hS_mem q).mpr ⟨hq1, hq2⟩
  rw [hpS, Finset.mem_singleton] at hqS
  exact hqS

lemma hMod_open_map {z : ℂ} (hz : 0 < z.im) :
    𝓝 (hMod z) ≤ Filter.map hMod (𝓝 z) := by
  have han := hMod_analyticAt hz
  rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · exfalso
    have htop : analyticOrderAt (fun ζ => hMod ζ - hMod z) z = ⊤ :=
      analyticOrderAt_eq_top.mpr (hconst.mono fun ζ hζ => sub_eq_zero.mpr hζ)
    exact hMod_order_ne_top (hMod z) hz htop
  · exact hopen

lemma hMod_fundOpen_avoid_bdry {z : ℂ} (hz : fundOpen z) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, hMod (arc t) ≠ hMod z) ∧
    (∀ s : ℝ, 0 < s → hMod (1 + Complex.I * (s : ℂ)) ≠ hMod z) := by
  have hopenF : IsOpen {ζ : ℂ | fundOpen ζ} := by
    have h1 : IsOpen {ζ : ℂ | |ζ.re| < 1} := isOpen_lt Complex.continuous_re.abs continuous_const
    have h2 : IsOpen {ζ : ℂ | (1 : ℝ) < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
    have h3 : IsOpen {ζ : ℂ | (0 : ℝ) < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
    exact h1.inter (h2.inter h3)
  constructor
  · intro t ht heq
    have hpos_t : 0 < (arc t).im := arc_pos ht
    have hne1 : z ≠ arc t := fun h0 => by
      have hn := hz.2.1; rw [h0, arc_norm] at hn; linarith
    have hne2 : z ≠ arc (-t) := fun h0 => by
      have hn := hz.2.1; rw [h0, arc_norm] at hn; linarith
    obtain ⟨r₁, hr₁, hball1_sub⟩ := Metric.isOpen_iff.mp hopenF z hz
    let δ : ℝ := min (r₁ / 2) (min (‖z - arc t‖ / 2) (‖z - arc (-t)‖ / 2))
    have hδ : 0 < δ := lt_min (half_pos hr₁)
      (lt_min (half_pos (norm_sub_pos_iff.mpr hne1)) (half_pos (norm_sub_pos_iff.mpr hne2)))
    have hinv_cont : ContinuousAt (fun ζ : ℂ => -1 / ζ) (arc t) :=
      continuousAt_const.div continuousAt_id (arc_ne t)
    have hinv_at : -1 / arc t = arc (-t) := (arc_neg t).symm
    have hre_t : |(arc t).re| < 1 := by
      rw [arc_re, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), div_lt_one (by positivity)]
      rw [abs_mul, abs_of_pos two_pos]
      have hsq : 0 < (1 - |t|) ^ 2 := sq_pos_of_pos (by have h1 : |t| < 1 := abs_lt.mpr ht; linarith)
      nlinarith [sq_abs t]
    have hre_mt : |(arc (-t)).re| < 1 := by
      have hneg_mem : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [arc_re, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (-t) ^ 2), div_lt_one (by positivity)]
      rw [abs_mul, abs_of_pos two_pos]
      have hsq' : 0 < (1 - |-t|) ^ 2 := sq_pos_of_pos (by have h1 : |-t| < 1 := abs_lt.mpr hneg_mem; linarith)
      nlinarith [sq_abs (-t)]
    have hU2_nhds : {ζ : ℂ | 0 < ζ.im ∧ |ζ.re| < 1 ∧ ‖ζ - arc t‖ < δ ∧
        |(-1 / ζ).re| < 1 ∧ ‖(-1 / ζ) - arc (-t)‖ < δ} ∈ 𝓝 (arc t) := by
      have ha : {ζ : ℂ | 0 < ζ.im} ∈ 𝓝 (arc t) :=
        (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).mem_nhds hpos_t
      have hb : {ζ : ℂ | |ζ.re| < 1} ∈ 𝓝 (arc t) :=
        (isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).mem_nhds hre_t
      have hc : {ζ : ℂ | ‖ζ - arc t‖ < δ} ∈ 𝓝 (arc t) := by
        simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (arc t) hδ
      have hd : {ζ : ℂ | |(-1 / ζ).re| < 1} ∈ 𝓝 (arc t) :=
        hinv_cont.preimage_mem_nhds ((isOpen_lt Complex.continuous_re.abs (continuous_const (y := (1 : ℝ)))).mem_nhds
          (by rwa [hinv_at]))
      have he : {ζ : ℂ | ‖(-1 / ζ) - arc (-t)‖ < δ} ∈ 𝓝 (arc t) := by
        have hball : Metric.ball (arc (-t)) δ ∈ 𝓝 (-1 / arc t) := by
          rw [hinv_at]; exact Metric.ball_mem_nhds (arc (-t)) hδ
        have hpre := hinv_cont.preimage_mem_nhds hball
        refine Filter.mem_of_superset hpre fun ζ hζ => ?_
        simpa [Metric.mem_ball, dist_eq_norm] using hζ
      exact Filter.inter_mem ha (Filter.inter_mem hb (Filter.inter_mem hc (Filter.inter_mem hd he)))
    have hV1 : hMod '' Metric.ball z δ ∈ 𝓝 (hMod z) :=
      hMod_open_map hz.2.2 (Filter.image_mem_map (Metric.ball_mem_nhds z hδ))
    have hV2 : hMod '' {ζ : ℂ | 0 < ζ.im ∧ |ζ.re| < 1 ∧ ‖ζ - arc t‖ < δ ∧
        |(-1 / ζ).re| < 1 ∧ ‖(-1 / ζ) - arc (-t)‖ < δ} ∈ 𝓝 (hMod z) := by
      rw [← heq]
      exact hMod_open_map hpos_t (Filter.image_mem_map hU2_nhds)
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV1 hV2)
    let w : ℂ := hMod z + ((η / 2 : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ Metric.ball (hMod z) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - hMod z = ((η / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη),
        Complex.norm_I, mul_one]
      linarith
    have hw_im : w.im ≠ 0 := by
      have him0 : (hMod z).im = 0 := by rw [← heq]; exact (hMod_arc_pos_real ht).1
      have hwi : w.im = η / 2 := by simp [w, him0]
      rw [hwi]; linarith
    obtain ⟨⟨z₁, hz₁_b, hz₁_eq⟩, ⟨z₂, hz₂_u, hz₂_eq⟩⟩ := hη_sub hw_mem
    have hz₁_F : fundOpen z₁ := hball1_sub (Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 2) (min (‖z - arc t‖ / 2) (‖z - arc (-t)‖ / 2))]) hz₁_b)
    have hz₂_norm_ne : ‖z₂‖ ≠ 1 := by
      intro hn1
      obtain ⟨s, hs1, hs2, hsre, hsim⟩ := arc_re_surj (abs_lt.mp hz₂_u.2.1).1 (abs_lt.mp hz₂_u.2.1).2
      have hsq : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
        have h1 : ‖z₂‖ ^ 2 = 1 := by rw [hn1]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
      have him_eq : z₂.im = Real.sqrt (1 - z₂.re ^ 2) := by
        rw [show 1 - z₂.re ^ 2 = z₂.im ^ 2 by linarith, Real.sqrt_sq hz₂_u.1.le]
      have hzeq : z₂ = arc s := by apply Complex.ext <;> simp [hsre, hsim, him_eq]
      have him0 := (hMod_arc_pos_real ⟨hs1, hs2⟩).1
      rw [← hzeq, hz₂_eq] at him0; exact hw_im him0
    obtain ⟨_, _, _, _, huniq⟩ := hMod_arg_principle_nonreal hw_im
    rcases lt_or_gt_of_ne hz₂_norm_ne with hlt | hgt
    · let z₂' : ℂ := -1 / z₂
      have hz₂'_im : 0 < z₂'.im := by
        dsimp only [z₂']; rw [neg_div, one_div z₂, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
        exact div_pos hz₂_u.1 (Complex.normSq_pos.mpr (HalfLog.Modular.nz hz₂_u.1))
      have hz₂'_norm : 1 < ‖z₂'‖ := by
        dsimp only [z₂']; rw [norm_div, norm_neg, norm_one, one_div]
        exact one_lt_inv₀ (norm_pos_iff.mpr (HalfLog.Modular.nz hz₂_u.1)) |>.mpr hlt
      have hz₂'_F : fundOpen z₂' := ⟨hz₂_u.2.2.2.1, hz₂'_norm, hz₂'_im⟩
      have hz₂'_eq : hMod z₂' = w := by dsimp only [z₂']; rw [hMod_S hz₂_u.1, hz₂_eq]
      have heq12 : z₁ = z₂' := (huniq z₁ hz₁_F hz₁_eq).trans (huniq z₂' hz₂'_F hz₂'_eq).symm
      have hd1 : ‖z₁ - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_b
      have hd2 : ‖z₂' - arc (-t)‖ < δ := hz₂_u.2.2.2.2
      have htri : ‖z - arc (-t)‖ ≤ ‖z - z₁‖ + ‖z₂' - arc (-t)‖ := by
        rw [heq12]; exact norm_sub_le_norm_sub_add_norm_sub z z₂' (arc (-t))
      rw [norm_sub_rev z z₁] at htri
      have hδ2 : δ ≤ ‖z - arc (-t)‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    · have hz₂_F : fundOpen z₂ := ⟨hz₂_u.2.1, hgt, hz₂_u.1⟩
      have heq12 : z₁ = z₂ := (huniq z₁ hz₁_F hz₁_eq).trans (huniq z₂ hz₂_F hz₂_eq).symm
      have hd1 : ‖z₁ - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_b
      have hd2 : ‖z₂ - arc t‖ < δ := hz₂_u.2.2.1
      have htri : ‖z - arc t‖ ≤ ‖z - z₁‖ + ‖z₂ - arc t‖ := by
        rw [heq12]; exact norm_sub_le_norm_sub_add_norm_sub z z₂ (arc t)
      rw [norm_sub_rev z z₁] at htri
      have hδ2 : δ ≤ ‖z - arc t‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
  · intro s hs heq
    set b : ℂ := 1 + Complex.I * (s : ℂ) with hb_def
    have hb_im : 0 < b.im := by simp [hb_def, hs]
    have hne1 : z ≠ b := fun h0 => by
      have hr := hz.1; rw [h0] at hr; simp [hb_def] at hr
    have hne2 : z ≠ b - 2 := fun h0 => by
      have hr := hz.1; rw [h0] at hr; simp [hb_def] at hr; norm_num at hr
    obtain ⟨r₁, hr₁, hball1_sub⟩ := Metric.isOpen_iff.mp hopenF z hz
    have hb_norm : 1 < ‖b‖ := by
      have hsq : 1 < ‖b‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hb_def]; nlinarith
      nlinarith [norm_nonneg b]
    have hbm2_norm : 1 < ‖b - 2‖ := by
      have hsq : 1 < ‖b - 2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hb_def]; nlinarith
      nlinarith [norm_nonneg (b - 2)]
    let δ : ℝ := min (min (r₁ / 2) (min (‖z - b‖ / 2) (‖z - (b - 2)‖ / 2)))
      (min (min (s / 2) (1 / 2)) (min ((‖b‖ - 1) / 2) ((‖b - 2‖ - 1) / 2)))
    have hδ : 0 < δ := lt_min
      (lt_min (half_pos hr₁) (lt_min (half_pos (norm_sub_pos_iff.mpr hne1)) (half_pos (norm_sub_pos_iff.mpr hne2))))
      (lt_min (lt_min (half_pos hs) (by norm_num)) (lt_min (by linarith) (by linarith)))
    have hV1 : hMod '' Metric.ball z δ ∈ 𝓝 (hMod z) :=
      hMod_open_map hz.2.2 (Filter.image_mem_map (Metric.ball_mem_nhds z hδ))
    have hV2 : hMod '' Metric.ball b δ ∈ 𝓝 (hMod z) := by
      rw [← heq]
      exact hMod_open_map hb_im (Filter.image_mem_map (Metric.ball_mem_nhds b hδ))
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV1 hV2)
    let w : ℂ := hMod z + ((η / 2 : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ Metric.ball (hMod z) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - hMod z = ((η / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη),
        Complex.norm_I, mul_one]; linarith
    have hw_im : w.im ≠ 0 := by
      have him0 : (hMod z).im = 0 := by rw [← heq]; exact (hMod_vert_neg_real hs).1
      have hwi : w.im = η / 2 := by simp [w, him0]
      rw [hwi]; linarith
    obtain ⟨⟨z₁, hz₁_b, hz₁_eq⟩, ⟨z₂, hz₂_b, hz₂_eq⟩⟩ := hη_sub hw_mem
    have hδ_r1 : δ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_s : δ ≤ s / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδ_half : δ ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hδ_nb : δ ≤ (‖b‖ - 1) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδ_nb2 : δ ≤ (‖b - 2‖ - 1) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hz₁_F : fundOpen z₁ := hball1_sub (Metric.ball_subset_ball (by linarith) hz₁_b)
    have hz₂_d : ‖z₂ - b‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₂_b
    have hz₂_im : 0 < z₂.im := by
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z₂ - b)).trans hz₂_d.le)).1
      rw [Complex.sub_im] at h1; simp [hb_def] at h1; linarith
    have hz₂_re_d : |z₂.re - 1| < δ := by
      have h1 := (Complex.abs_re_le_norm (z₂ - b)).trans_lt hz₂_d
      simpa [hb_def] using h1
    have hz₂_re_ne : z₂.re ≠ 1 := by
      intro hr1
      have hzeq : z₂ = 1 + Complex.I * (z₂.im : ℂ) := by apply Complex.ext <;> simp [hr1]
      have him0 := (hMod_vert_neg_real hz₂_im).1
      rw [← hzeq, hz₂_eq] at him0; exact hw_im him0
    obtain ⟨_, _, _, _, huniq⟩ := hMod_arg_principle_nonreal hw_im
    rcases lt_or_gt_of_ne hz₂_re_ne with hlt | hgt
    · have hz₂_re_abs : |z₂.re| < 1 := by rw [abs_lt]; rw [abs_lt] at hz₂_re_d; constructor <;> linarith
      have hz₂_n : 1 < ‖z₂‖ := by
        have htri := norm_sub_norm_le b z₂
        rw [norm_sub_rev] at htri; linarith
      have hz₂_F : fundOpen z₂ := ⟨hz₂_re_abs, hz₂_n, hz₂_im⟩
      have heq12 : z₁ = z₂ := (huniq z₁ hz₁_F hz₁_eq).trans (huniq z₂ hz₂_F hz₂_eq).symm
      have hd1 : ‖z₁ - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_b
      have htri : ‖z - b‖ ≤ ‖z - z₁‖ + ‖z₂ - b‖ := by
        rw [heq12]; exact norm_sub_le_norm_sub_add_norm_sub z z₂ b
      rw [norm_sub_rev z z₁] at htri
      have hδ1 : δ ≤ ‖z - b‖ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    · let z₂' : ℂ := z₂ - 2
      have hz₂'_im : 0 < z₂'.im := by simpa [z₂'] using hz₂_im
      have hz₂'_re : |z₂'.re| < 1 := by
        dsimp only [z₂']; simp only [Complex.sub_re, Complex.re_ofNat]
        rw [abs_lt] at hz₂_re_d ⊢; constructor <;> linarith
      have hz₂'_n : 1 < ‖z₂'‖ := by
        have hsub : z₂' - (b - 2) = z₂ - b := by dsimp only [z₂']; ring
        have htri := norm_sub_norm_le (b - 2) z₂'
        have hrev : ‖(b - 2) - z₂'‖ = ‖z₂' - (b - 2)‖ := norm_sub_rev _ _
        rw [hrev, hsub] at htri; linarith
      have hz₂'_F : fundOpen z₂' := ⟨hz₂'_re, hz₂'_n, hz₂'_im⟩
      have hz₂'_eq : hMod z₂' = w := by
        have hper := hMod_period hz₂'_im
        rw [show (2 : ℂ) + z₂' = z₂ by dsimp only [z₂']; ring] at hper
        rw [← hper, hz₂_eq]
      have heq12 : z₁ = z₂' := (huniq z₁ hz₁_F hz₁_eq).trans (huniq z₂' hz₂'_F hz₂'_eq).symm
      have hd1 : ‖z₁ - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_b
      have htri : ‖z - (b - 2)‖ ≤ ‖z - z₁‖ + ‖z₂' - (b - 2)‖ := by
        rw [heq12]; exact norm_sub_le_norm_sub_add_norm_sub z z₂' (b - 2)
      rw [norm_sub_rev z z₁, show z₂' - (b - 2) = z₂ - b by dsimp only [z₂']; ring] at htri
      have hδ2 : δ ≤ ‖z - (b - 2)‖ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      linarith

lemma theta_cone_superdecay (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℂ, 0 < τ.im → τ.im ≤ 1 →
      (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
      ‖jacobiTheta τ‖ ^ 3 ≤ C * τ.im ^ m := by
  obtain ⟨_, a₂, _, _, _, _, _, ha₂, _, _, _, _, hcone⟩ := hMod_cone_exact
  let k : ℕ := m + 3
  refine ⟨a₂ ^ 3 * (k.factorial : ℝ) * (8 / (3 * π)) ^ k, by positivity, fun τ hτ hτ1 hca => ?_⟩
  obtain ⟨v, hvim, hvre, htheq, _, _⟩ := cone_shift_both hτ hca
  have hv_pos : 0 < v.im := by rw [hvim]; exact hτ
  have hv_le1 : v.im ≤ 1 := by rw [hvim]; exact hτ1
  have hth := (hcone v hv_pos hv_le1 hvre).1.2
  rw [← htheq] at hth
  have hfac := factor_cone_lo hv_pos hv_le1
  have hth_div : ‖jacobiTheta τ‖ ≤ a₂ * Real.exp (-π * (-1 / v).im / 4) / τ.im := by
    rw [← hvim]
    exact hth.trans (div_le_div_of_nonneg_left (by positivity) hv_pos hfac)
  have hY_lo : 1 / (2 * τ.im) ≤ (-1 / v).im := by rw [← hvim]; exact (cone_inv_im hv_pos hvre).1
  have hth3 : ‖jacobiTheta τ‖ ^ 3 ≤ a₂ ^ 3 * Real.exp (-3 * π / (8 * τ.im)) / τ.im ^ 3 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hth_div 3
    refine h1.trans ?_
    rw [div_pow, mul_pow, ← Real.exp_nat_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity)
    have h2 : 3 * π * (1 / (2 * τ.im)) / 4 = 3 * π / (8 * τ.im) := by field_simp [hτ.ne']; ring
    have h3 : 3 * π * (1 / (2 * τ.im)) / 4 ≤ 3 * π * (-1 / v).im / 4 := by
      have := mul_le_mul_of_nonneg_left hY_lo (by positivity : (0 : ℝ) ≤ 3 * π / 4)
      linarith
    have h4 : ((3 : ℕ) : ℝ) * (-π * (-1 / v).im / 4) = -(3 * π * (-1 / v).im / 4) := by push_cast; ring
    have h5 : -3 * π / (8 * τ.im) = -(3 * π / (8 * τ.im)) := by ring
    linarith
  have hexp := exp_neg_inv_le_pow (3 * π / 8) (by positivity) k hτ
  have heq_arg : -(3 * π / 8) / τ.im = -3 * π / (8 * τ.im) := by ring
  rw [heq_arg] at hexp
  have hdiv_arg : τ.im / (3 * π / 8) = (8 / (3 * π)) * τ.im := by field_simp [Real.pi_pos.ne']
  rw [hdiv_arg, mul_pow] at hexp
  refine hth3.trans ?_
  have h1 : a₂ ^ 3 * Real.exp (-3 * π / (8 * τ.im)) / τ.im ^ 3 ≤
      a₂ ^ 3 * ((k.factorial : ℝ) * ((8 / (3 * π)) ^ k * τ.im ^ k)) / τ.im ^ 3 := by
    gcongr
  refine h1.trans_eq ?_
  have hk_pow : τ.im ^ k = τ.im ^ m * τ.im ^ 3 := by dsimp only [k]; rw [pow_add]
  rw [hk_pow]
  field_simp [pow_ne_zero 3 hτ.ne']

set_option maxHeartbeats 800000 in
lemma K_fund_residue {z : ℂ} (hz : fundOpen z) (hz_im : (hMod z).im ≠ 0)
    {g : ℂ → ℂ} (hg_diff : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ g τ)
    {m : ℕ} {Cg : ℝ} (hCg : 0 < Cg)
    (hg_cone : ∀ τ : ℂ, 0 < τ.im → τ.im ≤ 1 → (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
      ‖g τ‖ ≤ Cg * (τ.im ^ m)⁻¹)
    {Ch : ℝ} (hCh : 0 < Ch)
    (hg_high : ∀ τ : ℂ, 1 ≤ τ.im → |τ.re| ≤ 1 → ‖g τ‖ ≤ Ch) :
    IntegrableOn (fun s : ℝ => K (1 + Complex.I * (s : ℂ)) z *
      (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) (Set.Ioi (0 : ℝ)) ∧
    (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * g (arc t)) +
      Complex.I * (∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) z *
        (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) = 2 * g z := by
  have hw_pos : 0 < |(hMod z).im| := abs_pos.mpr hz_im
  have hw_norm_pos : 0 < ‖hMod z‖ := lt_of_lt_of_le hw_pos (Complex.abs_im_le_norm _)
  obtain ⟨p, hpF, hph, hpd, hpuniq⟩ := hMod_arg_principle_nonreal hz_im
  have hpz : z = p := hpuniq z hz rfl
  subst hpz
  have hthz_ne : jacobiTheta z ≠ 0 := by
    intro h0
    have hhz0 : hMod z = 0 := by rw [hMod_def]; simp [h0]
    rw [hhz0] at hz_im; exact hz_im rfl
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨_, _, _, _, _, d₂, _, _, _, _, _, hd₂, hcone⟩ := hMod_cone_exact
  obtain ⟨Y₀_nat, hY₀_nat⟩ := exists_nat_gt ((2 * ‖hMod z‖ + 1) / (e₁ * π) + max z.im 3)
  let Y₀ : ℝ := (Y₀_nat : ℝ)
  have hY₀_gt : max z.im 3 < Y₀ := by
    dsimp only [Y₀]; linarith [show (0 : ℝ) ≤ (2 * ‖hMod z‖ + 1) / (e₁ * π) by positivity]
  have hhigh_bd : ∀ τ : ℂ, Y₀ ≤ τ.im → 2 * ‖hMod z‖ ≤ ‖hMod τ‖ ∧
      ‖hMod τ - hMod z‖ ≥ e₁ / 2 * Real.exp (π * τ.im) := by
    intro τ hτ
    have h1 := (hhigh τ (by linarith [le_max_right z.im 3])).1
    have hexp : π * τ.im ≤ Real.exp (π * τ.im) := by linarith [Real.add_one_le_exp (π * τ.im)]
    have h2 : 2 * ‖hMod z‖ ≤ e₁ * Real.exp (π * τ.im) := by
      have h3 : (2 * ‖hMod z‖ + 1) / (e₁ * π) < Y₀ := by
        dsimp only [Y₀]; linarith [le_max_right z.im 3]
      have h4 := (div_lt_iff₀ (by positivity : 0 < e₁ * π)).mp h3
      have h5 : e₁ * (π * Y₀) ≤ e₁ * (π * τ.im) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ Real.pi_pos.le) he₁.le
      exact (by linarith : 2 * ‖hMod z‖ ≤ e₁ * (π * Y₀)).trans
        (h5.trans (mul_le_mul_of_nonneg_left hexp he₁.le))
    have h3 : 2 * ‖hMod z‖ ≤ ‖hMod τ‖ := h2.trans h1
    refine ⟨h3, ?_⟩
    have htri := norm_sub_norm_le (hMod τ) (hMod z)
    linarith
  obtain ⟨Cth, hCth, hth_dec⟩ := theta_cone_superdecay m
  let Mz : ℝ := ‖deriv hMod z‖ / (π * ‖jacobiTheta z‖ ^ 3)
  have hMz_nn : 0 ≤ Mz := by positivity
  have hK_norm : ∀ τ : ℂ, ‖K τ z‖ = Mz * ‖jacobiTheta τ‖ ^ 3 / ‖hMod τ - hMod z‖ := by
    intro τ
    rw [K_norm_eq]
    dsimp only [Mz]
    have h1 : 0 < ‖jacobiTheta z‖ ^ 3 := pow_pos (norm_pos_iff.mpr hthz_ne) 3
    field_simp [Real.pi_pos.ne', h1.ne']
  have hcone_bd : ∀ τ : ℂ, 0 < τ.im → τ.im ≤ 1 → (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
      ‖hMod τ - hMod z‖ ≥ |(hMod z).im| → ‖K τ z * g τ‖ ≤ Mz * Cth * Cg / |(hMod z).im| := by
    intro τ hτ hτ1 hca hden
    rw [norm_mul, hK_norm]
    have h1 : ‖jacobiTheta τ‖ ^ 3 * ‖g τ‖ ≤ Cth * Cg := by
      have ha := hth_dec τ hτ hτ1 hca
      have hb := hg_cone τ hτ hτ1 hca
      calc ‖jacobiTheta τ‖ ^ 3 * ‖g τ‖
          ≤ (Cth * τ.im ^ m) * (Cg * (τ.im ^ m)⁻¹) := mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = Cth * Cg := by field_simp [pow_ne_zero m hτ.ne']
    calc Mz * ‖jacobiTheta τ‖ ^ 3 / ‖hMod τ - hMod z‖ * ‖g τ‖
        = Mz * (‖jacobiTheta τ‖ ^ 3 * ‖g τ‖) / ‖hMod τ - hMod z‖ := by ring
      _ ≤ Mz * (Cth * Cg) / |(hMod z).im| :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hMz_nn) hw_pos hden
      _ = Mz * Cth * Cg / |(hMod z).im| := by ring
  have hv_int : IntegrableOn (fun s : ℝ => K (1 + Complex.I * (s : ℂ)) z *
      (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) (Set.Ioi (0 : ℝ)) := by
    have hcont : ContinuousOn (fun s : ℝ => K (1 + Complex.I * (s : ℂ)) z *
        (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) (Set.Ioi (0 : ℝ)) := by
      intro s hs
      have him1 : 0 < (1 + Complex.I * (s : ℂ)).im := by simp; exact hs
      have him2 : 0 < (-1 + Complex.I * (s : ℂ)).im := by simp; exact hs
      have hne : hMod (1 + Complex.I * (s : ℂ)) - hMod z ≠ 0 := by
        intro h0
        have hi := congrArg Complex.im h0
        rw [Complex.sub_im, (hMod_vert_neg_real hs).1, zero_sub, Complex.zero_im, neg_eq_zero] at hi
        exact hz_im hi
      have hc1 : ContinuousAt (fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
      have hc2 : ContinuousAt (fun u : ℝ => (-1 : ℂ) + Complex.I * (u : ℂ)) s := by fun_prop
      have hK_c : ContinuousAt (fun u : ℝ => K (1 + Complex.I * (u : ℂ)) z) s := by
        have hth_c : ContinuousAt (fun u : ℝ => jacobiTheta ((1 : ℂ) + Complex.I * (u : ℂ))) s :=
          (continuousAt_jacobiTheta him1).comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1
        have hh_c : ContinuousAt (fun u : ℝ => hMod ((1 : ℂ) + Complex.I * (u : ℂ))) s :=
          (hMod_diff him1).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1
        unfold K
        exact (((hth_c.pow 3).div continuousAt_const (pow_ne_zero 3 hthz_ne)).mul
          continuousAt_const).div (hh_c.sub continuousAt_const) hne
      have hg_c : ContinuousAt (fun u : ℝ => g (1 + Complex.I * (u : ℂ)) - g (-1 + Complex.I * (u : ℂ))) s :=
        ((hg_diff _ him1).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + Complex.I * (u : ℂ)) hc1).sub
          ((hg_diff _ him2).continuousAt.comp (f := fun u : ℝ => (-1 : ℂ) + Complex.I * (u : ℂ)) hc2)
      exact (hK_c.mul hg_c).continuousWithinAt
    let B₁ : ℝ := 2 * (Mz * Cth * Cg / |(hMod z).im|)
    let B₂ : ℝ := 2 * (Mz * 8 * Ch / (e₁ / 2))
    let B₃ : ℝ := 2 * (Mz * 8 * Ch / |(hMod z).im|)
    let dom : ℝ → ℝ := fun s => if s ≤ Y₀ then max B₁ B₃ else B₂ * Real.exp (-π * s)
    have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun _ : ℝ => max B₁ B₃) (Set.Ioc (0 : ℝ) Y₀) :=
        integrableOn_const measure_Ioc_lt_top.ne
      have h2 : IntegrableOn (fun s : ℝ => B₂ * Real.exp (-π * s)) (Set.Ioi Y₀) :=
        ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y₀).const_mul B₂)
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) Y₀ ∪ Set.Ioi Y₀ :=
        (Set.Ioc_union_Ioi_eq_Ioi (by linarith [le_max_right z.im 3])).symm
      rw [hunion]
      refine IntegrableOn.union ?_ ?_
      · refine h1.congr_fun (fun s hs => by simp [dom, hs.2]) measurableSet_Ioc
      · refine h2.congr_fun (fun s (hs : Y₀ < s) => by simp [dom, not_le.mpr hs]) measurableSet_Ioi
    refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hden_im : |(hMod z).im| ≤ ‖hMod (1 + Complex.I * (s : ℂ)) - hMod z‖ := by
      have h1 := Complex.abs_im_le_norm (hMod (1 + Complex.I * (s : ℂ)) - hMod z)
      rw [Complex.sub_im, (hMod_vert_neg_real hs).1, zero_sub, abs_neg] at h1; exact h1
    have hK_eq_neg : K (-1 + Complex.I * (s : ℂ)) z = K (1 + Complex.I * (s : ℂ)) z := by
      have h := K_period_left (τ := -1 + Complex.I * (s : ℂ)) (z := z) (by simp; exact hs)
      rw [show (2 : ℂ) + (-1 + Complex.I * (s : ℂ)) = 1 + Complex.I * (s : ℂ) by ring] at h
      exact h.symm
    have hsplit : ‖K (1 + Complex.I * (s : ℂ)) z * (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))‖ ≤
        ‖K (1 + Complex.I * (s : ℂ)) z * g (1 + Complex.I * (s : ℂ))‖ +
        ‖K (-1 + Complex.I * (s : ℂ)) z * g (-1 + Complex.I * (s : ℂ))‖ := by
      rw [hK_eq_neg, mul_sub]; exact norm_sub_le _ _
    dsimp only [dom]
    split_ifs with hsY
    · rcases le_or_gt s 1 with hs1 | hs1
      · have h1 := hcone_bd (1 + Complex.I * (s : ℂ)) (by simp; exact hs) (by simp; exact hs1)
          (Or.inl (by simp [hs.le])) hden_im
        have hden_im2 : |(hMod z).im| ≤ ‖hMod (-1 + Complex.I * (s : ℂ)) - hMod z‖ := by
          have hper := hMod_period (z := -1 + Complex.I * (s : ℂ)) (by simp; exact hs)
          rw [show (2 : ℂ) + (-1 + Complex.I * (s : ℂ)) = 1 + Complex.I * (s : ℂ) by ring] at hper
          rwa [← hper]
        have h2 := hcone_bd (-1 + Complex.I * (s : ℂ)) (by simp; exact hs) (by simp; exact hs1)
          (Or.inr (by simp [hs.le])) hden_im2
        exact hsplit.trans (le_trans (by linarith : _ ≤ B₁) (le_max_left _ _))
      · have hth1 : ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 8 := by
          have h := (theta_high_bounds (w := 1 + Complex.I * (s : ℂ)) (by simp; linarith)).2
          calc ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
            _ = 8 := by norm_num
        have hth2 : ‖jacobiTheta (-1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 8 := by
          have h := (theta_high_bounds (w := -1 + Complex.I * (s : ℂ)) (by simp; linarith)).2
          calc ‖jacobiTheta (-1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
            _ = 8 := by norm_num
        have hden_im2 : |(hMod z).im| ≤ ‖hMod (-1 + Complex.I * (s : ℂ)) - hMod z‖ := by
          have hper := hMod_period (z := -1 + Complex.I * (s : ℂ)) (by simp; exact hs)
          rw [show (2 : ℂ) + (-1 + Complex.I * (s : ℂ)) = 1 + Complex.I * (s : ℂ) by ring] at hper
          rwa [← hper]
        have h1 : ‖K (1 + Complex.I * (s : ℂ)) z * g (1 + Complex.I * (s : ℂ))‖ ≤ Mz * 8 * Ch / |(hMod z).im| := by
          rw [norm_mul, hK_norm]
          have hg1 := hg_high (1 + Complex.I * (s : ℂ)) (by simp; linarith) (by simp)
          have hnum : Mz * ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 * ‖g (1 + Complex.I * (s : ℂ))‖ ≤ Mz * 8 * Ch := by
            have := mul_le_mul hth1 hg1 (norm_nonneg _) (by norm_num)
            have := mul_le_mul_of_nonneg_left this hMz_nn
            linarith
          rw [div_mul_eq_mul_div]
          exact div_le_div₀ (by positivity) hnum hw_pos hden_im
        have h2 : ‖K (-1 + Complex.I * (s : ℂ)) z * g (-1 + Complex.I * (s : ℂ))‖ ≤ Mz * 8 * Ch / |(hMod z).im| := by
          rw [norm_mul, hK_norm]
          have hg2 := hg_high (-1 + Complex.I * (s : ℂ)) (by simp; linarith) (by simp)
          have hnum : Mz * ‖jacobiTheta (-1 + Complex.I * (s : ℂ))‖ ^ 3 * ‖g (-1 + Complex.I * (s : ℂ))‖ ≤ Mz * 8 * Ch := by
            have := mul_le_mul hth2 hg2 (norm_nonneg _) (by norm_num)
            have := mul_le_mul_of_nonneg_left this hMz_nn
            linarith
          rw [div_mul_eq_mul_div]
          exact div_le_div₀ (by positivity) hnum hw_pos hden_im2
        exact hsplit.trans (le_trans (by linarith : _ ≤ B₃) (le_max_right _ _))
    · push Not at hsY
      have hth1 : ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 8 := by
        have h := (theta_high_bounds (w := 1 + Complex.I * (s : ℂ)) (by simp; linarith [le_max_right z.im 3])).2
        calc ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
          _ = 8 := by norm_num
      have hden := (hhigh_bd (1 + Complex.I * (s : ℂ)) (by simp; linarith)).2
      have him_eq : (1 + Complex.I * (s : ℂ)).im = s := by simp
      rw [him_eq] at hden
      have hg1 := hg_high (1 + Complex.I * (s : ℂ)) (by simp; linarith [le_max_right z.im 3]) (by simp)
      have hg2 := hg_high (-1 + Complex.I * (s : ℂ)) (by simp; linarith [le_max_right z.im 3]) (by simp)
      have hdiff_g : ‖g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ))‖ ≤ 2 * Ch :=
        (norm_sub_le _ _).trans (by linarith)
      rw [norm_mul, hK_norm]
      have hnum : Mz * ‖jacobiTheta (1 + Complex.I * (s : ℂ))‖ ^ 3 *
          ‖g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ))‖ ≤ Mz * 8 * (2 * Ch) := by
        have := mul_le_mul hth1 hdiff_g (norm_nonneg _) (by norm_num)
        have := mul_le_mul_of_nonneg_left this hMz_nn
        linarith
      rw [div_mul_eq_mul_div]
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      dsimp only [B₂]; field_simp [(Real.exp_pos _).ne', he₁.ne']
  refine ⟨hv_int, ?_⟩
  let U : Set ℂ := {τ : ℂ | 0 < τ.im ∧ (hMod τ = hMod z → τ = z)}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro τ hτ
    have hopen_im : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
    by_cases hτz : τ = z
    · subst hτz
      have han : AnalyticAt ℂ (fun ζ => hMod ζ - hMod τ) τ := (hMod_analyticAt hτ.1).sub analyticAt_const
      obtain ⟨u, hu_an, hu_ne, hfu⟩ := han.analyticOrderAt_ne_top.mp (hMod_order_ne_top (hMod τ) hτ.1)
      filter_upwards [hopen_im.mem_nhds hτ.1, hfu, hu_an.continuousAt.eventually_ne hu_ne] with ζ hζim hζeq hu0
      refine ⟨hζim, fun heq => ?_⟩
      have h0 : hMod ζ - hMod τ = 0 := sub_eq_zero.mpr heq
      rw [h0, smul_eq_mul] at hζeq
      have hpow0 := (mul_eq_zero.mp hζeq.symm).resolve_right hu0
      exact sub_eq_zero.mp (by by_contra h; exact pow_ne_zero _ h hpow0)
    · have hne : hMod τ ≠ hMod z := fun h0 => hτz (hτ.2 h0)
      filter_upwards [hopen_im.mem_nhds hτ.1, (hMod_diff hτ.1).continuousAt.eventually_ne hne] with ζ hζim hζne
      exact ⟨hζim, fun h0 => absurd h0 hζne⟩
  have hFreg_exists : ∃ Freg : ℂ → ℂ, DifferentiableOn ℂ Freg U ∧
      ∀ τ ∈ U, τ ≠ z → K τ z * g τ = Freg τ + (g z / ((π : ℂ) * Complex.I)) * (τ - z)⁻¹ := by
    have han : AnalyticAt ℂ (fun ζ => hMod ζ - hMod z) z := (hMod_analyticAt hz.2.2).sub analyticAt_const
    obtain ⟨u, hu_an, hu_ne, hfu⟩ := han.analyticOrderAt_ne_top.mp (hMod_order_ne_top (hMod z) hz.2.2)
    have hord1 : analyticOrderNatAt (fun ζ => hMod ζ - hMod z) z = 1 := by
      have hm_ne0 : analyticOrderNatAt (fun ζ => hMod ζ - hMod z) z ≠ 0 := by
        have h1 : analyticOrderAt (fun ζ => hMod ζ - hMod z) z ≠ 0 :=
          han.analyticOrderAt_ne_zero.mpr (sub_self _)
        intro h0; apply h1
        rw [← Nat.cast_analyticOrderNatAt (hMod_order_ne_top (hMod z) hz.2.2), h0]; rfl
      by_contra hne1
      have hge2 : 2 ≤ analyticOrderNatAt (fun ζ => hMod ζ - hMod z) z := by omega
      have hder0 : deriv hMod z = 0 := by
        have hfeq : (fun ζ => hMod ζ - hMod z) =ᶠ[𝓝 z] fun ζ =>
            (ζ - z) ^ analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z * u ζ := by
          filter_upwards [hfu] with ζ hζ
          simpa only [smul_eq_mul] using hζ
        have hd1 : HasDerivAt (fun ζ => (ζ - z) ^ analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z * u ζ)
            ((analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z : ℂ) *
              (z - z) ^ (analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z - 1) * u z +
              (z - z) ^ analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z * deriv u z) z := by
          have ha : HasDerivAt (fun ζ => (ζ - z) ^ analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z)
              ((analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z : ℂ) *
                (z - z) ^ (analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z - 1)) z := by
            have h := ((hasDerivAt_id z).sub_const z).pow (analyticOrderNatAt (fun ξ => hMod ξ - hMod z) z)
            rw [mul_one] at h
            exact h
          exact ha.mul hu_an.differentiableAt.hasDerivAt
        have heq := (hd1.congr_of_eventuallyEq hfeq).deriv
        rw [deriv_sub_const, sub_self, zero_pow (by omega), zero_pow (by omega)] at heq
        simpa using heq
      exact hpd hder0
    have hu_val : u z = deriv hMod z := by
      have hfeq : (fun ζ => hMod ζ - hMod z) =ᶠ[𝓝 z] fun ζ => (ζ - z) * u ζ := by
        filter_upwards [hfu] with ζ hζ
        simpa only [smul_eq_mul, hord1, pow_one] using hζ
      have hd1 : HasDerivAt (fun ζ => (ζ - z) * u ζ) (1 * u z + (z - z) * deriv u z) z :=
        ((hasDerivAt_id z).sub_const z).mul hu_an.differentiableAt.hasDerivAt
      have heq := (hd1.congr_of_eventuallyEq hfeq).deriv
      rw [deriv_sub_const, sub_self, zero_mul, add_zero, one_mul] at heq
      exact heq.symm
    let Q : ℂ → ℂ := fun τ =>
      (jacobiTheta τ ^ 3 / jacobiTheta z ^ 3) * (deriv hMod z / ((π : ℂ) * Complex.I)) * g τ / u τ -
      g z / ((π : ℂ) * Complex.I)
    have hQ_an : AnalyticAt ℂ Q z := by
      have hth_an : AnalyticAt ℂ jacobiTheta z :=
        ((Complex.analyticOnNhd_iff_differentiableOn (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)).mpr
          fun ζ hζ => (differentiableAt_jacobiTheta hζ).differentiableWithinAt) z hz.2.2
      have hg_an : AnalyticAt ℂ g z :=
        ((Complex.analyticOnNhd_iff_differentiableOn (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im)).mpr
          fun ζ hζ => (hg_diff ζ hζ).differentiableWithinAt) z hz.2.2
      exact (((((hth_an.pow 3).div analyticAt_const (pow_ne_zero 3 hthz_ne)).mul analyticAt_const).mul hg_an).div
        hu_an hu_ne).sub analyticAt_const
    have hQ_zero : Q z = 0 := by
      dsimp only [Q]
      rw [hu_val, div_self (pow_ne_zero 3 hthz_ne), one_mul]
      have hpi_ne : (π : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero
      field_simp [hpd, hpi_ne]
      ring
    have hQ_dslope : AnalyticAt ℂ (dslope Q z) z := hQ_an.dslope z
    let raw : ℂ → ℂ := fun τ => K τ z * g τ - (g z / ((π : ℂ) * Complex.I)) * (τ - z)⁻¹
    let Freg : ℂ → ℂ := fun τ => if τ = z then dslope Q z z else raw τ
    refine ⟨Freg, fun τ hτ => ?_, fun τ _ hne => by simp [Freg, hne, raw]⟩
    by_cases hτz : τ = z
    · subst hτz
      have hfeq : Freg =ᶠ[𝓝 τ] dslope Q τ := by
        filter_upwards [hfu, hu_an.continuousAt.eventually_ne hu_ne] with ζ hζ hu0
        by_cases hζτ : ζ = τ
        · subst hζτ; simp [Freg]
        · simp only [Freg, hζτ, ↓reduceIte, raw, dslope_of_ne _ hζτ, slope_def_field, hQ_zero, sub_zero]
          have hdiff_h : hMod ζ - hMod τ = (ζ - τ) * u ζ := by
            simpa only [smul_eq_mul, hord1, pow_one] using hζ
          unfold K Q
          rw [hdiff_h]
          simp only [div_eq_mul_inv, mul_inv]
          ring
      exact (hQ_dslope.differentiableAt.congr_of_eventuallyEq hfeq).differentiableWithinAt
    · have hfeq : Freg =ᶠ[𝓝 τ] raw := by
        have hne_nhds : {y : ℂ | y ≠ z} ∈ 𝓝 τ := isOpen_ne.mem_nhds hτz
        filter_upwards [hne_nhds] with ζ hζ
        simp [Freg, hζ]
      have hne_h : hMod τ - hMod z ≠ 0 := sub_ne_zero.mpr fun h0 => hτz (hτ.2 h0)
      have hK_d : DifferentiableAt ℂ (fun ζ => K ζ z) τ := by
        unfold K
        exact ((((differentiableAt_jacobiTheta hτ.1).pow 3).div_const _).mul_const _).div
          ((hMod_diff hτ.1).sub_const _) hne_h
      have hraw_d : DifferentiableAt ℂ raw τ :=
        (hK_d.mul (hg_diff τ hτ.1)).sub
          (differentiableAt_const _ |>.mul ((differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr hτz)))
      exact (hraw_d.congr_of_eventuallyEq hfeq).differentiableWithinAt
  obtain ⟨Freg, hFreg_diff, hFreg_eq⟩ := hFreg_exists
  have hU_sub : ∀ {y Y : ℝ}, 0 < y → 1 + y < Y →
      ∀ τ : ℂ, |τ.re| ≤ 1 → Real.sqrt (1 - τ.re ^ 2) + y ≤ τ.im → τ.im ≤ Y → τ ∈ U := by
    intro y Y hy hY τ hre him1 him2
    have hτ_pos : 0 < τ.im := lt_of_lt_of_le hy (by linarith [Real.sqrt_nonneg (1 - τ.re ^ 2)])
    refine ⟨hτ_pos, fun heq => ?_⟩
    have hnorm_gt : 1 < ‖τ‖ := by
      have hsq : 1 < τ.re ^ 2 + τ.im ^ 2 := by
        have h1 : Real.sqrt (1 - τ.re ^ 2) < τ.im := by linarith
        have h2 : 0 ≤ 1 - τ.re ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg τ.re]
        have h3 : 1 - τ.re ^ 2 < τ.im ^ 2 := by
          rw [← Real.sq_sqrt h2]; exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - τ.re ^ 2)]) h1
        linarith
      have h2 : (1 : ℝ) ^ 2 < ‖τ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      nlinarith [norm_nonneg τ]
    have hre_lt : |τ.re| < 1 := by
      refine lt_of_le_of_ne hre fun hr1 => ?_
      have him0 : (hMod τ).im = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hr1 with h1 | hm1
        · have he : τ = 1 + Complex.I * (τ.im : ℂ) := by apply Complex.ext <;> simp [h1]
          rw [he]; exact (hMod_vert_neg_real hτ_pos).1
        · have he : 2 + τ = 1 + Complex.I * (τ.im : ℂ) := by apply Complex.ext <;> simp [hm1]; ring
          rw [← hMod_period hτ_pos, he]; exact (hMod_vert_neg_real hτ_pos).1
      rw [heq] at him0; exact hz_im him0
    exact hpuniq τ ⟨hre_lt, hnorm_gt, hτ_pos⟩ heq
  have hmargin : 0 < z.im - Real.sqrt (1 - z.re ^ 2) := by
    have h2 : 0 ≤ 1 - z.re ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re, hz.1]
    have hsq : 1 < z.re ^ 2 + z.im ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ hz.2.1 zero_le_one two_ne_zero
      rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
    have hlt : Real.sqrt (1 - z.re ^ 2) < z.im := by rw [Real.sqrt_lt' hz.2.2]; linarith
    linarith
  let y₁ : ℝ := min ((z.im - Real.sqrt (1 - z.re ^ 2)) / 2) (1 / 2)
  have hy₁_pos : 0 < y₁ := lt_min (half_pos hmargin) (by norm_num)
  have hres_yY : ∀ y : ℝ, 0 < y → y ≤ y₁ → ∀ Y : ℝ, Y₀ + 1 ≤ Y →
      (∫ t : ℝ in (-1 : ℝ)..1, speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ s : ℝ in y..Y, K ((1 : ℂ) + (s : ℂ) * Complex.I) z *
        (g ((1 : ℂ) + (s : ℂ) * Complex.I) - g ((-1 : ℂ) + (s : ℂ) * Complex.I))) -
      (∫ u : ℝ in (-1 : ℝ)..1, K ((u : ℂ) + (Y : ℂ) * Complex.I) z * g ((u : ℂ) + (Y : ℂ) * Complex.I)) =
      2 * g z := by
    intro y hy hy_le Y hY
    have hY_gt : 1 + y < Y := by linarith [min_le_right ((z.im - Real.sqrt (1 - z.re ^ 2)) / 2) (1 / 2), le_max_right z.im 3]
    have hres := fund_residue_formula (f := fun τ => K τ z * g τ) hU_open hFreg_diff hy hY_gt (hU_sub hy hY_gt)
      {z} (fun _ => g z / ((π : ℂ) * Complex.I))
      (fun p hp => by
        rw [Finset.mem_singleton] at hp
        rw [hp]
        have hre := abs_lt.mp hz.1
        have hy_lt : y < z.im - Real.sqrt (1 - z.re ^ 2) :=
          lt_of_le_of_lt (hy_le.trans (min_le_left _ _)) (by linarith)
        exact ⟨hre.1, hre.2, by linarith, by linarith [le_max_left z.im 3]⟩)
      (fun τ hτ hnot => by
        rw [Finset.sum_singleton]
        exact hFreg_eq τ hτ (by simpa using hnot))
    rw [Finset.sum_singleton] at hres
    have h2gz : 2 * (π : ℂ) * Complex.I * (g z / ((π : ℂ) * Complex.I)) = 2 * g z := by
      have hpi_ne : (π : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero
      field_simp [hpi_ne]
    rw [h2gz] at hres
    have hv_comb : Complex.I * (∫ s : ℝ in y..Y, K ((1 : ℂ) + (s : ℂ) * Complex.I) z * g ((1 : ℂ) + (s : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in y..Y, K ((-1 : ℂ) + (s : ℂ) * Complex.I) z * g ((-1 : ℂ) + (s : ℂ) * Complex.I)) =
        Complex.I * (∫ s : ℝ in y..Y, K ((1 : ℂ) + (s : ℂ) * Complex.I) z *
          (g ((1 : ℂ) + (s : ℂ) * Complex.I) - g ((-1 : ℂ) + (s : ℂ) * Complex.I))) := by
      have hi1 : IntervalIntegrable (fun s : ℝ => K ((1 : ℂ) + (s : ℂ) * Complex.I) z * g ((1 : ℂ) + (s : ℂ) * Complex.I)) volume y Y := by
        refine ContinuousOn.intervalIntegrable fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith)] at hs
        have him : 0 < ((1 : ℂ) + (s : ℂ) * Complex.I).im := by simp; linarith [hs.1]
        have hne : hMod ((1 : ℂ) + (s : ℂ) * Complex.I) - hMod z ≠ 0 := by
          intro h0; have hi := congrArg Complex.im h0
          have h1 : ((1 : ℂ) + (s : ℂ) * Complex.I) = 1 + Complex.I * (s : ℂ) := by ring
          rw [h1, Complex.sub_im, (hMod_vert_neg_real (by linarith [hs.1])).1, zero_sub, Complex.zero_im, neg_eq_zero] at hi
          exact hz_im hi
        have hc : ContinuousAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * Complex.I) s := by fun_prop
        have hK_c : ContinuousAt (fun u : ℝ => K ((1 : ℂ) + (u : ℂ) * Complex.I) z) s := by
          have hth_c : ContinuousAt (fun u : ℝ => jacobiTheta ((1 : ℂ) + (u : ℂ) * Complex.I)) s :=
            (continuousAt_jacobiTheta him).comp (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * Complex.I) hc
          have hh_c : ContinuousAt (fun u : ℝ => hMod ((1 : ℂ) + (u : ℂ) * Complex.I)) s :=
            (hMod_diff him).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * Complex.I) hc
          unfold K
          exact (((hth_c.pow 3).div continuousAt_const (pow_ne_zero 3 hthz_ne)).mul
            continuousAt_const).div (hh_c.sub continuousAt_const) hne
        exact (hK_c.mul ((hg_diff _ him).continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * Complex.I) hc)).continuousWithinAt
      have hi2 : IntervalIntegrable (fun s : ℝ => K ((-1 : ℂ) + (s : ℂ) * Complex.I) z * g ((-1 : ℂ) + (s : ℂ) * Complex.I)) volume y Y := by
        refine ContinuousOn.intervalIntegrable fun s hs => ?_
        rw [Set.uIcc_of_le (by linarith)] at hs
        have him : 0 < ((-1 : ℂ) + (s : ℂ) * Complex.I).im := by simp; linarith [hs.1]
        have hne : hMod ((-1 : ℂ) + (s : ℂ) * Complex.I) - hMod z ≠ 0 := by
          have hper := hMod_period him
          rw [show (2 : ℂ) + ((-1 : ℂ) + (s : ℂ) * Complex.I) = 1 + Complex.I * (s : ℂ) by ring] at hper
          rw [← hper]; intro h0; have hi := congrArg Complex.im h0
          rw [Complex.sub_im, (hMod_vert_neg_real (by linarith [hs.1])).1, zero_sub, Complex.zero_im, neg_eq_zero] at hi
          exact hz_im hi
        have hc : ContinuousAt (fun u : ℝ => (-1 : ℂ) + (u : ℂ) * Complex.I) s := by fun_prop
        have hK_c : ContinuousAt (fun u : ℝ => K ((-1 : ℂ) + (u : ℂ) * Complex.I) z) s := by
          have hth_c : ContinuousAt (fun u : ℝ => jacobiTheta ((-1 : ℂ) + (u : ℂ) * Complex.I)) s :=
            (continuousAt_jacobiTheta him).comp (f := fun u : ℝ => (-1 : ℂ) + (u : ℂ) * Complex.I) hc
          have hh_c : ContinuousAt (fun u : ℝ => hMod ((-1 : ℂ) + (u : ℂ) * Complex.I)) s :=
            (hMod_diff him).continuousAt.comp (f := fun u : ℝ => (-1 : ℂ) + (u : ℂ) * Complex.I) hc
          unfold K
          exact (((hth_c.pow 3).div continuousAt_const (pow_ne_zero 3 hthz_ne)).mul
            continuousAt_const).div (hh_c.sub continuousAt_const) hne
        exact (hK_c.mul ((hg_diff _ him).continuousAt.comp (f := fun u : ℝ => (-1 : ℂ) + (u : ℂ) * Complex.I) hc)).continuousWithinAt
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      exact congrArg (Complex.I * ·) (intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le (by linarith)] at hs
        have hper := K_period_left (τ := (-1 : ℂ) + (s : ℂ) * Complex.I) (z := z) (by simp; linarith [hs.1])
        rw [show (2 : ℂ) + ((-1 : ℂ) + (s : ℂ) * Complex.I) = (1 : ℂ) + (s : ℂ) * Complex.I by ring] at hper
        rw [← hper]; ring)
    linear_combination hres - hv_comb
  have htop_zero : Tendsto (fun Y : ℝ => ∫ u : ℝ in (-1 : ℝ)..1,
      K ((u : ℂ) + (Y : ℂ) * Complex.I) z * g ((u : ℂ) + (Y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp_t : Tendsto (fun Y : ℝ => 2 * (Mz * 8 * Ch / (e₁ / 2)) * Real.exp (-π * Y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => Real.exp (-π * Y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
      simpa using h1.const_mul (2 * (Mz * 8 * Ch / (e₁ / 2)))
    have hlt := (Metric.tendsto_nhds.mp hexp_t ε hε).and (Filter.eventually_ge_atTop (Y₀ + 1))
    filter_upwards [hlt] with Y ⟨hYε, hYge⟩
    rw [dist_zero_right] at hYε ⊢
    have hbd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        ‖K ((u : ℂ) + (Y : ℂ) * Complex.I) z * g ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ≤
          (Mz * 8 * Ch / (e₁ / 2)) * Real.exp (-π * Y) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hth : ‖jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 3 ≤ 8 := by
        have h := (theta_high_bounds (w := (u : ℂ) + (Y : ℂ) * Complex.I) (by simp; linarith [le_max_right z.im 3])).2
        calc ‖jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h 3
          _ = 8 := by norm_num
      have hden := (hhigh_bd ((u : ℂ) + (Y : ℂ) * Complex.I) (by simp; linarith)).2
      have him_eq : ((u : ℂ) + (Y : ℂ) * Complex.I).im = Y := by simp
      rw [him_eq] at hden
      have hg1 := hg_high ((u : ℂ) + (Y : ℂ) * Complex.I) (by simp; linarith [le_max_right z.im 3]) (by simp [abs_le, hu.1, hu.2])
      rw [norm_mul, hK_norm, div_mul_eq_mul_div]
      have hnum : Mz * ‖jacobiTheta ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 3 * ‖g ((u : ℂ) + (Y : ℂ) * Complex.I)‖ ≤
          Mz * 8 * Ch := by
        have := mul_le_mul hth hg1 (norm_nonneg _) (by norm_num)
        have := mul_le_mul_of_nonneg_left this hMz_nn
        linarith
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]; field_simp [(Real.exp_pos _).ne', he₁.ne']
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => hbd u (by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Ioc_subset_Icc_self hu))
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint_le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hYε
    linarith
  have hv_tail : ∀ y : ℝ, 0 < y → y ≤ y₁ →
      Tendsto (fun Y : ℝ => ∫ s : ℝ in y..Y, K ((1 : ℂ) + (s : ℂ) * Complex.I) z *
        (g ((1 : ℂ) + (s : ℂ) * Complex.I) - g ((-1 : ℂ) + (s : ℂ) * Complex.I)))
        atTop (𝓝 (∫ s : ℝ in Set.Ioi y, K (1 + Complex.I * (s : ℂ)) z *
          (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ))))) := by
    intro y hy _
    have hint_y : IntegrableOn (fun s : ℝ => K (1 + Complex.I * (s : ℂ)) z *
        (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) (Set.Ioi y) :=
      hv_int.mono_set (Set.Ioi_subset_Ioi hy.le)
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi y hint_y tendsto_id
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop y] with Y _
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 : (1 : ℂ) + (s : ℂ) * Complex.I = 1 + Complex.I * (s : ℂ) := by ring
    have h2 : (-1 : ℂ) + (s : ℂ) * Complex.I = -1 + Complex.I * (s : ℂ) := by ring
    rw [h1, h2]
  have hy_eq : ∀ y : ℝ, 0 < y → y ≤ y₁ →
      (∫ t : ℝ in (-1 : ℝ)..1, speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ s : ℝ in Set.Ioi y, K (1 + Complex.I * (s : ℂ)) z *
        (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) = 2 * g z := by
    intro y hy hy_le
    have hlim := (((tendsto_const_nhds (x := ∫ t : ℝ in (-1 : ℝ)..1,
      speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I)))).add
      ((hv_tail y hy hy_le).const_mul Complex.I)).sub htop_zero)
    rw [sub_zero] at hlim
    have hev : ∀ᶠ Y : ℝ in atTop,
        (∫ t : ℝ in (-1 : ℝ)..1, speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ s : ℝ in y..Y, K ((1 : ℂ) + (s : ℂ) * Complex.I) z *
          (g ((1 : ℂ) + (s : ℂ) * Complex.I) - g ((-1 : ℂ) + (s : ℂ) * Complex.I))) -
        (∫ u : ℝ in (-1 : ℝ)..1, K ((u : ℂ) + (Y : ℂ) * Complex.I) z * g ((u : ℂ) + (Y : ℂ) * Complex.I)) =
        2 * g z := Filter.eventually_atTop.mpr ⟨Y₀ + 1, hres_yY y hy hy_le⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hv_y0 : Tendsto (fun y : ℝ => ∫ s : ℝ in Set.Ioi y, K (1 + Complex.I * (s : ℂ)) z *
      (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) z *
        (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ))))) := by
    have hlim : Tendsto (fun y : ℝ => ∫ s : ℝ in Set.Ioi (0 : ℝ),
        (Set.Ioi y).indicator (fun s : ℝ => K (1 + Complex.I * (s : ℂ)) z *
          (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) s) (𝓝[>] 0)
        (𝓝 (∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) z *
          (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ))))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun s => ‖K (1 + Complex.I * (s : ℂ)) z * (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))‖)
        ?_ ?_ hv_int.norm ?_
      · filter_upwards [self_mem_nhdsWithin] with y _
        exact (hv_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      · filter_upwards [self_mem_nhdsWithin] with y _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        by_cases hsy : y < s
        · simp [Set.indicator, hsy]
        · simp [Set.indicator, hsy]; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hs] with y hy
        simp [Set.indicator, hy.2]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hy.le)]
  have harc_y0 : Tendsto (fun y : ℝ => ∫ t : ℝ in (-1 : ℝ)..1,
      speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * g (arc t))) := by
    let δ₁ : ℝ := min (1 / 2) (π * ‖hMod z‖ / (2 * d₂ + 1))
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
    have hcomp_arc : ∃ y₂ : ℝ, 0 < y₂ ∧ y₂ ≤ y₁ ∧ ∃ B : ℝ, 0 < B ∧
        ∀ y ∈ Set.Ioo (0 : ℝ) y₂, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
          ‖speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))‖ ≤ B := by
      let Kc : Set ℂ := Metric.closedBall (0 : ℂ) 2 ∩ {τ : ℂ | δ₁ / 2 ≤ τ.im}
      have hKc : IsCompact Kc := (isCompact_closedBall _ _).inter_right (isClosed_le (continuous_const (y := δ₁ / 2)) Complex.continuous_im)
      have hKc_sub : Kc ⊆ {τ : ℂ | 0 < τ.im} := fun τ hτ => by
        show 0 < τ.im
        have : δ₁ / 2 ≤ τ.im := hτ.2
        linarith
      have hcont_h : ContinuousOn hMod Kc := fun τ hτ => (hMod_diff (hKc_sub hτ)).continuousAt.continuousWithinAt
      have hcont_th : ContinuousOn jacobiTheta Kc := fun τ hτ => (continuousAt_jacobiTheta (hKc_sub hτ)).continuousWithinAt
      have hcont_g : ContinuousOn g Kc := fun τ hτ => (hg_diff τ (hKc_sub hτ)).continuousAt.continuousWithinAt
      obtain ⟨Mth, hMth⟩ := hKc.exists_bound_of_continuousOn hcont_th
      obtain ⟨Mg, hMg⟩ := hKc.exists_bound_of_continuousOn hcont_g
      have hucont : UniformContinuousOn hMod Kc := hKc.uniformContinuousOn_of_continuous hcont_h
      rw [Metric.uniformContinuousOn_iff] at hucont
      obtain ⟨r, hr, hr_bd⟩ := hucont (|(hMod z).im| / 2) (half_pos hw_pos)
      let y₂ : ℝ := min y₁ (min (1 / 4) (min (δ₁ / 2) (r / 2)))
      have hy₂_pos : 0 < y₂ := lt_min hy₁_pos (lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hr)))
      let B₁ : ℝ := 2 * (Mz * Cth * Cg / (‖hMod z‖ / 2))
      let B₂ : ℝ := 2 * (Mz * (max Mth 1) ^ 3 * (max Mg 1) / (|(hMod z).im| / 2))
      refine ⟨y₂, hy₂_pos, min_le_left _ _, max B₁ B₂ + 1, by positivity, fun y hy t ht => ?_⟩
      have him : 0 < (arc t + (y : ℂ) * Complex.I).im := by simp; linarith [arc_pos ht, hy.1]
      rw [norm_mul]
      refine (mul_le_mul (speed_bound t) (le_rfl) (norm_nonneg _) (by norm_num)).trans ?_
      rcases le_or_gt (arc t + (y : ℂ) * Complex.I).im δ₁ with hlo | hhi
      · have hca : |(arc t + (y : ℂ) * Complex.I).re - 1| ≤ (arc t + (y : ℂ) * Complex.I).im ∨
            |(arc t + (y : ℂ) * Complex.I).re + 1| ≤ (arc t + (y : ℂ) * Complex.I).im := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          exact (arc_cone ht).imp (fun h => by linarith [hy.1]) (fun h => by linarith [hy.1])
        obtain ⟨v, hvim, hvre, _, hheq, _⟩ := cone_shift_both him hca
        have hv_pos : 0 < v.im := by rw [hvim]; exact him
        have hv_le1 : v.im ≤ 1 := by rw [hvim]; linarith [min_le_left (1 / 2 : ℝ) (π * ‖hMod z‖ / (2 * d₂ + 1))]
        have hh := (hcone v hv_pos hv_le1 hvre).2.2.2
        rw [← hheq] at hh
        have hY_lo : 1 / (2 * (arc t + (y : ℂ) * Complex.I).im) ≤ (-1 / v).im := by
          rw [← hvim]; exact (cone_inv_im hv_pos hvre).1
        have hexp_le : Real.exp (-2 * π * (-1 / v).im) ≤ Real.exp (-π / (arc t + (y : ℂ) * Complex.I).im) := by
          apply Real.exp_le_exp.mpr
          have h1 : 2 * π * (1 / (2 * (arc t + (y : ℂ) * Complex.I).im)) = π / (arc t + (y : ℂ) * Complex.I).im := by
            field_simp [him.ne']
          have h2 := mul_le_mul_of_nonneg_left hY_lo (by positivity : (0 : ℝ) ≤ 2 * π)
          have h3 : -2 * π * (-1 / v).im ≤ -(π / (arc t + (y : ℂ) * Complex.I).im) := by linarith
          rwa [← neg_div] at h3
        have he1 := exp_neg_inv_le_pow π Real.pi_pos 1 him
        simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at he1
        have hle_d : δ₁ ≤ π * ‖hMod z‖ / (2 * d₂ + 1) := min_le_right _ _
        have hhz_half : ‖hMod (arc t + (y : ℂ) * Complex.I)‖ ≤ ‖hMod z‖ / 2 := by
          have h2 : d₂ * ((arc t + (y : ℂ) * Complex.I).im / π) ≤ d₂ * (δ₁ / π) := by gcongr
          have h3 : δ₁ / π ≤ ‖hMod z‖ / (2 * d₂ + 1) := by
            rw [div_le_iff₀ Real.pi_pos]
            calc δ₁ ≤ π * ‖hMod z‖ / (2 * d₂ + 1) := hle_d
              _ = ‖hMod z‖ / (2 * d₂ + 1) * π := by ring
          have h4 : d₂ * (δ₁ / π) ≤ ‖hMod z‖ / 2 := by
            have := mul_le_mul_of_nonneg_left h3 hd₂.le
            refine this.trans ?_; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          exact hh.trans ((mul_le_mul_of_nonneg_left (hexp_le.trans he1) hd₂.le).trans (h2.trans h4))
        have hden : ‖hMod z‖ / 2 ≤ ‖hMod (arc t + (y : ℂ) * Complex.I) - hMod z‖ := by
          have htri := norm_sub_norm_le (hMod z) (hMod (arc t + (y : ℂ) * Complex.I))
          rw [norm_sub_rev] at htri; linarith
        have hprod : ‖jacobiTheta (arc t + (y : ℂ) * Complex.I)‖ ^ 3 * ‖g (arc t + (y : ℂ) * Complex.I)‖ ≤ Cth * Cg := by
          have ha := hth_dec _ him (by linarith [min_le_left (1 / 2 : ℝ) (π * ‖hMod z‖ / (2 * d₂ + 1))]) hca
          have hb := hg_cone _ him (by linarith [min_le_left (1 / 2 : ℝ) (π * ‖hMod z‖ / (2 * d₂ + 1))]) hca
          calc _ ≤ (Cth * (arc t + (y : ℂ) * Complex.I).im ^ m) * (Cg * ((arc t + (y : ℂ) * Complex.I).im ^ m)⁻¹) :=
                mul_le_mul ha hb (norm_nonneg _) (by positivity)
            _ = Cth * Cg := by field_simp [pow_ne_zero m him.ne']
        have hKg : ‖K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I)‖ ≤
            Mz * Cth * Cg / (‖hMod z‖ / 2) := by
          rw [norm_mul, hK_norm, div_mul_eq_mul_div]
          have hnum : Mz * ‖jacobiTheta (arc t + (y : ℂ) * Complex.I)‖ ^ 3 * ‖g (arc t + (y : ℂ) * Complex.I)‖ ≤ Mz * Cth * Cg := by
            have := mul_le_mul_of_nonneg_left hprod hMz_nn; linarith
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        have hfin : 2 * ‖K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I)‖ ≤ B₁ := by
          dsimp only [B₁]; linarith
        linarith [le_max_left B₁ B₂]
      · have hy4 : y ≤ 1 / 4 := hy.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hy_d : y < δ₁ / 2 := hy.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hy_r : y < r / 2 := hy.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hmem1 : arc t + (y : ℂ) * Complex.I ∈ Kc := by
          refine ⟨?_, by show δ₁ / 2 ≤ _; linarith⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          refine (norm_add_le _ _).trans ?_
          rw [arc_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1, Complex.norm_I, mul_one]; linarith
        have hmem0 : arc t ∈ Kc := by
          refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, arc_norm]; norm_num, ?_⟩
          show δ₁ / 2 ≤ (arc t).im
          have him_eq : (arc t + (y : ℂ) * Complex.I).im = (arc t).im + y := by simp
          linarith
        have hdist : dist (arc t + (y : ℂ) * Complex.I) (arc t) < r := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hy.1, Complex.norm_I, mul_one]; linarith
        have hdiff_lt := hr_bd _ hmem1 _ hmem0 hdist
        rw [dist_eq_norm] at hdiff_lt
        have h0_ge : |(hMod z).im| ≤ ‖hMod (arc t) - hMod z‖ := by
          have h1 := Complex.abs_im_le_norm (hMod (arc t) - hMod z)
          rw [Complex.sub_im, (hMod_arc_pos_real ht).1, zero_sub, abs_neg] at h1; exact h1
        have hden : |(hMod z).im| / 2 ≤ ‖hMod (arc t + (y : ℂ) * Complex.I) - hMod z‖ := by
          have htri := norm_sub_norm_le (hMod (arc t) - hMod z) (hMod (arc t) - hMod (arc t + (y : ℂ) * Complex.I))
          have heq : (hMod (arc t) - hMod z) - (hMod (arc t) - hMod (arc t + (y : ℂ) * Complex.I)) =
              hMod (arc t + (y : ℂ) * Complex.I) - hMod z := by ring
          rw [heq, norm_sub_rev (hMod (arc t)) (hMod (arc t + (y : ℂ) * Complex.I))] at htri; linarith
        have hth_bd : ‖jacobiTheta (arc t + (y : ℂ) * Complex.I)‖ ^ 3 ≤ (max Mth 1) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hMth _ hmem1).trans (le_max_left _ _)) 3
        have hg_bd : ‖g (arc t + (y : ℂ) * Complex.I)‖ ≤ max Mg 1 := (hMg _ hmem1).trans (le_max_left _ _)
        have hKg : ‖K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I)‖ ≤
            Mz * (max Mth 1) ^ 3 * (max Mg 1) / (|(hMod z).im| / 2) := by
          rw [norm_mul, hK_norm, div_mul_eq_mul_div]
          have hnum : Mz * ‖jacobiTheta (arc t + (y : ℂ) * Complex.I)‖ ^ 3 * ‖g (arc t + (y : ℂ) * Complex.I)‖ ≤
              Mz * (max Mth 1) ^ 3 * (max Mg 1) := by
            have := mul_le_mul hth_bd hg_bd (norm_nonneg _) (by positivity)
            have := mul_le_mul_of_nonneg_left this hMz_nn; linarith
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        have hfin : 2 * ‖K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I)‖ ≤ B₂ := by
          dsimp only [B₂]; linarith
        linarith [le_max_right B₁ B₂]
    obtain ⟨y₂, hy₂_pos, hy₂_le, B, hB_pos, hB_bd⟩ := hcomp_arc
    have hcongr : ∀ᶠ y : ℝ in 𝓝[>] 0,
        (∫ t : ℝ in (-1 : ℝ)..1, speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))) =
        ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I)) := by
      filter_upwards with y
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    refine Tendsto.congr' (hcongr.mono fun _ h => h.symm) ?_
    have heq_lim : (∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * g (arc t)) =
        ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * (K (arc t) z * g (arc t)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
    rw [heq_lim]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrableOn_const measure_Ioo_lt_top.ne) ?_
    · filter_upwards [Ioo_mem_nhdsGT hy₂_pos] with y hy
      have hcont : ContinuousOn (fun t : ℝ => speed t * (K (arc t + (y : ℂ) * Complex.I) z *
          g (arc t + (y : ℂ) * Complex.I))) (Set.Ioo (-1 : ℝ) 1) := by
        intro t ht
        have him : 0 < (arc t + (y : ℂ) * Complex.I).im := by simp; linarith [arc_pos ht, hy.1]
        have hne : hMod (arc t + (y : ℂ) * Complex.I) - hMod z ≠ 0 := by
          intro h0
          have heq_h : hMod (arc t + (y : ℂ) * Complex.I) = hMod z := sub_eq_zero.mp h0
          have hmemU : arc t + (y : ℂ) * Complex.I ∈ U := hU_sub (Y := Y₀ + 1) hy.1 (by linarith [hy.2, hy₂_le, min_le_right ((z.im - Real.sqrt (1 - z.re ^ 2)) / 2) (1 / 2), le_max_right z.im 3])
            (arc t + (y : ℂ) * Complex.I)
            (by simpa using (Complex.abs_re_le_norm (arc t)).trans_eq (arc_norm t))
            (by
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
                Complex.mul_im, zero_add]
              have hsq : (arc t).re ^ 2 + (arc t).im ^ 2 = 1 := by
                have h1 : ‖arc t‖ ^ 2 = 1 := by rw [arc_norm]; norm_num
                rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
              rw [show 1 - (arc t).re ^ 2 = (arc t).im ^ 2 by linarith, Real.sqrt_sq (arc_pos ht).le])
            (by
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
                Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
              have h1 : (arc t).im ≤ 1 := by rw [arc_im, div_le_one (by positivity)]; nlinarith
              linarith [hy.2, hy₂_le, min_le_right ((z.im - Real.sqrt (1 - z.re ^ 2)) / 2) (1 / 2), le_max_right z.im 3])
          have hzeq := hmemU.2 heq_h
          have him_eq := congrArg Complex.im hzeq
          have hre_eq := congrArg Complex.re hzeq
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add] at him_eq hre_eq
          have hsq : (arc t).re ^ 2 + (arc t).im ^ 2 = 1 := by
            have h1 : ‖arc t‖ ^ 2 = 1 := by rw [arc_norm]; norm_num
            rw [Complex.sq_norm, Complex.normSq_apply] at h1; nlinarith
          have him_sq : (arc t).im = Real.sqrt (1 - z.re ^ 2) := by
            rw [← hre_eq, show 1 - (arc t).re ^ 2 = (arc t).im ^ 2 by linarith, Real.sqrt_sq (arc_pos ht).le]
          have hy_lt : y < z.im - Real.sqrt (1 - z.re ^ 2) :=
            lt_of_lt_of_le hy.2 (hy₂_le.trans (min_le_left _ _)) |>.trans_le (by linarith)
          linarith
        have hc : ContinuousAt (fun u : ℝ => arc u + (y : ℂ) * Complex.I) t :=
          arc_cont.continuousAt.add continuousAt_const
        have hK_c : ContinuousAt (fun u : ℝ => K (arc u + (y : ℂ) * Complex.I) z) t := by
          have hth_c : ContinuousAt (fun u : ℝ => jacobiTheta (arc u + (y : ℂ) * Complex.I)) t :=
            (continuousAt_jacobiTheta him).comp (f := fun u : ℝ => arc u + (y : ℂ) * Complex.I) hc
          have hh_c : ContinuousAt (fun u : ℝ => hMod (arc u + (y : ℂ) * Complex.I)) t :=
            (hMod_diff him).continuousAt.comp (f := fun u : ℝ => arc u + (y : ℂ) * Complex.I) hc
          unfold K
          exact (((hth_c.pow 3).div continuousAt_const (pow_ne_zero 3 hthz_ne)).mul
            continuousAt_const).div (hh_c.sub continuousAt_const) hne
        exact (speed_cont.continuousAt.mul (hK_c.mul ((hg_diff _ him).continuousAt.comp (f := fun u : ℝ => arc u + (y : ℂ) * Complex.I) hc))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsGT hy₂_pos] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hB_bd y hy t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have him : 0 < (arc t).im := arc_pos ht
      have hne : hMod (arc t) - hMod z ≠ 0 := by
        intro h0; have hi := congrArg Complex.im h0
        rw [Complex.sub_im, (hMod_arc_pos_real ht).1, zero_sub, Complex.zero_im, neg_eq_zero] at hi
        exact hz_im hi
      have hc : ContinuousAt (fun y : ℝ => arc t + (y : ℂ) * Complex.I) 0 :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      have him0 : 0 < (arc t + ((0 : ℝ) : ℂ) * Complex.I).im := by simpa using him
      have hne0 : hMod (arc t + ((0 : ℝ) : ℂ) * Complex.I) - hMod z ≠ 0 := by simpa using hne
      have hK_c : ContinuousAt (fun y : ℝ => K (arc t + (y : ℂ) * Complex.I) z) 0 := by
        have hth_c : ContinuousAt (fun y : ℝ => jacobiTheta (arc t + (y : ℂ) * Complex.I)) 0 :=
          (continuousAt_jacobiTheta him0).comp (f := fun y : ℝ => arc t + (y : ℂ) * Complex.I) hc
        have hh_c : ContinuousAt (fun y : ℝ => hMod (arc t + (y : ℂ) * Complex.I)) 0 :=
          (hMod_diff him0).continuousAt.comp (f := fun y : ℝ => arc t + (y : ℂ) * Complex.I) hc
        unfold K
        exact (((hth_c.pow 3).div continuousAt_const (pow_ne_zero 3 hthz_ne)).mul
          continuousAt_const).div (hh_c.sub continuousAt_const) hne0
      have htot : ContinuousAt (fun y : ℝ => speed t * (K (arc t + (y : ℂ) * Complex.I) z *
          g (arc t + (y : ℂ) * Complex.I))) 0 :=
        continuousAt_const.mul (hK_c.mul ((hg_diff _ him0).continuousAt.comp (f := fun y : ℝ => arc t + (y : ℂ) * Complex.I) hc))
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
        (htot.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have hlim_tot := harc_y0.add (hv_y0.const_mul Complex.I)
  have hev_tot : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ t : ℝ in (-1 : ℝ)..1, speed t * (K (arc t + (y : ℂ) * Complex.I) z * g (arc t + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ s : ℝ in Set.Ioi y, K (1 + Complex.I * (s : ℂ)) z *
        (g (1 + Complex.I * (s : ℂ)) - g (-1 + Complex.I * (s : ℂ)))) = 2 * g z := by
    filter_upwards [Ioo_mem_nhdsGT hy₁_pos] with y hy
    exact hy_eq y hy.1 hy.2.le
  exact tendsto_nhds_unique hlim_tot (tendsto_const_nhds.congr' (hev_tot.mono fun _ h => h.symm))

lemma theta_ne_zero_of_inFund {z : ℂ} (hz : inFund z) : jacobiTheta z ≠ 0 := by
  rcases inFund_cases hz with hhi | ⟨hlo, hca⟩
  · intro h0
    have h1 := (theta_high_bounds (by linarith : (1 / 2 : ℝ) ≤ z.im)).1
    rw [h0, norm_zero] at h1; norm_num at h1
  · obtain ⟨a₁, _, _, _, _, _, ha₁, _, _, _, _, _, hcone⟩ := hMod_cone_exact
    obtain ⟨v, hvim, hvre, htheq, _, _⟩ := cone_shift_both hz.2.2 hca
    have hv_pos : 0 < v.im := by rw [hvim]; exact hz.2.2
    have hv_le1 : v.im ≤ 1 := by rw [hvim]; linarith
    have h1 := (hcone v hv_pos hv_le1 hvre).1.1
    rw [← htheq] at h1
    intro h0
    rw [h0, norm_zero] at h1
    have hpos : 0 < a₁ * Real.exp (-π * (-1 / v).im / 4) / ‖HalfLog.Modular.factor v‖ :=
      div_pos (mul_pos ha₁ (Real.exp_pos _)) (norm_pos_iff.mpr (HalfLog.Modular.factor_ne hv_pos))
    linarith

lemma hMod_ne_zero_of_inFund {z : ℂ} (hz : inFund z) : hMod z ≠ 0 := by
  rw [hMod_def]
  exact pow_ne_zero 12 (div_ne_zero (theta_ne_zero_of_inFund hz) (ModularForm.eta_ne_zero hz.2.2))

lemma K_diff_right (τ : ℂ) {w : ℂ} (hw : 0 < w.im) (hth : jacobiTheta w ≠ 0)
    (hden : hMod τ - hMod w ≠ 0) :
    DifferentiableAt ℂ (fun v : ℂ => K τ v) w := by
  unfold K
  have h1 : DifferentiableAt ℂ (fun v : ℂ => jacobiTheta τ ^ 3 / jacobiTheta v ^ 3) w :=
    (differentiableAt_const (jacobiTheta τ ^ 3)).div ((differentiableAt_jacobiTheta hw).pow 3) (pow_ne_zero 3 hth)
  have h2 : DifferentiableAt ℂ (fun v : ℂ => deriv hMod v / ((π : ℂ) * Complex.I)) w :=
    (hMod_analyticAt hw).deriv.differentiableAt.div_const ((π : ℂ) * Complex.I)
  have h3 : DifferentiableAt ℂ (fun v : ℂ => hMod τ - hMod v) w :=
    (differentiableAt_const (hMod τ)).sub (hMod_diff hw)
  exact (h1.mul h2).div h3 hden

def A_ker (l : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ in Set.Ioo (-1 : ℝ) 1, speed t * K (arc t) z * waveDeriv l (arc t) x

def J_ker (l : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  -Complex.I * ∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) z *
    (waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x)

def B_ker (l : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  2 * waveDeriv l z x + J_ker l z x

lemma A_ker_period (l : ℕ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    A_ker l (2 + z) x = A_ker l z x := by
  unfold A_ker
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [K_period_right hz]

lemma J_ker_S (l : ℕ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    J_ker l (-1 / z) x = -HalfLog.Modular.factor z * J_ker l z x := by
  unfold J_ker
  have h1 : (∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) (-1 / z) *
      (waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x)) =
      (-HalfLog.Modular.factor z) * ∫ s : ℝ in Set.Ioi (0 : ℝ), K (1 + Complex.I * (s : ℂ)) z *
        (waveDeriv l (1 + Complex.I * (s : ℂ)) x - waveDeriv l (-1 + Complex.I * (s : ℂ)) x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [K_S_right hz]; ring
  rw [h1]; ring

lemma waveDeriv_diff_z (l : ℕ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    DifferentiableAt ℂ (fun ζ : ℂ => waveDeriv l ζ x) z := by
  unfold waveDeriv
  have hsc : DifferentiableAt ℂ (fun ζ : ℂ => HalfLog.Regular.scale ζ x) z :=
    differentiableAt_id.mul_const _
  have hker := (HalfLog.Regular.kernel_analytic l (HalfLog.Regular.scale_pos hz x)).differentiableAt
  exact differentiableAt_const _ |>.mul ((hsc.pow l).mul
    (hker.comp (f := fun ζ : ℂ => HalfLog.Regular.scale ζ x) z hsc))

lemma hMod_arc_dist_pos {w₀ : ℂ} (hw0 : w₀ ≠ 0) (hav : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, hMod (arc t) ≠ w₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1, c ≤ ‖hMod (arc t) - w₀‖ := by
  obtain ⟨_, _, _, _, _, d₂, _, _, _, _, _, hd₂, hcone⟩ := hMod_cone_exact
  have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw0
  let δ : ℝ := min (1 / 2) (π * ‖w₀‖ / (2 * d₂ + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsmall : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (arc t).im ≤ δ → ‖w₀‖ / 2 ≤ ‖hMod (arc t) - w₀‖ := by
    intro t ht him
    have hpos := arc_pos ht
    obtain ⟨v, hvim, hvre, _, hheq, _⟩ := cone_shift_both hpos (arc_cone ht)
    have hv_pos : 0 < v.im := by rw [hvim]; exact hpos
    have hv_le1 : v.im ≤ 1 := by rw [hvim]; linarith [min_le_left (1 / 2 : ℝ) (π * ‖w₀‖ / (2 * d₂ + 1))]
    have hh := (hcone v hv_pos hv_le1 hvre).2.2.2
    rw [← hheq] at hh
    have hY_lo : 1 / (2 * (arc t).im) ≤ (-1 / v).im := by rw [← hvim]; exact (cone_inv_im hv_pos hvre).1
    have hexp_le : Real.exp (-2 * π * (-1 / v).im) ≤ Real.exp (-π / (arc t).im) := by
      apply Real.exp_le_exp.mpr
      have h1 : 2 * π * (1 / (2 * (arc t).im)) = π / (arc t).im := by field_simp [hpos.ne']
      have h2 := mul_le_mul_of_nonneg_left hY_lo (by positivity : (0 : ℝ) ≤ 2 * π)
      have ha1 : -2 * π * (-1 / v).im = -(2 * π * (-1 / v).im) := by ring
      have ha2 : -π / (arc t).im = -(π / (arc t).im) := by ring
      linarith
    have he1 := exp_neg_inv_le_pow π Real.pi_pos 1 hpos
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at he1
    have hle_d : δ ≤ π * ‖w₀‖ / (2 * d₂ + 1) := min_le_right _ _
    have h1 : d₂ * ((arc t).im / π) ≤ ‖w₀‖ / 2 := by
      have h2 : d₂ * ((arc t).im / π) ≤ d₂ * (δ / π) := by gcongr
      have h3 : δ / π ≤ ‖w₀‖ / (2 * d₂ + 1) := by
        rw [div_le_iff₀ Real.pi_pos]
        calc δ ≤ π * ‖w₀‖ / (2 * d₂ + 1) := hle_d
          _ = ‖w₀‖ / (2 * d₂ + 1) * π := by ring
      have h4 : d₂ * (δ / π) ≤ ‖w₀‖ / 2 := by
        have := mul_le_mul_of_nonneg_left h3 hd₂.le
        refine this.trans ?_; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact h2.trans h4
    have hhh := hh.trans ((mul_le_mul_of_nonneg_left (hexp_le.trans he1) hd₂.le).trans h1)
    have htri := norm_sub_norm_le w₀ (hMod (arc t))
    rw [norm_sub_rev] at htri; linarith
  let Kc : Set ℝ := Set.Icc (-1 : ℝ) 1 ∩ {t : ℝ | δ ≤ (arc t).im}
  have hKc_comp : IsCompact Kc :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (Complex.continuous_im.comp arc_cont))
  have hKc_sub : Kc ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ⟨ht1, ht2⟩
    have him : 0 < (arc t).im := lt_of_lt_of_le hδ_pos ht2
    rw [arc_im] at him
    have h1 : 0 < 1 - t ^ 2 := by
      have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 1 + t ^ 2)).mp him
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  by_cases hne : Kc.Nonempty
  · have hcont : ContinuousOn (fun t : ℝ => ‖hMod (arc t) - w₀‖) Kc := fun t ht =>
      (((hMod_diff (arc_pos (hKc_sub ht))).continuousAt.comp arc_cont.continuousAt).sub
        continuousAt_const).norm.continuousWithinAt
    obtain ⟨t₀, ht₀, hmin⟩ := hKc_comp.exists_isMinOn hne hcont
    have ht₀_pos : 0 < ‖hMod (arc t₀) - w₀‖ := norm_sub_pos_iff.mpr (hav t₀ (hKc_sub ht₀))
    refine ⟨min (‖w₀‖ / 2) ‖hMod (arc t₀) - w₀‖, lt_min (half_pos hw_pos) ht₀_pos, fun t ht => ?_⟩
    rcases le_or_gt (arc t).im δ with hlo | hhi
    · exact (min_le_left _ _).trans (hsmall t ht hlo)
    · exact (min_le_right _ _).trans (hmin ⟨Set.Ioo_subset_Icc_self ht, hhi.le⟩)
  · refine ⟨‖w₀‖ / 2, half_pos hw_pos, fun t ht => ?_⟩
    have hlo : (arc t).im ≤ δ := by
      by_contra hgt; push Not at hgt
      exact hne ⟨t, Set.Ioo_subset_Icc_self ht, hgt.le⟩
    exact hsmall t ht hlo

end Ux01Proof
