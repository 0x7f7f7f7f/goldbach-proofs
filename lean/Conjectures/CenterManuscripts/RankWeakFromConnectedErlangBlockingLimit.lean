import Mathlib

noncomputable def auxPsi (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k + (3 : ℝ) ^ k) ^ 2 /
    (2 + 2 * ((2 : ℝ) ^ k + (3 : ℝ) ^ k) +
      ((2 : ℝ) ^ k + (3 : ℝ) ^ k) ^ 2)

theorem auxPsiMono : StrictMono auxPsi := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold auxPsi
  set a : ℝ := (2 : ℝ) ^ n + (3 : ℝ) ^ n with ha_def
  set b : ℝ := (2 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1) with hb_def
  have h2p : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have h3p : (0 : ℝ) < (3 : ℝ) ^ n := pow_pos (by norm_num) n
  have ha : 0 < a := by rw [ha_def]; positivity
  have hb_eq : b = 2 * (2 : ℝ) ^ n + 3 * (3 : ℝ) ^ n := by
    rw [hb_def, pow_succ' (2 : ℝ) n, pow_succ' (3 : ℝ) n]
  have hab : a < b := by rw [ha_def, hb_eq]; linarith only [h2p, h3p]
  have hb : 0 < b := lt_trans ha hab
  have hdena : (0 : ℝ) < 2 + 2 * a + a ^ 2 := by positivity
  have hdenb : (0 : ℝ) < 2 + 2 * b + b ^ 2 := by positivity
  rw [div_lt_iff₀ hdena, div_mul_eq_mul_div, lt_div_iff₀ hdenb]
  nlinarith only [mul_pos (sub_pos.mpr hab)
    (show (0 : ℝ) < a + b + a * b by positivity)]

theorem auxRatio {f φ : ℝ → ℝ} {n : ℕ} {c δ k : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hk : 0 < k) (hk3 : k ≤ 3)
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto (fun r : ℝ => f (k * r) / f r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (k ^ n)) := by
  have hφlim : Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds c) := by
    have h := hφ.tendsto
    rw [hφ0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hkr : Filter.Tendsto (fun r : ℝ => k * r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have h := (continuous_id.const_mul k).tendsto (0 : ℝ)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hφklim : Filter.Tendsto (fun r : ℝ => φ (k * r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) := by
    have h := hφ.tendsto.comp hkr
    rwa [hφ0] at h
  have hratio : Filter.Tendsto (fun r : ℝ => k ^ n * (φ (k * r) / φ r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (k ^ n)) := by
    have h := (tendsto_const_nhds (x := k ^ n)).mul (hφklim.div hφlim hc.ne')
    simpa [hc.ne'] using h
  refine Filter.Tendsto.congr' ?_ hratio
  have hev : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), r < δ / 3 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (by linarith only [hδ]))
  have hφpos : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < φ r :=
    hφlim.eventually (Ioi_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin, hev, hφpos] with r hrpos hrδ hφr
  show k ^ n * (φ (k * r) / φ r) = f (k * r) / f r
  have hkrδ : k * r ≤ δ := by
    have h1 : k * r ≤ 3 * r :=
      mul_le_mul_of_nonneg_right hk3 hrpos.le
    linarith only [h1, hrδ, hδ]
  rw [hf (k * r) (mul_nonneg hk.le hrpos.le) hkrδ,
    hf r hrpos.le (by linarith only [hrδ, hδ]), mul_pow]
  have hrpn : r ^ n ≠ 0 := pow_ne_zero n hrpos.ne'
  field_simp [hrpn, hφr.ne'] <;> ring

theorem auxErlang {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto
      (fun r : ℝ => (f (2 * r) + f (3 * r)) ^ 2 /
        (2 * f r ^ 2 + 2 * f r * (f (2 * r) + f (3 * r)) +
          (f (2 * r) + f (3 * r)) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (auxPsi n)) := by
  have h2 : Filter.Tendsto (fun r : ℝ => f (2 * r) / f r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 : ℝ) ^ n)) :=
    auxRatio hc hδ (by norm_num) (by norm_num) hφ hφ0 hf
  have h3 : Filter.Tendsto (fun r : ℝ => f (3 * r) / f r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((3 : ℝ) ^ n)) :=
    auxRatio hc hδ (by norm_num) (by norm_num) hφ hφ0 hf
  have hload : Filter.Tendsto
      (fun r : ℝ => (f (2 * r) + f (3 * r)) / f r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((2 : ℝ) ^ n + (3 : ℝ) ^ n)) := by
    have h := h2.add h3
    refine Filter.Tendsto.congr' ?_ h
    exact Filter.Eventually.of_forall (fun r => by ring)
  have hlim : Filter.Tendsto
      (fun r : ℝ => ((f (2 * r) + f (3 * r)) / f r) ^ 2 /
        (2 + 2 * ((f (2 * r) + f (3 * r)) / f r) +
          ((f (2 * r) + f (3 * r)) / f r) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (auxPsi n)) := by
    unfold auxPsi
    apply Filter.Tendsto.div
    · exact hload.pow 2
    · exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hload)).add
        (hload.pow 2)
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ n + (3 : ℝ) ^ n := by positivity
      positivity
  refine Filter.Tendsto.congr' ?_ hlim
  have hφlim : Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds c) := by
    have h := hφ.tendsto
    rw [hφ0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), r < δ / 3 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (by linarith only [hδ]))
  have hφpos : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < φ r :=
    hφlim.eventually (Ioi_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin, hev, hφpos] with r hrpos hrδ hφr
  have hfr : f r ≠ 0 := by
    rw [hf r hrpos.le (by linarith only [hrδ, hδ])]
    exact mul_ne_zero (pow_ne_zero n hrpos.ne') hφr.ne'
  show ((f (2 * r) + f (3 * r)) / f r) ^ 2 /
      (2 + 2 * ((f (2 * r) + f (3 * r)) / f r) +
        ((f (2 * r) + f (3 * r)) / f r) ^ 2) =
    (f (2 * r) + f (3 * r)) ^ 2 /
      (2 * f r ^ 2 + 2 * f r * (f (2 * r) + f (3 * r)) +
        (f (2 * r) + f (3 * r)) ^ 2)
  have hden1 : (2 : ℝ) + 2 * ((f (2 * r) + f (3 * r)) / f r) +
      ((f (2 * r) + f (3 * r)) / f r) ^ 2 ≠ 0 := by
    have hsq : (0 : ℝ) ≤ (((f (2 * r) + f (3 * r)) / f r) + 1) ^ 2 :=
      sq_nonneg _
    intro hzero
    nlinarith only [hsq, hzero]
  have hden2 : 2 * f r ^ 2 + 2 * f r * (f (2 * r) + f (3 * r)) +
      (f (2 * r) + f (3 * r)) ^ 2 ≠ 0 := by
    have hsq : (0 : ℝ) ≤ (f r + (f (2 * r) + f (3 * r))) ^ 2 :=
      sq_nonneg _
    have hpos : (0 : ℝ) < f r ^ 2 := sq_pos_of_ne_zero hfr
    intro hzero
    nlinarith only [hsq, hpos, hzero]
  field_simp [hfr, hden1, hden2] <;> ring

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedErlangBlockingLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (‖L (1 + ((2 * r : ℝ) : ℂ))‖ + ‖L (1 + ((3 * r : ℝ) : ℂ))‖) ^ 2 / (2 * ‖L (1 + ((r : ℝ) : ℂ))‖ ^ 2 + 2 * ‖L (1 + ((r : ℝ) : ℂ))‖ * (‖L (1 + ((2 * r : ℝ) : ℂ))‖ + ‖L (1 + ((3 * r : ℝ) : ℂ))‖) + (‖L (1 + ((2 * r : ℝ) : ℂ))‖ + ‖L (1 + ((3 * r : ℝ) : ℂ))‖) ^ 2)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (((2 : ℝ) ^ Module.finrank ℤ E.toAffine.Point + (3 : ℝ) ^ Module.finrank ℤ E.toAffine.Point) ^ 2 / (2 + 2 * ((2 : ℝ) ^ Module.finrank ℤ E.toAffine.Point + (3 : ℝ) ^ Module.finrank ℤ E.toAffine.Point) + ((2 : ℝ) ^ Module.finrank ℤ E.toAffine.Point + (3 : ℝ) ^ Module.finrank ℤ E.toAffine.Point) ^ 2))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hIdx, L', hL'mer, hL'agree⟩ := h E
  refine ⟨L', ⟨hL'mer, hL'agree⟩, ?_⟩
  have hsubmer : MeromorphicOn (L - L') U :=
    hLmer.sub (fun x _ => hL'mer x)
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_open : IsOpen {b : ℂ | (3 / 2 : ℝ) < b.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hUopen.mem_nhds hs0U),
      nhdsWithin_le_nhds (hre_open.mem_nhds hs0re)]
      with w hwU hwre
    simp [hLagree w hwU hwre, hL'agree w hwre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ := by
    by_contra hne'
    exact (hsubmer.meromorphicOrderAt_ne_top_of_isPreconnected
      hUconn.isPreconnected h1U hs0U hne') htop_s0
  have heq : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop_1
    filter_upwards [h0] with w hw
    simpa [sub_eq_zero] using hw
  have horder : meromorphicOrderAt L' 1 = meromorphicOrderAt L 1 :=
    meromorphicOrderAt_congr heq.symm
  set n : ℕ := analyticOrderNatAt L 1 with hn
  have horder_ne_top : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 : ∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w = 0 :=
      htop.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw1, hw2⟩ := (h1.and hne).exists
    exact hw2 hw1
  obtain ⟨g, hg_analytic, hg_ne, hfact⟩ :=
    hLanalytic.analyticOrderAt_eq_natCast.mp
      (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  have hc : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, dist w 1 < δ →
      L w = (w - 1) ^ n • g w ∧ AnalyticAt ℂ g w := by
    have h1 : ∀ᶠ w : ℂ in nhds (1 : ℂ), L w = (w - 1) ^ n • g w := hfact
    have h2 : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
      hg_analytic.eventually_analyticAt
    have hall := h1.and h2
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨δ, hδpos, hδ⟩ := hall
    exact ⟨δ, hδpos, hδ⟩
  have hdist_of_mem : ∀ u : ℝ, 0 ≤ u → u ≤ δ / 2 →
      dist (1 + ((u : ℝ) : ℂ)) 1 < δ := by
    intro u hu0 huδ
    have hdist : dist (1 + ((u : ℝ) : ℂ)) 1 = u := by
      rw [dist_eq_norm]
      simp [abs_of_nonneg hu0]
    rw [hdist]
    linarith [hδpos]
  have hφcont : ContinuousAt (fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) 0 := by
    have hpath : ContinuousAt (fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ)) 0 := by
      fun_prop
    have hg1 : ContinuousAt g ((1 : ℂ) + (((0 : ℝ)) : ℂ)) := by
      simpa using hg_analytic.continuousAt
    have hcomp : ContinuousAt (fun u : ℝ => g (1 + ((u : ℝ) : ℂ))) 0 :=
      ContinuousAt.comp (g := g)
        (f := fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ)) (x := (0 : ℝ)) hg1 hpath
    exact hcomp.norm
  have hf_eq : ∀ u : ℝ, 0 ≤ u → u ≤ δ / 2 →
      ‖L (1 + ((u : ℝ) : ℂ))‖ = u ^ n * ‖g (1 + ((u : ℝ) : ℂ))‖ := by
    intro u hu0 huδ
    have hfactu : L (1 + ((u : ℝ) : ℂ)) =
        ((1 + ((u : ℝ) : ℂ)) - 1) ^ n • g (1 + ((u : ℝ) : ℂ)) :=
      (hδ _ (hdist_of_mem u hu0 huδ)).1
    rw [hfactu, norm_smul]
    congr 1
    simp [norm_pow, abs_of_nonneg hu0]
  have hlim := auxErlang (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have hIdx' : Filter.Tendsto
      (fun r : ℝ => (‖L (1 + ((2 * r : ℝ) : ℂ))‖ +
          ‖L (1 + ((3 * r : ℝ) : ℂ))‖) ^ 2 /
        (2 * ‖L (1 + ((r : ℝ) : ℂ))‖ ^ 2 +
          2 * ‖L (1 + ((r : ℝ) : ℂ))‖ *
            (‖L (1 + ((2 * r : ℝ) : ℂ))‖ +
              ‖L (1 + ((3 * r : ℝ) : ℂ))‖) +
          (‖L (1 + ((2 * r : ℝ) : ℂ))‖ +
            ‖L (1 + ((3 * r : ℝ) : ℂ))‖) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (auxPsi R)) := hIdx
  have heqR : auxPsi n = auxPsi R :=
    tendsto_nhds_unique hlim hIdx'
  have hnR : n = R := auxPsiMono.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
