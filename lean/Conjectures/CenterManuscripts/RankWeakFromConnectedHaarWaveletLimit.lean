import Mathlib

open Filter Topology MeasureTheory

private noncomputable def haar (n : ℕ) : ℝ := (2-2^(n+1))/((n:ℝ)+1)

private theorem haar_strict : StrictAnti haar := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold haar
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity),pow_succ (2:ℝ) (n+1)]
  nlinarith [show 0 ≤ (n:ℝ)*2^(n+1) by positivity]

private theorem mass_deriv {f : ℝ → ℝ} (h : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt f x) :
    ∀ᶠ r in 𝓝 (0:ℝ), IntervalIntegrable f volume 0 r ∧
      HasDerivAt (fun t => ∫ x in (0:ℝ)..t, f x) (f r) r := by
  obtain ⟨l,u,ho,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have a : ContinuousOn f (Set.Ioo l u) := fun x hx => (hh hx : ContinuousAt f x).continuousWithinAt
  filter_upwards [isOpen_Ioo.mem_nhds ho] with r hr
  have i : IntervalIntegrable f volume 0 r :=
    (a.mono ((Set.ordConnected_Ioo).uIcc_subset ho hr)).intervalIntegrable
  exact ⟨i,intervalIntegral.integral_hasDerivAt_right i
    (a.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hh hr)⟩

private theorem mass_limit {f : ℝ → ℝ} {c : ℝ} {n : ℕ}
    (h : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt f x)
    (v : Tendsto (fun r => f r / r^n) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r => (∫ x in (0:ℝ)..r, f x) / r^(n+1)) (𝓝[>] 0) (𝓝 (c/((n:ℝ)+1))) := by
  have d := mass_deriv h
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=f) (g':=fun r => ((n:ℝ)+1)*r^n)
  · exact (d.filter_mono nhdsWithin_le_nhds).mono fun _ a => a.2
  · exact Eventually.of_forall fun r => by simpa using hasDerivAt_pow (n+1) r
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    positivity
  · simpa using d.self_of_nhds.2.continuousAt.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  · simpa using (show Continuous (fun x : ℝ => x^(n+1)) by fun_prop).continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0) |>.tendsto
  apply (v.div_const ((n:ℝ)+1)).congr'
  filter_upwards with r
  simp only [div_eq_mul_inv, mul_inv_rev];ring

private theorem duration_ray (L g : ℂ → ℂ) (n : ℕ) (hg : AnalyticAt ℂ g 1)
    (he : ∀ᶠ z in 𝓝[≠] (1:ℂ), L z = (z-1)^n*g z) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun r : ℝ => ‖L (1 + ((a*r:ℝ):ℂ))‖ / r^n) (𝓝[>] 0) (𝓝 (a^n*‖g 1‖)) := by
  have h : Tendsto (fun r : ℝ => 1 + ((a*r:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (1:ℂ)) := by
    simpa using (show Continuous (fun r : ℝ => 1 + ((a*r:ℝ):ℂ)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have l := (hg.continuousAt.tendsto.comp h).norm.const_mul (a^n)
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,h.eventually (eventually_nhdsWithin_iff.mp he)] with r hr k
  change 0 < r at hr
  have nz : ((a*r:ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos ha hr).ne'
  rw [k (show 1 + ((a*r:ℝ):ℂ) ≠ 1 by simpa using nz),add_sub_cancel_left,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos ha hr),mul_pow]
  simp only [Function.comp_apply]
  field_simp

private theorem order_res (L : ℂ → ℂ) (m : ℕ) (ha : AnalyticAt ℂ L 1)
    (hn : ∀ᶠ z in 𝓝[≠] (1:ℂ), L z ≠ 0)
    (ht : Tendsto (fun r : ℝ => ((∫ u in (0 : ℝ)..r, ‖L (1 + ((u : ℝ) : ℂ))‖) - ∫ u in r..2 * r, ‖L (1 + ((u : ℝ) : ℂ))‖) / (r * ‖L (1 + ((r : ℝ) : ℂ))‖)) (𝓝[>] 0) (𝓝 (haar m))) :
    meromorphicOrderAt L 1 = m := by
  have h := ha.meromorphicAt
  have hf := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h).mpr hn
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hf
  have hk' : (0:ℤ) ≤ k := by
    have z := ha.meromorphicOrderAt_nonneg
    rw [← hk] at z
    exact_mod_cast z
  lift k to ℕ using hk'
  obtain ⟨g,hg,hg0,he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hk.symm
  simp only [zpow_natCast,smul_eq_mul] at he
  have a := duration_ray L g k hg he 1 (by norm_num)
  simp only [one_mul,one_pow] at a
  let f := fun u : ℝ => ‖L (1 + ((u:ℝ):ℂ))‖
  let J := fun r : ℝ => ∫ x in (0:ℝ)..r, f x
  have hf : ∀ᶠ x in 𝓝 0, ContinuousAt f x := by
    have j : Tendsto (fun x : ℝ => 1+(x:ℂ)) (𝓝 0) (𝓝 1) := by
      simpa using (show Continuous (fun x : ℝ => 1+(x:ℂ)) by fun_prop).tendsto 0
    filter_upwards [j.eventually ha.eventually_continuousAt] with x h
    exact (h.comp (f:=fun x : ℝ => 1+(x:ℂ)) (show ContinuousAt (fun x : ℝ => 1+(x:ℂ)) x by fun_prop)).norm
  have z := mass_limit hf a
  have t : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((show Continuous (fun r : ℝ => 2*r) by fun_prop).continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto),?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    change 0 < (2:ℝ)*r
    positivity
  have v := ((z.const_mul 2).sub ((z.comp t).const_mul (2^(k+1)))).div a (norm_ne_zero_iff.mpr hg0)
  have e : haar m = haar k := by
    apply tendsto_nhds_unique ht
    have eq : (2*(‖g 1‖/((k:ℝ)+1)) - 2^(k+1)*(‖g 1‖/((k:ℝ)+1)))/‖g 1‖ = haar k := by
      have nz := norm_ne_zero_iff.mpr hg0
      unfold haar;field_simp
    rw [eq] at v
    apply v.congr'
    have h := (mass_deriv hf).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    filter_upwards [h,t.eventually h,self_mem_nhdsWithin] with r u w hr
    change 0 < r at hr
    have eq := intervalIntegral.integral_interval_sub_left w.1 u.1
    change (2*(J r/r^(k+1))-2^(k+1)*(J (2*r)/(2*r)^(k+1)))/(f r/r^k) = (J r - ∫ u in r..2*r, f u)/(r*f r)
    change J (2*r) - J r = _ at eq
    rw [← eq,mul_pow]
    field_simp
    ring
  rw [← hk,← haar_strict.injective e]
  simp
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedHaarWaveletLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => ((∫ u in (0 : ℝ)..r, ‖L (1 + ((u : ℝ) : ℂ))‖) - ∫ u in r..2 * r, ‖L (1 + ((u : ℝ) : ℂ))‖) / (r * ‖L (1 + ((r : ℝ) : ℂ))‖)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 - (2 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point + 1)) / ((Module.finrank ℤ E.toAffine.Point : ℝ) + 1))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro hlocal E i
  obtain ⟨L,U,ho,hu,h1,⟨z,hz,hr⟩,hl,he,hn,ha,ht,F,hF,hFe⟩ := hlocal E
  refine ⟨F,⟨hF,hFe⟩,?_⟩
  have hd : MeromorphicOn (F - L) U := fun s hs => (hF s).sub (hl s hs)
  have htop : meromorphicOrderAt (F-L) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz),
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_const (y := (3 / 2 : ℝ))) Complex.continuous_re).mem_nhds hr)]
      with s hs hr'
    exact sub_eq_zero.mpr ((hFe s hr').trans (he s hs hr').symm)
  have htop1 : meromorphicOrderAt (F-L) 1 = ⊤ := by
    by_contra hne
    exact ((hd.exists_meromorphicOrderAt_ne_top_iff_forall hu).mp ⟨⟨1,h1⟩,hne⟩ ⟨z,hz⟩) htop
  have eq : F =ᶠ[𝓝[≠] (1:ℂ)] L := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop1] with s hs
    exact sub_eq_zero.mp hs
  rw [meromorphicOrderAt_congr eq]
  exact order_res L _ ha hn ht
