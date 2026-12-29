import Mathlib

open Filter Topology

private noncomputable def mag (n : ℕ) : ℝ := Real.sqrt (1 + (4 : ℝ)^n + 9^n - 2^n - 6^n - 3^n)

private theorem mag_eq (n : ℕ) : mag n = Real.sqrt (1 + ((2:ℝ)^n)^2 + (3^n)^2 - 2^n - 2^n*3^n - 3^n) := by
  unfold mag
  rw [← mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
  norm_num

private theorem strict : StrictMono mag := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [mag_eq,mag_eq,pow_succ (2:ℝ),pow_succ (3:ℝ)]
  have a := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n)
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) n
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_nonneg ((2:ℝ)^n-1),mul_nonneg (sub_nonneg.mpr (a.trans b)) (sub_nonneg.mpr b)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ (3:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (2:ℝ)^n),
      mul_le_mul_of_nonneg_left (a.trans b) (by positivity : 0 ≤ (3:ℝ)^n)]

private theorem scale (x y z : ℝ) (hx : 0 < x) :
    Real.sqrt (1+(y/x)^2+(z/x)^2-y/x-(y/x)*(z/x)-z/x) =
    Real.sqrt (x^2+y^2+z^2-x*y-y*z-z*x)/x := by
  have e : 1+(y/x)^2+(z/x)^2-y/x-(y/x)*(z/x)-z/x =
      (x^2+y^2+z^2-x*y-y*z-z*x)/x^2 := by field_simp
  rw [e,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hx.le]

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
    (ht : Tendsto (fun r : ℝ => Real.sqrt (‖L (1 + ((r : ℝ) : ℂ))‖ ^ 2 + ‖L (1 + ((2 * r : ℝ) : ℂ))‖ ^ 2 + ‖L (1 + ((3 * r : ℝ) : ℂ))‖ ^ 2 - ‖L (1 + ((r : ℝ) : ℂ))‖ * ‖L (1 + ((2 * r : ℝ) : ℂ))‖ - ‖L (1 + ((2 * r : ℝ) : ℂ))‖ * ‖L (1 + ((3 * r : ℝ) : ℂ))‖ - ‖L (1 + ((3 * r : ℝ) : ℂ))‖ * ‖L (1 + ((r : ℝ) : ℂ))‖) / ‖L (1 + ((r : ℝ) : ℂ))‖) (𝓝[>] 0) (𝓝 (mag m))) :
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
  have b := duration_ray L g k hg he 2 (by norm_num)
  have c := duration_ray L g k hg he 3 (by norm_num)
  simp only [one_mul,one_pow] at a
  have pos := norm_pos_iff.mpr hg0
  have f (u : ℝ) (hu : 0 < u) : u * ‖g 1‖ / ‖g 1‖ = u := by field_simp
  have s := b.div a pos.ne'
  have v := c.div a pos.ne'
  rw [f _ (by positivity)] at s v
  have d := ((((((tendsto_const_nhds (x:=(1:ℝ))).add (s.pow 2)).add (v.pow 2)).sub s).sub
      (s.mul v)).sub v).sqrt
  have t : mag m = mag k := by
    apply tendsto_nhds_unique ht
    rw [mag_eq]
    apply d.congr'
    filter_upwards [self_mem_nhdsWithin,a.eventually (lt_mem_nhds pos)] with r hr hp
    change 0 < r at hr
    change 0 < ‖L (1+(r:ℂ))‖ / r^k at hp
    have hz := pos_of_mul_pos_left (show 0 < ‖L (1+(r:ℂ))‖ * (r^k)⁻¹ by rwa [← div_eq_mul_inv]) (by positivity)
    simp only [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero k hr.ne')]
    exact scale _ _ _ hz
  rw [← hk,← strict.injective t]
  simp
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedFourierMagnitudeLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => Real.sqrt (‖L (1 + ((r : ℝ) : ℂ))‖ ^ 2 + ‖L (1 + ((2 * r : ℝ) : ℂ))‖ ^ 2 + ‖L (1 + ((3 * r : ℝ) : ℂ))‖ ^ 2 - ‖L (1 + ((r : ℝ) : ℂ))‖ * ‖L (1 + ((2 * r : ℝ) : ℂ))‖ - ‖L (1 + ((2 * r : ℝ) : ℂ))‖ * ‖L (1 + ((3 * r : ℝ) : ℂ))‖ - ‖L (1 + ((3 * r : ℝ) : ℂ))‖ * ‖L (1 + ((r : ℝ) : ℂ))‖) / ‖L (1 + ((r : ℝ) : ℂ))‖) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.sqrt (1 + (4 : ℝ) ^ Module.finrank ℤ E.toAffine.Point + (9 : ℝ) ^ Module.finrank ℤ E.toAffine.Point - (2 : ℝ) ^ Module.finrank ℤ E.toAffine.Point - (6 : ℝ) ^ Module.finrank ℤ E.toAffine.Point - (3 : ℝ) ^ Module.finrank ℤ E.toAffine.Point))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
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
