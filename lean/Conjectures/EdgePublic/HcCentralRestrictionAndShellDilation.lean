import Mathlib

theorem Conjectures.EdgePublic.HcCentralRestrictionAndShellDilation : (by
  classical
  exact ((∀ (Z X G:Type) [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
      [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [Group G] (g:G → X → X)
      (T:Submodule ℂ (LocallyConstant (Z×X) ℂ))
      (V:Submodule ℂ (LocallyConstant X ℂ)) (N:Set X)
      (p:T →ₗ[ℂ] V) (r:T →ₗ[ℂ] V) (ft:T ≃ₗ[ℂ] T) (fx:V ≃ₗ[ℂ] V)
      (μ:MeasureTheory.Measure Z) [μ.IsAddHaarMeasure]
      (c:ℂ) (D:V →ₗ[ℂ] ℂ) (W:T →ₗ[ℂ] ℂ),
      (∀ f x, (p f).val x=∫ z, f.val (z,x) ∂μ) →
      (∀ f x, (r f).val x=f.val (0,x)) →
      (∀ f, r (ft f)=c • fx (p f)) →
      (∀ f, W f=D (r f)) →
      (∀ f:V, (∀ x∈N, f.val x=0) → D f=0) →
      (∀ h (a b:V), (∀ x, b.val x=a.val (g h x)) → D b=D a) →
      (∀ f, W (ft f)=c*D (fx (p f))) ∧
      (∀ z (a b:T), (∀ y x, b.val (y,x)=a.val (y+z,x)) → W (ft b)=W (ft a)) ∧
      (∀ f:T, (∀ x∈N, f.val (0,x)=0) → W f=0) ∧
      ∀ h (a b:T), (∀ y x, b.val (y,x)=a.val (y,g h x)) → W b=W a) ∧
    ∀ (F X:Type) [NontriviallyNormedField F] [NormedAddCommGroup X] [NormedSpace F X]
      [MeasurableSpace X] [BorelSpace X] (π:F) (q:ℝ) (r N b k:ℕ)
      (j:Fin k → ℕ) (θ:Fin k → X → ℂ) (D:X → F)
      (A U:Set X) (μ:MeasureTheory.Measure X)
      (T:Submodule ℂ (LocallyConstant X ℂ)) (δ:ℕ → T →ₗ[ℂ] T),
      let s:=fun (u:ℕ) (x:X) => π^u • x
      let P:=fun u x => ∏ i, θ i (s u x)
      let shell:=fun (l:ℤ) => A ∩ {x | ‖D x‖=q^(-(l:ℝ))}
      let d:=r+2*N
      1<q → π≠0 → ‖π‖=q⁻¹ → 0<b → 0<N →
      IsOpen U → (0:X)∈U → (∀ f:T, HasCompactSupport (f.val:X → ℂ)) →
      (∀ u f x, (δ u f).val x=f.val (s u x)) →
      (∀ u x, D (s u x)=π^(2*N*u)*D x) →
      (∀ i x, D x≠0 → θ i (s b x)=(↑(q^(b*j i)):ℂ)*θ i x) →
      (∀ e l (f:T), MeasureTheory.IntegrableOn (fun x => f.val x*P e x) (shell l) μ) →
      (∀ u (S:Set X) (a:X → ℂ), (∫ x in s u '' S, a x ∂μ)=
        (↑(q^(-((d*u:ℕ):ℝ))):ℂ)*(∫ x in S, a (s u x) ∂μ)) →
      (∀ f:T, ∃ w:ℕ, s (b*w) '' tsupport (f.val:X → ℂ)⊆U) ∧
      ∃ Z:ℤ → ℕ → T →ₗ[ℂ] ℂ, (∀ l e f, Z l e f=∫ x in shell l, f.val x*P e x ∂μ) ∧
        ∀ (u:ℕ) (n:ℤ) (f:T),
          let v:=u/b
          let e:=u % b
          u=b*v+e ∧ e<b ∧
          (∫ x in (s u '' A) ∩ {x | ‖D x‖=q^(-(n:ℝ))}, f.val x*P 0 x ∂μ)=
            (↑(q^(-((d*u:ℕ):ℝ)+((b*v*(∑ i,j i):ℕ):ℝ))):ℂ)*
            Z (n-↑(2*N*u)) e (δ u f))) := by
  classical
  constructor
  · intro Z X G _ _ _ _ _ _ _ g T V N p r ft fx μ _ c D W hp hr hft hw hD hinv
    have he (f : T) : W (ft f) = c * D (fx (p f)) := by
      rw [hw, hft, map_smul, smul_eq_mul]
    refine ⟨he, ?_, ?_, ?_⟩
    · intro z a b hab
      have h : p b = p a := by
        apply Subtype.ext
        ext x
        simp only [hp, hab]
        exact MeasureTheory.integral_add_right_eq_self (μ := μ) (fun y => a.val (y,x)) z
      rw [he, he, h]
    · intro f hf
      rw [hw]
      exact hD _ fun x hx => (hr _ _).trans (hf x hx)
    · intro h a b hab
      rw [hw, hw]
      exact hinv h _ _ fun x => by rw [hr, hr, hab]
  intro F X _ _ _ _ _ π q r N b k j θ D A U μ T δ s P shell d
  intro hq hπ hn hb hN hU h0 hcomp hδ hD hθ hi hchange
  have hq0 : 0 < q := one_pos.trans hq
  constructor
  · intro f
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.1 (hcomp f).isBounded
    obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.1 hU 0 h0
    have hlt : ‖π‖ ^ b < 1 :=
      pow_lt_one₀ (norm_nonneg _) (by rw [hn]; exact inv_lt_one_of_one_lt₀ hq) hb.ne'
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (norm_nonneg π) b) hlt).mul_const C
    rw [zero_mul] at ht
    obtain ⟨w,hw⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨w, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply hu
    rw [Metric.mem_ball, dist_zero_right]
    change ‖π ^ (b*w) • x‖ < ε
    rw [norm_smul, norm_pow, pow_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) (by positivity)) hw
  let Z : ℤ → ℕ → T →ₗ[ℂ] ℂ := fun l e =>
    { toFun := fun f => ∫ x in shell l, f.val x * P e x ∂μ
      map_add' := by
        intro f g
        change (∫ x in shell l, (f.val x + g.val x) * P e x ∂μ) = _
        simp only [add_mul]
        exact MeasureTheory.integral_add (hi e l f) (hi e l g)
      map_smul' := by
        intro c f
        change (∫ x in shell l, (c * f.val x) * P e x ∂μ) =
          c * (∫ x in shell l, f.val x * P e x ∂μ)
        simp only [mul_assoc]
        exact MeasureTheory.integral_const_mul c _ }
  refine ⟨Z, fun _ _ _ => rfl, ?_⟩
  intro u n f v e
  have hdiv : u = b*v+e := (Nat.div_add_mod u b).symm
  refine ⟨hdiv, Nat.mod_lt _ hb, ?_⟩
  let l := n - (↑(2*N*u) : ℤ)
  have hiff (x : X) : ‖D (s u x)‖ = q^(-(n:ℝ)) ↔ ‖D x‖ = q^(-(l:ℝ)) := by
    have hq' : 0 < (q⁻¹)^(2*N*u) := by positivity
    have hpow : q^(-(n:ℝ)) = (q⁻¹)^(2*N*u) * q^(-(l:ℝ)) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le,
        ← Real.rpow_add hq0]
      congr 1
      simp only [l, Int.cast_sub, Int.cast_natCast]
      ring
    rw [hD, norm_mul, norm_pow, hn, hpow, mul_right_inj' hq'.ne']
  have hs : (s u '' A) ∩ {x | ‖D x‖=q^(-(n:ℝ))} = s u '' shell l := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x, ⟨hx,(hiff x).mp hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(hiff x).mpr hy⟩
  have hP (x : X) (hx : x ∈ shell l) :
      P u x = ((q^(b*v*(∑ i, j i)) : ℝ) : ℂ) * P e x := by
    have hd : D x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_eq (Real.rpow_pos_of_pos hq0 (-(l:ℝ))) hx.2.symm)
    have hiter (i : Fin k) (w : ℕ) :
        θ i (s (b*w+e) x) = (q:ℂ)^(b*w*j i) * θ i (s e x) := by
      induction w with
      | zero => simp
      | succ w ih =>
        have hstep : s (b*(w+1)+e) x = s b (s (b*w+e) x) := by
          change π^(b*(w+1)+e) • x = π^b • π^(b*w+e) • x
          rw [← mul_smul, ← pow_add]
          ring_nf
        have hne : D (s (b*w+e) x) ≠ 0 := by
          rw [hD]
          exact mul_ne_zero (pow_ne_zero _ hπ) hd
        rw [hstep, hθ _ _ hne, ih, Complex.ofReal_pow, ← mul_assoc, ← pow_add]
        ring_nf
    rw [hdiv]
    change (∏ i, θ i (s (b*v+e) x)) = _
    simp_rw [hiter]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum, Complex.ofReal_pow]
  let c : ℂ := ((q^(b*v*(∑ i, j i)) : ℝ) : ℂ)
  rw [hs, hchange, Real.rpow_add hq0, Real.rpow_natCast, Complex.ofReal_mul,
    mul_assoc]
  congr 1
  change (∫ x in shell l, f.val (s u x) * P 0 (s u x) ∂μ) =
    c * ∫ x in shell l, (δ u f).val x * P e x ∂μ
  have hzero (x : X) : P 0 (s u x) = P u x := by simp [P, s]
  simp_rw [hzero, ← hδ]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  have hleft := (hi u l (δ u f)).aestronglyMeasurable
  have hright := (hi e l (δ u f)).aestronglyMeasurable.const_mul c
  apply (MeasureTheory.ae_restrict_iff₀ (hleft.nullMeasurableSet_eq_fun hright)).2
  exact Filter.Eventually.of_forall fun x hx => by
    change (δ u f).val x * P u x = c * ((δ u f).val x * P e x)
    rw [hP x hx]
    unfold c
    ring
