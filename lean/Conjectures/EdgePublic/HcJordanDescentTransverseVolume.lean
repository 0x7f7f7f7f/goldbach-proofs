import Mathlib

open Filter Set Topology TensorProduct
namespace DescJordan
set_option maxHeartbeats 1200000 in
lemma separate {F K A:Type} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [CommRing A] [Algebra F A] [Module.Finite F A]
    [IsReduced (TensorProduct F K A)] (pt:A →ₐ[F] K) (a:A) : IsSeparable F (pt a) := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let t : TensorProduct F K A := 1 ⊗ₜ[F] a
  have hm := minpoly.monic (IsIntegral.of_finite F a)
  have eq : minpoly K t = (minpoly F a).map (algebraMap F K) := by
    refine minpoly.eq_of_linearIndependent K t (hm.map _) ?_ (minpoly F a).natDegree ?_ ?_
    · rw [Polynomial.aeval_map_algebraMap]
      let f : A →ₐ[F] TensorProduct F K A := Algebra.TensorProduct.includeRight
      change Polynomial.aeval (f a) (minpoly F a) = 0
      rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
    · rw [Polynomial.degree_map,Polynomial.degree_eq_natDegree hm.ne_zero]
    · simpa only [t,Algebra.TensorProduct.tmul_pow,one_pow] using
        Module.Flat.linearIndependent_one_tmul (S:=K) (linearIndependent_pow (K:=F) a)
  have hs : (minpoly F a).Separable := by
    rw [← Polynomial.separable_map (algebraMap F K),← eq,PerfectField.separable_iff_squarefree]
    exact (minpoly.isRadical K t).squarefree (by rw [eq];exact (hm.map _).ne_zero)
  exact hs.of_dvd (minpoly.dvd F (pt a)
    (by rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]))

set_option maxHeartbeats 1200000 in
lemma part1 : ∀ (F K:Type) [Field F] [Field K] [Algebra F K] (n:ℕ)
  (P:Matrix (Fin n) (Fin n) F) (x:Fin n → F) (s e:Fin n → K),
  let Y:=fun i => algebraMap F K (x i)
  let Q:=(P.map (algebraMap F K)).mulVec
  Y=s+e → Q s=s → Q e=0 →
  s=(fun i => algebraMap F K (P.mulVec x i)) ∧
  ∃ z:Fin n → F,e=fun i => algebraMap F K (z i) := by
  intro F K _ _ _ n P x s e Y Q E hs he
  have h : s=fun i => algebraMap F K (P.mulVec x i) := by
    have eq : Q Y = s := by
      rw [E]
      exact (Matrix.mulVec_add _ _ _).trans (by rw [show (P.map (algebraMap F K)).mulVec s = s from hs,
        show (P.map (algebraMap F K)).mulVec e = 0 from he,add_zero])
    rw [← eq]
    funext i
    exact ((algebraMap F K).map_mulVec _ _ _).symm
  refine ⟨h,x-P.mulVec x,?_⟩
  funext i
  rw [Pi.sub_apply,map_sub]
  change e i = Y i - _
  rw [E,Pi.add_apply,show algebraMap F K (P.mulVec x i) = s i from (congrFun h i).symm]
  abel

set_option maxHeartbeats 1200000 in
lemma part2 : ∀ (F K A:Type) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  [CommRing A] [Algebra F A] [Module.Finite F A]
  [IsReduced (TensorProduct F K A)] (n:ℕ)
  (x:Matrix (Fin n) (Fin n) F) (c:Matrix (Fin n) (Fin n) A)
  (pt:A →ₐ[F] K),
  let R:=Matrix (Fin n) (Fin n) K
  let s:R:=c.map pt
  let J:=fun (t u:R) => IsUnit t ∧ (∃ g:Rˣ,∃ d:Fin n → K,
    t=(g:R)*Matrix.diagonal d*(↑g⁻¹:R)) ∧ Commute t u ∧
    (u-1)^n=0 ∧ x.map (algebraMap F K)=t*u
  ∀ u:R,J s u → (∀ t v,J t v → t=s ∧ v=u) →
  (∀ a:A,IsSeparable F (pt a)) ∧
  (∀ σ:K ≃ₐ[F] K,s.map σ=s) ∧
  ∃ b d:Matrix (Fin n) (Fin n) F,b.map (algebraMap F K)=s ∧
    d.map (algebraMap F K)=u ∧ x=b*d := by
  classical
  intro F K A _ _ _ _ _ _ _ _ n x c pt R s J u hj uniq
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have sep := separate pt
  have fix (σ:K ≃ₐ[F] K) : s.map σ = s := by
    let τ : R ≃ₐ[F] R := σ.mapMatrix
    change τ s = s
    refine (uniq _ (τ u) ?_).1
    obtain ⟨hs,⟨g,d,hg⟩,com,pw,eq⟩ := hj
    refine ⟨hs.map τ,⟨Units.map τ.toMonoidHom g, fun i => σ (d i),?_⟩,
      com.map τ,?_,?_⟩
    · rw [hg,map_mul,map_mul]
      have e : τ (Matrix.diagonal d) = Matrix.diagonal (fun i => σ (d i)) :=
        Matrix.diagonal_map (map_zero σ)
      rw [e]
      rfl
    · simpa using congrArg τ pw
    · rw [← map_mul,← eq]
      ext i j
      exact (σ.commutes (x i j)).symm
  refine ⟨sep,fix,?_⟩
  have ent (i j : Fin n) : ∃ b : F,algebraMap F K b=s i j := by
    have hs : IsSeparable F (s i j) := sep (c i j)
    change s i j ∈ (⊥:Subalgebra F K)
    by_contra hn
    obtain ⟨y,hy,hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hs (IsAlgClosed.splits _)).mp hn
    obtain ⟨σ,hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hc.symm
    exact hy (hσ.symm.trans (congrArg (fun (A:R) => A i j) (fix σ))).symm
  choose b hb using ent
  let B : Matrix (Fin n) (Fin n) F := Matrix.of b
  have e : B.map (algebraMap F K) = s := Matrix.ext hb
  have nd : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have a := (Matrix.isUnit_iff_isUnit_det _).mp hj.1
    apply a.ne_zero
    rw [← e]
    change ((algebraMap F K).mapMatrix B).det = 0
    rw [← RingHom.map_det,h,map_zero]
  have ex : x = B*(B⁻¹*x) := by rw [← mul_assoc,Matrix.mul_nonsing_inv B nd,one_mul]
  refine ⟨B,B⁻¹*x,e,?_,ex⟩
  apply hj.1.mul_left_cancel
  calc
    s*(B⁻¹*x).map (algebraMap F K) = (B*(B⁻¹*x)).map (algebraMap F K) := by rw [← e,← Matrix.map_mul]
    _ = s*u := by rw [← ex];exact hj.2.2.2.2

open MeasureTheory
set_option maxHeartbeats 1200000 in
lemma openBox (F V : Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
    [IsUltrametricDist F] [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    (U:Set V) (hU:U ∈ 𝓝 (0:V)) :
    ∃ K:Set V,IsCompact K ∧ IsOpen K ∧ 0 ∈ K ∧ K ⊆ U := by
  let B := (Module.finBasis F V).equivFunL
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (B.symm.continuous.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (B.symm 0) by simpa))
  exact ⟨_, (isCompact_closedBall _ r).image B.symm.continuous,
    B.symm.isOpenMap _ (IsUltrametricDist.isOpen_closedBall _ hr.ne'),
    ⟨0,Metric.mem_closedBall_self hr.le,map_zero _⟩,image_subset_iff.mpr hs⟩

set_option maxHeartbeats 1200000 in
lemma normstable {F V : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [TopologicalSpace V] {f : V → F} {x : V} (cf:ContinuousAt f x) (h:f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ = ‖f x‖ := by
  have p := norm_pos_iff.mpr h
  filter_upwards [cf.preimage_mem_nhds (Metric.ball_mem_nhds _ p)] with y hy
  change dist (f y) (f x) < ‖f x‖ at hy
  rw [dist_eq_norm] at hy
  have u := IsUltrametricDist.norm_add_le_max (f y-f x) (f x)
  rw [sub_add_cancel,max_eq_right hy.le] at u
  have v := IsUltrametricDist.norm_add_le_max (f x-f y) (f y)
  rw [sub_add_cancel,norm_sub_rev] at v
  exact le_antisymm u ((le_max_iff.mp v).resolve_left (not_le.mpr hy))

set_option maxHeartbeats 1200000 in
lemma part3 : ∀ (F L M G:Type) [NontriviallyNormedField F] [CompleteSpace F]
  [ProperSpace F] [IsUltrametricDist F]
  [NormedAddCommGroup L] [NormedSpace F L] [FiniteDimensional F L]
  [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M] [Group G],
  let E:=L×M
  ∀ (ad:G → E ≃ₜ E) (g:L → G) (y:M → E) (x:E) (co:Fˣ →* G)
    (D:E → F) (d b:M → F) (A:E ≃L[F] E),
  let Φ:=fun w:L×M => ad (g w.1) (y w.2)
  let jac:=fun w => LinearMap.det (fderiv F Φ w).toLinearMap
  (∀ h z,D (ad h z)=D z) → (∀ z,ad 1 z=z) → g 0=1 →
  Filter.Tendsto (fun t:Fˣ => ad (co t) x)
    (Filter.comap (fun t:Fˣ => (t:F)) (nhds 0)) (nhds (y 0)) →
  AnalyticAt F Φ 0 → HasStrictFDerivAt Φ A.toContinuousLinearMap 0 →
  ContinuousAt b 0 → b 0≠0 → (∀ᶠ z in nhds 0,‖D (y z)‖=‖b z‖*‖d z‖) →
  ∀ U:Set M,IsOpen U → 0∈U →
  ∃ (t:Fˣ) (V:Set L) (W:Set M),IsCompact V ∧ IsOpen V ∧ 0∈V ∧
    IsCompact W ∧ IsOpen W ∧ 0∈W ∧ W⊆U ∧
    IsOpen (Φ '' (V×ˢW)) ∧ x∈(ad (co t)) ⁻¹' (Φ '' (V×ˢW)) ∧
    Set.InjOn Φ (V×ˢW) ∧ 0<‖jac 0‖ ∧
    ∀ z∈V,∀ X∈W,‖jac (z,X)‖=‖jac 0‖ ∧
      ‖D (Φ (z,X))‖=‖b 0‖*‖d X‖ := by
  intro F L M G _ _ _ _ _ _ _ _ _ _ _ E ad g y x co D d b A Φ jac dinv aid g0 lim ha hd cb nb hy U ou hu
  letI := FiniteDimensional.completeSpace F L
  letI := FiniteDimensional.completeSpace F M
  let c := hd.toOpenPartialHomeomorph Φ
  have base : (0:E) ∈ c.source := hd.mem_toOpenPartialHomeomorph_source
  have j0 : jac 0 ≠ 0 := by
    unfold jac
    rw [hd.hasFDerivAt.fderiv]
    let b := Module.finBasis F E
    rw [← LinearMap.det_toMatrix b]
    exact (LinearEquiv.isUnit_det A.toLinearEquiv b b).ne_zero
  have cj : ContinuousAt jac 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp ha.fderiv.continuousAt
  have live : {z:E | z ∈ c.source ∧ ‖jac z‖=‖jac 0‖} ∈ 𝓝 (0:E) :=
    inter_mem (c.open_source.mem_nhds base) (normstable cj j0)
  obtain ⟨P,hP,Q,hQ,sub⟩ := mem_nhds_prod_iff.mp live
  obtain ⟨V,cv,ov,v0,sv⟩ := openBox F L P hP
  obtain ⟨W,cw,ow,w0,sw⟩ := openBox F M (Q ∩ U ∩ {z|‖b z‖ = ‖b 0‖} ∩
      {z|‖D (y z)‖=‖b z‖*‖d z‖}) (inter_mem (inter_mem (inter_mem hQ
        (ou.mem_nhds hu)) (normstable cb nb)) hy)
  have incl : V ×ˢ W ⊆ c.source :=
    fun _ h => (sub ⟨sv h.1,(sw h.2).1.1.1⟩).1
  have oi : IsOpen (Φ '' (V ×ˢ W)) := c.isOpen_image_of_subset_source (ov.prod ow) incl
  have init : Φ 0 = y 0 := by change ad (g 0) (y 0) = _;rw [g0,aid]
  have hh := oi.mem_nhds (show y 0 ∈ Φ '' (V ×ˢ W) from ⟨0,⟨v0,w0⟩,init⟩)
  haveI : (Filter.comap (fun t:Fˣ => (t:F)) (𝓝 0)).NeBot := by
    apply Filter.comap_neBot_iff.mpr
    intro s hs
    obtain ⟨r,hr,rs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨u,hu,ur⟩ := NormedField.exists_norm_lt F hr
    exact ⟨Units.mk0 u (norm_pos_iff.mp hu),rs (by change dist u 0 < r; simpa)⟩
  obtain ⟨t,ht⟩ := (lim.eventually (show ∀ᶠ z in 𝓝 (y 0),z ∈ Φ '' (V ×ˢ W) from hh)).exists
  refine ⟨t,V,W,cv,ov,v0,cw,ow,w0,fun _ h => (sw h).1.1.2,oi,ht,c.injOn.mono incl,
    norm_pos_iff.mpr j0,?_⟩
  intro z hz X hX
  refine ⟨(sub (show (z,X) ∈ P ×ˢ Q from ⟨sv hz,(sw hX).1.1.1⟩)).2,?_⟩
  change ‖D (ad (g z) (y X))‖=_
  rw [dinv,(sw hX).2,(sw hX).1.2]

set_option maxHeartbeats 1200000 in
lemma pad {M:Type} [MeasurableSpace M] (η:Measure M) (W:Set M) (d:M → ℝ) (q l b c:ℝ) (a:ℕ)
    (hq:1<q) (hl:0<l) (hb:0<b) (hc:0<c) (ft:η W < ⊤)
    (h:∀ n:ℕ,η (W ∩ {z | |d z| ≤ q^(-(n:ℝ))}) ≤
        ENNReal.ofReal (c*((1+(n:ℝ))^a*q^(-l*n)))) :
    ∃ C : ℝ, 0<C ∧ ∀ n:ℕ,
      η (W ∩ {z | |d z| ≤ q^(-(n:ℝ))/b}) ≤
        ENNReal.ofReal (C*((1+(n:ℝ))^a*q^(-l*n))) := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually (eventually_gt_atTop b⁻¹)).exists
  change b⁻¹ < q^k at hk
  have qp := lt_trans zero_lt_one hq
  let C := c + (η W).toReal
  have pC : 0 < C := add_pos_of_pos_of_nonneg hc ENNReal.toReal_nonneg
  have pc : c ≤ C := le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine ⟨C*q^(l*k),by positivity,?_⟩
  intro n
  rw [show C*q^(l*k)*((1+(n:ℝ))^a*q^(-l*n)) =
       C*((1+(n:ℝ))^a*q^(l*k+ -l*n)) by rw [Real.rpow_add qp];ring]
  by_cases hn : k ≤ n
  · have le : q^(-(n:ℝ))/b ≤ q^(-((n-k:ℕ):ℝ)) := by
      rw [div_eq_mul_inv,Nat.cast_sub hn,show -((n:ℝ)-k) = -(n:ℝ)+k by ring,Real.rpow_add qp,Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left hk.le (by positivity)
    refine (measure_mono (show W ∩ {z | |d z| ≤ q^(-(n:ℝ))/b} ⊆
      W ∩ {z | |d z| ≤ q^(-((n-k:ℕ):ℝ))} from
      fun _ hz => ⟨hz.1,le_trans hz.2 le⟩)).trans ((h _).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Nat.cast_sub hn,show -l*((n:ℝ)-k) = l*k+ -l*n by ring]
    refine mul_le_mul pc (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
      ?_ pC.le
    · linarith [show (k:ℝ) ≤ n from by exact_mod_cast hn]
    · linarith [Nat.cast_nonneg (α:=ℝ) k]
    · apply mul_nonneg _ (by positivity)
      exact pow_nonneg (by linarith [show (k:ℝ) ≤ n from by exact_mod_cast hn]) _
  · have w : 0 ≤ l*k+ -l*n := by nlinarith [show (n:ℝ) < k from by exact_mod_cast Nat.lt_of_not_ge hn]
    refine (measure_mono Set.inter_subset_left).trans ?_
    rw [← ENNReal.ofReal_toReal ft.ne]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (show (η W).toReal ≤ C by unfold C;linarith)
      (le_mul_of_one_le_right pC.le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by simp)) (Real.one_le_rpow hq.le w)))

set_option maxHeartbeats 1200000 in
lemma part4 : ∀ (E L M:Type) [TopologicalSpace E] [MeasurableSpace E]
  [MeasurableSpace L] [MeasurableSpace M]
  (μ:MeasureTheory.Measure E) (ν:MeasureTheory.Measure L)
  (η:MeasureTheory.Measure M) [MeasureTheory.SigmaFinite η]
  (C:Set E) (D θ:E → ℝ) (q l₀:ℝ) (a:ℕ),
  let B:=fun n:ℕ => (1+(n:ℝ))^a*q^(-l₀*n)
  IsCompact C → 1<q → 0<l₀ →
  (∀ x∈C,∃ (V:Set L) (W:Set M) (P:L×M → E) (d:M → ℝ) (b c:ℝ),
    MeasurableSet V ∧ MeasurableSet W ∧ ν V<⊤ ∧ 0<b ∧ 0<c ∧
    x∈P '' (V×ˢW) ∧ IsOpen (P '' (V×ˢW)) ∧
    (∀ z∈V,∀ X∈W,D (P (z,X))=b*d X ∧
      (d X≠0 → |θ (P (z,X))| *Real.sqrt |d X| ≤c)) ∧
    (∀ A:Set (L×M),MeasurableSet A → A⊆V×ˢW →
      μ (P '' A)≤ENNReal.ofReal c*(ν.prod η) A) ∧
    Measurable d ∧ η W<⊤ ∧
    ∀ n:ℕ,η (W∩{z | |d z| ≤q^(-(n:ℝ))})≤ENNReal.ofReal (c*B n)) →
  ∃ A:ℝ,0<A ∧ (∀ x∈C,D x≠0 → |θ x| *Real.sqrt |D x| ≤A) ∧
    ∀ n:ℕ,μ (C∩{x | |D x| ≤q^(-(n:ℝ))})≤ENNReal.ofReal (A*B n) := by
  intro E L M _ _ _ _ μ ν η _ C D θ q l a B ht hq hl loc
  have qp := zero_lt_one.trans hq
  have bn (n:ℕ) : 0 ≤ B n := by unfold B;positivity
  refine ht.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp,by simp⟩
  · intro S T st ih
    obtain ⟨A,p,hi,m⟩ := ih
    exact ⟨A,p,fun x hx => hi _ (st hx),fun n =>
      le_trans (measure_mono (Set.inter_subset_inter st (Subset.refl _))) (m n)⟩
  · intro S T ih jh
    obtain ⟨A,p,hi,m⟩ := ih
    obtain ⟨A',p',hi',m'⟩ := jh
    refine ⟨A+A',by positivity,?_,?_⟩
    · rintro x (h|h) hx
      · exact (hi x h hx).trans (le_add_of_nonneg_right p'.le)
      · exact (hi' x h hx).trans (le_add_of_nonneg_left p.le)
    · intro n
      rw [union_inter_distrib_right,add_mul,ENNReal.ofReal_add (mul_nonneg p.le (bn n))
        (mul_nonneg p'.le (bn n))]
      exact (measure_union_le _ _).trans (add_le_add (m n) (m' n))
  · intro x hx
    obtain ⟨V,W,P,d,b,c,mv,mw,fv,pb,pc,hx,op,dist,jac,md,fw,tail⟩ := loc x hx
    obtain ⟨L₀,pl,bd⟩ := pad η W d q l b c a hq hl pb pc fw tail
    let A := c*Real.sqrt b + c * (ν V).toReal * L₀
    have pa : 0<A := by unfold A;positivity
    refine ⟨P '' (V ×ˢ W),mem_nhdsWithin_of_mem_nhds (op.mem_nhds hx),A,pa,?_,?_⟩
    · rintro _ ⟨⟨z,X⟩,⟨hz,hX⟩,rfl⟩ h
      obtain ⟨e,w⟩ := dist z hz X hX
      have nd : d X ≠ 0 := fun t => h (by rw [e,t,mul_zero])
      rw [e,abs_mul,abs_of_pos pb,Real.sqrt_mul pb.le,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (w nd) (Real.sqrt_nonneg _)).trans (by
        rw [mul_comm];exact le_add_of_nonneg_right (by positivity))
    · intro n
      let Z := W ∩ {z | |d z| ≤ q^(-(n:ℝ))/b}
      have mz : MeasurableSet Z :=
        mw.inter (measurableSet_le md.abs measurable_const)
      have sub : P '' (V ×ˢ W) ∩ {x | |D x| ≤ q^(-(n:ℝ))} ⊆ P '' (V ×ˢ Z) := by
        rintro _ ⟨⟨⟨z,X⟩,⟨hz,hX⟩,rfl⟩,he⟩
        refine ⟨(z,X),⟨hz,hX, (le_div_iff₀ pb).mpr ?_⟩,rfl⟩
        change |D (P (z,X))| ≤ _ at he
        rw [(dist z hz X hX).1,abs_mul,abs_of_pos pb,mul_comm] at he
        exact he
      refine (measure_mono sub).trans ((jac _ (mv.prod mz) (fun _ t => ⟨t.1,t.2.1⟩)).trans ?_)
      rw [Measure.prod_prod]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bd n) (by positivity)) (by positivity)) ?_
      calc
        _ = ENNReal.ofReal (c * (ν V).toReal * L₀ * B n) := by
          unfold B
          rw [mul_assoc (c*_ ) L₀, ENNReal.ofReal_mul (show 0 ≤ c * (ν V).toReal by positivity),ENNReal.ofReal_mul pc.le,
              ENNReal.ofReal_toReal fv.ne, mul_assoc]
        _ ≤ _ := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (bn n))

set_option maxHeartbeats 1200000 in
lemma part5 : ∀ (I:Type) [Fintype I] (F:Type) [Field F] (a:I → F) (u:F),
  (∃ i,a i≠u) → Set.ncard {i | a i=u}<Fintype.card I := by
  intro I _ F _ a u h
  obtain ⟨i,hi⟩ := h
  rw [← Nat.card_eq_fintype_card,← Set.ncard_univ]
  exact Set.ncard_lt_ncard ⟨Set.subset_univ _,fun w => hi (w (Set.mem_univ i))⟩

set_option maxHeartbeats 1200000 in
lemma part6 : ∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
  (ad:E →ₗ[F] Module.End F E) (coeff:Module.End F E → F) (z x:E),
  (∀ y,ad z y=0) → coeff (ad (z+x))=coeff (ad x) := by
  intro F E _ _ _ ad coeff z x h
  have w : ad z = 0 := LinearMap.ext h
  rw [map_add,w,zero_add]

end DescJordan
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcJordanDescentTransverseVolume : (by
  classical
  exact ((∀ (F K:Type) [Field F] [Field K] [Algebra F K] (n:ℕ)
  (P:Matrix (Fin n) (Fin n) F) (x:Fin n → F) (s e:Fin n → K),
  let Y:=fun i => algebraMap F K (x i)
  let Q:=(P.map (algebraMap F K)).mulVec
  Y=s+e → Q s=s → Q e=0 →
  s=(fun i => algebraMap F K (P.mulVec x i)) ∧
  ∃ z:Fin n → F,e=fun i => algebraMap F K (z i)) ∧
 (∀ (F K A:Type) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  [CommRing A] [Algebra F A] [Module.Finite F A]
  [IsReduced (TensorProduct F K A)] (n:ℕ)
  (x:Matrix (Fin n) (Fin n) F) (c:Matrix (Fin n) (Fin n) A)
  (pt:A →ₐ[F] K),
  let R:=Matrix (Fin n) (Fin n) K
  let s:R:=c.map pt
  let J:=fun (t u:R) => IsUnit t ∧ (∃ g:Rˣ,∃ d:Fin n → K,
    t=(g:R)*Matrix.diagonal d*(↑g⁻¹:R)) ∧ Commute t u ∧
    (u-1)^n=0 ∧ x.map (algebraMap F K)=t*u
  ∀ u:R,J s u → (∀ t v,J t v → t=s ∧ v=u) →
  (∀ a:A,IsSeparable F (pt a)) ∧
  (∀ σ:K ≃ₐ[F] K,s.map σ=s) ∧
  ∃ b d:Matrix (Fin n) (Fin n) F,b.map (algebraMap F K)=s ∧
    d.map (algebraMap F K)=u ∧ x=b*d) ∧
 (∀ (F L M G:Type) [NontriviallyNormedField F] [CompleteSpace F]
  [ProperSpace F] [IsUltrametricDist F]
  [NormedAddCommGroup L] [NormedSpace F L] [FiniteDimensional F L]
  [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M] [Group G],
  let E:=L×M
  ∀ (ad:G → E ≃ₜ E) (g:L → G) (y:M → E) (x:E) (co:Fˣ →* G)
    (D:E → F) (d b:M → F) (A:E ≃L[F] E),
  let Φ:=fun w:L×M => ad (g w.1) (y w.2)
  let jac:=fun w => LinearMap.det (fderiv F Φ w).toLinearMap
  (∀ h z,D (ad h z)=D z) → (∀ z,ad 1 z=z) → g 0=1 →
  Filter.Tendsto (fun t:Fˣ => ad (co t) x)
    (Filter.comap (fun t:Fˣ => (t:F)) (nhds 0)) (nhds (y 0)) →
  AnalyticAt F Φ 0 → HasStrictFDerivAt Φ A.toContinuousLinearMap 0 →
  ContinuousAt b 0 → b 0≠0 → (∀ᶠ z in nhds 0,‖D (y z)‖=‖b z‖*‖d z‖) →
  ∀ U:Set M,IsOpen U → 0∈U →
  ∃ (t:Fˣ) (V:Set L) (W:Set M),IsCompact V ∧ IsOpen V ∧ 0∈V ∧
    IsCompact W ∧ IsOpen W ∧ 0∈W ∧ W⊆U ∧
    IsOpen (Φ '' (V×ˢW)) ∧ x∈(ad (co t)) ⁻¹' (Φ '' (V×ˢW)) ∧
    Set.InjOn Φ (V×ˢW) ∧ 0<‖jac 0‖ ∧
    ∀ z∈V,∀ X∈W,‖jac (z,X)‖=‖jac 0‖ ∧
      ‖D (Φ (z,X))‖=‖b 0‖*‖d X‖) ∧
 (∀ (E L M:Type) [TopologicalSpace E] [MeasurableSpace E]
  [MeasurableSpace L] [MeasurableSpace M]
  (μ:MeasureTheory.Measure E) (ν:MeasureTheory.Measure L)
  (η:MeasureTheory.Measure M) [MeasureTheory.SigmaFinite η]
  (C:Set E) (D θ:E → ℝ) (q l₀:ℝ) (a:ℕ),
  let B:=fun n:ℕ => (1+(n:ℝ))^a*q^(-l₀*n)
  IsCompact C → 1<q → 0<l₀ →
  (∀ x∈C,∃ (V:Set L) (W:Set M) (P:L×M → E) (d:M → ℝ) (b c:ℝ),
    MeasurableSet V ∧ MeasurableSet W ∧ ν V<⊤ ∧ 0<b ∧ 0<c ∧
    x∈P '' (V×ˢW) ∧ IsOpen (P '' (V×ˢW)) ∧
    (∀ z∈V,∀ X∈W,D (P (z,X))=b*d X ∧
      (d X≠0 → |θ (P (z,X))| *Real.sqrt |d X| ≤c)) ∧
    (∀ A:Set (L×M),MeasurableSet A → A⊆V×ˢW →
      μ (P '' A)≤ENNReal.ofReal c*(ν.prod η) A) ∧
    Measurable d ∧ η W<⊤ ∧
    ∀ n:ℕ,η (W∩{z | |d z| ≤q^(-(n:ℝ))})≤ENNReal.ofReal (c*B n)) →
  ∃ A:ℝ,0<A ∧ (∀ x∈C,D x≠0 → |θ x| *Real.sqrt |D x| ≤A) ∧
    ∀ n:ℕ,μ (C∩{x | |D x| ≤q^(-(n:ℝ))})≤ENNReal.ofReal (A*B n)) ∧
 (∀ (I:Type) [Fintype I] (F:Type) [Field F] (a:I → F) (u:F),
  (∃ i,a i≠u) → Set.ncard {i | a i=u}<Fintype.card I) ∧
 ∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
  (ad:E →ₗ[F] Module.End F E) (coeff:Module.End F E → F) (z x:E),
  (∀ y,ad z y=0) → coeff (ad (z+x))=coeff (ad x))) := by
  exact ⟨DescJordan.part1,DescJordan.part2,DescJordan.part3,DescJordan.part4,DescJordan.part5,DescJordan.part6⟩
