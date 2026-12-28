import Mathlib

section
open Filter in
open scoped Classical in
private theorem hcc19p0 : ((∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [ProperSpace F]
      (r:ℕ) (π:F) (q:ℝ) (L:Fin r → E →L[F] F)
      (a:Fin r → E → F) (c:ℝ),
      1<q → ‖π‖=q⁻¹ → (∀ i,L i≠0) →
      (∀ i x, ‖x‖≤1 → ‖a i x-L i x‖≤c*‖x‖^2) →
      ∃ (V:Set E) (J:ℕ) (b:Fin r → ℝ), V.Nonempty ∧ IsOpen V ∧ IsCompact V ∧
        (∀ i, 0<b i) ∧ ∀ j≥J, ∀ x∈V, ∀ i, ‖a i (π^j • x)‖=q^(-(j:ℝ))*b i)) := by
  classical
  intro F E _ _ _ _ _ _ r π q L a c hq hπ hL ha
  have hex (i : Fin r) : ∃ x, (L i).toLinearMap x ≠ 0 := by
    by_contra! hz
    exact hL i (by ext x;exact hz x)
  obtain ⟨X,hX⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => (L i).toLinearMap) hex
  let b := fun i => ‖L i X‖
  let R := ‖X‖ + 1
  have hb (i : Fin r) : 0 < b i := norm_pos_iff.mpr (hX i)
  have hR : 0 < R := by unfold R; positivity
  have huv (x y : F) (he : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
    have h : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by
      rw [← sub_eq_add_neg,norm_neg]
      exact he.trans_le (le_max_right _ _)
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max h
  let U := {x : E | ‖x‖ < R ∧ ∀ i, ‖L i x - L i X‖ < b i}
  have hU : IsOpen U := by
    change IsOpen ({x : E | ‖x‖ < R} ∩ {x | ∀ i, ‖L i x - L i X‖ < b i})
    rw [Set.ofPred_forall]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
  have hx : X ∈ U := ⟨by unfold R;linarith,fun i => by simpa using hb i⟩
  let e := (Module.finBasis F E).equivFun.toContinuousLinearEquiv.toHomeomorph
  have hn := (hU.preimage e.symm.continuous).mem_nhds
    (show e X ∈ e.symm ⁻¹' U by simpa using hx)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let V := e ⁻¹' Metric.closedBall (e X) ρ
  have ho : IsOpen V := (IsUltrametricDist.isOpen_closedBall (e X) hρ.ne').preimage e.continuous
  have hk : IsCompact V := e.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hs : V ⊆ U := by
    intro y hy
    have h : e.symm (e y) ∈ U := hsub hy
    rwa [e.symm_apply_apply] at h
  have hpi : 0 < ‖π‖ := by rw [hπ];exact inv_pos.mpr (by linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hpi.le
    (show ‖π‖ < 1 by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq)
  have hev : ∀ᶠ j : ℕ in atTop, ‖π‖^j*R < 1 ∧ ∀ i, ‖π‖^j*(|c| * R^2) < b i := by
    refine ((ht.mul_const R).eventually (gt_mem_nhds (by simp : 0*R < 1))).and ?_
    exact eventually_all.mpr fun i => (ht.mul_const _).eventually
      (gt_mem_nhds (show 0*(|c| * R^2) < b i by simpa using hb i))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hev
  refine ⟨V,J,b,⟨X,Metric.mem_closedBall_self hρ.le⟩,ho,hk,hb,?_⟩
  intro j hj x hx i
  have hnorm : ‖π^j • x‖ ≤ ‖π‖^j*R := by
    rw [norm_smul,norm_pow]
    exact mul_le_mul_of_nonneg_left (hs hx).1.le (by positivity)
  have he : ‖L i (π^j • x)‖ = ‖π‖^j*b i := by
    rw [map_smul,norm_smul,norm_pow,huv _ _ ((hs hx).2 i)]
  have hq' : 0 < q := by linarith
  rw [Real.rpow_neg hq'.le,Real.rpow_natCast,← inv_pow,← hπ,← he]
  apply huv
  rw [he]
  refine (ha i _ (hnorm.trans (hJ j hj).1.le)).trans_lt ?_
  calc
    _ ≤ |c| * (‖π‖^j*R)^2 := mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (abs_nonneg _)
    _ = ‖π‖^j*(‖π‖^j*(|c| * R^2)) := by ring
    _ < _ := mul_lt_mul_of_pos_left ((hJ j hj).2 i) (pow_pos hpi j)
end

section
open scoped Classical in
private theorem hcc19p1 : ((∀ (a:ℕ) (N r:Fin a → ℕ) (h:ℝ) (L j:ℕ),
      0<a → 0<h → 0<L →
      (∀ i, 0<r i ∧ 0<N i ∧ N i∣L ∧ (N i:ℝ)=h*r i) →
      let depths:=fun (b:Fin a → ℕ) i => j+(L/N i)*b i
      Function.Injective depths ∧ ∃ c:ℝ,0<c ∧ ∀ k:ℕ,
        let n:ℕ:=(∑ i,N i*j)+L*k
        let S:={b:Fin a → ℕ | (∑ i,b i)=k}
        S.Finite ∧ c*(1+(k:ℝ))^(a-1)≤S.ncard ∧
        ∀ b∈S, (∑ i,N i*depths b i)=n ∧
          (∑ i,(r i:ℝ)*depths b i)+(n:ℝ)/2=(1/2+1/h)*(n:ℝ))) := by
  classical
  intro a N r h L j ha hh hL hN depths
  have hc (i : Fin a) : N i * (L / N i) = L := Nat.mul_div_cancel' (hN i).2.2.1
  constructor
  · intro b c he
    ext i
    have hpos : 0 < L / N i := Nat.div_pos (Nat.le_of_dvd hL (hN i).2.2.1) (hN i).2.1
    exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel (congrFun he i))
  cases a with
  | zero => omega
  | succ a =>
    refine ⟨((a:ℝ)+1)⁻¹ ^ a,by positivity,?_⟩
    intro k n S
    let m := k / (a+1)
    have hS : S.Finite := by
      apply (Set.finite_Iic (fun _ : Fin (a+1) => k)).subset
      intro b hb i
      exact (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (le_of_eq hb)
    refine ⟨hS,?_,?_⟩
    · let G : (Fin a → Fin (m+1)) → Fin (a+1) → ℕ := fun b =>
        Fin.cons (k-∑ i, (b i).val) (fun i : Fin a => (b i).val)
      have hg (b : Fin a → Fin (m+1)) : G b ∈ S := by
        have hs : ∑ i, (b i).val ≤ k := by
          have h1 : ∑ i, (b i).val ≤ ∑ _i : Fin a, m :=
            Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (b i).isLt)
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h1
          exact h1.trans ((Nat.mul_le_mul_right m (Nat.le_succ a)).trans (Nat.mul_div_le _ _))
        change ∑ i, G b i = k
        rw [Fin.sum_univ_succ]
        simp [G,Nat.sub_add_cancel hs]
      have hi : Function.Injective G := by
        intro b c he
        ext i
        simpa [G] using congrFun he i.succ
      have hs := Set.ncard_le_ncard_of_injOn G (s := Set.univ)
        (fun b _ => hg b) hi.injOn hS
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hs
      have h1 : k < (m+1)*(a+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos a)).mp (Nat.lt_succ_self m)
      have h2 : (1:ℝ)+k ≤ ((m:ℝ)+1)*(a+1) := by
        rw [add_comm]
        exact_mod_cast (show k+1 ≤ (m+1)*(a+1) from h1)
      rw [Nat.succ_sub_one,← mul_pow]
      have h3 := (inv_mul_le_iff₀ (by positivity : 0 < (a:ℝ)+1)).mpr
        (show (1:ℝ)+k ≤ (a+1)*(m+1) by rwa [mul_comm])
      exact (pow_le_pow_left₀ (by positivity) h3 a).trans (by exact_mod_cast hs)
    intro b hb
    have he : ∑ i, N i * depths b i = n := by
      simp only [depths,mul_add,← mul_assoc,hc,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [show ∑ i, b i = k from hb]
    refine ⟨he,?_⟩
    have he' : (∑ i, (N i:ℝ) * depths b i) = (n:ℝ) := by exact_mod_cast he
    simp_rw [fun i => (hN i).2.2.2,mul_assoc,← Finset.mul_sum] at he'
    field_simp
    linarith
end

section
open scoped Classical in
private theorem hcc19p2 : ((∀ (F:Type) [NontriviallyNormedField F] [MeasurableSpace F] (d:ℕ) (π:F) (q:ℝ)
      (depth:Fin d → ℕ) (V:Set (Fin d → F)) (μ:MeasureTheory.Measure (Fin d → F)),
      1<q → ‖π‖=q⁻¹ → MeasurableSet V →
      (∀ A:Matrix (Fin d) (Fin d) F, A.det≠0 →
        μ (A.mulVec '' V)=ENNReal.ofReal ‖A.det‖*μ V) →
      let f:=fun z:Fin d → F => fun i => π^(depth i)*z i
      μ (f '' V)=ENNReal.ofReal (q^(-((∑ i,depth i:ℕ):ℝ)))*μ V)) := by
  classical
  intro F _ _ d π q depth V μ hq hπ _ hμ f
  have hq0 := zero_lt_one.trans hq
  have hp : π ≠ 0 := norm_pos_iff.mp (hπ.symm ▸ inv_pos.mpr hq0)
  let A := Matrix.diagonal (fun i => π^(depth i))
  have hm : f = A.mulVec := by
    funext z i
    simp [A,f,Matrix.mulVec_diagonal]
  have he : A.det = π^(∑ i,depth i) := by
    rw [show A = Matrix.diagonal (fun i => π^(depth i)) from rfl,Matrix.det_diagonal]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hm,hμ A (by rw [he]; exact pow_ne_zero _ hp),he,norm_pow,hπ,
    Real.rpow_neg hq0.le,Real.rpow_natCast,inv_pow]
end

section
open scoped Classical in
private theorem hcc19p3 : ((∀ (G X H:Type) [Group G] [MulAction G X] (T N:Subgroup G) (b:X)
      (sec:H → G) (m:ℕ),
      let P:=H × T × N
      let φ:=fun z:P => sec z.1*z.2.1.val*z.2.2.val*(sec z.1)⁻¹
      let flag:=fun z:P => sec z.1 • b
      T⊓N=⊥ → (∀ t∈T,t • b=b) → (∀ n∈N,n • b=b) →
      Function.Injective (fun h => sec h • b) →
      (∀ z,φ z • flag z=flag z) ∧
      (∀ z w, φ z=φ w → flag z=flag w → z=w) ∧
      ∀ x:G, (∃ e:{y:X // x • y=y} → Fin m,Function.Injective e) →
        ∃ e:{z:P // φ z=x} → Fin m,Function.Injective e)) := by
  classical
  intro G X H _ _ T N b sec m P φ flag hTN hT hN hi
  have hf (z:P) : φ z • flag z = flag z := by
    unfold φ flag
    rw [mul_smul,inv_smul_smul,mul_smul,hN _ z.2.2.property,mul_smul,hT _ z.2.1.property]
  have he (z w:P) (hp:φ z=φ w) (hq:flag z=flag w) : z=w := by
    obtain ⟨i,t,n⟩ := z
    obtain ⟨j,t',n'⟩ := w
    have hij : i=j := hi hq
    subst j
    have h := mul_right_cancel (show sec i * (t:G) * (n:G) * (sec i)⁻¹ =
        sec i * (t':G) * (n':G) * (sec i)⁻¹ from hp)
    rw [mul_assoc,mul_assoc] at h
    have ht := mul_left_cancel h
    have hs : (t:G)⁻¹*(t':G) = (n:G)*(n':G)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq,mul_assoc,← ht,inv_mul_cancel_left]
    have ha : (t:G)⁻¹*(t':G) ∈ T⊓N :=
      ⟨T.mul_mem (T.inv_mem t.property) t'.property,
       hs.symm ▸ N.mul_mem n.property (N.inv_mem n'.property)⟩
    rw [hTN,Subgroup.mem_bot] at ha
    have hte : t=t' := Subtype.ext (inv_mul_eq_one.mp ha)
    subst t'
    have hne : n=n' := Subtype.ext (mul_left_cancel ht)
    subst n'
    rfl
  refine ⟨hf,he,?_⟩
  rintro x ⟨e,he'⟩
  refine ⟨fun z => e ⟨flag z.val,by simpa only [z.property] using hf z.val⟩,?_⟩
  intro z w h
  exact Subtype.ext (he z.val w.val (z.property.trans w.property.symm)
    (congrArg Subtype.val (he' h)))
end

section
open scoped Classical in
private theorem hcc19p4 : ((∀ (F G:Type) [NontriviallyNormedField F] [Group G] (d:ℕ),
      let E:=Fin d → F
      ∀ (h t u:E → G) (η:G → E) (x:E)
        (D:E →L[F] E) (A B:Matrix (Fin d) (Fin d) F)
        (root:Fin d → G → F) (flag:Fin d → Bool),
      let φ:=fun z:E => h z*t z*u z*(h z)⁻¹
      let M:=A*LinearMap.toMatrix' D.toLinearMap*B
      HasStrictFDerivAt (η ∘ φ) D x → ‖A.det‖=1 → ‖B.det‖=1 →
      (∀ i j, j < i → M i j=0) →
      (∀ i, if flag i then M i i=root i (t x)-1 ∧ ‖root i (t x)‖=1 ∧
          root i (t x)≠1 else ‖M i i‖=1) →
      let Δ:=∏ i, if flag i then ‖1-root i (t x)‖*‖1-(root i (t x))⁻¹‖ else 1
      Function.Bijective D ∧ ‖(LinearMap.toMatrix' D.toLinearMap).det‖=Real.sqrt Δ)) := by
  classical
  intro F G _ _ d E h t u η x D A B root flag φ M _ hA hB hup hd Δ
  have htri : M.IsUpperTriangular := fun i j hij => hup i j hij
  have hne : M.det ≠ 0 := by
    apply htri.det_ne_zero_iff.mpr
    intro i
    change M i i ≠ 0
    specialize hd i
    split at hd
    · rw [hd.1]
      exact sub_ne_zero.mpr hd.2.2
    · exact norm_ne_zero_iff.mp (hd.symm ▸ one_ne_zero)
  have hnorm : ‖M.det‖ = ‖(LinearMap.toMatrix' D.toLinearMap).det‖ := by
    unfold M
    rw [Matrix.det_mul,Matrix.det_mul,norm_mul,norm_mul,hA,hB,one_mul,mul_one]
  have hdet : D.toLinearMap.det ≠ 0 := by
    rw [LinearMap.det_toMatrix'] at hnorm
    exact norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hne)
  have hinj : Function.Injective D.toLinearMap :=
    LinearMap.ker_eq_bot.mp (by_contra fun hk => hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk))
  refine ⟨⟨hinj,LinearMap.surjective_of_injective hinj⟩,?_⟩
  have hs : ‖M.det‖^2 = Δ := by
    rw [Matrix.det_of_isUpperTriangular htri,norm_prod,← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    specialize hd i
    split
    next hflag =>
      rw [ite_eq_left hflag] at hd
      obtain ⟨he,hunit,_⟩ := hd
      have hroot : root i (t x) ≠ 0 := norm_ne_zero_iff.mp (hunit.symm ▸ one_ne_zero)
      have hr : 1-(root i (t x))⁻¹ = (root i (t x)-1)/(root i (t x)) := by
        rw [sub_div,div_self hroot,one_div]
      rw [he,hr,norm_div,hunit,div_one,norm_sub_rev (1:F),sq]
    next hflag =>
      rw [ite_eq_right hflag] at hd
      simp [hd]
  rw [← hnorm,← hs,Real.sqrt_sq (norm_nonneg _)]
end

section
open MeasureTheory Set in
open scoped Classical in
private theorem hcc19p5 : ((∀ (P X W:Type) [Fintype W] [MeasurableSpace P] [MeasurableSpace X]
      (μ:MeasureTheory.Measure P) (ν:MeasureTheory.Measure X)
      (B:Set P) (φ:P → X) (flag:P → W) (J:P → ℝ)
      (A:Set X) (m c:ℝ),
      0< m → 0<c → ENNReal.ofReal m≤μ B →
      (∀ p∈B,φ p∈A ∧ c≤J p) →
      (∀ p∈B,∀ q∈B,φ p=φ q → flag p=flag q → p=q) →
      (∀ w, MeasurableSet (B ∩ {p | flag p=w})) →
      (∀ S:Set P, S⊆B → MeasurableSet S → Set.InjOn φ S →
        ν (φ '' S)=∫⁻ p in S, ENNReal.ofReal (J p) ∂μ) →
      ENNReal.ofReal (m*c)≤(Fintype.card W:ENNReal)*ν A)) := by
  classical
  intro P X W _ _ _ μ ν B φ flag J A m c hm _ hB hφ hinj hs hcov
  let S := fun w => B ∩ {p | flag p=w}
  have hu : B ⊆ ⋃ w, S w := fun p hp => mem_iUnion.mpr ⟨flag p,hp,rfl⟩
  have hle (w) : ENNReal.ofReal c * μ (S w) ≤ ν A := by
    have hj : InjOn φ (S w) := fun p hp q hq he =>
      hinj p hp.1 q hq.1 he (Eq.trans hp.2 (Eq.symm hq.2))
    have hz : φ '' S w ⊆ A := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hφ p hp.1).1
    rw [← setLIntegral_const]
    apply le_trans _ (measure_mono hz)
    rw [hcov _ inter_subset_left (hs w) hj]
    exact setLIntegral_mono' (hs w) fun p hp => ENNReal.ofReal_le_ofReal (hφ p hp.1).2
  rw [ENNReal.ofReal_mul hm.le,mul_comm]
  apply (mul_le_mul_right (hB.trans ((measure_mono hu).trans (measure_iUnion_fintype_le μ S))) _).trans
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun w _ => hle w)
end

section
open MeasureTheory Set in
open scoped Classical in
private theorem hcc19p6 : ((∀ (X P I:Type) [Fintype I] [TopologicalSpace X] [TopologicalSpace P]
      [MeasurableSpace X] [MeasurableSpace P] (μ:MeasureTheory.Measure P)
      (ν:MeasureTheory.Measure X) (φ:P → X) (K:Set P)
      (B:I → Set P) (m:ℕ) (q h c n:ℝ) (Δ:X → ℝ) (Θ:X → ℂ),
      1<q → 0<h → 0<c → 0< m → Continuous φ → IsCompact K →
      (∀ i,MeasurableSet (B i) ∧ B i⊆K ∧ ENNReal.ofReal (c*q^(-n/h))≤μ (B i)) →
      (∀ i j,i≠j → Disjoint (B i) (B j)) →
      let A:=φ '' (⋃ i,B i)
      (∀ x∈A,0<Δ x ∧ Δ x≤q^(-n)/c^2 ∧ ‖Θ x‖=m/Real.sqrt (Δ x)) →
      (∀ M:ℝ, 0<M → ENNReal.ofReal M≤μ (⋃ i,B i) →
        ENNReal.ofReal (M*(c*q^(-n/2)))≤(m:ENNReal)*ν A) →
      IsCompact (φ '' K) ∧ A⊆φ '' K ∧
      ENNReal.ofReal (Fintype.card I*c^2*q^(-(1/2+1/h)*n)/m)≤ν A ∧
      ∀ x∈A,c*q^(n/2)≤‖Θ x‖)) := by
  classical
  intro X P I _ _ _ _ _ μ ν φ K B m q h c n Δ Θ hq hh hc hm hφ hK hB hd A hA hcov
  have hq' : 0 < q := by linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : ⋃ i, B i ⊆ K := iUnion_subset fun i => (hB i).2.1
  refine ⟨hK.image hφ,image_mono hs,?_,?_⟩
  · rcases (Nat.zero_le (Fintype.card I)).eq_or_lt with hz | hi
    · rw [← hz]
      simp
    have hM : 0 < (Fintype.card I:ℝ) * (c*q^(-n/h)) := by positivity
    have hl : ENNReal.ofReal ((Fintype.card I:ℝ) * (c*q^(-n/h))) ≤ μ (⋃ i,B i) := by
      rw [measure_iUnion (fun i j hij => hd i j hij) (fun i => (hB i).1),tsum_fintype,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hB i).2.2)
    rw [ENNReal.ofReal_div_of_pos hm', ENNReal.ofReal_natCast,
      ENNReal.div_le_iff' (by exact_mod_cast hm.ne') (by finiteness)]
    have he : (Fintype.card I:ℝ)*c^2*q^(-(1/2+1/h)*n) =
        (Fintype.card I:ℝ)*(c*q^(-n/h))*(c*q^(-n/2)) := by
      rw [show -(1/2+1/h)*n = -n/h + -n/2 by ring,Real.rpow_add hq']
      ring
    rw [he]
    exact hcov _ hM hl
  · intro x hx
    obtain ⟨hp,hu,he⟩ := hA x hx
    rw [he,le_div_iff₀ (Real.sqrt_pos.mpr hp)]
    calc
      _ ≤ c*q^(n/2)*Real.sqrt (q^(-n)/c^2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity)
      _ = 1 := by
        rw [Real.sqrt_div (by positivity),Real.sqrt_sq hc.le,Real.sqrt_eq_rpow,
          ← Real.rpow_mul hq'.le,show -n*(1/2) = -(n/2) by ring,Real.rpow_neg hq'.le]
        field_simp
      _ ≤ _ := by exact_mod_cast hm
end

section
open MeasureTheory
set_option maxHeartbeats 1800000 in
open scoped Classical in
private theorem hcc19p7 : (∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
      (K:Set X) (A:ℕ → Set X) (v:X → ℤ) (q p c:ℝ)
      (Θ:X → ℂ) (a L d C:ℕ),
      let n:=fun k:ℕ => d+L*k
      let weak:=fun f:X → ℂ => ∃ M:ℝ, 0<M ∧ ∀ t:ℝ, 0<t →
        μ (K ∩ {x | t<‖f x‖})≤ENNReal.ofReal (M*t^(-p))
      1<q → 1<p → 0<c → 0<a → 0<L → MeasurableSet K → Measurable Θ →
      (∀ k, MeasurableSet (A k) ∧ A k⊆K ∧
        ENNReal.ofReal (c*(1+(k:ℝ))^(a-1)*q^(-p*(n k:ℝ)/2))≤μ (A k) ∧
        ∀ x∈A k, |v x-(n k:ℤ)|≤C ∧ c*q^((n k:ℝ)/2)≤‖Θ x‖) →
      let strong:=fun f:X → ℂ => MeasureTheory.IntegrableOn (fun x => ‖f x‖^p) K μ
      (∃ s:ℕ,0<s ∧ ∀ i j:ℕ,i≠j → Disjoint (A (s*i)) (A (s*j))) ∧
      ¬strong Θ ∧ (1<a → ¬weak Θ) ∧
      ∀ (l:ℕ) (f:Fin l → X → ℂ), (∀ i,Measurable (f i)) →
        (∀ x∈K,Θ x=∑ i,f i x) →
        (∃ i, ¬strong (f i)) ∧ (1<a → ∃ i, ¬weak (f i))) := by
  classical
  intro X _ μ K A v q p c Θ a L d C n weak hq hp hc _ hL _ _ hA strong
  let s := 2*C+1
  have hs : 0 < s := by unfold s;omega
  have sep (i j : ℕ) (h : i < j) : n (s*i) + 2*C < n (s*j) := by
    have hh : 2*C < L*s := by
      have h' : s ≤ L*s := Nat.le_mul_of_pos_left _ hL
      unfold s at *
      omega
    have hm : L*s*(i+1) ≤ L*s*j := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add, Nat.mul_one] at hm
    unfold n
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  have hd (i j : ℕ) (hij : i ≠ j) : Disjoint (A (s*i)) (A (s*j)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have h1 := abs_le.mp ((hA _).2.2.2 x hi).1
    have h2 := abs_le.mp ((hA _).2.2.2 x hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · have := sep i j h;omega
    · have := sep j i h;omega
  have hq' : 0 < q := by linarith
  have hp' : 0 < p := by linarith
  let b := fun k => q^((n k:ℝ)/2)
  have hbp (k) : 0 < b k := by unfold b;positivity
  have hmass (k : ℕ) :
      ENNReal.ofReal (c*(1+(k:ℝ))^(a-1)*b k^(-p)) ≤ μ (A k) := by
    unfold b
    rw [← Real.rpow_mul hq'.le,show (n k:ℝ)/2*(-p) = -p*(n k:ℝ)/2 by ring]
    exact (hA k).2.2.1
  have hmain (l:ℕ) (f:Fin l → X → ℂ) (he : ∀ x∈K, Θ x=∑ i,f i x) :
      (∃ i, ¬strong (f i)) ∧ (1<a → ∃ i, ¬weak (f i)) := by
    let u := c/(l+1:ℝ)
    have hu : 0 < u := by unfold u;positivity
    have he' (k : ℕ) (x) (hx : x ∈ A k) : ∃ i, u*b k < ‖f i x‖ := by
      by_contra! hh
      have ha : c*b k ≤ ‖Θ x‖ := ((hA k).2.2.2 x hx).2
      rw [he x ((hA k).2.1 hx)] at ha
      have hh' := (ha.trans (norm_sum_le _ _)).trans
        (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hh i))
      rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh'
      have hc' : c = u*(l+1:ℝ) := by unfold u;field_simp
      linarith only [hh',congrArg (fun t => t*b k) hc',mul_pos hu (hbp k)]
    constructor
    · by_contra! hfail
      let F := fun x => ∑ i, ‖f i x‖^p
      have hint : Integrable F (μ.restrict K) :=
        integrable_finsetSum _ (f := fun i x => ‖f i x‖^p) (fun i _ => hfail i)
      have hlow (k : ℕ) : ENNReal.ofReal (u^p*c) ≤
          ∫⁻ x in A k, ENNReal.ofReal (F x) ∂μ := by
        have hb := hbp k
        calc
          _ = ENNReal.ofReal ((u*b k)^p) * ENNReal.ofReal (c*b k^(-p)) := by
            rw [← ENNReal.ofReal_mul (by positivity),Real.mul_rpow hu.le hb.le,Real.rpow_neg hb.le]
            have hb' : 0 < b k^p := by positivity
            field_simp
          _ ≤ ENNReal.ofReal ((u*b k)^p) * μ (A k) := by
            refine mul_le_mul_right (hmass k |>.trans' (ENNReal.ofReal_le_ofReal ?_)) _
            have hk : 1 ≤ (1+(k:ℝ))^(a-1) := one_le_pow₀ (by simp)
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hk) (by positivity)
          _ = ∫⁻ _ in A k, ENNReal.ofReal ((u*b k)^p) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ _ := by
            refine setLIntegral_mono' (hA k).1 ?_
            intro x hx
            obtain ⟨i,hi⟩ := he' k x hx
            apply ENNReal.ofReal_le_ofReal
            exact (Real.rpow_le_rpow (by positivity) hi.le hp'.le).trans
              (Finset.single_le_sum (f := fun j => ‖f j x‖^p) (fun j _ => by positivity)
                (Finset.mem_univ i))
      have hsub : (⋃ i, A (s*i)) ⊆ K := Set.iUnion_subset fun i => (hA _).2.1
      have hlt := lt_of_le_of_lt (lintegral_mono_set hsub) hint.lintegral_lt_top
      rw [lintegral_iUnion (fun i => (hA (s*i)).1) hd] at hlt
      have htop : (∑' _ : ℕ, ENNReal.ofReal (u^p*c)) = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      exact (not_lt_of_ge (htop ▸ tsum_le_tsum (fun i => hlow (s*i)))) hlt
    · intro ha
      by_contra! hw
      unfold weak at hw
      choose M hm hbound using hw
      let D := (∑ i, M i) * u^(-p)
      obtain ⟨k,hk⟩ := exists_nat_gt (D/c)
      have hk' := (div_lt_iff₀ hc).mp hk
      have hb := hbp k
      have hD : 0 ≤ D := by
        exact mul_nonneg (Finset.sum_nonneg fun i _ => (hm i).le) (by positivity)
      let B := fun i => K ∩ {x | u*b k < ‖f i x‖}
      have hsub : A k ⊆ ⋃ i, B i := by
        intro x hx
        obtain ⟨i,hi⟩ := he' k x hx
        exact Set.mem_iUnion.mpr ⟨i,(hA _).2.1 hx,hi⟩
      have hw' : ENNReal.ofReal (c*(1+(k:ℝ))^(a-1)*b k^(-p)) ≤
          ENNReal.ofReal (D*b k^(-p)) := by
        calc
          _ ≤ μ (⋃ i, B i) := (hmass k).trans (measure_mono hsub)
          _ ≤ ∑ i, μ (B i) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ i, ENNReal.ofReal (M i*(u*b k)^(-p)) :=
            Finset.sum_le_sum fun i _ => hbound i _ (by positivity)
          _ = _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hm i).le (by positivity)),
              ← Finset.sum_mul,Real.mul_rpow hu.le hb.le,← mul_assoc]
      have hle := (le_of_mul_le_mul_right
        ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw')
        (show 0 < b k^(-p) by positivity))
      have hpow : 1 + (k:ℝ) ≤ (1+(k:ℝ))^(a-1) :=
        le_self_pow₀ (by simp) (by omega)
      linarith only [hle,hk',mul_le_mul_of_nonneg_left hpow hc.le,hc]
  have hone := hmain 1 (fun _ => Θ) (fun x _ => by simp)
  refine ⟨⟨s,hs,hd⟩,?_,?_,fun l f _ => hmain l f⟩
  · exact hone.1.elim fun _ hx => hx
  · exact fun h => (hone.2 h).elim fun _ hx => hx
end

theorem Conjectures.EdgePublic.HcSplitTorusBoxesAndSharpEndpoints : (by
  classical
  exact ((∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [ProperSpace F]
      (r:ℕ) (π:F) (q:ℝ) (L:Fin r → E →L[F] F)
      (a:Fin r → E → F) (c:ℝ),
      1<q → ‖π‖=q⁻¹ → (∀ i,L i≠0) →
      (∀ i x, ‖x‖≤1 → ‖a i x-L i x‖≤c*‖x‖^2) →
      ∃ (V:Set E) (J:ℕ) (b:Fin r → ℝ), V.Nonempty ∧ IsOpen V ∧ IsCompact V ∧
        (∀ i, 0<b i) ∧ ∀ j≥J, ∀ x∈V, ∀ i, ‖a i (π^j • x)‖=q^(-(j:ℝ))*b i) ∧
    (∀ (a:ℕ) (N r:Fin a → ℕ) (h:ℝ) (L j:ℕ),
      0<a → 0<h → 0<L →
      (∀ i, 0<r i ∧ 0<N i ∧ N i∣L ∧ (N i:ℝ)=h*r i) →
      let depths:=fun (b:Fin a → ℕ) i => j+(L/N i)*b i
      Function.Injective depths ∧ ∃ c:ℝ,0<c ∧ ∀ k:ℕ,
        let n:ℕ:=(∑ i,N i*j)+L*k
        let S:={b:Fin a → ℕ | (∑ i,b i)=k}
        S.Finite ∧ c*(1+(k:ℝ))^(a-1)≤S.ncard ∧
        ∀ b∈S, (∑ i,N i*depths b i)=n ∧
          (∑ i,(r i:ℝ)*depths b i)+(n:ℝ)/2=(1/2+1/h)*(n:ℝ)) ∧
    (∀ (F:Type) [NontriviallyNormedField F] [MeasurableSpace F] (d:ℕ) (π:F) (q:ℝ)
      (depth:Fin d → ℕ) (V:Set (Fin d → F)) (μ:MeasureTheory.Measure (Fin d → F)),
      1<q → ‖π‖=q⁻¹ → MeasurableSet V →
      (∀ A:Matrix (Fin d) (Fin d) F, A.det≠0 →
        μ (A.mulVec '' V)=ENNReal.ofReal ‖A.det‖*μ V) →
      let f:=fun z:Fin d → F => fun i => π^(depth i)*z i
      μ (f '' V)=ENNReal.ofReal (q^(-((∑ i,depth i:ℕ):ℝ)))*μ V) ∧
    (∀ (G X H:Type) [Group G] [MulAction G X] (T N:Subgroup G) (b:X)
      (sec:H → G) (m:ℕ),
      let P:=H × T × N
      let φ:=fun z:P => sec z.1*z.2.1.val*z.2.2.val*(sec z.1)⁻¹
      let flag:=fun z:P => sec z.1 • b
      T⊓N=⊥ → (∀ t∈T,t • b=b) → (∀ n∈N,n • b=b) →
      Function.Injective (fun h => sec h • b) →
      (∀ z,φ z • flag z=flag z) ∧
      (∀ z w, φ z=φ w → flag z=flag w → z=w) ∧
      ∀ x:G, (∃ e:{y:X // x • y=y} → Fin m,Function.Injective e) →
        ∃ e:{z:P // φ z=x} → Fin m,Function.Injective e) ∧
    (∀ (F G:Type) [NontriviallyNormedField F] [Group G] (d:ℕ),
      let E:=Fin d → F
      ∀ (h t u:E → G) (η:G → E) (x:E)
        (D:E →L[F] E) (A B:Matrix (Fin d) (Fin d) F)
        (root:Fin d → G → F) (flag:Fin d → Bool),
      let φ:=fun z:E => h z*t z*u z*(h z)⁻¹
      let M:=A*LinearMap.toMatrix' D.toLinearMap*B
      HasStrictFDerivAt (η ∘ φ) D x → ‖A.det‖=1 → ‖B.det‖=1 →
      (∀ i j, j < i → M i j=0) →
      (∀ i, if flag i then M i i=root i (t x)-1 ∧ ‖root i (t x)‖=1 ∧
          root i (t x)≠1 else ‖M i i‖=1) →
      let Δ:=∏ i, if flag i then ‖1-root i (t x)‖*‖1-(root i (t x))⁻¹‖ else 1
      Function.Bijective D ∧ ‖(LinearMap.toMatrix' D.toLinearMap).det‖=Real.sqrt Δ) ∧
    (∀ (P X W:Type) [Fintype W] [MeasurableSpace P] [MeasurableSpace X]
      (μ:MeasureTheory.Measure P) (ν:MeasureTheory.Measure X)
      (B:Set P) (φ:P → X) (flag:P → W) (J:P → ℝ)
      (A:Set X) (m c:ℝ),
      0< m → 0<c → ENNReal.ofReal m≤μ B →
      (∀ p∈B,φ p∈A ∧ c≤J p) →
      (∀ p∈B,∀ q∈B,φ p=φ q → flag p=flag q → p=q) →
      (∀ w, MeasurableSet (B ∩ {p | flag p=w})) →
      (∀ S:Set P, S⊆B → MeasurableSet S → Set.InjOn φ S →
        ν (φ '' S)=∫⁻ p in S, ENNReal.ofReal (J p) ∂μ) →
      ENNReal.ofReal (m*c)≤(Fintype.card W:ENNReal)*ν A) ∧
    (∀ (X P I:Type) [Fintype I] [TopologicalSpace X] [TopologicalSpace P]
      [MeasurableSpace X] [MeasurableSpace P] (μ:MeasureTheory.Measure P)
      (ν:MeasureTheory.Measure X) (φ:P → X) (K:Set P)
      (B:I → Set P) (m:ℕ) (q h c n:ℝ) (Δ:X → ℝ) (Θ:X → ℂ),
      1<q → 0<h → 0<c → 0< m → Continuous φ → IsCompact K →
      (∀ i,MeasurableSet (B i) ∧ B i⊆K ∧ ENNReal.ofReal (c*q^(-n/h))≤μ (B i)) →
      (∀ i j,i≠j → Disjoint (B i) (B j)) →
      let A:=φ '' (⋃ i,B i)
      (∀ x∈A,0<Δ x ∧ Δ x≤q^(-n)/c^2 ∧ ‖Θ x‖=m/Real.sqrt (Δ x)) →
      (∀ M:ℝ, 0<M → ENNReal.ofReal M≤μ (⋃ i,B i) →
        ENNReal.ofReal (M*(c*q^(-n/2)))≤(m:ENNReal)*ν A) →
      IsCompact (φ '' K) ∧ A⊆φ '' K ∧
      ENNReal.ofReal (Fintype.card I*c^2*q^(-(1/2+1/h)*n)/m)≤ν A ∧
      ∀ x∈A,c*q^(n/2)≤‖Θ x‖) ∧
    ∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
      (K:Set X) (A:ℕ → Set X) (v:X → ℤ) (q p c:ℝ)
      (Θ:X → ℂ) (a L d C:ℕ),
      let n:=fun k:ℕ => d+L*k
      let weak:=fun f:X → ℂ => ∃ M:ℝ, 0<M ∧ ∀ t:ℝ, 0<t →
        μ (K ∩ {x | t<‖f x‖})≤ENNReal.ofReal (M*t^(-p))
      1<q → 1<p → 0<c → 0<a → 0<L → MeasurableSet K → Measurable Θ →
      (∀ k, MeasurableSet (A k) ∧ A k⊆K ∧
        ENNReal.ofReal (c*(1+(k:ℝ))^(a-1)*q^(-p*(n k:ℝ)/2))≤μ (A k) ∧
        ∀ x∈A k, |v x-(n k:ℤ)|≤C ∧ c*q^((n k:ℝ)/2)≤‖Θ x‖) →
      let strong:=fun f:X → ℂ => MeasureTheory.IntegrableOn (fun x => ‖f x‖^p) K μ
      (∃ s:ℕ,0<s ∧ ∀ i j:ℕ,i≠j → Disjoint (A (s*i)) (A (s*j))) ∧
      ¬strong Θ ∧ (1<a → ¬weak Θ) ∧
      ∀ (l:ℕ) (f:Fin l → X → ℂ), (∀ i,Measurable (f i)) →
        (∀ x∈K,Θ x=∑ i,f i x) →
        (∃ i, ¬strong (f i)) ∧ (1<a → ∃ i, ¬weak (f i)))) := by
  exact ⟨hcc19p0, hcc19p1, hcc19p2, hcc19p3, hcc19p4, hcc19p5, hcc19p6, hcc19p7⟩
