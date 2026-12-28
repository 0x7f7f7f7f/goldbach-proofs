import Mathlib

open MeasureTheory Set Filter Topology
set_option maxHeartbeats 1200000 in
lemma growShell (a : ℕ) (v : ℝ) (hv : 0 < v) (hl : v < 1) (C : ℝ) :
    Summable (fun n : ℕ => C * (1+(n:ℝ))^a * v^n) := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one a
    (by rwa [Real.norm_eq_abs, abs_of_pos hv] : ‖v‖ < 1))
  refine (h.mul_left (C/v)).congr ?_
  intro n
  change C/v * (((n+1:ℕ):ℝ)^a * v^(n+1)) = _
  rw [pow_succ,Nat.cast_add,Nat.cast_one, add_comm (n:ℝ) 1]
  field_simp

set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcValuationShellsAndUnweightedProducts : (by
  classical
  exact ((∀ (X G F:Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      [T2Space X] [Group G] [NontriviallyNormedField F]
      (μ:MeasureTheory.Measure X) [MeasureTheory.IsLocallyFiniteMeasure μ]
      (act:G → X ≃ₜ X) (D:X → F) (q h A:ℝ) (k a:ℕ) (K:Set X)
      (θ:Fin k → X → ℂ) (starred:Fin k → Bool)
      (T:Submodule ℂ (LocallyConstant X ℂ)),
      let shell:=fun n:ℤ => {x:X | ‖D x‖=q^(-(n:ℝ))}
      let prod:=fun x => ∏ i, if starred i then star (θ i x) else θ i x
      let lam:ℝ:=1/2+1/h
      1<q → 0<h → 0<a → 0<A → IsCompact K → Continuous D →
      (∀ f, (f∈T ↔ HasCompactSupport (f:X → ℂ))) →
      (∀ g, MeasureTheory.MeasurePreserving (act g) μ μ ∧
        (∀ x, D (act g x)=D x) ∧ (∀ i x, D x≠0 → θ i (act g x)=θ i x)) →
      (∀ i, ContinuousOn (θ i) {x | D x≠0}) →
      (∀ i, ∀ x∈K, D x≠0 → ‖θ i x‖≤A*‖D x‖^(-(1:ℝ)/2)) →
      (∀ n:ℕ, μ (K ∩ {x | ‖D x‖≤q^(-(n:ℝ))})≤
        ENNReal.ofReal (A*(1+(n:ℝ))^(a-1)*q^(-lam*n))) →
      ∃ Z:ℤ → T →ₗ[ℂ] ℂ,
        (∀ n f, MeasureTheory.IntegrableOn (fun x => f.val x*prod x) (shell n) μ ∧
          Z n f=∫ x in shell n, f.val x*prod x ∂μ) ∧
        (∀ g:G, ∀ f u:T, (∀ x, u.val x=f.val (act g x)) → ∀ n, Z n u=Z n f) ∧
        ((∀ x, D x=1) → ∀ n, n≠0 → Z n=0) ∧
        ∃ l:ℤ, ∀ f:T, tsupport (f.val:X → ℂ)⊆K →
          (∀ n<l, Z n f=0) ∧ ∃ B:ℝ, 0<B ∧
          (∀ n:ℕ, (∫ x in shell n, ‖f.val x*prod x‖ ∂μ)≤
            B*(1+(n:ℝ))^(a-1)*q^(((k:ℝ)/2-lam)*n)) ∧
          ∀ z:ℂ, 0<‖z‖ → ‖z‖<q^(lam-(k:ℝ)/2) →
            Summable (fun n:ℤ => ‖z^n*Z n f‖) ∧
            Summable (fun n:ℤ => ‖z^n‖*(∫ x in shell n, ‖f.val x*prod x‖ ∂μ))) ∧
    ∀ (F:Type) [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F],
      let G:=Matrix.GeneralLinearGroup (Fin 2) F
      letI : MeasurableSpace G:=borel G
      ∀ (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] (θ:G → ℂ)
        (C:Set G) (A:ℕ → Set G) (q c:ℝ) (j k:ℕ),
      let diag:=fun (x:G) (a b:F) => ∃ g:G,
        ((g⁻¹*x*g):Matrix (Fin 2) (Fin 2) F)=Matrix.diagonal (fun i => if i=0 then a else b)
      1<q → 0<c → 2≤k → IsCompact C → Measurable θ →
      (∀ x a b, diag x a b → ‖a‖=1 → ‖b‖=1 → a≠b →
        θ x=(2:ℂ)/(↑‖1-a/b‖:ℂ)) →
      (∀ i:ℕ, A i⊆C ∧ MeasurableSet (A i) ∧
        ENNReal.ofReal (c*q^(-2*((j+i:ℕ):ℝ)))≤μ (A i) ∧
        ∀ x∈A i, ∃ a b:F, diag x a b ∧ ‖a‖=1 ∧ ‖b‖=1 ∧
          ‖1-a/b‖=q^(-((j+i:ℕ):ℝ))) →
      (∀ i, ∀ x∈A i, ‖θ x‖=2*q^((j+i:ℕ):ℝ)) ∧
      (∀ i l, i≠l → Disjoint (A i) (A l)) ∧
      ¬MeasureTheory.IntegrableOn (fun x => θ x*star (θ x)*θ x^(k-2)) C μ)) := by
  classical
  constructor
  · intro X G F _ _ _ _ _ _ μ _ act D q h A k a K θ starred T shell prod lam hq hh ha hA hK hD hT hact hθ bound tail
    have qp : 0 < q := by linarith
    have cl (n : ℤ) : IsClosed (shell n) := isClosed_eq hD.norm continuous_const
    have dn (n : ℤ) (x : X) (hx : x ∈ shell n) : D x ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_eq (Real.rpow_pos_of_pos qp _) (Eq.symm hx))
    have pc (n : ℤ) : ContinuousOn prod (shell n) := by
      apply continuousOn_finsetProd (f:=fun i x => if starred i then star (θ i x) else θ i x)
      intro i _
      have hc := (hθ i).mono (show shell n ⊆ {x | D x≠0} from fun x hx => dn n x hx)
      by_cases hi : starred i
      · simpa only [hi,ite_true] using (show ContinuousOn (fun x => star (θ i x)) (shell n) from hc.star)
      · simpa [hi] using hc
    let Fv := fun (f : T) (x : X) => f.val x * prod x
    have iv (n : ℤ) (f : T) : IntegrableOn (Fv f) (shell n) μ := by
      have fc : IsCompact (tsupport (f.val:X → ℂ)) := (hT _).mp f.property
      have it : IntegrableOn (Fv f) (tsupport (f.val:X → ℂ) ∩ shell n) μ :=
        ContinuousOn.integrableOn_compact (fc.inter_right (cl n))
          ((f.val.continuous.continuousOn.mul (pc n)).mono Set.inter_subset_right)
      have oc : IntegrableOn (Fv f) (tsupport (f.val:X → ℂ))ᶜ μ := by
        apply integrableOn_zero.congr_fun _ (isClosed_tsupport _).measurableSet.compl
        intro x hx
        have h0 : f.val x = 0 := by
          by_contra hn
          exact hx (subset_tsupport _ hn)
        simp [Fv,h0]
      exact (it.union oc).mono_set (by
        intro x hx
        by_cases l : x ∈ tsupport (f.val:X → ℂ)
        · exact Or.inl ⟨l,hx⟩
        · exact Or.inr l)
    let Z : ℤ → T →ₗ[ℂ] ℂ := fun n => {
      toFun := fun f => ∫ x in shell n, Fv f x ∂μ
      map_add' := by
        intro f g
        rw [← integral_add (iv n f) (iv n g)]
        apply integral_congr_ae
        filter_upwards with x
        change (f.val x + g.val x)*prod x = _ + _
        exact add_mul _ _ _
      map_smul' := by
        intro c f
        change (∫ x in shell n, Fv (c • f) x ∂μ) = c * _
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        change (c*f.val x)*prod x = c*_
        exact mul_assoc _ _ _ }
    refine ⟨Z,fun n f => ⟨iv n f,rfl⟩,?_,?_,?_⟩
    · intro g f u hu n
      have mp := (hact g).1.restrict_preimage (cl n).measurableSet
      have e : (act g) ⁻¹' shell n = shell n := by
        ext x
        simp [shell,(hact g).2.1]
      rw [e] at mp
      refine Eq.trans ?_ (mp.integral_comp (act g).measurableEmbedding (Fv f))
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (cl n).measurableSet] with x hx
      simp only [Fv,hu,prod,fun i => (hact g).2.2 i x (dn n x hx)]
    · intro hd n hn
      have s : shell n = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have eq : (1:ℝ) = q^(-(n:ℝ)) := by simpa only [hd,norm_one] using
          (show ‖D x‖=q^(-(n:ℝ)) from hx)
        have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn
        rcases hne.lt_or_gt with l|l
        · exact (Real.one_lt_rpow hq (by linarith : 0 < -(n:ℝ))).ne eq
        · exact (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith : -(n:ℝ)<0)).ne eq.symm
      ext f
      simp [Z,s]
    · obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
      obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt L hq
      refine ⟨-(m:ℤ),?_⟩
      intro f hf
      let W := fun n : ℤ => ∫ x in shell n, ‖Fv f x‖ ∂μ
      have zero (n : ℤ) (hn : n < -(m:ℤ)) (x : X) (hx : x ∈ shell n) : Fv f x = 0 := by
        have hnl : (m:ℝ) < -(n:ℝ) := by exact_mod_cast (show (m:ℤ)< -n by omega)
        have g := hm.trans (by
          rw [← Real.rpow_natCast]
          exact Real.rpow_lt_rpow_of_exponent_lt hq hnl : q^m < q^(-(n:ℝ)))
        have h0 : f.val x = 0 := by
          by_contra ne
          exact g.not_ge ((Eq.symm (show ‖D x‖ = q^(-(n:ℝ)) from hx)).trans_le
            (hL x (hf (subset_tsupport _ ne))))
        simp [Fv,h0]
      refine ⟨fun n hn => ?_,?_⟩
      · change (∫ x in shell n,Fv f x ∂μ) = 0
        exact setIntegral_eq_zero_of_forall_eq_zero (zero n hn)
      obtain ⟨C₀,hc⟩ := hK.exists_bound_of_continuousOn f.val.continuous.continuousOn
      let C := |C₀|+1
      have cp : 0 < C := by unfold C; positivity
      let B := C*A^k*A
      have bp : 0 < B := by unfold B; positivity
      have est (n : ℕ) : W n ≤ B*(1+(n:ℝ))^(a-1)*q^(((k:ℝ)/2-lam)*n) := by
        have mk : μ.real (K ∩ shell n) ≤ A*(1+(n:ℝ))^(a-1)*q^(-lam*n) := by
          have u : μ (K ∩ shell n) ≤ ENNReal.ofReal (A*(1+(n:ℝ))^(a-1)*q^(-lam*n)) := by
            refine le_trans (measure_mono ?_) (tail n)
            intro x hx
            have e : ‖D x‖=q^(-((n:ℤ):ℝ)) := hx.2
            exact ⟨hx.1,by simpa only [Set.mem_setOf_eq,Int.cast_natCast] using e.le⟩
          exact (ENNReal.toReal_le_toReal
            ((measure_mono (Set.inter_subset_left (s:=K) (t:=shell n))).trans_lt hK.measure_lt_top).ne
            ENNReal.ofReal_ne_top).mpr u |>.trans (ENNReal.toReal_ofReal (by positivity)).le
        have ep (x : X) (hx : x ∈ K ∩ shell n) :
            ‖‖Fv f x‖‖ ≤ C*(A*q^((n:ℝ)/2))^k := by
          have e : ‖D x‖=q^(-(n:ℝ)) := by simpa only [Int.cast_natCast] using
            (show ‖D x‖=q^(-((n:ℤ):ℝ)) from hx.2)
          rw [norm_norm,show Fv f x = f.val x*prod x from rfl,norm_mul]
          refine mul_le_mul ((hc x hx.1).trans ((le_abs_self _).trans (by unfold C; linarith))) ?_
            (norm_nonneg _) cp.le
          unfold prod
          rw [norm_prod]
          refine le_trans (Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => norm_nonneg _) (g:=fun _ : Fin k => A*q^((n:ℝ)/2)) ?_) (by simp)
          intro i _
          have u := bound i x hx.1 (dn n x hx.2)
          rw [e,← Real.rpow_mul qp.le, show -(n:ℝ)*(-1/2)=(n:ℝ)/2 by ring] at u
          split <;> simpa using u
        have rwK : W n = ∫ x in K ∩ shell n, ‖Fv f x‖ ∂μ := by
          unfold W
          rw [← Measure.restrict_restrict hK.measurableSet]
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have h0 : f.val x = 0 := by
            by_contra h
            exact hx (hf (subset_tsupport _ h))
          simp [Fv,h0]
        rw [rwK]
        have bn := norm_setIntegral_le_of_norm_le_const
          ((measure_mono (Set.inter_subset_left (s:=K) (t:=shell n))).trans_lt hK.measure_lt_top) ep (μ:=μ)
        refine le_trans ((le_abs_self _).trans bn) (le_trans (mul_le_mul_of_nonneg_left mk (by positivity)) ?_)
        unfold B
        rw [mul_pow,← Real.rpow_mul_natCast qp.le]
        rw [show ((k:ℝ)/2-lam)*n = ((n:ℝ)/2)*k + -lam*n by ring,Real.rpow_add qp]
        exact le_of_eq (by ring)
      refine ⟨B,bp,est,?_⟩
      intro z hz hu
      let r := ‖z‖ * q^((k:ℝ)/2-lam)
      have rp : 0 < r := by unfold r; positivity
      have ru : r < 1 := by
        unfold r
        apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos qp _))
        rw [← Real.rpow_add qp,show lam-(k:ℝ)/2+((k:ℝ)/2-lam)=0 by ring,Real.rpow_zero]
      have sw : Summable fun n : ℤ => ‖z^n‖ * W n := by
        rw [summable_int_iff_summable_nat_and_neg]
        constructor
        · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _)
            (integral_nonneg fun _ => norm_nonneg _)) ?_ (growShell (a-1) r rp ru B)
          intro n
          rw [zpow_natCast,norm_pow]
          refine le_trans (mul_le_mul_of_nonneg_left (est n) (by positivity)) ?_
          unfold r
          rw [Real.rpow_mul_natCast qp.le,mul_pow]
          exact le_of_eq (by ring)
        · refine summable_of_ne_finset_zero (s:=Finset.range (m+1)) ?_
          intro n hn
          have lt : -(n:ℤ) < -(m:ℤ) := by simp only [Finset.mem_range] at hn; omega
          have wn : W (-(n:ℤ)) = 0 := by
            apply setIntegral_eq_zero_of_forall_eq_zero
            exact fun x hx => by rw [zero _ lt x hx,norm_zero]
          rw [wn,mul_zero]
      refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ sw,sw⟩
      intro n
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  · intro F _ _ _ _ G μ _ θ C A q c j k diag hq hc hk hC _ eq rows
    have qp : 0 < q := by linarith
    have ev (i : ℕ) (x : G) (hx : x ∈ A i) : ‖θ x‖=2*q^((j+i:ℕ):ℝ) := by
      obtain ⟨a,b,hg,ha,hb,hv⟩ := (rows i).2.2.2 x hx
      have bn : b ≠ 0 := norm_pos_iff.mp (by rw [hb];norm_num)
      have ne : a ≠ b := by
        rintro rfl
        rw [div_self bn,sub_self,norm_zero] at hv
        exact (Real.rpow_pos_of_pos qp (-((j+i:ℕ):ℝ))).ne' hv.symm
      rw [eq x a b hg ha hb ne,norm_div,Complex.norm_real, hv,Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos qp _), Real.rpow_neg qp.le, div_inv_eq_mul]
      simp
    have dis (i l : ℕ) (hne : i ≠ l) : Disjoint (A i) (A l) := by
      rw [Set.disjoint_left]
      intro x hi hl
      have e := (ev i x hi).symm.trans (ev l x hl)
      have g := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e
      rcases hne.lt_or_gt with l|l
      · exact (Real.rpow_lt_rpow_of_exponent_lt hq (by exact_mod_cast Nat.add_lt_add_left l j)).ne g
      · exact (Real.rpow_lt_rpow_of_exponent_lt hq (by exact_mod_cast Nat.add_lt_add_left l j)).ne g.symm
    refine ⟨ev,dis,?_⟩
    intro hi
    let W := fun x => ‖θ x * star (θ x) * θ x^(k-2)‖
    have hw : IntegrableOn W C μ := hi.norm
    have hs : Summable fun i => ∫ x in A i, W x ∂μ :=
      (hasSum_integral_iUnion (fun i => (rows i).2.1) dis
        (hw.mono_set (Set.iUnion_subset fun i => (rows i).1))).summable
    obtain ⟨i,h⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hc)).exists
    let t := ((j+i:ℕ):ℝ)
    let b := q^t
    have b1 : 1 ≤ b := Real.one_le_rpow hq.le (by unfold t; positivity)
    have hp : 0 < b := by linarith
    have he (x : G) (hx : x ∈ A i) : W x = (2*b)^k := by
      unfold W
      rw [norm_mul,norm_mul,norm_star,norm_pow,ev i x hx]
      change 2*b*(2*b)*(2*b)^(k-2)=(2*b)^k
      rw [← sq,← pow_add,Nat.add_sub_of_le hk]
    have hm : c*q^(-2*t) ≤ μ.real (A i) := by
      apply le_trans (ENNReal.toReal_ofReal (show 0 ≤ c*q^(-2*t) by positivity)).symm.le
      exact ENNReal.toReal_mono (ne_of_lt ((measure_mono (rows i).1).trans_lt hC.measure_lt_top)) (rows i).2.2.1
    have eqI : (∫ x in A i, W x ∂μ) = μ.real (A i) * (2*b)^k := by
      rw [setIntegral_congr_fun (rows i).2.1 (g:=fun _ => (2*b)^k) he,setIntegral_const,smul_eq_mul]
    refine h.not_ge ?_
    change c ≤ ∫ x in A i, W x ∂μ
    rw [eqI]
    have g : b^2 ≤ (2*b)^k := (pow_le_pow_left₀ hp.le (show b ≤ 2*b by linarith) _).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 2*b) hk)
    apply le_trans _ (mul_le_mul hm g (by positivity) (by positivity))
    rw [show -2*t = -(t*(2:ℕ)) by push_cast; ring, Real.rpow_neg qp.le, Real.rpow_mul_natCast qp.le]
    change c ≤ c * (b^2)⁻¹ * b ^ 2
    rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

