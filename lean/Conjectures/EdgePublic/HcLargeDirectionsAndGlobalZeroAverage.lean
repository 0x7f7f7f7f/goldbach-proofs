import Mathlib

section
open scoped Classical in
private theorem hcb14p0 : ((∀ (a r:ℕ) (ray:Fin r → Fin a → ℝ) (active:Finset (Fin r))
 (coef:Fin r → ℝ) (L:ℝ),
 let innerPair := fun (x y:Fin a → ℝ) => ∑ i,∑ j,(x i-x j)*(y i-y j)
 let lam := fun i => ∑ k,coef k*ray k i
 let w := fun i => ∑ k∈active,ray k i
 0≤L → (∀ k,0≤coef k) → (∀ k∈active,L≤coef k) →
 (∀ k l,0 ≤ innerPair (ray k) (ray l)) →
 innerPair lam w≥L*innerPair w w ∧ (0 < innerPair w w → 1≤L → innerPair w w<2*innerPair lam w))) := by
  classical
  intro a r ray active coef L innerPair lam w _ hc hact hgram
  have hlin (s : Finset (Fin r)) (c : Fin r → ℝ) (y : Fin a → ℝ) :
      innerPair (fun i => ∑ k ∈ s, c k * ray k i) y =
        ∑ k ∈ s, c k * innerPair (ray k) y := by
    unfold innerPair
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := s)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsum (y : Fin a → ℝ) : innerPair w y = ∑ k ∈ active, innerPair (ray k) y := by
    simpa [w] using hlin active (fun _ => 1) y
  have hpos (k) : 0 ≤ innerPair (ray k) w := by
    have he : innerPair (ray k) w = innerPair w (ray k) := by
      unfold innerPair
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [he, hsum]
    exact Finset.sum_nonneg fun i _ => hgram i k
  have hle : L * innerPair w w ≤ innerPair lam w := by
    rw [hsum,Finset.mul_sum]
    unfold lam
    rw [hlin]
    exact (Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (hact k hk) (hpos k))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => mul_nonneg (hc k) (hpos k)))
  refine ⟨hle,fun h hL => ?_⟩
  linarith only [h,hle,le_mul_of_one_le_left h.le hL]
end

section
open scoped Classical in
private theorem hcb14p1 : ((∀ (F:Type*) [NontriviallyNormedField F] (a:ℕ) (π:F) (m:ℕ),
 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 ∀ (b:LocallyConstant M ℂ) (lam w:Fin a → ℤ),
 let sq := fun x:Fin a → ℝ => ∑ i,∑ j,(x i-x j)^2
 let ball := fun (y:Fin a → ℤ) (Z:M) =>
   ∀ i j, ‖Z i j‖*‖π‖^((y i-y j:ℤ):ℝ)≤‖π‖^(-(m:ℤ))
 (∀ Z, b Z≠0 → ball 0 Z ∧ ∀ y:Fin a → ℤ,
   sq (fun i => ((lam i-y i:ℤ):ℝ))<sq (fun i => (lam i:ℝ)) → ¬ball y Z) →
 0<sq (fun i => (w i:ℝ)) →
 sq (fun i => (w i:ℝ))<2*(∑ i,∑ j,
   ((lam i-lam j:ℤ):ℝ)*((w i-w j:ℤ):ℝ)) →
 ∀ Z∈tsupport (b:M → ℂ),
 ∃ U:M, (∀ i j,w i≤w j → U i j=0) ∧ Matrix.trace (Z*U)≠0)) := by
  classical
  intro F _ a π m hπ hπ1 M b lam w sq ball hb _ hw Z hZ
  have hc : IsClosed (Function.support (b : M → ℂ)) := by
    exact (b.2.isOpen_fiber 0).isClosed_compl
  rw [tsupport, hc.closure_eq] at hZ
  obtain ⟨h0,hex⟩ := hb Z hZ
  have hlt : sq (fun i => ((lam i-w i:ℤ):ℝ)) < sq (fun i => (lam i:ℝ)) := by
    have heq : sq (fun i => ((lam i-w i:ℤ):ℝ)) =
        sq (fun i => (lam i:ℝ)) + sq (fun i => (w i:ℝ)) -
        2*(∑ i,∑ j, ((lam i-lam j:ℤ):ℝ)*((w i-w j:ℤ):ℝ)) := by
      unfold sq
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    linarith only [heq,hw]
  have hn := hex w hlt
  unfold ball at hn
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  have hz : Z i j ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at hij
    exact (not_lt_of_ge (by positivity)) hij
  have hwlt : w i < w j := by
    by_contra! h
    have hbase := h0 i j
    simp only [Pi.zero_apply,sub_self,Int.cast_zero,Real.rpow_zero,mul_one] at hbase
    have hle := Real.rpow_le_one hπ.le hπ1.le
      (show 0 ≤ ((w i-w j:ℤ):ℝ) by exact_mod_cast sub_nonneg.mpr h)
    exact (not_lt_of_ge ((mul_le_of_le_one_right (norm_nonneg _) hle).trans hbase)) hij
  refine ⟨Matrix.single j i 1,?_,?_⟩
  · intro k l hkl
    by_cases hk : k = j
    · subst k
      have hl : l ≠ i := by rintro rfl; exact hwlt.not_ge hkl
      simp [Matrix.single,Ne.symm hl]
    · simp [Matrix.single,Ne.symm hk]
  · simpa [M,Matrix.trace_mul_single] using hz
end

section
open scoped Classical Matrix.Norms.Elementwise in
private theorem hcb14p2 : ((∀ (F:Type*) [NontriviallyNormedField F] [ProperSpace F] [CompleteSpace F]
 [IsUltrametricDist F] (a r:ℕ) (π:F), 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 ∀ (N:Fin r → Submodule F M) (S:Fin r → Set M) (ψ:F → ℂ),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) → (∃ x,ψ x≠1) →
 (∀ k,IsCompact (S k)) →
 (∀ k Z,Z∈S k → ∃ U:N k,Matrix.trace (Z*(U:M))≠0) →
 ∃ (R:ℕ) (K:∀ k,AddSubgroup (N k)),
 (∀ k,IsCompact (K k:Set (N k)) ∧ IsOpen (K k:Set (N k))) ∧
 (∀ k (U:N k),U∈K k ↔ ∀ i j,‖(U:M) i j‖≤‖π‖^(-(R:ℤ))) ∧
 ∀ k Z,Z∈S k → ∃ U:N k,U∈K k ∧ ψ (Matrix.trace (Z*(U:M)))≠1)) := by
  classical
  intro F _ _ _ _ a r π hπ hπ' M N S ψ hψ _ _ hnon hc hnd
  obtain ⟨y,hy⟩ := hnon
  have hi : 1 < ‖π‖⁻¹ := one_lt_inv₀ hπ |>.mpr hπ'
  let W := fun (k : Fin r) (m : ℕ) =>
    {Z : M | ∃ U : N k, ‖U‖ ≤ (‖π‖⁻¹)^m ∧ ψ (Matrix.trace (Z * (U : M))) ≠ 1}
  have hm (k : Fin r) : Monotone (W k) := by
    rintro i j hij Z ⟨U,hU,h⟩
    exact ⟨U,hU.trans (pow_le_pow_right₀ hi.le hij),h⟩
  have hop (k : Fin r) (m : ℕ) : IsOpen (W k m) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro Z ⟨U,hU,h⟩
    have htr : Continuous (fun A : M => Matrix.trace (A * (U : M))) :=
      (continuous_id.mul_const (U : M)).matrix_trace
    exact Filter.mem_of_superset
      (((hψ {x | x ≠ 1}).preimage htr).mem_nhds h) (fun _ h' => ⟨U,hU,h'⟩)
  have cov (k : Fin r) : S k ⊆ ⋃ m, W k m := by
    intro Z hZ
    obtain ⟨U,hU⟩ := hnd k Z hZ
    let c := y / Matrix.trace (Z * (U : M))
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ‖c • U‖ hi
    refine Set.mem_iUnion.mpr ⟨m,c • U,hm.le,?_⟩
    change ψ (Matrix.trace (Z * (c • (U : M)))) ≠ 1
    rwa [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,div_mul_cancel₀ _ hU]
  choose d hd using fun k => (hc k).elim_directed_cover _ (hop k) (cov k) (hm k).directed_le
  let R := Finset.univ.sup d
  let ρ := (‖π‖⁻¹)^R
  have hρ : 0 < ρ := pow_pos (inv_pos.mpr hπ) _
  let K : ∀ k, AddSubgroup (N k) := fun k =>
    ⟨⟨⟨{U : N k | ‖U‖ ≤ ρ}, by
        intro U V hU hV
        apply (Matrix.norm_le_iff hρ.le).mpr
        intro i j
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((Matrix.norm_le_iff hρ.le).mp hU i j) ((Matrix.norm_le_iff hρ.le).mp hV i j))
      ⟩, by simpa using hρ.le⟩, by
        intro U hU
        exact (norm_neg U).le.trans hU⟩
  refine ⟨R,K,?_,?_,?_⟩
  · intro k
    have hball : (K k : Set (N k)) = Metric.closedBall 0 ρ := by
      ext x
      change ‖x‖ ≤ ρ ↔ _
      rw [Metric.mem_closedBall,dist_zero_right]
    let := FiniteDimensional.proper F (N k)
    refine ⟨hball.symm ▸ isCompact_closedBall _ _,(K k).isOpen_of_mem_nhds (g := 0) ?_⟩
    rw [hball]
    exact Metric.closedBall_mem_nhds _ hρ
  · intro k U
    rw [zpow_neg,zpow_natCast,← inv_pow]
    exact Matrix.norm_le_iff hρ.le
  · intro k Z hZ
    exact hm k (show d k ≤ R from Finset.le_sup (f := d) (Finset.mem_univ k)) (hd k hZ)
end

section
open MeasureTheory in
private theorem hcAv {K M:Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [TopologicalSpace M] (μ:Measure K) [IsProbabilityMeasure μ]
    (h:K → LocallyConstant M ℂ) (hl:IsLocallyConstant h)
    (hs:∀ u,HasCompactSupport (h u:M → ℂ)) (hz:∀ z, (∫ u,h u z ∂μ)=0) :
    ∃ (r:ℕ) (A:Fin r → Set K) (f:Fin r → LocallyConstant M ℂ),
    (∀ i,IsClopen (A i) ∧ HasCompactSupport (f i:M → ℂ)) ∧
    (∀ i j,i≠j → Disjoint (A i) (A j)) ∧ (⋃ i,A i)=Set.univ ∧
    (∀ i u,u∈A i → h u=f i) ∧
    (∑ i,(μ (A i)).toReal)=1 ∧
    (∑ i,((μ (A i)).toReal:ℂ) • f i)=0 ∧
    ∀ W:LocallyConstant M ℂ →ₗ[ℂ] ℂ, Integrable (fun u => W (h u)) μ ∧
    (∫ u,W (h u) ∂μ)=0 := by
  classical
  let := hl.range_finite.fintype
  let r := Fintype.card (Set.range h)
  let E : Fin r ≃ Set.range h := (Fintype.equivFin _).symm
  let f := fun i => (E i).val
  let A := fun i => {u | h u = f i}
  have hc (i) : IsClopen (A i) := hl.isClopen_fiber _
  have hm (i) : MeasurableSet (A i) := (hc i).isOpen.measurableSet
  have hd (i j) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij (E.injective (Subtype.ext ((show h x = f i from hi).symm.trans hj)))
  have hu : (⋃ i, A i)=Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi⟩ := E.surjective ⟨h x,x,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, (congrArg Subtype.val hi).symm⟩
  have avg (W : LocallyConstant M ℂ → ℂ) : Integrable (fun x => W (h x)) μ ∧
      (∫ x,W (h x) ∂μ) = ∑ i, ((μ (A i)).toReal:ℂ)*W (f i) := by
    have hi : Integrable (fun x => W (h x)) μ :=
      (hl.comp W).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨hi,?_⟩
    have H := integral_iUnion_fintype hm (fun i j h => hd i j h) (fun _ => hi.integrableOn)
    rw [hu,Measure.restrict_univ] at H
    rw [H]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_fun (hm i) (g := fun _ => W (f i)) (fun x hx => congrArg W hx),
      setIntegral_const]
    simp [Measure.real,Complex.real_smul]
  have hsum : (∑ i,((μ (A i)).toReal:ℂ) • f i)=0 := by
    ext z
    have eq := (avg (fun d => d z)).2.symm.trans (hz z)
    let ev : LocallyConstant M ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun g => g z, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change ev _ = ev 0
    rw [map_sum, map_zero]
    simp only [map_smul,smul_eq_mul]
    exact eq
  refine ⟨r,A,f,?_,hd,hu,fun _ _ hx => hx,?_,hsum,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := (E i).property
    exact ⟨hc i, by change HasCompactSupport ((E i).val : M → ℂ); rw [← hx]; exact hs x⟩
  · have eq := (avg (fun _ => 1)).2
    simp only [integral_const,probReal_univ,one_smul,mul_one] at eq
    exact_mod_cast eq.symm
  · intro W
    refine ⟨(avg W).1,(avg W).2.trans ?_⟩
    simpa [map_sum] using congrArg W hsum


open scoped Classical in
open MeasureTheory Set in
private theorem hcChi : (∀ (F:Type*) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (N:Submodule F M) (K:AddSubgroup N),
 letI : MeasurableSpace K := borel K
 ∀ (μ:MeasureTheory.Measure K) [μ.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
 (ψ:F → ℂ) (χ:M → LC) (b:LC),
 IsCompact (K:Set N) → HasCompactSupport (b:M → ℂ) →
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) →
 (∀ X Z,χ X Z=ψ (Matrix.trace (Z*X))) →
 (∀ Z∈tsupport (b:M → ℂ),∃ U:K,ψ (Matrix.trace (Z*((U:N):M)))≠1) →
 ∀ X:M, IsLocallyConstant (fun U:K => b*χ (X+((U:N):M))) ∧
 (∀ U:K, HasCompactSupport ((b*χ (X+((U:N):M))) : M → ℂ)) ∧
 (∀ Z:M, (∫ U:K,(b*χ (X+((U:N):M))) Z ∂μ) = 0)) := by
  classical
  intro F _ _ _ a M LC N K μ _ _ ψ χ b _ hb hψ _ hadd hχ hnon X
  let : MeasurableSpace K := borel K
  let g := fun U : K => b * χ (X + ((U:N):M))
  have hb0 (Z:M) (hz : Z ∉ tsupport (b:M → ℂ)) : b Z = 0 := by
    by_contra hn
    exact hz (subset_tsupport b hn)
  refine ⟨?_, fun U => hb.mul_right (f' := (χ (X+((U:N):M)) : M → ℂ)), ?_⟩
  · apply (IsLocallyConstant.iff_exists_open g).2
    intro U
    let p := fun t : M × K => Matrix.trace (t.1 * (X + ((t.2:N):M)))
    have hp : Continuous p := by
      exact (continuous_fst.matrix_mul (continuous_const.add
        ((continuous_snd.subtype_val).subtype_val))).matrix_trace
    let S := {t : M × K | ψ (p t) = ψ (p (t.1,U))}
    have hs : IsOpen S :=
      ((hψ.comp_continuous hp).prodMk
        (hψ.comp_continuous (hp.comp (continuous_fst.prodMk continuous_const))))
        {z : ℂ × ℂ | z.1=z.2}
    have hsub : tsupport (b:M → ℂ) ×ˢ {U} ⊆ S := by
      rintro ⟨Z,V⟩ ⟨_,h⟩
      change V = U at h
      subst V
      rfl
    obtain ⟨A,B,_,hop,ha,hu,hAB⟩ := generalized_tube_lemma hb isCompact_singleton hs hsub
    refine ⟨B,hop,hu rfl,fun V hv => LocallyConstant.ext fun Z => ?_⟩
    change b Z * χ (X+((V:N):M)) Z = b Z * χ (X+((U:N):M)) Z
    by_cases hz : Z ∈ tsupport (b:M → ℂ)
    · rw [hχ, hχ]
      exact congrArg (b Z * ·) (hAB (show (Z,V) ∈ A ×ˢ B from ⟨ha hz,hv⟩))
    · rw [hb0 Z hz, zero_mul, zero_mul]
  · intro Z
    by_cases hz : Z ∈ tsupport (b:M → ℂ)
    · obtain ⟨U,hU⟩ := hnon Z hz
      let f := fun V : K => g V Z
      let c := ψ (Matrix.trace (Z*((U:N):M)))
      have hshift (V : K) : f (U + V) = c * f V := by
        change b Z * χ (X + (((U + V : K):N):M)) Z =
          c * (b Z * χ (X + ((V:N):M)) Z)
        rw [hχ, hχ]
        change b Z * ψ (Matrix.trace (Z * (X + (((U:N):M) + ((V:N):M))))) = _
        rw [add_left_comm, mul_add, Matrix.trace_add, hadd]
        unfold c
        ring
      let : BorelSpace K := ⟨rfl⟩
      have he : (c-1) * (∫ V, f V ∂μ) = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero, ← integral_const_mul]
        simp_rw [← hshift]
        exact integral_add_left_eq_self f U
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hU)
    · change (∫ U:K, b Z * χ (X+((U:N):M)) Z ∂μ) = 0
      simp [hb0 Z hz]


open scoped Classical in
private theorem hcb14p3 : (∀ (F:Type*) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (N:Submodule F M) (K:AddSubgroup N),
 letI : MeasurableSpace K := borel K
 ∀ (μ:MeasureTheory.Measure K) [μ.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
 (ψ:F → ℂ) (χ:M → LC) (b:LC),
 IsCompact (K:Set N) → HasCompactSupport (b:M → ℂ) →
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) →
 (∀ X Z,χ X Z=ψ (Matrix.trace (Z*X))) →
 (∀ Z∈tsupport (b:M → ℂ),∃ U:K,ψ (Matrix.trace (Z*((U:N):M)))≠1) →
 ∀ X:M, ∃ (r:ℕ) (A:Fin r → Set K) (f:Fin r → LC),
 (∀ i,IsClopen (A i) ∧ HasCompactSupport (f i:M → ℂ)) ∧
 (∀ i j,i≠j → Disjoint (A i) (A j)) ∧ (⋃ i,A i)=Set.univ ∧
 (∀ i U,U∈A i → b*χ (X+((U:N):M))=f i) ∧
 (∑ i,(μ (A i)).toReal)=1 ∧
 (∑ i,((μ (A i)).toReal:ℂ) • f i)=0 ∧
 ∀ W:LC →ₗ[ℂ] ℂ,
 MeasureTheory.Integrable (fun U:K => W (b*χ (X+((U:N):M)))) μ ∧
 (∫ U:K,W (b*χ (X+((U:N):M))) ∂μ)=0) := by
  classical
  intro F _ _ _ a M LC N K μ _ _ ψ χ b hk hb hψ hz hadd hχ hnon X
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨hl,hs,hz'⟩ := hcChi F a N K μ ψ χ b hk hb hψ hz hadd hχ hnon X
  exact hcAv μ (fun U:K => b*χ (X+((U:N):M))) hl hs hz'
end

theorem Conjectures.EdgePublic.HcLargeDirectionsAndGlobalZeroAverage : (by
  classical
  exact ((∀ (a r:ℕ) (ray:Fin r → Fin a → ℝ) (active:Finset (Fin r))
 (coef:Fin r → ℝ) (L:ℝ),
 let innerPair := fun (x y:Fin a → ℝ) => ∑ i,∑ j,(x i-x j)*(y i-y j)
 let lam := fun i => ∑ k,coef k*ray k i
 let w := fun i => ∑ k∈active,ray k i
 0≤L → (∀ k,0≤coef k) → (∀ k∈active,L≤coef k) →
 (∀ k l,0 ≤ innerPair (ray k) (ray l)) →
 innerPair lam w≥L*innerPair w w ∧ (0 < innerPair w w → 1≤L → innerPair w w<2*innerPair lam w)) ∧
(∀ (F:Type*) [NontriviallyNormedField F] (a:ℕ) (π:F) (m:ℕ),
 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 ∀ (b:LocallyConstant M ℂ) (lam w:Fin a → ℤ),
 let sq := fun x:Fin a → ℝ => ∑ i,∑ j,(x i-x j)^2
 let ball := fun (y:Fin a → ℤ) (Z:M) =>
   ∀ i j, ‖Z i j‖*‖π‖^((y i-y j:ℤ):ℝ)≤‖π‖^(-(m:ℤ))
 (∀ Z, b Z≠0 → ball 0 Z ∧ ∀ y:Fin a → ℤ,
   sq (fun i => ((lam i-y i:ℤ):ℝ))<sq (fun i => (lam i:ℝ)) → ¬ball y Z) →
 0<sq (fun i => (w i:ℝ)) →
 sq (fun i => (w i:ℝ))<2*(∑ i,∑ j,
   ((lam i-lam j:ℤ):ℝ)*((w i-w j:ℤ):ℝ)) →
 ∀ Z∈tsupport (b:M → ℂ),
 ∃ U:M, (∀ i j,w i≤w j → U i j=0) ∧ Matrix.trace (Z*U)≠0) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [ProperSpace F] [CompleteSpace F]
 [IsUltrametricDist F] (a r:ℕ) (π:F), 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 ∀ (N:Fin r → Submodule F M) (S:Fin r → Set M) (ψ:F → ℂ),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) → (∃ x,ψ x≠1) →
 (∀ k,IsCompact (S k)) →
 (∀ k Z,Z∈S k → ∃ U:N k,Matrix.trace (Z*(U:M))≠0) →
 ∃ (R:ℕ) (K:∀ k,AddSubgroup (N k)),
 (∀ k,IsCompact (K k:Set (N k)) ∧ IsOpen (K k:Set (N k))) ∧
 (∀ k (U:N k),U∈K k ↔ ∀ i j,‖(U:M) i j‖≤‖π‖^(-(R:ℤ))) ∧
 ∀ k Z,Z∈S k → ∃ U:N k,U∈K k ∧ ψ (Matrix.trace (Z*(U:M)))≠1) ∧
∀ (F:Type*) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (N:Submodule F M) (K:AddSubgroup N),
 letI : MeasurableSpace K := borel K
 ∀ (μ:MeasureTheory.Measure K) [μ.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ]
 (ψ:F → ℂ) (χ:M → LC) (b:LC),
 IsCompact (K:Set N) → HasCompactSupport (b:M → ℂ) →
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) →
 (∀ X Z,χ X Z=ψ (Matrix.trace (Z*X))) →
 (∀ Z∈tsupport (b:M → ℂ),∃ U:K,ψ (Matrix.trace (Z*((U:N):M)))≠1) →
 ∀ X:M, ∃ (r:ℕ) (A:Fin r → Set K) (f:Fin r → LC),
 (∀ i,IsClopen (A i) ∧ HasCompactSupport (f i:M → ℂ)) ∧
 (∀ i j,i≠j → Disjoint (A i) (A j)) ∧ (⋃ i,A i)=Set.univ ∧
 (∀ i U,U∈A i → b*χ (X+((U:N):M))=f i) ∧
 (∑ i,(μ (A i)).toReal)=1 ∧
 (∑ i,((μ (A i)).toReal:ℂ) • f i)=0 ∧
 ∀ W:LC →ₗ[ℂ] ℂ,
 MeasureTheory.Integrable (fun U:K => W (b*χ (X+((U:N):M)))) μ ∧
 (∫ U:K,W (b*χ (X+((U:N):M))) ∂μ)=0)) := by
  exact ⟨hcb14p0, hcb14p1, hcb14p2, hcb14p3⟩
