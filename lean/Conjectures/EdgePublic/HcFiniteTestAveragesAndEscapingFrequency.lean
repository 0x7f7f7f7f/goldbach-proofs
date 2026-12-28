import Mathlib

section
open scoped Classical in
private theorem hc45p0 : ((∀ (E:Type*) [AddCommGroup E] [Module ℂ E] (T:Submodule ℂ E)
 (W:T →ₗ[ℂ] ℂ), ∃ W':E →ₗ[ℂ] ℂ, ∀ x:T, W' x.val=W x)) := by
  classical
  intro E _ _ T W
  obtain ⟨g,hg⟩ := W.exists_extend
  exact ⟨g,fun x => DFunLike.congr_fun hg x⟩
end

section
open Set in
private theorem hcChar {F : Type*} [NontriviallyNormedField F] {a : ℕ} (ψ : F → ℂ)
    (χ : Matrix (Fin a) (Fin a) F → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hψ : IsLocallyConstant ψ) (hχ : ∀ X Z, χ X Z = ψ (Matrix.trace (Z * X)))
    (b : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ) (hb : HasCompactSupport (b : _ → ℂ)) :
    IsLocallyConstant (fun X => b * χ X) := by
  let M := Matrix (Fin a) (Fin a) F
  apply (IsLocallyConstant.iff_exists_open _).2
  intro X
  let S := {p : M × M | χ p.2 p.1 = χ X p.1}
  have hs : IsOpen S := by
    have hf : IsLocallyConstant (fun p : M × M => χ p.2 p.1) := by
      simp_rw [hχ]
      exact hψ.comp_continuous (continuous_fst.mul continuous_snd).matrix_trace
    exact (hf.prodMk ((χ X).2.comp_continuous continuous_fst)) {z : ℂ × ℂ | z.1 = z.2}
  have hsub : tsupport (b : M → ℂ) ×ˢ {X} ⊆ S := by
    rintro ⟨Z,Y⟩ ⟨_,h⟩
    obtain rfl : Y = X := h
    exact rfl
  obtain ⟨U,V,_,hv,hu,hX,hUV⟩ := generalized_tube_lemma
    (show IsCompact (tsupport (b : M → ℂ)) from hb) isCompact_singleton hs hsub
  refine ⟨V,hv,hX rfl,fun Y hY => ?_⟩
  ext Z
  change b Z * χ Y Z = b Z * χ X Z
  by_cases hz : b Z = 0
  · simp [hz]
  exact congrArg (b Z * ·) (hUV (show (Z,Y) ∈ U ×ˢ V from ⟨hu (subset_tsupport b hz),hY⟩))

open scoped Classical in
private theorem hc45p1 : ((∀ (F:Type*) [NontriviallyNormedField F] (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 ∀ (ψ:F → ℂ) (χ:M → LocallyConstant M ℂ),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 ∀ b:LocallyConstant M ℂ, HasCompactSupport (b:M → ℂ) →
 ∃ L:AddSubgroup M, IsOpen (L:Set M) ∧
 (∀ X Y, Y∈L → b*χ (X+Y)=b*χ X) ∧
 ∀ C:Set M, IsCompact C →
 ∃ (N:ℕ) (ξ:Fin N → M) (idx:C → Fin N),
 (∀ i, ξ i∈C) ∧ (∀ x:C, b*χ x.val=b*χ (ξ (idx x))) ∧
 ∀ W:LocallyConstant M ℂ →ₗ[ℂ] ℂ,
 IsLocallyConstant (fun X => W (b*χ X)) ∧
 (fun x:C => W (b*χ x.val))=(fun x => W (b*χ (ξ (idx x)))))) := by
  classical
  intro F _ a M ψ χ hψ h0 hadd hχ b hb
  let g := fun X : M => b * χ X
  have hg : IsLocallyConstant g := hcChar ψ χ hψ hχ b hb
  let L : AddSubgroup M :=
    ⟨⟨⟨{Y | ∀ X, g (X + Y) = g X},
      fun {Y Z} hY hZ X => by rw [← add_assoc,hZ,hY]⟩,
      fun X => by rw [add_zero]⟩,
      fun {Y} hY X => by simpa using (hY (X + -Y)).symm⟩
  have ho : IsOpen (L : Set M) := by
    apply L.isOpen_of_mem_nhds (g := 0)
    apply Filter.mem_of_superset ((hg {g 0}).mem_nhds (show (0:M) ∈ g ⁻¹' {g 0} from rfl))
    intro Y hY X
    ext Z
    have hy : b Z * χ Y Z = b Z * χ 0 Z :=
      DFunLike.congr_fun (show g Y = g 0 from hY) Z
    rw [hχ 0, mul_zero,Matrix.trace_zero,h0,mul_one] at hy
    change b Z * χ (X+Y) Z = b Z * χ X Z
    rw [hχ,Matrix.mul_add,Matrix.trace_add,hadd,← hχ,← hχ,mul_comm (χ X Z),← mul_assoc,hy]
  refine ⟨L,ho,fun X _ h => h X,?_⟩
  intro C hC
  let U := fun x : C => g ⁻¹' {g x.val}
  have hcov : C ⊆ ⋃ x : C, U x := fun X hX => Set.mem_iUnion.mpr ⟨⟨X,hX⟩,rfl⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover U (fun x => hg {g x.val}) hcov
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let ξ := fun i : Fin n => (e i).val.val
  have hex (x : C) : ∃ i : Fin n, g x.val = g (ξ i) := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs x.property)
    exact ⟨e.symm ⟨y,hy⟩,by simpa only [ξ,e.apply_symm_apply] using (show g x.val = g y.val from hxy)⟩
  choose idx hidx using hex
  exact ⟨n,ξ,idx,fun i => (e i).val.property,hidx,fun W =>
    ⟨hg.comp W,funext fun x => congrArg W (hidx x)⟩⟩
end

section
open MeasureTheory in
private theorem hcAv45 {K M:Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [TopologicalSpace M] (μ:Measure K) [IsProbabilityMeasure μ]
    (h:K → LocallyConstant M ℂ) (hl:IsLocallyConstant h)
    (hs:∀ u,HasCompactSupport (h u:M → ℂ)) :
    ∃ (r:ℕ) (A:Fin r → Set K) (f:Fin r → LocallyConstant M ℂ),
    (∀ i,IsClopen (A i) ∧ HasCompactSupport (f i:M → ℂ)) ∧
    (∀ i j,i≠j → Disjoint (A i) (A j)) ∧ (⋃ i,A i)=Set.univ ∧
    (∀ i u,u∈A i → h u=f i) ∧
    (∑ i,(μ (A i)).toReal)=1 ∧
    ∀ W:LocallyConstant M ℂ →ₗ[ℂ] ℂ, Integrable (fun u => W (h u)) μ ∧
    (∫ u,W (h u) ∂μ)=∑ i, ((μ (A i)).toReal:ℂ)*W (f i) := by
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
  refine ⟨r,A,f,?_,hd,hu,fun _ _ hx => hx,?_,fun W => avg W⟩
  · intro i
    obtain ⟨x,hx⟩ := (E i).property
    exact ⟨hc i, by change HasCompactSupport ((E i).val : M → ℂ); rw [← hx]; exact hs x⟩
  · have eq := (avg (fun _ => 1)).2
    simp only [integral_const,probReal_univ,one_smul,mul_one] at eq
    exact_mod_cast eq.symm


open scoped Classical in
private theorem hc45p2 : ((∀ (F I:Type*) [NontriviallyNormedField F] (a:ℕ)
 [TopologicalSpace I] [CompactSpace I] [MeasurableSpace I] [BorelSpace I],
 let M := Matrix (Fin a) (Fin a) F
 ∀ (ψ:F → ℂ) (χ:M → LocallyConstant M ℂ)
 (ρ:I → Mˣ) (μ:MeasureTheory.Measure I) [MeasureTheory.IsProbabilityMeasure μ],
 Continuous ρ → IsLocallyConstant ψ →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 ∀ (b:LocallyConstant M ℂ) (X:M), HasCompactSupport (b:M → ℂ) →
 ∃ (N:ℕ) (A:Fin N → Set I) (f:Fin N → LocallyConstant M ℂ),
 (∀ i, IsClopen (A i) ∧ HasCompactSupport (f i:M → ℂ)) ∧
 (∀ i j, i≠j → Disjoint (A i) (A j)) ∧ (⋃ i,A i)=Set.univ ∧
 (∀ i k, k∈A i → b*χ ((↑(ρ k)⁻¹:M)*X*(ρ k:M))=f i) ∧
 (∑ i,(μ (A i)).toReal)=1 ∧
 ∀ W:LocallyConstant M ℂ →ₗ[ℂ] ℂ,
 MeasureTheory.Integrable (fun k => W (b*χ ((↑(ρ k)⁻¹:M)*X*(ρ k:M)))) μ ∧
 MeasureTheory.integral μ (fun k => W (b*χ ((↑(ρ k)⁻¹:M)*X*(ρ k:M)))) =
   ∑ i, ((μ (A i)).toReal:ℂ)*W (f i))) := by
  classical
  intro F I _ a _ _ _ _ M ψ χ ρ μ _ hr hψ hχ b X hb
  let U := fun k:I => (↑(ρ k)⁻¹:M)*X*(ρ k:M)
  have hU : Continuous U := by unfold U; fun_prop
  exact hcAv45 μ (fun k => b*χ (U k)) ((hcChar ψ χ hψ hχ b hb).comp_continuous hU)
    (fun k => hb.mul_right (f' := (χ (U k) : M → ℂ)))
end

section
open MeasureTheory in
open scoped Classical in
private theorem hc45p3 : ((∀ (F I V:Type*) [NontriviallyNormedField F] (a:ℕ)
 [Group I] [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]
 [MeasurableSpace I] [BorelSpace I] [Fintype V],
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (ψ:F → ℂ) (χ:M → LC) (pull:Mˣ → LC →ₗ[ℂ] LC)
 (ρ:I →* Mˣ) (μ:MeasureTheory.Measure I) [MeasureTheory.IsProbabilityMeasure μ],
 Continuous ρ → IsLocallyConstant ψ →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 (∀ g f Z, pull g f Z=f ((g:M)*Z*(↑g⁻¹:M))) →
 (∀ u:I, MeasureTheory.Measure.map (fun k:I => k*u) μ=μ) →
 ∀ (W:LC →ₗ[ℂ] ℂ) (b tpl:V → LC) (g t:V → Mˣ) (iv:V → I),
 (∀ h (f : LC), HasCompactSupport (f : M → ℂ) → W (pull h f)=W f) →
 (∀ v, HasCompactSupport (tpl v:M → ℂ)) →
 (∀ v Z, b v Z=tpl v ((↑(g v)⁻¹:M)*Z*(g v:M))) →
 (∀ v, g v=ρ (iv v)*t v) →
 let q := ∑ v,b v
 (∀ k, pull (ρ k) q=q) →
 ∀ X:M, W (q*χ X)=∑ v, MeasureTheory.integral μ
   (fun k => W (tpl v*χ ((↑(t v)⁻¹:M)*(↑(ρ k)⁻¹:M)*X*(ρ k:M)*(t v:M)))))) := by
  classical
  intro F I V _ a _ _ _ _ _ _ _ M LC ψ χ pull ρ μ _ hρ hψ hχ hp hμ
    W b tpl g t iv hW hc hb hg q hq X
  let D := fun (j : Mˣ) (Z : M) => (↑j⁻¹:M) * Z * (j:M)
  let f := fun v k => W (tpl v * χ (D (ρ k*t v) X))
  have cf (v : V) : Continuous (f v) := by
    have hl := hcChar ψ χ hψ hχ (tpl v) (hc v)
    have cj : Continuous (fun k => ρ k*t v) := hρ.mul continuous_const
    have cd : Continuous (fun k => D (ρ k*t v) X) :=
      ((Units.continuous_coe_inv.comp cj).mul continuous_const).mul
        (Units.continuous_val.comp cj)
    exact ((hl.comp_continuous cd).comp W).continuous
  have hf (k : I) : W (q*χ X) = ∑ v, f v (k * iv v) := by
    let j := fun v => ρ (k * iv v) * t v
    have hj (v : V) : j v = ρ k * g v := by
      unfold j
      rw [map_mul,hg,mul_assoc]
    have hd (v : V) (Z : M) : χ (D (j v) X) (D (j v) Z) = χ X Z := by
      rw [hχ,hχ]
      have hh : D (j v) Z * D (j v) X = D (j v) (Z*X) := by
        simp only [D,mul_assoc,Units.mul_inv_cancel_left]
      rw [hh]
      unfold D
      rw [Matrix.trace_units_conj']
    have hr : q*χ X = ∑ v, pull (j v)⁻¹ (tpl v * χ (D (j v) X)) := by
      rw [← hq k⁻¹]
      unfold q
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      apply LocallyConstant.ext
      intro Z
      change pull (ρ k⁻¹) (b v) Z * χ X Z = _
      rw [hp,hp,inv_inv,hb]
      change tpl v _ * χ X Z = tpl v (D (j v) Z) * χ (D (j v) X) (D (j v) Z)
      rw [hd,hj]
      simp only [D,map_inv,inv_inv,mul_inv_rev,Units.val_mul,mul_assoc]
    rw [hr,map_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact hW _ _ ((hc v).mul_right (f' := (χ (D (j v) X) : M → ℂ)))
  have hi (v : V) : Integrable (fun k => f v (k * iv v)) μ := by
    apply integrableOn_univ.mp
    exact ((cf v).comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ
  calc
    _ = ∫ k, ∑ v, f v (k * iv v) ∂μ := by simp_rw [← hf]; simp
    _ = ∑ v, ∫ k, f v (k * iv v) ∂μ :=
      integral_finsetSum Finset.univ (fun v _ => hi v)
    _ = ∑ v, ∫ k, f v k ∂μ := by
      apply Finset.sum_congr rfl
      intro v _
      have hm : Measurable (fun k : I => k * iv v) :=
        (continuous_id.mul continuous_const).measurable
      rw [← integral_map hm.aemeasurable (cf v).aestronglyMeasurable,hμ]
    _ = _ := by simp only [f,D,mul_inv_rev,Units.val_mul,mul_assoc]
end

section
private theorem hcNil {F:Type*} [NontriviallyNormedField F] {a:ℕ}
    (E:Matrix (Fin a) (Fin a) F) (w:Fin a → ℤ) (hw:∀ u v, E u v≠0 → w v<w u) :
    E^a=0 ∧ Matrix.trace E=0 := by
  classical
  let S (i:Fin a) := Finset.univ.filter fun t => w t < w i
  have count (k:ℕ) (i j:Fin a) (h:(E^k) i j≠0) : k≤(S i).card := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hti := hw i t (left_ne_zero_of_mul ht)
      have hsub : S t ⊂ S i := by
        refine ⟨fun u hu => ?_,fun hbad => ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hu).2 hti⟩
        · have hh := hbad (show t ∈ S i from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hti⟩)
          exact lt_irrefl _ (Finset.mem_filter.mp hh).2
      exact Nat.succ_le_of_lt ((ih t (right_ne_zero_of_mul ht)).trans_lt (Finset.card_lt_card hsub))
  constructor
  · ext i j
    by_contra h
    have hh := count a i j h
    have hsub : S i ⊂ Finset.univ := by
      apply Finset.ssubset_univ_iff.mpr
      intro hi
      have hmem : i∈S i := hi.symm ▸ Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hlt : (S i).card < a := by simpa using Finset.card_lt_card hsub
    exact Nat.not_lt_of_le hh hlt
  · exact Finset.sum_eq_zero fun i _ => by
      change E i i = 0
      exact by_contra fun hi => lt_irrefl _ (hw i i hi)

open Filter in
set_option maxHeartbeats 550000 in

open scoped Classical in
private theorem hc45p4 : ((∀ (F:Type*) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 (a r:ℕ) (π:F), 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 ∀ (X:ℕ → M) (lam:ℕ → Fin a → ℤ) (s:ℕ → Fin r) (f:Fin r → M → ℂ) (B:ℝ),
 Filter.Tendsto (fun j => ‖fun i l : Fin a => X j i l‖) Filter.atTop Filter.atTop →
 (∀ j, f (s j) (X j)≠0) →
 (∀ j i l, ‖π^(lam j i-lam j l)*X j i l‖≤B) →
 ∃ (i:Fin r) (σ:ℕ → ℕ) (c:ℕ → Fˣ) (E:M) (w:Fin a → ℤ),
 StrictMono σ ∧ (∀ j,s (σ j)=i ∧ f i (X (σ j))≠0) ∧
 Filter.Tendsto (fun j => ‖(c j:F)‖) Filter.atTop (nhds 0) ∧
 Filter.Tendsto (fun j => (c j:F) • X (σ j)) Filter.atTop (nhds E) ∧ E≠0 ∧
 (∀ u v, E u v≠0 → Filter.Tendsto (fun j => lam (σ j) u-lam (σ j) v)
   Filter.atTop Filter.atTop) ∧
 (∀ u v, E u v≠0 → w v<w u) ∧ E^a=0 ∧ Matrix.trace E=0 ∧
 ∀ j (y:Fin a → ℝ) (v:Fin a → F) u,
 ‖π^(lam j u)*v u‖*‖π‖^(y u-(lam j u:ℝ))=‖v u‖*‖π‖^(y u))) := by
  classical
  intro F _ _ _ a r π hπ hπ' M X lam s f B hX hf hB
  let Z (j : ℕ) : Fin a → Fin a → F := fun u v => X j u v
  obtain ⟨i, τ, hτ, hi⟩ := CompactSpace.tendsto_subseq s
  have h1 : ∀ᶠ j in atTop, s (τ j) = i :=
    hi.eventually (show ∀ᶠ b in nhds i, b = i from
      (isOpen_discrete ({i} : Set (Fin r))).mem_nhds (Set.mem_singleton i))
  have h2 : ∀ᶠ j in atTop, 0 < ‖Z (τ j)‖ :=
    (hX.comp hτ.tendsto_atTop).eventually (eventually_gt_atTop 0)
  obtain ⟨ρ,hρ,hρ'⟩ := extraction_of_eventually_atTop (h1.and h2)
  let φ := τ ∘ ρ
  have hφ : StrictMono φ := hτ.comp hρ
  have hπi : 1 < ‖π⁻¹‖ := by rw [norm_inv]; exact one_lt_inv₀ hπ |>.mpr hπ'
  choose d hd hu hl _ using fun j =>
    rescale_to_shell hπi (show (0:ℝ) < 1 from zero_lt_one)
      (show Z (φ j) ≠ 0 from norm_pos_iff.mp (hρ' j).2)
  let W := fun j => d j • Z (φ j)
  obtain ⟨E,_,ψ,hψ,hE⟩ := (isCompact_closedBall (0 : Fin a → Fin a → F) 1).tendsto_subseq
    (x := W) (fun j => by rw [Metric.mem_closedBall,dist_zero_right]; exact (hu j).le)
  let σ := φ ∘ ψ
  let c : ℕ → Fˣ := fun j => Units.mk0 (d (ψ j)) (hd (ψ j))
  have hσ : StrictMono σ := hφ.comp hψ
  have hEpos : 0 < ‖E‖ := (div_pos zero_lt_one (zero_lt_one.trans hπi)).trans_le
    (ge_of_tendsto hE.norm (Eventually.of_forall fun j => hl (ψ j)))
  have hc : Tendsto (fun j => ‖(c j:F)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun j => norm_nonneg _) (g := fun j => ‖Z (σ j)‖⁻¹)
      (fun j => ?_) (tendsto_inv_atTop_zero.comp (hX.comp hσ.tendsto_atTop))
    rw [← one_div,le_div_iff₀ (show 0 < ‖Z (σ j)‖ from (hρ' (ψ j)).2),← norm_smul]
    exact (hu (ψ j)).le
  have hlim (u v : Fin a) (h : E u v ≠ 0) :
      Tendsto (fun j => lam (σ j) u - lam (σ j) v) atTop atTop := by
    have hentry : Tendsto (fun j => (c j:F) * X (σ j) u v) atTop (nhds (E u v)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hE u) v)
    refine tendsto_atTop.2 fun k => ?_
    have ht := (hc.mul_const B).eventually_lt (hentry.norm.const_mul (‖π‖ ^ k))
      (by rw [zero_mul]; exact mul_pos (zpow_pos hπ _) (norm_pos_iff.mpr h))
    filter_upwards [ht] with j hj
    by_contra! hlt
    refine (not_le.mpr hj) ?_
    calc
      _ ≤ ‖π‖ ^ (lam (σ j) u - lam (σ j) v) * ‖(c j:F) * X (σ j) u v‖ :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hπ hπ'.le hlt.le)
          (norm_nonneg _)
      _ = ‖(c j:F)‖ * ‖π^(lam (σ j) u-lam (σ j) v)*X (σ j) u v‖ := by
        rw [norm_mul,norm_mul,norm_zpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ _ _) (norm_nonneg _)
  have hgood : ∀ᶠ j in atTop, ∀ u v, E u v ≠ 0 → lam (σ j) v < lam (σ j) u := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases h : E u v ≠ 0
    · exact ((hlim u v h).eventually (eventually_gt_atTop 0)).mono
        fun j hj _ => sub_pos.mp hj
    · exact Eventually.of_forall fun j he => (h he).elim
  obtain ⟨j,hj⟩ := hgood.exists
  have hn := hcNil (Matrix.of E) (lam (σ j)) hj
  refine ⟨i,σ,c,Matrix.of E,lam (σ j),hσ,?_,hc,hE,?_,hlim,hj,hn.1,hn.2,?_⟩
  · intro n
    have he : s (σ n) = i := (hρ' (ψ n)).1
    exact ⟨he,he ▸ hf (σ n)⟩
  · exact norm_pos_iff.mp hEpos
  · intro n y v u
    rw [norm_mul,norm_zpow,← Real.rpow_intCast,mul_comm _ ‖v u‖,mul_assoc,
      ← Real.rpow_add hπ,show (lam n u : ℝ) + (y u - (lam n u : ℝ)) = y u by ring]
end

theorem Conjectures.EdgePublic.HcFiniteTestAveragesAndEscapingFrequency : (by
  classical
  exact ((∀ (E:Type*) [AddCommGroup E] [Module ℂ E] (T:Submodule ℂ E)
 (W:T →ₗ[ℂ] ℂ), ∃ W':E →ₗ[ℂ] ℂ, ∀ x:T, W' x.val=W x) ∧
(∀ (F:Type*) [NontriviallyNormedField F] (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 ∀ (ψ:F → ℂ) (χ:M → LocallyConstant M ℂ),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 ∀ b:LocallyConstant M ℂ, HasCompactSupport (b:M → ℂ) →
 ∃ L:AddSubgroup M, IsOpen (L:Set M) ∧
 (∀ X Y, Y∈L → b*χ (X+Y)=b*χ X) ∧
 ∀ C:Set M, IsCompact C →
 ∃ (N:ℕ) (ξ:Fin N → M) (idx:C → Fin N),
 (∀ i, ξ i∈C) ∧ (∀ x:C, b*χ x.val=b*χ (ξ (idx x))) ∧
 ∀ W:LocallyConstant M ℂ →ₗ[ℂ] ℂ,
 IsLocallyConstant (fun X => W (b*χ X)) ∧
 (fun x:C => W (b*χ x.val))=(fun x => W (b*χ (ξ (idx x))))) ∧
(∀ (F I:Type*) [NontriviallyNormedField F] (a:ℕ)
 [TopologicalSpace I] [CompactSpace I] [MeasurableSpace I] [BorelSpace I],
 let M := Matrix (Fin a) (Fin a) F
 ∀ (ψ:F → ℂ) (χ:M → LocallyConstant M ℂ)
 (ρ:I → Mˣ) (μ:MeasureTheory.Measure I) [MeasureTheory.IsProbabilityMeasure μ],
 Continuous ρ → IsLocallyConstant ψ →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 ∀ (b:LocallyConstant M ℂ) (X:M), HasCompactSupport (b:M → ℂ) →
 ∃ (N:ℕ) (A:Fin N → Set I) (f:Fin N → LocallyConstant M ℂ),
 (∀ i, IsClopen (A i) ∧ HasCompactSupport (f i:M → ℂ)) ∧
 (∀ i j, i≠j → Disjoint (A i) (A j)) ∧ (⋃ i,A i)=Set.univ ∧
 (∀ i k, k∈A i → b*χ ((↑(ρ k)⁻¹:M)*X*(ρ k:M))=f i) ∧
 (∑ i,(μ (A i)).toReal)=1 ∧
 ∀ W:LocallyConstant M ℂ →ₗ[ℂ] ℂ,
 MeasureTheory.Integrable (fun k => W (b*χ ((↑(ρ k)⁻¹:M)*X*(ρ k:M)))) μ ∧
 MeasureTheory.integral μ (fun k => W (b*χ ((↑(ρ k)⁻¹:M)*X*(ρ k:M)))) =
   ∑ i, ((μ (A i)).toReal:ℂ)*W (f i)) ∧
(∀ (F I V:Type*) [NontriviallyNormedField F] (a:ℕ)
 [Group I] [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]
 [MeasurableSpace I] [BorelSpace I] [Fintype V],
 let M := Matrix (Fin a) (Fin a) F
 let LC := LocallyConstant M ℂ
 ∀ (ψ:F → ℂ) (χ:M → LC) (pull:Mˣ → LC →ₗ[ℂ] LC)
 (ρ:I →* Mˣ) (μ:MeasureTheory.Measure I) [MeasureTheory.IsProbabilityMeasure μ],
 Continuous ρ → IsLocallyConstant ψ →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 (∀ g f Z, pull g f Z=f ((g:M)*Z*(↑g⁻¹:M))) →
 (∀ u:I, MeasureTheory.Measure.map (fun k:I => k*u) μ=μ) →
 ∀ (W:LC →ₗ[ℂ] ℂ) (b tpl:V → LC) (g t:V → Mˣ) (iv:V → I),
 (∀ h (f : LC), HasCompactSupport (f : M → ℂ) → W (pull h f)=W f) →
 (∀ v, HasCompactSupport (tpl v:M → ℂ)) →
 (∀ v Z, b v Z=tpl v ((↑(g v)⁻¹:M)*Z*(g v:M))) →
 (∀ v, g v=ρ (iv v)*t v) →
 let q := ∑ v,b v
 (∀ k, pull (ρ k) q=q) →
 ∀ X:M, W (q*χ X)=∑ v, MeasureTheory.integral μ
   (fun k => W (tpl v*χ ((↑(t v)⁻¹:M)*(↑(ρ k)⁻¹:M)*X*(ρ k:M)*(t v:M))))) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 (a r:ℕ) (π:F), 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 ∀ (X:ℕ → M) (lam:ℕ → Fin a → ℤ) (s:ℕ → Fin r) (f:Fin r → M → ℂ) (B:ℝ),
 Filter.Tendsto (fun j => ‖fun i l : Fin a => X j i l‖) Filter.atTop Filter.atTop →
 (∀ j, f (s j) (X j)≠0) →
 (∀ j i l, ‖π^(lam j i-lam j l)*X j i l‖≤B) →
 ∃ (i:Fin r) (σ:ℕ → ℕ) (c:ℕ → Fˣ) (E:M) (w:Fin a → ℤ),
 StrictMono σ ∧ (∀ j,s (σ j)=i ∧ f i (X (σ j))≠0) ∧
 Filter.Tendsto (fun j => ‖(c j:F)‖) Filter.atTop (nhds 0) ∧
 Filter.Tendsto (fun j => (c j:F) • X (σ j)) Filter.atTop (nhds E) ∧ E≠0 ∧
 (∀ u v, E u v≠0 → Filter.Tendsto (fun j => lam (σ j) u-lam (σ j) v)
   Filter.atTop Filter.atTop) ∧
 (∀ u v, E u v≠0 → w v<w u) ∧ E^a=0 ∧ Matrix.trace E=0 ∧
 ∀ j (y:Fin a → ℝ) (v:Fin a → F) u,
 ‖π^(lam j u)*v u‖*‖π‖^(y u-(lam j u:ℝ))=‖v u‖*‖π‖^(y u)))) := by
  exact ⟨hc45p0, hc45p1, hc45p2, hc45p3, hc45p4⟩
