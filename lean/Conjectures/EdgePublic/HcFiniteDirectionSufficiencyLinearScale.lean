import Mathlib

open Filter Topology

private theorem scaleSubset {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    (π : F) (C : AddSubgroup E) (h : ∀ X ∈ C, π • X ∈ C) {i j : ℕ} (hij : i ≤ j) :
    (fun X : E => π^j • X) '' (C:Set E) ⊆ (fun X : E => π^i • X) '' (C:Set E) := by
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  have mem : π^n • X ∈ C := by
    induction n with
    | zero => simpa using hX
    | succ n ih => rw [pow_succ',mul_smul]; exact h _ ih
  exact ⟨_,mem,by dsimp only; rw [pow_add,mul_smul]⟩

set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcFiniteDirectionSufficiencyLinearScale : (by
  classical
  exact ((∀ (F E G J:Type) [NontriviallyNormedField F] [ProperSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [Group G]
 (π:F) (d r m:ℕ) (e:E ≃L[F] (Fin r → F)) (β:Fin r → Fin d → ℤ)
 (t:(Fin d → ℤ) → E ≃ₗ[F] E) (ad:G →* (E ≃ₗ[F] E))
 (T:Submodule ℂ (LocallyConstant E ℂ)) (pull:G → T ≃ₗ[ℂ] T)
 (dil:ℕ → T →ₗ[ℂ] T) (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
 (b:Fin m → T) (osc:Fin m → F → E → T)
 (C:Set E) (lam:J → Fin d → ℤ) (v:J → Fin m),
 0<‖π‖ → ‖π‖<1 → IsCompact C →
 (∀ g f X,(pull g f).val X=f.val (ad g X)) →
 (∀ k f X,(dil k f).val X=f.val (π^k • X)) →
 (∀ i z ξ X,(osc i z ξ).val X=(b i).val X*ψ (z*B X ξ)) →
 (∀ l X i,e (t l X) i=π^(∑ z,β i z*l z)*e X i) →
 let y:=fun (j:J) (X:E) => (t (lam j)).symm X
 (∃ R:ℝ,∀ (k:ℕ) (j:J) X,X∈C → ∀ W:T →ₗ[ℂ] ℂ,
   (∀ g f,W (pull g f)=W f) →
   W (dil k (osc (v j) (π^(-(k:ℤ))) (y j X)))≠0 → ‖y j X‖≤R) →
 (∀ (a k:ℕ → ℕ) (j:ℕ → J) (X:ℕ → E),
   (∀ n,a n≤k n ∧ X n∈C) →
   Filter.Tendsto (fun n => ‖y (j n) (X n)‖) Filter.atTop Filter.atTop →
   ∃ (s:ℕ → ℕ) (c:ℕ → F) (E₀:E),StrictMono s ∧ (∀ n,c n≠0) ∧ E₀≠0 ∧
   Filter.Tendsto (fun n => ‖c n‖) Filter.atTop (nhds 0) ∧
   Filter.Tendsto (fun n => c n • y (j (s n)) (X (s n))) Filter.atTop (nhds E₀) ∧
   Filter.Tendsto (fun n => ‖π^((a (s n):ℤ)-(k (s n):ℤ))/c n‖)
     Filter.atTop Filter.atTop ∧
   ∀ i,e E₀ i≠0 → Filter.Tendsto (fun n => ∑ z,β i z*lam (j (s n)) z)
     Filter.atTop Filter.atTop) ∧
 ∃ R:ℝ,∀ (a k:ℕ),a≤k → ∀ j X,X∈C → ∀ W:T →ₗ[ℂ] ℂ,
 (∀ g f,W (pull g f)=W f) →
 W (dil k (osc (v j) (π^((a:ℤ)-(k:ℤ))) (y j X)))≠0 → ‖y j X‖≤R) ∧
(∀ (F E J:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [MeasurableSpace E] [BorelSpace E]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (π:F) (m:ℕ)
 (ψ:F → ℂ) (B:E →ₗ[F] E →ₗ[F] F) (N:Set E)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
 (TW D:T →ₗ[ℂ] ℂ) (b:Fin m → T) (wave:T → ℕ → E → T)
 (src:ℕ → Fin m → E → T) (jac:ℕ → ℂ)
 (amp:AddSubgroup E → T) (M C:AddSubgroup E) (K:Set E)
 (v:J → Fin m) (y:J → E ≃ₗ[F] E)
 (U:ℕ → Set E) (cut:ℕ → T →ₗ[ℂ] T)
 (piece:ℕ → J → Set E) (term:ℕ → J → T → T)
 (R:Submodule ℂ (T →ₗ[ℂ] ℂ)) (r:ℕ) (orb:Fin r → MeasureTheory.Measure E),
 0<‖π‖ → ‖π‖<1 → IsCompact K →
 IsOpen (M:Set E) → IsCompact (M:Set E) →
 IsOpen (C:Set E) → IsCompact (C:Set E) → (∀ X∈C,π • X∈C) →
 (∀ a,a∈T ↔ HasCompactSupport (a:E → ℂ)) →
 (∀ f ξ,(ft f).val ξ=∫ X,f.val X*ψ (B X ξ) ∂μ) →
 (∀ f k z X,(wave f k z).val X=f.val X*ψ (π^(-(k:ℤ))*B z X)) →
 (∀ k i ξ X,(src k i ξ).val X=(b i).val (π^k • X)*ψ (B X ξ)) →
 (∀ i,tsupport ((ft.symm (b i)).val:E → ℂ)⊆M) →
 (∀ k i ξ X,(ft.symm (src k i ξ)).val X=
   jac k*(ft.symm (b i)).val (π^(-(k:ℤ)) • (X-ξ))) →
 (∀ Ω:AddSubgroup E,IsOpen (Ω:Set E) → IsCompact (Ω:Set E) → ∀ X,
   (X∈Ω → (amp Ω).val X=1) ∧ (X∉Ω → (amp Ω).val X=0)) →
 (∀ Ω:AddSubgroup E,IsOpen (Ω:Set E) → IsCompact (Ω:Set E) → ∀ k i ξ,
   tsupport ((ft.symm (src k i ξ)).val:E → ℂ)⊆Ω →
   ∃ (n:ℕ) (c:Fin n → ℂ) (z:Fin n → E),
     (∀ l,z l∈Neg.neg '' tsupport ((b i).val:E → ℂ)) ∧
     ft.symm (src k i ξ)=∑ l,c l • wave (amp Ω) k (z l)) →
 let L:=⋃ i,Neg.neg '' tsupport ((b i).val:E → ℂ)
 Disjoint L N → (∀ i,orb i (Nᶜ)=0) →
 (∀ ξ₀∈L,∃ Ω V:Set E,IsOpen Ω ∧ 0∈Ω ∧ IsOpen V ∧ ξ₀∈V ∧
   ∀ a:T,tsupport (a.val:E → ℂ)⊆Ω →
     ∃ k₀:ℕ,∀ k≥k₀,∀ ξ∈V,D (wave a k ξ)=0) →
 (∀ a,D a=TW (ft a)) →
 (∀ (a k:ℕ),a≤k → ∀ j X,X∈C →
   TW (src k (v j) (π^a • y j X))≠0 → y j X∈K) →
 Monotone U → (∀ k,IsOpen (U k) ∧ IsClosed (U k)) → (⋃ k,U k)=Set.univ →
 (∀ k f X,(X∈U k → (cut k f).val X=f.val X) ∧
   (X∉U k → (cut k f).val X=0)) →
 (∀ k,LocallyFinite (piece k)) →
 (∀ k (f:T) (S:Finset J),
   (∀ j,¬Disjoint (piece k j) (tsupport ((ft f).val:E → ℂ)) → j∈S) →
   cut (k+1) (ft f)-cut k (ft f)=∑ j∈S,term k j f) →
 (∀ k j f,TW (term k j f)=∫ X,f.val X*TW (src k (v j) (y j X)) ∂μ) →
 (∀ V∈R,∃ c:Fin r → ℂ,∀ f:T,V f=∑ i,c i*(∫ X,f.val X ∂orb i)) →
 (∀ k,∃ s:ℕ,∃ V∈R,∀ f:T,tsupport (f.val:E → ℂ)⊆(fun X:E => π^s • X) '' C →
   V (ft f)=TW (cut k (ft f))) →
 ∃ (a k₀:ℕ) (Ω:AddSubgroup E),IsOpen (Ω:Set E) ∧ IsCompact (Ω:Set E) ∧
 a≤k₀ ∧ (fun X:E => π^a • X) '' K⊆Ω ∧
 (∀ k≥a,(fun X:E => π^k • X) '' M⊆Ω) ∧
 (∀ k≥k₀,∀ j X,X∈C → TW (src k (v j) (π^a • y j X))=0) ∧
 (∀ k≥k₀,∀ f:T,tsupport (f.val:E → ℂ)⊆(fun X:E => π^a • X) '' C →
   TW (cut k (ft f))=D f) ∧
 ∃ (s:ℕ) (c:Fin r → ℂ),∀ f:T,
   tsupport (f.val:E → ℂ)⊆(fun X:E => π^s • X) '' C →
   D f=∑ i,c i*(∫ X,(ft f).val X ∂orb i)) ∧
∀ (F E A:Type) [Field F] [TopologicalSpace E] [AddCommGroup E] [Module F E]
 [MeasurableSpace E] (π:F) (C:AddSubgroup E)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
 (cut:ℕ → T →ₗ[ℂ] T) (TW D:ℕ → A → T →ₗ[ℂ] ℂ)
 (R:Submodule ℂ (T →ₗ[ℂ] ℂ)) (r:ℕ) (orb:Fin r → MeasureTheory.Measure E)
 (a c s:ℕ),
 π≠0 → (∀ X∈C,π • X∈C) →
 (∀ m w f,D m w f=TW m w (ft f)) →
 (∀ m w k,m+c<k → ∀ f:T,
   tsupport (f.val:E → ℂ)⊆(fun X:E => π^a • X) '' C →
   TW m w (cut k (ft f))=D m w f) →
 (∀ V∈R,∃ b:Fin r → ℂ,∀ f:T,V f=∑ i,b i*(∫ X,f.val X ∂orb i)) →
 (∀ m w k,∃ V∈R,∀ f:T,
   tsupport (f.val:E → ℂ)⊆(fun X:E => π^(k+s) • X) '' C →
   V (ft f)=TW m w (cut k (ft f))) →
 ∀ m w,∃ b:Fin r → ℂ,∀ f:T,
   tsupport (f.val:E → ℂ)⊆(fun X:E => π^(m+(a+c+s+1)) • X) '' C →
   D m w f=∑ i,b i*(∫ X,(ft f).val X ∂orb i))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F E G J _ _ _ _ _ _ π d r m e β t ad T pull dil B ψ b osc C lam v hp h1 hC hP hd ho ht y hR
    have pn := norm_pos_iff.mp hp
    constructor
    · intro a k j X h hy
      let u := fun n => y (j n) (X n)
      have hn : Tendsto (fun n => ‖u n‖) atTop atTop := hy
      let := FiniteDimensional.proper F E
      have pick (n : ℕ) : ∃ c : F, c ≠ 0 ∧ ‖c • u n‖ ≤ 1 ∧
          (u n ≠ 0 → ‖π‖ ≤ ‖c • u n‖) := by
        by_cases hu : u n = 0
        · exact ⟨1, one_ne_zero, by simp [hu], fun h => (h hu).elim⟩
        obtain ⟨c,hc,hlt,hge,_⟩ := rescale_to_shell
          (show 1 < ‖π⁻¹‖ by rw [norm_inv]; exact one_lt_inv₀ hp |>.mpr h1)
          (show (0:ℝ) < 1 by norm_num) hu
        exact ⟨c,hc,hlt.le,fun _ => by simpa using hge⟩
      choose c hc hle hlo using pick
      have cz : Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (hn.const_div_atTop 1) (Eventually.of_forall fun n => norm_nonneg _) ?_
        filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hn'
        exact (le_div_iff₀ hn').mpr (by rw [← norm_smul]; exact hle n)
      obtain ⟨x,_,p,hp',hX⟩ := hC.tendsto_subseq (x := X) fun n => (h n).2
      obtain ⟨z,_,q,hq,hz⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
        (x := fun n => c (p n) • u (p n)) (fun n => by simpa [Metric.mem_closedBall] using hle (p n))
      let s := p ∘ q
      have hs := hp'.comp hq
      have cs := cz.comp hs.tendsto_atTop
      have hzn : ‖π‖ ≤ ‖z‖ := by
        apply ge_of_tendsto hz.norm
        filter_upwards [(hn.comp hs.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn'
        exact hlo (s n) (norm_pos_iff.mp hn')
      refine ⟨s,c ∘ s,z,hs,fun n => hc _,norm_pos_iff.mp (hp.trans_le hzn),cs,hz,?_,?_⟩
      · have hi : Tendsto (fun n => ‖c (s n)‖⁻¹) atTop atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
            ⟨cs,Eventually.of_forall fun n => norm_pos_iff.mpr (hc (s n))⟩)
        apply tendsto_atTop_mono _ hi
        intro n
        rw [norm_div, norm_zpow, ← one_div]
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        simpa using zpow_right_anti₀ hp h1.le
          (show (a (s n):ℤ) - k (s n) ≤ 0 by exact sub_nonpos.mpr (by exact_mod_cast (h _).1))
      · intro i hi
        have he : Continuous (fun w => e w i) := (continuous_apply i).comp e.continuous
        have hz' : Tendsto (fun n => e (c (s n) • u (s n)) i) atTop (𝓝 (e z i)) :=
          (he.tendsto _).comp hz
        have cx : Tendsto (fun n => c (s n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr cs
        have hx : Tendsto (fun n => e (X (s n)) i) atTop (𝓝 (e x i)) :=
          (he.tendsto _).comp (hX.comp hq.tendsto_atTop)
        have hh := (cx.mul hx).norm
        rw [zero_mul,norm_zero] at hh
        apply tendsto_atTop.2
        intro l
        have hh' := (tendsto_const_nhds (x := ‖π‖^l)).mul hz'.norm
        filter_upwards [hh.eventually_lt hh' (by exact mul_pos (zpow_pos hp _) (norm_pos_iff.mpr hi))] with n hn'
        by_contra! hbad
        apply hn'.not_ge
        change ‖π‖^l * ‖e (c (s n) • u (s n)) i‖ ≤ ‖c (s n) * e (X (s n)) i‖
        have eq := ht (lam (j (s n))) (u (s n)) i
        simp only [u,y,LinearEquiv.apply_symm_apply] at eq
        rw [eq, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (c (s n)), norm_mul (π ^ (_ : ℤ)), norm_zpow]
        exact mul_le_mul_of_nonneg_right (zpow_right_anti₀ hp h1.le hbad.le) (norm_nonneg _)
    · obtain ⟨R,hR⟩ := hR
      refine ⟨R,?_⟩
      intro a k hak j X hX W hw hn
      apply hR (k-a) j X hX (W.comp (dil a))
      · intro g f
        have eq : dil a (pull g f) = pull g (dil a f) := by
          apply Subtype.ext
          ext Z
          rw [hd,hP,hP,hd,map_smul]
        simp only [LinearMap.comp_apply,eq,hw]
      · rw [LinearMap.comp_apply, show -((k-a:ℕ):ℤ) = (a:ℤ)-k by omega]
        have eq (f : T) : dil a (dil (k-a) f) = dil k f := by
          apply Subtype.ext
          ext Z
          rw [hd,hd,hd,smul_smul,← pow_add,Nat.sub_add_cancel hak]
        rwa [eq]
  · intro F E J _ _ _ _ _ _ _ _ μ _ π m ψ B N T ft TW D b wave src jac amp M C K v y U cut piece term R r orb
      hp h1 hK hMo hMc hCo hCc hπ hT hft hw hs hb hinv hamp hex L hLN horb hloc hD hbound hU huo hu hcut hlf hdiff hint hR hV
    have pn := norm_pos_iff.mp hp
    have compact (f : T) : IsCompact (tsupport (f.val : E → ℂ)) := (hT _).mp f.property
    have hL : IsCompact L := isCompact_iUnion fun i => (compact (b i)).image continuous_neg
    have shrink (S V : Set E) (hS : IsCompact S) (hV : IsOpen V) (hz : 0 ∈ V) :
        ∃ a : ℕ, ∀ k ≥ a, (fun X : E => π^k • X) '' S ⊆ V := by
      obtain ⟨u,w,hu',_,h0,hw',hsub⟩ := generalized_tube_lemma
        (isCompact_singleton (x := (0:F))) hS
        (hV.preimage (show Continuous (fun p : F × E => p.1 • p.2) from
          continuous_fst.smul continuous_snd))
        (by rintro ⟨x,z⟩ ⟨hx,_⟩; change x = 0 at hx; simpa [hx] using hz)
      obtain ⟨a,ha⟩ := eventually_atTop.1
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).eventually
          (hu'.mem_nhds (h0 (Set.mem_singleton _))))
      refine ⟨a,fun k hk => ?_⟩
      rintro _ ⟨X,hX,rfl⟩
      exact hsub (show (π^k,X) ∈ u ×ˢ w from ⟨ha k hk,hw' hX⟩)
    choose O V hO hzero hVo hv htest using (fun i : L => hloc i i.property)
    obtain ⟨I,hI⟩ := hL.elim_finite_subcover V hVo (fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hv _⟩)
    obtain ⟨p,hp'⟩ := shrink C (⋂ i ∈ I, O i) hCc
      (isOpen_biInter_finset fun i _ => hO i)
      (Set.mem_iInter₂.mpr fun i _ => hzero i)
    let Ω := C.map ((π^p • LinearMap.id : E →ₗ[F] E).toAddMonoidHom)
    have imageΩ : (Ω:Set E) = (fun X : E => π^p • X) '' (C:Set E) := rfl
    have op : IsOpen (Ω:Set E) := imageΩ.symm ▸
      (isOpenMap_smul₀ (pow_ne_zero p pn) _ hCo)
    have cp : IsCompact (Ω:Set E) := by
      rw [imageΩ]
      exact hCc.image (continuous_const.smul continuous_id)
    have ha : tsupport ((amp Ω).val : E → ℂ) ⊆ Ω := by
      apply closure_minimal _ cp.isClosed
      exact fun X hx => by by_contra hn; exact hx ((hamp Ω op cp X).2 hn)
    have tests (i : I) := htest i.val (amp Ω) (fun X hx =>
      Set.mem_iInter₂.mp (hp' p le_rfl (show X ∈ (Ω:Set E) from ha hx)) i.val i.property)
    choose n hn using tests
    obtain ⟨a,hsh⟩ := shrink (K ∪ (M:Set E)) Ω (hK.union hMc) op Ω.zero_mem
    let k₀ := max a (Finset.univ.sup n)
    have hKa : (fun X : E => π^a • X) '' K ⊆ Ω :=
      (Set.image_mono Set.subset_union_left).trans (hsh a le_rfl)
    have hMa (k : ℕ) (hk : a ≤ k) : (fun X : E => π^k • X) '' (M:Set E) ⊆ Ω :=
      (Set.image_mono Set.subset_union_right).trans (hsh k hk)
    have van (k : ℕ) (hk : k₀ ≤ k) (j : J) (X : E) (hX : X ∈ C) :
        TW (src k (v j) (π^a • y j X)) = 0 := by
      by_contra ne
      have ak : a ≤ k := (le_max_left _ _).trans hk
      let ξ := π^a • y j X
      have hξ : ξ ∈ Ω := hKa ⟨_,hbound a k ak j X hX ne,rfl⟩
      have sub : tsupport ((ft.symm (src k (v j) ξ)).val : E → ℂ) ⊆ Ω := by
        apply closure_minimal _ cp.isClosed
        intro Z hZ
        have hm : π^(-(k:ℤ)) • (Z-ξ) ∈ M := by
          apply hb (v j)
          apply subset_closure
          change _ ≠ 0
          intro he
          exact hZ (by rw [hinv,he,mul_zero])
        have hd : Z-ξ ∈ Ω := hMa k ak ⟨_,hm,by dsimp only; rw [zpow_neg,zpow_natCast,smul_inv_smul₀ (pow_ne_zero k pn)]⟩
        simpa using Ω.add_mem hd hξ
      obtain ⟨l,d,z,hz,eq⟩ := hex Ω op cp k (v j) ξ sub
      apply ne
      change TW (src k (v j) ξ) = 0
      rw [← ft.apply_symm_apply (src k (v j) ξ),← hD,eq,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨t,ht,ht'⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_iUnion.mpr ⟨v j,hz i⟩))
      have hnk : n ⟨t,ht⟩ ≤ k :=
        (Finset.le_sup (f := n) (Finset.mem_univ _)).trans ((le_max_right _ _).trans hk)
      rw [map_smul,hn ⟨t,ht⟩ k hnk _ ht',smul_zero]
    have stable (k : ℕ) (hk : k₀ ≤ k) (f : T)
        (hf : tsupport (f.val : E → ℂ) ⊆ (fun X : E => π^a • X) '' (C:Set E)) :
        TW (cut k (ft f)) = D f := by
      have step (l : ℕ) (hl : k ≤ l) : TW (cut (l+1) (ft f)) = TW (cut l (ft f)) := by
        let S := (hlf l).finite_nonempty_inter_compact (compact (ft f))
        apply sub_eq_zero.mp
        rw [← map_sub,hdiff l f S.toFinset (fun j hj =>
          S.mem_toFinset.mpr (Set.not_disjoint_iff_nonempty_inter.mp hj)),map_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [hint]
        have eq : (fun X : E => f.val X * TW (src l (v j) (y j X))) = fun _ => 0 := by
          funext X
          by_cases hz : f.val X = 0
          · rw [hz,zero_mul]
          obtain ⟨Z,hZ,rfl⟩ := hf (subset_closure (show X ∈ Function.support (f.val : E → ℂ) from hz))
          dsimp only; rw [map_smul (y j),van l (hk.trans hl) j Z hZ,mul_zero]
        rw [eq,MeasureTheory.integral_zero]
      obtain ⟨l,hl⟩ := (compact (ft f)).elim_directed_cover U (fun i => (huo i).1)
        (by rw [hu]; exact Set.subset_univ _) hU.directed_le
      have const (i : ℕ) (hi : k ≤ i) : TW (cut i (ft f)) = TW (cut k (ft f)) := by
        induction i, hi using Nat.le_induction with
        | base => rfl
        | succ i hi ih => exact (step i hi).trans ih
      have eq : cut (max k l) (ft f) = ft f := by
        apply Subtype.ext
        ext X
        by_cases hx : X ∈ U (max k l)
        · exact (hcut _ _ _).1 hx
        rw [(hcut _ _ _).2 hx]
        exact Eq.symm (by by_contra hn; exact hx (hU (le_max_right k l) (hl (subset_closure hn))))
      rw [← const _ (le_max_left k l),eq,hD]
    refine ⟨a,k₀,Ω,op,cp,le_max_left _ _,hKa,hMa,van,stable,?_⟩
    obtain ⟨s,W,hW,hw'⟩ := hV k₀
    obtain ⟨d,hd⟩ := hR W hW
    refine ⟨max a s,d,fun f hf => ?_⟩
    have sub := fun i (hi : i ≤ max a s) => hf.trans (scaleSubset π C hπ hi)
    rw [← stable k₀ le_rfl f (sub a (le_max_left _ _)),← hw' f (sub s (le_max_right _ _)),hd]
  · intro F E A _ _ _ _ _ π C T ft cut TW D R r orb a c s pn hπ hD hcut hR hV m w
    let k := m + a + c + 1
    obtain ⟨V,hV',he⟩ := hV m w k
    obtain ⟨b,hb⟩ := hR V hV'
    refine ⟨b,fun f hf => ?_⟩
    have sub := fun i (hi : i ≤ m+(a+c+s+1)) => hf.trans (scaleSubset π C hπ hi)
    rw [← hcut m w k (by unfold k; omega) f (sub a (by omega)),
      ← he f (sub (k+s) (by unfold k; omega)),hb]
