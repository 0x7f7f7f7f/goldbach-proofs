import Mathlib

set_option maxHeartbeats 6000000 in
theorem Conjectures.EdgePublic.HcRationalNullconeFrequencySaturations : (by
  classical
  exact (∀ (F E G C : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [Group G]
 [TopologicalSpace G] [IsTopologicalGroup G]
 (n r v:ℕ) (π:F) (e:E ≃L[F] (Fin n → F))
 (act:G → E ≃L[F] E) (I:Set G) (α:Fin n → Fin r → ℤ)
 (b:Fin v → Fin n → ℝ) (χ:C → F → G)
 (torus:(Fin r → ℤ) → C),
 0<v → 0<‖π‖ → ‖π‖<1 →
 (∀ y i, 0<b y i) → IsCompact I →
 act 1=ContinuousLinearEquiv.refl F E →
 (∀ g h X, act (g*h) X=act g (act h X)) →
 Continuous (fun p:G×E => act p.1 p.2) →
 (∀ c, χ c 1=1 ∧ ∀ s t:F, s≠0 → t≠0 → χ c (s*t)=χ c s*χ c t) →
 (∀ h c, ∃ d:C, ∀ s:F, s≠0 → χ d s=h*χ c s*h⁻¹) →
 (∀ l s X i, s≠0 → e (act (χ (torus l) s) X) i=
   s^(∑ j, α i j*l j)*e X i) →
 let ball:=fun (y:Fin v) (k:ℤ) =>
   {X:E | ∀ i, ‖e X i‖≤b y i*‖π‖^(-k)}
 (∀ g y, ∃ h∈I, ∃ (l:Fin r → ℤ) (z:Fin v),
   (act g) '' ball y 0=(fun X:E => act h (act (χ (torus l) π) X)) '' ball z 0) →
 let U:=fun k:ℤ => {X:E | ∃ g:G, ∃ y:Fin v, X∈(act g) '' ball y k}
 let N: Set E:={X | ∃ c:C, Filter.Tendsto (fun s:F => act (χ c s) X)
   (nhdsWithin 0 {s:F | s≠0}) (nhds 0)}
 (∀ y k, IsCompact (ball y k) ∧ IsOpen (ball y k) ∧ 0∈ball y k) ∧
 (∀ k, U k=(fun X:E => π^(-k) • X) '' U 0) ∧
 (∀ k, U k=⋃ y:Fin v, ⋃ g:G, (act g) '' ball y k) ∧
 (∀ k g, (act g) '' U k=U k) ∧
 (∀ k, IsClosed (U k) ∧ IsOpen (U k)) ∧
 (∀ k (X:ℕ → E) Z, (∀ j, X j∈U k) →
   Filter.Tendsto X Filter.atTop (nhds Z) → Z∈U k) ∧
 (⋂ j:ℕ, U (-(j:ℤ)))=N ∧ IsClosed N ∧
 (∀ X∈N, ∀ g:G, act g X∈N) ∧
 (∀ X∈N, ∀ c:F, c • X∈N) ∧
 (∀ (a:ℕ) (ρ:G →* (Matrix (Fin a) (Fin a) F)ˣ)
   (D:E →L[F] Matrix (Fin a) (Fin a) F)
   (basis:C → (Matrix (Fin a) (Fin a) F)ˣ) (wt:C → Fin a → ℤ),
 (∀ g X, D (act g X)=(ρ g:Matrix (Fin a) (Fin a) F)*D X*
   ((↑((ρ g)⁻¹)):Matrix (Fin a) (Fin a) F)) →
 (∀ c s, s≠0 →
   ((↑((basis c)⁻¹)):Matrix (Fin a) (Fin a) F)*
     (ρ (χ c s):Matrix (Fin a) (Fin a) F)*(basis c:Matrix (Fin a) (Fin a) F)=
       Matrix.diagonal (fun i => s^(wt c i))) →
 ∀ X∈N, (D X)^a=0) ∧
 ∀ (T:Submodule ℂ (LocallyConstant E ℂ)),
 (∀ f, f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 let DN:Set (T →ₗ[ℂ] ℂ):={D |
   (∀ f:T, (∀ X∈N, f.val X=0) → D f=0) ∧
   ∀ (g:G) (f h:T), (∀ X:E, h.val X=f.val (act g X)) → D h=D f}
 ∃ S:Submodule ℂ (T →ₗ[ℂ] ℂ), (S:Set (T →ₗ[ℂ] ℂ))=DN)) := by
  classical
  intro F E G C _ _ _ _ _ _ _ _ n r v π e act I α b χ torus
    hv hp hp1 hb hI h1 hm hc _ hconj hw ball hcart U N
  have punct : (nhdsWithin (0:F) {s:F | s ≠ 0}).NeBot := by
    change (nhdsWithin (0:F) ({0} : Set F)ᶜ).NeBot
    infer_instance
  have pn : π ≠ 0 := norm_pos_iff.mp hp
  have cancel (g : G) (x : E) : act g (act g⁻¹ x) = x := by
    rw [← hm, mul_inv_cancel, h1]; rfl
  have balls (y : Fin v) (k : ℤ) :
      IsCompact (ball y k) ∧ IsOpen (ball y k) ∧ 0 ∈ ball y k := by
    let B := fun i => Metric.closedBall (0:F) (b y i * ‖π‖ ^ (-k))
    have eq : ball y k = e ⁻¹' (Set.univ.pi B) := by
      ext x; simp [ball, B, Set.mem_pi, Metric.mem_closedBall]
    refine ⟨?_, ?_, ?_⟩
    · rw [eq]
      exact e.toHomeomorph.isCompact_preimage.mpr
        (isCompact_univ_pi fun i => isCompact_closedBall _ _)
    · rw [eq]
      apply IsOpen.preimage e.continuous
      rw [show Set.univ.pi B = ⋂ i, (fun x : Fin n → F => x i) ⁻¹' B i by
        ext; simp [Set.mem_pi]]
      exact isOpen_iInter_of_finite fun i =>
        (IsUltrametricDist.isOpen_closedBall _ (ne_of_gt
          (mul_pos (hb y i) (zpow_pos hp _)))).preimage (continuous_apply i)
    · intro i
      simpa using (mul_pos (hb y i) (zpow_pos hp (-k))).le
  have scale (y : Fin v) (k : ℤ) :
      ball y k = (fun x : E => π ^ (-k) • x) '' ball y 0 := by
    let t := π ^ (-k)
    have ht : t ≠ 0 := zpow_ne_zero _ pn
    ext x
    constructor
    · intro hx
      refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht x⟩
      intro i
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        neg_zero, zpow_zero, mul_one]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ht), mul_comm]
      simpa [t, norm_zpow] using hx i
    · rintro ⟨z,hz,rfl⟩ i
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using hz i) (zpow_pos hp _).le
  have us (k : ℤ) : U k = (fun x : E => π ^ (-k) • x) '' U 0 := by
    ext x
    constructor
    · rintro ⟨g,y,z,hz,rfl⟩
      rw [scale] at hz
      obtain ⟨w,hw,rfl⟩ := hz
      exact ⟨act g w, ⟨g,y,w,hw,rfl⟩, (map_smul (act g) _ _).symm⟩
    · rintro ⟨_,⟨g,y,z,hz,rfl⟩,rfl⟩
      exact ⟨g,y,_, scale y k ▸ Set.mem_image_of_mem _ hz, map_smul (act g) _ _⟩
  have stable (k : ℤ) (g : G) {x : E} (hx : x ∈ U k) : act g x ∈ U k := by
    obtain ⟨h,y,z,hz,rfl⟩ := hx
    exact ⟨g*h,y,z,hz,hm _ _ _⟩
  have uunion (k : ℤ) : U k = ⋃ y, ⋃ g, (act g) '' ball y k := by
    ext x
    simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact exists_comm
  have uopen (k : ℤ) : IsOpen (U k) := by
    rw [uunion]
    exact isOpen_iUnion fun y => isOpen_iUnion fun g =>
      (act g).isOpenMap _ (balls y k).2.1
  let w := fun (l : Fin r → ℤ) (i : Fin n) => ∑ j, α i j * l j
  let A := fun k : ℤ => {x : E | ∃ (l : Fin r → ℤ) (y : Fin v),
    ∀ i, ‖e x i‖ ≤ ‖π‖ ^ (w l i) * (b y i * ‖π‖ ^ (-k))}
  have ae (k : ℤ) (x : E) : x ∈ A k ↔ ∃ (l : Fin r → ℤ) (y : Fin v),
      x ∈ (act (χ (torus l) π)) '' ball y k := by
    constructor
    · rintro ⟨l,y,h⟩
      let z := (act (χ (torus l) π)).symm x
      have ez : act (χ (torus l) π) z = x := ContinuousLinearEquiv.apply_symm_apply _ _
      refine ⟨l,y,z,?_,ez⟩
      intro i
      apply le_of_mul_le_mul_left _ (zpow_pos hp (w l i))
      have hi := h i
      rw [← ez, hw _ _ _ _ pn, norm_mul, norm_zpow] at hi
      exact hi
    · rintro ⟨l,y,z,hz,rfl⟩
      refine ⟨l,y,fun i => ?_⟩
      rw [hw _ _ _ _ pn, norm_mul, norm_zpow]
      exact mul_le_mul_of_nonneg_left (hz i) (zpow_pos hp _).le
  have ua (k : ℤ) (x : E) : x ∈ U k ↔ ∃ h ∈ I, act h⁻¹ x ∈ A k := by
    constructor
    · rw [us]
      rintro ⟨z,⟨g,y,hz⟩,rfl⟩
      obtain ⟨h,hi,l,t,eq⟩ := hcart g y
      rw [eq] at hz
      obtain ⟨u,hu,rfl⟩ := hz
      refine ⟨h,hi,(ae _ _).mpr ⟨l,t,π ^ (-k) • u,?_,?_⟩⟩
      · rw [scale]; exact ⟨u,hu,rfl⟩
      · simp only [map_smul, ← hm, inv_mul_cancel_left]
    · rintro ⟨h,_,hx⟩
      obtain ⟨l,y,hz⟩ := (ae _ _).mp hx
      simpa only [cancel] using stable k h (x := act h⁻¹ x) ⟨χ (torus l) π,y,hz⟩
  have ac (k : ℤ) : IsClosed (A k) := by
    apply isClosed_of_closure_subset
    intro x hx
    have ev : ∀ᶠ z in nhds x, ∀ i, ‖e x i‖ ≤ ‖e z i‖ := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : e x i = 0
      · exact Filter.Eventually.of_forall fun z => by rw [hi,norm_zero]; exact norm_nonneg _
      have ct : Continuous (fun z => dist (e x i) (e z i)) :=
        continuous_const.dist ((continuous_apply i).comp e.continuous)
      filter_upwards [ct.continuousAt.eventually (gt_mem_nhds
        (show dist (e x i) (e x i) < ‖e x i‖ by simpa using norm_pos_iff.mpr hi))] with z hz
      have h := IsUltrametricDist.dist_triangle_max (e x i) (e z i) 0
      rw [dist_zero_right, dist_zero_right] at h
      exact (le_max_iff.mp h).resolve_left (not_le.mpr hz)
    obtain ⟨z,hz,l,y,hy⟩ := mem_closure_iff_nhds.mp hx _ ev
    exact ⟨l,y,fun i => (hz i).trans (hy i)⟩
  have uc (k : ℤ) : IsClosed (U k) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have ct : Continuous (fun p : G × E => act p.1⁻¹ p.2) :=
      hc.comp (continuous_fst.inv.prodMk continuous_snd)
    obtain ⟨u,d,_,hd,hu,xd,sub⟩ := generalized_tube_lemma hI
      (isCompact_singleton (x := x)) ((ac k).isOpen_compl.preimage ct) (by
        rintro ⟨g,z⟩ ⟨hg,hz⟩
        change z = x at hz
        subst z
        exact fun ha => hx ((ua _ _).mpr ⟨g,hg,ha⟩))
    apply Filter.mem_of_superset (hd.mem_nhds (xd (Set.mem_singleton x)))
    intro z hz h
    obtain ⟨g,hg,ha⟩ := (ua _ _).mp h
    exact sub (show (g,z) ∈ u ×ˢ d from ⟨hu hg,hz⟩) ha
  have ng (x : E) (hx : x ∈ N) (g : G) : act g x ∈ N := by
    obtain ⟨c,ht⟩ := hx
    obtain ⟨d,hd⟩ := hconj g c
    refine ⟨d, ?_⟩
    have hh := ((act g).continuous.tendsto _).comp ht
    rw [map_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change act g (act (χ c s) x) = _
    rw [hd s hs, ← hm, ← hm, mul_assoc, inv_mul_cancel, mul_one]
  have eqN : (⋂ j : ℕ, U (-(j:ℤ))) = N := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro hx
      let K := (fun g : G => act g⁻¹ x) '' I
      have ck : IsCompact K := hI.image (hc.comp (continuous_inv.prodMk continuous_const))
      obtain ⟨z,⟨g,hg,rfl⟩,hz⟩ := ck.inter_iInter_nonempty
        (fun j : ℕ => A (-(j:ℤ))) (fun _ => ac _) (by
          intro f
          obtain ⟨h,hi,l,y,hy⟩ := (ua _ _).mp (hx (f.sup id))
          refine ⟨_,⟨h,hi,rfl⟩,Set.mem_iInter₂.mpr fun j hj => ⟨l,y,fun i => ?_⟩⟩
          apply (hy i).trans
          simp only [neg_neg, zpow_natCast]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hp.le hp1.le (Finset.le_sup (f := id) hj))
            (hb y i).le) (zpow_pos hp _).le)
      let z := act g⁻¹ x
      have ev : ∀ᶠ j : ℕ in Filter.atTop, ∀ (y : Fin v) (i : Fin n),
          e z i ≠ 0 → b y i * ‖π‖ ^ j < ‖e z i‖ := by
        apply Filter.eventually_all.mpr
        intro y
        apply Filter.eventually_all.mpr
        intro i
        by_cases hi : e z i = 0
        · exact Filter.Eventually.of_forall (by simp [hi])
        have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp1).const_mul (b y i)
        rw [mul_zero] at lim
        exact (lim.eventually (gt_mem_nhds (norm_pos_iff.mpr hi))).mono fun _ h _ => h
      obtain ⟨j,hj⟩ := ev.exists
      obtain ⟨l,y,hy⟩ := Set.mem_iInter.mp hz j
      have pos (i : Fin n) (hi : e z i ≠ 0) : 0 < w (-l) i := by
        have neg : w l i < 0 := by
          by_contra! hn
          obtain ⟨m,hm'⟩ := Int.eq_ofNat_of_zero_le hn
          have H := hy i
          rw [hm', neg_neg, zpow_natCast, zpow_natCast] at H
          exact (hj y i hi).not_ge (H.trans (mul_le_of_le_one_left
            (mul_nonneg (hb y i).le (pow_nonneg hp.le _)) (pow_le_one₀ hp.le hp1.le)))
        simpa [w] using neg
      have nz : z ∈ N := by
        refine ⟨torus (-l), ?_⟩
        let L := nhdsWithin (0:F) {s:F | s ≠ 0}
        have ht : Filter.Tendsto (fun s => e (act (χ (torus (-l)) s) z)) L (nhds (e 0)) := by
          rw [tendsto_pi_nhds]
          intro i
          rw [map_zero, Pi.zero_apply]
          by_cases hi : e z i = 0
          · apply tendsto_const_nhds.congr'
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [hw _ _ _ _ hs, hi, mul_zero]
          obtain ⟨m,hm'⟩ := Int.eq_ofNat_of_zero_le (pos i hi).le
          have mn : m ≠ 0 := by have := pos i hi; omega
          have H : Filter.Tendsto (fun s : F => s ^ m * e z i) (nhds 0)
              (nhds ((0:F)^m * e z i)) :=
            ((continuous_id.pow m).tendsto (0:F)).mul_const (e z i)
          simp only [zero_pow mn,zero_mul] at H
          apply (tendsto_nhdsWithin_of_tendsto_nhds H).congr'
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [hw _ _ _ _ hs, show (∑ j, α i j * (-l) j) = (m:ℤ) from hm', zpow_natCast]
        simpa [Function.comp_def,L] using (e.symm.continuous.tendsto _).comp ht
      simpa [z,cancel] using ng z nz g
    · rintro ⟨c,ht⟩ j
      let y : Fin v := ⟨0,hv⟩
      obtain ⟨s,hs⟩ := (ht.eventually ((balls y (-(j:ℤ))).2.1.mem_nhds
        (balls y _).2.2)).exists
      exact ⟨(χ c s)⁻¹,y,_,hs,by rw [← hm, inv_mul_cancel, h1]; rfl⟩
  refine ⟨balls,us,uunion,?_,fun k => ⟨uc k,uopen k⟩,?_,eqN,?_,ng,?_,?_,?_⟩
  · intro k g
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact stable k g hz
    · exact fun hx => ⟨_,stable k g⁻¹ hx,cancel g x⟩
  · intro k X Z h ht
    exact (uc k).mem_of_tendsto ht (Filter.Eventually.of_forall h)
  · rw [← eqN]
    exact isClosed_iInter fun _ => uc _
  · rintro x ⟨c,ht⟩ t
    refine ⟨c,?_⟩
    simpa only [map_smul,smul_zero] using ht.const_smul t
  · intro a ρ D basis wt hd _ x hx
    obtain ⟨c,ht⟩ := hx
    have cp : (D x).charpoly = (0 : Matrix (Fin a) (Fin a) F).charpoly := by
      apply Polynomial.funext
      intro t
      have ct : Continuous (fun z : E => Polynomial.eval t (D z).charpoly) := by
        simp only [Matrix.eval_charpoly]
        exact (continuous_const.sub D.continuous).matrix_det
      have lim := (ct.tendsto _).comp ht
      simp only [map_zero] at lim
      apply tendsto_nhds_unique _ lim
      apply tendsto_const_nhds.congr'
      apply Filter.Eventually.of_forall
      intro s
      simp only [Function.comp_apply, hd, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    have cay := Matrix.aeval_self_charpoly (D x)
    rw [cp, Matrix.charpoly_zero] at cay
    simpa using cay
  · intro T _ DN
    refine ⟨{ carrier := DN, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩
    · intro d f hd hf
      exact ⟨fun x h => by simp [hd.1 x h,hf.1 x h],
        fun g x y h => by simp [hd.2 g x y h,hf.2 g x y h]⟩
    · exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro t d hd
      exact ⟨fun x h => by simp [hd.1 x h],
        fun g x y h => by simp [hd.2 g x y h]⟩
