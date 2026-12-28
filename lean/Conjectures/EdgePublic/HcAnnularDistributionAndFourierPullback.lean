import Mathlib

open Set MeasureTheory Filter Topology
namespace Annular
variable {F : Type} [NontriviallyNormedField F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F] {d : ℕ}
set_option maxHeartbeats 1200000 in
lemma nullPoly (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure]
    (P : MvPolynomial (Fin d) F)
    (ex : ∃ y, MvPolynomial.eval y P ≠ 0)
    (mul : ∀ t : F, ∀ H : Set (Fin d → F), t ≠ 0 → MeasurableSet H →
      μ ((fun x => t • x) '' H) = ENNReal.ofReal (‖t‖^d)*μ H) :
    μ {x | MvPolynomial.eval x P = 0} = 0 := by
  obtain ⟨y,hy⟩ := ex
  have line (x : Fin d → F) :
      ∃ f : Polynomial F, ∀ t : F, f.eval t = MvPolynomial.eval (t • x+y) P := by
    clear hy
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a,by simp⟩
    | add p q hp hq =>
      obtain ⟨f,hf⟩ := hp
      obtain ⟨g,hg⟩ := hq
      exact ⟨f+g,by simp [hf,hg]⟩
    | mul_X p n hp =>
      obtain ⟨f,hf⟩ := hp
      exact ⟨f*(Polynomial.X*Polynomial.C (x n)+Polynomial.C (y n)),by simp [hf]; intro t; exact Or.inl (mul_comm _ _)⟩
  have ev : ∀ᵐ t : F ∂Measure.addHaar, ∀ᵐ x ∂μ, MvPolynomial.eval (t • x+y) P ≠ 0 := by
    apply (Measure.ae_ae_comm (p:= fun (x : Fin d → F) (t : F) =>
      MvPolynomial.eval (t • x+y) P ≠ 0) ?_).mp
    · refine Eventually.of_forall ?_
      intro x
      obtain ⟨f,hf⟩ := line x
      have ne : f ≠ 0 := by
        intro h
        apply hy
        simpa [h] using (hf 0).symm
      rw [ae_iff]
      simp only [not_not,← hf]
      exact (Polynomial.finite_setOfPred_isRoot ne).measure_zero _
    · exact (isClosed_eq (P.continuous_eval.comp
        ((continuous_snd.smul continuous_fst).add (continuous_const (y:=y))))
          (continuous_const (y:=(0:F)))).measurableSet.compl
  have nonz : ∀ᵐ t : F ∂Measure.addHaar,t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,e,n⟩ := (ev.and nonz).exists
  rw [ae_iff] at e
  simp only [not_not] at e
  let A := {x | MvPolynomial.eval x P = 0}
  let H := {x | MvPolynomial.eval (t • x+y) P = 0}
  have he : μ H = 0 := e
  have hm : MeasurableSet H :=
    (isClosed_eq (P.continuous_eval.comp (by fun_prop)) continuous_const).measurableSet
  have im : (fun x => t • x) '' H = (fun x => x+y) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro h; refine ⟨t⁻¹ • x,?_,smul_inv_smul₀ n x⟩
      simp only [H,mem_ofPred_eq,smul_inv_smul₀ n]; exact h
  change μ A = 0
  rw [← measure_preimage_add_right μ y A,← im,mul t H n hm,he,mul_zero]
lemma transport (μ : Measure (Fin d → F)) (t : F) (n : t ≠ 0)
    (mul : ∀ H : Set (Fin d → F), t ≠ 0 → MeasurableSet H →
      μ ((fun x => t • x) '' H) = ENNReal.ofReal (‖t‖^d)*μ H)
    (s : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    (∫ x in (fun x => t • x) '' s, f x ∂μ) =
      (↑(‖t‖^d) : ℂ) * ∫ x in s, f (t • x) ∂μ := by
  let c := ENNReal.ofReal (‖t‖^d)
  let e : (Fin d → F) ≃ₜ (Fin d → F) := Homeomorph.smulOfNeZero t n
  have mp : MeasurePreserving e (c • μ) μ := by
    refine ⟨e.continuous.measurable,?_⟩
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA,Measure.smul_apply]
    have w : μ (e '' (e ⁻¹' A)) = c*μ (e ⁻¹' A) :=
      mul _ n (hA.preimage e.continuous.measurable)
    rw [image_preimage_eq A e.surjective] at w
    exact w.symm
  rw [show (fun x => t • x) = ⇑e from rfl,
    mp.setIntegral_image_emb e.toMeasurableEquiv.measurableEmbedding f s,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖t‖^d)]
  exact Complex.real_smul
end Annular
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcAnnularDistributionAndFourierPullback : (by
  classical
  exact ((∀ (F G:Type) [NontriviallyNormedField F] [ProperSpace F]
  [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F] [Group G]
  (d N:ℕ) (P:MvPolynomial (Fin d) F),
  let E:=Fin d → F
  let D:=fun x:E => MvPolynomial.eval x P
  ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (π:F) (q:ℝ) (U:Set E) (ad:G →* (E ≃L[F] E))
    (T:Submodule ℂ (LocallyConstant E ℂ)),
  let B:=fun j:ℕ => (fun x:E => π^j • x) '' U
  let Z:={x:E | (0:E)∈closure {y:E | ∃ g:G,ad g x=y}}
  let A:=U\B 1
  let S:=fun j:ℕ => (fun x:E => π^j • x) '' A
  let cut:=fun l:ℤ => {x:E | ‖D x‖≤q^(-(l:ℝ))}
  let T₀:=fun (l:ℤ) (f:T) => ∫ x in A∩cut l,f.val x ∂μ
  0<N → (∃ x,D x≠0) → 1<q → ‖π‖=q⁻¹ →
  (∀ t:F,∀ x:E,D (t • x)=t^(2*N)*D x) →
  IsOpen U → IsClosed U → B 1⊆U → Z=⋂ j,B j →
  (∀ g x,ad g x∈U ↔ x∈U) → (∀ g x,D (ad g x)=D x) →
  (∀ g,MeasureTheory.MeasurePreserving (ad g) μ μ) →
  (∀ (t:F) (H:Set E),t≠0 → MeasurableSet H →
    μ ((fun x:E => t • x) '' H)=ENNReal.ofReal (‖t‖^d)*μ H) →
  (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
  Z⊆{x | D x=0} ∧ μ {x | D x=0}=0 ∧ μ Z=0 ∧
  Pairwise (fun i j => Disjoint (S i) (S j)) ∧ U\Z=⋃ j,S j ∧
  (∀ l:ℤ,∃ W:T →ₗ[ℂ] ℂ,(∀ f,W f=T₀ l f) ∧
    (∀ f,(∀ x∈U,f.val x=0) → W f=0) ∧
    (∀ f,(∀ x,0≤(f.val x).re ∧ (f.val x).im=0) → 0≤(W f).re ∧ (W f).im=0) ∧
    (∀ g f h,(∀ x,h.val x=f.val (ad g x)) → W h=W f)) ∧
  ∀ (δ:ℕ → T →ₗ[ℂ] T), (∀ j f x,(δ j f).val x=f.val (π^j • x)) →
    ∀ (n:ℕ) (f:T),tsupport (f.val:E → ℂ)⊆U →
    HasSum (fun j:ℕ => (↑(q^(-((d*j:ℕ):ℝ))):ℂ)*
      T₀ ((n:ℤ)-2*N*j) (δ j f)) (∫ x in cut n,f.val x ∂μ)) ∧
 ∀ (F:Type) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F] (d:ℕ),
 let E:=Fin d → F
 ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
   (T:Submodule ℂ (LocallyConstant E ℂ)) (ft δ:T ≃ₗ[ℂ] T)
   (π:F) (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
   (S:(T →ₗ[ℂ] ℂ) →ₗ[ℂ] (T →ₗ[ℂ] ℂ)),
 π≠0 → (∀ f x,(δ f).val x=f.val (π • x)) →
 (∀ f x,(ft f).val x=∫ y,f.val y*ψ (B x y) ∂μ) →
 (∀ (h:E → ℂ),MeasureTheory.Integrable h μ →
   (∫ y,h (π • y) ∂μ)=(↑(‖π‖^(-(d:ℤ))):ℂ)*(∫ y,h y ∂μ)) →
 (∀ f:T,∀ x,MeasureTheory.Integrable (fun y => f.val y*ψ (B x y)) μ) →
 (∀ W f,S W f=(↑(‖π‖^(-(d:ℤ))):ℂ)*W (δ.symm f)) →
 ∀ W:T →ₗ[ℂ] ℂ,∀ j:ℕ,∀ f:T,
   (S^j) (W.comp ft.toLinearMap) f=W ((δ.toLinearMap^j) (ft f)))) := by
  classical
  constructor
  · intro F G _ _ _ _ _ _ d N P E D μ _ π q U ad T B Z A S cut T₀
      hn ex hq hv hom uo uc bu hz au da ap mul test
    have qc : 0 < q := by linarith
    have np : π ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne (inv_pos.mpr qc).ne')
    have dc : Continuous D := P.continuous_eval
    have dz : D 0 = 0 := by
      simpa [zero_pow (by omega : 2*N ≠ 0)] using hom 0 0
    have sub : Z ⊆ {x | D x = 0} := by
      intro x h
      have rt : {y | ∃ g : G, ad g x = y} ⊆ {y | D y = D x} := by
        rintro y ⟨g,rfl⟩
        exact da g x
      have he : D 0 = D x := closure_minimal rt (isClosed_eq dc continuous_const) h
      exact he.symm.trans dz
    have nul := Annular.nullPoly μ P ex mul
    have zn : μ Z = 0 := measure_mono_null sub nul
    have bz : B 0 = U := by simp [B]
    have bs (j : ℕ) : B (j+1) = (fun x => π^j • x) '' B 1 := by
      unfold B
      rw [image_image]
      simp [pow_succ,mul_smul]
    have ba : Antitone B := antitone_nat_of_succ_le (fun j => by
      rw [bs];exact image_mono bu)
    have so (j : ℕ) : S j = B j \ B (j+1) := by
      rw [bs]
      exact Set.image_sdiff (show Function.Injective (fun x : E => π^j • x) from
        (Homeomorph.smulOfNeZero (π^j) (pow_ne_zero _ np )).injective) U (B 1)
    have sn (i j : ℕ) (e : i < j) : Disjoint (S i) (S j) := by
      rw [so,so]
      exact disjoint_left.mpr fun _ hi hj => hi.2 (ba e hj.1)
    have pw : Pairwise (fun i j => Disjoint (S i) (S j)) := fun i j e =>
      (lt_or_gt_of_ne e).elim (sn i j) fun w => (sn j i w).symm
    have un : U \ Z = ⋃ j,S j := by
      rw [hz]
      ext x
      constructor
      · rintro ⟨hx,g⟩
        by_contra no
        apply g
        apply mem_iInter.mpr
        intro j
        induction j with
        | zero => rwa [bz]
        | succ j ih =>
          by_contra a
          exact no (mem_iUnion.mpr ⟨j,by rw [so];exact ⟨ih,a⟩⟩)
      · intro h
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        rw [so] at hj
        exact ⟨bz ▸ ba (Nat.zero_le j) hj.1,fun z => hj.2 (mem_iInter.mp z (j+1))⟩
    have bm (j) : MeasurableSet (B j) :=
      ((Homeomorph.smulOfNeZero (π^j) (pow_ne_zero _ np) : E ≃ₜ E).isOpenMap U uo).measurableSet
    have cm (l) : MeasurableSet (cut l) :=
      (isClosed_le dc.norm continuous_const).measurableSet
    have ig (f : T) : Integrable (f.val : E → ℂ) μ :=
      f.val.continuous.integrable_of_hasCompactSupport ((test _).mp f.property)
    refine ⟨sub,nul,zn,pw,un,?_,?_⟩
    · intro l
      have am : MeasurableSet (A ∩ cut l) := (uo.measurableSet.diff (bm 1)).inter (cm _)
      let W : T →ₗ[ℂ] ℂ :=
        { toFun := T₀ l
          map_add' := by
            intro f g
            exact integral_add (ig f).integrableOn (ig g).integrableOn
          map_smul' := by
            intro c f
            exact integral_smul c f.val }
      refine ⟨W,fun _ => rfl,?_,?_,?_⟩
      · intro f hf
        change (∫ x in A ∩ cut l, f.val x ∂μ) = 0
        apply setIntegral_eq_zero_of_forall_eq_zero
        exact fun x hx => hf x hx.1.1
      · intro f hf
        have g : Integrable (f.val : E → ℂ) (μ.restrict (A ∩ cut l)) := (ig f).integrableOn
        constructor
        · change 0 ≤ RCLike.re (∫ x in A ∩ cut l,f.val x ∂μ)
          rw [← integral_re g]
          exact integral_nonneg (fun x => (hf x).1)
        · change RCLike.im (∫ x in A ∩ cut l,f.val x ∂μ) = (0:ℝ)
          rw [← integral_im g]
          simpa using integral_eq_zero_of_ae
            (f:=fun x => RCLike.im (f.val x)) (μ:=μ.restrict (A ∩ cut l))
            (Eventually.of_forall (fun x => (hf x).2))
      · intro g f h he
        have ib (x : E) : ad g x ∈ B 1 ↔ x ∈ B 1 := by
          constructor
          · rintro ⟨y,hy,e⟩
            refine ⟨(ad g).symm y,(au g _).mp (by simpa),?_⟩
            apply (ad g).injective
            rw [map_smul,(ad g).apply_symm_apply]
            exact e
          · rintro ⟨y,hy,rfl⟩
            exact ⟨ad g y,(au g y).mpr hy,(map_smul (ad g) _ _).symm⟩
        have eq : (ad g) ⁻¹' (A ∩ cut l) = A ∩ cut l := by
          ext x
          change ((ad g x ∈ U ∧ ad g x ∉ B 1) ∧ ‖D (ad g x)‖ ≤ _) ↔
            ((x ∈ U ∧ x ∉ B 1) ∧ ‖D x‖ ≤ _)
          rw [au,ib,da]
        have k := (ap g).setIntegral_preimage_emb
          (ad g).toHomeomorph.toMeasurableEquiv.measurableEmbedding f.val (A ∩ cut l)
        rw [eq] at k
        change (∫ x in A ∩ cut l,h.val x ∂μ) = _
        simp only [he]
        exact k
    · intro δ hδ n f supp
      let J := fun j => S j ∩ cut n
      have jm (j) : MeasurableSet (J j) := by
        unfold J
        rw [so]
        exact ((bm j).diff (bm _)).inter (cm _)
      have jp : Pairwise (fun i j => Disjoint (J i) (J j)) :=
        fun i j ne => (pw ne).mono inter_subset_left inter_subset_left
      have hs := hasSum_integral_iUnion jm jp ((ig f).integrableOn)
      have hu : (∫ x in ⋃ i, J i, f.val x ∂μ) = ∫ x in cut n,f.val x ∂μ := by
        have w : (⋃ i,J i) = (U \ Z) ∩ cut n := by
          rw [un,iUnion_inter]
        rw [w]
        have ae : (U \ Z) ∩ cut n =ᵐ[μ] U ∩ cut n := by
          have nz : ∀ᵐ x ∂μ,x ∉ Z := by simpa only [ae_iff,not_not,setOf_mem_eq] using zn
          filter_upwards [nz] with x hx
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hx⟩,h.2⟩⟩
        rw [setIntegral_congr_set ae,← Measure.restrict_restrict uo.measurableSet]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        exact fun x hx => by
          by_contra h
          exact hx (supp (subset_tsupport _ h))
      rw [hu] at hs
      refine hs.congr_fun ?_
      intro j
      let m := (n:ℤ)-2*N*j
      have val (k : ℕ) : ‖π^j‖^k = q^(-((k*j:ℕ):ℝ)) := by
        rw [norm_pow,hv,← pow_mul,Nat.mul_comm j k,Real.rpow_neg qc.le,
          Real.rpow_natCast,inv_pow]
      have k (x : E) : π^j • x ∈ cut n ↔ x ∈ cut m := by
        change ‖D (π^j • x)‖ ≤ q^(-((n:ℤ):ℝ)) ↔ ‖D x‖ ≤ q^(-(m:ℝ))
        rw [hom,norm_mul,norm_pow,val,← le_div_iff₀'
          (by positivity : 0 < q^(-((2*N*j:ℕ):ℝ))),← Real.rpow_sub qc]
        unfold m
        push_cast
        ring_nf
      have ji : J j = (fun x => π^j • x) '' (A ∩ cut m) := by
        ext x
        constructor
        · rintro ⟨⟨y,hy,rfl⟩,hc⟩
          exact ⟨y,⟨hy,(k y).mp hc⟩,rfl⟩
        · rintro ⟨y,⟨hy,hc⟩,rfl⟩
          exact ⟨⟨y,hy,rfl⟩,(k y).mpr hc⟩
      symm
      change (∫ x in J j, f.val x ∂μ) = (↑(q^(-((d*j:ℕ):ℝ))) : ℂ) *
        (∫ x in A ∩ cut m, (δ j f).val x ∂μ)
      rw [ji,Annular.transport μ _ (pow_ne_zero _ np) (mul _),val]
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun x => (hδ j f x).symm))
  · intro F _ _ _ d E μ _ T ft δ π B ψ S hp hd hf sub hm hs
    let c : ℂ := ↑(‖π‖^(-(d:ℤ)))
    have move (f : T) : δ (ft f) = c • ft (δ.symm f) := by
      apply Subtype.ext
      apply LocallyConstant.ext
      intro x
      change (δ (ft f)).val x = c * (ft (δ.symm f)).val x
      rw [hd,hf,hf]
      have e := sub _ (hm (δ.symm f) x)
      refine Eq.trans ?_ e
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      have w := hd (δ.symm f) y
      rw [δ.apply_symm_apply] at w
      dsimp only
      rw [← w,map_smul,LinearMap.smul_apply,map_smul]
    have step (W : T →ₗ[ℂ] ℂ) :
        S (W.comp ft.toLinearMap) = (W.comp δ.toLinearMap).comp ft.toLinearMap := by
      apply LinearMap.ext
      intro f
      rw [hs]
      change c * W (ft (δ.symm f)) = W (δ (ft f))
      rw [move,map_smul,smul_eq_mul]
    intro W j f
    induction j generalizing W with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply,step,ih,pow_succ',Module.End.mul_apply]
      rfl

