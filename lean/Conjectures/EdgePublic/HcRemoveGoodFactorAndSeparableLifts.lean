import Mathlib

section
open scoped Classical in
private theorem hcc2p0 : ((∀ (G Q:Type) [Group G] [Group Q] (H:Subgroup G) [H.Normal]
 (π:G →* Q) (p:ℕ) [Fact p.Prime],
 let f := π.comp H.subtype
 ∀ [Fintype f.ker],
 Nat.Coprime p (Fintype.card f.ker) →
 f.ker≤Subgroup.center H → Function.Surjective f → commutator H=⊤ →
 ∀ (x:G) (b:ℕ),(π x)^(p^b)=1 →
 (∃! u:H,f u=π x ∧ u^(p^b)=1) ∧
 ∀ u:H,f u=π x → u^(p^b)=1 →
 ∀ h∈H,((u:G)⁻¹*x)*h=h*((u:G)⁻¹*x))) := by
  classical
  intro G Q _ _ H _ π p _ f _ hp hc hs hperf x b hx
  constructor
  · have hcop : (Nat.card f.ker).Coprime (p^b) := by
      rw [Nat.card_eq_fintype_card]; exact (hp.pow_left b).symm
    obtain ⟨a,ha⟩ := hs (π x)
    have hk : a^(p^b) ∈ f.ker := by rw [MonoidHom.mem_ker,map_pow,ha,hx]
    obtain ⟨z,hz⟩ := (powCoprime hcop).surjective ⟨a^(p^b),hk⟩
    have hz' : (z:H)^(p^b) = a^(p^b) := by
      rw [powCoprime_apply] at hz
      exact congrArg Subtype.val hz
    have hf : f (a*z.val⁻¹)=π x := by
      rw [map_mul,map_inv,show f z.val=1 from z.property,inv_one,mul_one,ha]
    have hcom : Commute a z.val := Subgroup.mem_center_iff.mp (hc z.property) a
    have hu : (a*z.val⁻¹)^(p^b)=1 := by
      rw [hcom.inv_right.mul_pow,inv_pow,hz',mul_inv_cancel]
    refine ⟨a*z.val⁻¹,⟨hf,hu⟩,?_⟩
    rintro v ⟨hv,hv'⟩
    let u := a*z.val⁻¹
    have hker : v*u⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hv,show f u=π x from hf,mul_inv_cancel]
    have hu' : u^(p^b)=1 := hu
    have hco : Commute (v*u⁻¹) u := (show Commute u (v*u⁻¹) from
      Subgroup.mem_center_iff.mp (hc hker) u).symm
    have hvu := hco.mul_pow (p^b)
    rw [inv_mul_cancel_right,hv',hu',mul_one] at hvu
    have he : (⟨v*u⁻¹,hker⟩ : f.ker)=1 := by
      apply (powCoprime hcop).injective
      rw [powCoprime_apply,powCoprime_apply,one_pow]
      exact Subtype.ext hvu.symm
    exact mul_inv_eq_one.mp (congrArg Subtype.val he)
  · intro u hu _ t ht
    let z := (u:G)⁻¹*x
    have hz : π z=1 := by
      change π ((u:G)⁻¹*x)=1
      change π (u:G)=π x at hu
      rw [map_mul,map_inv,hu,inv_mul_cancel]
    let g : MulAut H := MulAut.conjNormal z
    have hcentral (a:H) : g a*a⁻¹ ∈ Subgroup.center H := by
      apply hc
      change π (z*(a:G)*z⁻¹*(a:G)⁻¹)=1
      simp [hz]
    let δ : H →* Subgroup.center H :=
      { toFun := fun a => ⟨g a*a⁻¹,hcentral a⟩
        map_one' := by apply Subtype.ext;change g 1 * (1:H)⁻¹=1;simp
        map_mul' := by
          intro a b
          apply Subtype.ext
          change g (a*b)*(a*b)⁻¹=(g a*a⁻¹)*(g b*b⁻¹)
          have hc' := Subgroup.mem_center_iff.mp (hcentral b) a⁻¹
          rw [map_mul,mul_inv_rev,mul_assoc (g a) a⁻¹,hc']
          simp only [mul_assoc] }
    have hk : (⟨t,ht⟩ : H) ∈ δ.ker :=
      Group.Abelianization.commutator_le_ker δ (by rw [hperf]; trivial)
    have hid : g ⟨t,ht⟩ * (⟨t,ht⟩:H)⁻¹=1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
    have hg : z*t*z⁻¹=t := congrArg Subtype.val (mul_inv_eq_one.mp hid)
    exact mul_inv_eq_iff_eq_mul.mp hg
end

section
namespace C2red
open scoped TensorProduct

private theorem etaleReduced (A S : Type) [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Algebra.IsStandardEtale A S] : IsReduced S := by
  have : IsReduced (FractionRing A ⊗[A] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight
    (R := A) (A := FractionRing A) (B := S))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A (FractionRing A)))

private theorem reduced (K R : Type) [Field K] [CommRing R] [Algebra K R]
    [Algebra.Smooth K R] : IsReduced R := by
  constructor
  intro x h
  by_contra hx
  let I : Ideal R := LinearMap.ker (LinearMap.mul R R x)
  have hn : I ≠ ⊤ := by
    intro he
    have h1 : (1:R) ∈ I := he.symm ▸ Submodule.mem_top
    change x * 1 = 0 at h1
    exact hx (by simpa using h1)
  obtain ⟨m,hm,hIm⟩ := Ideal.exists_le_maximal I hn
  obtain ⟨f,hf,n,_,_,_⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := m)
  have : IsReduced (Localization.Away f) :=
    etaleReduced (MvPolynomial (Fin n) K) (Localization.Away f)
  have he : algebraMap R (Localization.Away f) x = 0 :=
    IsReduced.eq_zero _ (h.map (algebraMap R (Localization.Away f)))
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := (IsLocalization.map_eq_zero_iff (.powers f) _ _).mp he
  apply hf
  apply hm.isPrime.mem_of_pow_mem k
  apply hIm
  change x * f^k = 0
  rw [mul_comm]
  exact hk

private theorem nil {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (x : R) (h : ∀ f : R →ₐ[K] K, f x = 0) : IsNilpotent x := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  rw [← mem_nilradical,nilradical,Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
  intro m hm
  have : m.IsMaximal := hm.2
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let g : R ⧸ m →ₐ[K] K := IsAlgClosed.lift
  apply (Ideal.Quotient.eq_zero_iff_mem (I := m)).mp
  apply g.injective
  rw [map_zero]
  exact h (g.comp (Ideal.Quotient.mkₐ K m))

private theorem geom {F K A : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    [CommRing A] [Algebra F A] [Algebra.Smooth F A] [Module.Finite F A]
    (φ : A →ₐ[F] K) (hφ : ∀ f : A →ₐ[F] K, f = φ) : Nonempty (A ≃ₐ[F] F) := by
  let B := K ⊗[F] A
  let g : B →ₐ[K] K := Algebra.TensorProduct.productLeftAlgHom (AlgHom.id K K) φ
  have hg (u : B →ₐ[K] K) : u = g := by
    apply Algebra.TensorProduct.ext
    · ext
    · exact (hφ _).trans (hφ _).symm
  have hr : IsReduced B := reduced K B
  have hin : Function.Injective g := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    apply nil (K := K)
    intro u
    rw [hg u,map_sub,hxy,sub_self]
  have hsu : Function.Surjective g := fun x => ⟨algebraMap K B x, g.commutes x⟩
  let e : B ≃ₐ[K] K := AlgEquiv.ofBijective g ⟨hin,hsu⟩
  have hd : Module.finrank F F = Module.finrank F A := by
    rw [Module.finrank_self, ← Module.finrank_baseChange (R := K) (S := F) (M' := A)]
    exact (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)).symm
  have := φ.toRingHom.domain_nontrivial
  have h₁ : Function.Injective (Algebra.ofId F A) := (algebraMap F A).injective
  have h₂ : Function.Surjective (Algebra.ofId F A) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (Algebra.ofId F A).toLinearMap)).mp h₁
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId F A) ⟨h₁,h₂⟩).symm⟩

private theorem smooth (F R : Type) [Field F] [CommRing R] [Algebra F R]
    [Algebra.Smooth F R] [Module.Finite F R] (I : Ideal R) : Algebra.Smooth F (R ⧸ I) := by
  have := reduced F R
  have := IsArtinianRing.of_finite F R
  have := IsArtinianRing.isSemisimpleRing_of_isReduced R
  obtain ⟨e,he,hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have : IsLocalization.Away (1-e) (R ⧸ I) :=
    IsLocalization.away_of_isIdempotentElem he.one_sub
      (Ideal.mk_ker.trans (by simpa using hI)) Ideal.Quotient.mk_surjective
  have : Algebra.Smooth R (R ⧸ I) := Algebra.Smooth.of_isLocalization_Away (1-e)
  exact Algebra.Smooth.comp F R (R ⧸ I)
end C2red

open scoped Classical in
private theorem hcc2p1 : ((∀ (F K R:Type) [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
 [CommRing R] [Algebra F R] [Algebra.Smooth F R] [Module.Finite F R],
 ∀ I:Ideal R, Algebra.Smooth F (R ⧸ I) ∧ Module.Finite F (R ⧸ I) ∧
 ((∃! φ:R →ₐ[F] K, ∀ t∈I, φ t=0) → Nonempty ((R ⧸ I) ≃ₐ[F] F)))) := by
  classical
  intro F K R _ _ _ _ _ _ _ _ I
  have hs := C2red.smooth F R I
  refine ⟨hs,inferInstance,?_⟩
  rintro ⟨φ,hφ,huni⟩
  apply C2red.geom (Ideal.Quotient.liftₐ I φ hφ)
  intro f
  apply Ideal.Quotient.algHom_ext F
  change f.comp (Ideal.Quotient.mkₐ F I) = φ
  apply huni
  intro x hx
  simp [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
end

section
open scoped Classical in
private theorem hcc2p2 : ((∀ (G T:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 (H:Subgroup G) (l:Filter T) (a:T → G) (u z:G),
 (∀ t,a t∈H) → (∀ h∈H,z*h=h*z) →
 Filter.Tendsto (fun t => a t*u*(a t)⁻¹) l (nhds 1) →
 Filter.Tendsto (fun t => a t*(u*z)*(a t)⁻¹) l (nhds z))) := by
  classical
  intro G T _ _ _ H l a u z ha hz h
  have h' := h.mul (tendsto_const_nhds (x := z))
  rw [one_mul] at h'
  refine h'.congr' (Filter.Eventually.of_forall fun t => ?_)
  have hc := hz _ (H.inv_mem (ha t))
  change a t*u*(a t)⁻¹*z=a t*(u*z)*(a t)⁻¹
  rw [mul_assoc,←hc]
  simp only [mul_assoc]
end

section
open scoped Classical in
private theorem hcc2p3 : ((∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (H J:Submodule F E),
 IsCompl H J → ∀ x:E,
 ∃! z:H×J,x=z.1.val+z.2.val)) := by
  classical
  intro F E _ _ _ H J hc x
  obtain ⟨u,v,h,h'⟩ := Submodule.existsUnique_add_of_isCompl hc x
  exact ⟨(u,v),h.symm,fun z hz => Prod.ext (h' _ _ hz.symm).1 (h' _ _ hz.symm).2⟩
end

section
open scoped Classical in
private theorem hcc2p4 : ((∀ (L K:Type) [Field L] [Field K] [Algebra L K] [IsAlgClosed K]
 (p:ℕ) [Fact p.Prime] [CharP L p] [CharP K p]
 (A:Matrix (Fin p) (Fin p) L),
 5≤p → (∃ b:ℕ,∃ c:L,A^(p^b)=c • (1:Matrix (Fin p) (Fin p) L)) →
 ∃ ell:K,
 A.charpoly.map (algebraMap L K)=(Polynomial.X-Polynomial.C ell)^p ∧
 (A.map (algebraMap L K)-ell • 1)^p=0 ∧
 (∃ c:L,algebraMap L K c=ell^p) ∧
 (IsUnit A → ell≠0) ∧
 ∀ l:L,algebraMap L K l=ell →
 (A-l • 1)^p=0 ∧ Matrix.trace (A-l • 1)=0 ∧
 (l≠0 → ∃ u:Matrix.SpecialLinearGroup (Fin p) L,
 (u:Matrix (Fin p) (Fin p) L)=l⁻¹ • A ∧
 ((u:Matrix (Fin p) (Fin p) L)-1)^p=0))) := by
  classical
  intro L K _ _ _ _ p _ _ _ A hp hs
  have : Nonempty (Fin p) := ⟨⟨0,by omega⟩⟩
  obtain ⟨b,c,hA⟩ := hs
  let e := algebraMap L K
  let B := e.mapMatrix A
  have hpow : 0 < p^b := pow_pos (by omega) _
  obtain ⟨ell,hell⟩ := IsAlgClosed.exists_pow_nat_eq (e c) hpow
  have he (l:L) : e.mapMatrix (l • (1:Matrix (Fin p) (Fin p) L)) = e l • (1:Matrix (Fin p) (Fin p) K) := by
    ext i j
    by_cases hij : i=j <;> simp [hij]
  let N := B - ell • (1:Matrix (Fin p) (Fin p) K)
  have hn : IsNilpotent N := by
    refine ⟨p^b,?_⟩
    have hc : Commute B (ell • (1:Matrix (Fin p) (Fin p) K)) := by
      show B * _ = _ * B
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    unfold N B
    rw [sub_pow_char_pow_of_commute p b hc,← map_pow,hA,he,smul_pow,one_pow,hell,sub_self]
  have hch : N.charpoly = Polynomial.X ^ p := by
    have ht := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
    simpa only [Fintype.card_fin] using sub_eq_zero.mp ht
  have hnil : N^p = 0 := by
    have h := Matrix.aeval_self_charpoly N
    rw [hch,map_pow,Polynomial.aeval_X] at h
    exact h
  have hB : B.charpoly = (Polynomial.X-Polynomial.C ell)^p := by
    have hs' : B = N-Matrix.scalar (Fin p) (-ell) := by
      rw [map_neg,sub_neg_eq_add,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
      exact (sub_add_cancel B _).symm
    rw [hs',Matrix.charpoly_sub_scalar,hch,Polynomial.pow_comp,Polynomial.X_comp,
      map_neg,sub_eq_add_neg]
  have hdet : e A.det = ell^p := by
    rw [e.map_det]
    change B.det = _
    rw [Matrix.det_eq_sign_charpoly_coeff,hB,Fintype.card_fin,Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,← mul_pow]
    simp
  have hcp : A.charpoly.map e = (Polynomial.X-Polynomial.C ell)^p := by
    rw [← Matrix.charpoly_map]
    exact hB
  refine ⟨ell,hcp,hnil,⟨A.det,hdet⟩,?_,?_⟩
  · intro hu hzero
    rw [hzero,zero_pow (by omega : p ≠ 0)] at hdet
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero (e.injective (by rw [hdet,map_zero]))
  intro l hl
  change e l = ell at hl
  have hx : (A - l • 1)^p = 0 := by
    have hmap : e.mapMatrix ((A - l • 1)^p) = 0 := by
      rw [map_pow,map_sub,he,hl]
      exact hnil
    ext i j
    apply e.injective
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun M:Matrix (Fin p) (Fin p) K => M i j) hmap
  refine ⟨hx,(Matrix.isNilpotent_trace_of_isNilpotent (show IsNilpotent (A-l • 1) from ⟨p,hx⟩)).eq_zero,?_⟩
  intro hl'
  have hdet' : A.det = l^p := e.injective (by rw [map_pow,hl,hdet])
  have hu : (l⁻¹ • A).det = 1 := by
    rw [Matrix.det_smul,Fintype.card_fin,hdet',← mul_pow,inv_mul_cancel₀ hl',one_pow]
  refine ⟨⟨l⁻¹ • A,hu⟩,rfl,?_⟩
  change (l⁻¹ • A - 1)^p = 0
  rw [show l⁻¹ • A - 1 = l⁻¹ • (A-l • 1) by rw [smul_sub,inv_smul_smul₀ hl'],
    smul_pow,hx,smul_zero]
end

section
open scoped Classical in
private theorem hcc2p5 : ((∀ (F R:Type) [Field F] [CommRing R] [Algebra F R]
 [Algebra.Smooth F R] [Module.Finite F R] (p:ℕ) [Fact p.Prime] [CharP F p] (t:R),
 t^p=1 →
 (∀ x:R,∃ f:Polynomial F,Polynomial.aeval t f=x) →
 t=1 ∧ Function.Surjective (algebraMap F R) ∧
 ∀ (S G:Type) [CommRing S] [Algebra F S] [Group G]
 (f:Matrix.SpecialLinearGroup (Fin p) S →* G),
 Nonempty ((R →ₐ[F] S) ≃ f.ker) → Function.Injective f)) := by
  classical
  intro F R _ _ _ _ _ p _ _ t ht hg
  have he : t = 1 := by
    rcases subsingleton_or_nontrivial R with h|h
    · exact h.elim _ _
    have : CharP R p := charP_of_injective_algebraMap (algebraMap F R).injective p
    have := C2red.reduced F R
    exact sub_eq_zero.mp (IsReduced.eq_zero (t - 1) ⟨p,by
      rw [sub_pow_char, ht, one_pow, sub_self]⟩)
  have hs : Function.Surjective (algebraMap F R) := by
    intro x
    obtain ⟨g, rfl⟩ := hg x
    refine ⟨Polynomial.aeval (1:F) g, ?_⟩
    rw [← Polynomial.aeval_algebraMap_apply R, map_one, he]
  refine ⟨he, hs, ?_⟩
  intro S G _ _ _ f h
  obtain ⟨e⟩ := h
  have hu : Subsingleton (R →ₐ[F] S) := by
    constructor
    intro u v
    ext x
    obtain ⟨z,rfl⟩ := hs x
    rw [u.commutes,v.commutes]
  have hk : Subsingleton f.ker := e.surjective.subsingleton
  apply (MonoidHom.ker_eq_bot_iff f).mp
  exact eq_bot_iff.mpr fun x hx =>
    show x = 1 from congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : f.ker) 1)
end

section
open scoped Classical in
private theorem hcc2p6 : ((∀ (G Q:Type) [Group G] [Group Q] (π:G →* Q) (p:ℕ) [Fact p.Prime],
 π.ker≤Subgroup.center G →
 (∀ (u:G) (b:ℕ),π u=1 → u^(p^b)=1 → u=1) →
 ∀ (u v:G) (a b:ℕ),u^(p^a)=1 → v^(p^b)=1 →
 π u=π v → u=v)) := by
  classical
  intro G Q _ _ π p _ hc h u v a b hu hv he
  have hk : u*v⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hco : Commute u v := by
    have ht := Subgroup.mem_center_iff.mp (hc hk) v
    have hs := congrArg (fun z => z*v) ht
    change u*v = v*u
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using hs.symm
  apply mul_inv_eq_one.mp
  apply h _ (a+b) hk
  rw [hco.inv_right.mul_pow,inv_pow]
  conv_lhs =>
    lhs
    rw [pow_add,pow_mul,hu,one_pow]
  rw [Nat.add_comm a b,pow_add,pow_mul,hv,one_pow,inv_one,mul_one]
end

section
open scoped Classical in
private theorem hcc2p7 : ((∀ (F:Type) [Field F] (n:ℕ)
 (E:Submodule F (Matrix (Fin n) (Fin n) F)) (Q:Type)
 [AddCommGroup Q] [Module F Q] (π:E →ₗ[F] Q),
 (∀ z∈LinearMap.ker π,∀ x:E,z.val*x.val=x.val*z.val) →
 (∀ z∈LinearMap.ker π,IsNilpotent z.val → z=0) →
 ∀ u v:E,IsNilpotent u.val → IsNilpotent v.val → π u=π v → u=v)) := by
  classical
  intro F _ n E Q _ _ π hc h u v hu hv he
  have hk : u-v ∈ LinearMap.ker π := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hco : Commute u.val v.val := by
    have ht := hc _ hk v
    change (u.val-v.val)*v.val = v.val*(u.val-v.val) at ht
    rw [sub_mul,mul_sub] at ht
    exact sub_left_inj.mp ht
  exact sub_eq_zero.mp (h _ hk (hco.isNilpotent_sub hu hv))
end

section
open scoped Classical in
private theorem hcc2p8 : ((∀ (K G:Type) [Field K] [Group G] (p:ℕ) [Fact p.Prime] [CharP K p]
 (J:Subgroup G),
 let GLM := (Matrix (Fin p) (Fin p) K)ˣ
 let Q := GLM ⧸ Subgroup.center GLM
 let toQ := QuotientGroup.mk' (Subgroup.center GLM)
 ∀ (proj:G →* Q) (eta:Matrix.SpecialLinearGroup (Fin p) K →* J),
 let f := proj.comp J.subtype
 f.ker≤Subgroup.center J →
 (∀ (u:J) (b:ℕ),f u=1 → u^(p^b)=1 → u=1) →
 (∀ z,f (eta z)=toQ (Matrix.SpecialLinearGroup.toGL z)) →
 ∀ (A:GLM) (x:G) (u:J) (b:ℕ)
 (Z:Matrix.SpecialLinearGroup (Fin p) K) (ell:Kˣ),
 proj x=toQ A → f u=proj x → u^(p^b)=1 →
 (A:Matrix (Fin p) (Fin p) K)=(ell:K) • (Z:Matrix (Fin p) (Fin p) K) →
 ((Z:Matrix (Fin p) (Fin p) K)-1)^p=0 → eta Z=u)) := by
  classical
  intro K G _ _ p _ _ J GLM Q toQ proj eta f hc h he A x u b Z ell hx hu hp ha hz
  have huZ : Z^p=1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow,Matrix.SpecialLinearGroup.coe_one]
    rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow,sub_eq_zero] at hz
    exact hz
  apply hcc2p6 J Q f p hc h (eta Z) u 1 b _ hp
  · rw [he,hu,hx]
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_center_iff]
    intro W
    apply Units.ext
    let Z' := Matrix.SpecialLinearGroup.toGL Z
    have heq : (↑(Z'⁻¹):Matrix (Fin p) (Fin p) K)*(↑Z':Matrix (Fin p) (Fin p) K)=1 :=
      Units.inv_mul Z'
    change W.val * ((Z'⁻¹).val * A.val) = ((Z'⁻¹).val * A.val) * W.val
    rw [ha]
    have heq2 : (↑(Z'⁻¹) : Matrix (Fin p) (Fin p) K)*(Z:Matrix (Fin p) (Fin p) K)=1 := heq
    rw [mul_smul_comm,heq2,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  · rw [pow_one,←map_pow,huZ,map_one]
end

section
open scoped Classical in
private theorem hcc2p9 : ((∀ (K:Type) [Field K] (p d:ℕ) [Fact p.Prime] [CharP K p]
 (E:Submodule K (Matrix (Fin d) (Fin d) K)),
 let M := Matrix (Fin p) (Fin p) K
 let SL := LinearMap.ker (Matrix.traceLinearMap (Fin p) K K:M →ₗ[K] K)
 let C := Submodule.span K ({(1:M)}:Set M)
 ∀ (eta:SL →ₗ[K] E) (proj:E →ₗ[K] (M ⧸ C)),
 (∀ z,proj (eta z)=C.mkQ z.val) →
 (∀ z:SL,IsNilpotent z.val → IsNilpotent (eta z).val) →
 (∀ z∈LinearMap.ker proj,∀ x:E,z.val*x.val=x.val*z.val) →
 (∀ z∈LinearMap.ker proj,IsNilpotent z.val → z=0) →
 ∀ (A:M) (ell:K) (Z:SL) (u:E),
 Z.val=A-ell • 1 → IsNilpotent Z.val →
 IsNilpotent u.val → proj u=C.mkQ A → eta Z=u)) := by
  classical
  intro K _ p d _ _ E M SL C eta proj he hn hc hk A ell Z u hz hZ hu h
  apply hcc2p7 K d E (M ⧸ C) proj hc hk _ _ (hn Z hZ) hu
  rw [he,h,hz]
  apply (Submodule.Quotient.eq C).mpr
  rw [sub_right_comm,sub_self,zero_sub]
  exact C.neg_mem (C.smul_mem ell (Submodule.subset_span (Set.mem_singleton _)))
end

section
namespace HCC2D
open scoped TensorProduct
open Matrix

private theorem joinFields (L M N : Type) [Field L] [Field M] [Field N]
    [Algebra L M] [Algebra L N] : ∃ (T : Type) (_ : Field T) (f : M →+* T) (g : N →+* T),
      ∀ x, f (algebraMap L M x) = g (algebraMap L N x) := by
  classical
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (M ⊗[L] N)
  let : Field ((M ⊗[L] N) ⧸ I) := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  refine ⟨_,inferInstance,π.comp Algebra.TensorProduct.includeLeftRingHom,
    π.comp Algebra.TensorProduct.includeRight.toRingHom, fun x => ?_⟩
  exact congrArg π (DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
    (R := L) (A := M) (B := N)) x)

private theorem uniquePart {T : Type} [Field T] {n : ℕ}
    (A B U V : Matrix (Fin n) (Fin n) T)
    (P Q : (Matrix (Fin n) (Fin n) T)ˣ) (a b : Fin n → T)
    (hA : A = P.val * diagonal a * (P⁻¹).val)
    (hB : B = Q.val * diagonal b * (Q⁻¹).val)
    (hU : IsNilpotent U) (hV : IsNilpotent V)
    (ha : Commute A U) (hb : Commute B V)
    (he : A+U=B+V) : A=B := by
  classical
  let H := fun W : Matrix (Fin n) (Fin n) T => (P⁻¹).val * W * Q.val
  have hH (W : Matrix (Fin n) (Fin n) T) (i j : Fin n) :
      (a i - b j) * H W i j = H (A*W-W*B) i j := by
    have hu : (P⁻¹).val * A = diagonal a * (P⁻¹).val := by
      rw [hA,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul]
    have hv : B * Q.val = Q.val * diagonal b := by
      rw [hB,mul_assoc,Units.inv_mul,mul_one]
    have how : H (A*W-W*B) = diagonal a * H W - H W * diagonal b := by
      unfold H
      rw [mul_sub,sub_mul,← mul_assoc _ A,hu,mul_assoc _ (W*B),mul_assoc W B,hv]
      simp only [mul_assoc]
    rw [how,Matrix.sub_apply,diagonal_mul,mul_diagonal,sub_mul,mul_comm (b j)]
  obtain ⟨r,hr⟩ := hU
  obtain ⟨s,hs⟩ := hV
  have hzero : H (A-B) = 0 := by
    ext i j
    rw [Matrix.zero_apply,← show A*1-1*B=A-B by simp,← hH]
    by_cases h : a i = b j
    · rw [h,sub_self,zero_mul]
    have hi (m k l : ℕ) (hh : r+s ≤ k+l+m) : H (U^k*V^l) i j = 0 := by
      induction m generalizing k l with
      | zero =>
        by_cases hk : r ≤ k
        · rw [pow_eq_zero_of_le hk hr]
          simp [H]
        have hl : s ≤ l := by omega
        rw [pow_eq_zero_of_le hl hs]
        simp [H]
      | succ m ih =>
        have hx : A-B=V-U := by exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
        have hy : A*(U^k*V^l)-(U^k*V^l)*B = U^k*V^(l+1)-U^(k+1)*V^l := by
          calc
            _ = U^k*(A-B)*V^l := by
              rw [mul_sub,sub_mul,← (ha.pow_right k).eq,mul_assoc _ B, (hb.pow_right l).eq]
              simp only [mul_assoc]
            _ = _ := by rw [hx,mul_sub,sub_mul,pow_succ' V,pow_succ U,mul_assoc]
        apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h)
        rw [hH,hy]
        have hsub (X Y : Matrix (Fin n) (Fin n) T) : H (X-Y)=H X-H Y := by
          simp only [H,mul_sub,sub_mul]
        rw [hsub,Matrix.sub_apply,ih k (l+1) (by omega),ih (k+1) l (by omega),sub_zero]
    have h₀ : H 1 i j = 0 := by simpa using hi (r+s) 0 0 (by omega)
    rw [h₀,mul_zero]
  have hz := congrArg (fun W : Matrix (Fin n) (Fin n) T => P.val * W * (Q⁻¹).val) hzero
  simp only [H,← mul_assoc,Units.mul_inv,one_mul,mul_zero,zero_mul] at hz
  rw [mul_assoc,Units.mul_inv,mul_one] at hz
  exact sub_eq_zero.mp hz

end HCC2D
open scoped Classical in
private theorem hcc2p10 : ((∀ (F L K:Type) [Field F] [Field L] [Field K]
 [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
 [Algebra L K] [IsAlgClosed K] (n:ℕ)
 (X:Matrix (Fin n) (Fin n) F) (S N:Matrix (Fin n) (Fin n) L)
 (P:(Matrix (Fin n) (Fin n) K)ˣ) (a:Fin n → K) (group:Bool),
 S.map (algebraMap L K)=(P:Matrix (Fin n) (Fin n) K)*
 Matrix.diagonal a*(↑(P⁻¹):Matrix (Fin n) (Fin n) K) →
 S*N=N*S → IsNilpotent N →
 (if group then IsUnit S ∧ X.map (algebraMap F L)=S*(1+N)
 else X.map (algebraMap F L)=S+N) →
 ∃ S₀:Matrix (Fin n) (Fin n) F,S₀.map (algebraMap F L)=S)) := by
  classical
  intro F L K _ _ _ _ _ _ _ _ n X S N P a group hS hSN hN hX
  have hcomm : Commute S N := hSN
  obtain ⟨U,hU,hc,hY⟩ : ∃ U : Matrix (Fin n) (Fin n) L, IsNilpotent U ∧ Commute S U ∧
      X.map (algebraMap F L)=S+U := by
    split_ifs at hX
    · refine ⟨S*N,hcomm.isNilpotent_mul_left hN,(Commute.refl S).mul_right hcomm,?_⟩
      rw [hX.2,mul_add,mul_one]
    exact ⟨N,hN,hcomm,hX⟩
  have hfix (σ : L ≃ₐ[F] L) (i j : Fin n) : σ (S i j) = S i j := by
    let ι₀ := algebraMap L K
    let ι₁ := ι₀.comp σ.toAlgHom.toRingHom
    obtain ⟨T,_,f,g,h⟩ := @HCC2D.joinFields L K K _ _ _ ι₀.toAlgebra ι₁.toAlgebra
    change ∀ x, f (ι₀ x) = g (ι₀ (σ x)) at h
    let m : Matrix (Fin n) (Fin n) L →+* Matrix (Fin n) (Fin n) K := ι₀.mapMatrix
    let φ (u : K →+* T) : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) T := u.mapMatrix
    let J (u : K →+* T) := Units.map (φ u).toMonoidHom P
    have hdiag (u : K →+* T) : φ u (m S) = (J u).val * Matrix.diagonal (u ∘ a) *
        ((J u)⁻¹).val := by
      change φ u (S.map (algebraMap L K)) = _
      rw [hS,map_mul,map_mul]
      have hd : φ u (Matrix.diagonal a) = Matrix.diagonal (u ∘ a) :=
        Matrix.diagonal_map (map_zero u)
      rw [hd]
      rfl
    have he : φ f (m S) + φ f (m U) = φ g (m S) + φ g (m U) := by
      rw [← map_add,← map_add,← map_add,← map_add,← hY]
      ext i j
      change f (ι₀ (algebraMap F L (X i j))) = g (ι₀ (algebraMap F L (X i j)))
      rw [h,σ.commutes]
    have hh := HCC2D.uniquePart _ _ _ _ _ _ _ _ (hdiag f) (hdiag g)
      ((hU.map m).map (φ f)) ((hU.map m).map (φ g))
      ((hc.map m).map (φ f)) ((hc.map m).map (φ g)) he
    apply ι₀.injective
    apply g.injective
    rw [← h]
    exact congrArg (fun M => M i j) hh
  have h (i j : Fin n) : ∃ x : F, algebraMap F L x = S i j :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (S i j)).mpr (fun σ => hfix σ i j)
  choose S₀ hS₀ using h
  exact ⟨Matrix.of S₀,Matrix.ext fun i j => hS₀ i j⟩
end

theorem Conjectures.EdgePublic.HcRemoveGoodFactorAndSeparableLifts : (by
  classical
  exact ((∀ (G Q:Type) [Group G] [Group Q] (H:Subgroup G) [H.Normal]
 (π:G →* Q) (p:ℕ) [Fact p.Prime],
 let f := π.comp H.subtype
 ∀ [Fintype f.ker],
 Nat.Coprime p (Fintype.card f.ker) →
 f.ker≤Subgroup.center H → Function.Surjective f → commutator H=⊤ →
 ∀ (x:G) (b:ℕ),(π x)^(p^b)=1 →
 (∃! u:H,f u=π x ∧ u^(p^b)=1) ∧
 ∀ u:H,f u=π x → u^(p^b)=1 →
 ∀ h∈H,((u:G)⁻¹*x)*h=h*((u:G)⁻¹*x)) ∧
 (∀ (F K R:Type) [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
 [CommRing R] [Algebra F R] [Algebra.Smooth F R] [Module.Finite F R],
 ∀ I:Ideal R, Algebra.Smooth F (R ⧸ I) ∧ Module.Finite F (R ⧸ I) ∧
 ((∃! φ:R →ₐ[F] K, ∀ t∈I, φ t=0) → Nonempty ((R ⧸ I) ≃ₐ[F] F))) ∧
 (∀ (G T:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 (H:Subgroup G) (l:Filter T) (a:T → G) (u z:G),
 (∀ t,a t∈H) → (∀ h∈H,z*h=h*z) →
 Filter.Tendsto (fun t => a t*u*(a t)⁻¹) l (nhds 1) →
 Filter.Tendsto (fun t => a t*(u*z)*(a t)⁻¹) l (nhds z)) ∧
 (∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (H J:Submodule F E),
 IsCompl H J → ∀ x:E,
 ∃! z:H×J,x=z.1.val+z.2.val) ∧
 (∀ (L K:Type) [Field L] [Field K] [Algebra L K] [IsAlgClosed K]
 (p:ℕ) [Fact p.Prime] [CharP L p] [CharP K p]
 (A:Matrix (Fin p) (Fin p) L),
 5≤p → (∃ b:ℕ,∃ c:L,A^(p^b)=c • (1:Matrix (Fin p) (Fin p) L)) →
 ∃ ell:K,
 A.charpoly.map (algebraMap L K)=(Polynomial.X-Polynomial.C ell)^p ∧
 (A.map (algebraMap L K)-ell • 1)^p=0 ∧
 (∃ c:L,algebraMap L K c=ell^p) ∧
 (IsUnit A → ell≠0) ∧
 ∀ l:L,algebraMap L K l=ell →
 (A-l • 1)^p=0 ∧ Matrix.trace (A-l • 1)=0 ∧
 (l≠0 → ∃ u:Matrix.SpecialLinearGroup (Fin p) L,
 (u:Matrix (Fin p) (Fin p) L)=l⁻¹ • A ∧
 ((u:Matrix (Fin p) (Fin p) L)-1)^p=0)) ∧
 (∀ (F R:Type) [Field F] [CommRing R] [Algebra F R]
 [Algebra.Smooth F R] [Module.Finite F R] (p:ℕ) [Fact p.Prime] [CharP F p] (t:R),
 t^p=1 →
 (∀ x:R,∃ f:Polynomial F,Polynomial.aeval t f=x) →
 t=1 ∧ Function.Surjective (algebraMap F R) ∧
 ∀ (S G:Type) [CommRing S] [Algebra F S] [Group G]
 (f:Matrix.SpecialLinearGroup (Fin p) S →* G),
 Nonempty ((R →ₐ[F] S) ≃ f.ker) → Function.Injective f) ∧
 (∀ (G Q:Type) [Group G] [Group Q] (π:G →* Q) (p:ℕ) [Fact p.Prime],
 π.ker≤Subgroup.center G →
 (∀ (u:G) (b:ℕ),π u=1 → u^(p^b)=1 → u=1) →
 ∀ (u v:G) (a b:ℕ),u^(p^a)=1 → v^(p^b)=1 →
 π u=π v → u=v) ∧
 (∀ (F:Type) [Field F] (n:ℕ)
 (E:Submodule F (Matrix (Fin n) (Fin n) F)) (Q:Type)
 [AddCommGroup Q] [Module F Q] (π:E →ₗ[F] Q),
 (∀ z∈LinearMap.ker π,∀ x:E,z.val*x.val=x.val*z.val) →
 (∀ z∈LinearMap.ker π,IsNilpotent z.val → z=0) →
 ∀ u v:E,IsNilpotent u.val → IsNilpotent v.val → π u=π v → u=v) ∧
 (∀ (K G:Type) [Field K] [Group G] (p:ℕ) [Fact p.Prime] [CharP K p]
 (J:Subgroup G),
 let GLM := (Matrix (Fin p) (Fin p) K)ˣ
 let Q := GLM ⧸ Subgroup.center GLM
 let toQ := QuotientGroup.mk' (Subgroup.center GLM)
 ∀ (proj:G →* Q) (eta:Matrix.SpecialLinearGroup (Fin p) K →* J),
 let f := proj.comp J.subtype
 f.ker≤Subgroup.center J →
 (∀ (u:J) (b:ℕ),f u=1 → u^(p^b)=1 → u=1) →
 (∀ z,f (eta z)=toQ (Matrix.SpecialLinearGroup.toGL z)) →
 ∀ (A:GLM) (x:G) (u:J) (b:ℕ)
 (Z:Matrix.SpecialLinearGroup (Fin p) K) (ell:Kˣ),
 proj x=toQ A → f u=proj x → u^(p^b)=1 →
 (A:Matrix (Fin p) (Fin p) K)=(ell:K) • (Z:Matrix (Fin p) (Fin p) K) →
 ((Z:Matrix (Fin p) (Fin p) K)-1)^p=0 → eta Z=u) ∧
 (∀ (K:Type) [Field K] (p d:ℕ) [Fact p.Prime] [CharP K p]
 (E:Submodule K (Matrix (Fin d) (Fin d) K)),
 let M := Matrix (Fin p) (Fin p) K
 let SL := LinearMap.ker (Matrix.traceLinearMap (Fin p) K K:M →ₗ[K] K)
 let C := Submodule.span K ({(1:M)}:Set M)
 ∀ (eta:SL →ₗ[K] E) (proj:E →ₗ[K] (M ⧸ C)),
 (∀ z,proj (eta z)=C.mkQ z.val) →
 (∀ z:SL,IsNilpotent z.val → IsNilpotent (eta z).val) →
 (∀ z∈LinearMap.ker proj,∀ x:E,z.val*x.val=x.val*z.val) →
 (∀ z∈LinearMap.ker proj,IsNilpotent z.val → z=0) →
 ∀ (A:M) (ell:K) (Z:SL) (u:E),
 Z.val=A-ell • 1 → IsNilpotent Z.val →
 IsNilpotent u.val → proj u=C.mkQ A → eta Z=u) ∧
 (∀ (F L K:Type) [Field F] [Field L] [Field K]
 [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
 [Algebra L K] [IsAlgClosed K] (n:ℕ)
 (X:Matrix (Fin n) (Fin n) F) (S N:Matrix (Fin n) (Fin n) L)
 (P:(Matrix (Fin n) (Fin n) K)ˣ) (a:Fin n → K) (group:Bool),
 S.map (algebraMap L K)=(P:Matrix (Fin n) (Fin n) K)*
 Matrix.diagonal a*(↑(P⁻¹):Matrix (Fin n) (Fin n) K) →
 S*N=N*S → IsNilpotent N →
 (if group then IsUnit S ∧ X.map (algebraMap F L)=S*(1+N)
 else X.map (algebraMap F L)=S+N) →
 ∃ S₀:Matrix (Fin n) (Fin n) F,S₀.map (algebraMap F L)=S))) := by
  exact ⟨hcc2p0, hcc2p1, hcc2p2, hcc2p3, hcc2p4, hcc2p5, hcc2p6, hcc2p7, hcc2p8, hcc2p9, hcc2p10⟩
