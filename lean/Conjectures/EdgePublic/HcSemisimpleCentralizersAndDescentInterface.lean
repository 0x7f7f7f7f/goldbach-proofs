import Mathlib

section
open scoped Classical in
private theorem hcc7p0 : ((∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (r t:ℕ) (b:Module.Basis (Fin r ⊕ Fin t) F E)
 (group:Bool) (value diff:Fin t → F) (T:Module.End F E),
 let c:=fun i => if group then value i-1 else diff i
 (∀ j,T (b (Sum.inl j))=0) →
 (∀ i,T (b (Sum.inr i))=c i • b (Sum.inr i)) →
 LinearMap.ker T=Submodule.span F
  {x:E | (∃ j,x=b (Sum.inl j)) ∨ ∃ i,c i=0 ∧ x=b (Sum.inr i)} ∧
 Module.finrank F (LinearMap.ker T)=r+Nat.card {i:Fin t | c i=0})) := by
  classical
  intro F E _ _ _ r t b group value diff T c hl hr
  let S := {x:E | (∃ j,x=b (Sum.inl j)) ∨ ∃ i,c i=0 ∧ x=b (Sum.inr i)}
  have hker : LinearMap.ker T = Submodule.span F S := by
    apply le_antisymm
    · intro x hx
      have he := LinearMap.mem_ker.mp hx
      rw [← b.sum_repr x,Fintype.sum_sum_type] at he ⊢
      apply Submodule.add_mem
      · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span (show b (Sum.inl i) ∈ S from .inl ⟨i,rfl⟩)))
      apply Submodule.sum_mem
      intro i _
      by_cases hi : c i = 0
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span (show b (Sum.inr i) ∈ S from .inr ⟨i,hi,rfl⟩))
      have hz := congrArg (fun y => b.repr y (Sum.inr i)) he
      have hz' : b.repr x (Sum.inr i) = 0 := by
        simpa [hl,hr,Finsupp.single_apply,hi] using hz
      rw [hz',zero_smul]
      exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro x (⟨j,rfl⟩ | ⟨i,hi,rfl⟩)
      · exact LinearMap.mem_ker.mpr (hl j)
      · exact LinearMap.mem_ker.mpr (by rw [hr,hi,zero_smul])
  refine ⟨hker,?_⟩
  let f : (Fin r ⊕ {i : Fin t | c i = 0}) → (Fin r ⊕ Fin t) := Sum.map id Subtype.val
  have hf : Function.Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f,Subtype.ext_iff]
  have hs : S = Set.range (b ∘ f) := by
    ext x
    constructor
    · rintro (⟨j,rfl⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨Sum.inl j,rfl⟩
      · exact ⟨Sum.inr ⟨i,hi⟩,rfl⟩
    · rintro ⟨i|i,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨i.val,i.property,rfl⟩
  rw [hker,hs,finrank_span_eq_card (b.linearIndependent.comp f hf)]
  simp [Nat.card_eq_fintype_card]
end

section
open scoped Classical in
private theorem hcc7p1 : ((∀ (F A:Type) [Field F] [CommRing A] [Algebra F A]
 [Algebra A F] [IsScalarTower F A F] [Algebra.FinitePresentation F A]
 (r t dim:ℕ) (active:Finset (Fin t)),
 let d:=r+active.card
 let tangent:=Derivation F A F
 (tangent ≃ₗ[F] ((Fin r ⊕ active) → F)) →
 d≤dim → dim≤Module.finrank F tangent →
 (Algebra.Smooth F A ↔ dim=Module.finrank F tangent) →
 dim=d ∧ Algebra.Smooth F A)) := by
  classical
  intro F A _ _ _ _ _ _ r t dim active d tangent e h₁ h₂ h₃
  have he : Module.finrank F tangent = d := by
    rw [LinearEquiv.finrank_eq e]
    simp [d]
  have hd : dim = d := le_antisymm (h₂.trans_eq he) h₁
  exact ⟨hd,h₃.mpr (hd.trans he.symm)⟩
end

section
section
open scoped TensorProduct
namespace C7G
private lemma connected (A : Type) [CommRing A] (h : ∀ x:A,x*x=x → x=0 ∨ x=1) :
    IsPreconnected (Set.univ:Set (PrimeSpectrum A)) := by
  suffices PreconnectedSpace (PrimeSpectrum A) from @isPreconnected_univ _ _ this
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  let S : TopologicalSpace.Clopens (PrimeSpectrum A) := ⟨s,hs⟩
  let f := (PrimeSpectrum.isIdempotentElemEquivClopens (R:=A)).symm
  rcases h (f S).val (f S).property with hh | hh
  · left
    have : S=⊥ := f.injective (Subtype.ext (hh.trans
      (congrArg Subtype.val (PrimeSpectrum.isIdempotentElemEquivClopens_symm_bot (R:=A))).symm))
    exact congrArg (fun U : TopologicalSpace.Clopens (PrimeSpectrum A) => U.carrier) this
  · right
    have : S=⊤ := f.injective (Subtype.ext (hh.trans
      (congrArg Subtype.val (PrimeSpectrum.isIdempotentElemEquivClopens_symm_top (R:=A))).symm))
    exact congrArg (fun U : TopologicalSpace.Clopens (PrimeSpectrum A) => U.carrier) this
set_option maxHeartbeats 650000 in
private lemma vanish (F R : Type) [Field F] [CommRing R] [Algebra F R] [IsNoetherianRing R]
    (ε : R →ₐ[F] F) (h : ∀ x:R,x*x=x → x=0 ∨ x=1) (K : Type) [Field K] [Algebra F K]
    (x : R ⊗[F] K) (hx : x*x=x)
    (hz : Algebra.TensorProduct.map ε (AlgHom.id F K) x=0) : x=0 := by
  classical
  let b := Module.Free.chooseBasis F K
  let c := b.baseChange R
  let φ := Algebra.TensorProduct.map ε (AlgHom.id F K)
  have hcoef (i) (z:R ⊗[F] K) :
      ε (c.repr z i) = (b.baseChange F).repr (φ z) i := by
    induction z with
    | tmul r k => simp [c,φ]
    | add y z hy hz' => simp only [map_add,Finsupp.add_apply,hy,hz']
  let I := Ideal.span (Set.range (c.repr x))
  have hm (i) : c.repr x i ∈ I := Ideal.subset_span ⟨i,rfl⟩
  have hi : I ≤ RingHom.ker ε := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,hcoef,show φ x=0 from hz,map_zero,Finsupp.zero_apply]
  have ex : (∑ i ∈ (c.repr x).support,(c.repr x i) ⊗ₜ[F] b i)=x := by
    refine Eq.trans ?_ (c.linearCombination_repr x)
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [c,TensorProduct.smul_tmul']
  have he : IsIdempotentElem I := by
    refine le_antisymm Ideal.mul_le_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    change c.repr x i ∈ I*I
    have hh := congrArg (fun z => c.repr z i) hx
    rw [← hh]
    change c.repr (x*x) i ∈ I*I
    rw [← ex,Finset.sum_mul,map_sum,Finsupp.finsetSum_apply]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [Finset.mul_sum,map_sum,Finsupp.finsetSum_apply]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [c,Module.Basis.baseChange_repr_tmul]
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hm j) (hm k))
  obtain ⟨u,hu,hu'⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian I)).mp he
  rcases h u hu with h0 | h1
  · have hb : I=⊥ := hu'.trans (Submodule.span_singleton_eq_bot.mpr h0)
    apply c.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    exact (Submodule.mem_bot R).mp (hb ▸ hm i)
  · have ha : u ∈ I := hu' ▸ Submodule.subset_span (Set.mem_singleton _)
    have hn := RingHom.mem_ker.mp (hi ha)
    rw [h1,map_one] at hn
    exact (one_ne_zero hn).elim
theorem geo (F R : Type) [Field F] [CommRing R] [Algebra F R] [IsNoetherianRing R]
    (ε : R →ₐ[F] F) (h : ∀ x:R,x*x=x → x=0 ∨ x=1) (K : Type) [Field K] [Algebra F K] :
    IsPreconnected (Set.univ:Set (PrimeSpectrum (TensorProduct F K R))) := by
  refine connected _ fun e he => ?_
  let σ := Algebra.TensorProduct.comm F K R
  let φ := Algebra.TensorProduct.map ε (AlgHom.id F K)
  let g := Algebra.TensorProduct.lid F K
  have hx : IsIdempotentElem (σ e) := IsIdempotentElem.map he σ
  rcases ((hx.map φ).map g).eq_zero_or_one with h0|h1
  · have hz : φ (σ e)=0 := g.injective (h0.trans (map_zero g).symm)
    exact Or.inl (σ.injective ((vanish F R ε h K _ hx hz).trans (map_zero σ).symm))
  · have hz : φ (σ e)=1 := g.injective (h1.trans (map_one g).symm)
    have ht := vanish F R ε h K _ hx.one_sub (show φ (1-σ e)=0 by
      rw [map_sub,map_one,hz,sub_self])
    exact Or.inr (σ.injective ((sub_eq_zero.mp ht).symm.trans (map_one σ).symm))
end C7G
end
namespace B43A

theorem atom {R K : Type} [CommRing R] [IsNoetherianRing R] [Field K] (ev : R →+* K) :
    ∃ e : R, e*e=e ∧ ev e=1 ∧ ∀ f : R, f*f=f → ev f=1 → e*f=e := by
  let I := fun a : R => LinearMap.ker (LinearMap.mul R R a)
  let S : Set (Submodule R R) := {J | ∃ a : R, a*a=a ∧ ev a=1 ∧ J=I a}
  have hS : S.Nonempty := ⟨I 1,1,one_mul _,map_one ev,rfl⟩
  obtain ⟨_,⟨e,he,hev,rfl⟩,hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hS
  refine ⟨e,he,hev,?_⟩
  intro f hf hfv
  have hef : e*f*(e*f)=e*f := by rw [mul_mul_mul_comm,he,hf]
  have hsub : I e ≤ I (e*f) := by
    intro x hx
    change e*x=0 at hx
    change e*f*x=0
    rw [mul_comm e, mul_assoc,hx,mul_zero]
  have heq := eq_of_le_of_not_lt hsub
    (hmax _ ⟨e*f,hef,by rw [map_mul,hev,hfv,one_mul],rfl⟩)
  have ha : 1-e*f ∈ I e := by
    rw [heq]
    change e*f*(1-e*f)=0
    rw [mul_sub,mul_one,hef,sub_self]
  change e*(1-e*f)=0 at ha
  rw [mul_sub,mul_one,← mul_assoc,he] at ha
  exact (sub_eq_zero.mp ha).symm

end B43A

namespace C7D
private theorem trivialIdem {R : Type} [CommRing R] (h : IsPreconnected
    (Set.univ : Set (PrimeSpectrum R))) {a : R} (ha : IsIdempotentElem a) :
    a=0 ∨ a=1 := by
  have : PreconnectedSpace (PrimeSpectrum R) := ⟨h⟩
  have hc : IsClopen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨a,ha,rfl⟩
  rcases isClopen_iff.mp hc with h0|h1
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha IsIdempotentElem.zero
    rw [PrimeSpectrum.basicOpen_zero]
    exact SetLike.ext' h0
  · right
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha IsIdempotentElem.one
    rw [PrimeSpectrum.basicOpen_one]
    exact SetLike.ext' h1

private theorem connectedFactor {F A : Type} [Field F] [CommRing A] (ε : A →+* F)
    (e : A) (he : e*e=e) (hm : ∀ f:A,f*f=f → ε f=1 → e*f=e) :
    ∀ x : A ⧸ Ideal.span ({1-e} : Set A), x*x=x → x=0 ∨ x=1 := by
  let I := Ideal.span ({1-e} : Set A)
  let q := Ideal.Quotient.mk I
  have hq : q e=1 := by
    symm
    apply sub_eq_zero.mp
    rw [← map_one q,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change q a*q a=q a at hx
  have hz : a*a-a ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (show q (a*a-a) = 0 by rw [map_sub,map_mul,hx,sub_self])
  have hmz : e*(a*a-a)=0 := by
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hz
    rw [hb,← mul_assoc,mul_sub,mul_one,he,sub_self,zero_mul]
  have ha : IsIdempotentElem (e*a) := by
    rw [mul_sub] at hmz
    show e*a*(e*a) = e*a
    rw [mul_mul_mul_comm,he,sub_eq_zero.mp hmz]
  have haux (f : A) (hf : IsIdempotentElem f) (hv : ε f=1) : q f=1 := by
    have h := congrArg q (hm f hf hv)
    rwa [map_mul,hq,one_mul] at h
  rcases (ha.map ε).eq_zero_or_one with h|h
  · left
    have h1 := haux (1-e*a) ha.one_sub (by rw [map_sub,map_one,h,sub_zero])
    rw [map_sub,map_one,map_mul,hq,one_mul] at h1
    exact sub_eq_self.mp h1
  · right
    have h1 := haux _ ha h
    rwa [map_mul,hq,one_mul] at h1

private theorem descend {F A : Type} [Field F] [CommRing A] [Algebra F A] [Algebra A F]
    (I : Ideal A) [Algebra (A ⧸ I) F] (D : Derivation F A F)
    (h : ∀ a ∈ I, D a=0)
    (hs : ∀ (a : A) (y : F), Ideal.Quotient.mk I a • y = a • y) :
    ∃! D₀ : Derivation F (A ⧸ I) F, ∀ a,D₀ (Ideal.Quotient.mk I a)=D a := by
  let L : (A ⧸ I) →ₗ[F] F :=
    (I.restrictScalars F).liftQ D.toLinearMap (fun {a} ha => h a ha)
  have hL (a : A) : L (Ideal.Quotient.mk I a) = D a := rfl
  have hd (x y : A ⧸ I) : L (x*y)=x • L y + y • L x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul,hL,hL,hL,hs,hs,D.leibniz]
  refine ⟨⟨L,?_,hd⟩,hL,?_⟩
  · rw [← map_one (Ideal.Quotient.mk I),hL,D.map_one_eq_zero]
  · intro E hE
    apply Derivation.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hE a).trans (hL a).symm

end C7D

open scoped Classical in
private theorem hcc7p2 : ((∀ (F A:Type) [Field F] [CommRing A] [HopfAlgebra F A] [Algebra.Smooth F A],
 let ε:=Bialgebra.counitAlgHom F A
 letI : Algebra A F:=ε.toAlgebra
 letI : IsScalarTower F A F:=IsScalarTower.of_algebraMap_eq (fun x => (ε.commutes x).symm)
 ∃ e:A,e*e=e ∧ ε e=1 ∧
 Algebra.Smooth F (A ⧸ Ideal.span ({1-e}:Set A)) ∧
 (∀ (K:Type) [Field K] [Algebra F K],
 IsPreconnected (Set.univ:Set (PrimeSpectrum
   (TensorProduct F K (A ⧸ Ideal.span ({1-e}:Set A)))))) ∧
 (∀ (R:Type) [CommRing R] [Algebra F R]
 (φ:A →ₐ[F] R),IsPreconnected (Set.univ:Set (PrimeSpectrum R)) →
 (∃ x:R →ₐ[F] F,∀ a,x (φ a)=ε a) → φ e=1) ∧
 ∀ D:Derivation F A F,D e=0 ∧
 ∃ ε₀:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] F,
 (∀ a,ε₀ (Ideal.Quotient.mk _ a)=ε a) ∧
 letI : Algebra (A ⧸ Ideal.span ({1-e}:Set A)) F:=ε₀.toAlgebra
 letI : IsScalarTower F (A ⧸ Ideal.span ({1-e}:Set A)) F:=
   IsScalarTower.of_algebraMap_eq (fun x => (ε₀.commutes x).symm)
 ∃! D₀:Derivation F (A ⧸ Ideal.span ({1-e}:Set A)) F,
 ∀ a,D₀ (Ideal.Quotient.mk _ a)=D a)) := by
  classical
  intro F A _ _ _ _ ε
  let : Algebra A F := ε.toAlgebra
  have := Algebra.FiniteType.isNoetherianRing F A
  obtain ⟨e,he,hev,hm⟩ := B43A.atom ε.toRingHom
  change ε e = 1 at hev
  let I := Ideal.span ({1-e} : Set A)
  let ε₀ : (A ⧸ I) →ₐ[F] F := Ideal.Quotient.liftₐ I ε (by
    intro x hx
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
    rw [ha,map_mul,map_sub,map_one,hev,sub_self,zero_mul])
  refine ⟨e,he,hev,?_,?_,?_,?_⟩
  · have : IsLocalization.Away e (A ⧸ I) :=
      IsLocalization.Away.quotient_of_isIdempotentElem he
    have : Algebra.Smooth A (A ⧸ I) := Algebra.Smooth.of_isLocalization_Away e
    exact Algebra.Smooth.comp F A (A ⧸ I)
  · exact C7G.geo F (A ⧸ I) ε₀ (C7D.connectedFactor ε.toRingHom e he hm)
  · intro R _ _ φ hR hx
    obtain ⟨x,hx⟩ := hx
    rcases C7D.trivialIdem hR ((show IsIdempotentElem e from he).map φ) with h|h
    · have h' := hx e
      rw [h,map_zero,hev] at h'
      exact (zero_ne_one h').elim
    · exact h
  · intro D
    have hde : D e=0 := by
      have h := D.leibniz e e
      rw [he] at h
      change D e = ε e * D e + ε e * D e at h
      rw [hev,one_mul] at h
      exact (add_right_inj (D e)).mp ((add_zero _).trans h).symm
    refine ⟨hde,ε₀,fun a => rfl,?_⟩
    let : Algebra (A ⧸ I) F := ε₀.toAlgebra
    refine C7D.descend I D ?_ (fun a y => rfl)
    intro a ha
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha
    rw [hb,D.leibniz,map_sub,D.map_one_eq_zero,hde,sub_zero,smul_zero,add_zero]
    change ε (1 - e) * D b=0
    rw [map_sub,map_one,hev,sub_self,zero_mul]
end

section
open scoped Classical in
private theorem hcc7p3 : ((∀ (F:Type) [Field F] (n r t:ℕ)
 (E:Submodule F (Matrix (Fin n) (Fin n) F))
 (b:Module.Basis (Fin r ⊕ Fin t) F E)
 (neg:Fin t → Fin t) (h:Fin t → (Fin r → F)),
 let tor:=fun x:Fin r → F => ∑ j,x j • b (Sum.inl j)
 (∀ x i j,i≠j → (tor x).val i j=0) →
 (∀ i,h i≠0 ∧
   (b (Sum.inr (neg i))).val*(b (Sum.inr i)).val-
   (b (Sum.inr i)).val*(b (Sum.inr (neg i))).val=(tor (h i)).val) →
 ∀ R:Submodule F E,
 (∀ x∈R,IsNilpotent x.val) →
 (∀ x∈R,tor (fun j => b.repr x (Sum.inl j))∈R) →
 (∀ x∈R,∀ i,b.repr x (Sum.inr i)≠0 → b (Sum.inr i)∈R) →
 (∀ x∈R,∀ y:E,∃ z∈R,z.val=y.val*x.val-x.val*y.val) →
 R=⊥)) := by
  classical
  intro F _ n r t E b neg h tor hdiag hbr R hnil htor hroot hideal
  have ht (y : Fin r → F) (hy : tor y ∈ R) : y = 0 := by
    have hd : (tor y).val = Matrix.diagonal (fun i => (tor y).val i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ hij,hdiag y i j hij]
    obtain ⟨k,hk⟩ := hnil (tor y) hy
    rw [hd,Matrix.diagonal_pow] at hk
    have hz : tor y = 0 := by
      apply Subtype.ext
      rw [hd]
      ext i j
      by_cases hij : i = j
      · subst j
        have hk' := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i i) hk
        simp at hk'
        simpa using hk'.1
      · simp [Matrix.diagonal_apply_ne _ hij]
    funext j
    have hj := congrArg (fun z => b.repr z (Sum.inl j)) hz
    simpa [tor,Finsupp.single_apply] using hj
  apply eq_bot_iff.mpr
  intro x hx
  have hl := ht _ (htor x hx)
  have hr (i : Fin t) : b.repr x (Sum.inr i) = 0 := by
    by_contra hv
    obtain ⟨z,hz,hze⟩ := hideal _ (hroot x hx i hv) (b (Sum.inr (neg i)))
    have he : z = tor (h i) := Subtype.ext (hze.trans (hbr i).2)
    exact (hbr i).1 (ht _ (he ▸ hz))
  change x = 0
  apply b.repr.injective
  ext i
  cases i with
  | inl j => simpa using congrFun hl j
  | inr i => simpa using hr i
end

section
open scoped Classical in
private theorem hcc7p4 : ((∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 [FiniteDimensional F E]
 (A:Module.End F E)
 (B:E →ₗ[F] E →ₗ[F] F) (group:Bool),
 let T:=if group then A-1 else A
 let M:=LinearMap.ker T
 let L:=LinearMap.range T
 (∃ p:Polynomial F,p.eval 0≠0 ∧ T*Polynomial.aeval T p=0) →
 (∀ x y,B x y=B y x) →
 (∀ x,(∀ y,B x y=0) → x=0) →
 (if group then ∀ x y,B (A x) (A y)=B x y
  else ∀ x y,B (A x) y+B x (A y)=0) →
 IsCompl M L ∧ (∀ x∈M,∀ y∈L,B x y=0) ∧
 (∀ x:M,(∀ y:M,B x.val y.val=0) → x=0) ∧
 (∀ x:L,(∀ y:L,B x.val y.val=0) → x=0))) := by
  classical
  intro F E _ _ _ _ A B group T M L hp hsym hnd hB
  obtain ⟨p,hp,hT⟩ := hp
  have hcom : Commute T (Polynomial.aeval T p) := by
    simpa only [Polynomial.aeval_X] using
      (Commute.all Polynomial.X p).map (Polynomial.aeval T)
  have hcompl : IsCompl M L := by
    have hd : Module.finrank F E ≤ Module.finrank F M + Module.finrank F L := by
      rw [add_comm]
      exact T.finrank_range_add_finrank_ker.symm.le
    apply (Submodule.isCompl_iff_disjoint M L hd).mpr
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have he : T x = (0 : F) • x := by rw [zero_smul]; exact hx
    have hn := Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) he
    have hz : Polynomial.aeval T p * T = 0 := hcom.eq.symm.trans hT
    obtain ⟨y,rfl⟩ := hy
    have hzy : Polynomial.aeval T p (T y) = 0 := DFunLike.congr_fun hz y
    exact (smul_eq_zero.mp (hn.symm.trans hzy)).resolve_left hp
  have ho (x : E) (hx : x ∈ M) (y : E) (hy : y ∈ L) : B x y = 0 := by
    obtain ⟨z,rfl⟩ := hy
    have ht : T x = 0 := hx
    unfold T at ht ⊢
    split_ifs at ht hB ⊢
    · simp only [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero] at ht
      have h := hB x z
      rw [ht] at h
      simp only [LinearMap.sub_apply,one_apply_eq_self,map_sub,h,sub_self]
    have h := hB x z
    simpa only [ht,map_zero,LinearMap.zero_apply,zero_add] using h
  have hd (x : E) (hm : ∀ y∈M,B x y=0) (hl : ∀ y∈L,B x y=0) : x=0 := by
    apply hnd
    intro y
    have hy : y ∈ M ⊔ L := by rw [hcompl.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,hm u hu,hl v hv,zero_add]
  refine ⟨hcompl,ho,fun x hx => ?_,fun x hx => ?_⟩
  · exact Subtype.ext (hd x (fun y hy => hx ⟨y,hy⟩) (ho x x.property))
  exact Subtype.ext (hd x (fun y hy => (hsym x y).trans (ho y hy x x.property))
    (fun y hy => hx ⟨y,hy⟩))
end

section
open scoped Classical in
private theorem hcc7p5 : ((∀ (F E G:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [IsUltrametricDist F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [TopologicalSpace G]
 (η:OpenPartialHomeomorph E G) (θ:G → E),
 0∈η.source → θ (η 0)=0 →
 AnalyticOnNhd F (θ ∘ η) η.source →
 HasStrictFDerivAt (θ ∘ η) (ContinuousLinearMap.id F E) 0 →
 ∃ γ:OpenPartialHomeomorph E G, 0∈γ.source ∧
 γ 0=η 0 ∧ γ.target⊆η.target ∧
 (∀ X∈γ.source,θ (γ X)=X) ∧
 (∀ g∈γ.target,γ (θ g)=g) ∧
 AnalyticOnNhd F (η.symm ∘ γ) γ.source)) := by
  classical
  intro F E G _ _ _ _ _ _ _ _ η θ hη hθ ha hd
  let : CompleteSpace E := FiniteDimensional.completeSpace F E
  let i := ContinuousLinearEquiv.refl F E
  have hf : HasStrictFDerivAt (θ ∘ η) (i : E →L[F] E) 0 := hd
  let e := hf.toOpenPartialHomeomorph (θ ∘ η)
  have he : (0:E) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have he0 : e 0 = 0 := hθ
  have hi0 : e.symm 0 = 0 := by
    simpa only [he0] using e.left_inv he
  have ht : (0:E) ∈ e.target := he0 ▸ e.map_source he
  have hia : AnalyticAt F e.symm 0 := by
    have h := e.analyticAt_symm' (i := i) he (ha 0 hη) hf.hasFDerivAt.fderiv
    rwa [he0] at h
  let γ := (e.symm.restrOpen _ (isOpen_analyticAt F e.symm)).trans η
  have hγ : (0 : E) ∈ γ.source := by
    refine ⟨⟨ht,hia⟩,?_⟩
    change e.symm 0 ∈ η.source
    rwa [hi0]
  have hleft (x : E) (hx : x ∈ γ.source) : θ (γ x) = x :=
    e.right_inv hx.1.1
  refine ⟨γ,hγ,congrArg η hi0,fun _ hg => hg.1,hleft,?_,?_⟩
  · intro g hg
    have h := hleft (γ.symm g) (γ.map_target hg)
    rw [γ.right_inv hg] at h
    rw [h,γ.right_inv hg]
  intro x hx
  have han : AnalyticAt F e.symm x := hx.1.2
  apply han.congr
  filter_upwards [γ.open_source.mem_nhds hx] with y hy
  exact (η.left_inv (show e.symm y ∈ η.source from hy.2)).symm
end

section
open scoped Classical in
private theorem hcc7p6 : ((∀ (F G E:Type) [Field F] [Group G] [AddCommGroup E] [Module F E]
 (M:Subgroup G) (act:G →* (Module.End F E)ˣ) (s:G) (S:E)
 (γ:E → M),
 (∀ h:M,h.val*s=s*h.val ∧ (act h.val:Module.End F E) S=S) →
 (∀ h:M,∀ X,γ ((act h.val:Module.End F E) X)=h*γ X*h⁻¹) →
 let groupPoint:=fun X:E => s*(γ X).val
 let liePoint:=fun X:E => S+X
 (∀ h:M,∀ X,groupPoint ((act h.val:Module.End F E) X)=
   h.val*groupPoint X*h.val⁻¹) ∧
 (∀ h:M,∀ X,liePoint ((act h.val:Module.End F E) X)=
   (act h.val:Module.End F E) (liePoint X)))) := by
  classical
  intro F G E _ _ _ _ M act s S γ hs he groupPoint liePoint
  constructor
  · intro h X
    simp only [groupPoint,he,Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,(hs h).1]
  · intro h X
    simp only [liePoint,map_add,(hs h).2]
end

section
open scoped Classical in
private theorem hcc7p7 : ((∀ (G H M:Type) [Group G] [AddCommGroup H] [Module ℂ H]
 [AddCommGroup M] [Module ℂ M]
 (L:G → Module.End ℂ (TensorProduct ℂ H M))
 (haar:H →ₗ[ℂ] ℂ) (a:H) (W:TensorProduct ℂ H M →ₗ[ℂ] ℂ)
 (integrate:TensorProduct ℂ H M →ₗ[ℂ] M),
 haar a=1 →
 (∀ h m,integrate (TensorProduct.tmul ℂ h m)=haar h • m) →
 LinearMap.ker integrate=Submodule.span ℂ
  {x | ∃ g:G,∃ v:TensorProduct ℂ H M,x=L g v-v} →
 (∀ g v,W (L g v)=W v) →
 ∃! D:M →ₗ[ℂ] ℂ,D.comp integrate=W)) := by
  classical
  intro G H M _ _ _ _ _ L haar a W I ha hI hk hw
  let j := TensorProduct.mk ℂ H M a
  have hj (m:M) : I (j m) = m := by
    change I (TensorProduct.tmul ℂ a m)=m
    rw [hI,ha,one_smul]
  have h : LinearMap.ker I ≤ LinearMap.ker W := by
    rw [hk]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,v,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,hw,sub_self]
  refine ⟨W.comp j,?_,?_⟩
  · apply LinearMap.ext
    intro v
    have hz : j (I v)-v ∈ LinearMap.ker I := by
      rw [LinearMap.mem_ker,map_sub,hj,sub_self]
    have hy := LinearMap.mem_ker.mp (h hz)
    rw [map_sub,sub_eq_zero] at hy
    exact hy
  · intro D hd
    ext m
    exact (congrArg D (hj m).symm).trans (LinearMap.congr_fun hd (j m))
end

section
open scoped Classical in
private theorem hcc7p8 : (∀ (G V M O:Type) [Group G] [MulAction G V]
 [AddCommGroup M] [Module ℂ M] [Fintype O]
 (N:Set V) (orbit:N → O)
 (ball:ℕ → Submodule ℂ M) (fourier:O → M →ₗ[ℂ] ℂ)
 (groupSide lieSide:ℕ → Set (M →ₗ[ℂ] ℂ)),
 Function.Surjective orbit →
 (∀ x y:N,orbit x=orbit y ↔ ∃ g:G,g • x.val=y.val) →
 (∀ n,LinearIndependent ℂ (fun o => (fourier o).comp (ball n).subtype)) →
 let expands:=fun (D:M →ₗ[ℂ] ℂ) n (c:O → ℂ) =>
   ∀ f:ball n,D f.val=∑ o,c o*fourier o f.val
 ((∃ c:ℕ,∀ m,∀ D∈groupSide m,∃ a:O → ℂ,expands D (m+c) a) ↔
  (∃ c:ℕ,∀ m,∀ D∈groupSide m,∃! a:O → ℂ,expands D (m+c) a)) ∧
 ((∃ c:ℕ,∀ m,∀ D∈lieSide m,∃ a:O → ℂ,expands D (m+c) a) ↔
  (∃ c:ℕ,∀ m,∀ D∈lieSide m,∃! a:O → ℂ,expands D (m+c) a))) := by
  classical
  intro G V M O _ _ _ _ _ N orbit ball fourier groupSide lieSide _ _ hl expands
  have aux (side:ℕ → Set (M →ₗ[ℂ] ℂ)) :
      (∃ c:ℕ,∀ m,∀ D∈side m,∃ a:O → ℂ,expands D (m+c) a) ↔
      (∃ c:ℕ,∀ m,∀ D∈side m,∃! a:O → ℂ,expands D (m+c) a) := by
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c,fun m D hd => ?_⟩
      obtain ⟨a,ha⟩ := hc m D hd
      refine ⟨a,ha,?_⟩
      intro b hb
      have hsum : (∑ o,(b o-a o) • (fourier o).comp (ball (m+c)).subtype)=0 := by
        ext f
        simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
          Submodule.subtype_apply,LinearMap.zero_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib]
        rw [←ha f,←hb f,sub_self]
      funext o
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (hl (m+c)) _ hsum o)
    · rintro ⟨c,hc⟩
      exact ⟨c,fun m D hd => (hc m D hd).exists⟩
  exact ⟨aux groupSide,aux lieSide⟩
end

theorem Conjectures.EdgePublic.HcSemisimpleCentralizersAndDescentInterface : (by
  classical
  exact ((∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (r t:ℕ) (b:Module.Basis (Fin r ⊕ Fin t) F E)
 (group:Bool) (value diff:Fin t → F) (T:Module.End F E),
 let c:=fun i => if group then value i-1 else diff i
 (∀ j,T (b (Sum.inl j))=0) →
 (∀ i,T (b (Sum.inr i))=c i • b (Sum.inr i)) →
 LinearMap.ker T=Submodule.span F
  {x:E | (∃ j,x=b (Sum.inl j)) ∨ ∃ i,c i=0 ∧ x=b (Sum.inr i)} ∧
 Module.finrank F (LinearMap.ker T)=r+Nat.card {i:Fin t | c i=0}) ∧
(∀ (F A:Type) [Field F] [CommRing A] [Algebra F A]
 [Algebra A F] [IsScalarTower F A F] [Algebra.FinitePresentation F A]
 (r t dim:ℕ) (active:Finset (Fin t)),
 let d:=r+active.card
 let tangent:=Derivation F A F
 (tangent ≃ₗ[F] ((Fin r ⊕ active) → F)) →
 d≤dim → dim≤Module.finrank F tangent →
 (Algebra.Smooth F A ↔ dim=Module.finrank F tangent) →
 dim=d ∧ Algebra.Smooth F A) ∧
(∀ (F A:Type) [Field F] [CommRing A] [HopfAlgebra F A] [Algebra.Smooth F A],
 let ε:=Bialgebra.counitAlgHom F A
 letI : Algebra A F:=ε.toAlgebra
 letI : IsScalarTower F A F:=IsScalarTower.of_algebraMap_eq (fun x => (ε.commutes x).symm)
 ∃ e:A,e*e=e ∧ ε e=1 ∧
 Algebra.Smooth F (A ⧸ Ideal.span ({1-e}:Set A)) ∧
 (∀ (K:Type) [Field K] [Algebra F K],
 IsPreconnected (Set.univ:Set (PrimeSpectrum
   (TensorProduct F K (A ⧸ Ideal.span ({1-e}:Set A)))))) ∧
 (∀ (R:Type) [CommRing R] [Algebra F R]
 (φ:A →ₐ[F] R),IsPreconnected (Set.univ:Set (PrimeSpectrum R)) →
 (∃ x:R →ₐ[F] F,∀ a,x (φ a)=ε a) → φ e=1) ∧
 ∀ D:Derivation F A F,D e=0 ∧
 ∃ ε₀:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] F,
 (∀ a,ε₀ (Ideal.Quotient.mk _ a)=ε a) ∧
 letI : Algebra (A ⧸ Ideal.span ({1-e}:Set A)) F:=ε₀.toAlgebra
 letI : IsScalarTower F (A ⧸ Ideal.span ({1-e}:Set A)) F:=
   IsScalarTower.of_algebraMap_eq (fun x => (ε₀.commutes x).symm)
 ∃! D₀:Derivation F (A ⧸ Ideal.span ({1-e}:Set A)) F,
 ∀ a,D₀ (Ideal.Quotient.mk _ a)=D a) ∧
(∀ (F:Type) [Field F] (n r t:ℕ)
 (E:Submodule F (Matrix (Fin n) (Fin n) F))
 (b:Module.Basis (Fin r ⊕ Fin t) F E)
 (neg:Fin t → Fin t) (h:Fin t → (Fin r → F)),
 let tor:=fun x:Fin r → F => ∑ j,x j • b (Sum.inl j)
 (∀ x i j,i≠j → (tor x).val i j=0) →
 (∀ i,h i≠0 ∧
   (b (Sum.inr (neg i))).val*(b (Sum.inr i)).val-
   (b (Sum.inr i)).val*(b (Sum.inr (neg i))).val=(tor (h i)).val) →
 ∀ R:Submodule F E,
 (∀ x∈R,IsNilpotent x.val) →
 (∀ x∈R,tor (fun j => b.repr x (Sum.inl j))∈R) →
 (∀ x∈R,∀ i,b.repr x (Sum.inr i)≠0 → b (Sum.inr i)∈R) →
 (∀ x∈R,∀ y:E,∃ z∈R,z.val=y.val*x.val-x.val*y.val) →
 R=⊥) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 [FiniteDimensional F E]
 (A:Module.End F E)
 (B:E →ₗ[F] E →ₗ[F] F) (group:Bool),
 let T:=if group then A-1 else A
 let M:=LinearMap.ker T
 let L:=LinearMap.range T
 (∃ p:Polynomial F,p.eval 0≠0 ∧ T*Polynomial.aeval T p=0) →
 (∀ x y,B x y=B y x) →
 (∀ x,(∀ y,B x y=0) → x=0) →
 (if group then ∀ x y,B (A x) (A y)=B x y
  else ∀ x y,B (A x) y+B x (A y)=0) →
 IsCompl M L ∧ (∀ x∈M,∀ y∈L,B x y=0) ∧
 (∀ x:M,(∀ y:M,B x.val y.val=0) → x=0) ∧
 (∀ x:L,(∀ y:L,B x.val y.val=0) → x=0)) ∧
(∀ (F E G:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [IsUltrametricDist F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [TopologicalSpace G]
 (η:OpenPartialHomeomorph E G) (θ:G → E),
 0∈η.source → θ (η 0)=0 →
 AnalyticOnNhd F (θ ∘ η) η.source →
 HasStrictFDerivAt (θ ∘ η) (ContinuousLinearMap.id F E) 0 →
 ∃ γ:OpenPartialHomeomorph E G, 0∈γ.source ∧
 γ 0=η 0 ∧ γ.target⊆η.target ∧
 (∀ X∈γ.source,θ (γ X)=X) ∧
 (∀ g∈γ.target,γ (θ g)=g) ∧
 AnalyticOnNhd F (η.symm ∘ γ) γ.source) ∧
(∀ (F G E:Type) [Field F] [Group G] [AddCommGroup E] [Module F E]
 (M:Subgroup G) (act:G →* (Module.End F E)ˣ) (s:G) (S:E)
 (γ:E → M),
 (∀ h:M,h.val*s=s*h.val ∧ (act h.val:Module.End F E) S=S) →
 (∀ h:M,∀ X,γ ((act h.val:Module.End F E) X)=h*γ X*h⁻¹) →
 let groupPoint:=fun X:E => s*(γ X).val
 let liePoint:=fun X:E => S+X
 (∀ h:M,∀ X,groupPoint ((act h.val:Module.End F E) X)=
   h.val*groupPoint X*h.val⁻¹) ∧
 (∀ h:M,∀ X,liePoint ((act h.val:Module.End F E) X)=
   (act h.val:Module.End F E) (liePoint X))) ∧
(∀ (G H M:Type) [Group G] [AddCommGroup H] [Module ℂ H]
 [AddCommGroup M] [Module ℂ M]
 (L:G → Module.End ℂ (TensorProduct ℂ H M))
 (haar:H →ₗ[ℂ] ℂ) (a:H) (W:TensorProduct ℂ H M →ₗ[ℂ] ℂ)
 (integrate:TensorProduct ℂ H M →ₗ[ℂ] M),
 haar a=1 →
 (∀ h m,integrate (TensorProduct.tmul ℂ h m)=haar h • m) →
 LinearMap.ker integrate=Submodule.span ℂ
  {x | ∃ g:G,∃ v:TensorProduct ℂ H M,x=L g v-v} →
 (∀ g v,W (L g v)=W v) →
 ∃! D:M →ₗ[ℂ] ℂ,D.comp integrate=W) ∧
∀ (G V M O:Type) [Group G] [MulAction G V]
 [AddCommGroup M] [Module ℂ M] [Fintype O]
 (N:Set V) (orbit:N → O)
 (ball:ℕ → Submodule ℂ M) (fourier:O → M →ₗ[ℂ] ℂ)
 (groupSide lieSide:ℕ → Set (M →ₗ[ℂ] ℂ)),
 Function.Surjective orbit →
 (∀ x y:N,orbit x=orbit y ↔ ∃ g:G,g • x.val=y.val) →
 (∀ n,LinearIndependent ℂ (fun o => (fourier o).comp (ball n).subtype)) →
 let expands:=fun (D:M →ₗ[ℂ] ℂ) n (c:O → ℂ) =>
   ∀ f:ball n,D f.val=∑ o,c o*fourier o f.val
 ((∃ c:ℕ,∀ m,∀ D∈groupSide m,∃ a:O → ℂ,expands D (m+c) a) ↔
  (∃ c:ℕ,∀ m,∀ D∈groupSide m,∃! a:O → ℂ,expands D (m+c) a)) ∧
 ((∃ c:ℕ,∀ m,∀ D∈lieSide m,∃ a:O → ℂ,expands D (m+c) a) ↔
  (∃ c:ℕ,∀ m,∀ D∈lieSide m,∃! a:O → ℂ,expands D (m+c) a)))) := by
  exact ⟨hcc7p0, hcc7p1, hcc7p2, hcc7p3, hcc7p4, hcc7p5, hcc7p6, hcc7p7, hcc7p8⟩
