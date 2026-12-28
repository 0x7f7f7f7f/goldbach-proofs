import Mathlib

section
private lemma hcc6conj {M:Type} [Monoid M] (g:Mˣ) (X Y:M) :
    Commute X ((g:M)*Y*(↑g⁻¹:M)) ↔ Commute ((↑g⁻¹:M)*X*(g:M)) Y := by
  constructor
  · intro h
    have he := congrArg (fun z => (↑g⁻¹:M)*z*(g:M)) h.eq
    simpa only [Commute,SemiconjBy,mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul,mul_one] using he
  · intro h
    have he := congrArg (fun z => (g:M)*z*(↑g⁻¹:M)) h.eq
    simpa only [Commute,SemiconjBy,mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv,mul_one] using he

private lemma hcc6diag {K A:Type} [Field K] [CommRing A] (f:K →+* A)
    {n m:ℕ} (e:Fin n→K) (hf:Function.Injective (fun a:K => a^m))
    (X:Matrix (Fin n) (Fin n) A) :
    Commute X (Matrix.diagonal (fun i => f (e i ^ m))) →
    Commute X (Matrix.diagonal (fun i => f (e i))) := by
  intro h
  show X * _ = _ * X
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he:e j=e i
  · rw [he,mul_comm]
  have hunit : IsUnit (f (e j ^ m - e i ^ m)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hf.ne he))).map f
  have hh := congrArg (fun z:Matrix (Fin n) (Fin n) A => z i j) h.eq
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  have hx : X i j = 0 := by
    apply hunit.mul_left_inj.mp
    rw [zero_mul,map_sub,mul_sub,hh,mul_comm (X i j),sub_self]
  rw [hx,zero_mul,mul_zero]


open scoped Classical in
private theorem hcc6p0 : ((∀ (F K : Type) [Field F] [Field K] [Algebra F K]
 (p b n : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
 (X : Matrix (Fin n) (Fin n) F) (S N : Matrix (Fin n) (Fin n) K)
 (P : (Matrix (Fin n) (Fin n) K)ˣ) (a : Fin n → K) (group : Bool),
 5≤p → n≤p^b →
 S=(P:Matrix (Fin n) (Fin n) K)*Matrix.diagonal a*(↑(P⁻¹) : Matrix (Fin n) (Fin n) K) →
 S*N=N*S → N^n=0 →
 (if group then IsUnit S ∧ X.map (algebraMap F K)=S*(1+N)
  else X.map (algebraMap F K)=S+N) →
 ∃ Y : Matrix (Fin n) (Fin n) F,
 Y=X^(p^b) ∧ Y.map (algebraMap F K)=S^(p^b) ∧
 ∀ (R : Type) [CommRing R] [Algebra K R] (Z : Matrix (Fin n) (Fin n) R),
 (Z*S.map (algebraMap K R)=S.map (algebraMap K R)*Z ↔
 Z*(Y.map (algebraMap F K)).map (algebraMap K R)=
 (Y.map (algebraMap F K)).map (algebraMap K R)*Z))) := by
  classical
  intro F K _ _ _ p b n _ _ _ X S N P a group _hp hn hs hsn hn0 hx
  have hf : Function.Injective (fun a:K => a^(p^b)) := by
    intro u v h
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=p^b)
    rw [sub_pow_char_pow u v b (p:=p),sub_eq_zero]
    exact h
  have he : (X^(p^b)).map (algebraMap F K) = S^(p^b) := by
    rw [← RingHom.mapMatrix_apply,map_pow,RingHom.mapMatrix_apply]
    by_cases h0 : n=0
    · subst n
      exact Subsingleton.elim _ _
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    have hu : N^(p^b) = 0 := pow_eq_zero_of_le hn hn0
    have hc : Commute S N := hsn
    split at hx
    · rw [hx.2,((Commute.one_right S).add_right hc).mul_pow, add_pow_char_pow_of_commute p b (Commute.one_left N),hu,one_pow,add_zero,mul_one]
    · rw [hx,add_pow_char_pow_of_commute p b hc,hu,add_zero]
  refine ⟨X^(p^b),rfl,he,?_⟩
  intro R _ _ Z
  rw [he]
  let f := algebraMap K R
  let g : (Matrix (Fin n) (Fin n) R)ˣ := Units.map f.mapMatrix.toMonoidHom P
  change Commute Z (f.mapMatrix S) ↔ Commute Z (f.mapMatrix (S^(p^b)))
  constructor
  · intro h
    rw [map_pow]
    exact h.pow_right _
  · intro h
    rw [hs,Units.conj_pow,Matrix.diagonal_pow,map_mul,map_mul] at h
    rw [hs,map_mul,map_mul]
    change Commute Z ((g:Matrix (Fin n) (Fin n) R) * (Matrix.diagonal a).map f * (g⁻¹).val)
    change Commute Z ((g:Matrix (Fin n) (Fin n) R) * (Matrix.diagonal (a^(p^b))).map f * (g⁻¹).val) at h
    rw [Matrix.diagonal_map (map_zero f),hcc6conj] at h ⊢
    exact hcc6diag f a hf _ h
end

section
namespace HCC6V
open scoped TensorProduct

private theorem reduced (A S : Type) [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Algebra.IsStandardEtale A S] : IsReduced S := by
  have : IsReduced (FractionRing A ⊗[A] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight
    (R := A) (A := FractionRing A) (B := S))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A (FractionRing A)))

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

private theorem vanish {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] [Algebra.Smooth K R] (x : R)
    (h : ∀ f : R →ₐ[K] K, f x = 0) : x = 0 := by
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
    reduced (MvPolynomial (Fin n) K) (Localization.Away f)
  have he : algebraMap R (Localization.Away f) x = 0 :=
    IsReduced.eq_zero _ ((nil x h).map (algebraMap R (Localization.Away f)))
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := (IsLocalization.map_eq_zero_iff (.powers f) _ _).mp he
  apply hf
  apply hm.isPrime.mem_of_pow_mem k
  apply hIm
  change x * f^k = 0
  rw [mul_comm]
  exact hk

open scoped Classical in
private theorem nullstellensatz : ((∀ (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
 [Algebra.FiniteType F A] (I J : Ideal A) [Algebra.Smooth F (A ⧸ I)],
 (∀ g:A →ₐ[F] F,I≤RingHom.ker g.toRingHom → J≤RingHom.ker g.toRingHom) → J≤I)) := by
  classical
  intro F A _ _ _ _ _ I J _ h x hx
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  apply vanish (K := F)
  intro g
  have hI : I ≤ RingHom.ker (g.comp (Ideal.Quotient.mkₐ F I)).toRingHom := by
    intro y hy
    change g (Ideal.Quotient.mk I y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy,map_zero]
  exact h _ hI hx

end HCC6V

open scoped Classical in
private theorem hcc6p1 : ((∀ (F : Type) [Field F] [IsAlgClosed F] (G I W : Type) (n : ℕ)
 (E : Submodule F (Matrix (Fin n) (Fin n) F))
 [Group G] [Fintype I] [DecidableEq I]
 (act : G →* (Module.End F E)ˣ) (B : Subgroup G) (q : Submodule F E)
 (w₀ : W) (w : W → G) (e : E) (f h : I → E),
 let A := fun g x => (act g : Module.End F E) x
 (∀ g, ∃ b₁∈B, ∃ b₂∈B, ∃ t, g=b₁*w t*b₂) → w w₀=1 →
 (∀ b∈B, ∀ x∈q, A b x∈q) → e∈q →
 ∀ (pos : I → E →ₗ[F] F) (neg : W → E →ₗ[F] F),
 (∀ b∈B, ∀ i, pos i (A b e)≠0) →
 (∀ t, t≠w₀ → (∀ y∈q, neg t y=0) ∧
    ∃ i, ∃ c:F, c≠0 ∧ ∀ y, neg t (A (w t) y)=c*pos i y) →
 ∀ (R:Type) [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
 (pt:G → R →ₐ[F] F) (J:Ideal R) (u:Fin n × Fin n → R)
 (D:E → R →ₗ[F] F),
 let L := Ideal.span (Set.range u)
 Function.Surjective pt → Algebra.Smooth F (R ⧸ L) →
 (∀ g∈B, ∀ x∈J, pt g x=0) →
 (∀ g i, pt g (u i)=(A g e-e).val i.1 i.2) →
 (∀ z x y, D z (x*y)=pt 1 x*D z y+pt 1 y*D z x) →
 (∀ z i, D z (u i)=(z.val*e.val-e.val*z.val) i.1 i.2) →
 (∀ z, (∀ x∈J, D z x=0) → z∈q) →
 LinearIndependent F f → (Submodule.span F (Set.range f) ⊓ q)=⊥ →
 (∀ i,e.val*(f i).val-(f i).val*e.val=(h i).val) →

 (∀ g,A g e=e → g∈B) ∧ J≤L ∧
 (∀ z:E,e.val*z.val=z.val*e.val → z∈q) ∧ LinearIndependent F h)) := by
  classical
  intro F _ _ G I W n E _ _ _ act B q w₀ w e f h A hb hw hq he pos neg hpos hneg
    R _ _ _ pt J u D L hsur hsm hj hu hD hd hq' hf hi hh
  have hm (g g' : G) (z : E) : A (g*g') z=A g (A g' z) := by
    unfold A
    rw [map_mul]
    rfl
  have h1 (z : E) : A 1 z=z := by
    unfold A
    rw [map_one]
    rfl
  have hstab (g : G) (hg : A g e=e) : g∈B := by
    obtain ⟨b₁,hb₁,b₂,hb₂,t,rfl⟩ := hb g
    by_cases ht : t=w₀
    · rw [ht,hw,mul_one]
      exact B.mul_mem hb₁ hb₂
    obtain ⟨hn,i,c,hc,hc'⟩ := hneg t ht
    have hp : A (w t) (A b₂ e) ∈ q := by
      have hx := hq b₁⁻¹ (B.inv_mem hb₁) e he
      rw [← hg,← hm,← mul_assoc,inv_mul_cancel_left,hm] at hx
      exact hx
    have hz := hn _ hp
    rw [hc'] at hz
    exact False.elim (mul_ne_zero hc (hpos b₂ hb₂ i) hz)
  have hJL : J ≤ L := by
    apply HCC6V.nullstellensatz F R L J
    intro ϕ hϕ
    obtain ⟨g,rfl⟩ := hsur ϕ
    have hs : A g e = e := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      ext i j
      have hz : pt g (u (i,j)) = 0 := hϕ (Ideal.subset_span ⟨(i,j),rfl⟩)
      rw [hu] at hz
      exact hz
    exact fun x hx => hj g (hstab g hs) x hx
  have hcent (z : E) (hz : e.val*z.val=z.val*e.val) : z∈q := by
    apply hq' z
    intro x hx
    have hL : x ∈ Submodule.span R (Set.range u) := hJL hx
    suffices pt 1 x=0 ∧ D z x=0 from this.2
    clear hx
    induction hL using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [hu,h1,hd,hz,sub_self,sub_self]
      exact ⟨rfl,rfl⟩
    | zero => simp
    | add a b _ _ ha hb => simp [ha,hb]
    | smul a b _ hb =>
      rw [smul_eq_mul,map_mul,hD,hb.1,hb.2]
      simp
  refine ⟨hstab,hJL,hcent,Fintype.linearIndependent_iff.mpr ?_⟩
  intro a ha
  let z := ∑ i, a i • f i
  have hval : z.val = ∑ i, a i • (f i).val := by
    unfold z
    rw [Submodule.coe_sum]
    rfl
  have hz : e.val*z.val=z.val*e.val := by
    apply sub_eq_zero.mp
    rw [hval,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
    have heq : (∑ i, a i • (h i).val)=0 := by
      simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply] using congrArg E.subtype ha
    rw [← heq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,hh]
  have hzs : z ∈ Submodule.span F (Set.range f) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  have hz0 : z=0 := by
    have hzz : z ∈ Submodule.span F (Set.range f) ⊓ q := ⟨hzs,hcent z hz⟩
    rw [hi] at hzz
    exact hzz
  exact Fintype.linearIndependent_iff.mp hf a hz0
end

section
section
open scoped Classical
namespace C6G
private lemma retract (p:ℕ) [Fact p.Prime] {M W : Type} [AddCommGroup M] [AddCommGroup W]
    (f:M →+ W) (hm:∀ x:M,p • x=0) (hw:∀ x:W,p • x=0)
    (hf : Function.Injective f) : ∃ r:W →+ M,∀ x,r (f x)=x := by
  let : Module (ZMod p) M := AddCommGroup.zmodModule hm
  let : Module (ZMod p) W := AddCommGroup.zmodModule hw
  let L : M →ₗ[ZMod p] W := f.toZModLinearMap p
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨r.toAddMonoidHom,fun x => LinearMap.congr_fun hr x⟩
theorem rightInv (p:ℕ) [Fact p.Prime] {D E:Type} [AddCommGroup D] [AddCommGroup E]
    (hi : ∀ x:D,p • x=0 → x=0) (f : E →+ D) (hf : Function.Surjective f)
    (hk : ∀ y:E,f y=0 → p • y=0) :
    ∃ g:D →+ E, ∀ d, f (g d)=d := by
  let S := (nsmulAddMonoidHom (α:=E) p).range
  let q := QuotientAddGroup.mk' S
  let j := f.ker.subtype
  have hq (x:E ⧸ S) : p • x=0 := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective S x
    rw [←map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩
  let L := q.comp j
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have hz : (x.val:E) ∈ S := (QuotientAddGroup.eq_zero_iff (N:=S) x.val).mp
      (show q x.val=0 from hx)
    obtain ⟨y,hy⟩ := hz
    change p • y=x.val at hy
    have he : p • f y=0 := by
      rw [←map_nsmul,hy]
      exact x.property
    exact Subtype.ext (hy.symm.trans (hk _ (hi _ he)))
  obtain ⟨r,hr⟩ := retract p L (fun x => Subtype.ext (hk x.val x.property)) hq hL
  let u : E →+ E := AddMonoidHom.id E - j.comp (r.comp q)
  have hu (x:E) : u x=x-j (r (q x)) := rfl
  have hker : f.ker ≤ u.ker := by
    intro x hx
    have hh : r (q x)=⟨x,hx⟩ := hr ⟨x,hx⟩
    rw [AddMonoidHom.mem_ker,hu,hh]
    exact sub_self _
  refine ⟨f.liftOfSurjective hf ⟨u,hker⟩,?_⟩
  intro d
  obtain ⟨x,rfl⟩ := hf d
  have hx : f.liftOfSurjective hf ⟨u,hker⟩ (f x)=u x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  rw [hx,hu,map_sub,show f (j (r (q x)))=0 from (r (q x)).property,sub_zero]
theorem extend (p:ℕ) [Fact p.Prime] {D B C:Type} [AddCommGroup D] [AddCommGroup B]
    [AddCommGroup C] (hi : ∀ x:D,p • x=0 → x=0) (f : B →+ C) (hf : Function.Surjective f)
    (hk : ∀ y:B,f y=0 → p • y=0) (a:D →+ C) :
    ∃ b:D →+ B,∀ d,f (b d)=a d := by
  let E : AddSubgroup (D×B) :=
    { carrier := {x | f x.2=a x.1}, add_mem' := by
        intro x y hx hy
        change f (x.2+y.2)=a (x.1+y.1)
        rw [map_add,map_add,show f x.2=a x.1 from hx,show f y.2=a y.1 from hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        change f (-x.2)=a (-x.1)
        rw [map_neg,map_neg,show f x.2=a x.1 from hx] }
  let u := (AddMonoidHom.fst D B).comp E.subtype
  let v := (AddMonoidHom.snd D B).comp E.subtype
  have he (x:E) : f (v x)=a (u x) := x.property
  have hu : Function.Surjective u := by
    intro d
    obtain ⟨b,hb⟩ := hf (a d)
    exact ⟨⟨(d,b),hb⟩,rfl⟩
  have hw (x:E) (hx:u x=0) : p • x=0 := by
    have hb : p • v x=0 := hk _ (by rw [he,hx,map_zero])
    have hd : p • u x=0 := by rw [hx,smul_zero]
    exact Subtype.ext (Prod.ext hd hb)
  obtain ⟨g,hg⟩ := rightInv p hi u hu hw
  exact ⟨v.comp g,fun d => (he (g d)).trans (congrArg a (hg d))⟩
end C6G
end
section
open scoped Classical
namespace C6G
private lemma sqzero {B : Type} [CommRing B] (I:Ideal B) (h:I^2=⊥)
    (x:B) (hx:Ideal.Quotient.mk I x=1) : (x-1)^2=0 := by
  have hm : x-1∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,hx,map_one,sub_self])
  have hh := Ideal.pow_mem_pow hm 2
  rwa [h,Ideal.mem_bot] at hh
private lemma onto {B:Type} [CommRing B] (I:Ideal B) (h:I^2=⊥) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom) := by
  intro u
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective u.val
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹).val
  have hm : IsNilpotent (x*y-1) := ⟨2,sqzero I h _ (by rw [map_mul,hx,hy,Units.mul_inv])⟩
  have hu := hm.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact ⟨(isUnit_of_mul_isUnit_left hu).unit,Units.ext hx⟩
theorem smooth (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (D : Type) [AddCommGroup D] [AddGroup.FG D] (hi : ∀ x:D,p • x=0 → x=0) :
    Algebra.Smooth F (AddMonoidAlgebra F D) := by
  have : AddMonoid.FG D := AddGroup.fg_iff_addMonoid_fg.mp inferInstance
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro B _ _ I h f
  let q := Units.map (Ideal.Quotient.mk I).toMonoidHom
  let π : Additive Bˣ →+ Additive (B ⧸ I)ˣ := q.toAdditive
  have hs : Function.Surjective π := by
    intro y
    obtain ⟨z,hz⟩ := onto I h y.toMul
    exact ⟨Additive.ofMul z,congrArg Additive.ofMul hz⟩
  have hk (y:Additive Bˣ) (hy:π y=0) : p • y=0 := by
    rcases subsingleton_or_nontrivial B with hB|hB
    · exact Subsingleton.elim _ _
    have hp : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
    have he : Ideal.Quotient.mk I (y.toMul.val)=1 :=
      congrArg Units.val (show q y.toMul=1 from congrArg Additive.toMul hy)
    have hz : (y.toMul.val-1)^p = 0 :=
      pow_eq_zero_of_le (Fact.out (p:=p.Prime)).two_le (sqzero I h _ he)
    rw [sub_pow_char,one_pow,sub_eq_zero] at hz
    apply Additive.toMul.injective
    change y.toMul^p=1
    exact Units.ext hz
  let a := (AddMonoidAlgebra.lift F (B ⧸ I) D).symm f
  obtain ⟨b,hb⟩ := extend p hi π hs hk a.toHomUnits.toAdditiveRight
  let g := (Units.coeHom B).comp b.toMultiplicativeLeft
  refine ⟨AddMonoidAlgebra.lift F B D g,?_⟩
  apply (AddMonoidAlgebra.lift F (B ⧸ I) D).symm.injective
  apply MonoidHom.ext
  intro x
  rw [AddMonoidAlgebra.lift_symm_apply,AlgHom.comp_apply]
  change Ideal.Quotient.mk I ((AddMonoidAlgebra.lift F B D g) (AddMonoidAlgebra.of F D x)) = a x
  rw [AddMonoidAlgebra.lift_of]
  exact congrArg (fun u:Additive (B ⧸ I)ˣ => u.toMul.val) (hb x.toAdd)
end C6G
end
section

namespace C6Lin

private theorem saturated (F : Type) [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {r t : ℕ} (b : Fin r → Fin t → ℤ) (hb : LinearIndependent F (fun i j => (b i j:F)))
    (x : Fin t → ℤ) (hx : p • x ∈ Submodule.span ℤ (Set.range b)) :
    x ∈ Submodule.span ℤ (Set.range b) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have hf : (∑ i, (a i : F) • (fun j => (b i j:F))) = 0 := by
    funext j
    have hj := congrFun ha j
    simp only [Finset.sum_apply,Pi.smul_apply] at hj
    simp only [zsmul_eq_mul,nsmul_eq_mul] at hj
    have h0 := congrArg (fun z : ℤ => (z : F)) hj
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Int.cast_sum,
      Int.cast_id,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero F p,zero_mul] using h0
  have hd (i) : (p : ℤ) ∣ a i := (CharP.intCast_eq_zero_iff F p (a i)).mp
    (Fintype.linearIndependent_iff.mp hb _ hf i)
  choose c hc using hd
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c,?_⟩
  apply smul_right_injective (Fin t → ℤ) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  change (p:ℤ) • (∑ i,c i • b i) = (p:ℤ) • x
  rw [Finset.smul_sum,natCast_zsmul x p,← ha]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc,mul_smul]

private theorem quot {r t p : ℕ} (b : Fin r → Fin t → ℤ)
    (h : ∀ x, p • x ∈ Submodule.span ℤ (Set.range b) → x ∈ Submodule.span ℤ (Set.range b))
    (x : (Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range b)) (hx : p • x=0) : x=0 := by
  let S := Submodule.span ℤ (Set.range b)
  obtain ⟨a,rfl⟩ := S.mkQ_surjective x
  rw [← map_nsmul] at hx
  exact (Submodule.Quotient.mk_eq_zero S).mpr (h a ((Submodule.Quotient.mk_eq_zero S).mp hx))

end C6Lin

open scoped Classical in
private theorem hcc6p2 : ((∀ (F : Type) [Field F] (t r p : ℕ) [Fact p.Prime] [CharP F p]
 (root coroot : Fin r → Fin t → ℤ)
 (D : Matrix (Fin t) (Fin t) F) (c : Fin r → F),
 5≤p → r≤2*p-3 → Matrix.det D≠0 → (∀ i,c i≠0) →
 (∀ i j, ∑ k,(coroot i k:F)*D k j=c i*(root i j:F)) →
 LinearIndependent F (fun i j => (coroot i j:F)) →
 LinearIndependent F (fun i j => (root i j:F)) ∧
 Function.Surjective (fun x : Fin t → F => fun i => ∑ j,(root i j:F)*x j) ∧
 (∀ x : Fin t → ℤ,
 p • x∈Submodule.span ℤ (Set.range root) → x∈Submodule.span ℤ (Set.range root)) ∧
 (∀ x : Fin t → ℤ,
 p • x∈Submodule.span ℤ (Set.range coroot) → x∈Submodule.span ℤ (Set.range coroot)) ∧
 Algebra.Smooth F
 (AddMonoidAlgebra F ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range root))) ∧
 ∀ (D:Type) [AddCommGroup D] [Fintype D]
 (f:D →+ ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range coroot))),
 Function.Injective f → ¬p ∣ Fintype.card D ∧
 Algebra.Smooth F (AddMonoidAlgebra F D) ∧ Module.Finite F (AddMonoidAlgebra F D))) := by
  classical
  intro F _ t r p hp _ root coroot D c _ _ hD hc he hb
  have hin : Function.Injective D.vecMulLinear :=
    Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det D).mpr
      (isUnit_iff_ne_zero.mpr hD))
  have hi := hb.map' D.vecMulLinear (LinearMap.ker_eq_bot.mpr hin)
  let M : Matrix (Fin r) (Fin t) F := fun i j => (root i j : F)
  have hr : LinearIndependent F M.row := by
    let c' := fun i => Units.mk0 (c i) (hc i)
    apply (LinearIndependent.units_smul_iff M.row c').mp
    have hm : D.vecMulLinear ∘ (fun i j => (coroot i j : F)) = c' • M.row := by
      funext i j
      exact he i j
    rwa [← hm]
  have hr' := C6Lin.saturated F p root hr
  have hb' := C6Lin.saturated F p coroot hb
  have : AddGroup.FG ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range root)) :=
    Module.Finite.iff_addGroup_fg.mp inferInstance
  refine ⟨hr,hr.mulVec_surjective,hr',hb',C6G.smooth F p _ (C6Lin.quot root hr'),?_⟩
  intro E _ _ f hf
  have hinj (x : E) (hx : p • x=0) : x=0 := by
    apply hf
    rw [map_zero]
    exact C6Lin.quot coroot hb' (f x) (by rw [← map_nsmul,hx,map_zero])
  refine ⟨?_,C6G.smooth F p E hinj,inferInstance⟩
  intro h
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p h
  have hz := hinj x (by rw [← hx]; exact addOrderOf_nsmul_eq_zero _)
  rw [hz,addOrderOf_zero] at hx
  exact hp.out.ne_one hx.symm
end
end

section
open scoped Classical in
private theorem hcc6p3 : ((∀ (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
 [Algebra.FiniteType F A] (I J : Ideal A) [Algebra.Smooth F (A ⧸ I)],
 (∀ g:A →ₐ[F] F,I≤RingHom.ker g.toRingHom → J≤RingHom.ker g.toRingHom) → J≤I)) := by
  classical
  exact HCC6V.nullstellensatz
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
private theorem hcc6p4 : ((∀ (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A]
 [Algebra.Smooth F A],
 let eps := Bialgebra.counitAlgHom F A
 letI : Algebra A F := eps.toAlgebra
 letI : IsScalarTower F A F := IsScalarTower.of_algebraMap_eq (fun x => (eps.commutes x).symm)
 ∃ e:A,e*e=e ∧ eps e=1 ∧
 Algebra.Smooth F (A ⧸ Ideal.span ({1-e}:Set A)) ∧
 (∀ f:A,f*f=f → eps f=1 → f*e=e) ∧
 (∀ (K : Type) [Field K] [Algebra F K],
 IsPreconnected (Set.univ : Set (PrimeSpectrum
 (TensorProduct F K (A ⧸ Ideal.span ({1-e}:Set A))))) ∧
 ∀ x:A →ₐ[F] K,(x e=1 ↔ (∃ g:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] K,
 ∀ t,g (Ideal.Quotient.mk _ t)=x t))) ∧
 (∀ (K C:Type) [Field K] [Algebra F K] [CommRing C] [Algebra F C]
 (a:A →ₐ[F] C) (z x:C →ₐ[F] K),
 IsPreconnected (Set.univ:Set (PrimeSpectrum C)) →
 (∀ t,z (a t)=algebraMap F K (eps t)) →
 x (a e)=1 ∧ ∃ g:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] K,
 ∀ t,g (Ideal.Quotient.mk _ t)=x (a t)) ∧
 (∀ D:Derivation F A F,D e=0 ∧
 ∃ eps₀:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] F,
 (∀ t,eps₀ (Ideal.Quotient.mk _ t)=eps t) ∧
 letI : Algebra (A ⧸ Ideal.span ({1-e}:Set A)) F := eps₀.toAlgebra
 letI : IsScalarTower F (A ⧸ Ideal.span ({1-e}:Set A)) F :=
 IsScalarTower.of_algebraMap_eq (fun x => (eps₀.commutes x).symm)
 ∃ D₀:Derivation F (A ⧸ Ideal.span ({1-e}:Set A)) F,
 ∀ t,D₀ (Ideal.Quotient.mk _ t)=D t))) := by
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
  have hfac (K : Type) [Field K] [Algebra F K] (x : A →ₐ[F] K) :
      x e=1 ↔ ∃ g : (A ⧸ I) →ₐ[F] K, ∀ t, g (Ideal.Quotient.mk I t)=x t := by
    constructor
    · intro hx
      refine ⟨Ideal.Quotient.liftₐ I x ?_,fun _ => rfl⟩
      intro t ht
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp ht
      rw [ha,map_mul,map_sub,map_one,hx,sub_self,zero_mul]
    · rintro ⟨g,hg⟩
      have hz : Ideal.Quotient.mk I (1-e) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have h := hg (1-e)
      rw [hz,map_zero,map_sub,map_one] at h
      exact (sub_eq_zero.mp h.symm).symm
  refine ⟨e,he,hev,?_,?_,?_,?_,?_⟩
  · have : IsLocalization.Away e (A ⧸ I) :=
      IsLocalization.Away.quotient_of_isIdempotentElem he
    have : Algebra.Smooth A (A ⧸ I) := Algebra.Smooth.of_isLocalization_Away e
    exact Algebra.Smooth.comp F A (A ⧸ I)
  · exact fun f hf hf' => (mul_comm f e).trans (hm f hf hf')
  · intro K _ _
    exact ⟨C7G.geo F (A ⧸ I) ε₀ (C7D.connectedFactor ε.toRingHom e he hm) K,hfac K⟩
  · intro K C _ _ _ _ a z x hC hz
    have hxe : x (a e) = 1 := by
      rcases C7D.trivialIdem hC ((show IsIdempotentElem e from he).map a) with h|h
      · have h' := hz e
        rw [h,map_zero,hev,map_one] at h'
        exact (zero_ne_one h').elim
      · rw [h,map_one]
    exact ⟨hxe,(hfac K (x.comp a)).mp hxe⟩
  · intro D
    have hde : D e=0 := by
      have h := D.leibniz e e
      rw [he] at h
      change D e = ε e * D e + ε e * D e at h
      rw [hev,one_mul] at h
      exact (add_right_inj (D e)).mp ((add_zero _).trans h).symm
    refine ⟨hde,ε₀,fun a => rfl,?_⟩
    let : Algebra (A ⧸ I) F := ε₀.toAlgebra
    refine (C7D.descend I D ?_ (fun a y => rfl)).exists
    intro a ha
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha
    rw [hb,D.leibniz,map_sub,D.map_one_eq_zero,hde,sub_zero,smul_zero,add_zero]
    change ε (1 - e) * D b=0
    rw [map_sub,map_one,hev,sub_self,zero_mul]
end

section
open scoped Classical in
private theorem hcc6p5 : ((∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ)
 (E : Submodule F (Matrix (Fin n) (Fin n) F))
 (Y Z : Matrix (Fin n) (Fin n) F) (group : Bool) (T : E →ₗ[F] E)
 (P : (Matrix (Fin n) (Fin n) K)ˣ) (a : Fin n → K),
 (∀ x:E, (∀ y:E, Matrix.trace (x.val*y.val)=0) → x=0) →
 Y.map (algebraMap F K)=(P:Matrix (Fin n) (Fin n) K)*Matrix.diagonal a*(↑(P⁻¹) : Matrix (Fin n) (Fin n) K) →
 (if group then Y*Z=1 ∧ Z*Y=1 else True) →
 (∀ x:E,(T x).val=if group then Y*x.val*Z-x.val else Y*x.val-x.val*Y) →
 IsCompl (LinearMap.ker T) (LinearMap.range T) ∧
 ∀ x : LinearMap.ker T, x≠0 →
 ∃ y : LinearMap.ker T,Matrix.trace (x.val.val*y.val.val)≠0)) := by
  classical
  intro F K _ _ _ n E Y Z group T P a htr hY hZ hT
  have comm (x:E) (hx:x∈LinearMap.ker T) : Y*x.val=x.val*Y := by
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    rw [hT] at h
    split at hZ
    · rename_i hg
      rw [ite_eq_left hg] at h
      have h' := congrArg (fun U : Matrix (Fin n) (Fin n) F => U*Y)
        (sub_eq_zero.mp (show Y*x.val*Z-x.val=0 from h))
      simpa only [mul_assoc,hZ.2,mul_one] using h'
    · rename_i hg
      rw [ite_eq_right hg] at h
      exact sub_eq_zero.mp h
  have im (x : E) (hx:x∈LinearMap.range T) :
      ∃ w : Matrix (Fin n) (Fin n) F, x.val=Y*w-w*Y := by
    obtain ⟨z,rfl⟩ := hx
    rw [hT]
    split at hZ
    · rename_i hg
      refine ⟨z.val*Z,?_⟩
      rw [ite_eq_left hg,mul_assoc,mul_assoc,hZ.2,mul_one]
    · rename_i hg
      exact ⟨z.val,ite_eq_right hg⟩
  let f : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) K := (algebraMap F K).mapMatrix
  let L := fun U => (P⁻¹).val * f U * P.val
  have lm (U V : Matrix (Fin n) (Fin n) F) : L (U*V) = L U * L V := by
    simp only [L,map_mul,mul_assoc,Units.mul_inv_cancel_left]
  have ly : L Y = Matrix.diagonal a := by
    change (P⁻¹).val * (Y.map (algebraMap F K)) * P.val = _
    rw [hY]
    simp only [mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul,mul_one]
  have hd : Disjoint (LinearMap.ker T) (LinearMap.range T) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨w,hw⟩ := im x hy
    have hc := congrArg L (comm x hx)
    rw [lm,lm,ly] at hc
    have hl : L x.val = Matrix.diagonal a * L w - L w * Matrix.diagonal a := by
      rw [hw,← ly,← lm,← lm]
      simp only [L,map_sub,mul_sub,sub_mul]
    have hz : L x.val = 0 := by
      ext i j
      rw [Matrix.zero_apply]
      by_cases he : a i = a j
      · rw [hl,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,he,mul_comm,sub_self]
      · have h := congrArg (fun U:Matrix (Fin n) (Fin n) K => U i j) hc
        rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (L x.val i j)] at h
        exact (mul_eq_zero.mp (show (a i-a j)*L x.val i j = 0 by
          rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr he)
    have hf := congrArg (fun U : Matrix (Fin n) (Fin n) K => P.val * U * (P⁻¹).val) hz
    simp only [L,mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv,mul_one,mul_zero,zero_mul] at hf
    apply Subtype.ext
    ext i j
    apply (algebraMap F K).injective
    simpa [f] using congrArg (fun U : Matrix (Fin n) (Fin n) K => U i j) hf
  have ht : LinearMap.ker T ⊔ LinearMap.range T = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (by rw [add_comm,T.finrank_range_add_finrank_ker]) hd
  refine ⟨⟨hd,codisjoint_iff.mpr ht⟩,?_⟩
  intro x hx
  by_contra! h
  apply hx
  apply Subtype.ext
  apply htr
  intro y
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show y∈LinearMap.ker T ⊔ LinearMap.range T by
    rw [ht]; exact Submodule.mem_top)
  obtain ⟨w,hw⟩ := im v hv
  have hu' : Matrix.trace (x.val.val*u.val)=0 := h ⟨u,hu⟩
  rw [Submodule.coe_add,mul_add,Matrix.trace_add,hu',zero_add,hw,mul_sub,Matrix.trace_sub,
    ← mul_assoc,← comm x.val x.property,mul_assoc,Matrix.trace_mul_comm Y,mul_assoc,sub_self]
end

theorem Conjectures.EdgePublic.HcSemisimpleCentralizerAndSmoothCenter : (by
  classical
  exact ((∀ (F K : Type) [Field F] [Field K] [Algebra F K]
 (p b n : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
 (X : Matrix (Fin n) (Fin n) F) (S N : Matrix (Fin n) (Fin n) K)
 (P : (Matrix (Fin n) (Fin n) K)ˣ) (a : Fin n → K) (group : Bool),
 5≤p → n≤p^b →
 S=(P:Matrix (Fin n) (Fin n) K)*Matrix.diagonal a*(↑(P⁻¹) : Matrix (Fin n) (Fin n) K) →
 S*N=N*S → N^n=0 →
 (if group then IsUnit S ∧ X.map (algebraMap F K)=S*(1+N)
  else X.map (algebraMap F K)=S+N) →
 ∃ Y : Matrix (Fin n) (Fin n) F,
 Y=X^(p^b) ∧ Y.map (algebraMap F K)=S^(p^b) ∧
 ∀ (R : Type) [CommRing R] [Algebra K R] (Z : Matrix (Fin n) (Fin n) R),
 (Z*S.map (algebraMap K R)=S.map (algebraMap K R)*Z ↔
 Z*(Y.map (algebraMap F K)).map (algebraMap K R)=
 (Y.map (algebraMap F K)).map (algebraMap K R)*Z)) ∧
 (∀ (F : Type) [Field F] [IsAlgClosed F] (G I W : Type) (n : ℕ)
 (E : Submodule F (Matrix (Fin n) (Fin n) F))
 [Group G] [Fintype I] [DecidableEq I]
 (act : G →* (Module.End F E)ˣ) (B : Subgroup G) (q : Submodule F E)
 (w₀ : W) (w : W → G) (e : E) (f h : I → E),
 let A := fun g x => (act g : Module.End F E) x
 (∀ g, ∃ b₁∈B, ∃ b₂∈B, ∃ t, g=b₁*w t*b₂) → w w₀=1 →
 (∀ b∈B, ∀ x∈q, A b x∈q) → e∈q →
 ∀ (pos : I → E →ₗ[F] F) (neg : W → E →ₗ[F] F),
 (∀ b∈B, ∀ i, pos i (A b e)≠0) →
 (∀ t, t≠w₀ → (∀ y∈q, neg t y=0) ∧
    ∃ i, ∃ c:F, c≠0 ∧ ∀ y, neg t (A (w t) y)=c*pos i y) →
 ∀ (R:Type) [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
 (pt:G → R →ₐ[F] F) (J:Ideal R) (u:Fin n × Fin n → R)
 (D:E → R →ₗ[F] F),
 let L := Ideal.span (Set.range u)
 Function.Surjective pt → Algebra.Smooth F (R ⧸ L) →
 (∀ g∈B, ∀ x∈J, pt g x=0) →
 (∀ g i, pt g (u i)=(A g e-e).val i.1 i.2) →
 (∀ z x y, D z (x*y)=pt 1 x*D z y+pt 1 y*D z x) →
 (∀ z i, D z (u i)=(z.val*e.val-e.val*z.val) i.1 i.2) →
 (∀ z, (∀ x∈J, D z x=0) → z∈q) →
 LinearIndependent F f → (Submodule.span F (Set.range f) ⊓ q)=⊥ →
 (∀ i,e.val*(f i).val-(f i).val*e.val=(h i).val) →

 (∀ g,A g e=e → g∈B) ∧ J≤L ∧
 (∀ z:E,e.val*z.val=z.val*e.val → z∈q) ∧ LinearIndependent F h) ∧
 (∀ (F : Type) [Field F] (t r p : ℕ) [Fact p.Prime] [CharP F p]
 (root coroot : Fin r → Fin t → ℤ)
 (D : Matrix (Fin t) (Fin t) F) (c : Fin r → F),
 5≤p → r≤2*p-3 → Matrix.det D≠0 → (∀ i,c i≠0) →
 (∀ i j, ∑ k,(coroot i k:F)*D k j=c i*(root i j:F)) →
 LinearIndependent F (fun i j => (coroot i j:F)) →
 LinearIndependent F (fun i j => (root i j:F)) ∧
 Function.Surjective (fun x : Fin t → F => fun i => ∑ j,(root i j:F)*x j) ∧
 (∀ x : Fin t → ℤ,
 p • x∈Submodule.span ℤ (Set.range root) → x∈Submodule.span ℤ (Set.range root)) ∧
 (∀ x : Fin t → ℤ,
 p • x∈Submodule.span ℤ (Set.range coroot) → x∈Submodule.span ℤ (Set.range coroot)) ∧
 Algebra.Smooth F
 (AddMonoidAlgebra F ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range root))) ∧
 ∀ (D:Type) [AddCommGroup D] [Fintype D]
 (f:D →+ ((Fin t → ℤ) ⧸ Submodule.span ℤ (Set.range coroot))),
 Function.Injective f → ¬p ∣ Fintype.card D ∧
 Algebra.Smooth F (AddMonoidAlgebra F D) ∧ Module.Finite F (AddMonoidAlgebra F D)) ∧
 (∀ (F A : Type) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
 [Algebra.FiniteType F A] (I J : Ideal A) [Algebra.Smooth F (A ⧸ I)],
 (∀ g:A →ₐ[F] F,I≤RingHom.ker g.toRingHom → J≤RingHom.ker g.toRingHom) → J≤I) ∧
 (∀ (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A]
 [Algebra.Smooth F A],
 let eps := Bialgebra.counitAlgHom F A
 letI : Algebra A F := eps.toAlgebra
 letI : IsScalarTower F A F := IsScalarTower.of_algebraMap_eq (fun x => (eps.commutes x).symm)
 ∃ e:A,e*e=e ∧ eps e=1 ∧
 Algebra.Smooth F (A ⧸ Ideal.span ({1-e}:Set A)) ∧
 (∀ f:A,f*f=f → eps f=1 → f*e=e) ∧
 (∀ (K : Type) [Field K] [Algebra F K],
 IsPreconnected (Set.univ : Set (PrimeSpectrum
 (TensorProduct F K (A ⧸ Ideal.span ({1-e}:Set A))))) ∧
 ∀ x:A →ₐ[F] K,(x e=1 ↔ (∃ g:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] K,
 ∀ t,g (Ideal.Quotient.mk _ t)=x t))) ∧
 (∀ (K C:Type) [Field K] [Algebra F K] [CommRing C] [Algebra F C]
 (a:A →ₐ[F] C) (z x:C →ₐ[F] K),
 IsPreconnected (Set.univ:Set (PrimeSpectrum C)) →
 (∀ t,z (a t)=algebraMap F K (eps t)) →
 x (a e)=1 ∧ ∃ g:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] K,
 ∀ t,g (Ideal.Quotient.mk _ t)=x (a t)) ∧
 (∀ D:Derivation F A F,D e=0 ∧
 ∃ eps₀:(A ⧸ Ideal.span ({1-e}:Set A)) →ₐ[F] F,
 (∀ t,eps₀ (Ideal.Quotient.mk _ t)=eps t) ∧
 letI : Algebra (A ⧸ Ideal.span ({1-e}:Set A)) F := eps₀.toAlgebra
 letI : IsScalarTower F (A ⧸ Ideal.span ({1-e}:Set A)) F :=
 IsScalarTower.of_algebraMap_eq (fun x => (eps₀.commutes x).symm)
 ∃ D₀:Derivation F (A ⧸ Ideal.span ({1-e}:Set A)) F,
 ∀ t,D₀ (Ideal.Quotient.mk _ t)=D t)) ∧
 (∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ)
 (E : Submodule F (Matrix (Fin n) (Fin n) F))
 (Y Z : Matrix (Fin n) (Fin n) F) (group : Bool) (T : E →ₗ[F] E)
 (P : (Matrix (Fin n) (Fin n) K)ˣ) (a : Fin n → K),
 (∀ x:E, (∀ y:E, Matrix.trace (x.val*y.val)=0) → x=0) →
 Y.map (algebraMap F K)=(P:Matrix (Fin n) (Fin n) K)*Matrix.diagonal a*(↑(P⁻¹) : Matrix (Fin n) (Fin n) K) →
 (if group then Y*Z=1 ∧ Z*Y=1 else True) →
 (∀ x:E,(T x).val=if group then Y*x.val*Z-x.val else Y*x.val-x.val*Y) →
 IsCompl (LinearMap.ker T) (LinearMap.range T) ∧
 ∀ x : LinearMap.ker T, x≠0 →
 ∃ y : LinearMap.ker T,Matrix.trace (x.val.val*y.val.val)≠0))) := by
  exact ⟨hcc6p0, hcc6p1, hcc6p2, hcc6p3, hcc6p4, hcc6p5⟩
