import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup075GenerateBasic
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zGenerateRepeat

/-! Lift a dense subgroup through the addition of a repeated linear factor. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

lemma repeated_kernel (hh : Dense H W) (hg : LinearGroup H) (hu : (2:K)≠0)
    (hw : W.eval a=0) {V : K[X]} (hv : V=(X-C a)*W)
    {g : SL (AdjoinRoot V)} (he : Flat (res V W) g) : g ∈ reduction H V := by
  obtain ⟨F,hf⟩ := dvd_iff_isRoot.mpr (show W.IsRoot a from hw)
  have hp : high (res V (X-C a)) ∈ reduction H V := by
    simpa using reduce_mem V (hg.affine a 1)
  have hl : low 1 ∈ reduction H V := by simpa using reduce_mem V hg.one
  have hb : flip _ ∈ reduction H V := by
    have hf : send (res V) (flip _)=flip _ := by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
    exact hf ▸ reduce_mem V hg.flip
  refine deepen (f:=res V F) hp hl hb ?_ ?_ ?_ (hh.lower V) he
  · rw [← dswRoot_map_mul,← hv]
    exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  · rw [← dswRoot_map_mul,← hf]
  simpa only [map_ofNat] using hu.isUnit.map ((res V).comp C)

lemma Dense.repeated (hh : Dense H W) (hg : LinearGroup H) (hu : (2:K)≠0)
    (hw : W.eval a=0) : Dense H ((X-C a)*W) := by
  intro A
  obtain ⟨h,hm,he⟩ := hh.near ((X-C a)*W) A
  have hr := repeated_kernel hh hg hu hw rfl he
  simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using
    (reduction H ((X-C a)*W)).mul_mem hm ((reduction H ((X-C a)*W)).inv_mem hr)

end Generate
end DSWBlock.Cover

end

end zGenerateRepeat

section zGenerateIsolate

/-! Iterated commutators isolate a new root without disturbing any of the old multiplicities. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

variable [Fintype K]

lemma separate_mul (hk : 3<Fintype.card K) (h₁ : ∀ g, Separate H U a g)
    (h₂ : ∀ g, Separate H W a g) (g : SL K) : Separate H (U*W) a g := by
  refine perfect hk (fun _ _ ha hb => ha.mul hb) ?_ g
  intro x y
  obtain ⟨A,ha,hx,rfl⟩ := h₁ x
  obtain ⟨B,hb,hy,rfl⟩ := h₂ y
  exact ⟨_,bracket_mem ha hb,hx.commOrder hy,send_bracket ..⟩

def poly (s : Multiset K) := (s.map fun a => X-C a).prod

omit [Fintype K] in
@[simp] lemma poly_empty : poly (0 : Multiset K)=1 := by simp [poly]
omit [Fintype K] in
@[simp] lemma poly_cons (a : K) (s : Multiset K) : poly (a ::ₘ s)=(X-C a)*poly s := by
  simp [poly]

lemma isolate (hg : LinearGroup H) (hk : 3<Fintype.card K)
    {s : Multiset K} (hn : (poly s).eval a ≠ 0) (g : SL K) : Separate H (poly s) a g := by
  induction s using Multiset.induction_on generalizing g with
  | empty => rw [poly_empty];exact separate_one hg a g
  | @cons b s ih =>
    rw [poly_cons,eval_mul,eval_sub,eval_X,eval_C] at hn
    rw [poly_cons]
    exact separate_mul hk (separate_pair hg (sub_ne_zero.mp (left_ne_zero_of_mul hn)))
      (ih (right_ne_zero_of_mul hn)) g

end Generate
end DSWBlock.Cover

end

end zGenerateIsolate

section zGenerateDistinct

/-! Lift through a new root by applying one isolated correction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

lemma Dense.distinct [Fintype K] (hg : LinearGroup H) (hk : 3<Fintype.card K)
    {s : Multiset K} (hh : Dense H (poly s)) (hn : (poly s).eval a≠0) :
    Dense H ((X-C a)*poly s) := by
  intro A
  obtain ⟨B,hb,he⟩ := in_reduction.mp (hh A)
  obtain ⟨D,hd,hw,hv⟩ := isolate hg hk hn (send (evalRingHom a) (A*B⁻¹))
  refine in_reduction.mpr ⟨D*B,H.mul_mem hd hb,join hn ?_ ?_⟩
  · rw [send_mul,hv,send_mul,send_inv,inv_mul_cancel_right]
  rw [send_mul,flat_iff.mp hw,one_mul,he]

end Generate
end DSWBlock.Cover

end

end zGenerateDistinct

section zGenerateFull

/-! The elementary degree-one matrices generate the full special linear group at every split polynomial level. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

lemma Dense.all (hm : V.Monic) (hd : Dense H V) (g : SL (AdjoinRoot V)) :
    g ∈ reduction H V := by
  let := quotient_artinian hm
  refine elementary (P:=fun h => h ∈ reduction H V)
    (fun _ _ ha hb => (reduction H V).mul_mem ha hb) ?_ ?_ g
  · intro x
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    simpa only [send_high,res] using hd (high P)
  intro x
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  simpa only [send_low,res] using hd (low P)

variable [Fintype K]
lemma dense (hg : LinearGroup H) (hk : 3<Fintype.card K) (hu : (2:K)≠0)
    (hm : V.Monic) (hs : V.Splits) : Dense H V := by
  suffices ∀ s : Multiset K, Dense H (poly s) by rw [hs.eq_prod_roots_of_monic hm]; exact this _
  intro s
  induction s using Multiset.induction_on with
  | empty => rw [poly_empty];exact Dense.unit _
  | @cons a s ih =>
    rw [poly_cons]
    by_cases he : (poly s).eval a=0
    · exact ih.repeated hg hu he
    exact ih.distinct hg hk he

theorem LinearGroup.surjective (hg : LinearGroup H) (hk : 3<Fintype.card K)
    (hu : (2:K)≠0) (hm : V.Monic) (hs : V.Splits) (g : SL (AdjoinRoot V)) :
    ∃ A ∈ H, send (res V) A=g := in_reduction.mp ((dense hg hk hu hm hs).all hm g)

end Generate
end DSWBlock.Cover

end

end zGenerateFull

section zGenerateBased

/-! Remove the constant reduction by a telescoping product indexed by a frame at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

def sectionAt (π : K[X] →+* R) (A : SL K[X]) (x : SL K) : SL R :=
  send (π.comp C) x * send π A * (send (π.comp C) (x * send (evalRingHom 0) A))⁻¹

lemma section_mul (π : K[X] →+* R) (x : SL K) :
    sectionAt π (A*B) x=sectionAt π A x*sectionAt π B (x*send (evalRingHom 0) A) := by
  simp only [sectionAt,send_mul,mul_inv_rev]
  group

lemma section_inv (π : K[X] →+* R) (x : SL K) :
    sectionAt π A⁻¹ x=(sectionAt π A (x*(send (evalRingHom 0) A)⁻¹))⁻¹ := by
  simp only [sectionAt,send_mul,send_inv,mul_inv_rev]
  group

def augmented (π : K[X] →+* R) (G : Subgroup (SL R)) : Subgroup (SL K[X]) where
  carrier := {A | ∀ x, sectionAt π A x ∈ G}
  one_mem' x := by simp [sectionAt]
  mul_mem' ha hb x := by rw [section_mul];exact G.mul_mem (ha _) (hb _)
  inv_mem' ha x := by rw [section_inv];exact G.inv_mem (ha _)

lemma section_const (π : K[X] →+* R) (x y : SL K) :
    sectionAt π (send C y) x=1 := by
  have ho : send (evalRingHom 0) (send C y)=y := by
    apply mat_ext
    apply Arr.ext <;> exact eval_C
  have hi : send π (send C y)=send (π.comp C) y := by apply mat_ext; rfl
  rw [sectionAt,ho,hi,send_mul,mul_inv_cancel]

end Generate
end DSWBlock.Cover

end

end zGenerateBased

section zGenerateDirection

/-! The polynomial shears with their constant reduction removed run in nilpotent directions. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

def direction (x : SL K) (a : K) := mat x*⟨0,a,0,0⟩*mat x⁻¹

lemma direction_mem [Fintype K] (x : SL K) (a : K) : direction x a ∈ cone K := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rw [direction,tr_flip,← mul_assoc,← mat_mul,inv_mul_cancel,mat_one,one_mul]
    simp [tr]
  simp only [direction,det_mul,mat_det]
  simp [Arr.det]

lemma direction_formula (x : SL K) (a : K) :
    straight (direction x a) =
      mat (send C x * high (C a * X) * (send C x)⁻¹) := by
  have hh : mat (high (C a*X)) =
      1 + (⟨0,a,0,0⟩ : Arr K).map C * scalar X := by
    apply Arr.ext <;> simp [Arr.map,scalar]
  have h₀ : mat (send C x) * mat (send C x)⁻¹=1 := by
    rw [← mat_mul,mul_inv_cancel,mat_one]
  rw [mat_mul,mat_mul,hh,mul_add,add_mul,mul_one,h₀,straight,direction,
    Arr.map_mul,Arr.map_mul,← mat_send,← mat_send,send_inv]
  simp only [mul_assoc]
  rw [scalar_comm]

lemma section_high [Fintype K] (x : SL K) (a : K) :
    sectionAt (res V) (high (C a*X)) x=motion V (direction x a) := by
  have hv : send (evalRingHom 0) (high (C a*X))=1 := by
    rw [send_high]
    apply mat_ext
    change mat (high (eval 0 (C a*X)))=1
    rw [eval_mul,eval_X,mul_zero]
    rfl
  have hi : send (res V) (send C x)=send ((res V).comp C) x := by apply mat_ext; rfl
  apply mat_ext
  rw [sectionAt,hv,mul_one,motion,mat_value _ (straight_det (direction_mem x a)),
    direction_formula,← mat_send,send_mul,send_mul,send_inv,hi]

end Generate
end DSWBlock.Cover

end

end zGenerateDirection

section zGenerateCone

/-! The kernel of evaluation at zero is generated by all constant nilpotent directions. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

variable [Fintype K]

lemma augmented_linear {S : Subgroup (SL (AdjoinRoot V))}
    (hs : ∀ N ∈ cone K, motion V N ∈ S) : LinearGroup (augmented (res V) S) := by
  constructor
  · intro g x
    rw [section_const]
    exact S.one_mem
  intro a x
  rw [section_high]
  exact hs _ (direction_mem ..)

omit [Fintype K] in
lemma based_section (hx : X ∣ V) (he : send (atZero hx) (send (res V) A)=1) :
    sectionAt (res V) A 1=send (res V) A := by
  have ho : send (evalRingHom 0) A=1 := by
    refine Eq.trans ?_ he
    apply mat_ext
    apply Arr.ext <;> exact (atZero_res hx _).symm
  rw [sectionAt,ho,one_mul,send_one,inv_one,mul_one,one_mul]

theorem based_generate (hk : 3<Fintype.card K) (hu : (2:K)≠0)
    (hm : V.Monic) (hs : V.Splits) (hx : X ∣ V)
    {S : Subgroup (SL (AdjoinRoot V))} (hc : ∀ N ∈ cone K, motion V N ∈ S)
    {g : SL (AdjoinRoot V)} (hg : send (atZero hx) g=1) : g ∈ S := by
  obtain ⟨A,ha,rfl⟩ := (augmented_linear hc).surjective hk hu hm hs g
  have hh : sectionAt (res V) A 1 ∈ S := ha 1
  rwa [based_section hx hg] at hh

end Generate
end DSWBlock.Cover

end

end zGenerateCone

section zGeometryExtension

/-! Extend any specialization from the affine line across an integral algebra. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}

lemma quotient_range [IsAlgClosed L] [Algebra L[X] R] [Algebra.IsIntegral L[X] R]
    [IsDomain S] (φ : R →+* S) (i : L →+* S) (t : L)
    (he : φ.comp (algebraMap L[X] R)=i.comp (evalRingHom t)) (x : R) :
    φ x ∈ i.range := by
  obtain ⟨P,hm,hp⟩ := Algebra.IsIntegral.isIntegral (R:=L[X]) x
  refine (IsAlgClosed.splits (P.map (evalRingHom t))).mem_range_of_isRoot
    (hm.map _).ne_zero ?_
  rw [IsRoot,eval_map,eval₂_map,← he,← hom_eval₂,hp,dswRoot_map_zero]

lemma extend_eval [IsAlgClosed L] [Algebra L[X] R] [Algebra.IsIntegral L[X] R]
    (hi : Function.Injective (algebraMap L[X] R)) (t : L) :
    ∃ φ : R →+* L, ∀ P, φ (algebraMap L[X] R P)=eval t P := by
  let J := RingHom.ker (evalRingHom t)
  have : J.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x,eval_C⟩
  obtain ⟨Q,hm,hq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=R) J
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi];exact bot_le)
  let := Ideal.Quotient.field Q
  let π := Ideal.Quotient.mk Q
  let i := (π.comp (algebraMap L[X] R)).comp C
  have he : π.comp (algebraMap L[X] R)=i.comp (evalRingHom t) := by
    apply RingHom.ext
    intro P
    change π (algebraMap L[X] R P)=π (algebraMap L[X] R (C (eval t P)))
    rw [← sub_eq_zero,← dswRoot_map_sub,← dswRoot_map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change P-C (eval t P) ∈ Q.under L[X]
    rw [hq]
    change eval t (P-C (eval t P))=0
    rw [eval_sub,eval_C,sub_self]
  have hs : Function.Surjective i := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact quotient_range π i t he x
  let e := RingEquiv.ofBijective i ⟨i.injective,hs⟩
  refine ⟨e.symm.toRingHom.comp π,fun P => ?_⟩
  exact (congrArg e.symm (DFunLike.congr_fun he P)).trans (e.symm_apply_apply _)

end Geometry
end DSWBlock.Cover

end

end zGeometryExtension

section zGeometryPower

/-! Bounded linear span of a strictly increasing sequence of powers implies integrality. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}

variable {M : Type} [AddCommGroup M] [Module S M]

lemma relation [IsNoetherian S M] (v : ℕ → M) :
    ∃ n, v n ∈ Submodule.span S (v '' Set.Iio n) := by
  let f : ℕ →o Submodule S M := ⟨fun n => Submodule.span S (v '' Set.Iio n),
    fun _ _ h => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
  obtain ⟨n,h⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian S M) f
  refine ⟨n,?_⟩
  change v n ∈ f n
  rw [h (n+1) (by omega)]
  exact Submodule.subset_span ⟨n,Nat.lt_succ_self _,rfl⟩

lemma integral_powers [Algebra S R] [Nontrivial S] [IsNoetherian S M] (x : R)
    (v : ℕ → M) (φ : M →ₗ[S] R) {d : ℕ → ℕ} (hd : StrictMono d)
    (hv : ∀ n, φ (v n)=x^(d n)) : IsIntegral S x := by
  obtain ⟨n,h⟩ := relation (S:=S) v
  have he : ∃ P : S[X], P.degree < (d n:WithBot ℕ) ∧ aeval x P=φ (v n) := by
    generalize hz : v n=y at h ⊢
    clear hz
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m,hm,rfl⟩ := hy
      exact ⟨X^(d m),by rw [degree_X_pow];exact_mod_cast hd hm,by simp [hv]⟩
    | zero => exact ⟨0,by simp,by simp⟩
    | add y z _ _ ih ij =>
      obtain ⟨P,hp,hp'⟩ := ih
      obtain ⟨Q,hq,hq'⟩ := ij
      exact ⟨P+Q,(degree_add_le ..).trans_lt (max_lt hp hq),by simp [hp',hq']⟩
    | smul a y _ ih =>
      obtain ⟨P,hp,hp'⟩ := ih
      exact ⟨a • P,(degree_smul_le ..).trans_lt hp,by simp [hp']⟩
  obtain ⟨P,hp,hp'⟩ := he
  refine ⟨X^d n-P,monic_X_pow_sub hp,?_⟩
  rw [← aeval_def]
  simp [hp',hv]

end Geometry
end DSWBlock.Cover

end

end zGeometryPower

section zGeometryPlace

/-! Partial specializations of functions on a set, expressed as single-valued ring relations. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}

structure Place (I L : Type) [Field L] where
  holds : (I → L) → L → Prop
  unique : ∀ {f x y}, holds f x → holds f y → x=y
  const : ∀ x, holds (fun _ => x) x
  add : ∀ {f g x y}, holds f x → holds g y → holds (fun i => f i+g i) (x+y)
  mul : ∀ {f g x y}, holds f x → holds g y → holds (fun i => f i*g i) (x*y)

namespace Place
variable (P : Place I L) {f g : I → L} {x y : L}

lemma neg (h : P.holds f x) : P.holds (fun i => -f i) (-x) := by
  simpa using P.mul (P.const (-1)) h

lemma sub (h : P.holds f x) (k : P.holds g y) :
    P.holds (fun i => f i-g i) (x-y) := by
  simp only [sub_eq_add_neg]
  exact P.add h (P.neg k)

lemma pow (h : P.holds f x) (n : ℕ) : P.holds (fun i => f i^n) (x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.const (1:L)
  | succ n ih =>
    simp only [pow_succ]
    exact P.mul ih h

lemma sum {J : Type} (s : Finset J) (u : I → J → L) (v : J → L)
    (h : ∀ j, P.holds (fun i => u i j) (v j)) :
    P.holds (fun i => ∑ j ∈ s, u i j) (∑ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using P.const 0
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact P.add (h j) ih

end Place

end Geometry
end DSWBlock.Cover

end

end zGeometryPlace

section zGeometrySpecial

/-! An affine parameter with infinite image gives restricted specializations at every scalar. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}

def profile (u : I → L) : L[X] →+* (I → L) := RingHom.pi fun i => evalRingHom (u i)

lemma profile_inj {u : I → L} (hu : (Set.range u).Infinite) :
    Function.Injective (profile u) := by
  intro P Q he
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hu.mono ?_)
  rintro _ ⟨i,rfl⟩
  exact congrFun he i

variable [Algebra L[X] (I → L)]

def extensionPlace (φ : integralClosure L[X] (I → L) →+* L)
    (hc : ∀ x : L, φ (algebraMap L[X] _ (C x))=x)
    (he : ∀ x : L, algebraMap L[X] (I → L) (C x)=(fun _ => x)) :
    Place I L where
  holds f x := ∃ a : integralClosure L[X] (I → L), (↑a : I → L)=f ∧ φ a=x
  unique := by
    rintro _ _ _ ⟨a,rfl,rfl⟩ ⟨b,hb,rfl⟩
    exact congrArg φ (Subtype.ext hb.symm)
  const x := ⟨algebraMap L[X] _ (C x),he x,hc x⟩
  add := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a+b,rfl,dswRoot_map_add ..⟩
  mul := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a*b,rfl,dswRoot_map_mul ..⟩

lemma specialize [IsAlgClosed L] {u : I → L} (hu : (Set.range u).Infinite)
    (hp : algebraMap L[X] (I → L)=profile u) (t : L) :
    ∃ P : Place I L, P.holds u t ∧ ∀ f : I → L, IsIntegral L[X] f → ∃ x, P.holds f x := by
  let B := integralClosure L[X] (I → L)
  have hi : Function.Injective (algebraMap L[X] B) := by
    intro f g he
    apply profile_inj hu
    rw [← hp]
    exact congrArg B.subtype he
  obtain ⟨φ,hφ⟩ := extend_eval hi t
  have hc (x : L) : φ (algebraMap L[X] B (C x))=x := (hφ _).trans eval_C
  have he (x : L) : algebraMap L[X] (I → L) (C x)=(fun _ => x) := by
    rw [hp]
    funext i
    exact eval_C
  refine ⟨extensionPlace φ hc he,⟨algebraMap L[X] B X,?_,(hφ _).trans eval_X⟩,?_⟩
  · change algebraMap L[X] (I → L) X=u
    rw [hp]
    funext i
    exact eval_X
  exact fun f hf => ⟨_,⟨f,hf⟩,rfl,rfl⟩

end Geometry
end DSWBlock.Cover

end

end zGeometrySpecial

section zGeometrySpan

/-! If a finitely generated module in an algebra is stable under a Frobenius power then its elements are integral. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}

variable [Algebra R S] {q : ℕ}

lemma power_integral [Nontrivial R] [IsNoetherianRing R]
    (W : Submodule R S) (hf : W.FG) (hq : 1<q) (hw : ∀ x ∈ W, x^q ∈ W)
    {x : S} (hx : x ∈ W) : IsIntegral R x := by
  have := isNoetherian_of_fg_of_noetherian W hf
  have ht (n : ℕ) : x^(q^n) ∈ W := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ,pow_mul]
      exact hw _ ih
  exact integral_powers x (fun n => ⟨_,ht n⟩) W.subtype
    (pow_right_strictMono₀ hq) (fun _ => rfl)

lemma power_stable {s : Set S} (ρ : S →+* S) (hp : ∀ x, ρ x=x^q)
    (hw : ∀ x ∈ s, x^q ∈ Submodule.span R s) :
    ∀ x ∈ Submodule.span R s, x^q ∈ Submodule.span R s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hw x hx
  | zero => rw [← hp,dswRoot_map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [← hp,dswRoot_map_add,hp,hp]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def,mul_pow,← dswRoot_map_pow,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

lemma family_integral [Nontrivial R] [IsNoetherianRing R] {J : Type} [Finite J]
    (v : J → S) (ρ : S →+* S) (hp : ∀ x, ρ x=x^q) (hq : 1<q)
    (hw : ∀ j, (v j)^q ∈ Submodule.span R (Set.range v))
    (j : J) : IsIntegral R (v j) := by
  refine power_integral _ (Submodule.fg_span (Set.finite_range v)) hq
    (power_stable ρ hp ?_) (Submodule.subset_span ⟨j,rfl⟩)
  rintro _ ⟨k,rfl⟩
  exact hw k

end Geometry
end DSWBlock.Cover

end

end zGeometrySpan

section zGeometryBasis

/-! Coordinates relative to a fixed basis commute with Frobenius. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

structure FixedBasis (B : Module.Basis J L S) (σ : S →+* S) (q : ℕ) : Prop where
  fixed : ∀ j, σ (B j) = B j
  action : ∀ t : L, σ (algebraMap L S t)=algebraMap L S (t^q)

lemma FixedBasis.coord {q : ℕ} (h : FixedBasis B σ q) (j : J) (x : S) :
    B.coord j (σ x)=(B.coord j x)^q := by
  have he : σ x=∑ k, (B.coord k x)^q • B k := by
    conv_lhs => rw [← B.sum_repr x]
    rw [dswRoot_map_sum]
    apply sum_congr rfl
    intro k _
    rw [Algebra.smul_def,Algebra.smul_def,dswRoot_map_mul,h.fixed,h.action]
    rfl
  rw [he]
  rw [← B.equivFun_symm_apply (fun k => (B.coord k x)^q),Module.Basis.coord_apply,
    ← B.equivFun_apply,LinearEquiv.apply_symm_apply]

lemma basis_action (κ : K →+* L) (hm : V.Monic) :
    FixedBasis (AdjoinRoot.powerBasis (hm.map κ).ne_zero).basis (residuePower κ V)
      (Fintype.card K) := by
  constructor
  · intro i
    rw [PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis_gen,dswRoot_map_pow]
    have hx : residuePower κ V (AdjoinRoot.root (V.map κ))=AdjoinRoot.root (V.map κ) := by
      change residuePower κ V (res _ X)=res _ X
      rw [← residuePower_honors _ _ X]
      exact congrArg _ (Polynomial.map_X _)
    rw [hx]
  exact power_constant κ V

end Geometry
end DSWBlock.Cover

end

end zGeometryBasis

section zGeometryAcross

/-! Specialization in a finite-dimensional algebra can be tested on any basis. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

def Across (P : Place I L) (f : I → S) (x : S) : Prop :=
  ∀ ℓ : S →ₗ[L] L, P.holds (fun i => ℓ (f i)) (ℓ x)

lemma evaluate_coords (B : Module.Basis J L S) (ℓ : S →ₗ[L] L) (x : S) :
    (∑ j, B.coord j x*ℓ (B j))=ℓ x := by
  conv_rhs => rw [← B.sum_repr x,dswRoot_map_sum]
  simp [Module.Basis.coord_apply]

lemma across_basis (B : Module.Basis J L S)
    (h : ∀ j, P.holds (fun i => B.coord j (f i)) (B.coord j x)) : Across P f x := by
  intro ℓ
  simpa only [evaluate_coords] using P.sum univ (fun i j => B.coord j (f i)*ℓ (B j))
    (fun j => B.coord j x*ℓ (B j)) (fun j => P.mul (h j) (P.const _))

omit [Fintype J] in
lemma Across.unique (B : Module.Basis J L S) (hx : Across P f x) (hy : Across P f y) :
    x=y := B.ext_elem fun j => P.unique (hx (B.coord j)) (hy (B.coord j))

lemma across_exists (B : Module.Basis J L S)
    (h : ∀ j, ∃ t, P.holds (fun i => B.coord j (f i)) t) : ∃ x, Across P f x := by
  choose t ht using h
  refine ⟨B.equivFun.symm t,across_basis B ?_⟩
  intro j
  rw [Module.Basis.coord_apply,← B.equivFun_apply,LinearEquiv.apply_symm_apply]
  exact ht _

lemma Across.const (P : Place I L) (x : S) : Across P (fun _ => x) x :=
  fun _ => P.const _

lemma Across.add (hx : Across P f x) (hy : Across P g y) :
    Across P (fun i => f i+g i) (x+y) := by
  intro ℓ
  simp only [dswRoot_map_add]
  exact P.add (hx ℓ) (hy ℓ)

lemma Across.sub (hx : Across P f x) (hy : Across P g y) :
    Across P (fun i => f i-g i) (x-y) := by
  intro ℓ
  simp only [dswRoot_map_sub]
  exact P.sub (hx ℓ) (hy ℓ)

end Geometry
end DSWBlock.Cover

end

end zGeometryAcross

section zGeometryOperations

/-! Specialization respects products, scalar extension, and the coefficient Frobenius. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

lemma Across.smul {t : L} (ht : P.holds u t) (hx : Across P f x) :
    Across P (fun i => u i • f i) (t • x) := by
  intro ℓ
  simp only [map_smul,smul_eq_mul]
  exact P.mul ht (hx ℓ)

lemma Across.scalar {t : L} (ht : P.holds u t) :
    Across P (fun i => algebraMap L S (u i)) (algebraMap L S t) := by
  simpa only [Algebra.smul_def,mul_one] using Across.smul ht (Across.const P (1:S))

lemma evaluate_product (B : Module.Basis J L S) (ℓ : S →ₗ[L] L) (x y : S) :
    (∑ j, B.coord j x*ℓ (B j*y))=ℓ (x*y) :=
  evaluate_coords B (ℓ.comp (LinearMap.mulRight L y)) x

lemma Across.mul (B : Module.Basis J L S) (hx : Across P f x) (hy : Across P g y) :
    Across P (fun i => f i*g i) (x*y) := by
  intro ℓ
  simpa only [evaluate_product] using P.sum univ
    (fun i j => B.coord j (f i)*ℓ (B j*g i)) (fun j => B.coord j x*ℓ (B j*y))
    (fun j => P.mul (hx (B.coord j)) (hy (ℓ.comp (LinearMap.mulLeft L (B j)))))

lemma Across.frob {q : ℕ} (hb : FixedBasis B σ q) (hx : Across P f x) :
    Across P (fun i => σ (f i)) (σ x) := by
  apply across_basis B
  intro j
  simp only [hb.coord]
  exact P.pow (hx _) q

end Geometry
end DSWBlock.Cover

end

end zGeometryOperations

section zGeometryEntries

/-! Extend specializations from entries to matrix arithmetic. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Geometry
variable {L : Type} [Field L] {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [Fintype K] {κ : K →+* L} {V : K[X]} {I : Type}
variable {J : Type} [Fintype J] [Algebra L S] {B : Module.Basis J L S}
  {σ : S →+* S} {u : I → L} {P : Place I L} {f g : I → S} {x y : S}

variable {A D : Arr S} {U Y : I → Arr S}

structure Entries (P : Place I L) (U : I → Arr S) (A : Arr S) : Prop where
  a : Across P (fun i => (U i).a) A.a
  b : Across P (fun i => (U i).b) A.b
  c : Across P (fun i => (U i).c) A.c
  d : Across P (fun i => (U i).d) A.d

lemma Entries.const (P : Place I L) (A : Arr S) : Entries P (fun _ => A) A :=
  ⟨.const _ _,.const _ _,.const _ _,.const _ _⟩

omit [Fintype J] in
lemma Entries.unique (B : Module.Basis J L S) (h : Entries P U A) (k : Entries P U D) :
    A=D := Arr.ext (h.a.unique B k.a) (h.b.unique B k.b) (h.c.unique B k.c) (h.d.unique B k.d)

lemma Entries.add (h : Entries P U A) (k : Entries P Y D) :
    Entries P (fun i => U i+Y i) (A+D) :=
  ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c,h.d.add k.d⟩

lemma Entries.mul (B : Module.Basis J L S) (h : Entries P U A) (k : Entries P Y D) :
    Entries P (fun i => U i*Y i) (A*D) :=
  ⟨(h.a.mul B k.a).add (h.b.mul B k.c),(h.a.mul B k.b).add (h.b.mul B k.d),
   (h.c.mul B k.a).add (h.d.mul B k.c),(h.c.mul B k.b).add (h.d.mul B k.d)⟩

lemma Entries.det (B : Module.Basis J L S) (h : Entries P U A) :
    Across P (fun i => (U i).det) A.det :=
  (h.a.mul B h.d).sub (h.b.mul B h.c)

lemma Entries.frob {q : ℕ} (hb : FixedBasis B σ q) (h : Entries P U A) :
    Entries P (fun i => (U i).map σ) (A.map σ) :=
  ⟨h.a.frob hb,h.b.frob hb,h.c.frob hb,h.d.frob hb⟩

end Geometry
end DSWBlock.Cover

end

end zGeometryEntries
