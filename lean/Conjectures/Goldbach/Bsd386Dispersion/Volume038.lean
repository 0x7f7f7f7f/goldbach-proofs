import Conjectures.Goldbach.Bsd386Dispersion.Volume023
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open scoped RepNotation TensorProduct
namespace Representation
open Representation
variable {R G H K V W:Type*} [Group G] [Group H] [Group K]
  [AddCommMonoid V] [AddCommMonoid W]
section
variable [Semiring R] [Module R V] [Module R W]
  (φ:H →* G) (ψ:G →* K) {ρ:Representation R H V} {τ:Representation R H W}
@[simp] lemma coind_apply_apply (g:G) (x:coindV φ ρ) (t:G):
  (coind φ ρ g x).1 t=x.1 (t*g):=rfl
def Equiv.coindEquiv (e:(Representation.Equiv ρ τ)):(Representation.Equiv (coind φ ρ) (coind φ τ)) where
 toIntertwiningMap:=coindMap φ e.toIntertwiningMap
 invFun:=coindMap φ e.symm.toIntertwiningMap
 left_inv _:=Subtype.ext <| funext fun _ => e.symm_apply_apply _
 right_inv _:=Subtype.ext <| funext fun _ => e.apply_symm_apply _
@[simp] lemma Equiv.coindEquiv_apply (e:(Representation.Equiv ρ τ)) (x:coindV φ ρ) (t:G):
  (e.coindEquiv φ x).1 t=e (x.1 t):=rfl
variable (ρ)
def coindTrans:
  (Representation.Equiv (coind ψ (coind φ ρ)) (coind (ψ.comp φ) ρ)) where
 toFun x:=⟨fun t => (x.1 t).1 1,fun h t => by
  dsimp only [MonoidHom.comp_apply]
  rw [x.2,coind_apply_apply,one_mul]
  simpa only [mul_one] using (x.1 t).2 h 1⟩
 invFun y:=
  ⟨fun t => ⟨fun g => y.1 (ψ g*t),fun h g => by
   dsimp only
   rw [map_mul,mul_assoc]
   exact y.2 _ _⟩,fun g t => by
   ext u
   change y.1 _=y.1 (ψ (u*g)*t)
   rw [map_mul,mul_assoc]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv x:=by
  ext t g
  change (x.1 (ψ g*t)).1 1=_
  rw [x.2,coind_apply_apply,one_mul]
 right_inv y:=by
  ext t
  change y.1 (ψ 1*t)=_
  simp
 isIntertwining' _:=rfl
@[simp] lemma coindTrans_apply (x) (t):
  (coindTrans φ ψ ρ x).1 t=(x.1 t).1 1:=rfl
@[simp] lemma coindTrans_symm_apply (y) (t) (g):
  (((coindTrans φ ψ ρ).symm y).1 t).1 g=y.1 (ψ g*t):=rfl
def coindId:(Representation.Equiv (coind (.id H) ρ) ρ) where
 toFun x:=x.1 1
 invFun v:=⟨fun h => ρ h v,fun h g => by simp⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv x:=Subtype.ext <| funext fun g => by simpa using (x.2 g 1).symm
 right_inv v:=by simp
 isIntertwining' g:=LinearMap.ext fun x => by
  change x.1 (1*g)=ρ g (x.1 1)
  simpa using x.2 g 1
@[simp] lemma coindId_apply (x):coindId ρ x=x.1 1:=rfl
def coindConj (φ':H →* G) (t:G) (ht : ∀ h,φ h*t=t*φ' h):
  (Representation.Equiv (coind φ ρ) (coind φ' ρ)) where
 toFun x:=⟨fun g => x.1 (t*g),fun h g => by
  dsimp only
  rw [← mul_assoc, ← ht,mul_assoc,x.2]⟩
 invFun x:=⟨fun g => x.1 (t⁻¹*g),fun h g => by
  dsimp only
  rw [← x.2]
  apply congrArg x.1
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← ht,mul_assoc,mul_inv_cancel_left]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv x:=Subtype.ext <| funext fun g => congrArg x.1 (mul_inv_cancel_left _ _)
 right_inv x:=Subtype.ext <| funext fun g => congrArg x.1 (inv_mul_cancel_left _ _)
 isIntertwining' g:=LinearMap.ext fun x =>
  Subtype.ext <| funext fun u => congrArg x.1 (mul_assoc _ _ _)
@[simp] lemma coindConj_apply (φ':H →* G) (t:G) (ht) (x) (g):
  (coindConj φ ρ φ' t ht x).1 g=x.1 (t*g):=rfl
variable {E:Type*} [Group E]
  (a:E →* H) (b:K →* G) (φ':E →* K)
  (comm : ∀ x,φ (a x)=b (φ' x))
  (sur:Function.Surjective b) (inj:Function.Injective φ)
  (ran:φ.range.comap b≤φ'.range)
include comm sur inj ran
lemma square_mackey:
  BSD.Common.IsMackey φ b (fun _:Unit => a) (fun _ => φ') (fun _ => 1) where
 comm _ x:=by simpa using comm x
 cover g:=by
  obtain ⟨x,rfl⟩:=sur g
  exact ⟨1,(),x,by simp⟩
 disjoint _ _ _ _ _:=rfl
 lift h _ x hx:=by
  have he:φ h=b x:=by simpa using hx
  obtain ⟨y,rfl⟩:=ran (show x∈φ.range.comap b from ⟨h,he⟩)
  exact ⟨y,inj ((comm y).trans he.symm),rfl⟩
def coindSquare:
  (Representation.Equiv ((coind φ ρ).pull b) (coind φ' (ρ.pull a))):=
 let s:=square_mackey φ a b φ' comm sur inj ran
 .ofLinearEquiv ((s.equiv ρ).trans (.funUnique Unit _ _))
  (fun x f => s.equiv_comm ρ x f ())
@[simp] lemma coindSquare_apply (f) (x):
  (coindSquare φ ρ a b φ' comm sur inj ran f).1 x=f.1 (b x):=by
 change f.1 (1*b x)=_
 rw [one_mul]
end
variable [CommSemiring R] [Module R V] [Module R W]
  (φ:H →* G) (ρ:Representation R H V) (τ:Representation R G W)
def coindReciprocity:
  ((Representation.IntertwiningMap τ (coind φ ρ))) ≃ₗ[R] ((Representation.IntertwiningMap (τ.pull φ) ρ)) where
 toFun f:=
  .ofLinearMap (LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ f.toLinearMap)
   (fun h w => by
    change (f (τ (φ h) w)).1 1=ρ h ((f w).1 1)
    rw [f.comm,coind_apply_apply, ← (f w).2,one_mul,mul_one])
 invFun f:=
  .ofLinearMap ((LinearMap.pi fun g => f.toLinearMap ∘ₗ τ g).codRestrict _ (fun w h g => by
   change f (τ (φ h*g) w)=_
   rw [map_mul]
   exact f.comm h (τ g w)))
   (fun g w => Subtype.ext <| funext fun t => by
    change f (τ t (τ g w))=f (τ (t*g) w)
    rw [map_mul]; rfl)
 left_inv f:=DFunLike.ext _ _ fun w => Subtype.ext <| funext fun g => by
  change (f (τ g w)).1 1=_
  rw [f.comm,coind_apply_apply,one_mul]
 right_inv f:=DFunLike.ext _ _ fun w => by
  change f (τ 1 w)=f w
  rw [map_one]; rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
@[simp] lemma coindReciprocity_apply (f) (w):
  coindReciprocity φ ρ τ f w=(f w).1 1:=rfl
@[simp] lemma coindReciprocity_symm_apply (f) (w) (g):
  ((coindReciprocity φ ρ τ).symm f w).1 g=f (τ g w):=rfl
variable [φ.range.FiniteIndex] (inj:Function.Injective φ)
include inj
lemma exists_coind_projection:
  ∃ e:(Representation.Equiv (τ.tprod (coind φ ρ)) (coind φ ((τ.pull φ).tprod ρ))),
   ∀ w x g,(e (w ⊗ₜ x)).1 g=τ g w ⊗ₜ x.1 g:=by
 classical
 let I:=G ⧸ φ.range
 let:=Fintype.ofFinite I
 let t (i:I):=i.out⁻¹
 have ht:BSD.Common.IsTransversal φ t := .standard φ
 let m (i:I):=LinearMap.GeneralLinearGroup.toLinearEquiv (τ.asGroupHom (t i))
 let e:W ⊗[R] (coindV φ ρ) ≃ₗ[R] coindV φ ((τ.pull φ).tprod ρ):=
  TensorProduct.congr (.refl _ _) (ht.equiv ρ inj) ≪≫ₗ
   TensorProduct.piRight R R W (fun _:I => V) ≪≫ₗ
   LinearEquiv.piCongrRight (fun i => TensorProduct.congr (m i) (.refl _ _)) ≪≫ₗ
   (ht.equiv _ inj).symm
 have he (w:W) (x:coindV φ ρ) (g:G):
   (e (w ⊗ₜ x)).1 g=τ g w ⊗ₜ x.1 g:=by
  obtain ⟨h,i,rfl⟩:=ht.cover g
  dsimp only [e,LinearEquiv.trans_apply]
  rw [ht.equiv_symm_apply]
  change (τ (φ h) (τ (t i) w)) ⊗ₜ (ρ h (x.1 (t i)))=_
  rw [map_mul,x.2]; rfl
 refine ⟨.ofLinearEquiv e ?_,he⟩
 intro g y
 induction y with
 | add _ _ ih₁ ih₂ => simp only [map_add,ih₁,ih₂]
 | tmul w x =>
   ext u
   change (e (τ g w ⊗ₜ coind φ ρ g x)).1 u=(e (w ⊗ₜ x)).1 (u*g)
   rw [he,he,map_mul]; rfl
def coindProjection:
  (Representation.Equiv (τ.tprod (coind φ ρ)) (coind φ ((τ.pull φ).tprod ρ))):=
 (exists_coind_projection φ ρ τ inj).choose
@[simp] lemma coindProjection_tmul (w:W) (x:coindV φ ρ) (g:G):
  (coindProjection φ ρ τ inj (w ⊗ₜ x)).1 g=τ g w ⊗ₜ x.1 g:=
 (exists_coind_projection φ ρ τ inj).choose_spec w x g
end Representation
end CurveBSD
end
section
open Representation
namespace CurveBSD
open Module BSD.Common
namespace Representation
open Representation
variable {H G k ι V:Type*} [Group H] [Group G] [Field k]
  (φ:H →* G)
open Classical in
def extendHere (x:G):(H → k) →ₗ[k] k:=
 if h:x∈φ.range then LinearMap.proj (Classical.choose h) else 0
lemma extendHere_of_notMem (f:H → k) {x} (hx:x∉φ.range):
  extendHere φ x f=0:=by
 simp [extendHere,hx]
lemma extendHere_apply (inj:Function.Injective φ) (f:H → k) (h:H):
  extendHere φ (φ h) f=f h:=by
 have hx:φ h∈φ.range:=⟨h,rfl⟩
 rw [extendHere,dite_eq_left hx]
 exact congrArg f (inj (Classical.choose_spec hx))
section
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ:Representation k H V)
lemma character_coind_transversal (inj:Function.Injective φ) [Fintype ι]
  {t:ι → G} (ht:IsTransversal φ t) (g:G):
  (coind φ ρ).character g =
   ∑ i,extendHere φ (t i*g*(t i)⁻¹) ρ.character:=by
 classical
 rw [character, ← LinearMap.trace_conj' _ (ht.equiv ρ inj),trace_pi]
 refine Finset.sum_congr rfl fun i _ => ?_
 let D:Module.End k V:=
  (LinearMap.proj i ∘ₗ (ht.equiv ρ inj).conj (coind φ ρ g)) ∘ₗ LinearMap.single k (fun _ => V) i
 change LinearMap.trace k V D=_
 have hd (x:V):D x=((ht.equiv ρ inj).symm (Pi.single i x)).1 (t i*g):=rfl
 by_cases hm:t i*g*(t i)⁻¹∈φ.range
 · obtain ⟨h,hh⟩:=hm
   have he:D=ρ h:=by
    ext x
    rw [hd, ← (eq_mul_inv_iff_mul_eq.mp hh),ht.equiv_symm_apply,Pi.single_eq_same]
   rw [he, ← hh,extendHere_apply φ inj]
   rfl
 · have he:D=0:=by
    obtain ⟨h,j,he⟩:=ht.cover (t i*g)
    have hne:j≠i:=by
     rintro rfl
     exact hm ⟨h,eq_mul_inv_iff_mul_eq.mpr he.symm⟩
    ext x
    rw [hd,he,ht.equiv_symm_apply,Pi.single_eq_of_ne hne,map_zero]
    rfl
   rw [he,map_zero,extendHere_of_notMem _ _ hm]
end
variable [φ.range.FiniteIndex]
def induceCharacter:(H → k) →ₗ[k] (G → k):=
 letI:=Fintype.ofFinite (G ⧸ φ.range)
 LinearMap.pi (fun g => ∑ i:G ⧸ φ.range,extendHere φ (i.out⁻¹*g*i.out))
lemma induceCharacter_apply [inst:Fintype (G ⧸ φ.range)] (f:H → k) (g:G):
  induceCharacter φ f g =
   ∑ i:G ⧸ φ.range,extendHere φ (i.out⁻¹*g*i.out) f:=by
 cases Subsingleton.elim inst (Fintype.ofFinite (G ⧸ φ.range))
 simp [induceCharacter,LinearMap.sum_apply]
lemma character_coind [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ:Representation k H V) (inj:Function.Injective φ):
  (coind φ ρ).character=induceCharacter φ ρ.character:=by
 let:=Fintype.ofFinite (G ⧸ φ.range)
 funext g
 rw [induceCharacter_apply,character_coind_transversal _ _ inj (IsTransversal.standard φ)]
 simp
lemma induceCharacter_mul (inj:Function.Injective φ)
  (f:H → k) (h:G → k) (hc : ∀ x y,h (y⁻¹*x*y)=h x):
  induceCharacter φ ((h∘φ)*f)=h*induceCharacter φ f:=by
 let:=Fintype.ofFinite (G ⧸ φ.range)
 funext g
 rw [Pi.mul_apply,induceCharacter_apply,induceCharacter_apply,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 by_cases hx:i.out⁻¹*g*i.out∈φ.range
 · obtain ⟨x,hx⟩:=hx
   rw [← hx,extendHere_apply _ inj,extendHere_apply _ inj,Pi.mul_apply,
    Function.comp_apply,hx,hc]
 · simp [extendHere_of_notMem _ _ hx]
lemma induceCharacter_one_normal [φ.range.Normal] (g:G) [Decidable (g∈φ.range)]:
  induceCharacter φ (1:H → k) g=if g∈φ.range then (φ.range.index:k) else 0:=by
 let:=Fintype.ofFinite (G ⧸ φ.range)
 rw [induceCharacter_apply]
 have hm (x:G):x⁻¹*g*x∈φ.range ↔ g∈φ.range:=by
  have n:φ.range.Normal:=inferInstance
  constructor
  · intro h
    simpa [mul_assoc] using n.conj_mem _ h x
  · intro h
    simpa using n.conj_mem g h x⁻¹
 split
 · rename_i hg
   simp [extendHere,hm,hg,Subgroup.index,Nat.card_eq_fintype_card]
 · rename_i hg
   simp [extendHere,hm,hg]
lemma sum_mul_induceCharacter [Fintype G] [Fintype H] (inj:Function.Injective φ)
  (f:H → k) (h:G → k) (hc : ∀ x y,h (y⁻¹*x*y)=h x):
  ∑ g,h g*induceCharacter φ f g=φ.range.index * ∑ x,h (φ x)*f x:=by
 let:=Fintype.ofFinite (G ⧸ φ.range)
 change ∑ g,(h*induceCharacter φ f) g=_
 rw [← induceCharacter_mul _ inj f h hc]
 simp_rw [induceCharacter_apply]
 rw [Finset.sum_comm]
 refine (Finset.sum_congr rfl (g:=fun _ => ∑ x,h (φ x)*f x) (fun i _ => ?_)).trans ?_
 · have he : ∀ g,i.out⁻¹*g*i.out=MulAut.conj i.out⁻¹ g:=by simp
   simp_rw [he]
   refine (Equiv.sum_comp (MulAut.conj i.out⁻¹).toEquiv
    (fun g => extendHere φ g ((h∘φ)*f))).trans ?_
   symm
   refine Fintype.sum_of_injective φ inj _ _ ?_ ?_
   · exact fun x hx => extendHere_of_notMem _ _ hx
   · intro x
     rw [extendHere_apply _ inj]; rfl
 · simp [Subgroup.index,Nat.card_eq_fintype_card]
end Representation
end CurveBSD
end
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open Module Representation Representation
open scoped RepNotation
namespace BSD.Common.Brauer
variable {G:Type} [Group G] [Finite G]
section Irreducible
variable (U:FiniteRep ℂ G)
lemma irreducible_coind [U.ρ.IsIrreducible] (H:Subgroup G)
  (P:Subrepresentation (U.ρ.pull H.subtype))
  (hp:P.toSubmodule≠⊥)
  (hle:H.index*finrank ℂ P.toSubmodule≤U.dim):
  Nonempty ((Representation.Equiv U.ρ (coind H.subtype P.toRepresentation))):=by
 obtain ⟨Q,hQ⟩:=exists_complement P
 let e:=P.split Q hQ
 let p:=(IntertwiningMap.fst ℂ _ _).comp e.symm.toIntertwiningMap
 have pn:p≠0:=by
  intro he
  apply hp
  apply le_bot_iff.mp
  intro x hx
  have h:=DFunLike.congr_fun he (e (⟨x,hx⟩,0))
  change (e.symm (e _)).1=0 at h
  rw [e.symm_apply_apply] at h
  exact congrArg Subtype.val h
 let f:=(coindReciprocity H.subtype P.toRepresentation U.ρ).symm p
 have hf:=(IsIrreducible.injective_or_eq_zero f).resolve_right
  ((LinearEquiv.map_ne_zero_iff _).mpr pn)
 refine ⟨f.ofBijective ⟨hf, ?_⟩⟩
 change Function.Surjective f.toLinearMap
 rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
 · exact hf
 · refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) ?_
   rw [finrank_coindV _ _ H.subtype_injective,Subgroup.range_subtype]
   exact hle
def Primitive:Prop:=
 ∀ (H:Subgroup G) (V:FiniteRep ℂ H),
  Nonempty ((Representation.Equiv U.ρ (coind H.subtype V.ρ))) → H=⊤
omit [Finite G] in
lemma irred_nontrivial [U.ρ.IsIrreducible]:Nontrivial U:=by
 by_contra! h
 apply bot_ne_top (α:=Subrepresentation U.ρ)
 exact Subrepresentation.toSubmodule_injective (Subsingleton.elim ..)
lemma scalar [U.ρ.IsIrreducible] (hprim:Primitive U) (T:End ℂ U)
  (h : ∀ (g:G) (z:ℂ), ∃ w:ℂ, ∀ v∈T.eigenspace z,U.ρ g v∈T.eigenspace w):
  ∃ z:ℂ, ∀ v,T v=z•v:=by
 classical
 have:Nontrivial U:=irred_nontrivial U
 obtain ⟨z,hz⟩:=T.exists_eigenvalue
 let P:=T.eigenspace z
 have hp:P≠⊥:=hz
 obtain ⟨x,hx,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hp
 have hi (g:G) (x:U):U.ρ g⁻¹ (U.ρ g x)=x:=by rw [← End.mul_apply, ← map_mul]; simp
 let H:Subgroup G:=
  { carrier:={g | ∀ v,U.ρ g v∈P ↔ v∈P}
    one_mem':=by simp
    mul_mem':=fun {g g'} hg hg' v ↦ by rw [map_mul,End.mul_apply,hg,hg']
    inv_mem':=fun {g} hg v ↦ by rw [← hg, ← End.mul_apply, ← map_mul]; simp }
 let S:Subrepresentation (U.ρ.pull H.subtype):=
  ⟨P,fun g _ ↦ (g.2 _).mpr⟩
 have aux (g:G) : ∃ w:ℂ, ∀ v,U.ρ g v∈T.eigenspace w ↔ v∈P:=by
  obtain ⟨w,hw⟩:=h g z
  obtain ⟨t,ht⟩:=h g⁻¹ w
  have hx':=End.mem_eigenspace_iff.mp (ht _ (hw x hx))
  rw [hi,End.mem_eigenspace_iff.mp hx] at hx'
  obtain rfl:z=t:=smul_left_injective ℂ hne hx'
  exact ⟨w,fun v ↦ ⟨fun hv ↦ hi g v ▸ ht _ hv,hw v⟩⟩
 choose w hw using aux
 let f (a:G ⧸ H):=w a.out
 have hf:Function.Injective f:=by
  intro a b he
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  apply QuotientGroup.eq.mpr
  change w a.out=w b.out at he
  intro v
  rw [← hw a.out, ← End.mul_apply, ← map_mul,mul_inv_cancel_left,he,hw]
 let:=Fintype.ofFinite (G ⧸ H)
 have hle:H.index*finrank ℂ P≤U.dim:=
  calc
   _ = ∑ _:G ⧸ H,finrank ℂ P:=by simp [Subgroup.index,Nat.card_eq_fintype_card]
   _ ≤ ∑ a,finrank ℂ (T.eigenspace (f a)):=by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    let F:P →ₗ[ℂ] T.eigenspace (f a):=(U.ρ a.out).restrict (fun v ↦ (hw _ v).mpr)
    exact LinearMap.finrank_le_finrank_of_injective (f:=F) fun _ _ hxy ↦
     Subtype.ext (Function.LeftInverse.injective (hi _) (congrArg Subtype.val hxy))
   _≤_:=by
    rw [← finrank_directSum]
    exact LinearMap.finrank_le_finrank_of_injective
     (T.eigenspaces_iSupIndep.comp hf).dfinsupp_lsum_injective
 have hH:=hprim H (FiniteRep.of S.toRepresentation) (irreducible_coind U H S hp hle)
 let Q:Subrepresentation U.ρ:=
  ⟨P,fun g _ ↦ ((show g∈H by simp [hH]) _).mpr⟩
 have he:P=⊤:=by
  rcases eq_bot_or_eq_top Q with a|a
  · exact (hp (congrArg Subrepresentation.toSubmodule a)).elim
  · exact congrArg Subrepresentation.toSubmodule a
 exact ⟨z,fun v ↦ End.mem_eigenspace_iff.mp (show v∈P by simp [he])⟩
def scalars:Subgroup G where
 carrier:={g | ∃ z:ℂ, ∀ v,U.ρ g v=z•v}
 one_mem':=⟨1,by simp⟩
 mul_mem':=by
  rintro a b ⟨z,hz⟩ ⟨w,hw⟩
  exact ⟨z*w,fun v ↦ by rw [map_mul,End.mul_apply,hz,hw,mul_smul]⟩
 inv_mem':=by
  rintro a ⟨z,hz⟩
  refine ⟨z⁻¹,fun v ↦ ?_⟩
  have h:v=z•U.ρ a⁻¹ v:=by rw [← hz, ← End.mul_apply, ← map_mul]; simp
  by_cases he:z=0
  · rw [he,zero_smul] at h; simp [h]
  · exact (inv_smul_smul₀ he _).symm.trans (congrArg _ h.symm)
instance:(scalars U).Normal where
 conj_mem:=by
  rintro a ⟨z,hz⟩ b
  refine ⟨z,fun v ↦ ?_⟩
  rw [map_mul,map_mul,End.mul_apply,End.mul_apply,hz,map_smul,
   ← End.mul_apply, ← map_mul]; simp
variable [U.ρ.IsIrreducible]
lemma scalar_of_conjugates (hprim:Primitive U) (x:G)
  (h : ∀ g:G, ∃ n:ℕ,g⁻¹*x*g*(x^n)⁻¹∈scalars U):
  x∈scalars U:=by
 apply scalar U hprim
 intro g z
 obtain ⟨n,c,hc⟩:=h g
 refine ⟨c*z^n, ?_⟩
 intro v hv
 rw [End.mem_eigenspace_iff] at hv ⊢
 have hp (m:ℕ):U.ρ (x^m) v=z^m•v:=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',map_mul,End.mul_apply,ih,map_smul,hv, ← mul_smul,pow_succ]
 rw [← End.mul_apply, ← map_mul,
  show x*g=g*((g⁻¹*x*g*(x^n)⁻¹)*x^n) by group,
  map_mul,End.mul_apply,map_mul,End.mul_apply,hc,hp,map_smul,map_smul,mul_smul]
lemma cyclic_scalar (hprim:Primitive U) (x:G) [h:(Subgroup.zpowers x).Normal]:
  Subgroup.zpowers x ≤ scalars U := by
 rw [Subgroup.zpowers_le]
 apply scalar_of_conjugates U hprim
 intro g
 obtain ⟨n,hn⟩:=mem_powers_iff_mem_zpowers.mpr
  (h.conj_mem' x (Subgroup.mem_zpowers x) g)
 exact ⟨n,by simp [show x^n=_ from hn]⟩
lemma center_scalar (hprim:Primitive U) (y:Subgroup.center (G ⧸ scalars U)):y=1:=by
 obtain ⟨x,hx⟩:=QuotientGroup.mk'_surjective (scalars U) y
 apply Subtype.ext
 rw [← hx]
 apply (QuotientGroup.eq_one_iff _).mpr
 apply scalar_of_conjugates U hprim
 intro g
 refine ⟨1,(QuotientGroup.eq_one_iff _).mp ?_⟩
 simp only [pow_one]
 change QuotientGroup.mk' (scalars U) (_*x⁻¹)=1
 rw [map_mul,map_mul,map_mul,map_inv,map_inv,hx,(Subgroup.mem_center_iff.mp y.2)]
 group
lemma dim_hyperelementary (hprim:Primitive U) {p:ℕ} [Fact p.Prime]
  (x:G) [h:(Subgroup.zpowers x).Normal]
  (hp:IsPGroup p (G ⧸ Subgroup.zpowers x)):
  U.dim=1:=by
 have hc:=cyclic_scalar U hprim x
 have hq:IsPGroup p (G ⧸ scalars U):=
  hp.of_surjective (QuotientGroup.map _ _ (MonoidHom.id G) hc)
   (fun y ↦ by obtain ⟨g,rfl⟩:=QuotientGroup.mk'_surjective _ y; exact ⟨g,rfl⟩)
 have:Subsingleton (G ⧸ scalars U):=by
  by_contra! hn
  have:=hq.center_nontrivial
  obtain ⟨y,hy⟩:=exists_ne (1:Subgroup.center (G ⧸ scalars U))
  exact hy (center_scalar U hprim y)
 have hs (g:G):g∈scalars U:=
  (QuotientGroup.eq_one_iff _).mp (Subsingleton.elim ..)
 have:=irred_nontrivial U
 obtain ⟨v,hv⟩:=exists_ne (0:U)
 let P:Subrepresentation U.ρ:=⟨ℂ ∙ v,fun g y hy ↦ by
  obtain ⟨_,hw⟩:=hs g
  rw [hw]
  exact Submodule.smul_mem _ _ hy⟩
 have hp:ℂ ∙ v=⊤:=by
  rcases eq_bot_or_eq_top P with a|a
  · exact (hv (Submodule.span_singleton_eq_bot.mp (congrArg Subrepresentation.toSubmodule a))).elim
  · exact congrArg Subrepresentation.toSubmodule a
 rw [FiniteRep.dim, ← finrank_top, ← hp]
 exact finrank_span_singleton hv
end Irreducible
section Perm
open Subgroup
variable (p:ℕ) [hp:Fact p.Prime]
omit hp in
private lemma normalizer_count (x:G) (hx:p.Coprime (orderOf x))
  (H:Subgroup G) (hxH:x∈H)
  (hpow : ∀ y∈H, ∃ k:ℕ,y^(p^k)∈zpowers x):
  permCount H x*Nat.card H=Nat.card (normalizer (zpowers x:Set G)):=by
 classical
 let:=Fintype.ofFinite G
 have he (g:G):
   g⁻¹*x*g∈H ↔ g∈normalizer (zpowers x:Set G):=by
  let φ:=MulAut.conj g⁻¹
  rw [show g⁻¹*x*g=φ x by simp [φ], ← (normalizer _).inv_mem_iff,
   mem_normalizer_iff_map_conj_eq]
  constructor
  · intro h
    apply eq_of_le_of_card_ge
    · rw [map_le_iff_le_comap,zpowers_le]
      obtain ⟨k,hk⟩:=hpow _ h
      apply (zpowers_le.mpr hk)
      change φ x∈_
      rw [mem_zpowers_pow_iff,φ.orderOf_eq]
      exact hx.pow_left k
    · exact (card_map_of_injective φ.injective).ge
  · intro h
    exact (zpowers_le.mpr hxH) (h.le ⟨x,mem_zpowers _,rfl⟩)
 rw [card_mul_permCount]
 simp [he,Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma sylow_preimage (D:Subgroup G) [D.Normal]:
  ∃ H:Subgroup G,D≤H ∧ ¬ p∣H.index ∧ ∀ y∈H, ∃ k:ℕ,y^(p^k)∈D:=by
 obtain ⟨P⟩:=(inferInstance:Nonempty (Sylow p (G ⧸ D)))
 let P':Subgroup (G ⧸ D):=P
 let φ:=QuotientGroup.mk' D
 refine ⟨P'.comap φ, ?_, ?_, ?_⟩
 · intro x hx
   have h:φ x=1:=(QuotientGroup.eq_one_iff _).mpr hx
   change φ x∈P'
   simp [h]
 · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
   exact P.not_dvd_index
 · intro y hy
   obtain ⟨k,hk⟩:=P.isPGroup ⟨φ y,hy⟩
   refine ⟨k,(QuotientGroup.eq_one_iff _).mp ?_⟩
   change φ _=_
   rw [map_pow]
   exact congrArg Subtype.val hk
variable (U:FiniteRep ℂ G) [U.ρ.IsIrreducible]
lemma perm_regular (hprim:Primitive U) (hd:U.dim≠1)
  (x:G) (hx:p.Coprime (orderOf x)):
  ∃ H:Subgroup G,H≠⊤ ∧ ¬ p∣permCount H x:=by
 let D:=zpowers x
 let N:=normalizer (D:Set G)
 obtain ⟨R,hR,hpR,hk⟩:=sylow_preimage p (D.subgroupOf N)
 let H:=R.map N.subtype
 have hxH:x∈H:=
  ⟨⟨x,le_normalizer (mem_zpowers _)⟩,hR (mem_zpowers _),rfl⟩
 have hpow : ∀ y∈H, ∃ k:ℕ,y^(p^k)∈D:=by
  rintro _ ⟨y,hy,rfl⟩
  exact hk y hy
 refine ⟨H, ?_, ?_⟩
 · intro ht
   have hn:D.Normal:=by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← ht]
    rintro _ ⟨y,_,rfl⟩
    exact y.2
   refine hd (dim_hyperelementary U hprim (p:=p) x ?_)
   intro y
   obtain ⟨y,rfl⟩:=QuotientGroup.mk'_surjective D y
   obtain ⟨k,hk⟩:=hpow y (by simp [ht])
   exact ⟨k,(map_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).mpr hk)⟩
 · have he:permCount H x=R.index:=by
    apply mul_right_cancel₀ (Nat.card_pos (α:=H)).ne'
    rw [normalizer_count p x hx H hxH hpow]
    rw [show Nat.card H=Nat.card R from card_map_of_injective N.subtype_injective,
     index_mul_card]
   rwa [he]
lemma exists_perm (hprim:Primitive U) (hd:U.dim≠1) (x:G):
  ∃ H:Subgroup G,H≠⊤ ∧ ¬ p∣permCount H x:=by
 induction hx:orderOf x using Nat.strong_induction_on generalizing x with
 | ind n ih =>
   subst n
   by_cases h:p∣orderOf x
   · obtain ⟨H,hH,hn⟩:=ih (orderOf (x^p))
      (by rw [orderOf_pow_of_dvd hp.out.ne_zero h]; exact Nat.div_lt_self (orderOf_pos _) hp.out.one_lt)
      (x^p) rfl
     refine ⟨H,hH, ?_⟩
     have he:(permCount H (x^p):ZMod p)=permCount H x:=by
      let ρ:=perm (ZMod p) H
      rw [← character_perm, ← character_perm,character,character,map_pow]
      generalize ρ x=T
      let b:=Module.finBasis (ZMod p) (MonoidAlgebra (ZMod p) (G ⧸ H))
      rw [LinearMap.trace_eq_matrix_trace _ b,LinearMap.trace_eq_matrix_trace _ b,
       ← LinearMap.toMatrix_pow,ZMod.trace_pow_card,ZMod.pow_card]
     rwa [← ZMod.natCast_eq_zero_iff, ← he,ZMod.natCast_eq_zero_iff]
   · exact perm_regular p U hprim hd x (hp.out.coprime_iff_not_dvd.mpr h)
end Perm
private lemma vanish_primitive {A:Type} [AddCommGroup A] (D:(G → ℂ) →+ A)
  (vanish : ∀ (H:Subgroup G),H≠⊤ → ∀ (V:FiniteRep ℂ H),
   D (induceCharacter H.subtype V.character)=0)
  (U:FiniteRep ℂ G) [U.ρ.IsIrreducible] (hprim:Primitive U) (hd:U.dim≠1):
  D U.character=0:=by
 by_contra hne
 obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd (show addOrderOf (D U.character)≠1 from
  fun e ↦ hne (by simpa only [e,one_smul] using addOrderOf_nsmul_eq_zero (D U.character)))
 have:Fact p.Prime:=⟨hp⟩
 choose H hH hn using exists_perm p U hprim hd
 let c g:=permCount (H g) g
 let π g:=FiniteRep.of (perm ℂ (H g))
 have mul (V:FiniteRep ℂ G) (g:G):
   D (V.character*(π g).character)=0:=by
  change D (_*(perm ℂ _).character)=0
  rw [char_iso (permCoind _ _),character_coind _ _ (H g).subtype_injective,
   ← induceCharacter_mul _ (H g).subtype_injective]
  · let W:=FiniteRep.of (Representation.trivial ℂ (H g) ℂ)
    have h:V.character∘(H g).subtype*W.character =
      ((V.pull (H g).subtype).tprod W).character:=(char_tensor (V.pull (H g).subtype).ρ W.ρ).symm
    exact h.symm ▸ vanish _ (hH g) ((V.pull (H g).subtype).tprod W)
  · intro x y
    simpa using V.ρ.char_conj x y⁻¹
 let a g:=(c g:G → ℂ)-(π g).character
 classical
 have key (s:Finset G) (V:FiniteRep ℂ G):
   D (V.character * ∏ g∈s,a g)=(∏ g∈s,c g)•D V.character:=by
  induction s using Finset.induction_on generalizing V with
  | empty => simp
  | @insert g s hg ih =>
    let W:=V.tprod (π g)
    have h:V.character*a g=c g•V.character-W.character:=by
     rw [show W.character=_ from char_tensor _ _]
     unfold a
     rw [mul_sub,nsmul_eq_mul,mul_comm V.character (c g)]
    have hw:D W.character=0:=by
     rw [show W.character=_ from char_tensor _ _]
     exact mul V g
    rw [Finset.prod_insert hg,Finset.prod_insert hg, ← mul_assoc,h,
     sub_mul,smul_mul_assoc,map_sub,map_nsmul,ih,ih,hw,smul_zero,sub_zero,mul_smul]
 let:=Fintype.ofFinite G
 have hzero : ∏ g,a g=0:=by
  funext g
  rw [Finset.prod_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
  exact sub_eq_zero.mpr ((character_perm ℂ _ g).symm)
 have hk:=(key Finset.univ U).symm
 rw [hzero,mul_zero,map_zero] at hk
 have hdvd:=hpd.trans (addOrderOf_dvd_of_nsmul_eq_zero hk)
 obtain ⟨g,_,hg⟩:=(hp.prime.dvd_finsetProd_iff _).mp hdvd
 exact hn g hg
lemma induction {A:Type} [AddCommGroup A] (D:(G → ℂ) →+ A)
  (monomial : ∀ (J:Type) [Group J] [Finite J] (ψ:J →* G),
   Function.Injective ψ → ∀ (U:FiniteRep ℂ J),U.dim=1 →
    D (coind ψ U.ρ).character=0)
  (U:FiniteRep ℂ G):D U.character=0:=by
 induction he:Nat.card G using Nat.strong_induction_on generalizing G with
 | ind n ih =>
   subst n
   have vanish (H:Subgroup G) (h:H≠⊤) (V:FiniteRep ℂ H):
     D (induceCharacter H.subtype V.character)=0:=by
    have hlt:Nat.card H<Nat.card G:=by
     conv_rhs => rw [← Subgroup.card_top]
     exact lt_of_not_ge fun e ↦ h (Subgroup.eq_of_le_of_card_ge le_top e)
    refine ih _ hlt (D.comp (induceCharacter H.subtype).toAddMonoidHom) ?_ V rfl
    intro J _ _ ψ hψ W hd
    change D (induceCharacter H.subtype _)=0
    rw [← character_coind _ _ H.subtype_injective,char_iso (coindTrans ψ H.subtype W.ρ)]
    exact monomial J _ (H.subtype_injective.comp hψ) W hd
   induction U using FiniteRep.induction with
   | zero U h =>
     rw [show U.character=0 from character_subsingleton _,map_zero]
   | prod U V W e h₁ h₂ =>
     rw [show W.character=_ from (char_iso e).symm,character_prod,map_add,h₁,h₂,add_zero]
   | irr U h =>
     by_cases hd:U.dim=1
     · rw [show U.character=_ from (char_iso (coindId _)).symm]
       exact monomial G _ Function.injective_id U hd
     by_cases hp:Primitive U
     · exact vanish_primitive D vanish U hp hd
     unfold Primitive at hp
     push Not at hp
     obtain ⟨H,V,⟨e⟩,hH⟩:=hp
     rw [show U.character=_ from char_iso e,character_coind _ _ H.subtype_injective]
     exact vanish H hH V
lemma mem (T:AddSubgroup (G → ℂ))
  (monomial : ∀ (J:Type) [Group J] [Finite J] (ψ:J →* G),
   Function.Injective ψ → ∀ (U:FiniteRep ℂ J),U.dim=1 →
    (coind ψ U.ρ).character∈T)
  (U:FiniteRep ℂ G):U.character∈T:=by
 exact (QuotientAddGroup.eq_zero_iff _).mp (induction (QuotientAddGroup.mk' T)
  (fun J _ _ ψ h V hd ↦ (QuotientAddGroup.eq_zero_iff _).mpr (monomial J ψ h V hd)) U)
end BSD.Common.Brauer
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Polynomial Filter Topology
namespace BSD.Common
universe u
structure DegreeLaw (R:Type u) [Ring R] (K:Type) [Field K] (n:ℕ) where
 deg:R → K
 poly:R → K[X]
 monic (x):(poly x).Monic
 natDegree (x):(poly x).natDegree=n
 eval (x) (t:ℤ):(poly x).eval (t:K)=deg ((t:R)-x)
 cast (t:ℤ):deg (t:R)=(t:K)^n
 mul (x) : ∀ᶠ t:ℤ in cofinite, ∀ y,deg (y*((t:R)-x))=deg y*deg ((t:R)-x)
namespace DegreeLaw
variable {R:Type u} [Ring R] {K:Type} [Field K] {n:ℕ}
def map (d:DegreeLaw R K n) {L:Type} [Field L] (i:K →+* L):DegreeLaw R L n where
 deg x:=i (d.deg x)
 poly x:=(d.poly x).map i
 monic x:=(d.monic x).map _
 natDegree x:=((d.monic x).natDegree_map _).trans (d.natDegree x)
 eval x t:=by rw [← map_intCast i,eval_map_apply,d.eval]
 cast t:=by rw [d.cast,map_pow,map_intCast]
 mul x:=by
  filter_upwards [d.mul x] with t ht y
  rw [ht,map_mul]
def det {V:Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
  (ρ:R →+* Module.End K V) (h:Module.finrank K V=n):DegreeLaw R K n where
 deg x:=LinearMap.det (ρ x)
 poly x:=(ρ x).charpoly
 monic _:=LinearMap.charpoly_monic _
 natDegree _:=(LinearMap.charpoly_natDegree _).trans h
 eval x t:=by rw [LinearMap.eval_charpoly,map_intCast,map_sub ρ,map_intCast ρ]
 cast t:=by
  rw [map_intCast, ← map_intCast (algebraMap K (Module.End K V)),
    Algebra.algebraMap_eq_smul_one,LinearMap.det_smul,map_one,mul_one,h]
 mul x:=Eventually.of_forall fun _ _ => by rw [map_mul,map_mul]
private lemma tends {h:ℤ[X]} (hh:h.natDegree≠0):
  Tendsto (fun t:ℤ => -h.eval t) cofinite cofinite:=by
 refine neg_injective.tendsto_cofinite.comp ?_
 apply Tendsto.cofinite_of_finite_preimage_singleton
 intro b
 by_contra g
 have:h=C b:=
  eq_of_infinite_eval_eq _ _ ((Set.infinite_coe_iff.mp (not_finite_iff_infinite.mp g)).mono
   (by intro t ht; simpa using ht))
 simp [this] at hh
private lemma factor {h:ℤ[X]} (hh:h.natDegree≠0) (t:ℤ):
  ∃ q:ℤ[X],q.natDegree<h.natDegree ∧
   C (-h.eval t)+h=q*(C t-X):=by
 have ne:C (h.eval t)-h≠0:=fun he =>
  hh (by rw [← sub_eq_zero.mp he,natDegree_C])
 obtain ⟨q,hq⟩:X-C t∣C (h.eval t)-h:=dvd_iff_isRoot.mpr (by simp)
 refine ⟨q,?_,by rw [map_neg,neg_add_eq_sub, ← neg_sub,hq]; ring⟩
 have g:=(natDegree_sub_le (C (h.eval t)) h)
 rw [hq,natDegree_mul' (by rwa [← leadingCoeff_mul,leadingCoeff_ne_zero,← hq]),natDegree_X_sub_C,natDegree_C] at g
 omega
lemma deg_aeval [CharZero K] (d:DegreeLaw R K n) (x:R)
  (hs:(d.poly x).Splits) (h:ℤ[X]):
  d.deg (aeval x h)=((d.poly x).roots.map (fun a => aeval a h)).prod:=by
 induction k:h.natDegree using Nat.strong_induction_on generalizing h with
 | ind k' ih =>
   by_cases low:h.natDegree=0
   · rw [eq_C_of_natDegree_eq_zero low]
     simp [d.cast,← hs.natDegree_eq_card_roots,d.natDegree]
   let Q:=((d.poly x).roots.map (fun a => X+C (aeval a h))).prod
   have E (u:K):Q.eval u =
     ((d.poly x).roots.map (fun a => u+aeval a h)).prod:=by
    simp [Q,eval_multiset_prod]
   suffices hp:d.poly (-(aeval x h))=Q by
    simpa [hp,E] using (d.eval (-(aeval x h)) 0).symm
   apply eq_of_infinite_eval_eq
   rw [Set.infinite_iff_frequently_cofinite]
   refine Frequently.filter_mono ?_
    (Int.cast_injective.tendsto_cofinite.comp (tends low))
   apply Eventually.frequently
   rw [eventually_map]
   filter_upwards [d.mul x] with t ht
   obtain ⟨q,lt,hq⟩:=factor low t
   let s := -h.eval t
   change Polynomial.eval (s:K) _=Q.eval (s:K)
   have lhs:=congrArg (aeval x) hq
   have rhs (a:K):=congrArg (aeval a) hq
   simp only [map_add,map_mul,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom] at lhs rhs
   rw [d.eval,sub_neg_eq_add,lhs,ht,ih _ (lt.trans_eq k) _ rfl, ← d.eval,
    hs.eval_eq_prod_roots,(d.monic x).leadingCoeff,one_mul,E, ← Multiset.prod_map_mul]
   simp_rw [s,rhs]
section Comparison
variable {L:Type} [NormedField L]
private def weight (s:Multiset L) (f:L → L):ℝ := ‖(s.map f).prod‖
private lemma weight_cont (s:Multiset L):Continuous (weight s):=by
 induction s using Multiset.induction with
 | empty => unfold weight; simp; exact continuous_const
 | cons a s ih =>
   have:weight (a ::ₘ s)=fun f => ‖f a‖ * weight s f:=by ext; simp [weight]
   rw [this]
   exact (continuous_apply _).norm.mul ih
private lemma weight_add (s t:Multiset L) (f:L → L):
  weight (s+t) f=weight s f*weight t f:=by simp [weight]
private lemma weight_scale (s:Multiset L) (f:L → L) (x:L):
  weight s (fun a => x*f a) = ‖x‖ ^ s.card*weight s f:=by
 rw [weight,Multiset.prod_map_mul]
 simp [weight]
variable [CharZero L]
private lemma weight_pos (s:Multiset L) (f:L → L):
  ∀ᶠ t:ℤ in cofinite,0<weight s (fun a => t+f a):=by
 induction s using Multiset.induction with
 | empty => simp [weight]
 | cons a s ih =>
   filter_upwards [ih,Int.cast_injective.tendsto_cofinite.eventually
    (eventually_cofinite_ne (-f a))] with t ht he
   have:(t:L)+f a≠0:=mt eq_neg_of_add_eq_zero_left he
   simpa [weight] using mul_pos (norm_pos_iff.mpr this) ht
variable {p:ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
omit [CharZero L] in
private lemma weight_of_shift {s t:Multiset L} {f:L → L}
  (h : ∀ᶠ m:ℤ in cofinite,
   weight s (fun a => m+f a)≤weight t (fun a => m+f a))
  (q:ℕ) (hq:1<q) (hn : ‖(q:L)‖ < 1):
  weight s f≤weight t f:=by
 let g (n:ℕ) (a:L):=(((q:ℤ)^n:ℤ):L)+f a
 have hg:Tendsto g atTop (𝓝 f):=by
  apply tendsto_pi_nhds.mpr
  intro a
  simpa [g] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).add_const (f a)
 have pow:Tendsto (fun n:ℕ => (q:ℤ)^n) atTop cofinite:=
  (pow_right_strictMono₀ (by exact_mod_cast hq:(1:ℤ)<q)).injective.tendsto_cofinite.mono_left
   atTop_le_cofinite
 exact le_of_tendsto_of_tendsto (((weight_cont s).tendsto f).comp hg)
  (((weight_cont t).tendsto f).comp hg) (pow.eventually h)
private lemma weight_extend {s t:Multiset L} (hc:s.card=t.card)
  (h : ∀ u:ℤ[X],weight s (fun a => aeval a u)≤weight t (fun a => aeval a u))
  (v:Polynomial ℚ_[p]):
  weight s (fun a => aeval a v)≤weight t (fun a => aeval a v):=by
 let S:Set (L → L):={f | ∃ (m:ℤ) (_:m≠0) (u:ℤ[X]), ∀ a,(m:L)*f a=aeval a u}
 have hs:S⊆{f | weight s f≤weight t f}:=by
  rintro f ⟨m,hm,u,hu⟩
  specialize h u
  simp_rw [← hu] at h
  rw [weight_scale,weight_scale,hc] at h
  exact (le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr (by exact_mod_cast hm)) _))
 refine closure_minimal hs (isClosed_le (weight_cont s) (weight_cont t)) ?_
 induction v using Polynomial.induction_on' with
 | add u v hu hv =>
   simp only [map_add]
   refine map_mem_closure₂ (f:=(·+·)) continuous_add hu hv ?_
   rintro f ⟨m,hm,i,hi⟩ g ⟨n,hn,j,hj⟩
   refine ⟨m*n,mul_ne_zero hm hn,C n*i+C m*j,fun a => ?_⟩
   simp only [Int.cast_mul,Pi.add_apply,map_add,map_mul,aeval_C,← hi,← hj,
    algebraMap_int_eq,Int.coe_castRingHom]
   ring
 | monomial n x =>
   simp only [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
   induction x using (Padic.denseRange_ratCast p).induction_on with
   | hp =>
     exact isClosed_closure.preimage (continuous_pi fun a =>
      (continuous_algebraMap ℚ_[p] L).mul continuous_const)
   | ih r =>
     apply subset_closure
     refine ⟨r.den,by exact_mod_cast r.den_ne_zero,C r.num*X^n,fun a => ?_⟩
     have he:=congrArg (fun x:ℚ => (x:L)) r.den_mul_eq_num
     push_cast at he
     simp [← mul_assoc,he]
private lemma aroots_eq (P Q:Polynomial ℚ_[p]) (hp:P≠0) (hq:Q≠0)
  (hc:(P.aroots L).card=(Q.aroots L).card)
  (h : ∀ u:ℤ[X], ∀ᶠ m:ℤ in cofinite,
   weight (P.aroots L) (fun a => m+aeval a u) ≤
    weight (Q.aroots L) (fun a => m+aeval a u)):
  P.aroots L=Q.aroots L:=by
 let:GCDMonoid (Polynomial ℚ_[p]):=UniqueFactorizationMonoid.toGCDMonoid _
 let G:=gcd P Q
 have nz:G≠0:=ne_zero_of_dvd_ne_zero hp (gcd_dvd_left ..)
 let A:=P/G
 let B:=Q/G
 have pa:P=G*A:=(EuclideanDomain.mul_div_cancel' nz (gcd_dvd_left ..)).symm
 have qb:Q=G*B:=(EuclideanDomain.mul_div_cancel' nz (gcd_dvd_right ..)).symm
 obtain ⟨i,j,eq⟩:IsCoprime A B:=isCoprime_div_gcd_div_gcd hq
 rw [pa] at hp
 rw [qb] at hq
 rw [pa,qb,aroots_mul hp,aroots_mul hq] at hc h ⊢
 simp only [Multiset.card_add,Nat.add_left_cancel_iff] at hc
 have res:weight (A.aroots L) (fun a => aeval a B) ≤
   weight (B.aroots L) (fun a => aeval a B):=by
  apply weight_extend hc
  intro u
  have hn : ‖(p:L)‖ < 1:=by
   rw [← map_natCast (algebraMap ℚ_[p] L),norm_algebraMap']
   exact Padic.norm_p_lt_one
  refine weight_of_shift ?_ p (Fact.out (p:=p.Prime)).one_lt hn
  filter_upwards [h u,weight_pos (G.aroots L) (fun a => aeval a u)] with m hm pos
  rw [weight_add,weight_add] at hm
  exact le_of_mul_le_mul_left hm pos
 suffices hb:B.aroots L=0 by
  simpa [hb] using hc
 by_contra hb
 obtain ⟨b,hb⟩:=Multiset.exists_mem_of_ne_zero hb
 unfold weight at res
 rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨b,hb,(mem_aroots.mp hb).2⟩),
   norm_zero,norm_le_zero_iff,Multiset.prod_eq_zero_iff] at res
 obtain ⟨a,ha,he⟩:=Multiset.mem_map.mp res
 have:=congrArg (aeval a) eq
 simp [(mem_aroots.mp ha).2,he] at this
variable (L) [IsAlgClosed L]
include L in
private lemma poly_eq_aux (d e:DegreeLaw R ℚ_[p] n)
  (h : ∀ y, ∀ᶠ m:ℤ in cofinite, ‖d.deg ((m:R)-y)‖ ≤ ‖e.deg ((m:R)-y)‖)
  (x:R):d.poly x=e.poly x:=by
 let i:=algebraMap ℚ_[p] L
 have card (d:DegreeLaw R ℚ_[p] n):((d.poly x).aroots L).card=n:=
  (IsAlgClosed.splits ((d.map i).poly x)).natDegree_eq_card_roots.symm.trans
   ((d.map i).natDegree x)
 have f (d:DegreeLaw R ℚ_[p] n) (u:ℤ[X]) (m:ℤ):
   weight ((d.poly x).aroots L) (fun a => m+aeval a u) =
    ‖d.deg ((m:R)-(-(aeval x u)))‖ := by
  have eq:=(d.map i).deg_aeval x (IsAlgClosed.splits _) (C m+u)
  simp only [map_add,aeval_C,algebraMap_int_eq,Int.coe_castRingHom] at eq
  rw [sub_neg_eq_add, ← norm_algebraMap' L]
  exact congrArg norm eq.symm
 have ar:((d.map i).poly x).roots=((e.map i).poly x).roots:=
  aroots_eq (d.poly x) (e.poly x) (d.monic x).ne_zero (e.monic x).ne_zero
   ((card d).trans (card e).symm) (fun u => by simp only [f]; exact h _)
 apply Polynomial.map_injective i i.injective
 change (d.map i).poly x=(e.map i).poly x
 rw [(IsAlgClosed.splits ((d.map i).poly x)).eq_prod_roots,
  (IsAlgClosed.splits ((e.map i).poly x)).eq_prod_roots,
  ((d.map i).monic x).leadingCoeff,((e.map i).monic x).leadingCoeff,ar]
lemma poly_eq (d e:DegreeLaw R ℚ_[p] n)
  (h : ∀ y, ∀ᶠ m:ℤ in cofinite, ‖d.deg ((m:R)-y)‖ ≤ ‖e.deg ((m:R)-y)‖)
  (x:R):d.poly x=e.poly x:=
 poly_eq_aux (PadicAlgCl p) d e h x
lemma deg_eq (d e:DegreeLaw R ℚ_[p] n)
  (h : ∀ y, ∀ᶠ m:ℤ in cofinite, ‖d.deg ((m:R)-y)‖ ≤ ‖e.deg ((m:R)-y)‖)
  (x:R):d.deg x=e.deg x:=by
 have:=d.eval (-x) 0
 rw [poly_eq d e h,e.eval] at this
 simpa using this.symm
end Comparison
end DegreeLaw
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {K:Type} [CommRing K] {ι:Type} [Finite ι]
variable {R:ι → Type} [∀ i,CommRing (R i)]
variable (f : ∀ i,K →+* R i)
namespace Sch
lemma ptPi_bijective (X:Sch K):
  Function.Bijective (fun (x:X.pt (.pi f)) i =>
   X.map (g:=f i) (Pi.evalRingHom R i) rfl x):=by
 let S i:=CommRingCat.of (R i)
 constructor
 · intro x y h
   apply (X.model.equiv _).injective
   ext1
   apply (cancel_epi (sigmaSpec S)).mp
   refine Sigma.hom_ext _ _ (fun i => ?_)
   rw [ι_sigmaSpec_assoc,ι_sigmaSpec_assoc]
   have hi:=congrArg (X.model.equiv _) (congrFun h i)
   erw [X.model.naturality,X.model.naturality] at hi
   exact congrArg (fun g => g.left) hi
 · intro x
   let u i:=X.model.equiv (f i) (x i)
   let g:=inv (sigmaSpec S) ≫ Sigma.desc (fun i => (u i).left)
   have hg:g ≫ X.scheme.hom=(spOver (.pi f)).hom:=by
    apply (cancel_epi (sigmaSpec S)).mp
    refine Sigma.hom_ext _ _ (fun i => ?_)
    rw [ι_sigmaSpec_assoc S i (spOver _).hom]
    dsimp only [g]
    rw [Category.assoc,IsIso.hom_inv_id_assoc,CategoryTheory.Limits.Sigma.ι_comp_desc_assoc]
    exact (Over.w (u i)).trans (Over.w
     (spOverMap (f := .pi f) (g:=f i) (Pi.evalRingHom R i) rfl)).symm
   refine ⟨(X.model.equiv _).symm (Over.homMk g hg), ?_⟩
   funext i
   apply (X.model.equiv _).injective
   erw [X.model.naturality,Equiv.apply_symm_apply]
   ext1
   exact (ι_sigmaSpec_assoc S i g).symm.trans (by simp [g,u])
abbrev ptPi (X:Sch K):X.pt (.pi f) ≃ (∀ i,X.pt (f i)):=
 Equiv.ofBijective _ (X.ptPi_bijective f)
end Sch
namespace GS
abbrev ptPi (X:GS K):X.pt (.pi f) ≃+ (∀ i,X.pt (f i)) where
 toEquiv:=X.space.ptPi f
 map_add' _ _:=funext fun i => (X.map (Pi.evalRingHom R i) rfl).map_add _ _
end GS
end BSD.Common
end CurveBSD
end
namespace CurveBSD
open Polynomial Module LinearMap
open scoped TensorProduct ComplexConjugate
namespace BSD.Common.Similarity
section Rat
variable {V:Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {B:LinearMap.BilinForm ℚ V} (symm:LinearMap.IsSymm B) (pos : ∀ x,x≠0 → 0<B x x)
variable {T:Module.End ℚ V} {q:ℚ} (hq:q≠0)
variable (h : ∀ x y,B (T x) (T y)=q*B x y)
include pos hq h in
lemma semisimple:T.IsSemisimple:=by
 have inj:Function.Injective T:=by
  apply (injective_iff_map_eq_zero T).mpr
  intro x hx
  by_contra nx
  exact mul_ne_zero hq (pos x nx).ne' (by rw [← h,hx]; simp)
 rw [Module.End.isSemisimple_iff]
 intro W hW
 let f:=W.subtype.dualMap.comp B
 have ortho {x} (hx:x∈f.ker) (w:W):B x w=0:=
  congrArg (fun z:Dual ℚ W => z w) (mem_ker.mp hx)
 have disj:Disjoint W f.ker:=
  Submodule.disjoint_def.mpr fun x hx hy =>
   not_not.mp fun nx => (pos x nx).ne' (ortho hy ⟨x,hx⟩)
 refine ⟨f.ker, ?_,disj,codisjoint_iff.mpr ?_⟩
 · rw [Module.End.mem_invtSubmodule] at *
   let g:Module.End ℚ W:=T.restrict fun _ hx => hW hx
   have surj:Function.Surjective g:=
    surjective_of_injective fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
   intro x hx
   change f (T x)=0
   refine LinearMap.ext fun y => ?_
   obtain ⟨w,rfl⟩:=surj y
   change B (T x) (T w)=0
   rw [h,ortho hx,mul_zero]
 · apply Submodule.eq_top_of_finrank_eq
   refine le_antisymm (Submodule.finrank_le _) ?_
   have hd:=W.finrank_sup_add_finrank_inf_eq f.ker
   rw [disj.eq_bot,finrank_bot,add_zero] at hd
   rw [hd,← f.finrank_range_add_finrank_ker]
   exact Nat.add_le_add_right (f.range.finrank_le.trans_eq Subspace.dual_finrank_eq) _
private def conjTensor:Module.End ℚ (ℂ ⊗[ℚ] V):=
 TensorProduct.map (Complex.conjAe.toLinearMap.restrictScalars ℚ) LinearMap.id
omit [Module.Finite ℚ V] in
private lemma conj_tmul (a:ℂ) (x:V):
  conjTensor (a ⊗ₜ[ℚ] x)=conj a ⊗ₜ[ℚ] x:=
 TensorProduct.map_tmul _ _ _ _
include symm pos in
private lemma positive (x:ℂ ⊗[ℚ] V) (ne:x≠0):
  B.baseChange ℂ x (conjTensor x)≠0:=by
 obtain ⟨b,hb⟩:=LinearMap.BilinForm.exists_orthogonal_basis symm
 let c:=(b.baseChange ℂ).repr x
 have E : ∑ i,c i ⊗ₜ[ℚ] b i=x:=by
  simpa [Basis.baseChange_apply,TensorProduct.smul_tmul'] using
   (b.baseChange ℂ).sum_repr x
 have hn : ∃ i,c i≠0:=by
  by_contra! g
  exact ne (by rw [← E]; simp [g])
 suffices E':B.baseChange ℂ x (conjTensor x) =
   Complex.ofReal (∑ i,B (b i) (b i)*Complex.normSq (c i)) by
  obtain ⟨i,hi⟩:=hn
  have hp (i):0<(B (b i) (b i):ℝ):=Rat.cast_pos.mpr (pos _ (b.ne_zero _))
  rw [E']
  exact_mod_cast (Finset.sum_pos' (fun i _ =>
   mul_nonneg (hp i).le (Complex.normSq_nonneg (c i))) ⟨i,Finset.mem_univ _,
    mul_pos (hp i) (Complex.normSq_pos.mpr hi)⟩).ne'
 rw [← E,map_sum,LinearMap.sum_apply,Complex.ofReal_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [map_sum,map_sum,Finset.sum_eq_single i]
 · rw [conj_tmul,LinearMap.BilinForm.baseChange_tmul]
   simp [Algebra.smul_def,Complex.mul_conj]
 · intro j _ hji
   have:B (b i) (b j)=0:=hb hji.symm
   rw [conj_tmul,LinearMap.BilinForm.baseChange_tmul,this,zero_smul]
 · simp
include symm pos h in
lemma pure (z:ℂ) (hz:aeval z T.charpoly=0):z*conj z=q:=by
 have eigen:Module.End.HasEigenvalue (T.baseChange ℂ) z:=by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,charpoly_baseChange,
   Polynomial.IsRoot,eval_map_algebraMap]
  exact hz
 obtain ⟨x,hx⟩:=eigen.exists_hasEigenvector
 let P:=B.baseChange ℂ
 let S:=T.baseChange ℂ
 have ext (x y:ℂ ⊗[ℚ] V):P (S x) (S y)=q*P x y:=by
  induction x with
  | add _ _ ih ig => simp [ih,ig,mul_add]
  | tmul a x =>
    induction y with
    | add _ _ ih ig => simp [ih,ig,mul_add]
    | tmul b y =>
      unfold P S
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,h]
      simp [Algebra.smul_def,mul_assoc]
 have conjT (x:ℂ ⊗[ℚ] V):S (conjTensor x)=conjTensor (S x):=by
  induction x with
  | add _ _ ih ig => simp [ih,ig]
  | tmul a x => simp [S,conj_tmul]
 have conj_smul (x:ℂ ⊗[ℚ] V):conjTensor (z•x)=conj z•conjTensor x:=by
  induction x with
  | add _ _ ih ig => simp [smul_add,ih,ig]
  | tmul a x => rw [TensorProduct.smul_tmul',conj_tmul,conj_tmul,
    TensorProduct.smul_tmul',smul_eq_mul,map_mul,smul_eq_mul]
 apply mul_right_cancel₀ (positive symm pos x hx.2)
 rw [← ext,conjT,hx.apply_eq_smul,conj_smul]
 simp [mul_assoc]
 exact mul_left_comm ..
end Rat
variable {M:Type*} [AddCommGroup M]
lemma polarize (Q:M → ℕ)
  (hQ : ∀ x y,Q (x+y)+Q (x-y)=2*(Q x+Q y)):
  ∃ B:LinearMap.BilinForm ℤ M,LinearMap.IsSymm B ∧
   (∀ x,B x x=4*Q x)∧(∀ x y,B x y=(Q (x+y):ℤ)-Q (x-y)):=by
 have h0:Q 0=0:=by
  have:=hQ 0 0
  simp at this; omega
 have hn (x):Q (-x)=Q x:=by
  have:=hQ 0 x
  simp [h0] at this; omega
 let b x y:=(Q (x+y):ℤ)-Q (x-y)
 have sym (x y):b x y=b y x:=by
  unfold b
  rw [add_comm,← neg_sub y x,hn]
 have neg (x y):b x (-y) = - b x y:=by simp [b,sub_eq_add_neg]
 have dbl (x y z):b x (y+z)+b x (y-z)=2*b x y:=by
  have f:=hQ (x+y) z
  have g:=hQ (x-y) z
  rw [add_assoc,add_sub_assoc] at f
  rw [show x-y+z=x-(y-z) by abel,show x-y-z=x-(y+z) by abel] at g
  unfold b; omega
 have add (x y z):b x (y+z)=b x y+b x z:=by
  have f:=dbl x y z
  have g:=dbl x z y
  rw [add_comm z y, ← neg_sub y z,neg] at g
  omega
 let f x:M →ₗ[ℤ] ℤ:=(AddMonoidHom.mk' (b x) (add x)).toIntLinearMap
 have hf (x y):f (x+y)=f x+f y:=by
  ext z
  change b (x+y) z=b x z+b y z
  rw [sym _ z,add,sym z x,sym z y]
 refine ⟨(AddMonoidHom.mk' f hf).toIntLinearMap,⟨fun x y => sym x y⟩, ?_,fun _ _ => rfl⟩
 intro x
 change b x x=_
 have:=hQ x x
 simp [b,h0] at *
 omega
private lemma exists_tmul (x:ℚ ⊗[ℤ] M) : ∃ (a:ℚ) (y:M),x=a ⊗ₜ[ℤ] y:=by
 obtain ⟨⟨y,d⟩,h⟩:=IsLocalizedModule.surj (nonZeroDivisors ℤ)
  (TensorProduct.mk ℤ ℚ M 1) x
 have nz:((d:ℤ):ℚ)≠0:=by exact_mod_cast nonZeroDivisors.ne_zero d.prop
 change (d:ℤ)•x=(1:ℚ) ⊗ₜ[ℤ] y at h
 rw [← Int.cast_smul_eq_zsmul ℚ] at h
 refine ⟨((d:ℤ):ℚ)⁻¹,y,?_⟩
 rw [← inv_smul_smul₀ nz x,h,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
variable [Module.Free ℤ M] [Module.Finite ℤ M]
lemma annihilator (T:Module.End ℤ M) (q:ℕ) (hq:q≠0) (Q:M → ℕ)
  (hQ : ∀ x y,Q (x+y)+Q (x-y)=2*(Q x+Q y))
  (pos : ∀ x,x≠0 → 0<Q x)
  (hT : ∀ x,Q (T x)=q*Q x):
  ∃ f:ℤ[X],f.Monic∧(f.map (algebraMap ℤ ℚ)).Separable∧aeval T f=0 ∧
   ∀ z:ℂ,aeval z f=0 → z*conj z=q:=by
 let S:=T.baseChange ℚ
 obtain ⟨B,symm,diag,form⟩:=polarize Q hQ
 let D:=B.baseChange ℚ
 have symm':LinearMap.IsSymm D:=
  LinearMap.BilinForm.IsSymm.baseChange _ symm
 have pos' (x) (hx:x≠0):0<D x x:=by
  obtain ⟨a,y,rfl⟩:=exists_tmul x
  have ha:a≠0:=by rintro rfl; simp at hx
  have hy:y≠0:=by rintro rfl; simp at hx
  rw [LinearMap.BilinForm.baseChange_tmul,diag,zsmul_eq_mul,← sq]
  exact mul_pos (by exact_mod_cast Nat.mul_pos (by decide) (pos y hy)) (sq_pos_of_ne_zero ha)
 have sim (x y):D (S x) (S y)=q*D x y:=by
  obtain ⟨a,x,rfl⟩:=exists_tmul x
  obtain ⟨b,y,rfl⟩:=exists_tmul y
  unfold S D
  rw [baseChange_tmul,baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,
   LinearMap.BilinForm.baseChange_tmul,form,form,← map_add,← map_sub,hT,hT,
   zsmul_eq_mul,zsmul_eq_mul]
  push_cast
  ring
 have sem:Module.End.IsSemisimple S:=
  semisimple pos' (by exact_mod_cast hq) sim
 have int:IsIntegral ℚ S := .of_finite _ _
 have dvd:minpoly ℚ S∣T.charpoly.map (algebraMap ℤ ℚ):=by
  rw [← charpoly_baseChange]
  exact minpoly.dvd _ _ (aeval_self_charpoly _)
 obtain ⟨f,hf⟩:=IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ T.charpoly_monic dvd
 rw [(minpoly.monic int).leadingCoeff,map_one,mul_one] at hf
 refine ⟨f,?_,?_,?_,?_⟩
 · have i:=IsFractionRing.injective ℤ ℚ
   apply i
   rw [← leadingCoeff_map_of_injective i,hf,(minpoly.monic int).leadingCoeff,map_one]
 · rw [hf]
   exact PerfectField.separable_iff_squarefree.mpr sem.minpoly_squarefree
 · have he:(aeval T f).baseChange ℚ=0:=by
    change Module.End.baseChangeHom ℤ ℚ M (aeval T f)=0
    rw [← aeval_algHom_apply, ← aeval_map_algebraMap ℚ,hf]
    exact minpoly.aeval _ S
   refine LinearMap.ext fun x => ?_
   have e:TensorProduct.mk ℤ ℚ M 1 (aeval T f x)=TensorProduct.mk ℤ ℚ M 1 0:=by
    rw [map_zero]
    exact (baseChange_tmul ..).symm.trans (DFunLike.congr_fun he _)
   obtain ⟨d,hd⟩:=IsLocalizedModule.exists_of_eq (S:=nonZeroDivisors ℤ) e
   rw [smul_zero] at hd
   exact (smul_eq_zero.mp (show (d:ℤ)•aeval T f x=0 from hd)).resolve_left
    (nonZeroDivisors.ne_zero d.prop)
 · intro z hz
   have ez:aeval z S.charpoly=0:=by
    rw [charpoly_baseChange]
    obtain ⟨u,hu⟩:=dvd
    rw [hu, ← hf,map_mul,aeval_map_algebraMap,hz,zero_mul]
   exact_mod_cast pure symm' pos' sim z ez
end BSD.Common.Similarity
end CurveBSD
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common
variable {R K L:Type} [CommRing R] [Field K] [Field L]
namespace Sch
private lemma spMap_inj {S T:Type} [CommRing S] [CommRing T] {f g:S →+* T}
  (h:spMap f=spMap g):f=g:=
 congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h)
variable {X:Sch R}
lemma exists_factor_point (m:X.Model) {S:Type} [CommRing S] [IsLocalRing S]
  {f:R →+* S} (x:X.pt f):
  ∃ (T:Type) (_:CommRing T) (a:R →+* T) (ξ:X.pt a)
   (i:T →+* S) (hi:i.comp a=f),
   X.map i hi ξ=x∧IsOpenImmersion (m.equiv a ξ).left:=by
 let u:Spec (.of S) ⟶ m.obj.left:=(m.equiv f x).left
 obtain ⟨U,hU,hxU, -⟩:=exists_isAffineOpen_mem_and_subset
  (U:=⊤) (Set.mem_univ (u (IsLocalRing.closedPoint S)))
 have hrange:Set.range u⊆Set.range hU.fromSpec:=by
  rw [hU.range_fromSpec]
  rintro _ ⟨z,rfl⟩
  exact (Scheme.preimage_eq_top_of_closedPoint_mem u hxU).ge (Set.mem_univ z)
 let a:=(Spec.preimage (hU.fromSpec ≫ m.obj.hom)).hom
 have ha:spMap a=hU.fromSpec ≫ m.obj.hom:=Spec.map_preimage _
 let ξ:X.pt a:=(m.equiv a).symm (Over.homMk hU.fromSpec ha.symm)
 have hξ:(m.equiv a ξ).left=hU.fromSpec:=
  congrArg (·.left) ((m.equiv a).apply_symm_apply _)
 let i:=(Spec.preimage (IsOpenImmersion.lift _ _ hrange)).hom
 have hsp:spMap i ≫ hU.fromSpec=u:=
  calc
   _=IsOpenImmersion.lift _ _ hrange ≫ _:=
    congrArg (· ≫ _) (Spec.map_preimage _)
   _=_:=IsOpenImmersion.lift_fac _ _ hrange
 have hi:i.comp a=f:=by
  apply spMap_inj
  rw [spMap_comp,ha, ← Category.assoc,hsp]
  exact Over.w _
 refine ⟨_,_,a,ξ,i,hi, ?_,by rw [hξ]; infer_instance⟩
 apply (m.equiv f).injective
 rw [m.naturality]
 ext1
 exact (congrArg (spMap i ≫ ·) hξ).trans hsp
variable {S T:Type} [CommRing S] [CommRing T] {a:R →+* T}
lemma point_finiteType (m:X.Model) [LocallyOfFiniteType m.obj.hom] (ξ:X.pt a)
  [IsOpenImmersion (m.equiv a ξ).left]:a.FiniteType:=by
 refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
  (φ:=CommRingCat.ofHom a)).mp ?_
 change LocallyOfFiniteType (spOver a).hom
 rw [← Over.w (m.equiv a ξ)]
 infer_instance
lemma injective_chart (m:X.Model) (ξ:X.pt a) [Mono (m.equiv a ξ).left]
  {f:R →+* S} {i j:T →+* S} {hi:i.comp a=f} {hj:j.comp a=f}
  (h:X.map i hi ξ=X.map j hj ξ):i=j:=by
 replace h:=congrArg (m.equiv f) h
 rw [m.naturality,m.naturality] at h
 apply spMap_inj
 exact (cancel_mono (m.equiv a ξ).left).mp (congrArg (·.left) h)
section Galois
variable [Algebra K L]
lemma gal_eventually_smul (X:Sch K) (m:X.Model) [LocallyOfFiniteType m.obj.hom]
  [Algebra.IsIntegral K L] (x:X.pts L) : ∀ᶠ σ:Gal(L/K) in 𝓝 1,σ•x=x:=by
 obtain ⟨T,_,a,ξ,i,hi,rfl,hopen⟩:=exists_factor_point m x
 let:=a.toAlgebra
 have:Algebra.FiniteType K T:=point_finiteType m ξ
 obtain ⟨s,hs⟩:=Algebra.FiniteType.out (R:=K) (A:=T)
 let j:T →ₐ[K] L:={ i with commutes':=DFunLike.congr_fun hi }
 have : ∀ᶠ σ:Gal(L/K) in 𝓝 1, ∀ t:s,σ (j t)=j t:=
  eventually_all.mpr (fun t => (stabilizer_isOpen_of_isIntegral (K:=K) (j t)).mem_nhds
   (show (1:Gal(L/K))∈MulAction.stabilizer _ (j t) from Subgroup.one_mem _))
 filter_upwards [this] with σ hσ
 have h:σ.toAlgHom.comp j=j:=AlgHom.ext_of_adjoin_eq_top hs (fun t ht => hσ ⟨t,ht⟩)
 exact (X.mapPts_mapPts j σ.toAlgHom ξ).trans (congrArg (X.mapPts · ξ) h)
variable [Algebra R K] [Algebra R L] [IsScalarTower R K L]
lemma exists_extend_eq_of_fixed (X:Sch R) (x:X.pts L)
  (h : ∀ z:L,(∀ σ:Gal(L/K),(σ.restrictScalars R)•x=x → σ z=z)
   → z∈Set.range (algebraMap K L)):
  ∃ y,X.extend K L y=x:=by
 obtain ⟨T,_,a,ξ,i,hi,rfl,hopen⟩:=exists_factor_point X.model x
 let:=a.toAlgebra
 let j:T →ₐ[R] L:={ i with commutes':=DFunLike.congr_fun hi }
 let f:=IsScalarTower.toAlgHom R K L
 have hmem (t:T):j t∈f.range:=by
  apply h
  intro σ hx
  let g:=(σ.restrictScalars R).toAlgHom
  have he:=(X.mapPts_mapPts j g ξ).symm.trans hx
  exact DFunLike.congr_fun (injective_chart X.model ξ he) t
 let j':=j.codRestrict _ hmem
 let e:=AlgEquiv.ofInjective f f.injective
 let k:=e.symm.toAlgHom.comp j'
 have he:f.comp k=j:=
  AlgHom.ext (fun t => congrArg Subtype.val (e.apply_symm_apply (j' t)))
 exact ⟨X.mapPts k ξ,(X.mapPts_mapPts k f ξ).trans (congrArg (X.mapPts · ξ) he)⟩
end Galois
lemma map_injective_of_epi (X:Sch R) {f:R →+* S} {g:R →+* T}
  (i:S →+* T) (hi:i.comp f=g) [Epi (spMap i)]:
  Function.Injective (X.map i hi):=by
 intro x y h
 replace h:=congrArg (X.model.equiv g) h
 rw [X.model.naturality,X.model.naturality] at h
 apply (X.model.equiv f).injective
 ext1
 exact (cancel_epi (spMap i)).mp (congrArg (·.left) h)
lemma map_injective (X:Sch R) [Nontrivial T] {f:R →+* K} {g:R →+* T}
  (i:K →+* T) (hi:i.comp f=g):Function.Injective (X.map i hi):=by
 have:Flat (spMap i):=by infer_instance
 have:Surjective (spMap i):=by infer_instance
 have:=Flat.epi_of_flat_of_surjective (spMap i)
 exact X.map_injective_of_epi i hi
lemma mapPts_injective (X:Sch R) [Algebra R K] [Algebra R T] [Nontrivial T]
  (i:K →ₐ[R] T):Function.Injective (X.mapPts i):=
 X.map_injective _ _
lemma extend_injective (X:Sch R) (K T:Type) [Field K] [CommRing T] [Nontrivial T]
  [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T]:
  Function.Injective (X.extend K T):=
 X.mapPts_injective _
end Sch
namespace GS
variable {S T:Type} [CommRing S] [CommRing T] (G:GS R)
lemma extend_injective (K T:Type) [Field K] [CommRing T] [Nontrivial T]
  [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T]:
  Function.Injective (G.extend K T):=
 G.space.extend_injective K T
variable [Algebra K L]
lemma gal_eventually_smul (G:GS K) [h:G.LocallyFiniteType]
  [Algebra.IsIntegral K L] (x:G.pts L) : ∀ᶠ σ:Gal(L/K) in 𝓝 1,σ•x=x:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact G.space.gal_eventually_smul m x
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common.GS
variable {K:Type} [Field K] (G:GS K) {H J:GS K}
 [G.LocallyFiniteType] [H.LocallyFiniteType] [J.LocallyFiniteType]
def galPts:CRep ℤ (GalAbs K):=
 CRep.discrete (Representation.ofDistribMulAction ℤ _ (G.pts (AlgebraicClosure K)))
  (G.gal_eventually_smul ·)
instance:DiscreteTopology G.galPts:=⟨rfl⟩
def galPtsEquiv:G.galPts ≃+ G.pts (AlgebraicClosure K) := .refl _
@[simp]
lemma galPtsEquiv_ρ (σ:GalAbs K) (x:G.galPts):
  G.galPtsEquiv (G.galPts.ρ σ x)=σ•G.galPtsEquiv x:=rfl
def galPoint:G.pts K →+ G.galPts:=G.extend K (AlgebraicClosure K)
@[simp]
lemma galPtsEquiv_galPoint (x:G.pts K):
  G.galPtsEquiv (G.galPoint x)=G.extend K (AlgebraicClosure K) x:=rfl
@[simp] lemma ρ_galPoint (σ:GalAbs K) (x:G.pts K):
  G.galPts.ρ σ (G.galPoint x)=G.galPoint x:=
 G.smul_extend σ x
section Functor
variable {G}
def NatHom.onGalPts (u:G ⟶ H):G.galPts ⟶ H.galPts:=
 CRep.Hom.ofAdd (u.onPts (AlgebraicClosure K)) u.onPts_smul continuous_of_discreteTopology
@[simp] lemma galPtsEquiv_onGalPts (u:G ⟶ H) (x:G.galPts):
  H.galPtsEquiv (u.onGalPts x)=u.onPts _ (G.galPtsEquiv x):=rfl
@[simp] lemma onGalPts_id:(𝟙 G:G ⟶ G).onGalPts=𝟙 G.galPts:=rfl
lemma onGalPts_comp (u:G ⟶ H) (v:H ⟶ J):
  (u ≫ v).onGalPts=u.onGalPts ≫ v.onGalPts:=rfl
@[simp] lemma onGalPts_zero:(0:G ⟶ H).onGalPts=0:=rfl
def galPtsIso (e:G ≅ H):G.galPts ≅ H.galPts where
 hom:=e.hom.onGalPts
 inv:=e.inv.onGalPts
 hom_inv_id:=by rw [← onGalPts_comp,e.hom_inv_id,onGalPts_id]
 inv_hom_id:=by rw [← onGalPts_comp,e.inv_hom_id,onGalPts_id]
end Functor
section Res
variable {L:Type} [Field L] [Algebra K L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
lemma mapPts_galRestrict (G:GS K) (σ:GalAbs L) (x:G.pts (AlgebraicClosure K)):
  G.mapPts i (GalAbs.restrict i σ•x)=σ.restrictScalars K•G.mapPts i x:=by
 rw [G.smul_pts,G.smul_pts,G.mapPts_mapPts,G.mapPts_mapPts]
 congr 2
 exact AlgHom.ext <| GalAbs.restrict_apply i σ
end Res
end BSD.Common.GS
end CurveBSD
end
namespace CurveBSD.BSD.Common
open MulAction IntermediateField Topology
variable {K L:Type} [Field K] [Field L] [Algebra K L]
namespace Sch
variable (X:Sch K)
def definitionField (x:X.pts L):IntermediateField K L:=
 fixedField (stabilizer Gal(L/K) x)
lemma mem_definitionField (x:X.pts L) (z:L):
  z∈X.definitionField x ↔ ∀ σ:Gal(L/K),σ•x=x → σ z=z:=
 mem_fixedField_iff _ _
lemma exists_definitionField (x:X.pts L):
  ∃ y,X.extend (X.definitionField x) L y=x:=by
 apply X.exists_extend_eq_of_fixed
 intro z h
 have:z∈X.definitionField x:=by
  rw [X.mem_definitionField]
  intro σ hσ
  let τ:Gal(L/(X.definitionField x)):=
   AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) (fun y =>
    (X.mem_definitionField x _).mp y.2 σ hσ)
  exact h τ hσ
 exact ⟨⟨z,this⟩,rfl⟩
lemma fixingSubgroup_le_stabilizer_extend (E:IntermediateField K L) (y:X.pts E):
  E.fixingSubgroup ≤ stabilizer Gal(L/K) (X.extend E L y) := by
 intro σ hσ
 change σ•X.mapPts E.val y=_
 have h:σ.toAlgHom.comp E.val=E.val:=
  AlgHom.ext <| fun z => (E.mem_fixingSubgroup_iff σ).mp hσ _ z.2
 rw [X.smul_pts,X.mapPts_mapPts,h]
 rfl
lemma fixingSubgroup_definitionField (x:X.pts L):
  (X.definitionField x).fixingSubgroup=stabilizer Gal(L/K) x:=by
 apply le_antisymm
 · obtain ⟨y,hy⟩:=X.exists_definitionField x
   simpa only [hy] using X.fixingSubgroup_le_stabilizer_extend _ y
 · intro σ hσ
   exact (mem_fixingSubgroup_iff _ _).mpr (fun z hz =>
    (X.mem_definitionField x _).mp hz σ hσ)
variable [IsGalois K L]
lemma finiteDimensional_definitionField (m:X.Model)
  [AlgebraicGeometry.LocallyOfFiniteType m.obj.hom] (x:X.pts L):
  FiniteDimensional K (X.definitionField x):=by
 rw [← InfiniteGalois.isOpen_iff_finite,X.fixingSubgroup_definitionField]
 exact Subgroup.isOpen_of_mem_nhds _ (g:=1) (X.gal_eventually_smul m x)
end Sch
namespace GS
variable (G:GS K)
def definitionField (x:G.pts L):IntermediateField K L:=
 G.space.definitionField x
lemma exists_definitionField (x:G.pts L):
  ∃ y,G.extend (G.definitionField x) L y=x:=
 G.space.exists_definitionField x
instance [IsGalois K L] [h:G.LocallyFiniteType] (x:G.pts L):
  FiniteDimensional K (G.definitionField x):=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact G.space.finiteDimensional_definitionField m x
end GS
end CurveBSD.BSD.Common
section
open Filter
namespace CurveBSD
open Set Real Filter
open scoped Topology ContDiff
namespace BSD
def trStep (a b:ℝ):ℝ → ℝ:=
 if a<b then fun x => smoothTransition ((x-a)/(b-a)) else fun _ => 0
namespace trStep
variable {a b x y:ℝ}
lemma of_not_lt (hab : ¬ a<b):trStep a b=fun _ => 0:=ite_eq_right hab
lemma of_lt (hab:a<b):
  trStep a b=fun x => smoothTransition ((x-a)/(b-a)):=
 ite_eq_left hab
variable (a b x)
lemma nonneg:0≤trStep a b x:=by
 unfold trStep
 split
 · exact smoothTransition.nonneg _
 · exact le_rfl
lemma le_one:trStep a b x≤1:=by
 unfold trStep
 split
 · exact smoothTransition.le_one _
 · exact zero_le_one
variable {a b x}
lemma eq_zero_iff (hab:a<b):trStep a b x=0 ↔ x≤a:=by
 rw [of_lt hab,smoothTransition.zero_iff_nonpos,div_le_iff₀ (sub_pos.mpr hab),
  zero_mul,sub_nonpos]
lemma eq_one_iff (hab:a<b):trStep a b x=1 ↔ b≤x:=by
 rw [of_lt hab,smoothTransition.eq_one_iff_one_le,le_div_iff₀ (sub_pos.mpr hab),one_mul,
  sub_le_sub_iff_right]
lemma zero (h:x≤a):trStep a b x=0:=by
 by_cases hab:a<b
 · exact (eq_zero_iff hab).mpr h
 · rw [of_not_lt hab]
lemma one (hab:a<b) (h:b≤x):trStep a b x=1:=
 (eq_one_iff hab).mpr h
@[simp] lemma left (a b:ℝ):trStep a b a=0:=zero le_rfl
lemma flip (hab:a<b) (x:ℝ):
  trStep (-b) (-a) (-x)=1-trStep a b x:=by
 have hw:0<b-a:=by linarith
 have:(-x - -b)/(-a - -b)=1-(x-a)/(b-a):=by
  rw [show -a - -b=b-a by ring]
  field_simp
  ring
 simp only [of_lt (neg_lt_neg hab),of_lt hab,this]
 set y:=(x-a)/(b-a)
 rw [smoothTransition,smoothTransition,sub_sub_cancel,add_comm (expNegInvGlue (1-y))]
 have:=smoothTransition.pos_denom y
 field_simp
 ring
variable (a b:ℝ)
lemma contDiff {n:ℕ∞}:ContDiff ℝ n (trStep a b):=by
 unfold trStep
 split
 · exact smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
 · exact contDiff_const
lemma continuous:Continuous (trStep a b):=
 (contDiff (n:=0) a b).continuous
lemma exists_bound (j:ℕ):
  ∃ C:ℝ,1≤C ∧ ∀ x:ℝ, |iteratedDeriv j smoothTransition x| ≤ C:=by
 by_cases hj:j=0
 · refine ⟨1,le_rfl,fun x => ?_⟩
   simpa [hj,abs_of_nonneg (smoothTransition.nonneg x)] using smoothTransition.le_one x
 have hc:Continuous (iteratedDeriv j smoothTransition):=
  (show ContDiff ℝ j smoothTransition from smoothTransition.contDiff).continuous_iteratedDeriv j le_rfl
 obtain ⟨C,hC⟩:=((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image hc.abs).bddAbove
 refine ⟨max 1 C,le_max_left .., fun x => ?_⟩
 by_cases hx:x∈Icc (0:ℝ) 1
 · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)
 have : ∃ c,smoothTransition =ᶠ[𝓝 x] fun _ => c:=by
  simp only [mem_Icc,not_and,not_le] at hx
  rcases le_or_gt 0 x with hx0|hx0
  · exact ⟨1,(lt_mem_nhds (hx hx0)).mono fun y hy => smoothTransition.one_of_one_le hy.le⟩
  · exact ⟨0,(gt_mem_nhds hx0).mono fun y hy => smoothTransition.zero_of_nonpos hy.le⟩
 obtain ⟨c,hc⟩:=this
 rw [hc.iteratedDeriv_eq,iteratedDeriv_const]
 simp [hj]
def bound (j:ℕ):ℝ:=(exists_bound j).choose
lemma one_le_bound (j:ℕ):1≤bound j:=
 (exists_bound j).choose_spec.1
lemma bound_pos (j:ℕ):0<bound j:=
 lt_of_lt_of_le zero_lt_one (one_le_bound j)
lemma deriv_le' (j:ℕ) (x:ℝ):
  |iteratedDeriv j (trStep a b) x| ≤ |(b-a)⁻¹| ^ j*bound j:=by
 by_cases h:a<b
 · let c:=(b-a)⁻¹
   have he:trStep a b=fun x => smoothTransition (c*(x-a)):=by
    ext
    simp only [of_lt h,c,div_eq_mul_inv,mul_comm]
   rw [he,
    iteratedDeriv_comp_sub_const j (fun y => smoothTransition (c*y)) a,
    iteratedDeriv_comp_const_mul (show ContDiff ℝ j _ from smoothTransition.contDiff)]
   simp only [abs_mul,abs_pow]
   exact mul_le_mul_of_nonneg_left ((exists_bound j).choose_spec.2 _) (by positivity)
 · have hb:=bound_pos j
   simpa [of_not_lt h,iteratedDeriv_const] using
    show 0 ≤ |(b-a)⁻¹| ^ j*bound j by positivity
end trStep
def trPlateau (a b c d:ℝ) (x:ℝ):ℝ:=
 trStep a b x*trStep (-d) (-c) (-x)
namespace trPlateau
variable (a b c d x:ℝ)
lemma nonneg:0≤trPlateau a b c d x:=
 mul_nonneg (trStep.nonneg ..) (trStep.nonneg ..)
lemma le_one:trPlateau a b c d x≤1:=
 (mul_le_of_le_one_right (trStep.nonneg ..) (trStep.le_one ..)).trans
  (trStep.le_one ..)
lemma flip:trPlateau (-d) (-c) (-b) (-a) (-x)=trPlateau a b c d x:=by
 simp [trPlateau,mul_comm]
lemma contDiff {n:ℕ∞}:ContDiff ℝ n (trPlateau a b c d):=
 (trStep.contDiff a b).mul ((trStep.contDiff _ _).comp contDiff_id.neg)
lemma continuous:Continuous (trPlateau a b c d):=
 (contDiff (n:=0) ..).continuous
variable {a b c d x}
lemma mul (hcd:c<d):trPlateau a b c d x=trStep a b x*(1-trStep c d x):=by
 rw [trPlateau,trStep.flip hcd]
lemma zero (h:x∉Ioo a d):trPlateau a b c d x=0:=by
 simp only [mem_Ioo,not_and,not_lt] at h
 rcases lt_or_ge a x with hx|hx
 · rw [trPlateau,trStep.zero (neg_le_neg (h hx)),mul_zero]
 · rw [trPlateau,trStep.zero hx,zero_mul]
lemma support_subset:
  Function.support (trPlateau a b c d)⊆Ioo a d:=
 fun _ h => by_contra fun hn => h (zero hn)
lemma one (hab:a<b) (hcd:c<d) (hx:x∈Icc b c):
  trPlateau a b c d x=1:=by
 rw [mul hcd,trStep.one hab hx.1,trStep.zero hx.2,sub_zero,mul_one]
end trPlateau
end BSD
end CurveBSD
end
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
noncomputable section
namespace BSD
variable {C:Type*} [Category C] [Preadditive C]
structure BinSum (X Y:C) extends BinaryBicone X Y where
 total:fst ≫ inl+snd ≫ inr=𝟙 pt
@[simp] theorem rewrite1648L33p1:BsdAux.TypeOf (@BinSum.total) := @BinSum.total
namespace BinSum
variable {A B X Y Z X' Y':C} (s:BinSum A B)
include s in
lemma hasBinaryBiproduct:HasBinaryBiproduct A B:=hasBinaryBiproduct_of_total _ s.total
def lift (f:X ⟶ A) (g:X ⟶ B):X ⟶ s.pt:=f ≫ s.inl+g ≫ s.inr
def desc (f:A ⟶ X) (g:B ⟶ X):s.pt ⟶ X:=s.fst ≫ f+s.snd ≫ g
@[simp]
lemma lift_fst (f:X ⟶ A) (g:X ⟶ B):s.lift f g ≫ s.fst=f:=by simp [lift]
@[simp] lemma lift_fst_assoc (f:X ⟶ A) (g:X ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.lift f g ≫ s.fst ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply lift_fst <;> assumption
@[simp]
lemma lift_snd (f:X ⟶ A) (g:X ⟶ B):s.lift f g ≫ s.snd=g:=by simp [lift]
@[simp] lemma lift_snd_assoc (f:X ⟶ A) (g:X ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.lift f g ≫ s.snd ≫ BXw=g ≫ BXw:=by
 apply BX.Follow.one
 apply lift_snd <;> assumption
@[simp]
lemma inl_desc (f:A ⟶ X) (g:B ⟶ X):s.inl ≫ s.desc f g=f:=by simp [desc]
@[simp] lemma inl_desc_assoc (f:A ⟶ X) (g:B ⟶ X)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ s.desc f g ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply inl_desc <;> assumption
@[simp]
lemma inr_desc (f:A ⟶ X) (g:B ⟶ X):s.inr ≫ s.desc f g=g:=by simp [desc]
@[simp] lemma inr_desc_assoc (f:A ⟶ X) (g:B ⟶ X)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ s.desc f g ≫ BXw=g ≫ BXw:=by
 apply BX.Follow.one
 apply inr_desc <;> assumption
@[simp]
lemma lift_fst_snd (f:X ⟶ s.pt):s.lift (f ≫ s.fst) (f ≫ s.snd)=f:=by
 simp [lift, ← Preadditive.comp_add]
@[simp]
lemma desc_inl_inr (f:s.pt ⟶ X):s.desc (s.inl ≫ f) (s.inr ≫ f)=f:=by
 simp [desc, ← Category.assoc, ← Preadditive.add_comp]
lemma hom_ext {f g:X ⟶ s.pt}
  (hf:f ≫ s.fst=g ≫ s.fst) (hs:f ≫ s.snd=g ≫ s.snd):f=g:=by
 rw [← s.lift_fst_snd f,hf,hs,lift_fst_snd]
lemma hom_ext' {f g:s.pt ⟶ X}
  (hl:s.inl ≫ f=s.inl ≫ g) (hr:s.inr ≫ f=s.inr ≫ g):f=g:=by
 rw [← s.desc_inl_inr f,hl,hr,desc_inl_inr]
@[simp]
lemma lift_desc (f:X ⟶ A) (g:X ⟶ B) (a:A ⟶ Y) (b:B ⟶ Y):
  s.lift f g ≫ s.desc a b=f ≫ a+g ≫ b:=by simp [lift]
@[simp] lemma lift_desc_assoc (f:X ⟶ A) (g:X ⟶ B) (a:A ⟶ Y) (b:B ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.lift f g ≫ s.desc a b ≫ BXw=(f ≫ a+g ≫ b) ≫ BXw:=by
 apply BX.Follow.one
 apply lift_desc <;> assumption
lemma comp_lift (f:X ⟶ A) (g:X ⟶ B) (h:Y ⟶ X):
  h ≫ s.lift f g=s.lift (h ≫ f) (h ≫ g):=by
 apply s.hom_ext <;> simp
lemma comp_lift_assoc (f:X ⟶ A) (g:X ⟶ B) (h:Y ⟶ X)
  {BXZ} (BXw:_ ⟶ BXZ):
  h ≫ s.lift f g ≫ BXw=s.lift (h ≫ f) (h ≫ g) ≫ BXw:=by
 apply BX.Follow.one
 apply comp_lift <;> assumption
lemma desc_comp (f:A ⟶ X) (g:B ⟶ X) (h:X ⟶ Y):
  s.desc f g ≫ h=s.desc (f ≫ h) (g ≫ h):=by
 apply s.hom_ext' <;> simp
lemma desc_comp_assoc (f:A ⟶ X) (g:B ⟶ X) (h:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.desc f g ≫ h ≫ BXw=s.desc (f ≫ h) (g ≫ h) ≫ BXw:=by
 apply BX.Follow.one
 apply desc_comp <;> assumption
@[simp] lemma lift_id:s.lift s.fst s.snd=𝟙 s.pt:=s.total
@[simp] lemma desc_id:s.desc s.inl s.inr=𝟙 s.pt:=s.total
@[simp] lemma lift_left (f:X ⟶ A):s.lift f 0=f ≫ s.inl:=by simp [lift]
@[simp] lemma lift_right (g:X ⟶ B):s.lift 0 g=g ≫ s.inr:=by simp [lift]
@[simp] lemma desc_left (f:A ⟶ X):s.desc f 0=s.fst ≫ f:=by simp [desc]
@[simp] lemma desc_right (g:B ⟶ X):s.desc 0 g=s.snd ≫ g:=by simp [desc]
variable (t:BinSum X Y) (u:BinSum X' Y')
section Matrix
variable (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y)
def mat:s.pt ⟶ t.pt:=t.lift (s.desc a b) (s.desc c d)
@[simp]
lemma mat_fst:s.mat t a b c d ≫ t.fst=s.desc a b:=by simp [mat]
@[simp] lemma mat_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.mat t a b c d ≫ t.fst ≫ BXw=s.desc a b ≫ BXw:=by
 apply BX.Follow.one
 apply mat_fst <;> assumption
@[simp]
lemma mat_snd:s.mat t a b c d ≫ t.snd=s.desc c d:=by simp [mat]
@[simp] lemma mat_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.mat t a b c d ≫ t.snd ≫ BXw=s.desc c d ≫ BXw:=by
 apply BX.Follow.one
 apply mat_snd <;> assumption
@[simp]
lemma inl_mat:s.inl ≫ s.mat t a b c d=t.lift a c:=by
 apply t.hom_ext <;> simp
@[simp] lemma inl_mat_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ s.mat t a b c d ≫ BXw=t.lift a c ≫ BXw:=by
 apply BX.Follow.one
 apply inl_mat <;> assumption
@[simp]
lemma inr_mat:s.inr ≫ s.mat t a b c d=t.lift b d:=by
 apply t.hom_ext <;> simp
@[simp] lemma inr_mat_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ s.mat t a b c d ≫ BXw=t.lift b d ≫ BXw:=by
 apply BX.Follow.one
 apply inr_mat <;> assumption
@[simp] lemma mat_zero:s.mat t 0 0 0 0=0:=by simp [mat]
@[simp] lemma mat_id:s.mat s (𝟙 _) 0 0 (𝟙 _)=𝟙 _:=by simp [mat]
lemma lift_mat (f:Z ⟶ A) (g:Z ⟶ B):
  s.lift f g ≫ s.mat t a b c d=t.lift (f ≫ a+g ≫ b) (f ≫ c+g ≫ d):=by
 apply t.hom_ext <;> simp
lemma lift_mat_assoc (f:Z ⟶ A) (g:Z ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.lift f g ≫ s.mat t a b c d ≫ BXw=t.lift (f ≫ a+g ≫ b) (f ≫ c+g ≫ d) ≫ BXw:=by
 apply BX.Follow.one
 apply lift_mat <;> assumption
lemma mat_desc (f:X ⟶ Z) (g:Y ⟶ Z):
  s.mat t a b c d ≫ t.desc f g=s.desc (a ≫ f+c ≫ g) (b ≫ f+d ≫ g):=by
 apply s.hom_ext' <;> simp
lemma mat_desc_assoc (f:X ⟶ Z) (g:Y ⟶ Z)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.mat t a b c d ≫ t.desc f g ≫ BXw=s.desc (a ≫ f+c ≫ g) (b ≫ f+d ≫ g) ≫ BXw:=by
 apply BX.Follow.one
 apply mat_desc <;> assumption
lemma mat_mat (a':X ⟶ X') (b':Y ⟶ X') (c':X ⟶ Y') (d':Y ⟶ Y'):
  s.mat t a b c d ≫ t.mat u a' b' c' d' =
   s.mat u (a ≫ a'+c ≫ b') (b ≫ a'+d ≫ b') (a ≫ c'+c ≫ d') (b ≫ c'+d ≫ d'):=by
 apply s.hom_ext' <;> simp [lift_mat]
lemma mat_mat_assoc (a':X ⟶ X') (b':Y ⟶ X') (c':X ⟶ Y') (d':Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  s.mat t a b c d ≫ t.mat u a' b' c' d' ≫ BXw=s.mat u (a ≫ a'+c ≫ b') (b ≫ a'+d ≫ b') (a ≫ c'+c ≫ d') (b ≫ c'+d ≫ d') ≫ BXw:=by
 apply BX.Follow.one
 apply mat_mat <;> assumption
@[simp]
lemma mat_eta (f:s.pt ⟶ t.pt):
  s.mat t (s.inl ≫ f ≫ t.fst) (s.inr ≫ f ≫ t.fst)
   (s.inl ≫ f ≫ t.snd) (s.inr ≫ f ≫ t.snd)=f:=by
 simp [mat]
end Matrix
section Map
variable (f:A ⟶ X) (g:B ⟶ Y)
def map:s.pt ⟶ t.pt:=s.mat t f 0 0 g
@[simp] lemma map_zero:s.map t 0 0=0:=mat_zero ..
@[simp] lemma map_id:s.map s (𝟙 _) (𝟙 _)=𝟙 _:=mat_id ..
@[simp]
lemma map_fst:s.map t f g ≫ t.fst=s.fst ≫ f:=by simp [map]
@[simp] lemma map_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.map t f g ≫ t.fst ≫ BXw=s.fst ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply map_fst <;> assumption
@[simp]
lemma map_snd:s.map t f g ≫ t.snd=s.snd ≫ g:=by simp [map]
@[simp] lemma map_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.map t f g ≫ t.snd ≫ BXw=s.snd ≫ g ≫ BXw:=by
 apply BX.Follow.two
 apply map_snd <;> assumption
@[simp]
lemma inl_map:s.inl ≫ s.map t f g=f ≫ t.inl:=by simp [map]
@[simp] lemma inl_map_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ s.map t f g ≫ BXw=f ≫ t.inl ≫ BXw:=by
 apply BX.Follow.two
 apply inl_map <;> assumption
@[simp]
lemma inr_map:s.inr ≫ s.map t f g=g ≫ t.inr:=by simp [map]
@[simp] lemma inr_map_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ s.map t f g ≫ BXw=g ≫ t.inr ≫ BXw:=by
 apply BX.Follow.two
 apply inr_map <;> assumption
lemma lift_map (a:Z ⟶ A) (b:Z ⟶ B):
  s.lift a b ≫ s.map t f g=t.lift (a ≫ f) (b ≫ g):=by simp [map,lift_mat]
lemma lift_map_assoc (a:Z ⟶ A) (b:Z ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.lift a b ≫ s.map t f g ≫ BXw=t.lift (a ≫ f) (b ≫ g) ≫ BXw:=by
 apply BX.Follow.one
 apply lift_map <;> assumption
lemma map_desc (a:X ⟶ Z) (b:Y ⟶ Z):
  s.map t f g ≫ t.desc a b=s.desc (f ≫ a) (g ≫ b):=by simp [map,mat_desc]
lemma map_desc_assoc (a:X ⟶ Z) (b:Y ⟶ Z)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.map t f g ≫ t.desc a b ≫ BXw=s.desc (f ≫ a) (g ≫ b) ≫ BXw:=by
 apply BX.Follow.one
 apply map_desc <;> assumption
lemma map_map (f':X ⟶ X') (g':Y ⟶ Y'):
  s.map t f g ≫ t.map u f' g'=s.map u (f ≫ f') (g ≫ g'):=by simp [map,mat_mat]
lemma map_map_assoc (f':X ⟶ X') (g':Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  s.map t f g ≫ t.map u f' g' ≫ BXw=s.map u (f ≫ f') (g ≫ g') ≫ BXw:=by
 apply BX.Follow.one
 apply map_map <;> assumption
lemma map_mat (a:X ⟶ X') (b:Y ⟶ X') (c:X ⟶ Y') (d:Y ⟶ Y'):
  s.map t f g ≫ t.mat u a b c d =
   s.mat u (f ≫ a) (g ≫ b) (f ≫ c) (g ≫ d):=by simp [map,mat_mat]
lemma map_mat_assoc (a:X ⟶ X') (b:Y ⟶ X') (c:X ⟶ Y') (d:Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  s.map t f g ≫ t.mat u a b c d ≫ BXw=s.mat u (f ≫ a) (g ≫ b) (f ≫ c) (g ≫ d) ≫ BXw:=by
 apply BX.Follow.one
 apply map_mat <;> assumption
lemma mat_map (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y)
  (f:X ⟶ X') (g:Y ⟶ Y'):
  s.mat t a b c d ≫ t.map u f g =
   s.mat u (a ≫ f) (b ≫ f) (c ≫ g) (d ≫ g):=by simp [map,mat_mat]
lemma mat_map_assoc (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y) (f:X ⟶ X') (g:Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  s.mat t a b c d ≫ t.map u f g ≫ BXw=s.mat u (a ≫ f) (b ≫ f) (c ≫ g) (d ≫ g) ≫ BXw:=by
 apply BX.Follow.one
 apply mat_map <;> assumption
def mapIso (i:A ≅ X) (j:B ≅ Y):s.pt ≅ t.pt where
 hom:=s.map t i.hom j.hom
 inv:=t.map s i.inv j.inv
 hom_inv_id:=by simp [map_map]
 inv_hom_id:=by simp [map_map]
instance [IsIso f] [IsIso g]:IsIso (s.map t f g):=
 (s.mapIso t (asIso f) (asIso g)).isIso_hom
def iso (t:BinSum A B):s.pt ≅ t.pt:=s.mapIso t (.refl _) (.refl _)
end Map
section
variable (a:X ⟶ A) (b:X ⟶ B)
end
section
variable (a:A ⟶ X) (b:B ⟶ X)
end
section
variable (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y)
end
section
variable (a:A ⟶ X) (b:B ⟶ Y)
lemma map_add (a':A ⟶ X) (b':B ⟶ Y):
  s.map t (a+a') (b+b') =
   s.map t a b+s.map t a' b':=by
 apply t.hom_ext <;> apply s.hom_ext' <;> simp
end
section
variable {D:Type*} [Category D] [Preadditive D] (F:C ⥤ D) [F.Additive]
abbrev image:BinSum (F.obj A) (F.obj B) where
 pt:=F.obj s.pt
 fst:=F.map s.fst
 snd:=F.map s.snd
 inl:=F.map s.inl
 inr:=F.map s.inr
 inl_fst:=by simp [← F.map_comp]
 inl_snd:=by simp [← F.map_comp]
 inr_fst:=by simp [← F.map_comp]
 inr_snd:=by simp [← F.map_comp]
 total:=by
  rw [← F.map_comp, ← F.map_comp, ← F.map_add,s.total,F.map_id]
lemma image_lift (f:X ⟶ A) (g:X ⟶ B):
  F.map (s.lift f g)=(s.image F).lift (F.map f) (F.map g):=by
 simp [lift,image]
lemma image_desc (f:A ⟶ X) (g:B ⟶ X):
  F.map (s.desc f g)=(s.image F).desc (F.map f) (F.map g):=by
 simp [desc,image]
end
abbrev swap:BinSum B A where
 pt:=s.pt
 fst:=s.snd
 snd:=s.fst
 inl:=s.inr
 inr:=s.inl
 total:=by rw [add_comm]; exact s.total
abbrev changeLegs (a:A ≅ X) (b:B ≅ Y):BinSum X Y where
 pt:=s.pt
 fst:=s.fst ≫ a.hom
 snd:=s.snd ≫ b.hom
 inl:=a.inv ≫ s.inl
 inr:=b.inv ≫ s.inr
 total:=by simp
abbrev changePt (i:s.pt ≅ X):BinSum A B where
 pt:=X
 fst:=i.inv ≫ s.fst
 snd:=i.inv ≫ s.snd
 inl:=s.inl ≫ i.hom
 inr:=s.inr ≫ i.hom
 total:=by simpa only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,Category.id_comp,Iso.inv_hom_id] using i.inv ≫= (s.total =≫ i.hom)
abbrev std (A B:C) [HasBinaryBiproduct A B]:BinSum A B where
 pt:=A ⊞ B
 fst:=biprod.fst
 snd:=biprod.snd
 inl:=biprod.inl
 inr:=biprod.inr
 total:=biprod.total
end BinSum
end BSD
end
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD
noncomputable section
variable {C:Type*} [Category C] [Preadditive C]
structure SumFrame (A B T:C) where
 fst:T ⟶ A
 snd:T ⟶ B
 inl:A ⟶ T
 inr:B ⟶ T
 inl_fst:inl ≫ fst=𝟙 _
 inl_snd:inl ≫ snd=0
 inr_fst:inr ≫ fst=0
 inr_snd:inr ≫ snd=𝟙 _
 total:fst ≫ inl+snd ≫ inr=𝟙 _
variable {A B T:C} (s:SumFrame A B T)
abbrev SumFrame.bin:BinSum A B:={ s with pt:=T }
def BinSum.fixed (u:BinSum A B):SumFrame A B u.pt:={ u with }
@[simp] lemma BinSum.fixed_bin (u:BinSum A B):u.fixed.bin=u:=rfl
namespace SumFrame
@[simp] lemma bin_fixed:s.bin.fixed=s:=rfl
@[simp] lemma inl_fst_plain:s.inl ≫ s.fst=𝟙 A:=
 s.inl_fst
@[simp] lemma inl_fst_assoc {BXZ:C} (BXw:A ⟶ BXZ):
  s.inl ≫ s.fst ≫ BXw=BXw:=
 BX.Follow.cancel s.inl_fst BXw
@[simp] lemma inl_snd_plain:s.inl ≫ s.snd=0:=
 s.inl_snd
@[simp] lemma inl_snd_assoc {BXZ:C} (BXw:B ⟶ BXZ):
  s.inl ≫ s.snd ≫ BXw=0 ≫ BXw:=
 BX.Follow.one s.inl_snd BXw
@[simp] lemma inr_fst_plain:s.inr ≫ s.fst=0:=
 s.inr_fst
@[simp] lemma inr_fst_assoc {BXZ:C} (BXw:A ⟶ BXZ):
  s.inr ≫ s.fst ≫ BXw=0 ≫ BXw:=
 BX.Follow.one s.inr_fst BXw
@[simp] lemma inr_snd_plain:s.inr ≫ s.snd=𝟙 B:=
 s.inr_snd
@[simp] lemma inr_snd_assoc {BXZ:C} (BXw:B ⟶ BXZ):
  s.inr ≫ s.snd ≫ BXw=BXw:=
 BX.Follow.cancel s.inr_snd BXw
@[simp] theorem rewrite2155L84p1:BsdAux.TypeOf (@total) := @total
variable {X Y:C}
lemma hom_ext {f g:X ⟶ T}
  (hf:f ≫ s.fst=g ≫ s.fst) (hs:f ≫ s.snd=g ≫ s.snd):f=g:=
 s.bin.hom_ext hf hs
lemma hom_ext' {f g:T ⟶ X}
  (hl:s.inl ≫ f=s.inl ≫ g) (hr:s.inr ≫ f=s.inr ≫ g):f=g:=
 s.bin.hom_ext' hl hr
@[simp]
lemma lift_fst (f:X ⟶ A) (g:X ⟶ B):
  s.bin.lift f g ≫ s.fst=f:=s.bin.lift_fst ..
@[simp] lemma lift_fst_assoc (f:X ⟶ A) (g:X ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.bin.lift f g ≫ s.fst ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply lift_fst <;> assumption
@[simp]
lemma lift_snd (f:X ⟶ A) (g:X ⟶ B):
  s.bin.lift f g ≫ s.snd=g:=s.bin.lift_snd ..
@[simp] lemma lift_snd_assoc (f:X ⟶ A) (g:X ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.bin.lift f g ≫ s.snd ≫ BXw=g ≫ BXw:=by
 apply BX.Follow.one
 apply lift_snd <;> assumption
@[simp]
lemma inl_desc (f:A ⟶ X) (g:B ⟶ X):
  s.inl ≫ s.bin.desc f g=f:=s.bin.inl_desc ..
@[simp] lemma inl_desc_assoc (f:A ⟶ X) (g:B ⟶ X)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ s.bin.desc f g ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply inl_desc <;> assumption
@[simp]
lemma inr_desc (f:A ⟶ X) (g:B ⟶ X):
  s.inr ≫ s.bin.desc f g=g:=s.bin.inr_desc ..
@[simp] lemma inr_desc_assoc (f:A ⟶ X) (g:B ⟶ X)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ s.bin.desc f g ≫ BXw=g ≫ BXw:=by
 apply BX.Follow.one
 apply inr_desc <;> assumption
@[simp]
lemma lift_fst_snd (f:X ⟶ T):s.bin.lift (f ≫ s.fst) (f ≫ s.snd)=f:=
 s.bin.lift_fst_snd f
@[simp]
lemma desc_inl_inr (f:T ⟶ X):s.bin.desc (s.inl ≫ f) (s.inr ≫ f)=f:=
 s.bin.desc_inl_inr f
@[simp]
lemma lift_id:s.bin.lift s.fst s.snd=𝟙 T:=s.total
@[simp]
lemma desc_id:s.bin.desc s.inl s.inr=𝟙 T:=s.total
section
variable (t:BinSum X Y)
@[simp]
lemma inl_mat (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y):
  s.inl ≫ s.bin.mat t a b c d=t.lift a c:=s.bin.inl_mat ..
@[simp] lemma inl_mat_assoc (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ s.bin.mat t a b c d ≫ BXw=t.lift a c ≫ BXw:=by
 apply BX.Follow.one
 apply inl_mat <;> assumption
@[simp]
lemma inr_mat (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y):
  s.inr ≫ s.bin.mat t a b c d=t.lift b d:=s.bin.inr_mat ..
@[simp] lemma inr_mat_assoc (a:A ⟶ X) (b:B ⟶ X) (c:A ⟶ Y) (d:B ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ s.bin.mat t a b c d ≫ BXw=t.lift b d ≫ BXw:=by
 apply BX.Follow.one
 apply inr_mat <;> assumption
@[simp]
lemma mat_fst (a:X ⟶ A) (b:Y ⟶ A) (c:X ⟶ B) (d:Y ⟶ B):
  t.mat s.bin a b c d ≫ s.fst=t.desc a b:=
 t.mat_fst s.bin ..
@[simp] lemma mat_fst_assoc (a:X ⟶ A) (b:Y ⟶ A) (c:X ⟶ B) (d:Y ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  t.mat s.bin a b c d ≫ s.fst ≫ BXw=t.desc a b ≫ BXw:=by
 apply BX.Follow.one
 apply mat_fst <;> assumption
@[simp]
lemma mat_snd (a:X ⟶ A) (b:Y ⟶ A) (c:X ⟶ B) (d:Y ⟶ B):
  t.mat s.bin a b c d ≫ s.snd=t.desc c d:=
 t.mat_snd s.bin ..
@[simp] lemma mat_snd_assoc (a:X ⟶ A) (b:Y ⟶ A) (c:X ⟶ B) (d:Y ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  t.mat s.bin a b c d ≫ s.snd ≫ BXw=t.desc c d ≫ BXw:=by
 apply BX.Follow.one
 apply mat_snd <;> assumption
@[simp]
lemma inl_map (f:A ⟶ X) (g:B ⟶ Y):
  s.inl ≫ s.bin.map t f g=f ≫ t.inl:=s.bin.inl_map ..
@[simp] lemma inl_map_assoc (f:A ⟶ X) (g:B ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ s.bin.map t f g ≫ BXw=f ≫ t.inl ≫ BXw:=by
 apply BX.Follow.two
 apply inl_map <;> assumption
@[simp]
lemma inr_map (f:A ⟶ X) (g:B ⟶ Y):
  s.inr ≫ s.bin.map t f g=g ≫ t.inr:=s.bin.inr_map ..
@[simp] lemma inr_map_assoc (f:A ⟶ X) (g:B ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ s.bin.map t f g ≫ BXw=g ≫ t.inr ≫ BXw:=by
 apply BX.Follow.two
 apply inr_map <;> assumption
@[simp]
lemma map_fst (f:X ⟶ A) (g:Y ⟶ B):
  t.map s.bin f g ≫ s.fst=t.fst ≫ f:=t.map_fst s.bin ..
@[simp] lemma map_fst_assoc (f:X ⟶ A) (g:Y ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  t.map s.bin f g ≫ s.fst ≫ BXw=t.fst ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply map_fst <;> assumption
@[simp]
lemma map_snd (f:X ⟶ A) (g:Y ⟶ B):
  t.map s.bin f g ≫ s.snd=t.snd ≫ g:=t.map_snd s.bin ..
@[simp] lemma map_snd_assoc (f:X ⟶ A) (g:Y ⟶ B)
  {BXZ} (BXw:_ ⟶ BXZ):
  t.map s.bin f g ≫ s.snd ≫ BXw=t.snd ≫ g ≫ BXw:=by
 apply BX.Follow.two
 apply map_snd <;> assumption
end
def swap:SumFrame B A T where
 fst:=s.snd
 snd:=s.fst
 inl:=s.inr
 inr:=s.inl
 inl_fst:=s.inr_snd
 inl_snd:=s.inr_fst
 inr_fst:=s.inl_snd
 inr_snd:=s.inl_fst
 total:=by rw [add_comm]; exact s.total
def image {D:Type*} [Category D] [Preadditive D] (F:C ⥤ D) [F.Additive]:
  SumFrame (F.obj A) (F.obj B) (F.obj T) where
 fst:=F.map s.fst
 snd:=F.map s.snd
 inl:=F.map s.inl
 inr:=F.map s.inr
 inl_fst:=by rw [← F.map_comp,inl_fst,F.map_id]
 inl_snd:=by rw [← F.map_comp,inl_snd,F.map_zero]
 inr_fst:=by rw [← F.map_comp,inr_fst,F.map_zero]
 inr_snd:=by rw [← F.map_comp,inr_snd,F.map_id]
 total:=by rw [← F.map_comp, ← F.map_comp, ← F.map_add,total,F.map_id]
def zeroRight (A:C) (h:IsZero B):SumFrame A B A where
 fst:=𝟙 _
 snd:=0
 inl:=𝟙 _
 inr:=0
 inl_fst:=by simp
 inl_snd:=by simp
 inr_fst:=by simp
 inr_snd:=h.eq_of_tgt _ _
 total:=by simp
def changePt (i:T ≅ X):SumFrame A B X where
 fst:=i.inv ≫ s.fst
 snd:=i.inv ≫ s.snd
 inl:=s.inl ≫ i.hom
 inr:=s.inr ≫ i.hom
 inl_fst:=by simp
 inl_snd:=by simp
 inr_fst:=by simp
 inr_snd:=by simp
 total:=(s.bin.changePt i).total
def shear (u:B ⟶ A):SumFrame A B T where
 fst:=s.fst-s.snd ≫ u
 snd:=s.snd
 inl:=s.inl
 inr:=s.inr+u ≫ s.inl
 inl_fst:=by simp
 inl_snd:=by simp
 inr_fst:=by simp
 inr_snd:=by simp
 total:=by apply s.hom_ext <;> simp
section
variable {Z:C} (l:SumFrame X Y A) (r:SumFrame Y B Z)
def assoc:SumFrame X Z T where
 fst:=s.fst ≫ l.fst
 snd:=r.bin.lift (s.fst ≫ l.snd) s.snd
 inl:=l.inl ≫ s.inl
 inr:=r.bin.desc (l.inr ≫ s.inl) s.inr
 inl_fst:=by simp
 inl_snd:=by apply r.hom_ext <;> simp
 inr_fst:=by apply r.hom_ext' <;> simp
 inr_snd:=by apply r.hom_ext <;> apply r.hom_ext' <;> simp
 total:=by
  apply s.hom_ext
  · apply l.hom_ext <;> simp
  · simp
end
section
variable {X' Y' X'' Y'':C} (l:SumFrame X Y A) (r:SumFrame X' Y' B)
 (u:SumFrame X X' X'') (v:SumFrame Y Y' Y'')
def interchange:SumFrame X'' Y'' T where
 fst:=s.bin.map u.bin l.fst r.fst
 snd:=s.bin.map v.bin l.snd r.snd
 inl:=u.bin.map s.bin l.inl r.inl
 inr:=v.bin.map s.bin l.inr r.inr
 inl_fst:=by simp [BinSum.map_map]
 inl_snd:=by simp [BinSum.map_map]
 inr_fst:=by simp [BinSum.map_map]
 inr_snd:=by simp [BinSum.map_map]
 total:=by rw [BinSum.map_map,BinSum.map_map, ← BinSum.map_add,total,total,BinSum.map_id]
end
lemma fst_inl (h:IsZero B):s.fst ≫ s.inl=𝟙 _:=
 s.hom_ext (by simp) (h.eq_of_tgt ..)
instance:IsSplitMono s.inl:=⟨⟨s.fst,s.inl_fst⟩⟩
instance:IsSplitMono s.inr:=⟨⟨s.snd,s.inr_snd⟩⟩
instance:IsSplitEpi s.fst:=⟨⟨s.inl,s.inl_fst⟩⟩
instance:IsSplitEpi s.snd:=⟨⟨s.inr,s.inr_snd⟩⟩
end SumFrame
end
end BSD
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits MonoidalCategory
noncomputable section
namespace BSD.SumFrame
variable {C:Type*} [Category C] [Preadditive C]
variable {A B X A' B' X':C}
variable (s:SumFrame A B X) (t:SumFrame A' B' X')
def mapIso (e:A ≅ A') (f:B ≅ B'):X ≅ X':=s.bin.mapIso t.bin e f
variable (e:A ≅ A') (f:B ≅ B')
@[simp] theorem mapIso_symm:(s.mapIso t e f).symm=t.mapIso s e.symm f.symm:=rfl
@[simp] theorem inl_mapIso_hom:
  s.inl ≫ (s.mapIso t e f).hom=e.hom ≫ t.inl:=
 s.bin.inl_map t.bin ..
@[simp] lemma inl_mapIso_hom_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ (s.mapIso t e f).hom ≫ BXw=e.hom ≫ t.inl ≫ BXw:=by
 apply BX.Follow.two
 apply inl_mapIso_hom <;> assumption
@[simp] theorem mapIso_hom_fst:
  (s.mapIso t e f).hom ≫ t.fst=s.fst ≫ e.hom:=
 s.bin.map_fst t.bin ..
@[simp] lemma mapIso_hom_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.mapIso t e f).hom ≫ t.fst ≫ BXw=s.fst ≫ e.hom ≫ BXw:=by
 apply BX.Follow.two
 apply mapIso_hom_fst <;> assumption
@[simp] theorem inr_mapIso_hom:
  s.inr ≫ (s.mapIso t e f).hom=f.hom ≫ t.inr:=
 s.bin.inr_map t.bin ..
@[simp] lemma inr_mapIso_hom_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ (s.mapIso t e f).hom ≫ BXw=f.hom ≫ t.inr ≫ BXw:=by
 apply BX.Follow.two
 apply inr_mapIso_hom <;> assumption
@[simp] theorem mapIso_hom_snd:
  (s.mapIso t e f).hom ≫ t.snd=s.snd ≫ f.hom:=
 s.bin.map_snd t.bin ..
@[simp] lemma mapIso_hom_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.mapIso t e f).hom ≫ t.snd ≫ BXw=s.snd ≫ f.hom ≫ BXw:=by
 apply BX.Follow.two
 apply mapIso_hom_snd <;> assumption
@[simp] theorem inl_mapIso_inv:
  t.inl ≫ (s.mapIso t e f).inv=e.inv ≫ s.inl:=
 t.bin.inl_map s.bin ..
@[simp] lemma inl_mapIso_inv_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  t.inl ≫ (s.mapIso t e f).inv ≫ BXw=e.inv ≫ s.inl ≫ BXw:=by
 apply BX.Follow.two
 apply inl_mapIso_inv <;> assumption
@[simp] theorem mapIso_inv_fst:
  (s.mapIso t e f).inv ≫ s.fst=t.fst ≫ e.inv:=
 t.bin.map_fst s.bin ..
@[simp] lemma mapIso_inv_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.mapIso t e f).inv ≫ s.fst ≫ BXw=t.fst ≫ e.inv ≫ BXw:=by
 apply BX.Follow.two
 apply mapIso_inv_fst <;> assumption
@[simp] theorem inr_mapIso_inv:
  t.inr ≫ (s.mapIso t e f).inv=f.inv ≫ s.inr:=
 t.bin.inr_map s.bin ..
@[simp] lemma inr_mapIso_inv_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  t.inr ≫ (s.mapIso t e f).inv ≫ BXw=f.inv ≫ s.inr ≫ BXw:=by
 apply BX.Follow.two
 apply inr_mapIso_inv <;> assumption
@[simp] theorem mapIso_inv_snd:
  (s.mapIso t e f).inv ≫ s.snd=t.snd ≫ f.inv:=
 t.bin.map_snd s.bin ..
@[simp] lemma mapIso_inv_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.mapIso t e f).inv ≫ s.snd ≫ BXw=t.snd ≫ f.inv ≫ BXw:=by
 apply BX.Follow.two
 apply mapIso_inv_snd <;> assumption
lemma mapIso_eq (g:X ≅ X')
  (ha:s.inl ≫ g.hom=e.hom ≫ t.inl)
  (hb:s.inr ≫ g.hom=f.hom ≫ t.inr):
  s.mapIso t e f=g:=by
 apply Iso.ext
 exact s.hom_ext' ((s.inl_mapIso_hom ..).trans ha.symm)
  ((s.inr_mapIso_hom ..).trans hb.symm)
@[simp] theorem mapIso_refl:s.mapIso s (.refl _) (.refl _) = .refl _:=by
 apply s.mapIso_eq <;> simp
@[simp] theorem mapIso_trans {A'' B'' X'':C} (u:SumFrame A'' B'' X'')
  (e':A' ≅ A'') (f':B' ≅ B''):
  s.mapIso t e f ≪≫ t.mapIso u e' f'=s.mapIso u (e ≪≫ e') (f ≪≫ f'):=by
 symm
 apply s.mapIso_eq <;> simp
@[simp] theorem swap_mapIso_swap:s.swap.mapIso t.swap f e=s.mapIso t e f:=by
 apply mapIso_eq
 · exact s.inr_mapIso_hom ..
 · exact s.inl_mapIso_hom ..
@[simp] theorem mapIso_changePt (g:X ≅ X'):
  s.mapIso (s.changePt g) (.refl _) (.refl _)=g:=by
 apply mapIso_eq <;> simp [changePt]
lemma of_inclusions {s t:SumFrame A B X} (hl:s.inl=t.inl) (hr:s.inr=t.inr):
  s=t:=by
 have ha:s.fst=t.fst:=s.hom_ext'
  (by rw [s.inl_fst,hl,t.inl_fst]) (by rw [s.inr_fst,hr,t.inr_fst])
 have hb:s.snd=t.snd:=s.hom_ext'
  (by rw [s.inl_snd,hl,t.inl_snd]) (by rw [s.inr_snd,hr,t.inr_snd])
 cases s; cases t
 cases ha; cases hb; cases hl; cases hr; rfl
section Image
variable {D:Type*} [Category D] [Preadditive D] (F:C ⥤ D) [F.Additive]
lemma image_inl:(s.image F).inl=F.map s.inl:=rfl
lemma image_inr:(s.image F).inr=F.map s.inr:=rfl
lemma assoc_inr {U V Z:C} (l:SumFrame U V A) (r:SumFrame V B Z):
  (s.assoc l r).inr=r.bin.desc (l.inr ≫ s.inl) s.inr:=rfl
lemma image_mapIso:
  (s.image F).mapIso (t.image F) (F.mapIso e) (F.mapIso f)=F.mapIso (s.mapIso t e f):=by
 apply mapIso_eq <;> simp only [image_inl,image_inr,Functor.mapIso_hom,
  ← F.map_comp,inl_mapIso_hom,inr_mapIso_hom]
lemma image_assoc {A₁ A₂ Z:C} (l:SumFrame A₁ A₂ A) (r:SumFrame A₂ B Z):
  (s.assoc l r).image F=(s.image F).assoc (l.image F) (r.image F):=by
 apply of_inclusions
 · simp [image,assoc]
 · apply (r.image F).hom_ext' <;> simp only [assoc_inr,inl_desc,inr_desc]
   all_goals simp only [image_inl,image_inr,assoc_inr, ← F.map_comp,inl_desc,inr_desc]
end Image
variable [MonoidalCategory C] [MonoidalPreadditive C]
def left (Y:C):SumFrame (Y ⊗ A) (Y ⊗ B) (Y ⊗ X):=
 s.image (tensorLeft Y)
def right (Y:C):SumFrame (A ⊗ Y) (B ⊗ Y) (X ⊗ Y):=
 s.image (tensorRight Y)
lemma left_inl (Y:C):(s.left Y).inl=Y ◁ s.inl:=rfl
lemma left_inr (Y:C):(s.left Y).inr=Y ◁ s.inr:=rfl
lemma right_inl (Y:C):(s.right Y).inl=s.inl ▷ Y:=rfl
lemma right_inr (Y:C):(s.right Y).inr=s.inr ▷ Y:=rfl
lemma braid (Y:C) [BraidedCategory C]:
  (s.left Y).mapIso (s.right Y) (β_ _ _) (β_ _ _)=β_ _ _:=by
 apply mapIso_eq
 · simp [left_inl,right_inl]
 · simp [left_inr,right_inr]
lemma braid' (Y:C) [BraidedCategory C]:
  (s.right Y).mapIso (s.left Y) (β_ _ _) (β_ _ _)=β_ _ _:=by
 apply mapIso_eq
 · simp [left_inl,right_inl]
 · simp [left_inr,right_inr]
open CategoryTheory.Functor.Monoidal
lemma left_μIso {D:Type*} [Category D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F:C ⥤ D) [F.Additive] [F.Monoidal] (Y:C):
  ((s.image F).left (F.obj Y)).mapIso ((s.left Y).image F)
   (μIso F Y A) (μIso F Y B)=μIso F Y X:=by
 apply mapIso_eq
 · simp [left_inl,image_inl]
 · simp [left_inr,image_inr]
lemma rightUnitor:
  (s.right (𝟙_ C)).mapIso s (ρ_ _) (ρ_ _)=ρ_ _:=by
 apply mapIso_eq
 · simp [right_inl]
 · simp [right_inr]
lemma right_μIso {D:Type*} [Category D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F:C ⥤ D) [F.Additive] [F.Monoidal] (Y:C):
  ((s.image F).right (F.obj Y)).mapIso ((s.right Y).image F)
   (μIso F A Y) (μIso F B Y)=μIso F X Y:=by
 apply mapIso_eq
 · simp [right_inl,image_inl]
 · simp [right_inr,image_inr]
lemma left_left (Y Z:C):
  (s.left (Y ⊗ Z)).mapIso ((s.left Z).left Y) (α_ _ _ _) (α_ _ _ _)=α_ _ _ _:=by
 apply mapIso_eq
 · simp [left_inl]
 · simp [left_inr]
lemma right_left (Y Z:C):
  ((s.left Y).right Z).mapIso ((s.right Z).left Y) (α_ _ _ _) (α_ _ _ _)=α_ _ _ _:=by
 apply mapIso_eq
 · simp [left_inl,right_inl]
 · simp [left_inr,right_inr]
lemma right_right (Y Z:C):
  ((s.right Y).right Z).mapIso (s.right (Y ⊗ Z)) (α_ _ _ _) (α_ _ _ _)=α_ _ _ _:=by
 apply mapIso_eq
 · simp [right_inl]
 · simp [right_inr]
end BSD.SumFrame
end
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.SumFrame
noncomputable section
variable {C:Type*} [Category C] [Preadditive C]
 {A B T:C} (s:SumFrame A B T) (f:A ⟶ B)
def shearIso:T ≅ T where
 hom:=𝟙 _+s.fst ≫ f ≫ s.inr
 inv:=𝟙 _-s.fst ≫ f ≫ s.inr
 hom_inv_id:=by simp
 inv_hom_id:=by simp
@[simp]
lemma shearIso_zero:s.shearIso 0=Iso.refl _:=by
 ext; simp [shearIso]
lemma shearIso_neg:s.shearIso (-f)=(s.shearIso f).symm:=by
 ext; simp [shearIso,sub_eq_add_neg]
lemma shearIso_add (g:A ⟶ B):
  s.shearIso (f+g)=s.shearIso f ≪≫ s.shearIso g:=by
 ext; simp [shearIso,add_assoc]
@[simp]
lemma shearIso_hom_fst:
  (s.shearIso f).hom ≫ s.fst=s.fst:=by
 simp [shearIso]
@[simp] lemma shearIso_hom_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.shearIso f).hom ≫ s.fst ≫ BXw=s.fst ≫ BXw:=by
 apply BX.Follow.one
 apply shearIso_hom_fst <;> assumption
@[simp]
lemma shearIso_hom_snd:
  (s.shearIso f).hom ≫ s.snd=s.snd+s.fst ≫ f:=by
 simp [shearIso]
@[simp] lemma shearIso_hom_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.shearIso f).hom ≫ s.snd ≫ BXw=(s.snd+s.fst ≫ f) ≫ BXw:=by
 apply BX.Follow.one
 apply shearIso_hom_snd <;> assumption
@[simp]
lemma inl_shearIso_hom:
  s.inl ≫ (s.shearIso f).hom=s.inl+f ≫ s.inr:=by
 simp [shearIso]
@[simp] lemma inl_shearIso_hom_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ (s.shearIso f).hom ≫ BXw=(s.inl+f ≫ s.inr) ≫ BXw:=by
 apply BX.Follow.one
 apply inl_shearIso_hom <;> assumption
@[simp]
lemma inr_shearIso_hom:
  s.inr ≫ (s.shearIso f).hom=s.inr:=by
 simp [shearIso]
@[simp] lemma inr_shearIso_hom_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ (s.shearIso f).hom ≫ BXw=s.inr ≫ BXw:=by
 apply BX.Follow.one
 apply inr_shearIso_hom <;> assumption
@[simp]
lemma shearIso_inv_fst:
  (s.shearIso f).inv ≫ s.fst=s.fst:=by
 simp [shearIso]
@[simp] lemma shearIso_inv_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.shearIso f).inv ≫ s.fst ≫ BXw=s.fst ≫ BXw:=by
 apply BX.Follow.one
 apply shearIso_inv_fst <;> assumption
@[simp]
lemma shearIso_inv_snd:
  (s.shearIso f).inv ≫ s.snd=s.snd-s.fst ≫ f:=by
 simp [shearIso]
@[simp] lemma shearIso_inv_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.shearIso f).inv ≫ s.snd ≫ BXw=(s.snd-s.fst ≫ f) ≫ BXw:=by
 apply BX.Follow.one
 apply shearIso_inv_snd <;> assumption
@[simp]
lemma inl_shearIso_inv:
  s.inl ≫ (s.shearIso f).inv=s.inl-f ≫ s.inr:=by
 simp [shearIso]
@[simp] lemma inl_shearIso_inv_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ (s.shearIso f).inv ≫ BXw=(s.inl-f ≫ s.inr) ≫ BXw:=by
 apply BX.Follow.one
 apply inl_shearIso_inv <;> assumption
@[simp]
lemma inr_shearIso_inv:
  s.inr ≫ (s.shearIso f).inv=s.inr:=by
 simp [shearIso]
@[simp] lemma inr_shearIso_inv_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ (s.shearIso f).inv ≫ BXw=s.inr ≫ BXw:=by
 apply BX.Follow.one
 apply inr_shearIso_inv <;> assumption
@[simp]
lemma swap_shearIso_hom_fst (f:B ⟶ A):
  (s.swap.shearIso f).hom ≫ s.fst=s.fst+s.snd ≫ f:=by
 simp [swap,shearIso]
@[simp] lemma swap_shearIso_hom_fst_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.swap.shearIso f).hom ≫ s.fst ≫ BXw=(s.fst+s.snd ≫ f) ≫ BXw:=by
 apply BX.Follow.one
 apply swap_shearIso_hom_fst <;> assumption
@[simp]
lemma swap_shearIso_hom_snd (f:B ⟶ A):
  (s.swap.shearIso f).hom ≫ s.snd=s.snd:=by
 simp [swap,shearIso]
@[simp] lemma swap_shearIso_hom_snd_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.swap.shearIso f).hom ≫ s.snd ≫ BXw=s.snd ≫ BXw:=by
 apply BX.Follow.one
 apply swap_shearIso_hom_snd <;> assumption
@[simp]
lemma inl_swap_shearIso_hom (f:B ⟶ A):
  s.inl ≫ (s.swap.shearIso f).hom=s.inl:=by
 simp [swap,shearIso]
@[simp] lemma inl_swap_shearIso_hom_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ (s.swap.shearIso f).hom ≫ BXw=s.inl ≫ BXw:=by
 apply BX.Follow.one
 apply inl_swap_shearIso_hom <;> assumption
@[simp]
lemma inr_swap_shearIso_hom (f:B ⟶ A):
  s.inr ≫ (s.swap.shearIso f).hom=s.inr+f ≫ s.inl:=by
 simp [swap,shearIso]
@[simp] lemma inr_swap_shearIso_hom_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ (s.swap.shearIso f).hom ≫ BXw=(s.inr+f ≫ s.inl) ≫ BXw:=by
 apply BX.Follow.one
 apply inr_swap_shearIso_hom <;> assumption
@[simp]
lemma swap_shearIso_inv_fst (f:B ⟶ A):
  (s.swap.shearIso f).inv ≫ s.fst=s.fst-s.snd ≫ f:=by
 simp [swap,shearIso]
@[simp] lemma swap_shearIso_inv_fst_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.swap.shearIso f).inv ≫ s.fst ≫ BXw=(s.fst-s.snd ≫ f) ≫ BXw:=by
 apply BX.Follow.one
 apply swap_shearIso_inv_fst <;> assumption
@[simp]
lemma swap_shearIso_inv_snd (f:B ⟶ A):
  (s.swap.shearIso f).inv ≫ s.snd=s.snd:=by
 simp [swap,shearIso]
@[simp] lemma swap_shearIso_inv_snd_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  (s.swap.shearIso f).inv ≫ s.snd ≫ BXw=s.snd ≫ BXw:=by
 apply BX.Follow.one
 apply swap_shearIso_inv_snd <;> assumption
@[simp]
lemma inl_swap_shearIso_inv (f:B ⟶ A):
  s.inl ≫ (s.swap.shearIso f).inv=s.inl:=by
 simp [swap,shearIso]
@[simp] lemma inl_swap_shearIso_inv_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inl ≫ (s.swap.shearIso f).inv ≫ BXw=s.inl ≫ BXw:=by
 apply BX.Follow.one
 apply inl_swap_shearIso_inv <;> assumption
@[simp]
lemma inr_swap_shearIso_inv (f:B ⟶ A):
  s.inr ≫ (s.swap.shearIso f).inv=s.inr-f ≫ s.inl:=by
 simp [swap,shearIso]
@[simp] lemma inr_swap_shearIso_inv_assoc (f:B ⟶ A)
  {BXZ} (BXw:_ ⟶ BXZ):
  s.inr ≫ (s.swap.shearIso f).inv ≫ BXw=(s.inr-f ≫ s.inl) ≫ BXw:=by
 apply BX.Follow.one
 apply inr_swap_shearIso_inv <;> assumption
lemma map_shearIso {D:Type*} [Category D] [Preadditive D]
  (F:C ⥤ D) [F.Additive]:
  F.mapIso (s.shearIso f)=(s.image F).shearIso (F.map f):=by
 ext; simp [shearIso,image]
end
end BSD.SumFrame
end CurveBSD
end
noncomputable section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory Limits
namespace BSD
namespace H2
structure Rig where
 Ob:Type
 [cat:SmallCategory Ob]
 [pre:Preadditive Ob]
 [mon:MonoidalCategory Ob]
 [symm:SymmetricCategory Ob]
 [mp:MonoidalPreadditive Ob]
 count:Ob → ℕ
 pos' : ∀ A,0<count A
 mul' : ∀ A B,count (A ⊗ B)=count A*count B
 unit':count (𝟙_ Ob)=1
 iso' {A B}:(A ≅ B) → count A=count B
 rel:Ob → Ob → Prop
 equiv':Equivalence rel
 single' (A) : ∃ B,rel A B∧count B=1
 sum' {A B}:rel A B → ∃ C,count C=count A+count B∧Nonempty (SumFrame A B C)
 has_iso' {A B}:rel A B → count A=count B → Nonempty (A ≅ B)
 nz' : ∀ A:Ob,𝟙 A≠0
 sparse' {A B} (f:A ⟶ B):f≠0 → rel A B
noncomputable instance projection2160L44p1:BsdAux.TypeOf (@Rig.cat) := @Rig.cat
noncomputable instance projection2160L44p2:BsdAux.TypeOf (@Rig.pre) := @Rig.pre
noncomputable instance projection2160L44p3:BsdAux.TypeOf (@Rig.mon) := @Rig.mon
noncomputable instance projection2160L44p4:BsdAux.TypeOf (@Rig.symm) := @Rig.symm
noncomputable instance projection2160L44p5:BsdAux.TypeOf (@Rig.mp) := @Rig.mp
instance:CoeSort Rig Type:=⟨Rig.Ob⟩
variable {G H:Rig} {A B C:G}
def cnt (A:G):ℕ:=G.count A
def Gd (A B:G):Prop:=G.rel A B
lemma cnt_pos (A:G):0<cnt A:=G.pos' A
@[simp] theorem cnt_tensor (A B:G):cnt (A ⊗ B)=cnt A*cnt B:=G.mul' ..
@[simp] theorem cnt_unit (G:Rig):cnt (𝟙_ G.Ob)=1:=G.unit'
lemma cnt_iso (e:A ≅ B):cnt A=cnt B:=G.iso' e
@[simp] theorem rig_id_ne_zero (A:G):𝟙 A≠0:=G.nz' A
lemma gd_of_ne_zero {f:A ⟶ B} (h:f≠0):Gd A B:=G.sparse' f h
namespace Gd
@[simp] theorem refl (A:G):Gd A A:=G.equiv'.refl _
lemma symm (h:Gd A B):Gd B A:=G.equiv'.symm h
lemma trans (h:Gd A B) (h':Gd B C):Gd A C:=G.equiv'.trans h h'
instance:Trans (Gd (G:=G)) Gd Gd:=⟨trans⟩
lemma sum (h:Gd A B) : ∃ C,Nonempty (SumFrame A B C):=by
 obtain ⟨_,_,hs⟩:=G.sum' h
 exact ⟨_,hs⟩
lemma iso (h:Gd A B) (h':cnt A=cnt B):Nonempty (A ≅ B):=G.has_iso' h h'
end Gd
lemma gd_bare (A:G) : ∃ B,Gd A B∧cnt B=1:=G.single' A
lemma gd_iso (e:A ≅ B):Gd A B:=
 gd_of_ne_zero (f:=e.hom) (fun h => rig_id_ne_zero _ (by rw [← e.hom_inv_id,h,zero_comp]))
end H2
namespace SumFrame
open H2
variable {G:Rig} {A B C:G} (s:SumFrame A B C)
include s
lemma gd₁:Gd A C:=
 gd_of_ne_zero (f:=s.inl) (fun h => rig_id_ne_zero _ (by rw [← s.inl_fst,h,zero_comp]))
lemma gd₂:Gd B C:=s.swap.gd₁
lemma gd:Gd A B:=s.gd₁.trans s.gd₂.symm
lemma cnt_eq:cnt C=cnt A+cnt B:=by
 obtain ⟨_,hc,⟨t⟩⟩:=G.sum' s.gd
 exact (cnt_iso (s.bin.iso t.bin)).trans hc
end SumFrame
namespace H2
variable {G H:Rig} {A B C:G}
lemma Gd.map (h:Gd A B) (F:G.Ob ⥤ H.Ob) [F.Additive]:Gd (F.obj A) (F.obj B):=by
 obtain ⟨_,⟨s⟩⟩:=h.sum
 exact (s.image F).gd
lemma Gd.left (h:Gd A B) (X:G):Gd (X ⊗ A) (X ⊗ B):=h.map (tensorLeft X)
lemma Gd.right (h:Gd A B) (X:G):Gd (A ⊗ X) (B ⊗ X):=h.map (tensorRight X)
lemma Gd.tensor (h:Gd A B) {C D:G} (h':Gd C D):Gd (A ⊗ C) (B ⊗ D):=
 (h.right C).trans (h'.left B)
lemma gd_count (A:G) (n:ℕ) (hn:0<n) : ∃ B,Gd A B∧cnt B=n:=by
 induction n with
 | zero => simp at hn
 | succ n ih =>
   by_cases hn':n=0
   · exact hn'.symm ▸ gd_bare A
   obtain ⟨B,bg,bc⟩:=ih (Nat.pos_of_ne_zero hn')
   obtain ⟨C,cg,cc⟩:=gd_bare A
   obtain ⟨_,⟨s⟩⟩:=(bg.symm.trans cg).sum
   exact ⟨_,bg.trans s.gd₁,by rw [s.cnt_eq,bc,cc]⟩
lemma gd_frame (hg:Gd A C) (hg':Gd B C) (h:cnt C=cnt A+cnt B):
  Nonempty (SumFrame A B C):=by
 obtain ⟨_,⟨s⟩⟩:=(hg.trans hg'.symm).sum
 obtain ⟨e⟩:=(s.gd₁.symm.trans hg).iso (s.cnt_eq.trans h.symm)
 exact ⟨s.changePt e⟩
lemma Rig.induction (motive:G → Prop)
  (bare : ∀ A,cnt A=1 → motive A)
  (sum : ∀ {A B C},SumFrame A B C → motive A → motive B → motive C)
  (C:G):motive C:=by
 induction h:cnt C using Nat.strong_induction_on generalizing C with
 | ind n ih =>
   by_cases hu:n=1
   · exact bare _ (h.trans hu)
   have hn:n>1:=by have:=cnt_pos C; omega
   obtain ⟨A,ag,ac⟩:=gd_count C (n-1) (by omega)
   obtain ⟨B,bg,bc⟩:=gd_bare C
   obtain ⟨s⟩:=gd_frame ag.symm bg.symm (by omega)
   exact sum s (ih _ (by omega) A ac) (ih _ hn B bc)
def wt (A:G):ℝ:=cnt A
def share (A B:G):ℝ:=wt A/(wt A+wt B)
lemma wt_pos (A:G):0<wt A:=Nat.cast_pos.mpr (cnt_pos _)
@[simp] theorem wt_unit (G:Rig):wt (𝟙_ G)=1:=by simp [wt]
@[simp] theorem wt_tensor (A B:G):wt (A ⊗ B)=wt A*wt B:=by simp [wt]
lemma wt_iso (e:A ≅ B):wt A=wt B:=by simp [wt,cnt_iso e]
lemma share_pos (A B:G):0<share A B:=
 div_pos (wt_pos _) (add_pos (wt_pos _) (wt_pos _))
@[simp] theorem add_share (A B:G):share A B+share B A=1:=by
 unfold share
 rw [add_comm (wt B), ← add_div,div_self (add_pos (wt_pos _) (wt_pos _)).ne']
lemma share_lt_one (A B:G):share A B<1:=
 (lt_add_of_pos_right _ (share_pos B A)).trans_eq (add_share ..)
@[simp] theorem share_self (A:G):share A A=1/2:=by
 apply (eq_div_iff two_ne_zero).2
 rw [mul_two,add_share]
@[simp] theorem share_tensor_right (A B C:G):share (A ⊗ C) (B ⊗ C)=share A B:=by
 simp [share, ← add_mul,mul_div_mul_right _ _ (wt_pos C).ne']
@[simp] theorem share_tensor_left (A B C:G):share (C ⊗ A) (C ⊗ B)=share A B:=by
 simp [share, ← mul_add,mul_div_mul_left _ _ (wt_pos C).ne']
end H2
section
open CurveBSD.BSD.H2
variable {G H:Rig} {A B C:G}
lemma SumFrame.wt_eq (s:SumFrame A B C):wt C=wt A+wt B:=by
 simp [wt,s.cnt_eq]
end
namespace H2
variable {G H:Rig} {A B C:G}
end H2
section
open CurveBSD.BSD.H2
variable {G H:Rig} {A B C:G}
lemma SumFrame.wt_share (s:SumFrame A B C):wt C*share A B=wt A:=by
 unfold share
 rw [← s.wt_eq,mul_div_cancel₀ _ (wt_pos C).ne']
end
namespace H2
variable {G H:Rig} {A B C:G}
lemma share_map (F:G ⥤ H) [F.Additive] (h:Gd A B):
  share (F.obj A) (F.obj B)=share A B:=by
 obtain ⟨X,hx,hc⟩:=gd_bare A
 have H (Y:G):Gd Y X → wt (F.obj Y)=wt Y*wt (F.obj X):=by
  induction Y using Rig.induction with
  | bare Y hy =>
    intro g
    obtain ⟨e⟩:=g.iso (hy.trans hc.symm)
    rw [wt_iso (F.mapIso e)]
    simp [wt,hy]
  | sum s l r =>
    intro g
    rw [(s.image F).wt_eq,l (s.gd₁.trans g),r (s.gd₂.trans g), ← add_mul, ← s.wt_eq]
 unfold share
 rw [H _ hx,H _ (h.symm.trans hx), ← add_mul]
 exact mul_div_mul_right _ _ (wt_pos _).ne'
end H2
end BSD
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
universe v u w
namespace BSD.H2
noncomputable section
variable {L:Type u} [Category.{v} L] [Preadditive L]
structure Pred (X:L → Type w) [∀ A,PartialOrder (X A)] where
 carry {A B:L} (x:X A) (f:A ⟶ B) (y:X B):Prop
 carry_id {A} {x y:X A}:carry x (𝟙 _) y ↔ x≤y
 comp {A B C} {x:X A} {y:X B} {z:X C} {f g}:
  carry x f y → carry y g z → carry x (f ≫ g) z
 zero {A B} (x:X A) (y:X B):carry x 0 y
 add {A B} {x:X A} {y:X B} {f g}:
  carry x f y → carry x g y → carry x (f+g) y
 neg {A B} {x:X A} {y:X B} {f}:carry x f y → carry x (-f) y
namespace Pred
variable {X:L → Type w} [∀ A,PartialOrder (X A)]
 (P:Pred X)
 {A B C D T:L}
@[simp] theorem rewrite2165L38p1:BsdAux.TypeOf (@carry_id) := @carry_id
@[simp] theorem rewrite2165L38p2:BsdAux.TypeOf (@zero) := @zero
lemma id (x:X A):P.carry x (𝟙 _) x:=by simp
lemma sub {x:X A} {y:X B} {f g}
  (hf:P.carry x f y) (hg:P.carry x g y):
  P.carry x (f-g) y:=by
 rw [sub_eq_add_neg]; exact P.add hf (P.neg hg)
@[simp]
lemma carry_neg {x:X A} {y:X B} {f}:
  P.carry x (-f) y ↔ P.carry x f y:=
 ⟨fun h ↦ by simpa using P.neg h,P.neg⟩
lemma left {x x':X A} {y:X B} {f} (h:x≤x') (hf:P.carry x' f y):
  P.carry x f y:=by
 simpa using P.comp (P.carry_id.mpr h) hf
lemma right {x:X A} {y y':X B} {f} (hf:P.carry x f y) (h:y≤y'):
  P.carry x f y':=by
 simpa using P.comp hf (P.carry_id.mpr h)
structure Trans (x:X A) (e:A ≅ B) (y:X B):Prop where
 hom:P.carry x e.hom y
 inv:P.carry y e.inv x
namespace Trans
variable {P} {x:X A} {e:A ≅ B} {y:X B}
 (h:P.Trans x e y)
include h
lemma symm:P.Trans y e.symm x:=⟨h.inv,h.hom⟩
lemma trans {g:B ≅ C} {z:X C} (h':P.Trans y g z):
  P.Trans x (e ≪≫ g) z:=
 ⟨P.comp h.hom h'.hom,P.comp h'.inv h.inv⟩
lemma carry_from {f:B ⟶ C} {z:X C}:
  P.carry y f z ↔ P.carry x (e.hom ≫ f) z:=
 ⟨P.comp h.hom,fun h' ↦ by simpa using P.comp h.inv h'⟩
lemma carry_into {f:C ⟶ B} {z:X C}:
  P.carry z f y ↔ P.carry z (f ≫ e.inv) x:=
 ⟨fun h' ↦ P.comp h' h.inv,fun h' ↦ by simpa using P.comp h' h.hom⟩
lemma unique {y'} (h':P.Trans x e y'):y=y':=by
 apply le_antisymm
 · simpa using P.comp h.inv h'.hom
 · simpa using P.comp h'.inv h.hom
end Trans
structure Split (s:SumFrame A B T) (x:X A) (y:X B) (z:X T):Prop where
 fst:P.carry z s.fst x
 snd:P.carry z s.snd y
 inl:P.carry x s.inl z
 inr:P.carry y s.inr z
namespace Split
variable {P} {s:SumFrame A B T} {x:X A} {y:X B} {z:X T}
 (h:P.Split s x y z)
include h
lemma swap:P.Split s.swap y x z:=⟨h.snd,h.fst,h.inr,h.inl⟩
lemma carry_from {t:X C} {f:T ⟶ C}:
  P.carry z f t ↔ P.carry x (s.inl ≫ f) t∧P.carry y (s.inr ≫ f) t:=by
 refine ⟨fun hf ↦ ⟨P.comp h.inl hf,P.comp h.inr hf⟩,fun hf ↦ ?_⟩
 rw [← Category.id_comp f, ← s.total]
 simpa only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc] using P.add (P.comp h.fst hf.1) (P.comp h.snd hf.2)
lemma carry_into {t:X C} {f:C ⟶ T}:
  P.carry t f z ↔ P.carry t (f ≫ s.fst) x∧P.carry t (f ≫ s.snd) y:=by
 refine ⟨fun hf ↦ ⟨P.comp hf h.fst,P.comp hf h.snd⟩,fun hf ↦ ?_⟩
 rw [← Category.comp_id f, ← s.total]
 simpa only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc] using P.add (P.comp hf.1 h.inl) (P.comp hf.2 h.inr)
lemma le_iff {x' y' z'} (h':P.Split s x' y' z'):
  z≤z' ↔ x≤x'∧y≤y':=by
 rw [← P.carry_id,h.carry_from,h'.carry_into,h'.carry_into]
 simp
lemma unique {z'} (h':P.Split s x y z'):z=z':=
 le_antisymm ((h.le_iff h').mpr ⟨le_rfl,le_rfl⟩) ((h'.le_iff h).mpr ⟨le_rfl,le_rfl⟩)
end Split
def Push (x:X A) (f:A ⟶ B) (i:X B):Prop:=
 ∀ ⦃C:L⦄ ⦃g:B ⟶ C⦄ ⦃t:X C⦄,P.carry i g t ↔ P.carry x (f ≫ g) t
def Pull (y:X B) (f:A ⟶ B) (k:X A):Prop:=
 ∀ ⦃C:L⦄ ⦃g:C ⟶ A⦄ ⦃t:X C⦄,P.carry t g k ↔ P.carry t (g ≫ f) y
section
variable {P} {x:X A} {f:A ⟶ B} {y:X B} {k:X A} {i:X B}
lemma Push.le_iff (h:P.Push x f i):
  i≤y ↔ P.carry x f y:=by rw [← P.carry_id,h,Category.comp_id]
lemma Push.carry (h:P.Push x f i):P.carry x f i:=h.le_iff.mp le_rfl
lemma Push.unique (h:P.Push x f i) (h':P.Push x f y):i=y:=
 le_antisymm (h.le_iff.mpr h'.carry) (h'.le_iff.mpr h.carry)
end
structure Grade (s:SumFrame A B T) (z:X T) (p:X A) (r:X B):Prop where
 push:P.Push z s.fst p
 pull:P.Pull z s.inr r
structure Sorts (x:X A) (f:A ⟶ B) (y:X B) (k:X A) (i:X B):Prop where
 ker {C:L} {g:C ⟶ A} {t:X C}:
  P.carry t g k ↔ P.carry t g x∧P.carry t (g ≫ f) y
 im {C:L} {g:B ⟶ C} {t:X C}:
  P.carry i g t ↔ P.carry y g t∧P.carry x (f ≫ g) t
variable {P}
lemma sorts_of_grade {x:X A} {f:A ⟶ B} {y:X B} {k i}
  {s:SumFrame B A T} {z z':X T}
  (h:P.Split s y x z)
  (he:P.Trans z (s.swap.shearIso f) z')
  (hg:P.Grade s z' i k):
  P.Sorts x f y k i where
 ker:=by intros; rw [hg.pull,he.carry_into,h.carry_into]; simp [and_comm]
 im:=by intros; rw [hg.push,he.carry_from,h.carry_from]; simp
section
variable {x:X A} {f:A ⟶ B} {y:X B} {k:X A} {i:X B}
 (h:P.Sorts x f y k i)
include h
lemma Sorts.le_ker {t:X A}:
  t≤k ↔ t≤x∧P.carry t f y:=by rw [← P.carry_id,h.ker]; simp
lemma Sorts.im_le {t:X B}:
  i≤t ↔ y≤t∧P.carry x f t:=by rw [← P.carry_id,h.im]; simp
lemma Sorts.unique {k' i'} (h':P.Sorts x f y k' i'):k=k'∧i=i':=
 ⟨le_antisymm (h'.le_ker.mpr (h.le_ker.mp le_rfl)) (h.le_ker.mpr (h'.le_ker.mp le_rfl)),
  le_antisymm (h.im_le.mpr (h'.im_le.mp le_rfl)) (h'.im_le.mpr (h.im_le.mp le_rfl))⟩
end
section
variable {x y k i:X A} (h:P.Sorts x (𝟙 _) y k i)
include h
lemma Sorts.le_inf {t:X A}:t≤k ↔ t≤x∧t≤y:=h.le_ker.trans (by simp)
lemma Sorts.sup_le {t:X A}:i≤t ↔ x≤t∧y≤t:=h.im_le.trans (by simp [and_comm])
end
abbrev lattice (h : ∀ x y:X A, ∃ k i,P.Sorts x (𝟙 _) y k i):
  Lattice (X A) where
 inf x y:=(h x y).choose
 sup x y:=(h x y).choose_spec.choose
 inf_le_left x y:=((h x y).choose_spec.choose_spec.le_inf.mp le_rfl).1
 inf_le_right x y:=((h x y).choose_spec.choose_spec.le_inf.mp le_rfl).2
 le_inf _ x y h₁ h₂:=(h x y).choose_spec.choose_spec.le_inf.mpr ⟨h₁,h₂⟩
 le_sup_left x y:=((h x y).choose_spec.choose_spec.sup_le.mp le_rfl).1
 le_sup_right x y:=((h x y).choose_spec.choose_spec.sup_le.mp le_rfl).2
 sup_le x y _ h₁ h₂:=(h x y).choose_spec.choose_spec.sup_le.mpr ⟨h₁,h₂⟩
section Reindex
variable {L':Type*} [Category L'] [Preadditive L']
 {X':L' → Type*} [∀ A,PartialOrder (X' A)]
 (P) (F:L' ⥤ L) [F.Additive] (u : ∀ A,X' A ↪o X (F.obj A))
def reindex:Pred X' where
 carry x f y:=P.carry (u _ x) (F.map f) (u _ y)
 carry_id:=by simp
 comp h₁ h₂:=by simpa using P.comp h₁ h₂
 zero:=by simp
 add h₁ h₂:=by simpa using P.add h₁ h₂
 neg h:=by simpa using P.neg h
variable {P F u} {A' B' T':L'}
lemma Trans.reindex {x:X' A'} {y:X' B'} {e:A' ≅ B'}
  (h:P.Trans (u _ x) (F.mapIso e) (u _ y)):
  (P.reindex F u).Trans x e y:=⟨h.hom,h.inv⟩
lemma Split.reindex {s:SumFrame A' B' T'} {x y z}
  (h:P.Split (s.image F) (u _ x) (u _ y) (u _ z)):
  (P.reindex F u).Split s x y z:=⟨h.fst,h.snd,h.inl,h.inr⟩
lemma Sorts.reindex {x} {f:A' ⟶ B'} {y k i}
  (h:P.Sorts (u _ x) (F.map f) (u _ y) (u _ k) (u _ i)):
  (P.reindex F u).Sorts x f y k i where
 ker:=by intros; simp only [Pred.reindex,Functor.map_comp,h.ker]
 im:=by intros; simp only [Pred.reindex,Functor.map_comp,h.im]
end Reindex
variable (P)
def Sums:Prop:=
 ∀ ⦃A B⦄ (x:X A) (y:X B), ∃ (T:L) (s:SumFrame A B T) (z:X T),P.Split s x y z
variable [∀ A,BoundedOrder (X A)]
structure Bounded:Prop where
 bot {A B:L} (f:A ⟶ B) (y:X B):P.carry ⊥ f y
 top {A B:L} (x:X A) (f:A ⟶ B):P.carry x f ⊤
variable {P}
lemma Sorts.push (hP:P.Bounded) {x:X A} {f:A ⟶ B} {k i}
  (h:P.Sorts x f ⊥ k i):P.Push x f i:=by
 intro _ _ _
 rw [h.im,and_iff_right (hP.bot ..)]
end Pred
end
end BSD.H2
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits MonoidalCategory
namespace BSD.H2.Pred
variable {C D:Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
 {X:C → Type*} [∀ A,PartialOrder (X A)]
 {Y:D → Type*} [∀ A,PartialOrder (Y A)]
 (P:Pred X) (Q:Pred Y)
 {A B A' B' T T':C}
lemma trans_refl (x:X A):P.Trans x (Iso.refl _) x:=⟨P.id x,P.id x⟩
variable {P} in
lemma Split.trans {s:SumFrame A B T} {t:SumFrame A' B' T'}
  {x y z x' y' z'} {i:A ≅ A'} {j:B ≅ B'}
  (h:P.Split s x y z) (k:P.Split t x' y' z')
  (hi:P.Trans x i x') (hj:P.Trans y j y'):
  P.Trans z (s.mapIso t i j) z' where
 hom:=by
  rw [h.carry_from,SumFrame.inl_mapIso_hom,SumFrame.inr_mapIso_hom]
  exact ⟨P.comp hi.hom k.inl,P.comp hj.hom k.inr⟩
 inv:=by
  rw [k.carry_from,SumFrame.inl_mapIso_inv,SumFrame.inr_mapIso_inv]
  exact ⟨P.comp hi.inv h.inl,P.comp hj.inv h.inr⟩
structure Flexible:Prop where
 trans {A B:C} (i:A ≅ B) (x:X A) : ∃ y,P.Trans x i y
 split {A B T:C} (s:SumFrame A B T) (x:X A) (y:X B) : ∃ z,P.Split s x y z
def Clear (s:SumFrame A B T):Prop := ∀ z:X T, ∃ x y,P.Split s x y z
variable (J:C ⥤ D)
structure Extends where
 app {A:C}:X A ≃o Y (J.obj A)
 carry {A B:C} (x:X A) (f:A ⟶ B) (y:X B):
  Q.carry (app x) (J.map f) (app y) ↔ P.carry x f y
namespace Extends
variable {P Q J} (e:Extends P Q J)
lemma trans {x:X A} {i:A ≅ B} {y} (h:P.Trans x i y):
  Q.Trans (e.app x) (J.mapIso i) (e.app y):=
 ⟨(e.carry ..).mpr h.hom,(e.carry ..).mpr h.inv⟩
end Extends
variable [MonoidalCategory C]
structure Product where
 mul {A B:C}:X A → X B → X (A ⊗ B)
 carry {A B A' B':C} {x:X A} {x':X A'} {y:X B} {y':X B'} {f g}:
  P.carry x f x' → P.carry y g y' → P.carry (mul x y) (f ⊗ₘ g) (mul x' y')
namespace Product
variable {P} (m:P.Product)
lemma carry_left {y:X B} {y':X B'} (x:X A) {f} (h:P.carry y f y'):
  P.carry (m.mul x y) (A ◁ f) (m.mul x y'):=by simpa using m.carry (P.id x) h
lemma carry_right {x:X A} {x':X A'} {f} (h:P.carry x f x') (y:X B):
  P.carry (m.mul x y) (f ▷ B) (m.mul x' y):=by simpa using m.carry h (P.id y)
lemma trans_left {j:B ≅ B'} {y y'} (x:X A) (k:P.Trans y j y'):
  P.Trans (m.mul x y) (whiskerLeftIso A j) (m.mul x y'):=
 ⟨m.carry_left x k.hom,m.carry_left x k.inv⟩
lemma trans_right {i:A ≅ A'} {x x'} (h:P.Trans x i x') (y:X B):
  P.Trans (m.mul x y) (whiskerRightIso i B) (m.mul x' y):=
 ⟨m.carry_right h.hom y,m.carry_right h.inv y⟩
variable [MonoidalPreadditive C]
lemma left {s:SumFrame A B T} {x y z} (w:X T') (h:P.Split s x y z):
  P.Split (s.left _) (m.mul w x) (m.mul w y) (m.mul w z):=
 ⟨m.carry_left w h.fst,m.carry_left w h.snd,m.carry_left w h.inl,m.carry_left w h.inr⟩
lemma right {s:SumFrame A B T} {x y z} (h:P.Split s x y z) (w:X T'):
  P.Split (s.right _) (m.mul x w) (m.mul y w) (m.mul z w):=
 ⟨m.carry_right h.fst w,m.carry_right h.snd w,m.carry_right h.inl w,m.carry_right h.inr w⟩
end Product
structure Tensor [BraidedCategory C] extends P.Product where
 one:X (𝟙_ C)
 unit {A:C} (x:X A):P.Trans (mul x one) (ρ_ _) x
 assoc {A B T:C} (x:X A) (y:X B) (z:X T):
  P.Trans (mul (mul x y) z) (α_ _ _ _) (mul x (mul y z))
 braid {A B:C} (x:X A) (y:X B):P.Trans (mul x y) (β_ _ _) (mul y x)
variable {P Q J}
lemma Tensor.unit' [BraidedCategory C] (m:P.Tensor) (x:X A):
  P.Trans (m.mul m.one x) (λ_ _) x:=by
 convert (m.braid _ _).trans (m.unit x)
 ext
 simp
variable [MonoidalCategory D]
namespace Extends
variable (e:Extends P Q J)
open Functor.Monoidal
def ProductCompat [J.Monoidal] (m:P.Product) (n:Q.Product):Prop:=
 ∀ ⦃A B:C⦄ (x:X A) (y:X B),
  Q.Trans (n.mul (e.app x) (e.app y)) (μIso J A B) (e.app (m.mul x y))
structure Compat [BraidedCategory C] [BraidedCategory D] [J.Monoidal]
  (m:P.Tensor) (n:Q.Tensor):Prop where
 unit:Q.Trans n.one (εIso J) (e.app m.one)
 mul:e.ProductCompat m.toProduct n.toProduct
def Generates:Prop:=
 ∀ r : ∀ U,Y U → Prop,
  (∀ {A} (x:X A),r _ (e.app x)) →
  (∀ {U V W} (s:SumFrame U V W) {u v w},Q.Split s u v w →
   r U u → r V v → r W w) →
  ∀ U u,r U u
variable {U V W:D}
section Products
variable [J.Monoidal] (m:P.Product)
def Universal (u:Y U) (v:Y V) (c:Y (U ⊗ V)):Prop:=
 ∀ ⦃W⦄ (f:U ⊗ V ⟶ W) (w:Y W),Q.carry c f w ↔
  ∀ ⦃A B:C⦄ ⦃x:X A⦄ ⦃y:X B⦄ ⦃g h⦄,
   Q.carry (e.app x) g u → Q.carry (e.app y) h v →
   Q.carry (e.app (m.mul x y)) ((μIso J A B).inv ≫ (g ⊗ₘ h) ≫ f) w
namespace Universal
variable {e m}
lemma unique {u:Y U} {v:Y V} {c c'}
  (hc:e.Universal m u v c) (hc':e.Universal m u v c'):c=c':=by
 apply le_antisymm
 · rw [← Q.carry_id,hc, ← hc',Q.carry_id]
 · rw [← Q.carry_id,hc', ← hc,Q.carry_id]
lemma carry {U' V':D} {u:Y U} {v:Y V} {u':Y U'} {v':Y V'}
  {c c' i j} (h:e.Universal m u v c) (h':e.Universal m u' v' c')
  (hi:Q.carry u i u') (hj:Q.carry v j v'):Q.carry c (i ⊗ₘ j) c':=by
 rw [h]
 intro _ _ _ _ _ _ a b
 simpa only [tensorHom_comp_tensorHom,Category.comp_id] using
  (h' _ _).mp (Q.id c') (Q.comp a hi) (Q.comp b hj)
lemma single [J.Full] {x:X A} {y:X B} {c}
  (t:Q.Trans c (μIso J A B) (e.app (m.mul x y))):
  e.Universal m (e.app x) (e.app y) c:=by
 intro W f w
 rw [t.symm.carry_from]
 constructor
 · intro h _ _ _ _ g k a b
   obtain ⟨g,rfl⟩:=J.map_surjective g
   obtain ⟨k,rfl⟩:=J.map_surjective k
   simpa using Q.comp ((e.carry ..).mpr (m.carry ((e.carry ..).mp a) ((e.carry ..).mp b))) h
 · intro h
   simpa using h (Q.id _) (Q.id _)
variable [MonoidalPreadditive D] {T:D} {s:SumFrame U V T} {u v z}
lemma right {w:Y W} {a b c} (hu:e.Universal m u w a) (hv:e.Universal m v w b)
  (hz:Q.Split s u v z) (hc:Q.Split (s.right _) a b c):
  e.Universal m z w c:=by
 intro _ f _
 rw [hc.carry_from,hu,hv,SumFrame.right_inl,SumFrame.right_inr]
 constructor
 · rintro ⟨h,k⟩ _ _ _ _ i _ hi hj
   rw [← Category.comp_id i, ← s.total,Preadditive.comp_add,
    MonoidalPreadditive.add_tensor,Preadditive.add_comp,Preadditive.comp_add]
   apply Q.add
   · simpa only [← tensorHom_id,tensorHom_comp_tensorHom_assoc,Category.assoc,Category.comp_id]
      using h (Q.comp hi hz.fst) hj
   · simpa only [← tensorHom_id,tensorHom_comp_tensorHom_assoc,Category.assoc,Category.comp_id]
      using k (Q.comp hi hz.snd) hj
 · intro h
   constructor
   · intro _ _ _ _ _ _ hi hj
     simpa only [← tensorHom_id,tensorHom_comp_tensorHom_assoc,Category.comp_id]
      using h (Q.comp hi hz.inl) hj
   · intro _ _ _ _ _ _ hi hj
     simpa only [← tensorHom_id,tensorHom_comp_tensorHom_assoc,Category.comp_id]
      using h (Q.comp hi hz.inr) hj
lemma left {w:Y W} {a b c} (hu:e.Universal m w u a) (hv:e.Universal m w v b)
  (hz:Q.Split s u v z) (hc:Q.Split (s.left _) a b c):
  e.Universal m w z c:=by
 intro _ f _
 rw [hc.carry_from,hu,hv,SumFrame.left_inl,SumFrame.left_inr]
 constructor
 · rintro ⟨h,k⟩ _ _ _ _ _ i hi hj
   rw [← Category.comp_id i, ← s.total,Preadditive.comp_add,
    MonoidalPreadditive.tensor_add,Preadditive.add_comp,Preadditive.comp_add]
   apply Q.add
   · simpa only [← id_tensorHom,tensorHom_comp_tensorHom_assoc,Category.assoc,Category.comp_id]
      using h hi (Q.comp hj hz.fst)
   · simpa only [← id_tensorHom,tensorHom_comp_tensorHom_assoc,Category.assoc,Category.comp_id]
      using k hi (Q.comp hj hz.snd)
 · intro h
   constructor
   · intro _ _ _ _ _ _ hi hj
     simpa only [← id_tensorHom,tensorHom_comp_tensorHom_assoc,Category.comp_id]
      using h hi (Q.comp hj hz.inl)
   · intro _ _ _ _ _ _ hi hj
     simpa only [← id_tensorHom,tensorHom_comp_tensorHom_assoc,Category.comp_id]
      using h hi (Q.comp hj hz.inr)
end Universal
variable {e} [MonoidalPreadditive D] [J.Full]
lemma exists_product (g:e.Generates) (q:Q.Flexible):
  ∃ n,e.ProductCompat m n:=by
 have p (U V) (u:Y U) (v:Y V) : ∃ c,e.Universal m u v c:=by
  revert U u
  refine g _ ?_ ?_
  · intro A x
    revert V v
    refine g _ ?_ ?_
    · intro B y
      obtain ⟨_,h⟩:=q.trans (μIso J A B).symm (e.app (m.mul x y))
      exact ⟨_, .single h.symm⟩
    · rintro _ _ _ s _ _ _ h ⟨a,ha⟩ ⟨b,hb⟩
      obtain ⟨_,t⟩:=q.split (s.left _) a b
      exact ⟨_,ha.left hb h t⟩
  · rintro _ _ _ s _ _ _ h ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨_,t⟩:=q.split (s.right _) a b
    exact ⟨_,ha.right hb h t⟩
 choose c hc using p
 refine ⟨⟨c _ _,(hc ..).carry (hc ..)⟩, ?_⟩
 intro A B x y
 change Q.Trans (c _ _ _ _) _ _
 obtain ⟨_,h⟩:=q.trans (μIso J A B).symm (e.app (m.mul x y))
 rw [(hc ..).unique (.single h.symm)]
 exact h.symm
end Products
variable {e} [MonoidalPreadditive D] [BraidedCategory C] [BraidedCategory D] [J.Braided]
 {m:P.Tensor} {n:Q.Product}
 (h:e.ProductCompat m.toProduct n) (g:e.Generates)
include h g
lemma ProductCompat.unit {o} (t:Q.Trans o (εIso J) (e.app m.one))
  (U:D) (u:Y U):Q.Trans (n.mul u o) (ρ_ _) u:=by
 revert U u
 refine g _ ?_ ?_
 · intro A x
   convert (n.trans_left _ t).trans ((h x _).trans (e.trans (m.unit x)))
   ext
   simp
 · rintro _ _ _ s _ _ _ r a b
   simpa only [SumFrame.rightUnitor] using (n.right r o).trans r a b
lemma ProductCompat.braid (U V:D) (u:Y U) (v:Y V):
  Q.Trans (n.mul u v) (β_ _ _) (n.mul v u):=by
 revert U u
 refine g _ ?_ ?_
 · intro A x
   revert V v
   refine g _ ?_ ?_
   · intro B y
     convert (h x y).trans ((e.trans (m.braid x y)).trans (h y x).symm)
     ext
     simp
   · rintro _ _ _ s _ _ _ r a b
     simpa only [SumFrame.braid] using (n.left _ r).trans (n.right r _) a b
 · rintro _ _ _ s _ _ _ r a b
   simpa only [SumFrame.braid'] using (n.right r _).trans (n.left _ r) a b
lemma ProductCompat.assoc (U V W:D) (u:Y U) (v:Y V) (w:Y W):
  Q.Trans (n.mul (n.mul u v) w) (α_ _ _ _) (n.mul u (n.mul v w)):=by
 revert U u
 refine g _ ?_ ?_
 · intro A x
   revert V v
   refine g _ ?_ ?_
   · intro B y
     revert W w
     refine g _ ?_ ?_
     · intro T z
       convert ((n.trans_right (h x y) _).trans (h _ z)).trans
        ((e.trans (m.assoc x y z)).trans ((n.trans_left _ (h y z)).trans (h x _)).symm)
       ext
       simp
     · rintro _ _ _ s _ _ _ r a b
       simpa only [SumFrame.left_left] using (n.left _ r).trans (n.left _ (n.left _ r)) a b
   · rintro _ _ _ s _ _ _ r a b
     simpa only [SumFrame.right_left] using
      (n.right (n.left _ r) _).trans (n.left _ (n.right r _)) a b
 · rintro _ _ _ s _ _ _ r a b
   simpa only [SumFrame.right_right] using (n.right (n.right r _) _).trans (n.right r _) a b
omit h g in
lemma Generates.tensor [J.Full] (g:e.Generates) (q:Q.Flexible) (m:P.Tensor):
  ∃ t,e.Compat m t:=by
 obtain ⟨n,p⟩:=exists_product m.toProduct g q
 obtain ⟨o,t⟩:=q.trans (εIso J).symm (e.app m.one)
 exact ⟨⟨n,o,p.unit g t.symm _,p.assoc g _ _ _,p.braid g _ _⟩,t.symm,p⟩
end Extends
end BSD.H2.Pred
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory Limits
namespace BSD.H2
def gradeSetoid (G:Rig):Setoid G:=⟨Gd,G.equiv'⟩
def Grade (G:Rig):Type:=Quotient (gradeSetoid G)
variable {G:Rig} {A B:G}
def deg (A:G):Grade G:=Quotient.mk (gradeSetoid G) A
lemma deg_surjective:Function.Surjective (deg (G:=G)):=Quotient.mk_surjective
lemma deg_eq:deg A=deg B ↔ Gd A B:=Quotient.eq
lemma deg_iso (e:A ≅ B):deg A=deg B:=deg_eq.mpr (gd_iso e)
instance:One (Grade G):=⟨deg (𝟙_ G.Ob)⟩
instance:Mul (Grade G) where
 mul g g':=Quotient.liftOn₂ g g' (fun A B => deg (A ⊗ B)) (fun _ _ _ _ h k => deg_eq.mpr (Gd.tensor h k))
@[simp] lemma deg_unit (G:Rig):deg (𝟙_ G.Ob)=1:=rfl
@[simp] lemma deg_tensor (A B:G):deg (A ⊗ B)=deg A*deg B:=rfl
instance:CommMonoid (Grade G) where
 one_mul g:=by
  obtain ⟨A,rfl⟩:=deg_surjective g
  exact deg_iso (λ_ A)
 mul_one g:=by
  obtain ⟨A,rfl⟩:=deg_surjective g
  exact deg_iso (ρ_ A)
 mul_assoc g h i:=by
  obtain ⟨A,rfl⟩:=deg_surjective g
  obtain ⟨B,rfl⟩:=deg_surjective h
  obtain ⟨C,rfl⟩:=deg_surjective i
  exact deg_iso (α_ A B C)
 mul_comm g h:=by
  obtain ⟨A,rfl⟩:=deg_surjective g
  obtain ⟨B,rfl⟩:=deg_surjective h
  exact deg_iso (β_ A B)
def hasGrade (g:Grade G):ObjectProperty G:=
 fun A => deg A=g
abbrev Fiber (g:Grade G):=(hasGrade g).FullSubcategory
namespace Fiber
abbrev ι (g:Grade G):Fiber g ⥤ G:=(hasGrade g).ι
variable {g:Grade G}
lemma deg_obj (X:Fiber g):deg X.obj=g:=X.property
lemma gd (X Y:Fiber g):Gd X.obj Y.obj:=deg_eq.mp ((deg_obj X).trans (deg_obj Y).symm)
abbrev of (A:G):Fiber (deg A):=⟨A,rfl⟩
instance (g:Grade G):Nonempty (Fiber g):=by
 obtain ⟨A,rfl⟩:=deg_surjective g
 exact ⟨of A⟩
def liftFrame {X Y Z:Fiber g} (s:SumFrame X.obj Y.obj Z.obj):SumFrame X Y Z where
 fst:=⟨s.fst⟩
 snd:=⟨s.snd⟩
 inl:=⟨s.inl⟩
 inr:=⟨s.inr⟩
 inl_fst:=(ι _).map_injective s.inl_fst
 inl_snd:=(ι _).map_injective s.inl_snd
 inr_fst:=(ι _).map_injective s.inr_fst
 inr_snd:=(ι _).map_injective s.inr_snd
 total:=(ι _).map_injective s.total
lemma frame (X Y:Fiber g) : ∃ Z,Nonempty (SumFrame X Y Z):=by
 obtain ⟨A,⟨s⟩⟩:=(gd X Y).sum
 exact ⟨⟨A,(deg_eq.mpr s.gd₁.symm).trans (deg_obj X)⟩,⟨liftFrame s⟩⟩
instance (g:Grade G):HasBinaryBiproducts (Fiber g):=by
 constructor
 intro X Y
 obtain ⟨_,⟨s⟩⟩:=frame X Y
 exact s.bin.hasBinaryBiproduct
end Fiber
end BSD.H2
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H2.AR
open MeasureTheory Set Filter Topology
private noncomputable def twist (μ:Measure (ℝ×ℝ)) (b:ℝ) (z:ℂ):ℂ:=
 ∫ x,Complex.exp (z*x.1+(b*x.2:ℂ)*Complex.I) ∂μ
private lemma diff_twist {μ:Measure (ℝ×ℝ)}
  (he : ∀ t:ℝ,Integrable (fun x => Real.exp (t*x.1)) μ)
  (b:ℝ):Differentiable ℂ (twist μ b):=by
 let F (z:ℂ) (x:ℝ×ℝ):=Complex.exp (z*x.1+(b*x.2:ℂ)*Complex.I)
 have e (z:ℂ) (x:ℝ×ℝ) : ‖F z x‖ = Real.exp (z.re*x.1):=by
  simp [F,Complex.norm_exp]
 intro z
 have hn:Complex.re ⁻¹' Ioo (z.re-1) (z.re+1)∈𝓝 z:=
  Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F:=F) (F':=fun z x => F z x*x.1)
  hn (.of_forall fun _ => by unfold F; fun_prop) ?_ (by unfold F; fun_prop) ?_
  ((he (z.re-2)).add (he (z.re+2))) ?_).2.differentiableAt
 · exact (he z.re).mono' (by unfold F; fun_prop) (.of_forall fun x => (e z x).le)
 · refine .of_forall fun x w ⟨hw,kw⟩ => ?_
   rw [norm_mul,e,Complex.norm_real,Real.norm_eq_abs]
   calc
    _≤Real.exp (w.re*x.1)*Real.exp |x.1| := by
     gcongr
     linarith [Real.add_one_le_exp |x.1|]
    _≤_:=by
     rw [← Real.exp_add]
     rcases le_total 0 x.1 with h|h
     · rw [abs_of_nonneg h]
       refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
       nlinarith
     · rw [abs_of_nonpos h]
       refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
       nlinarith
 · refine .of_forall fun x w _ => ?_
   dsimp [F]
   simpa only [one_mul] using (((hasDerivAt_id' w).mul_const (x.1:ℂ)).add_const
    ((b*x.2:ℂ)*Complex.I)).cexp
lemma planar_ext {μ ν:Measure (ℝ×ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (he : ∀ t:ℝ,Integrable (fun x => Real.exp (t*x.1)) μ)
  (he' : ∀ t:ℝ,Integrable (fun x => Real.exp (t*x.1)) ν)
  (h : ∀ a b:ℝ,0≤a → 0≤b →
   μ.map (fun x => a*x.1+b*x.2)=ν.map (fun x => a*x.1+b*x.2)):
  μ=ν:=by
 let G (ρ:Measure (ℝ×ℝ)) (b a:ℝ):=
  ∫ x,Complex.exp ((a*x.1+b*x.2:ℝ)*Complex.I) ∂ρ
 have hG (ρ:Measure (ℝ×ℝ))
   (hk : ∀ t:ℝ,Integrable (fun x => Real.exp (t*x.1)) ρ) (b:ℝ):
   AnalyticOnNhd ℝ (G ρ b) univ:=by
  have e:G ρ b=twist ρ b∘(fun a:ℝ => a*Complex.I):=by
   funext a
   simp only [G,Function.comp_apply,twist]
   refine integral_congr_ae (.of_forall fun x => ?_)
   dsimp
   push_cast
   ring_nf
  rw [e]
  intro a _
  refine ((diff_twist hk b).analyticAt _).restrictScalars.comp ?_
  exact (Complex.ofRealCLM.analyticAt a).mul analyticAt_const
 let p (a b:ℝ) (x:ℝ×ℝ):=a*x.1+b*x.2
 have e (a b:ℝ) (m:μ.map (p a b)=ν.map (p a b)):
   G μ b a=G ν b a:=by
  have hm:=congrArg (fun ρ => ∫ t:ℝ,Complex.exp (t*Complex.I) ∂ρ) m
  unfold p at hm
  rw [integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)] at hm
  exact hm
 have k (b:ℝ):G μ b=G ν b:=by
  rcases le_total 0 b with hb|hb
  · refine (hG μ he b).eq_of_eventuallyEq (z₀:=(1:ℝ)) (hG ν he' b) ?_
    filter_upwards [Ici_mem_nhds zero_lt_one] with a ha
    exact e a b (h _ _ ha hb)
  · refine (hG μ he b).eq_of_eventuallyEq (z₀:=(-1:ℝ)) (hG ν he' b) ?_
    filter_upwards [Iic_mem_nhds (by norm_num:(-1:ℝ)<0)] with a ha
    apply e
    have q:p a b=Neg.neg∘p (-a) (-b):=by funext x; simp [p,add_comm]
    rw [q, ← Measure.map_map (by fun_prop) (by unfold p; fun_prop),
     ← Measure.map_map (by fun_prop) (by unfold p; fun_prop)]
    rw [show μ.map (p (-a) (-b))=_ from h _ _ (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)]
 refine Measure.ext_of_charFunDual (funext fun L => ?_)
 rw [charFunDual_apply,charFunDual_apply]
 have el (x:ℝ×ℝ):L x=L (1,0)*x.1+L (0,1)*x.2:=by
  conv_lhs => rw [show x=x.1•((1,0):ℝ×ℝ)+x.2•((0,1):ℝ×ℝ) by ext <;> simp]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring
 rw [funext el]
 exact congrFun (k _) _
end CurveBSD.BSD.H2.AR
end
end
