import Conjectures.Goldbach.Bsd386Dispersion.Volume013
import Conjectures.Goldbach.Bsd386Dispersion.Volume016
import Conjectures.Goldbach.Bsd386Dispersion.Volume027
import Conjectures.Goldbach.Bsd386Dispersion.Volume030
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.GroupTheory.CosetCover
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
Copyright (c) 2020 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
noncomputable section
section
open Filter
namespace CurveBSD
namespace BSD.Common.ArtinRep
open Complex
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K] [Places K] (A:ArtinRep K)
lemma euler_degree (v:FPlace K):(A.euler v).natDegree≤A.dim:=
 frobPoly_natDegree_le ..
lemma euler_root (v:FPlace K) {x:ℂ} (hx:x∈(A.euler v).roots):
  ‖x‖ = 1:=by
 let:=A.finite_image
 let n:=Nat.card A.Image
 have hn:n≠0:=Nat.card_pos.ne'
 have hg (g:GalAbs K):A.ρ (g^n)=1:=by
  change A.faithful ((g:A.Image)^Nat.card A.Image)=1
  rw [pow_card_eq_one',map_one]
 have h:frobOp false A.ρ v^n=1:=by
  rw [frobOp, ← map_pow]
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change A.ρ ((v.frob false:GalAbs K)^n) y=y
  rw [hg]; rfl
 rw [euler,frobPoly_eq] at hx
 have he:x^n∈(frobOp false A.ρ v^n).charpoly.roots:=by
  rw [roots_charpoly_pow]
  exact Multiset.mem_map.mpr ⟨_,hx,rfl⟩
 rw [h,LinearMap.charpoly_one] at he
 have hz:=Polynomial.isRoot_of_mem_roots he
 rw [Polynomial.IsRoot.def,Polynomial.eval_pow,Polynomial.eval_sub,
  Polynomial.eval_X,Polynomial.eval_one] at hz
 exact norm_eq_one_of_pow_eq_one (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)) hn
lemma euler_good:A.euler.Good 0 where
 monic v:=frobPoly_monic ..
 degree_bdd:=⟨_,A.euler_degree⟩
 root_le v x hx:=by simp [A.euler_root v hx]
variable {s:ℂ}
lemma euler_ne (hs:1<s.re):A.euler.L s≠0:=
 A.euler_good.L_ne_zero (by simpa)
lemma euler_relation_of_tr {ι:Type*} [Fintype ι] (B:ι → ArtinRep K) (c:ι → ℤ)
  (h : ∀ v n,A.euler.tr v n = ∑ i,(c i:ℂ)*(B i).euler.tr v n)
  (hs:1<s.re):
  A.euler.L s = ∏ i,(B i).euler.L s^c i:=by
 have hs':0+1<s.re:=by simpa
 have he:A.euler.logL s = ∑ i,(c i:ℂ)*(B i).euler.logL s:=by
  apply (A.euler_good.hasSum_logTerm hs').unique
  refine (hasSum_sum fun i (_:i∈Finset.univ) =>
   ((B i).euler_good.hasSum_logTerm hs').mul_left (c i:ℂ)).congr_fun ?_
  rintro ⟨v,n⟩
  simp [Euler.logTerm,h,Finset.sum_mul,Finset.sum_div,mul_assoc,mul_div_assoc]
 rw [← A.euler_good.exp_logL hs',he,exp_sum]
 exact Finset.prod_congr rfl fun i _ => by rw [exp_int_mul,(B i).euler_good.exp_logL hs']
lemma euler_conj_of_tr (B:ArtinRep K)
  (h : ∀ v n,A.euler.tr v n=conj (B.euler.tr v n))
  (hs:1<s.re):
  A.euler.L s=conj (B.euler.L (conj s)):=by
 rw [← A.euler_good.exp_logL (by simpa), ← B.euler_good.exp_logL (by simpa), ← exp_conj]
 apply congrArg Complex.exp
 simp [Euler.logL,Euler.logLocal,Euler.logTerm,h,conj_tsum,Euler.conj_q_cpow]
open Polynomial
private lemma triv_aux (v:FPlace K):
  (triv K).euler v=(1:Module.End ℂ ℂ).charpoly:=
 frobPoly_unramified _ (triv K).ρ v (fun _ _ => rfl)
lemma triv_euler (v:FPlace K):(triv K).euler v=X-C 1:=by
 simp [triv_aux,LinearMap.charpoly_one]
lemma triv_D (v:FPlace K) (s:ℂ):
  (triv K).euler.D v s=1-(v.q:ℂ)^(-s):=by
 rw [Euler.D,triv_euler,Euler.reverse_X_sub_C,Euler.q_fPlace]
 simp
lemma triv_tr (v:FPlace K) (n:ℕ):(triv K).euler.tr v n=1:=by
 rw [Euler.tr_eq_trace (triv_aux v)]
 simp [LinearMap.trace_one]
private lemma term_eq (v:FPlace K) (n:ℕ) (z:ℂ):
  (triv K).euler.logTerm v n z =
  exp (-((n+1)*Real.log v.q*z)) / ↑(n+1):=by
 rw [Euler.logTerm,triv_tr,one_mul,Euler.q_cpow,Euler.q_fPlace, ← exp_nat_mul]
 push_cast
 ring_nf
private lemma term_re (v:FPlace K) (n:ℕ) (z:ℂ):
  ((triv K).euler.logTerm v n z).re =
   Real.exp (-(↑(n+1)*Real.log v.q*z.re)) *
   Real.cos (-(↑(n+1)*Real.log v.q*z.im)) / ↑(n+1):=by
 rw [term_eq,div_natCast_re]
 generalize Real.log _=L
 simp [exp_re]
private lemma cos_aux {a b:ℝ} (ha:0≤a) (hb:0≤b) (t r:ℝ):
  0≤3*(a/b)+4*(a*Real.cos (r*t)/b)+a*Real.cos (r*(2*t))/b:=by
 rw [mul_left_comm r,Real.cos_two_mul]
 refine (mul_nonneg (div_nonneg ha hb) (show 0≤2*(Real.cos (r*t)+1)^2 by positivity)).trans_eq ?_
 ring
lemma triv_norm_L {x:ℝ} (hx:1<x):
  ↑‖(triv K).euler.L x‖ = (triv K).euler.L x:=by
 have g:=(triv K).euler_good
 have h:=hasSum_im <| g.hasSum_logTerm (z:=x) (by simpa)
 have hz:((triv K).euler.logL x).im=0:=by
  rw [← h.tsum_eq]
  refine (tsum_congr (g:=fun _ => 0) ?_).trans tsum_zero
  rintro ⟨v,n⟩
  rw [term_eq,div_natCast_im]
  generalize Real.log _=L
  simp [exp_im]
 rw [← g.exp_logL (by simpa),norm_exp,ofReal_exp]
 congr 1; apply Complex.ext <;> simp [hz]
lemma triv_mertens (K:Type) [Field K] [NumberField K] [Places K]
  {x:ℝ} (hx:1<x) (t:ℝ):
  let L:=(triv K).euler.L
  1≤(L x).re^3 * ‖L (x+I*t)‖ ^ 4 * ‖L (x+I*(2*t))‖ := by
 have g:=(triv K).euler_good
 have h (z:ℂ) (hz:z.re=x):=hasSum_re <| g.hasSum_logTerm (z:=z) (by simpa [hz])
 have hs:=(((h x rfl).mul_left 3).add ((h (x+I*t) (by simp)).mul_left 4)).add
  (h (x+I*(2*t)) (by simp))
 dsimp only
 rw [← triv_norm_L hx,ofReal_re]
 rw [← g.exp_logL (by simpa), ← g.exp_logL (by simpa), ← g.exp_logL (by simpa)]
 simp only [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
 push_cast
 rw [Real.one_le_exp_iff, ← hs.tsum_eq]
 apply tsum_nonneg
 rintro ⟨v,n⟩
 simp [term_re]
 exact cos_aux (Real.exp_pos _).le (by positivity) _ _
end BSD.Common.ArtinRep
namespace BSD.P1.MFunc
open Filter Topology Complex Common.ArtinRep
lemma mertens_boundary (K:Type) [Field K] [NumberField K] [Places K]
  (f:MFunc) (h : ∀ z,1<z.re → f z=(triv K).euler.L z)
  (h1 : -1≤f.ord 1) (ha : ∀ z,z.re=1 → z≠1 → 0≤f.ord z)
  {z} (hz:z.re=1) (hne:z≠1):f.ord z=0:=by
 by_contra hz'
 have hz':1≤f.ord z:=by have:=ha z hz hne; omega
 let t:=z.im
 have e:1+I*t=z:=by apply Complex.ext <;> simp [hz,t]
 have hi:t≠0:=fun h => hne (by simpa [h] using e.symm)
 have h₂:=ha (1+I*(2*t)) (by simp) (by simp [hi])
 let g:=linear 1*f
 have hg:0≤g.ord 1:=by simp [g]; omega
 let j:=(linear z)⁻¹*f
 have hj:0≤j.ord z:=by simp [j]; omega
 have hc:Tendsto (fun x:ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1):=by
  simpa [ContinuousWithinAt] using!
   continuous_ofReal.continuousWithinAt (x:=1) (s:=Set.Ioi 1)
 have hb:=(((ord_nonneg.mp hg).continuousAt.tendsto.comp hc).pow 3).mul
  (((ord_nonneg.mp hj).continuousAt.tendsto.comp
   (e ▸ hc.add_const (I*t))).pow 4)
 have hlim:=((hb.mul ((ord_nonneg.mp h₂).continuousAt.tendsto.comp
  (hc.add_const _))).mul (hc.sub_const 1)).norm
 rw [sub_self,mul_zero,norm_zero] at hlim
 refine not_le.mpr zero_lt_one (ge_of_tendsto hlim ?_)
 refine eventually_mem_nhdsWithin.mono fun x (hx:1<x) => ?_
 have hne':x+I*t≠z:=by rw [← e]; simp [hx.ne']
 have hx':(x:ℂ)≠1:=by exact_mod_cast hx.ne'
 simp only [Function.comp_apply,g,j]
 rw [mul_apply_left (by simp [hx']),mul_apply_left (by simp [hne']),inv_apply,
  linear_apply,linear_apply,show x+I*t-z=x-1 by rw [← e]; ring,
  h _ (by simpa),h _ (by simpa),h _ (by simpa)]
 have hm:=triv_mertens K hx t
 dsimp only at hm
 rw [← triv_norm_L hx,ofReal_re] at hm
 simp only [norm_mul,norm_pow,norm_inv]
 refine hm.trans_eq ?_
 have : ‖(x:ℂ)-1‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx')
 field_simp
end BSD.P1.MFunc
end CurveBSD
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Len
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped ZeroObject
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {M:Type*} [AddCommMonoid M] [PartialOrder M]
variable (L:Len C M)
variable {X Y Z:C}
lemma len_of_isZero (h:IsZero X):L X=0:=L.zero' h
@[simp] theorem len_zero:L 0=0:=L.len_of_isZero (isZero_zero C)
lemma len_nonneg (X:C):0≤L X:=L.nonneg' X
lemma len_iso (e:X ≅ Y):L X=L Y:=L.iso' e
lemma len_of_isIso (f:X ⟶ Y) [IsIso f]:L X=L Y:=
 L.len_iso (asIso f)
lemma len_shortExact {S:ShortComplex C} (h:S.ShortExact):
  L S.X₂=L S.X₁+L S.X₃:=L.exact' h
@[simp] theorem len_biprod (X Y:C):L (X ⊞ Y)=L X+L Y:=by
 let S:ShortComplex C := .mk (biprod.inl:X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
 let s:S.Splitting:=⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
 exact L.len_shortExact s.shortExact
lemma size_nonneg (S:Subobject X):0≤L.size S:=L.len_nonneg _
@[simp] theorem size_mk (f:X ⟶ Y) [Mono f]:
  L.size (Subobject.mk f)=L X:=
 L.len_iso (Subobject.underlyingIso f)
@[simp] theorem size_top (X:C):L.size (⊤:Subobject X)=L X:=
 L.size_mk (𝟙 X)
@[simp] theorem size_bot (X:C):L.size (⊥:Subobject X)=0:=by
 rw [Subobject.bot_eq_zero,L.size_mk,L.len_zero]
lemma size_kernelSubobject (f:X ⟶ Y):
  L.size (kernelSubobject f)=L (kernel f):=
 L.size_mk (kernel.ι f)
lemma size_imageSubobject (f:X ⟶ Y):
  L.size (imageSubobject f)=L.rk f:=rfl
lemma rk_eq_len_image (f:X ⟶ Y):L.rk f=L (image f):=
 L.size_mk (image.ι f)
lemma rk_nonneg (f:X ⟶ Y):0≤L.rk f:=L.size_nonneg _
@[simp] theorem rk_zero:L.rk (0:X ⟶ Y)=0:=by
 rw [← L.size_imageSubobject,imageSubobject_zero,L.size_bot]
lemma rk_of_mono (f:X ⟶ Y) [Mono f]:L.rk f=L X:=
 (L.rk_eq_len_image f).trans (L.len_iso (imageMonoIsoSource f))
lemma rk_of_epi (f:X ⟶ Y) [Epi f]:L.rk f=L Y:=by
 have:=epi_of_epi_fac (image.fac f)
 have:=isIso_of_mono_of_epi (image.ι f)
 exact (L.rk_eq_len_image f).trans (L.len_of_isIso (image.ι f))
@[simp] theorem rk_id (X:C):L.rk (𝟙 X)=L X:=L.rk_of_mono _
@[simp] theorem rk_arrow (S:Subobject X):L.rk S.arrow=L.size S:=L.rk_of_mono _
lemma size_kernel_add_rk (f:X ⟶ Y):
  L.size (kernelSubobject f)+L.rk f=L X:=by
 let g:=factorThruImage f
 have h:kernelSubobject f=kernelSubobject g:=by
  simpa only [g,image.fac] using kernelSubobject_comp_mono g (image.ι f)
 rw [h,L.size_kernelSubobject,L.rk_eq_len_image]
 exact (L.len_shortExact (.mk' (ShortComplex.exact_kernel g)
  (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g)))).symm
lemma len_kernel_add_rk (f:X ⟶ Y):
  L (kernel f)+L.rk f=L X:=by
 rw [← L.size_kernelSubobject,L.size_kernel_add_rk]
lemma rk_add_rk {S:ShortComplex C} (h:S.Exact):
  L.rk S.f+L.rk S.g=L S.X₂:=by
 rw [← L.size_imageSubobject,S.exact_iff_image_eq_kernel.mp h,L.size_kernel_add_rk]
lemma rk_add_len_cokernel (f:X ⟶ Y):
  L.rk f+L (cokernel f)=L Y:=by
 rw [← L.rk_of_epi (cokernel.π f)]
 exact L.rk_add_rk (ShortComplex.exact_cokernel f)
lemma len_add_len_cokernel (f:X ⟶ Y) [Mono f]:
  L X+L (cokernel f)=L Y:=by
 rw [← L.rk_of_mono f,L.rk_add_len_cokernel]
lemma len_kernel_add_len (f:X ⟶ Y) [Epi f]:
  L (kernel f)+L Y=L X:=by
 rw [← L.rk_of_epi f,L.len_kernel_add_rk]
lemma size_add_len_quot (S:Subobject X):
  L.size S+L S.quot=L X:=L.len_add_len_cokernel S.arrow
section Ordered
variable [IsOrderedAddMonoid M]
lemma len_le_of_mono (f:X ⟶ Y) [Mono f]:L X≤L Y:=
 (le_add_of_nonneg_right (L.len_nonneg _)).trans_eq (L.len_add_len_cokernel f)
lemma len_le_of_epi (f:X ⟶ Y) [Epi f]:L Y≤L X:=
 (le_add_of_nonneg_left (L.len_nonneg _)).trans_eq (L.len_kernel_add_len f)
lemma size_le_len (S:Subobject X):L.size S≤L X:=L.len_le_of_mono S.arrow
lemma size_mono:Monotone (L.size:Subobject X → M):=
 fun S T h => L.len_le_of_mono (S.ofLE T h)
lemma rk_le_len_source (f:X ⟶ Y):L.rk f≤L X:=
 (le_add_of_nonneg_left (L.len_nonneg _)).trans_eq (L.len_kernel_add_rk f)
lemma rk_le_len_target (f:X ⟶ Y):L.rk f≤L Y:=L.size_le_len _
end Ordered
section Faithful
variable (hL:L.Faithful)
include hL
lemma len_eq_zero:L X=0 ↔ IsZero X:=⟨fun h => hL h,L.len_of_isZero⟩
lemma size_eq_zero (S:Subobject X):L.size S=0 ↔ S=⊥:=by
 refine ⟨fun h => ?_,fun h => h ▸ L.size_bot _⟩
 have h':IsZero (S:C):=hL h
 exact (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_bot_iff_zero.mpr (h'.eq_of_src _ _))
lemma rk_eq_zero (f:X ⟶ Y):L.rk f=0 ↔ f=0:=by
 refine ⟨fun h => ?_,fun h => h ▸ L.rk_zero⟩
 rw [L.rk_eq_len_image,L.len_eq_zero hL] at h
 exact (image.fac f).symm.trans (by rw [h.eq_of_src (image.ι f) 0,comp_zero])
variable [IsOrderedAddMonoid M]
lemma mono_of_len_le_rk {f:X ⟶ Y} (h:L X≤L.rk f) (hX:AddLECancellable (L X)):
  Mono f:=by
 have hk:L (kernel f)≤0:=by
  apply hX.add_le_add_iff_right.mp
  rw [zero_add]
  exact (add_le_add le_rfl h).trans_eq (L.len_kernel_add_rk _)
 exact Abelian.mono_of_kernel_ι_eq_zero f
  ((hL (hk.antisymm (L.len_nonneg _))).eq_of_src _ _)
lemma epi_of_len_le_rk {f:X ⟶ Y} (h:L Y≤L.rk f) (hY:AddLECancellable (L Y)):
  Epi f:=by
 have hk:L (cokernel f)≤0:=by
  apply hY.add_le_add_iff_left.mp
  rw [add_zero]
  exact (add_le_add h le_rfl).trans_eq (L.rk_add_len_cokernel _)
 exact Abelian.epi_of_cokernel_π_eq_zero f
  ((hL (hk.antisymm (L.len_nonneg _))).eq_of_tgt _ _)
lemma rk_eq_len_source_iff (f:X ⟶ Y) (hX:AddLECancellable (L X)):
  L.rk f=L X ↔ Mono f:=
 ⟨fun h => L.mono_of_len_le_rk hL h.ge hX,fun _ => L.rk_of_mono f⟩
lemma rk_eq_len_target_iff (f:X ⟶ Y) (hY:AddLECancellable (L Y)):
  L.rk f=L Y ↔ Epi f:=
 ⟨fun h => L.epi_of_len_le_rk hL h.ge hY,fun _ => L.rk_of_epi f⟩
lemma isIso_of_mono_of_len_le (f:X ⟶ Y) [Mono f] (h:L Y≤L X)
  (hX:AddLECancellable (L X)):IsIso f:=by
 have:Epi f:=L.epi_of_len_le_rk hL (by rw [L.rk_of_mono]; exact h)
  (by rwa [h.antisymm (L.len_le_of_mono f)])
 exact isIso_of_mono_of_epi _
lemma isIso_of_epi_of_len_le (f:X ⟶ Y) [Epi f] (h:L X≤L Y)
  (hY:AddLECancellable (L Y)):IsIso f:=by
 have:Mono f:=L.mono_of_len_le_rk hL (by rw [L.rk_of_epi]; exact h)
  (by rwa [h.antisymm (L.len_le_of_epi f)])
 exact isIso_of_mono_of_epi _
lemma eq_of_le_of_size_le {S T:Subobject X} (h:S≤T) (hst:L.size T≤L.size S)
  (hS:AddLECancellable (L.size S)):S=T:=by
 have:=L.isIso_of_mono_of_len_le hL (S.ofLE T h) hst hS
 exact Subobject.eq_of_comm (asIso (S.ofLE T h)) (Subobject.ofLE_arrow h)
lemma size_eq_len_iff (S:Subobject X) (hX:AddLECancellable (L X)):
  L.size S=L X ↔ S=⊤:=by
 refine ⟨fun h => ?_,fun h => h ▸ L.size_top _⟩
 exact L.eq_of_le_of_size_le hL le_top (by rw [h,L.size_top]) (by rwa [h])
end Faithful
instance (priority:=50):HasFiniteBiproducts C:=
 HasFiniteBiproducts.of_hasFiniteProducts
lemma len_biproduct {J:Type*} [Fintype J] (A:J → C):
  L (⨁ A) = ∑ j,L (A j):=by
 classical
 induction n:Fintype.card J using Nat.strong_induction_on generalizing J with
 | ind _ ih =>
   cases isEmpty_or_nonempty J with
   | inl h =>
      rw [Fintype.sum_empty]
      exact L.len_of_isZero ((IsZero.iff_id_eq_zero _).mpr
       (biproduct.hom_ext _ _ (fun j => isEmptyElim j)))
   | inr h =>
      obtain ⟨i⟩:=h
      rw [← L.len_add_len_cokernel (biproduct.ι A i),
        L.len_iso (cokernelBiproductιIso A i),
        ih (Fintype.card {j // j≠i})
         ((Fintype.card_subtype_lt (x:=i) (by simp)).trans_eq n) _ rfl]
      have e:=Fintype.sum_subtype_add_sum_subtype (· = i) (fun j => L (A j))
      rw [@Fintype.sum_unique M _ (Subtype.fintype (· = i)) _ _] at e
      exact e
section Constructions
lemma ext {L L':Len C M} (h : ∀ X,L X=L' X):L=L':=by
 cases L; cases L'
 dsimp at h
 cases funext h
 rfl
variable {D:Type*} [Category* D] [Abelian D]
variable (F:D ⥤ C) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
 [PreservesFiniteColimits F]
def precomp:Len D M where
 toFun X:=L (F.obj X)
 zero' h:=L.len_of_isZero (F.map_isZero h)
 nonneg' _:=L.len_nonneg _
 iso' e:=L.len_iso (F.mapIso e)
 exact' h:=L.len_shortExact (h.map_of_exact F)
@[simp] theorem precomp_apply (X):L.precomp F X=L (F.obj X):=rfl
lemma faithful_precomp [F.Faithful] (hL:L.Faithful):(L.precomp F).Faithful:=by
 intro X h
 have hz:IsZero (F.obj X):=hL h
 exact (IsZero.iff_id_eq_zero _).mpr (F.map_injective (hz.eq_of_src _ _))
variable {N:Type*} [AddCommMonoid N] [PartialOrder N]
variable (f:M → N) (h0:f 0=0) (hn : ∀ X,0≤f (L X))
 (ha : ∀ X Y,f (L X+L Y)=f (L X)+f (L Y))
def map (f:M → N) (h0:f 0=0) (hn : ∀ X,0≤f (L X))
  (ha : ∀ X Y,f (L X+L Y)=f (L X)+f (L Y)):Len C N where
 toFun X:=f (L X)
 zero' h:=by rw [L.len_of_isZero h,h0]
 nonneg':=hn
 iso' e:=congrArg f (L.len_iso e)
 exact' h:=by rw [L.len_shortExact h,ha]
@[simp] theorem map_apply (X):L.map f h0 hn ha X=f (L X):=rfl
end Constructions
end CurveBSD.BSD.SharedCat.Len
end
end
section
section
noncomputable section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped ZeroObject
variable {C:Type u} [Category.{v} C] [Abelian C] [Length C]
variable {X Y Z:C}
lemma len_of_isZero (h:IsZero X):len X=0:=
 (Length.std C).len_of_isZero h
@[simp] theorem len_zero:len (0:C)=0:=
 (Length.std C).len_zero
lemma len_nonneg (X:C):0≤len X:=
 (Length.std C).len_nonneg X
lemma len_iso (e:X ≅ Y):len X=len Y:=
 (Length.std C).len_iso e
lemma len_shortExact {S:ShortComplex C} (h:S.ShortExact):
  len S.X₂=len S.X₁+len S.X₃:=
 (Length.std C).len_shortExact h
@[simp] theorem len_biprod (X Y:C):len (X ⊞ Y)=len X+len Y:=
 (Length.std C).len_biprod X Y
@[simp] theorem size_mk (f:X ⟶ Y) [Mono f]:
  size (Subobject.mk f)=len X:=
 (Length.std C).size_mk f
@[simp] theorem size_top (X:C):size (⊤:Subobject X)=len X:=
 (Length.std C).size_top X
lemma size_kernelSubobject (f:X ⟶ Y):
  size (kernelSubobject f)=len (kernel f):=
 (Length.std C).size_kernelSubobject f
lemma size_imageSubobject (f:X ⟶ Y):
  size (imageSubobject f)=rk f:=
 (Length.std C).size_imageSubobject f
lemma rk_eq_len_image (f:X ⟶ Y):rk f=len (image f):=
 (Length.std C).rk_eq_len_image f
lemma rk_nonneg (f:X ⟶ Y):0≤rk f:=
 (Length.std C).rk_nonneg f
@[simp] theorem rk_zero:rk (0:X ⟶ Y)=0:=
 (Length.std C).rk_zero
lemma rk_of_mono (f:X ⟶ Y) [Mono f]:rk f=len X:=
 (Length.std C).rk_of_mono f
lemma rk_of_epi (f:X ⟶ Y) [Epi f]:rk f=len Y:=
 (Length.std C).rk_of_epi f
@[simp] theorem rk_id (X:C):rk (𝟙 X)=len X:=
 (Length.std C).rk_id X
@[simp] theorem rk_arrow (S:Subobject X):rk S.arrow=size S:=
 (Length.std C).rk_arrow S
lemma size_kernel_add_rk (f:X ⟶ Y):
  size (kernelSubobject f)+rk f=len X:=
 (Length.std C).size_kernel_add_rk f
lemma len_kernel_add_rk (f:X ⟶ Y):
  len (kernel f)+rk f=len X:=
 (Length.std C).len_kernel_add_rk f
lemma rk_add_rk {S:ShortComplex C} (h:S.Exact):
  rk S.f+rk S.g=len S.X₂:=
 (Length.std C).rk_add_rk h
lemma rk_add_len_cokernel (f:X ⟶ Y):
  rk f+len (cokernel f)=len Y:=
 (Length.std C).rk_add_len_cokernel f
lemma size_add_len_quot (S:Subobject X):
  size S+len S.quot=len X:=
 (Length.std C).size_add_len_quot S
lemma len_le_of_mono (f:X ⟶ Y) [Mono f]:len X≤len Y:=
 (Length.std C).len_le_of_mono f
lemma len_le_of_epi (f:X ⟶ Y) [Epi f]:len Y≤len X:=
 (Length.std C).len_le_of_epi f
lemma size_le_len (S:Subobject X):size S≤len X:=
 (Length.std C).size_le_len S
lemma rk_le_len_target (f:X ⟶ Y):rk f≤len Y:=
 (Length.std C).rk_le_len_target f
@[simp] theorem len_eq_zero:len X=0 ↔ IsZero X:=
 (Length.std C).len_eq_zero Length.faithful
@[simp] theorem rk_eq_zero (f:X ⟶ Y):rk f=0 ↔ f=0:=
 (Length.std C).rk_eq_zero Length.faithful f
lemma mono_of_len_le_rk {f:X ⟶ Y} (h:len X≤rk f):
  Mono f:=
 (Length.std C).mono_of_len_le_rk Length.faithful h Contravariant.AddLECancellable
lemma rk_eq_len_source_iff (f:X ⟶ Y):
  rk f=len X ↔ Mono f:=
 (Length.std C).rk_eq_len_source_iff Length.faithful f Contravariant.AddLECancellable
lemma rk_eq_len_target_iff (f:X ⟶ Y):
  rk f=len Y ↔ Epi f:=
 (Length.std C).rk_eq_len_target_iff Length.faithful f Contravariant.AddLECancellable
lemma isIso_of_mono_of_len_le (f:X ⟶ Y) [Mono f] (h:len Y≤len X):IsIso f:=
 (Length.std C).isIso_of_mono_of_len_le Length.faithful f h Contravariant.AddLECancellable
lemma isIso_of_epi_of_len_le (f:X ⟶ Y) [Epi f] (h:len X≤len Y):IsIso f:=
 (Length.std C).isIso_of_epi_of_len_le Length.faithful f h Contravariant.AddLECancellable
lemma size_eq_len_iff (S:Subobject X):
  size S=len X ↔ S=⊤:=
 (Length.std C).size_eq_len_iff Length.faithful S Contravariant.AddLECancellable
lemma len_biproduct {J:Type*} [Fintype J] (A:J → C):
  len (⨁ A) = ∑ j,len (A j):=
 (Length.std C).len_biproduct A
lemma exact_of_len_le_rk_add_rk {S:ShortComplex C} (h:len S.X₂≤rk S.f+rk S.g):
  S.Exact:=by
 rw [S.exact_iff_image_eq_kernel]
 refine eq_of_le_of_size_le (image_le_kernel _ _ S.zero) ?_
 rw [← size_kernel_add_rk S.g, ← size_imageSubobject S.f] at h
 simpa only [add_le_add_iff_right] using h
lemma exact_iff_rk_add_rk {S:ShortComplex C}:S.Exact ↔ rk S.f+rk S.g=len S.X₂:=
 ⟨rk_add_rk,fun h => exact_of_len_le_rk_add_rk h.ge⟩
lemma len_kernel (f:X ⟶ Y):len (kernel f)=len X-rk f:=
 eq_sub_of_add_eq (len_kernel_add_rk f)
lemma len_cokernel (f:X ⟶ Y):len (cokernel f)=len Y-rk f:=
 eq_sub_of_add_eq' (rk_add_len_cokernel f)
lemma len_quot (S:Subobject X):len S.quot=len X-size S:=
 eq_sub_of_add_eq' (size_add_len_quot S)
export Length.Multiplicative (len_tensor len_unit)
lemma Length.Complete.of_completeSpace (h : ∀ X:C,CompleteSpace (Subobject X)):
  Length.Complete C where
 completeSpace:=h
 lubs _:=LengthLattice.exists_isLUB
omit [Length C] in
lemma Length.ext {L K:Length C} (h : ∀ X,L.chosen X=K.chosen X):L=K:=by
 cases L; cases K
 dsimp at h
 cases Len.ext h
 rfl
end CurveBSD.BSD.SharedCat
end
end
end
noncomputable section
namespace CurveBSD.BSD.Common.Br
open Function Topology LocalFld
open scoped LocalNorm
variable {F E:Type} [NontriviallyNormedField F] [LocalFld F]
 [NontriviallyNormedField E] [LocalFld E]
namespace Char
variable (χ:Char F)
noncomputable local instance projection617L28p1:BsdAux.TypeOf (@finite_ext) := @finite_ext
noncomputable local instance projection617L28p2:BsdAux.TypeOf (@galois_ext) := @galois_ext
noncomputable local instance projection617L28p3:BsdAux.TypeOf (@cyclic_ext) := @cyclic_ext
lemma ker_index:χ.symbolHom.ker.index=χ.order:=by
 have h:χ.symbolHom.ker =
   (Units.map (Algebra.norm F (S:=χ.extField))).range:=by
  ext x
  exact χ.symbol_zero x
 rw [h]
 exact (@local_cyclic_norm_index F χ.extField _ _ _ _ _ χ.finite_ext χ.galois_ext χ.cyclic_ext).trans
  χ.finrank_ext
lemma card_symbol:Nat.card χ.symbolHom.range=χ.order:=
 (Nat.card_congr (QuotientGroup.quotientKerEquivRange χ.symbolHom).symm.toEquiv).trans
  χ.ker_index
def Unram:Prop:=localInertia F≤χ.hom.ker
lemma unram_iff_ram:χ.Unram ↔ localRam F χ.extField=1:=by
 obtain ⟨i,hi⟩:=exists_prolong_fixed _ χ.open_ker
 unfold Unram
 refine Iff.trans ?_ (localInertia_le_iff i)
 exact ⟨fun h => le_trans h hi.ge,fun h => le_trans h hi.le⟩
lemma unram_iff_deg:χ.Unram ↔ localDeg F χ.extField=χ.order:=by
 rw [unram_iff_ram, ← χ.finrank_ext, ← localRam_mul_localDeg]
 constructor
 · intro h; rw [h,one_mul]
 · intro h
   exact mul_right_cancel₀ (localDeg_pos F χ.extField).ne' (h.symm.trans (one_mul _).symm)
variable (F) in
private def ordSub (n:ℕ):Subgroup Fˣ:=
 ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp (ord F)).ker
private lemma mem_ordSub (x:Fˣ) (n:ℕ):
  x∈ordSub F n ↔ (n:ℤ)∣(ord F x).toAdd:=
 ZMod.intCast_zmod_eq_zero_iff_dvd _ _
private lemma ordSub_index (F:Type) [NontriviallyNormedField F] [LocalFld F] (n:ℕ)
  [NeZero n]:(ordSub F n).index=n:=by
 let f:=(AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp (ord F)
 have hf:Surjective f:=by
  intro m
  obtain ⟨i,hi⟩:=ZMod.intCast_surjective m.toAdd
  obtain ⟨x,hx⟩:=ord_surjective F (.ofAdd i)
  exact ⟨x,Multiplicative.toAdd.injective
   (show ((ord F x).toAdd:ZMod n)=m.toAdd by rw [hx]; exact hi)⟩
 exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv).trans
  (show Nat.card (ZMod n)=n by rw [Nat.card_eq_fintype_card,ZMod.card])
private lemma ord_norm_ext (x:(χ.extField)ˣ):
  (ord F (Units.map (Algebra.norm F) x)).toAdd =
   localDeg F χ.extField*(ord χ.extField x).toAdd:=by
 have h:=congrArg Multiplicative.toAdd (ord_norm F χ.extField x)
 rw [toAdd_pow,nsmul_eq_mul] at h
 exact h
private lemma ker_le_ordSub:χ.symbolHom.ker≤ordSub F (localDeg F χ.extField):=by
 intro x hx
 obtain ⟨y,rfl⟩:=(χ.symbol_zero x).mp hx
 exact (mem_ordSub ..).mpr ⟨_,χ.ord_norm_ext y⟩
lemma symbol_zero_unram (hu:χ.Unram) (x:Fˣ):
  χ.symbol x=0 ↔ (χ.order:ℤ)∣(ord F x).toAdd:=by
 let A:=χ.symbolHom.ker
 let B:=ordSub F χ.order
 have h:A≤B:=by
  unfold B
  rw [← χ.unram_iff_deg.mp hu]
  exact χ.ker_le_ordSub
 have he:=Subgroup.relIndex_mul_index h
 rw [show B.index=χ.order from ordSub_index ..,
   show A.index=χ.order from χ.ker_index] at he
 have h1:A.relIndex B=1:=
  mul_right_cancel₀ (NeZero.ne χ.order) (he.trans (one_mul _).symm)
 have hab:A=B:=le_antisymm h (Subgroup.relIndex_eq_one.mp h1)
 change x∈A ↔ _
 rw [hab]
 exact mem_ordSub ..
lemma unram_iff_units:χ.Unram ↔ ∀ x:Fˣ, ‖(x:F)‖ = 1 → χ.symbol x=0:=by
 constructor
 · intro hu x hx
   rw [symbol_zero_unram χ hu,(ord_eq_one F).mpr hx]
   exact dvd_zero _
 · intro hu
   rw [unram_iff_deg, ← χ.ker_index, ← ordSub_index F (localDeg F χ.extField)]
   refine congrArg Subgroup.index (le_antisymm ?_ χ.ker_le_ordSub)
   intro x hx
   obtain ⟨m,hm⟩:=(mem_ordSub ..).mp hx
   obtain ⟨y,hy⟩:=ord_surjective χ.extField (.ofAdd m)
   let z:=Units.map (Algebra.norm F) y
   have hz:χ.symbol z=0:=(χ.symbol_zero _).mpr ⟨y,rfl⟩
   have he:ord F x=ord F z:=
    Multiplicative.toAdd.injective (hm.trans (by rw [χ.ord_norm_ext,hy]; rfl))
   have h:=hu (x/z) ((ord_eq_one F).mp (by rw [map_div,he,div_self']))
   rw [symbol_div,hz,sub_zero] at h
   exact h
end Char
lemma order_pos (t:QModZ):0<addOrderOf t:=by
 let q:=rep t
 apply Nat.pos_of_dvd_of_pos _ q.den_pos
 rw [addOrderOf_dvd_iff_nsmul_eq_zero]
 calc
  _=q.den•(q:QModZ):=congrArg _ (coe_rep t).symm
  _=0:=by
   rw [← AddCircle.coe_nsmul]
   exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨q.num,by
    change q.num•(1:ℚ)=_
    rw [zsmul_eq_mul,mul_one,nsmul_eq_mul,mul_comm,q.mul_den_eq_num]⟩
variable (F)
lemma exists_unram (t:QModZ):
  ∃ χ:Char F,χ.Unram∧χ.val (localFrob F)=t:=by
 let n:ℕ+ := ⟨_,order_pos t⟩
 let h:{ f:ℤ →+ QModZ // f n.val=0 }:=
  ⟨zmultiplesHom _ t,
   (natCast_zsmul t n.val).trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl)⟩
 let c:=(ZHat.evalMul n).comp (localDegreeMap F)
 let f:=AddMonoidHom.toMultiplicative (ZMod.lift n.val h)
 refine ⟨⟨f.comp c.toMonoidHom,
  (isOpen_discrete (f.ker:Set (Multiplicative (ZMod n.val)))).preimage c.continuous⟩,
  ?_, ?_⟩
 · intro g hg
   change f (ZHat.evalMul n (localDegreeMap F g))=1
   rw [localDegreeMap_eq_one_iff.mpr hg,map_one,map_one]
 · change ZMod.lift n.val h (ZHat.eval n (localDegreeMap F (localFrob F)).toAdd)=t
   rw [localDegreeMap_frob]
   change ZMod.lift n.val h (ZHat.eval n 1)=t
   rw [map_one, ← (Int.cast_one (R:=ZMod n.val)),ZMod.lift_coe]
   exact one_smul ℤ t
def unram (t:QModZ):Char F:=(exists_unram F t).choose
variable {F}
lemma unram_prop (F:Type) [NontriviallyNormedField F] [LocalFld F] (t:QModZ):
  (unram F t).Unram:=(exists_unram F t).choose_spec.1
lemma unram_frob (F:Type) [NontriviallyNormedField F] [LocalFld F] (t:QModZ):
  (unram F t).val (localFrob F)=t:=(exists_unram F t).choose_spec.2
private lemma val_dense (χ:Char F) (hu:χ.Unram) (n:ℕ) (g:localInertia F):
  χ.val (localFrob F^n*g.val)=n•χ.val (localFrob F):=by
 rw [Char.val_mul,(χ.mem_ker _).mp (hu g.prop),add_zero]
 exact congrArg Multiplicative.toAdd (map_pow χ.hom (localFrob F) n)
lemma unram_unique (χ:Char F) (hu:χ.Unram):
  unram F (χ.val (localFrob F))=χ:=by
 refine Char.ext fun g => ?_
 obtain ⟨⟨n,i⟩,h1,h2⟩:=(dense_localFrob_inertia F).mem_nhds
  (((unram F (χ.val (localFrob F))).eventual g).and (χ.eventual g))
 refine h1.symm.trans (Eq.trans ?_ h2)
 rw [val_dense _ (unram_prop ..),val_dense _ hu,unram_frob]
private lemma unram_dense (s:QModZ) (n:ℕ) (g:localInertia F):
  (unram F s).val (localFrob F^n*g.val)=n•s:=by
 rw [val_dense _ (unram_prop ..),unram_frob]
lemma unram_add (s t:QModZ) (g:GalAbs F):
  (unram F (s+t)).val g=(unram F s).val g+(unram F t).val g:=by
 obtain ⟨⟨n,i⟩,h1,h2,h3⟩:=(dense_localFrob_inertia F).mem_nhds
  (((unram F (s+t)).eventual g).and
   (((unram F s).eventual g).and ((unram F t).eventual g)))
 refine h1.symm.trans (Eq.trans ?_ (congrArg₂ (· + ·) h2 h3))
 rw [unram_dense,unram_dense,unram_dense,smul_add]
lemma restricted_frob (χ:Char F) (hu:χ.Unram) [NormedAlgebra F E]
  (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E):
  (χ.restrict i).Unram ∧
   (χ.restrict i).val (localFrob E)=localDeg F E•χ.val (localFrob F):=by
 have heq (a b:GalAbs F) (h:localDegreeMap F a=localDegreeMap F b):
   χ.val a=χ.val b:=by
  have hh:χ.hom (a/b)=1:=hu (localDegreeMap_eq_one_iff.mp (by rw [map_div,h,div_self']))
  rw [map_div,div_eq_one] at hh
  exact congrArg Multiplicative.toAdd hh
 refine ⟨fun g hg => hu ((restrict_mem_localInertia i g).mpr hg), ?_⟩
 rw [Char.val_restrict,heq _ (localFrob F^localDeg F E)
  (by rw [localDegreeMap_restrict,localDegreeMap_frob,map_pow,localDegreeMap_frob])]
 exact congrArg Multiplicative.toAdd (map_pow χ.hom _ _)
variable (F)
def uniformizer:Fˣ:=(ord_surjective F (.ofAdd 1)).choose
lemma ord_uni:ord F (uniformizer F) = .ofAdd 1:=
 (ord_surjective F (.ofAdd 1)).choose_spec
def uninv:QModZ →+ Br F where
 toFun t:=(unram F t).symbol (uniformizer F)
 map_add' _ _:=Char.add_symbol _ _ _ (unram_add _ _) _
 map_zero':=(unram F 0).symbol_trivial (fun g => by
  have h:=unram_add 0 0 g
  rwa [add_zero,left_eq_add] at h) _
lemma uninv_injective:Injective (uninv F):=by
 rw [injective_iff_map_eq_zero]
 intro t ht
 have h:=((unram F t).symbol_zero_unram (unram_prop ..) _).mp ht
 rw [ord_uni] at h
 have hd:(unram F t).order∣1:=by
  exact_mod_cast (show ((unram F t).order:ℤ)∣1 from h)
 have hv:=(unram F t).order_val (localFrob F)
 rwa [Nat.eq_one_of_dvd_one hd,one_smul,unram_frob] at hv
variable {F}
lemma symbol_unram (χ:Char F) (hu:χ.Unram) (x:Fˣ):
  χ.symbol x=uninv F ((ord F x).toAdd•χ.val (localFrob F)):=by
 rw [map_zsmul]
 change _=_•(unram F _).symbol (uniformizer F)
 rw [unram_unique χ hu, ← χ.symbol_zpow, ← sub_eq_zero, ← χ.symbol_div,
  χ.symbol_zero_unram hu,map_div,toAdd_div,map_zpow,toAdd_zpow,ord_uni]
 simp
section Extension
variable [NormedAlgebra F E] (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
lemma res_uninv (t:QModZ):
  res i (uninv F t)=uninv E (Module.finrank F E•t):=by
 obtain ⟨hu,h⟩:=restricted_frob _ (unram_prop F t) i
 change res i ((unram F t).symbol _)=_
 rw [Char.res_symbol,symbol_unram _ hu,h,unram_frob,ord_algebraMap,ord_uni,toAdd_pow]
 have one:(Multiplicative.ofAdd (1:ℤ)).toAdd=1:=rfl
 rw [one,nsmul_one,natCast_zsmul, ← mul_smul,localRam_mul_localDeg]
private lemma res_uninv_exists (t:QModZ):
  ∃ s,res i (uninv F s)=uninv E t:=by
 have:=LocalFld.finiteDimensional F E
 let q:=rep t/Module.finrank F E
 refine ⟨↑q, ?_⟩
 rw [res_uninv, ← AddCircle.coe_nsmul,nsmul_eq_mul]
 unfold q
 rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),coe_rep]
private lemma degree_descent (b:Br F) (hb:res i b∈(uninv E).range):
  Module.finrank F E•b∈(uninv F).range:=by
 have:=LocalFld.finiteDimensional F E
 obtain ⟨t,ht⟩:=hb
 obtain ⟨s,hs⟩:=res_uninv_exists i t
 have h:=smul_res_kernel i (uninv F s-b) (by rw [map_sub,hs,ht,sub_self])
 rw [smul_sub,sub_eq_zero, ← map_nsmul] at h
 exact ⟨_,h⟩
private lemma cyclic_kernel (χ:Char F) (hi:(GalAbs.restrict i).range=χ.hom.ker)
  (b:Br F) (hb:res i b=0):b∈(uninv F).range:=by
 have:=LocalFld.finiteDimensional F E
 have kern (x:Br F) (hx:res i x=0):
   Multiplicative.ofAdd x∈χ.symbolHom.range:=by
  obtain ⟨y,rfl⟩:=(χ.res_eq_zero_iff_symbol i hi x).mp hx
  exact ⟨y,rfl⟩
 let f (t:QModZ.torsion χ.order):χ.symbolHom.range:=
  ⟨.ofAdd (uninv F t),kern _ (by
   rw [res_uninv,χ.finrank_of_cut i hi,QModZ.mem_torsion.mp t.2,map_zero])⟩
 have:Finite χ.symbolHom.range:=
  Nat.finite_of_card_ne_zero (by rw [χ.card_symbol]; exact NeZero.ne _)
 have hf:Bijective f:=(Nat.bijective_iff_injective_and_card f).mpr
  ⟨fun _ _ h => Subtype.ext (uninv_injective F (congrArg Subtype.val h)),
   by rw [QModZ.card_torsion,χ.card_symbol]⟩
 obtain ⟨t,ht⟩:=hf.2 ⟨_,kern _ hb⟩
 exact ⟨t.val,congrArg (fun x:χ.symbolHom.range => x.val.toAdd) ht⟩
private lemma cyclic_descent (χ:Char F) (hi:(GalAbs.restrict i).range=χ.hom.ker)
  (b:Br F) (hb:res i b∈(uninv E).range):b∈(uninv F).range:=by
 obtain ⟨t,ht⟩:=hb
 obtain ⟨s,hs⟩:=res_uninv_exists i t
 have h:=cyclic_kernel i χ hi (b-uninv F s) (by rw [map_sub,hs,ht,sub_self])
 rw [← sub_add_cancel b (uninv F s)]
 exact (uninv F).range.add_mem h ⟨_,rfl⟩
end Extension
lemma uninv_surjective (F:Type) [NontriviallyNormedField F] [LocalFld F]:
  Surjective (uninv F):=by
 intro b
 obtain ⟨n,hn⟩:=exists_cost b
 induction n using Nat.strong_induction_on generalizing F with
 | ind n ih =>
   by_cases hb:b=0
   · exact ⟨0,(map_zero _).trans hb.symm⟩
   refine mem_of_forall_prime (uninv F).range b fun p hp => ?_
   have:Fact p.Prime:=⟨hp⟩
   obtain ⟨m,hlt,L,hL,i,hm,he⟩:=hn.decrease p hb
   have hv:=ih m hlt L (res i b) hm
   rcases he with hd|⟨χ,hχ⟩
   · exact ⟨_,hd,degree_descent i b hv⟩
   · exact ⟨1,hp.not_dvd_one,(one_smul ℕ b).symm ▸ cyclic_descent i χ hχ b hv⟩
def localInv (F:Type) [NontriviallyNormedField F] [LocalFld F]:Br F ≃+ QModZ:=
 (AddEquiv.ofBijective (uninv F) ⟨uninv_injective F,uninv_surjective F⟩).symm
lemma localInv_uninv (t:QModZ):localInv F (uninv F t)=t:=
 (localInv F).apply_symm_apply _
lemma localInv_res [NormedAlgebra F E] (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
  (b:Br F):localInv E (res i b)=Module.finrank F E•localInv F b:=by
 obtain ⟨t,rfl⟩:=uninv_surjective F b
 rw [res_uninv,localInv_uninv,localInv_uninv]
lemma localInv_unram (χ:Char F) (hu:χ.Unram) (x:Fˣ):
  localInv F (χ.symbol x)=(ord F x).toAdd•χ.val (localFrob F):=by
 rw [symbol_unram χ hu,localInv_uninv]
lemma localInv_symbol_range (χ:Char F) (t:QModZ):
  (∃ x,localInv F (χ.symbol x)=t) ↔ ∃ g,χ.val g=t:=by
 let A:AddSubgroup (Br F):=Subgroup.toAddSubgroup χ.symbolHom.range
 let B:=A.map (localInv F).toAddMonoidHom
 have hc:Nat.card B=χ.order:=by
  unfold B
  rw [AddSubgroup.card_map_of_injective]
  · exact χ.card_symbol
  · exact (localInv F).injective
 have:Finite B:=Nat.finite_of_card_ne_zero (by rw [hc]; exact NeZero.ne _)
 change _ ↔ Multiplicative.ofAdd t∈χ.hom.range
 rw [χ.mem_range, ← QModZ.mem_torsion, ← hc, ← eq_torsion B]
 constructor
 · rintro ⟨x,rfl⟩
   exact ⟨_,show χ.symbol x∈A from ⟨x,rfl⟩,rfl⟩
 · rintro ⟨y,hy,rfl⟩
   obtain ⟨x,hx⟩:=hy
   exact ⟨x,congrArg (localInv F) hx⟩
end CurveBSD.BSD.Common.Br
end
section
open Filter
namespace CurveBSD
open Topology Filter Set
namespace BSD.P2.Profile
variable {p q:Profile}
lemma Basic.zero:Basic 0:=⟨le_rfl,Compact.zero⟩
lemma Basic.add (hp:p.Basic) (hq:q.Basic):(p+q).Basic:=
 ⟨add_nonneg hp.nonneg hq.nonneg,hp.compact.add hq.compact⟩
lemma Basic.smul (hp:p.Basic) {r:ℝ} (hr:0≤r):(r•p).Basic:=
 ⟨smul_nonneg hr hp.nonneg,hp.compact.smul r⟩
lemma Basic.inf (hp:p.Basic) (hq:q.Basic):(p⊓q).Basic:=
 ⟨le_inf hp.nonneg hq.nonneg,hp.compact.inf hq.compact⟩
lemma Basic.sup (hp:p.Basic) (hq:q.Basic):(p⊔q).Basic:=
 ⟨hp.nonneg.trans le_sup_left,hp.compact.sup hq.compact⟩
lemma Basic.right (hp:p.Basic) (z):(p.right z).Basic:=
 ⟨by simpa using hp.nonneg,hp.compact.right z⟩
lemma Basic.transpose (hp:p.Basic):p.transpose.Basic:=
 ⟨by simpa using hp.nonneg,hp.compact.transpose⟩
lemma Lsc.zero:Lsc 0:=⟨Basic.zero,lowerSemicontinuous_const⟩
lemma Lsc.add (hp:p.Lsc) (hq:q.Lsc):(p+q).Lsc:=
 ⟨hp.toBasic.add hq.toBasic,hp.lsc.add hq.lsc⟩
lemma Lsc.inf (hp:p.Lsc) (hq:q.Lsc):(p⊓q).Lsc:=
 ⟨hp.toBasic.inf hq.toBasic,hp.lsc.inf hq.lsc⟩
lemma Lsc.sup (hp:p.Lsc) (hq:q.Lsc):(p⊔q).Lsc:=
 ⟨hp.toBasic.sup hq.toBasic,hp.lsc.sup hq.lsc⟩
lemma lsc_mul_left {X:Type*} [TopologicalSpace X] {f g:X → ℝ}
  (hf:Continuous f) (hf' : ∀ x,0<f x) (hg:LowerSemicontinuous g):
  LowerSemicontinuous fun x => f x*g x:=by
 intro x b hb
 obtain ⟨c,hbc,hcg⟩:=exists_between ((div_lt_iff₀' (hf' x)).2 hb)
 filter_upwards [hg x c hcg,(hf.mul continuous_const).continuousAt.eventually
  (lt_mem_nhds ((div_lt_iff₀' (hf' x)).1 hbc))] with y hy hy'
 exact hy'.trans (mul_lt_mul_of_pos_left hy (hf' y))
lemma Lsc.smul (hp:p.Lsc) {r:ℝ} (hr:0≤r):(r•p).Lsc:=by
 rcases hr.eq_or_lt with h | h
 · rw [← h,zero_smul]; exact Lsc.zero
 · exact ⟨hp.toBasic.smul hr,lsc_mul_left continuous_const (fun _ => h) hp.lsc⟩
lemma Lsc.transpose (hp:p.Lsc):p.transpose.Lsc:=by
 refine ⟨hp.toBasic.transpose, ?_⟩
 rw [show p.transpose.toFun=_ from funext (p.transpose_apply)]
 exact lsc_mul_left
  (TimeType.continuous_R.inv₀ TimeType.R_ne_zero) (fun x => inv_pos.mpr x.R_pos)
  (hp.lsc.comp continuous_inv)
lemma Lsc.sum {ι:Type*} {s:Finset ι} {f:ι → Profile}
  (h : ∀ i∈s,(f i).Lsc):(∑ i∈s,f i).Lsc:=
 Finset.sum_induction _ _ (fun _ _ => Lsc.add) Lsc.zero h
lemma Lsc.down (hp:p.Lsc) (F:Level):LowerSemicontinuous (p.down F):=
 hp.lsc.comp F.continuous_liftTime
end BSD.P2.Profile
end CurveBSD
end
noncomputable section
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
open BSD.SharedCat
open scoped Classical
namespace ArithAux
variable {C G:Type u} [SmallCategory C] [SmallCategory G] (η:C ⥤ G)
def bundle (X:C):Prop:=
 ∀ S:Subobject X,IsZero (η.obj S) → IsZero (S:C)
def neutral (deg:C → ℝ) (X:C):Prop:=
 bundle η X∧deg X=0 ∧ ∀ S:Subobject X,deg S≤0
end ArithAux
open ArithAux in
structure Arith where
 C:Type u
 G:Type u
 [iSmallCategoryC:SmallCategory C]
 [iAbelianC:Abelian C]
 [iLinearC:Linear ℚ C]
 [iMonoidalCategoryC:MonoidalCategory C]
 [iSymmetricCategoryC:SymmetricCategory C]
 [iSmallCategoryG:SmallCategory G]
 [iAbelianG:Abelian G]
 [iLinearG:Linear ℚ G]
 [iMonoidalCategoryG:MonoidalCategory G]
 [iSymmetricCategoryG:SymmetricCategory G]
 [iLengthG:Length G]
 [iLengthCompleteG:Length.Complete G]
 [iLengthMultiplicativeG:Length.Multiplicative G]
 η:C ⥤ G
 [iBraided:η.Braided]
 [iηLim:PreservesFiniteLimits η]
 [iηColim:PreservesFiniteColimits η]
 [iTensorC:TensorRightExact C]
 [iTensorG:TensorExact G]
 degFn:C → ℝ
 deg_shortExact {s:ShortComplex C} (h:s.ShortExact):
  degFn s.X₂=degFn s.X₁+degFn s.X₃
 deg_pos_torsion (X:C) (h:IsZero (η.obj X)) (hne : ¬ IsZero X):0<degFn X
 largest_torsion (X:C):
  ∃ T,IsGreatest {S:Subobject X | IsZero (η.obj S)} T
 bundle_cover (X:C):
  ∃ (B:C) (_:bundle η B) (f:B ⟶ X),Epi f
 tensor_bundle (X Y:C):bundle η X → bundle η Y → bundle η (X ⊗ Y)
 bundle_left (X:C):bundle η X → PreservesFiniteLimits (tensorLeft X)
 bundle_right (X:C):bundle η X → PreservesFiniteLimits (tensorRight X)
 deg_tensor (X Y:C) (h:bundle η X):
  degFn (X ⊗ Y)=len (η.obj X)*degFn Y+degFn X*len (η.obj Y)
 deg_bounded (X:C) (h:bundle η X) : ∃ r, ∀ S:Subobject X,degFn S≤r
 degree_usc (X:C) (h:bundle η X) (r:ℝ):
  IsClosed {S:Subobject (η.obj X) |
   ∃ T:Subobject X,T.fmap η=S∧r≤degFn T}
 tensor_neutral (X Y:C):
  neutral η degFn X → neutral η degFn Y → neutral η degFn (X ⊗ Y)
 neutral_unit:neutral η degFn (𝟙_ C)
 torsionSize (X:C) (h:IsZero (η.obj X)):
  IsSize (fun S:Subobject X => degFn S)
namespace Arith
noncomputable instance projection1348L98p1:BsdAux.TypeOf (@iSmallCategoryC) := @iSmallCategoryC
noncomputable instance projection1348L99p1:BsdAux.TypeOf (@iAbelianC) := @iAbelianC
noncomputable instance projection1348L100p1:BsdAux.TypeOf (@iLinearC) := @iLinearC
noncomputable instance projection1348L101p1:BsdAux.TypeOf (@iMonoidalCategoryC) := @iMonoidalCategoryC
noncomputable instance projection1348L102p1:BsdAux.TypeOf (@iSymmetricCategoryC) := @iSymmetricCategoryC
noncomputable instance projection1348L103p1:BsdAux.TypeOf (@iSmallCategoryG) := @iSmallCategoryG
noncomputable instance projection1348L104p1:BsdAux.TypeOf (@iAbelianG) := @iAbelianG
noncomputable instance projection1348L105p1:BsdAux.TypeOf (@iLinearG) := @iLinearG
noncomputable instance projection1348L106p1:BsdAux.TypeOf (@iMonoidalCategoryG) := @iMonoidalCategoryG
noncomputable instance projection1348L107p1:BsdAux.TypeOf (@iSymmetricCategoryG) := @iSymmetricCategoryG
noncomputable instance projection1348L108p1:BsdAux.TypeOf (@iLengthG) := @iLengthG
noncomputable instance projection1348L109p1:BsdAux.TypeOf (@iLengthCompleteG) := @iLengthCompleteG
noncomputable instance projection1348L110p1:BsdAux.TypeOf (@iLengthMultiplicativeG) := @iLengthMultiplicativeG
noncomputable instance projection1348L111p1:BsdAux.TypeOf (@iBraided) := @iBraided
noncomputable instance projection1348L111p2:BsdAux.TypeOf (@iηLim) := @iηLim
noncomputable instance projection1348L111p3:BsdAux.TypeOf (@iηColim) := @iηColim
noncomputable instance projection1348L112p1:BsdAux.TypeOf (@iTensorC) := @iTensorC
noncomputable instance projection1348L112p2:BsdAux.TypeOf (@iTensorG) := @iTensorG
end Arith
variable {A:Arith.{u}}
def mass (X:A.C):ℝ:=len (A.η.obj X)
def deg (X:A.C):ℝ:=A.degFn X
class Torsion (X:A.C):Prop where
 generic_zero:IsZero (A.η.obj X)
class Bundle (X:A.C):Prop where
 isZero_of_sub_torsion : ∀ S:Subobject X,IsZero (A.η.obj S) → IsZero (S:A.C)
class Neutral (X:A.C):Prop extends Bundle X where
 deg_zero:deg X=0
 deg_sub : ∀ S:Subobject X,deg (S:A.C)≤0
instance (X:A.C) [h:Torsion X]:MetricSpace (Subobject X):=
 (A.torsionSize X h.generic_zero).metricSpace
instance (X:A.C) [h:Torsion X]:LengthLattice (Subobject X):=
 (A.torsionSize X h.generic_zero).lengthLattice
abbrev Cut (X:A.C):=Subobject (A.η.obj X)
variable {X Y:A.C}
abbrev liftCut (S:Subobject X):Cut X:=S.fmap A.η
def Rational (S:Cut X):Prop := ∃ T:Subobject X,liftCut T=S
def Saturated (S:Subobject X):Prop:=Bundle (S.quot)
def sat (S:Cut X):Subobject X:=
 if h : ∃ T:Subobject X,liftCut T=S∧Saturated T then h.choose else ⊥
def cutDeg (S:Cut X):ℝ:=deg (sat S:A.C)
def cutDegree (S:Cut X):WithBot ℝ:=if Rational S then ↑(cutDeg S) else ⊥
structure Clear (S:Cut X):Prop where
 rational:Rational S
 cutDeg_zero:cutDeg S=0
def tensorCut (S:Cut X) (T:Cut Y):Cut (X ⊗ Y):=
 imageSubobject ((S.arrow ⊗ₘ T.arrow) ≫ (Functor.Monoidal.μIso A.η _ _).hom)
instance (X:A.C) [h:Bundle X]:TensorFlat X:=
 ⟨A.bundle_left X h.isZero_of_sub_torsion,A.bundle_right X h.isZero_of_sub_torsion⟩
instance [hx:Bundle X] [hy:Bundle Y]:Bundle (X ⊗ Y):=
 ⟨A.tensor_bundle X Y hx.isZero_of_sub_torsion hy.isZero_of_sub_torsion⟩
lemma bundle_iff:Bundle X ↔ ArithAux.bundle A.η X:=
 ⟨fun h => h.isZero_of_sub_torsion,fun h => ⟨h⟩⟩
lemma neutral_iff:Neutral X ↔ ArithAux.neutral A.η deg X:=
 ⟨fun h => ⟨bundle_iff.mp h.toBundle,h.deg_zero,h.deg_sub⟩,
  fun h => @Neutral.mk _ _ (bundle_iff.mpr h.1) h.2.1 h.2.2⟩
instance:Neutral (𝟙_ A.C):=neutral_iff.mpr A.neutral_unit
instance [hx:Neutral X] [hy:Neutral Y]:Neutral (X ⊗ Y):=
 neutral_iff.mpr (A.tensor_neutral X Y (neutral_iff.mp hx) (neutral_iff.mp hy))
def cylL (S:Cut X) (Y:A.C):Cut (X ⊗ Y):=(tensorCut S ⊤)
def cylR (X:A.C) (T:Cut Y):Cut (X ⊗ Y):=(tensorCut ⊤ T)
abbrev pushCut (f:X ⟶ Y) (S:Cut X):Cut Y:=S.push (A.η.map f)
abbrev pullCut (f:X ⟶ Y) (S:Cut Y):Cut X:=S.pull (A.η.map f)
end BSD.P2.H
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
instance:A.η.Additive:=
 haveI:=preservesBinaryBiproducts_of_preservesBinaryProducts A.η
 A.η.additive_of_preservesBinaryBiproducts
abbrev subdeg (S:Subobject X):=deg (S:A.C)
def Arith.massLen (A:Arith.{u}):Len A.C ℝ:=(Length.std A.G).precomp A.η
@[simp] theorem massLen_apply (X:A.C):A.massLen X=mass X:=rfl
@[simp] theorem len_generic (X:A.C):len (A.η.obj X)=mass X:=rfl
theorem mass_nonneg (X : A.C) : 0 ≤ mass X := len_nonneg _
lemma mass_eq_zero:mass X=0 ↔ Torsion X:=
 len_eq_zero.trans ⟨Torsion.mk,fun h => h.generic_zero⟩
lemma mass_of_isZero (h:IsZero X):mass X=0:=A.massLen.len_of_isZero h
lemma Torsion.mass_zero (h:Torsion X):mass X=0:=mass_eq_zero.mpr h
lemma mass_iso (e:X ≅ Y):mass X=mass Y:=A.massLen.len_iso e
lemma mass_shortExact {s:ShortComplex A.C} (h:s.ShortExact):
  mass s.X₂=mass s.X₁+mass s.X₃:=
 A.massLen.len_shortExact h
lemma deg_shortExact {s:ShortComplex A.C} (h:s.ShortExact):
  deg s.X₂=deg s.X₁+deg s.X₃:=
 A.deg_shortExact h
private lemma deg_iso_aux (e:X ≅ Y) (h:IsZero Z):
  deg Y=deg X+deg Z:=by
 let s:ShortComplex A.C := .mk e.hom (0:Y ⟶ Z) comp_zero
 have b:s.Splitting:=
  .mk e.inv 0 e.hom_inv_id (h.eq_of_src _ _) (by
   change e.inv ≫ e.hom+(0:Y ⟶ Z) ≫ 0=_
   rw [zero_comp,add_zero,e.inv_hom_id])
 exact deg_shortExact b.shortExact
lemma deg_of_isZero (h:IsZero X):deg X=0:=by
 simpa only [left_eq_add] using deg_iso_aux (Iso.refl X) h
@[simp] theorem deg_zero:deg (0:A.C)=0:=deg_of_isZero (isZero_zero _)
lemma deg_iso (e:X ≅ Y):deg X=deg Y:=by
 rw [deg_iso_aux e (isZero_zero _),deg_zero,add_zero]
lemma Torsion.deg_nonneg (h:Torsion X):0≤deg X:=by
 by_cases h':IsZero X
 · exact (deg_of_isZero h').ge
 exact (A.deg_pos_torsion X h.generic_zero h').le
lemma isZero_of_mass_deg (h:mass X=0) (h':deg X≤0):IsZero X:=by
 by_contra h''
 exact not_lt.mpr h' (A.deg_pos_torsion X (mass_eq_zero.mp h).generic_zero h'')
def Arith.weight (A:Arith.{u}):Len A.C (ℝ ×ₗ ℝ) where
 toFun X:=toLex (mass X,deg X)
 zero' h:=by rw [mass_of_isZero h,deg_of_isZero h]; rfl
 iso' e:=by rw [mass_iso e,deg_iso e]
 exact' h:=by rw [mass_shortExact h,H.deg_shortExact h]; rfl
 nonneg' X:=by
  rw [Prod.Lex.le_iff]
  rcases (mass_nonneg X).lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h,(mass_eq_zero.mp h.symm).deg_nonneg⟩
lemma Arith.weight_faithful (A:Arith.{u}):A.weight.Faithful:=by
 intro X h
 apply isZero_of_mass_deg (congrArg (fun x => (ofLex x).1) h)
 exact (congrArg (fun x => (ofLex x).2) h).le
lemma weight_le:
  A.weight X≤A.weight Y ↔
  mass X < mass Y ∨ mass X = mass Y ∧ deg X ≤ deg Y :=
 Prod.Lex.le_iff
lemma weight_le_iff (h:mass X=mass Y):
  A.weight X≤A.weight Y ↔ deg X≤deg Y:=by
 rw [weight_le,h]
 simp
abbrev degPart (p:ℝ ×ₗ ℝ):=(ofLex p).2
theorem mass_le_of_mono (f : X ⟶ Y) [Mono f] : mass X ≤ mass Y :=
 A.massLen.len_le_of_mono f
theorem mass_le_of_epi (f : X ⟶ Y) [Epi f] : mass Y ≤ mass X :=
 A.massLen.len_le_of_epi f
lemma deg_le_of_mono (f:X ⟶ Y) [Mono f] (h:mass X=mass Y):deg X≤deg Y:=
 (weight_le_iff h).mp (A.weight.len_le_of_mono f)
lemma deg_le_of_epi (f:X ⟶ Y) [Epi f] (h:mass X=mass Y):deg Y≤deg X:=
 (weight_le_iff h.symm).mp (A.weight.len_le_of_epi f)
lemma isIso_of_mono_of_deg_le (f:X ⟶ Y) [Mono f] (h:mass X=mass Y)
  (hd:deg Y≤deg X):IsIso f:=
 A.weight.isIso_of_mono_of_len_le A.weight_faithful f
  ((weight_le_iff h.symm).mpr hd) Contravariant.AddLECancellable
lemma isIso_of_epi_of_deg_le (f:X ⟶ Y) [Epi f] (h:mass X=mass Y)
  (hd:deg X≤deg Y):IsIso f:=
 A.weight.isIso_of_epi_of_len_le A.weight_faithful f
  ((weight_le_iff h).mpr hd) Contravariant.AddLECancellable
@[simp] theorem mass_biprod (X Y:A.C):mass (X ⊞ Y)=mass X+mass Y:=
 A.massLen.len_biprod X Y
@[simp] theorem deg_biprod (X Y:A.C):deg (X ⊞ Y)=deg X+deg Y:=
 congrArg degPart (A.weight.len_biprod X Y)
@[simp] theorem mass_mk (f:X ⟶ Y) [Mono f]:mass (Subobject.mk f:A.C)=mass X:=
 A.massLen.size_mk f
@[simp] theorem subdeg_mk (f:X ⟶ Y) [Mono f]:subdeg (Subobject.mk f)=deg X:=
 congrArg degPart (A.weight.size_mk f)
@[simp] theorem mass_top (X:A.C):mass ((⊤:Subobject X):A.C)=mass X:=
 A.massLen.size_top X
@[simp] theorem subdeg_top (X:A.C):subdeg (⊤:Subobject X)=deg X:=
 congrArg degPart (A.weight.size_top X)
@[simp] theorem mass_bot (X:A.C):mass ((⊥:Subobject X):A.C)=0:=
 A.massLen.size_bot X
@[simp] theorem subdeg_bot (X:A.C):subdeg (⊥:Subobject X)=0:=
 congrArg degPart (A.weight.size_bot X)
lemma mass_quot (S:Subobject X):mass S.quot=mass X-mass (S:A.C):=by
 apply eq_sub_of_add_eq'
 exact A.massLen.size_add_len_quot S
lemma deg_quot (S:Subobject X):deg S.quot=deg X-subdeg S:=by
 apply eq_sub_of_add_eq'
 exact congrArg degPart (A.weight.size_add_len_quot S)
lemma mass_kernel (f:X ⟶ Y):
  mass (kernel f)=mass X-mass (imageSubobject f:A.C):=by
 apply eq_sub_of_add_eq
 exact A.massLen.len_kernel_add_rk f
lemma deg_kernel (f:X ⟶ Y):
  deg (kernel f)=deg X-subdeg (imageSubobject f):=by
 apply eq_sub_of_add_eq
 exact congrArg degPart (A.weight.len_kernel_add_rk f)
lemma deg_cokernel (f:X ⟶ Y):
  deg (cokernel f)=deg Y-subdeg (imageSubobject f):=by
 apply eq_sub_of_add_eq'
 exact congrArg degPart (A.weight.rk_add_len_cokernel f)
@[simp] theorem mass_zero:mass (0:A.C)=0:=
 mass_of_isZero (isZero_zero _)
lemma mass_biproduct {ι:Type*} [Fintype ι] (B:ι → A.C):
  mass (⨁ B) = ∑ i,mass (B i):=
 A.massLen.len_biproduct B
lemma deg_biproduct {ι:Type*} [Fintype ι] (B:ι → A.C):
  deg (⨁ B) = ∑ i,deg (B i):=by
 let f:(ℝ ×ₗ ℝ) →+ ℝ:=⟨⟨degPart,rfl⟩,fun _ _ => rfl⟩
 exact (congrArg f (A.weight.len_biproduct B)).trans (map_sum f _ _)
@[simp] theorem mass_unit:mass (𝟙_ A.C)=1:=
 (len_iso (Functor.Monoidal.εIso A.η).symm).trans len_unit
@[simp] theorem mass_tensor (X Y:A.C):mass (X ⊗ Y)=mass X*mass Y:=
 (len_iso (Functor.Monoidal.μIso A.η _ _).symm).trans (len_tensor _ _)
lemma deg_tensor (X Y:A.C) [Bundle X]:
  deg (X ⊗ Y)=mass X*deg Y+deg X*mass Y:=
 A.deg_tensor X Y Bundle.isZero_of_sub_torsion
lemma deg_tensor_right (X Y:A.C) [Bundle Y]:
  deg (X ⊗ Y)=mass X*deg Y+deg X*mass Y:=by
 rw [deg_iso (β_ X Y),deg_tensor,mul_comm,add_comm,mul_comm]
@[simp] theorem liftCut_top (X:A.C):liftCut (⊤:Subobject X)=⊤:=
 Subobject.fmap_top _
@[simp] theorem liftCut_bot (X:A.C):liftCut (⊥:Subobject X)=⊥:=
 Subobject.fmap_bot _
lemma liftCut_mono:Monotone (liftCut (X:=X)):=
 fun _ _ h => Subobject.fmap_mono _ h
lemma liftCut_eq_mk (S:Subobject X):liftCut S=Subobject.mk (A.η.map S.arrow):=
 S.fmap_eq_mk _
@[simp] theorem size_liftCut (S:Subobject X):size (liftCut S)=mass (S:A.C):=by
 rw [liftCut_eq_mk,size_mk,len_generic]
lemma liftCut_eq_bot (S:Subobject X):liftCut S=⊥ ↔ Torsion (S:A.C):=by
 rw [← size_eq_zero,size_liftCut,mass_eq_zero]
lemma liftCut_sup (S T:Subobject X):liftCut (S⊔T)=liftCut S⊔liftCut T:=
 S.fmap_sup _ T
lemma liftCut_inf (S T:Subobject X):liftCut (S⊓T)=liftCut S⊓liftCut T:=
 S.fmap_inf _ T
lemma liftCut_push (f:X ⟶ Y) (S:Subobject X):
  liftCut (S.push f)=pushCut f (liftCut S):=
 S.fmap_push _ f
lemma liftCut_pull (f:X ⟶ Y) (T:Subobject Y):
  liftCut (T.pull f)=pullCut f (liftCut T):=
 T.fmap_pull _ f
lemma liftCut_image (f:X ⟶ Y):
  liftCut (imageSubobject f)=imageSubobject (A.η.map f):=
 Subobject.fmap_image _ _
lemma liftCut_kernel (f:X ⟶ Y):
  liftCut (kernelSubobject f)=kernelSubobject (A.η.map f):=
 Subobject.fmap_kernel _ _
lemma liftCut_eq_top (S:Subobject X):liftCut S=⊤ ↔ Torsion S.quot:=by
 rw [← mass_eq_zero,mass_quot,sub_eq_zero, ← size_liftCut, ← len_generic,
   ← size_eq_len_iff]
 exact eq_comm
lemma subdeg_le {S T:Subobject X} (h:S≤T) (he:liftCut S=liftCut T):
  subdeg S ≤ subdeg T :=
 deg_le_of_mono (S.ofLE T h) (by rw [← size_liftCut,he,size_liftCut])
lemma eq_of_subdeg_le {S T:Subobject X} (h:S≤T) (he:liftCut S=liftCut T)
  (hd : subdeg T ≤ subdeg S) : S = T :=
 A.weight.eq_of_le_of_size_le A.weight_faithful h
  ((weight_le_iff (by rw [← size_liftCut, ← he,size_liftCut])).mpr hd)
  Contravariant.AddLECancellable
lemma eq_bot_iff_isZero (S:Subobject X):S=⊥ ↔ IsZero (S:A.C):=
 (A.weight.size_eq_zero A.weight_faithful _).symm.trans
  (A.weight.len_eq_zero A.weight_faithful)
lemma Torsion.of_isZero (h:IsZero X):Torsion X:=
 ⟨A.η.map_isZero h⟩
lemma Torsion.of_mono (f:X ⟶ Y) [Mono f] (hy:Torsion Y):Torsion X:=
 ⟨hy.generic_zero.of_mono (A.η.map f)⟩
lemma Torsion.of_epi (f:X ⟶ Y) [Epi f] (hx:Torsion X):Torsion Y:=
 ⟨hx.generic_zero.of_epi (A.η.map f)⟩
instance:Torsion (0:A.C) := .of_isZero (isZero_zero _)
instance [h:Torsion X] (S:Subobject X):Torsion (S:A.C):=
 h.of_mono S.arrow
instance (f:X ⟶ Y) [h:Torsion X]:Torsion (kernel f):=
 h.of_mono (kernel.ι f)
instance (f:X ⟶ Y) [h:Torsion Y]:Torsion (cokernel f):=
 h.of_epi (cokernel.π f)
instance [h:Torsion X]:Torsion (X ⊗ Y):=
 mass_eq_zero.mp (by rw [mass_tensor,h.mass_zero,zero_mul])
instance [h:Torsion Y]:Torsion (X ⊗ Y):=
 mass_eq_zero.mp (by rw [mass_tensor,h.mass_zero,mul_zero])
instance [h:Torsion X] [h':Torsion Y]:Torsion (X ⊞ Y):=
 mass_eq_zero.mp (by rw [mass_biprod,h.mass_zero,h'.mass_zero,add_zero])
instance {ι:Type*} [Finite ι] (B:ι → A.C) [h : ∀ i,Torsion (B i)]:
  Torsion (⨁ B):=by
 cases nonempty_fintype ι
 rw [← mass_eq_zero,mass_biproduct]
 exact Finset.sum_eq_zero (fun i _ => (h i).mass_zero)
lemma size_eq_subdeg [h:Torsion X] (S:Subobject X):
  size S=subdeg S:=rfl
lemma bundle_iff_bot:Bundle X ↔ ∀ S:Subobject X,liftCut S=⊥ → S=⊥:=by
 simp only [liftCut_eq_bot,eq_bot_iff_isZero]
 constructor
 · exact fun h S hS => h.isZero_of_sub_torsion S hS.generic_zero
 · exact fun h => ⟨fun S hS => h S ⟨hS⟩⟩
lemma Bundle.eq_bot (h:Bundle X) (S:Subobject X) (hS:liftCut S=⊥):S=⊥:=
 bundle_iff_bot.mp h S hS
lemma Bundle.of_mono (f:X ⟶ Y) [Mono f] (h:Bundle Y):Bundle X:=by
 rw [bundle_iff_bot]
 intro S hS
 apply Subobject.push_injective f
 rw [Subobject.push_bot]
 apply h.eq_bot
 rw [liftCut_push,hS,pushCut,Subobject.push_bot]
instance [h:Bundle X] (S:Subobject X):Bundle (S:A.C):=
 h.of_mono S.arrow
instance [h:Bundle X] (f:X ⟶ Y):Bundle (kernel f):=
 h.of_mono (kernel.ι f)
lemma Bundle.of_isZero (h:IsZero X):Bundle X:=
 ⟨fun S _ => h.of_mono S.arrow⟩
instance:Bundle (0:A.C) := .of_isZero (isZero_zero _)
lemma Bundle.eq_zero_of_map (h:Bundle Y) {f:X ⟶ Y} (hf:A.η.map f=0):
  f=0:=by
 rw [← Subobject.image_eq_bot_iff]
 apply h.eq_bot
 rw [liftCut_image,hf,imageSubobject_zero]
lemma generic_map_injective [h:Bundle Y]:
  Function.Injective (A.η.map (X:=X) (Y:=Y)):=by
 intro f g e
 apply sub_eq_zero.mp
 apply h.eq_zero_of_map
 rw [A.η.map_sub,e,sub_self]
lemma Bundle.mono_of_map (h:Bundle X) {f:X ⟶ Y} (hf:Mono (A.η.map f)):
  Mono f:=by
 rw [← Subobject.kernel_eq_bot_iff]
 apply h.eq_bot
 rw [liftCut_kernel,Subobject.kernel_eq_bot_iff]
 exact hf
lemma mono_generic_iff [h:Bundle X] (f:X ⟶ Y):Mono (A.η.map f) ↔ Mono f:=
 ⟨h.mono_of_map,fun _ => inferInstance⟩
lemma Bundle.eq_zero_of_torsion (h:Bundle Y) (h':Torsion X) (f:X ⟶ Y):
  f=0:=
 h.eq_zero_of_map (h'.generic_zero.eq_of_src _ _)
lemma Bundle.isZero_of_torsion (h:Bundle X) (h':Torsion X):IsZero X:=
 (IsZero.iff_id_eq_zero _).mpr (h.eq_zero_of_torsion h' _)
lemma mass_eq_zero_iff [h:Bundle X]:mass X=0 ↔ IsZero X:=
 ⟨fun h' => h.isZero_of_torsion (mass_eq_zero.mp h'),mass_of_isZero⟩
lemma bundle_iff_hom:Bundle Y ↔ ∀ ⦃X:A.C⦄,Torsion X → ∀ f:X ⟶ Y,f=0:=by
 constructor
 · exact fun h _ h' => h.eq_zero_of_torsion h'
 intro h
 rw [bundle_iff_bot]
 intro S hS
 have hh:=h ((liftCut_eq_bot _).mp hS) S.arrow
 exact (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_bot_iff_zero.mpr hh)
instance [hx:Bundle X] [hy:Bundle Y]:Bundle (X ⊞ Y):=by
 rw [bundle_iff_hom]
 intro _ h f
 ext
 · rw [zero_comp]; exact hx.eq_zero_of_torsion h _
 · rw [zero_comp]; exact hy.eq_zero_of_torsion h _
instance {ι:Type*} [Finite ι] (B:ι → A.C) [hb : ∀ i,Bundle (B i)]:
  Bundle (⨁ B):=by
 rw [bundle_iff_hom]
 intro _ h f
 apply biproduct.hom_ext
 intro i
 rw [zero_comp]
 exact (hb i).eq_zero_of_torsion h _
lemma exists_bundle_epi (X:A.C):
  ∃ (B:A.C) (_:Bundle B) (f:B ⟶ X),Epi f:=by
 simpa only [bundle_iff] using A.bundle_cover X
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
lemma size_cut_top (X:A.C):size (⊤:Cut X)=mass X:=size_top _
theorem size_cut_le (S : Cut X) : size S ≤ mass X := size_le_len _
lemma size_eq_mass (S:Cut X):size S=mass X ↔ S=⊤:=size_eq_len_iff _
lemma pushCut_mono (f:X ⟶ Y):Monotone (pushCut f):=
 fun _ _ => Subobject.push_mono _
lemma pullCut_mono (f:X ⟶ Y):Monotone (pullCut f):=
 fun _ _ => Subobject.pull_mono _
lemma pushCut_le_iff {f:X ⟶ Y} {S:Cut X} {T:Cut Y}:
  pushCut f S≤T ↔ S≤pullCut f T:=
 Subobject.push_le_iff_le_pull
@[simp] theorem pushCut_id (S:Cut X):pushCut (𝟙 X) S=S:=by
 rw [pushCut,A.η.map_id,Subobject.push_id]
@[simp] theorem pullCut_id (S:Cut X):pullCut (𝟙 X) S=S:=by
 rw [pullCut,A.η.map_id,Subobject.pull_id]
lemma pushCut_comp (f:X ⟶ Y) (g:Y ⟶ Z) (S:Cut X):
  pushCut (f ≫ g) S=pushCut g (pushCut f S):=by
 rw [pushCut,A.η.map_comp,Subobject.push_comp]
lemma pullCut_comp (f:X ⟶ Y) (g:Y ⟶ Z) (S:Cut Z):
  pullCut (f ≫ g) S=pullCut f (pullCut g S):=by
 rw [pullCut,A.η.map_comp,Subobject.pull_comp]
@[simp] theorem pushCut_zero (S:Cut X):pushCut (0:X ⟶ Y) S=⊥:=by
 rw [pushCut,A.η.map_zero,Subobject.push_zero]
@[simp] theorem pullCut_zero (T:Cut Y):pullCut (0:X ⟶ Y) T=⊤:=by
 rw [pullCut,A.η.map_zero,Subobject.pull_zero]
lemma pushCut_bot (f:X ⟶ Y):pushCut f ⊥=⊥:=
 Subobject.push_bot _
lemma pullCut_top (f:X ⟶ Y):pullCut f ⊤=⊤:=
 Subobject.pull_top _
lemma pushCut_sup (f:X ⟶ Y) (S T:Cut X):
  pushCut f (S⊔T)=pushCut f S⊔pushCut f T:=
 Subobject.push_sup _ _ _
lemma pullCut_inf (f:X ⟶ Y) (S T:Cut Y):
  pullCut f (S⊓T)=pullCut f S⊓pullCut f T:=
 Subobject.pull_inf _ _ _
lemma pushCut_inf_pullCut (f:X ⟶ Y) (S:Cut X) (T:Cut Y):
  pushCut f (S⊓pullCut f T)=pushCut f S⊓T:=
 Subobject.push_inf_pull _ _ _
lemma pullCut_sup_pushCut (f:X ⟶ Y) (T:Cut Y) (S:Cut X):
  pullCut f (T⊔pushCut f S)=pullCut f T⊔S:=
 Subobject.pull_sup_push _ _ _
lemma pushCut_pullCut (f:X ⟶ Y) (T:Cut Y):
  pushCut f (pullCut f T)=pushCut f ⊤⊓T:=by
 rw [← pushCut_inf_pullCut,top_inf_eq]
lemma pullCut_pushCut (f:X ⟶ Y) (S:Cut X):
  pullCut f (pushCut f S)=pullCut f ⊥⊔S:=by
 rw [← pullCut_sup_pushCut,bot_sup_eq]
lemma pushCut_top (f:X ⟶ Y):pushCut f ⊤=liftCut (imageSubobject f):=by
 rw [pushCut,Subobject.push_top,liftCut_image]
lemma pullCut_bot (f:X ⟶ Y):pullCut f ⊥=liftCut (kernelSubobject f):=by
 rw [pullCut,Subobject.pull_bot,liftCut_kernel]
@[simp] theorem pushCut_arrow_top (S:Subobject X):
  pushCut S.arrow ⊤=liftCut S:=by
 rw [pushCut_top,imageSubobject_mono,Subobject.mk_arrow]
@[simp] theorem pullCut_proj_bot (S:Subobject X):
  pullCut S.proj ⊥=liftCut S:=by
 rw [pullCut_bot, ← Subobject.pull_bot,Subobject.pull_proj_bot]
lemma pushCut_iso (e:X ≅ Y) (S:Cut X):
  pushCut e.hom S=pullCut e.inv S:=
 Subobject.push_iso (A.η.mapIso e) S
lemma pullCut_iso (e:X ≅ Y) (T:Cut Y):
  pullCut e.hom T=pushCut e.inv T:=
 (pushCut_iso e.symm T).symm
section Injective
variable (f:X ⟶ Y) [Mono (A.η.map f)]
lemma pullCut_pushCut_of_mono (S:Cut X):
  pullCut f (pushCut f S)=S:=
 Subobject.pull_push_of_mono _ _
lemma pushCut_inf (S T:Cut X):
  pushCut f (S⊓T)=pushCut f S⊓pushCut f T:=
 Subobject.push_inf _ _ _
lemma pushCut_injective:Function.Injective (pushCut f):=
 Subobject.push_injective _
lemma pushCut_le_pushCut_iff {S T:Cut X}:pushCut f S≤pushCut f T ↔ S≤T:=
 Subobject.push_le_push_iff _
lemma pullCut_bot_of_mono:pullCut f ⊥=⊥:=by
 rw [pullCut,Subobject.pull_bot,Subobject.kernel_eq_bot_iff]
 infer_instance
end Injective
section Surjective
variable (f:X ⟶ Y) [Epi (A.η.map f)]
lemma pushCut_pullCut_of_epi (T:Cut Y):
  pushCut f (pullCut f T)=T:=
 Subobject.push_pull_of_epi _ _
lemma pullCut_sup (S T:Cut Y):
  pullCut f (S⊔T)=pullCut f S⊔pullCut f T:=
 Subobject.pull_sup _ _ _
lemma pullCut_injective:Function.Injective (pullCut f):=
 Subobject.pull_injective _
lemma pullCut_le_pullCut_iff {S T:Cut Y}:pullCut f S≤pullCut f T ↔ S≤T:=
 Subobject.pull_le_pull_iff _
lemma pushCut_top_of_epi:pushCut f ⊤=⊤:=by
 rw [pushCut,Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
end Surjective
variable {S T:Subobject X}
lemma Saturated.bundle (h:Saturated S):Bundle S.quot:=h
lemma saturated_iff:
  Saturated S ↔ ∀ T:Subobject X,liftCut T≤liftCut S → T≤S:=by
 rw [Saturated,bundle_iff_bot]
 constructor
 · intro h T hT
   rw [← Subobject.pull_proj_bot S, ← Subobject.push_le_iff_le_pull,le_bot_iff]
   apply h
   rw [liftCut_push, ← le_bot_iff,pushCut_le_iff,pullCut_proj_bot]
   exact hT
 intro h T hT
 rw [← le_bot_iff, ← Subobject.pull_le_pull_iff S.proj,Subobject.pull_proj_bot]
 apply h
 rw [liftCut_pull,hT,pullCut_proj_bot]
lemma Saturated.le_iff (h:Saturated S):
  T≤S ↔ liftCut T≤liftCut S:=
 ⟨fun e => liftCut_mono e,saturated_iff.mp h _⟩
lemma Saturated.injective (hs:Saturated S) (ht:Saturated T)
  (e:liftCut S=liftCut T):S=T:=
 le_antisymm (ht.le_iff.mpr e.le) (hs.le_iff.mpr e.ge)
@[simp] theorem saturated_top (X:A.C):Saturated (⊤:Subobject X):=
 saturated_iff.mpr (fun _ _ => le_top)
lemma saturated_bot_iff:Saturated (⊥:Subobject X) ↔ Bundle X:=by
 simp only [saturated_iff,liftCut_bot,le_bot_iff,bundle_iff_bot]
lemma saturated_bot (X:A.C) [Bundle X]:Saturated (⊥:Subobject X):=
 saturated_bot_iff.mpr inferInstance
lemma Saturated.inf (hs:Saturated S) (ht:Saturated T):
  Saturated (S⊓T):=by
 rw [saturated_iff,liftCut_inf]
 intro U h
 rw [le_inf_iff,hs.le_iff,ht.le_iff]
 exact le_inf_iff.mp h
lemma Saturated.pull {U:Subobject Y} (h:Saturated U) (f:X ⟶ Y):
  Saturated (U.pull f):=by
 rw [saturated_iff,liftCut_pull]
 intro V hV
 rw [← Subobject.push_le_iff_le_pull,h.le_iff,liftCut_push,pushCut_le_iff]
 exact hV
lemma saturated_kernel (f:X ⟶ Y) [Bundle Y]:
  Saturated (kernelSubobject f):=by
 rw [← Subobject.pull_bot]
 exact (saturated_bot _).pull f
lemma Saturated.push (hs:Saturated S) (f:X ⟶ Y)
  (him:Saturated (imageSubobject f)) (hk:kernelSubobject f≤S):
  Saturated (S.push f):=by
 rw [saturated_iff]
 intro T hT
 have hle : T ≤ imageSubobject f :=
  him.le_iff.mpr (hT.trans (liftCut_mono (Subobject.push_le_image _ _)))
 rw [← Subobject.push_pull_of_le hle]
 apply Subobject.push_mono
 rw [hs.le_iff,liftCut_pull]
 apply (pullCut_mono f hT).trans
 rw [← liftCut_pull,Subobject.pull_push_of_le hk]
lemma saturated_image_of_epi (f:X ⟶ Y) [Epi f]:
  Saturated (imageSubobject f):=by
 rw [Subobject.image_eq_top_iff.mpr inferInstance]
 exact saturated_top _
@[simp] theorem rational_liftCut (S:Subobject X):Rational (liftCut S):=
 ⟨S,rfl⟩
@[simp] theorem rational_top (X:A.C):Rational (⊤:Cut X):=
 ⟨⊤,liftCut_top _⟩
@[simp] theorem rational_bot (X:A.C):Rational (⊥:Cut X):=
 ⟨⊥,liftCut_bot _⟩
variable {U V:Cut X}
lemma Rational.inf (hu:Rational U) (hv:Rational V):
  Rational (U⊓V):=by
 obtain ⟨U,rfl⟩:=hu; obtain ⟨V,rfl⟩:=hv
 exact ⟨_,liftCut_inf U V⟩
lemma Rational.sup (hu:Rational U) (hv:Rational V):
  Rational (U⊔V):=by
 obtain ⟨U,rfl⟩:=hu; obtain ⟨V,rfl⟩:=hv
 exact ⟨_,liftCut_sup U V⟩
lemma Rational.push (hu:Rational U) (f:X ⟶ Y):
  Rational (pushCut f U):=by
 obtain ⟨U,rfl⟩:=hu
 exact ⟨_,liftCut_push f U⟩
lemma Rational.pull {V:Cut Y} (hv:Rational V) (f:X ⟶ Y):
  Rational (pullCut f V):=by
 obtain ⟨V,rfl⟩:=hv
 exact ⟨_,liftCut_pull f V⟩
lemma rational_push_iff (f:X ⟶ Y) [Mono (A.η.map f)]:
  Rational (pushCut f U) ↔ Rational U:=by
 refine ⟨fun h => ?_,fun h => h.push f⟩
 rw [← pullCut_pushCut_of_mono f U]
 exact h.pull f
lemma rational_pull_iff {V:Cut Y} (f:X ⟶ Y) [Epi (A.η.map f)]:
  Rational (pullCut f V) ↔ Rational V:=by
 refine ⟨fun h => ?_,fun h => h.pull f⟩
 rw [← pushCut_pullCut_of_epi f V]
 exact h.push f
private lemma exists_sat_bot (X:A.C):
  ∃ T:Subobject X,liftCut T=⊥∧Saturated T:=by
 obtain ⟨T,hT,h⟩:=A.largest_torsion X
 have ht:=(liftCut_eq_bot T).mpr ⟨hT⟩
 refine ⟨T,ht,saturated_iff.mpr ?_⟩
 rw [ht]
 intro S hs
 exact h ((liftCut_eq_bot S).mp (le_bot_iff.mp hs)).generic_zero
lemma Rational.exists_sat (hu:Rational U):
  ∃ S:Subobject X,liftCut S=U∧Saturated S:=by
 obtain ⟨S,rfl⟩:=hu
 obtain ⟨T,ht,hT⟩:=exists_sat_bot S.quot
 refine ⟨_, ?_,hT.pull S.proj⟩
 rw [liftCut_pull,ht,pullCut_proj_bot]
lemma Rational.liftCut_sat (hu:Rational U):
  liftCut (sat U)=U:=by
 rw [sat,dite_eq_left hu.exists_sat]
 exact hu.exists_sat.choose_spec.1
lemma Rational.saturated (hu:Rational U):
  Saturated (sat U):=by
 rw [sat,dite_eq_left hu.exists_sat]
 exact hu.exists_sat.choose_spec.2
lemma Rational.le_sat_iff (hu:Rational U):
  S ≤ sat U ↔ liftCut S ≤ U := by
 rw [hu.saturated.le_iff,hu.liftCut_sat]
lemma Rational.sat_le_sat_iff (hu:Rational U) (hv:Rational V):
  sat U ≤ sat V ↔ U ≤ V := by
 rw [hv.le_sat_iff,hu.liftCut_sat]
lemma Rational.sat_mono (hu:Rational U) (hv:Rational V):
  U ≤ V → sat U ≤ sat V :=
 (hu.sat_le_sat_iff hv).mpr
lemma Saturated.sat_liftCut (hs:Saturated S):
  sat (liftCut S)=S:=
 (rational_liftCut S).saturated.injective hs (rational_liftCut S).liftCut_sat
lemma Saturated.sat_eq (hs:Saturated S) (h:liftCut S=U):sat U=S:=
 h ▸ hs.sat_liftCut
theorem le_sat_liftCut (S : Subobject X) : S ≤ sat (liftCut S) :=
 (rational_liftCut S).le_sat_iff.mpr le_rfl
@[simp] theorem sat_top (X:A.C):sat (⊤:Cut X)=⊤:=
 (saturated_top X).sat_eq (liftCut_top _)
@[simp] theorem sat_bot (X:A.C) [Bundle X]:sat (⊥:Cut X)=⊥:=
 (saturated_bot X).sat_eq (liftCut_bot _)
lemma Rational.sat_inf (hu:Rational U) (hv:Rational V):
  sat (U⊓V)=sat U⊓sat V:=
 (hu.saturated.inf hv.saturated).sat_eq (by rw [liftCut_inf,hu.liftCut_sat,hv.liftCut_sat])
lemma Rational.sup_sat_le (hu:Rational U) (hv:Rational V):
  sat U ⊔ sat V ≤ sat (U ⊔ V) :=
 (hu.sup hv).le_sat_iff.mpr (by rw [liftCut_sup,hu.liftCut_sat,hv.liftCut_sat])
lemma Rational.sat_pull {V:Cut Y} (hv:Rational V) (f:X ⟶ Y):
  sat (pullCut f V)=(sat V).pull f:=
 (hv.saturated.pull f).sat_eq (by rw [liftCut_pull,hv.liftCut_sat])
lemma Rational.push_sat_le (hu:Rational U) (f:X ⟶ Y):
  (sat U).push f ≤ sat (pushCut f U) :=
 (hu.push f).le_sat_iff.mpr (by rw [liftCut_push,hu.liftCut_sat])
lemma Rational.sat_push (hu:Rational U) (f:X ⟶ Y)
  (him:Saturated (imageSubobject f)) (hk:pullCut f ⊥≤U):
  sat (pushCut f U)=(sat U).push f:=by
 rw [pullCut_bot, ← hu.le_sat_iff] at hk
 exact (hu.saturated.push f him hk).sat_eq (by rw [liftCut_push,hu.liftCut_sat])
lemma Rational.sat_push_mono (hu:Rational U) (f:X ⟶ Y) [Mono (A.η.map f)]
  (him:Saturated (imageSubobject f)):
  sat (pushCut f U)=(sat U).push f:=
 hu.sat_push f him ((pullCut_bot_of_mono f).le.trans bot_le)
lemma Rational.mass_sat (hu:Rational U):mass (sat U:A.C)=size U:=by
 rw [← size_liftCut,hu.liftCut_sat]
lemma sat_of_not_rational (hu : ¬ Rational U):sat U=⊥:=by
 rw [sat,dite_eq_right]
 rintro ⟨T,ht,_⟩
 exact hu ⟨T,ht⟩
lemma liftCut_sat_le (U:Cut X):liftCut (sat U)≤U:=by
 by_cases hu:Rational U
 · exact hu.liftCut_sat.le
 rw [sat_of_not_rational hu,liftCut_bot]
 exact bot_le
lemma saturated_sat [Bundle X] (U:Cut X):Saturated (sat U):=by
 by_cases hu:Rational U
 · exact hu.saturated
 rw [sat_of_not_rational hu]
 exact saturated_bot _
instance [Bundle X] (U:Cut X):Bundle (sat U).quot:=
 (saturated_sat U).bundle
instance (X:A.C):Bundle (sat (⊥:Cut X)).quot:=
 (rational_bot X).saturated.bundle
instance (X:A.C):Torsion (sat (⊥:Cut X):A.C):=
 (liftCut_eq_bot _).mp (rational_bot X).liftCut_sat
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
structure Depth (A:Arith.{u}) where
 sub:Subobject (𝟙_ A.C)
 isEquivalence:(tensorRight (sub:A.C)).IsEquivalence
 full:IsIso (A.η.map sub.arrow)
lemma Depth.ext {A:Arith.{u}} {a₁ a₂:Depth A}
  (h1:a₁.sub=a₂.sub):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Depth.mk.injEq]
 exact h1
namespace Depth
variable (d e:Depth A)
abbrev obj:A.C:=d.sub
abbrev ι:d.obj ⟶ 𝟙_ A.C:=d.sub.arrow
instance:(tensorRight d.obj).IsEquivalence:=d.isEquivalence
instance:IsIso (A.η.map d.ι):=d.full
instance:Zero (Depth A) where
 zero:={
  sub:=⊤
  isEquivalence:=Functor.isEquivalence_of_iso
   ((tensoringRight A.C).mapIso (asIso (⊤:Subobject (𝟙_ A.C)).arrow)
    ≪≫ rightUnitorNatIso A.C).symm
  full:=by infer_instance
 }
def prod:d.obj ⊗ e.obj ⟶ 𝟙_ A.C:=
 (d.ι ⊗ₘ e.ι) ≫ (ρ_ _).hom
instance:Mono (prod d e):=by
 unfold prod
 rw [tensorHom_def]
 have:Mono (d.ι ▷ e.obj):=(tensorRight e.obj).map_mono d.ι
 infer_instance
instance:IsIso (A.η.map (prod d e)):=by
 unfold prod
 rw [Functor.map_comp,Functor.Monoidal.map_tensor]
 infer_instance
instance:Add (Depth A) where
 add d e:={
  sub:=Subobject.mk (prod d e)
  isEquivalence:=Functor.isEquivalence_of_iso
   ((tensoringRight A.C).mapIso (Subobject.underlyingIso (prod d e))
    ≪≫ tensorRightTensor _ _).symm
  full:=by rw [← Subobject.underlyingIso_hom_comp_eq_mk,Functor.map_comp]; infer_instance
 }
@[simp] theorem zero_sub:(0:Depth A).sub=⊤:=rfl
instance:IsIso (ι (0:Depth A)):=inferInstanceAs (IsIso (⊤:Subobject (𝟙_ A.C)).arrow)
def addIso:(d+e).obj ≅ d.obj ⊗ e.obj:=Subobject.underlyingIso (prod d e)
@[simp]
lemma addIso_inv_ι:
  (addIso d e).inv ≫ (d+e).ι=(d.ι ⊗ₘ e.ι) ≫ (ρ_ _).hom:=by
 rw [Iso.inv_comp_eq]
 exact (Subobject.underlyingIso_hom_comp_eq_mk (prod d e)).symm
@[simp] lemma addIso_inv_ι_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (addIso d e).inv ≫ (d+e).ι ≫ BXw=(d.ι ⊗ₘ e.ι) ≫ (ρ_ _).hom ≫ BXw:=by
 apply BX.Follow.two
 apply addIso_inv_ι <;> assumption
lemma eq_of_iso (i:d.obj ≅ e.obj) (h:i.hom ≫ e.ι=d.ι):d=e:=
 Depth.ext (Subobject.eq_of_comm i h)
lemma comm:d+e=e+d:=by
 apply Depth.ext
 apply Subobject.mk_eq_mk_of_comm _ _ (β_ _ _)
 unfold prod
 rw [← BraidedCategory.braiding_naturality_assoc]
 simp
 monoidal
lemma plus_zero:d+0=d:=by
 symm
 apply eq_of_iso _ _ ((ρ_ _).symm ≪≫
  (whiskerLeftIso _ (asIso (ι (0:Depth A)))).symm ≪≫ (addIso d 0).symm)
 simp [whiskerLeft_comp_tensorHom_assoc]
lemma assoc (x:Depth A):(d+e)+x=d+(e+x):=by
 apply Depth.ext
 apply Subobject.mk_eq_mk_of_comm _ _
  (whiskerRightIso (addIso d e) _ ≪≫ α_ _ _ _ ≪≫ (whiskerLeftIso _ (addIso e x)).symm)
 unfold prod
 simp
 rw [← cancel_epi ((addIso d e).inv ▷ x.obj), ← comp_whiskerRight_assoc]
 rw [whiskerLeft_comp_tensorHom_assoc,whiskerRight_comp_tensorHom_assoc,addIso_inv_ι,addIso_inv_ι]
 simp
 monoidal
instance:AddCommMonoid (Depth A) :=
 { add_zero:=plus_zero
 , zero_add d:=(comm 0 d).trans (plus_zero d)
 , add_comm:=comm
 , add_assoc:=assoc
 , nsmul:=nsmulRec }
instance:PartialOrder (Depth A):=
 PartialOrder.lift (fun d => OrderDual.toDual d.sub) (fun _ _ => Depth.ext)
lemma le_def:d≤e ↔ e.sub≤d.sub:=Iff.rfl
def cost:ℝ := -deg d.obj
abbrev functor:A.C ⥤ A.C:=tensorRight d.obj
def transition:d.functor ⟶ 𝟭 A.C:=
 (tensoringRight A.C).map d.ι ≫ (rightUnitorNatIso A.C).hom
def tr (X:A.C):X ⊗ d.obj ⟶ X:=
 (X ◁ d.ι) ≫ (ρ_ X).hom
def down (X:A.C):Subobject X:=
 imageSubobject (d.tr X)
def onSub {X:A.C} (S:Subobject X):Subobject X:=
 (d.down S).push S.arrow
def Kills (X:A.C):Prop:=d.tr X=0
abbrev red (X:A.C):A.C:=(d.down X).quot
abbrev π (X:A.C):X ⟶ d.red X:=(d.down X).proj
def Coprm:Prop:=d.sub⊔e.sub=⊤
end Depth
structure Shift (A:Arith.{u}) where
 weight:ℝ
 weight_pos:0<weight
 toFun:ℝ → Depth A
 map_add' (s t : ℝ) : 0 ≤ s → 0 ≤ t → toFun (s+t) = toFun s + toFun t
 of_nonpos' (s:ℝ):s≤0 → toFun s=0
 cost_apply' (s:ℝ):(toFun s).cost=weight*max s 0
instance:CoeFun (Shift A) (fun _ => ℝ → Depth A):=⟨Shift.toFun⟩
namespace Shift
variable (v w:Shift A) {s t:ℝ}
lemma map_add (hs : 0 ≤ s) (ht : 0 ≤ t) : v (s+t) = v s + v t := v.map_add' s t hs ht
lemma of_nonpos (hs:s≤0):v s=0:=v.of_nonpos' s hs
@[simp] lemma map_zero:v 0=0:=v.of_nonpos le_rfl
lemma cost_apply (hs : 0 ≤ s) : (v s).cost = v.weight * s :=
 (v.cost_apply' s).trans (by rw [max_eq_left hs])
def Coprm:Prop := ∀ s t,(v s).Coprm (w t)
end Shift
end BSD.P2.H
end CurveBSD
end
section
open CurveBSD
namespace CurveBSD.BSD.Common
open CurveBSD
open IntermediateField
def gaussian:IntermediateField ℚ (AlgebraicClosure ℚ):=ℚ⟮iQbar⟯
lemma iQbar_ne_zero:iQbar≠0:=
 fun h ↦ Complex.I_ne_zero (by rw [← qbarComplex_iQbar,h,map_zero])
lemma iQbar_isPrimitiveRoot:IsPrimitiveRoot iQbar 4:=by
 rw [IsPrimitiveRoot.iff_orderOf]
 apply orderOf_eq_prime_pow (p:=2) (n:=1)
 · norm_num [iQbar_sq]
 · change iQbar^(2*2)=1
   rw [pow_mul,iQbar_sq]
   norm_num
instance:IsCyclotomicExtension {4} ℚ gaussian:=
 iQbar_isPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension _
instance:FiniteDimensional ℚ gaussian:=
 adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral iQbar)
instance:IsGalois ℚ gaussian:=IsCyclotomicExtension.isGalois {4} _ _
instance:NumberField gaussian:={}
lemma mem_gaussSub (g:GalAbs ℚ):g∈gaussSub ↔ g iQbar=iQbar:=Iff.rfl
def gaussChar:GalAbs ℚ →* ℤˣ:=ZMod.χ₄.geo.toHomUnits
lemma val_gaussChar (g:GalAbs ℚ):
  (gaussChar g).val=ZMod.χ₄ (cycMod ℚ 4 g):=by
 have h : ∀ a:(ZMod 4)ˣ,a⁻¹=a:=by decide
 change ZMod.χ₄.geo g=_
 rw [MulChar.geo_apply,h]
lemma gal_iQbar (g:GalAbs ℚ):g iQbar=(gaussChar g).val•iQbar:=by
 rw [cycMod_spec g iQbar_isPrimitiveRoot.pow_eq_one,val_gaussChar]
 have h : ∀ a:(ZMod 4)ˣ,a.val=1∨a.val=3:=by decide
 rcases h (cycMod ℚ 4 g) with h|h
 · simp [h,show (1:ZMod 4).val=1 from rfl]
 · rw [h]
   rw [show ZMod.χ₄ 3 = -1 from by decide]
   change iQbar^(2+1)=_
   rw [pow_succ,iQbar_sq,neg_one_mul,neg_one_smul]
lemma gal_iQbar_eq (g:GalAbs ℚ) (a:ℤˣ):
  g iQbar=a.val•iQbar ↔ gaussChar g=a:=by
 rw [gal_iQbar,zsmul_eq_mul,zsmul_eq_mul,mul_left_inj' iQbar_ne_zero,Int.cast_inj,
  Units.val_inj]
lemma gaussChar_eq_one (g:GalAbs ℚ):gaussChar g=1 ↔ g∈gaussSub:=by
 rw [← gal_iQbar_eq,Units.val_one,one_smul,mem_gaussSub]
lemma gaussChar_ker:gaussChar.ker=gaussSub.toSubgroup:=
 Subgroup.ext gaussChar_eq_one
@[simp] theorem qbarConj_iQbar:qbarConj iQbar = -iQbar:=qbarComplex.injective (by simp)
@[simp] theorem gaussChar_qbarConj:gaussChar qbarConj = -1:=by
 rw [← gal_iQbar_eq,qbarConj_iQbar]
 simp
instance:gaussSub.toSubgroup.Normal:=gaussChar_ker ▸ gaussChar.normal_ker
end CurveBSD.BSD.Common
end
section
open CurveBSD MulChar
namespace CurveBSD
open CurveBSD
namespace BSD.Common
open scoped BSD.LocalNorm
section Local
variable {F:Type*} [NontriviallyNormedField F] [LocalFld F]
lemma cycMod_localFrob {n:ℕ} [NeZero n] (hn : ‖(n:F)‖ = 1):
  (cycMod F n (localFrob F)).val=Nat.card (LocalRes F):=
 cycMod_local_power hn _ (localFrob_spec F)
lemma cyc_localFrob {ℓ:Nat.Primes} (hℓ : ‖(ℓ.val:F)‖ = 1):
  (cyc F ℓ (localFrob F)).val=Nat.card (LocalRes F):=
 cyc_local_power hℓ _ (localFrob_spec F)
end Local
section Finite
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
lemma cycMod_arithFrob {n:ℕ} [NeZero n] (hn : ¬v.p.val∣n):
  (cycMod K n v.arithFrob).val=v.q:=by
 rw [FPlace.arithFrob,cycMod_loc,cycMod_localFrob (norm_nat_one v hn),v.card_localRes]
lemma cyc_arithFrob {ℓ:Nat.Primes} (h:v.p≠ℓ):
  (cyc K ℓ v.arithFrob).val=v.q:=by
 rw [FPlace.arithFrob,cyc_loc,cyc_localFrob (norm_prime_one v h),v.card_localRes]
end Finite
section Gaussian
variable (v:FPlace ℚ)
end Gaussian
end BSD.Common
namespace MulChar
open MulChar
open BSD Common
variable {R:Type*} [CommMonoidWithZero R] {n:ℕ} [NeZero n]
variable (χ:DirichletCharacter R n) (v:FPlace ℚ)
end MulChar
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Common
namespace Dirichlet
private abbrev inf:Place ℚ := .infinite ratInf
private def pos (x:inf.Completionˣ):=(0:ℝ)<(x:ℝ)
private def target:(v:Place ℚ) → Subgroup v.Completionˣ
 | .finite p => U (.finite p)
 | .infinite () => {
    carrier:={x | pos x}
    one_mem':=zero_lt_one (α:=ℝ)
    mul_mem':=mul_pos (α:=ℝ)
    inv_mem':=fun {x} h => by
     change (0:ℝ)<((x⁻¹:_ˣ):ℝ)
     rw [Units.val_inv_eq_inv_val,inv_pos]
     exact h }
private def slice:Subgroup (Ide ℚ) where
 carrier:={x | ∀ v,x v∈target v}
 one_mem' v:=(target v).one_mem
 mul_mem' a b v:=(target v).mul_mem (a v) (b v)
 inv_mem' a v:=(target v).inv_mem (a v)
private lemma slice_open:IsOpen (slice:Set (Ide ℚ)):=by
 refine slice.isOpen_of_mem_nhds (g:=1) (RP.box_nhds U_open
  (B:=fun v => target v) ?_ (Place.eventually_cofinite_iff.mpr
   (Eventually.of_forall fun _ => Set.Subset.rfl)))
 rintro (p|⟨⟩)
 · exact (U_open _).mem_nhds (U _).one_mem
 · have h:ContinuousAt (Units.val:ℝˣ → ℝ) 1:=Units.continuous_val.continuousAt
   exact h (Ioi_mem_nhds (show (0:ℝ)<((1:ℝˣ):ℝ) from zero_lt_one))
private lemma mod_eq (v:Place ℚ) (x):modAt v x = ‖(x:v.Completion)‖ := by
 change (_:ℝ)^v.localDegree=_
 rw [Place.localDegree_rat,pow_one]
private lemma slice_unique {x:Ide ℚ} (h:x∈slice) (e:q x=1):x=1:=by
 have i:modAt inf (x inf)=1:=by
  have M:=modulus_q x
  rw [e,map_one,finprod_eq_single _ inf] at M
  · exact M.symm
  · rintro (p|⟨⟩) hz
    · rw [mod_eq]
      exact (U_finite _ _).mp (h _)
    · exact (hz rfl).elim
 rw [mod_eq] at i
 have p:(0:ℝ)<x inf:=h inf
 obtain ⟨y,rfl⟩:=(QuotientGroup.eq_one_iff x).mp e
 have:y=1:=by
  ext
  apply (algebraMap ℚ ℝ).injective
  rw [Units.val_one,map_one]
  change ‖algebraMap ℚ ℝ y‖ = 1 at i
  change (0:ℝ)<algebraMap ℚ ℝ y at p
  rwa [Real.norm_of_nonneg p.le] at i
 rw [this,map_one]
private def pr (p:Nat.Primes):ℚˣ:=Units.mk0 p.val (by exact_mod_cast p.2.ne_zero)
private lemma pr_at (p:Nat.Primes) (v:Place ℚ):
  (atPlace v (pr p):v.Completion)=p.val:=map_natCast (algebraMap ℚ _) _
private lemma pr_mem (p:Nat.Primes) (v:Place ℚ) (h:v ≠ .finite p):
  atPlace v (pr p)∈target v:=by
 rcases v with q|⟨⟩
 · rw [target,U_finite,pr_at]
   exact Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes q.p.2 p.2).mpr (fun e => h (congrArg Place.finite (Subtype.ext e))))
 · change (0:ℝ)<atPlace inf _
   rw [pr_at]
   exact Nat.cast_pos.mpr p.2.pos
private lemma correct (p:FPlace ℚ) (x:p.Completionˣ) (n:ℤ)
  (h:modAt (.finite p) x=(p.p.val:ℝ)^(-n)):
  inject (.finite p) x/principal ℚ (pr p.p^n)∈slice:=by
 intro v
 rw [RestrictedProduct.div_apply,principal_apply,map_zpow]
 by_cases e:v = .finite p
 · subst v
   rw [mod_eq] at h
   have np : ‖(p.p.val:(Place.finite p).Completion)‖ = (p.p.val:ℝ)⁻¹:=Padic.norm_p
   rw [inject_same,target,U_finite,Units.val_div_eq_div_val,norm_div,h,
    Units.val_zpow_eq_zpow_val,norm_zpow,pr_at,np,inv_zpow,zpow_neg]
   exact div_self (inv_ne_zero (zpow_ne_zero _ (by exact_mod_cast p.p.2.ne_zero)))
 · rw [inject_ne _ _ _ e,one_div]
   exact (target v).inv_mem ((target v).zpow_mem (pr_mem p _ e) _)
private lemma slice_all (c:Classes ℚ) : ∃ x∈slice,q x=c:=by
 change c∈slice.map q
 suffices slice.map q=⊤ by rw [this]; exact trivial
 refine top_of_tail _ (open_q.isOpenMap _ slice_open) (Place.eventually_cofinite_iff.mpr ?_)
 exact Eventually.of_forall fun p x =>
  ⟨_,correct p x _ (DVR.mod p x),by rw [map_div,q_one,div_one]; rfl⟩
private def rep (c:Classes ℚ):Ide ℚ:=(slice_all c).choose
private lemma mem (c):rep c∈slice:=(slice_all c).choose_spec.1
private lemma qrep (c):q (rep c)=c:=(slice_all c).choose_spec.2
private lemma rep_eq {c x} (h:x∈slice) (e:q x=c):rep c=x:=
 div_eq_one.mp (slice_unique (slice.div_mem (mem _) h) (by rw [map_div,qrep,e,div_self']))
variable (r:Nat.Primes)
private def u (c:Classes ℚ):ℤ_[r]:=
 ⟨((rep c (.finite (ratPlace r)))⁻¹:_ˣ),
  ((U_finite _ _).mp ((target (.finite (ratPlace r))).inv_mem (mem c _))).le⟩
private def modHom:Classes ℚ →* ZMod r.val:=
 (PadicInt.toZMod (p:=r.val)).toMonoidHom.comp {
  toFun:=u r
  map_one':=by
   apply Subtype.ext
   simp only [u,rep_eq slice.one_mem (map_one q),one_apply,inv_one]
   rfl
  map_mul':=by
   intro c d
   have e:rep (c*d)=rep c*rep d:=
    rep_eq (slice.mul_mem (mem _) (mem _)) (by rw [map_mul,qrep,qrep])
   apply Subtype.ext
   simp only [u,e,mul_apply,mul_inv]
   rfl }
private lemma small : ∀ᶠ y in 𝓝 1,modHom r y=1:=by
 rw [← map_one (q (K:=ℚ)), ← open_q.map_nhds_eq,eventually_map]
 let v:=Place.finite (ratPlace r)
 have near : ∀ᶠ x:Ide ℚ in 𝓝 1, ‖((x v)⁻¹:_ˣ)-(1:v.Completion)‖ < 1:=
  by
   have ev:Continuous (fun x:Ide ℚ => x v):=continuous_eval v
   have c:Continuous (fun x:Ide ℚ => ‖((x v)⁻¹:_ˣ)-(1:v.Completion)‖):=
    (Units.continuous_val.comp ev.inv |>.sub (continuous_const (y:=(1:v.Completion)))).norm
   exact (c.tendsto (1:Ide ℚ)) (gt_mem_nhds (show ‖(((1:Ide ℚ) v)⁻¹:_ˣ)-(1:v.Completion)‖ < (1:ℝ) by simp))
 filter_upwards [slice_open.mem_nhds slice.one_mem,near] with x hx h
 change PadicInt.toZMod (u r (q x))=1
 rw [← map_one (PadicInt.toZMod (p:=r.val)), ← sub_eq_zero, ← map_sub,
  ← RingHom.mem_ker,PadicInt.ker_toZMod]
 change ¬ IsUnit _
 rw [PadicInt.isUnit_iff]
 have g : ‖u r (q x)-1‖ < 1:=by
  simp only [u,rep_eq hx rfl]
  exact h
 exact g.ne
private lemma eval (p:FPlace ℚ) (ne:p.p≠r) (x:p.Completionˣ) (n:ℕ)
  (h:modAt (.finite p) x=(p.p.val:ℝ)^(-(n:ℤ))):
  modHom r (lip (.finite p) x)=(p.p.val:ZMod r.val)^n:=by
 have pv:Place.finite (ratPlace r) ≠ .finite p:=fun e => ne (Place.finite.inj e).symm
 have z:u r (lip (.finite p) x)=(p.p.val:ℤ_[r])^n:=by
  apply Subtype.ext
  simp only [u,rep_eq (correct p x _ h)
   (c:=lip (.finite p) x) (by rw [map_div,q_one,div_one]; rfl),zpow_natCast,
   div_apply,inject_ne _ _ _ pv,one_div,inv_inv,principal_apply]
  rw [map_pow,Units.val_pow_eq_pow_val,pr_at]
  exact (PadicInt.coe_pow _ _).trans (by simp) |>.symm
 change PadicInt.toZMod (u _ _)=_
 rw [z,map_pow,map_natCast]
private lemma minus:modHom r (lip inf (-1)) = -1:=by
 have m (v:Place ℚ):atPlace v (-1) = -1:=
  Units.ext (show algebraMap ℚ v.Completion (-1) = -1 by simp)
 have good:inject inf (-1)*principal ℚ (-1)∈slice:=by
  intro v
  rw [mul_apply,principal_apply,m]
  rcases v with p|⟨⟩
  · rw [inject_ne _ _ _ (by intro e; cases e),one_mul,target,U_finite]
    simp
  · change inject inf (-1) inf * -1∈target inf
    rw [inject_same,neg_one_mul,neg_neg]
    exact (target inf).one_mem
 have z:u r (lip inf (-1)) = -1:=by
  apply Subtype.ext
  simp only [u,rep_eq good (c:=lip inf (-1)) (by rw [map_mul,q_one]; exact mul_one (lip inf (-1))),
   mul_apply,inject_ne inf _ (.finite (ratPlace r)) (by intro e; cases e),
   one_mul,principal_apply,m]
  simp
 change PadicInt.toZMod (u _ _)=_
 rw [z,map_neg,map_one]
variable {K:Type} [Field K] [NumberField K] [Places K]
variable (K)
def cycClass:Classes K →* (ZMod r.val)ˣ:=
 (modHom r).toHomUnits.comp (normClass ℚ)
lemma cycClass_small : ∀ᶠ x in 𝓝 1,cycClass r K x=1:=by
 have t:Tendsto (normClass ℚ (L:=K)) (𝓝 1) (𝓝 1):=
  map_one (normClass ℚ (L:=K)) ▸ normClass_cont.tendsto _
 exact (t.eventually (small r)).mono fun _ h => Units.ext h
variable {K}
private lemma norm_minus {p:Place ℚ} (w:Fiber K p) (h:w.1.localDegree=1):
  letI:=w.1.completionAlg w.2
  normTo p.Completion (-1:w.1.Completionˣ) = -1:=by
 let:=w.1.completionAlg w.2
 apply Units.ext
 change Algebra.norm p.Completion (-1:w.1.Completion) = -1
 have t:=fiberTower w
 let:FiniteDimensional p.Completion w.1.Completion:=t.finiteDimensional
 simpa [t.finrank,w.1.relDegree_rat,h] using
  Algebra.norm_algebraMap (S:=w.1.Completion) (-1:p.Completion)
lemma cycClass_minus (v:IPlace K) (h:v.localDegree=1):
  cycClass r K (lip (.infinite v) (-1)) = -1:=by
 let w:Fiber K inf:=⟨.infinite v,rfl⟩
 rw [cycClass,MonoidHom.comp_apply,normClass_lip w,norm_minus w h]
 exact Units.ext (minus r)
lemma prime {s:Nat.Primes} (h:s≠r) : ¬ s.val∣r.val:=
 fun d => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq s.2 r.2).mp d))
lemma cycClass_finite (v:FPlace K) (h:v.p≠r) (x):
  cycClass r K (lip (.finite v) x) =
   cycMod K r.val v.arithFrob^DVR.ord v x:=by
 let p:=ratPlace v.p
 let w:Fiber K (.finite p):=⟨.finite v,congrArg Place.finite v.below_rat⟩
 have aux (y) (n:ℕ) (e:DVR.ord v y=n):
   cycClass r K (lip (.finite v) y)=cycMod K r.val v.arithFrob^n:=by
  rw [cycClass,MonoidHom.comp_apply,normClass_lip w]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,cycMod_arithFrob v (prime r h),v.q_eq_p_pow,
   Nat.cast_pow, ← pow_mul]
  apply eval r p h
  let:=w.1.completionAlg w.2
  refine (tower_mod_norm (fiberTower w) y).trans ((DVR.mod v y).trans ?_)
  rw [e,v.q_eq_p_pow,Nat.cast_pow,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,pow_mul]
  rfl
 obtain ⟨u,hu,E⟩:=DVR.split v x
 conv_lhs => rw [E]
 rw [map_mul,map_mul,map_zpow,map_zpow,aux _ 1 (DVR.ord_pi _),
  aux _ 0 ((DVR.ord_zero _ _).mpr hu),pow_one,pow_zero,mul_one]
end Dirichlet
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Common Dirichlet
namespace Auxiliary
open Polynomial
private lemma high_prime {q:ℕ} (hq:1<q) (B:ℕ) {n:ℕ} (hn:0<n):
  ∃ r:Nat.Primes,B<r.val∧n∣orderOf (q:ZMod r.val):=by
 let k:=6*n
 have hk:1<k:=by omega
 let b:=q^(B+k).factorial
 have hb:1<b:=one_lt_pow₀ hq (Nat.factorial_pos _).ne'
 have g:=sub_one_lt_natAbs_cyclotomic_eval hk hb.ne'
 obtain ⟨r,hr,d⟩:=Nat.exists_prime_and_dvd (ne_of_gt ((show 1≤b-1 by omega).trans_lt g))
 let:Fact r.Prime:=⟨hr⟩
 have root:(cyclotomic k (ZMod r)).IsRoot b:=by
  rw [IsRoot.def, ← map_cyclotomic_int, ← map_natCast (Int.castRingHom (ZMod r)) b,
   eval_map_apply,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_natAbs.mp (by exact_mod_cast d)
 have nz:(q:ZMod r)≠0:=by
  have cop:=(coprime_of_root_cyclotomic (n:=k) (p:=r) (a:=b) root).symm
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  intro dvd
  exact hr.coprime_iff_not_dvd.mp cop (dvd.trans (dvd_pow_self _ (Nat.factorial_pos _).ne'))
 have gt:B+k<r:=by
  by_contra! le
  have one:(b:ZMod r)=1:=by
   obtain ⟨a,e⟩:=Nat.dvd_factorial (Nat.sub_pos_of_lt hr.one_lt) (show r-1≤B+k by omega)
   rw [show b=_ from rfl,Nat.cast_pow,e,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  rw [one,IsRoot.def,eval_one_cyclotomic_not_prime_pow] at root
  · exact one_ne_zero root
  intro p hp i eq
  have any (x) (hx:Nat.Prime x) (dx:x∣k):x=p:=
   (Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow (eq ▸ dx))
  have:=any 2 (by decide) (by omega)
  have:=any 3 (by decide) (by omega)
  omega
 refine ⟨⟨r,hr⟩,show B<r by omega, ?_⟩
 have:NeZero (k:ZMod r):=NeZero.of_not_dvd _ (by
  intro dvd; have:=Nat.le_of_dvd (by omega) dvd; omega)
 refine (show n∣k from dvd_mul_left ..).trans ?_
 change k∣orderOf (q:ZMod r)
 rw [(isRoot_cyclotomic_iff.mp root).eq_orderOf]
 apply orderOf_dvd_of_pow_eq_one
 simp only [b,Nat.cast_pow]
 rw [pow_right_comm,pow_orderOf_eq_one,one_pow]
private def bad {p:ℕ} (hp:p.Prime) {n:ℕ} (hn:0<n):Subgroup QZ where
 carrier:={x | ¬ p^n∣orderOf x}
 one_mem':=by
  intro e
  exact (not_le_of_gt (one_lt_pow₀ hp.one_lt hn.ne')) (by simpa using Nat.le_of_dvd (by simp) e)
 inv_mem':=by simp
 mul_mem':=by
  intro x y a b e
  change ¬ p^n∣orderOf x at a
  change ¬ p^n∣orderOf y at b
  have a0:orderOf x≠0:=by rintro h; simp [h] at a
  have b0:orderOf y≠0:=by rintro h; simp [h] at b
  have d:=e.trans ((Commute.all x y).orderOf_mul_dvd_lcm)
  rw [hp.pow_dvd_iff_le_factorization a0] at a
  rw [hp.pow_dvd_iff_le_factorization b0] at b
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero a0 b0),Nat.factorization_lcm a0 b0] at d
  exact (max_lt (not_le.mp a) (not_le.mp b)).not_ge d
private lemma cancel (x : QZ) {m n : ℕ} (pos : 0 < m) (h : n*m ∣ orderOf x) :
  n∣orderOf (x^m):=by
 apply (Nat.dvd_of_mul_dvd_mul_right pos)
 refine h.trans (orderOf_dvd_of_pow_eq_one ?_)
 rw [mul_comm,pow_mul,pow_orderOf_eq_one]
private lemma simultaneous {I G:Type} [Fintype I] [CommGroup G] (φ:I → G →* QZ)
  (h : ∀ i (n:ℕ),0<n → ∃ g,n∣orderOf (φ i g))
  {n:ℕ} (pos:0<n) : ∃ g, ∀ i,n∣orderOf (φ i g):=by
 have prime (p:n.primeFactors):=(Nat.mem_primeFactors.mp p.2).1
 let H (j:I×n.primeFactors):=(bad (prime j.2) pos).comap (φ j.1)
 obtain ⟨g,hg⟩ : ∃ g, ∀ j,g∉H j:=by
  by_contra! cover
  obtain ⟨⟨i,p⟩,_,fi⟩:=Subgroup.exists_finiteIndex_of_leftCoset_cover
   (H:=H) (s:=Finset.univ) (g:=fun _ => 1) (by simpa [Set.eq_univ_iff_forall] using cover)
  let m:=(H (i,p)).index
  have mp : 0 < m := Nat.pos_of_ne_zero fi.index_ne_zero
  obtain ⟨g,e⟩:=h i (p.val^n*m) (mul_pos (pow_pos (prime p).pos _) mp)
  have : ¬ p.val^n∣orderOf (φ i (g^m)):=(H (i,p)).pow_index_mem _
  exact this (by rw [map_pow]; exact cancel _ mp e)
 refine ⟨g,fun i => (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr (fun p k hp d => ?_)⟩
 by_cases k0:k=0
 · simp [k0]
 have mem:p∈n.primeFactors:=
  Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ k0).trans d,pos.ne'⟩
 have le:k≤n:=(Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd pos d)
 refine (pow_dvd_pow p le).trans ?_
 by_contra e
 exact hg (i,⟨p,mem⟩) e
private lemma inj {G:Type} [Group G] [Finite G] [IsCyclic G]:
  ∃ f:G →* QZ,Function.Injective f:=by
 let e:G ≃* rootsOfUnity (Nat.card G) ℂ:=
  mulEquivOfCyclicCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm
 let f:=(Units.coeHom ℂ).comp ((rootsOfUnity _ ℂ).subtype.comp e.toMonoidHom)
 obtain ⟨g,h⟩:=QZ.lift_hom f (fun x =>
  ⟨Nat.card G,Nat.card_pos,by rw [← map_pow,pow_card_eq_one',map_one]⟩)
 exact ⟨g,fun x y eq => e.injective (Subtype.ext (Units.ext
  (show f x=f y by rw [← h, ← h,eq])))⟩
variable {K:Type} [Field K] [NumberField K] [Places K]
variable (K) in
private abbrev Ambient:=(GalAbs K →* QZ)×(Classes K →* QZ)
private def At (v:FPlace K) (p:Ambient K):=
 (∀ g∈v.inertia,p.1 g=1) ∧
 ∀ x,p.2 (lip (.finite v) x)=p.1 v.arithFrob^DVR.ord v x
private lemma At.mul {v:FPlace K} {p q:Ambient K}
  (h:At v p) (g:At v q):At v (p*q):=by
 constructor
 · intro σ hs; simp [h.1 σ hs,g.1 σ hs]
 · intro x; simp [h.2,g.2,mul_zpow]
private lemma At.inv {v:FPlace K} {p:Ambient K} (h:At v p):At v p⁻¹:=by
 constructor
 · intro σ hs; simp [h.1 σ hs]
 · intro x; simp [h.2]
variable (S:Finset (FPlace K))
private def pairs:Subgroup (Ambient K) where
 carrier:={p | (∀ᶠ x in 𝓝 1,p.1 x=1)∧(∀ᶠ x in 𝓝 1,p.2 x=1) ∧
  (∀ᶠ v in cofinite,At v p) ∧ ∀ v∈S,At v p}
 one_mem':=by simp [At]
 mul_mem':=fun a b =>
  ⟨a.1.mp (b.1.mono fun _ h g => by simp [g,h]),
   a.2.1.mp (b.2.1.mono fun _ h g => by simp [g,h]),
   (a.2.2.1.and b.2.2.1).mono (fun _ h => h.1.mul h.2),
   fun _ h => (a.2.2.2 _ h).mul (b.2.2.2 _ h)⟩
 inv_mem':=fun a =>
  ⟨a.1.mono (fun _ h => by simp [h]),a.2.1.mono (fun _ h => by simp [h]),
   a.2.2.1.mono (fun _ h => h.inv),fun _ h => (a.2.2.2 _ h).inv⟩
private def frob (v:S):pairs S →* QZ where
 toFun p:=p.1.1 v.1.arithFrob
 map_one':=rfl
 map_mul' _ _:=rfl
private def arch (v:IPlace K):pairs S →* QZ where
 toFun p:=p.1.2 (lip (.infinite v) (-1))
 map_one':=rfl
 map_mul' _ _:=rfl
private def bound:=max 2 (S.sup fun v => v.p.val)
private lemma cyclo {r:Nat.Primes} (h:bound S<r.val):
  ∃ p:pairs S,(∀ v,orderOf (frob S v p)=orderOf (v.1.q:ZMod r.val)) ∧
  ∀ v,v.localDegree=1 → arch S v p≠1:=by
 have:Fact (2<r.val):=⟨lt_of_le_of_lt (le_max_left ..) h⟩
 obtain ⟨f,hf⟩:=inj (G:=(ZMod r.val)ˣ)
 let p:Ambient K:=⟨f.comp (cycMod K r.val),f.comp (cycClass r K)⟩
 have ok (v:FPlace K) (hv:v.p≠r):At v p:=by
  constructor
  · intro g hg; simp [p,cycMod_inertia v (Dirichlet.prime r hv) hg]
  · intro x; simp [p,cycClass_finite r v hv]
 have ne : ∀ v∈S,v.p≠r:=fun v hv e =>
  (ne_of_lt ((Finset.le_sup (f:=fun w => w.p.val) hv).trans_lt
   ((le_max_right ..).trans_lt h))) (congrArg Subtype.val e)
 have mem:p∈pairs S:=
  ⟨Eventually.mono ((cycMod_open_ker K r.val).mem_nhds (cycMod K r.val).ker.one_mem)
    (fun x (hx:cycMod K r.val x=1) => by simp [p,hx]),
   (cycClass_small r K).mono (fun _ hx => by simp [p,hx]),
   (FPlace.tendsto_p.eventually (eventually_cofinite_ne r)).mono ok,
   fun v hv => ok v (ne v hv)⟩
 refine ⟨⟨p,mem⟩, ?_, ?_⟩
 · rintro ⟨v,hv⟩
   change orderOf (f (cycMod K r.val v.arithFrob))=orderOf (v.q:ZMod r.val)
   rw [orderOf_injective f hf, ← cycMod_arithFrob v (Dirichlet.prime r (ne v hv))]
   exact (orderOf_injective (Units.coeHom _) Units.val_injective _).symm
 · intro v hv
   change f (cycClass r K _)≠1
   rw [cycClass_minus r v hv, ← map_one f]
   intro e
   exact ZMod.neg_one_ne_one (congrArg Units.val (hf e))
private def gal (p:pairs S):GChar K:=
 ⟨p.1.1,Subgroup.isOpen_of_mem_nhds _ p.2.1⟩
private lemma toAux (p:pairs S) {n:ℕ}
  (h : ∀ v,n∣orderOf (frob S v p))
  (odd : ∀ v,v.localDegree=1 → arch S v p≠1):
  Nonempty (CyclicAux S n):=by
 refine (gal S p).auxiliary p.1.2 (Subgroup.isOpen_of_mem_nhds _ p.2.2.1)
  (p.2.2.2.1.mono ?_) ?_ (fun v hv => h ⟨v,hv⟩) odd
 · exact fun _ h => ⟨fun _ hx => h.1 _ hx,h.2⟩
 · intro v hv
   have m:=p.2.2.2.2 v hv
   exact ⟨fun _ hx => m.1 _ hx,m.2⟩
lemma exists_aux {n:ℕ} (hn:0<n):Nonempty (CyclicAux S n):=by
 obtain ⟨r,hr,_⟩:=high_prime (show 1<2 by decide) (bound S) hn
 obtain ⟨p,_,odd⟩:=cyclo S hr
 let m:=(gal S p).order
 have m0 : 0 < m := (gal S p).pos
 have high (v:S) (k:ℕ) (k0:0<k) : ∃ q,k∣orderOf (frob S v q):=by
  obtain ⟨t,ht,d⟩:=high_prime v.1.one_lt_q (bound S) k0
  obtain ⟨q,hq,_⟩:=cyclo S ht
  exact ⟨q,by rwa [hq]⟩
 obtain ⟨q,hq⟩:=simultaneous _ high (show 0<n*(2*m) by positivity)
 apply toAux S (p*q^2)
 · intro w
   have e:frob S w p^m=1:=(gal S p).pow_order _
   refine dvd_trans ?_ (orderOf_pow_dvd m)
   rw [map_mul,map_pow,mul_pow,e,one_mul, ← pow_mul]
   exact cancel _ (by positivity) (hq w)
 · intro v hv
   have e:arch S v q^2=1:=by
    change q.1.2 (lip (.infinite v) (-1))^2=1
    rw [← map_pow, ← map_pow,sq]
    simp
   rw [map_mul,map_pow,e,mul_one]
   exact odd v hv
end Auxiliary
end CurveBSD.BSD.CFT
end
end
namespace CurveBSD.BSD
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma hasse_norm (χ:GalAbs K →* Multiplicative (AddCircle (1:ℚ)))
  (hχ:IsOpen (χ.ker:Set (GalAbs K))) (x:Kˣ):
  NormFrom χ x ↔ ∀ v:Place K,NormFrom (χ.comp v.loc.toMonoidHom)
   (Units.map (algebraMap K _).toMonoidHom x):=by
 exact CFT.GChar.hasse ⟨χ,hχ⟩ x
lemma exists_cyclicAux (S:Finset (FPlace K)) {n:ℕ} (hn:0<n):
  Nonempty (CyclicAux S n):=by
 exact CFT.Auxiliary.exists_aux S hn
end CurveBSD.BSD
noncomputable section
namespace CurveBSD.BSD.Common.Duty
section Approx
open IntermediateField IsLocalRing
open scoped LocalNorm
variable {K:Type} [NontriviallyNormedField K] [LocalFld K]
private lemma residue_approx {β:GalAbs K} (hf:IsLocalArithFrob K β)
  (x:(AlgebraicClosure K)) (hx : ‖x‖ ≤ 1) (hx' : ‖β x-x‖ < 1):
  ∃ a:K, ‖x-algebraMap K (AlgebraicClosure K) a‖ < 1:=by
 let z:LocalInt (AlgebraicClosure K):=⟨x,hx⟩
 let u:LocalRes (AlgebraicClosure K):=residue _ z
 have hβ:β•u=u:=(LocalInt.residue_eq (x:=β•z) (y:=z)).mpr hx'
 have hu (g:Gal(LocalRes (AlgebraicClosure K)/LocalRes K)):g u=u:=by
  obtain ⟨σ,rfl⟩:=residueGal_surjective K g
  rw [residueGal_apply]
  induction σ using GalAbs.local_induction with
  | inertia σ h => exact (LocalInt.residue_eq (x:=σ•z) (y:=z)).mpr (h x hx)
  | frob =>
    rwa [(isLocalArithFrob_iff_residue ..).mp (localFrob_spec K),
     ← (isLocalArithFrob_iff_residue ..).mp hf]
  | mul a b ha hb => rw [mul_smul,hb,ha]
  | closed => exact Subgroup.isClosed_of_isOpen _ (LocalRes.isOpen_stabilizer K u)
 obtain ⟨a,ha⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=LocalRes K) u).mpr hu
 obtain ⟨a,rfl⟩:=residue_surjective a
 exact ⟨a,(LocalInt.residue_eq (x:=z) (y:=algebraMap _ _ a)).mp ha.symm⟩
private lemma approx (Y:IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K Y]
  {β:GalAbs K} (hf:IsLocalArithFrob K β) (hb:β∈Y.fixingSubgroup)
  (x:(AlgebraicClosure K)) (hx : ∀ σ∈localInertia K,σ∈Y.fixingSubgroup → σ x=x):
  ∃ y:Y, ‖x-y‖ ≤ ‖β x-x‖ := by
 obtain ⟨y,-,hmin⟩:=(isCompact_closedBall (0:Y) ‖x‖).exists_isMinOn
  ⟨0,Metric.mem_closedBall_self (norm_nonneg _)⟩
  (continuous_const.sub continuous_subtype_val).norm.continuousOn (f:=fun y ↦ ‖x-y‖)
 refine ⟨y, ?_⟩
 let t:(AlgebraicClosure K):=x-y
 by_contra! h
 obtain ⟨i,hi⟩:=GalAbs.embedding_surjective Y.val
 obtain ⟨z,hz⟩:=exists_norm_eq_of_inertia_fixed (i t) (by
  intro σ hs
  have hg:GalAbs.restrict i σ∈Y.fixingSubgroup:=by
   have:GalAbs.restrict i σ∈(GalAbs.restrict i).range:=⟨σ,rfl⟩
   rwa [GalAbs.range_restrict,hi,fieldRange_val] at this
  rw [← GalAbs.restrict_apply]
  unfold t
  erw [map_sub,hx _ ((restrict_mem_localInertia i σ).mpr hs) hg,
   (Y.mem_fixingSubgroup_iff _).mp hg y y.2])
 erw [norm_prolong i] at hz
 change ‖t‖ = ‖(z:(AlgebraicClosure K))‖ at hz
 have ht:0 < ‖(z:(AlgebraicClosure K))‖ := hz ▸ (norm_nonneg _).trans_lt h
 have fb:=(Y.mem_fixingSubgroup_iff _).mp hb
 obtain ⟨a,ha⟩:=residue_approx hf (t/z)
  (by rw [norm_div,hz,div_self ht.ne']) (by
   rw [map_div₀,fb z z.2, ← sub_div,norm_div,div_lt_one ht, ← hz]
   simpa [t,fb y y.2] using h)
 let y':Y:=y+algebraMap K Y a*z
 have hlt : ‖x-y'‖ < ‖t‖ := by
  rw [hz, ← div_lt_one ht, ← norm_div]
  change ‖(x-(y+algebraMap K (AlgebraicClosure K) a*(z:(AlgebraicClosure K))))/(z:(AlgebraicClosure K))‖ < 1
  rwa [← sub_sub,sub_div,mul_div_cancel_right₀ _ (norm_pos_iff.mp ht)]
 refine hlt.not_ge (hmin (a:=y') ?_)
 have hx0 : ‖t‖ ≤ ‖x‖ := by
  simpa [t] using hmin (Metric.mem_closedBall_self (norm_nonneg x))
 rw [Metric.mem_closedBall,dist_zero_right]
 change ‖(y':(AlgebraicClosure K))‖ ≤ _
 rw [← sub_add_cancel (y':(AlgebraicClosure K)) x]
 apply (IsUltrametricDist.norm_add_le_max ..).trans
 exact max_le (by rw [norm_sub_rev]; exact hlt.le.trans hx0) le_rfl
end Approx
section Poly
open IntermediateField LocalFld WithZero Common.Herbrand IsLocalRing
open scoped LocalNorm
variable (K:Type) [NontriviallyNormedField K] [LocalFld K]
 {E:Type} [NontriviallyNormedField E] [LocalFld E]
 [NormedAlgebra K E] [FiniteDimensional K E] [IsGalois K E]
open Polynomial
omit [IsGalois K E] [FiniteDimensional K E] in
private lemma norm_coeff_le {y:E} (hy:val E y=exp (-1)) (p:K[X])
  (hp:p.natDegree<localRam K E) : ‖p.coeff 0‖ ≤ ‖aeval y p‖ := by
 by_cases h:p.coeff 0=0
 · rw [h,norm_zero]
   apply norm_nonneg
 have hs:=mem_support_iff.mpr h
 let f (i:ℕ):=algebraMap K E (p.coeff i)*y^i
 have loc (i:ℕ) (hi:i∈p.support):
   (-log (val E (f i))) % localRam K E=(i:ℤ):=by
  replace hi:=mem_support_iff.mp hi
  have hi':=(le_natDegree_of_ne_zero hi).trans_lt hp
  rw [map_mul,map_pow,hy,val_algebraMap,log_mul,log_pow,log_pow,log_exp,
   neg_add,nsmul_eq_mul,nsmul_eq_mul, ← mul_neg,mul_neg_one,neg_neg,
   Int.mul_add_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  · exact pow_ne_zero _ ((Valuation.ne_zero_iff (val K)).mpr hi)
  · exact pow_ne_zero _ exp_ne_zero
 rw [aeval_def,eval₂_eq_sum,Polynomial.sum,
  IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨0,hs⟩]
 · simpa [f,norm_algebraMap] using Finset.le_sup' (fun i ↦ ‖f i‖) hs
 · rintro i hi j hj hne he
   exact hne (Int.ofNat_inj.mp (by rw [← loc i hi, ← loc j hj,(val_eq_val E).mpr he]))
omit [LocalFld K] [LocalFld E] in
private lemma exists_poly (x:E):
  ∃ p:K[X],p.Monic∧p.degree=Module.finrank K E ∧
   aeval (-x) p=0∧p.coeff 0=Algebra.norm K x ∧
   p.map (algebraMap K E) = ∏ σ:Gal(E/K),(X-C (-σ x)):=by
 obtain ⟨p,e⟩:=(mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts K E Gal(E/K) (-x))
 have e':p.map (algebraMap K E) = ∏ σ:Gal(E/K),(X-C (-σ x)):=by
  simpa [MulSemiringAction.charpoly_eq] using e
 have hm:=monic_map_iff.mp (e.symm ▸ MulSemiringAction.monic_charpoly Gal(E/K) (-x))
 refine ⟨p,hm, ?_, ?_, ?_,e'⟩
 · rw [degree_eq_natDegree hm.ne_zero, ← natDegree_map (algebraMap K E),e',
    natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
   simp [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
 · rw [← eval_map_algebraMap,e,MulSemiringAction.eval_charpoly]
 · apply (algebraMap K E).injective
   rw [Algebra.norm_eq_prod_automorphisms, ← coeff_map,e',coeff_zero_eq_eval_zero,eval_prod]
   simp
variable {Y:Type} [NontriviallyNormedField Y] [LocalFld Y]
 [NormedAlgebra K Y] [FiniteDimensional K Y] [IsGalois K Y]
 {Ω:Type} [NormedField Ω] [Algebra K Ω]
omit [LocalFld E] in
private lemma norm_norm_sub_le (i:E →ₐ[K] Ω) (j:Y →ₐ[K] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
  (hd:Module.finrank K E=Module.finrank K Y)
  (ht:localRam K Y=Module.finrank K Y)
  (x:E) {y:Y} (hy:val Y y=exp (-1)) (c:K):
  ‖Algebra.norm K x-Algebra.norm K y-c‖ ≤
   ‖(∏ σ:Gal(E/K),(i (σ x)-j y))-algebraMap K Ω c‖ := by
 obtain ⟨p,hpm,hpd, -, hpc,hp⟩:=exists_poly K x
 obtain ⟨q,hqm,hqd,hq,hqc, -⟩:=exists_poly K y
 rw [hd, ← ht] at hpd
 have hd':=Polynomial.degree_sub_lt_left (hpd.trans (by rw [hqd,ht])) hpm.ne_zero
  (show p.leadingCoeff=q.leadingCoeff by rw [hpm.leadingCoeff,hqm.leadingCoeff])
 have hdeg:(p-q-C c).natDegree<localRam K Y:=by
  apply (natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)
  · by_cases h:p-q=0
    · rw [h,natDegree_zero]
      apply localRam_pos
    · rwa [degree_eq_natDegree h,hpd,Nat.cast_lt] at hd'
  · rw [natDegree_C]
    apply localRam_pos
 have h:=norm_coeff_le K (y := -y) (by simpa) _ hdeg
 rw [coeff_sub,coeff_sub,hpc,hqc,coeff_C_zero,map_sub,map_sub,hq,sub_zero,aeval_C,
  ← hj (_-algebraMap K Y c),map_sub, ← aeval_algHom_apply,j.commutes,
  ← eval_map_algebraMap,
  show algebraMap K Ω=i.toRingHom.comp (algebraMap K E) by ext; simp,
  ← Polynomial.map_map,hp,Polynomial.map_prod,eval_prod] at h
 simpa [sub_eq_add_neg,add_comm] using h
end Poly
section Solve
open IsUltrametricDist
variable {E:Type} [NontriviallyNormedField E] [LocalFld E]
 {ι:Type} {r:ℝ} {a:ι → E}
private lemma solve (s:Finset ι) (hr:0<r) (ha : ∀ i∈s,r ≤ ‖a i‖)
  {c:E} (hc : ‖c‖ < r * ∏ i∈s, ‖a i‖):
  ∃ x, ‖x‖ < r∧x * ∏ i∈s,(a i+x)=c:=by
 classical
 let t:=c / ∏ i∈s,a i
 have hp:=Finset.prod_pos fun i hi ↦ hr.trans_le (ha i hi)
 rw [← norm_prod] at hp hc
 have ht : ‖t‖ < r:=by rwa [norm_div,div_lt_iff₀ hp]
 let B:={x:E | ‖x‖ ≤ ‖t‖}
 have hB:IsCompact B:=by
  simpa [Metric.closedBall] using isCompact_closedBall (0:E) ‖t‖
 let F (u:Finset ι) (x:E):=t * ∏ i∈u,a i/(a i+x)
 have hn (x) (hx:x∈B) (i) (hi:i∈s) : ‖a i+x‖ = ‖a i‖ := by
  apply LocalFld.norm_eq_of_close
  simpa [dist_eq_norm] using ((show ‖x‖ ≤ ‖t‖ from hx).trans_lt ht).trans_le (ha i hi)
 have hn' (x) (hx:x∈B) (i) (hi:i∈s):a i+x≠0:=by
  rw [← norm_pos_iff,hn x hx i hi]
  exact hr.trans_le (ha i hi)
 have hF (u:Finset ι) (hu:u⊆s) (x) (hx:x∈B) : ‖F u x‖ = ‖t‖ := by
  rw [norm_mul,norm_prod,Finset.prod_eq_one,mul_one]
  intro i hi
  rw [norm_div,hn x hx i (hu hi),div_self (hr.trans_le (ha i (hu hi))).ne']
 have hcont:ContinuousOn (F s) B:=
  continuousOn_const.mul (continuousOn_finsetProd _ fun i hi ↦
   continuousOn_const.div (continuousOn_const.add (continuousOn_id' _)) fun x hx ↦ hn' x hx i hi)
 obtain ⟨x,hx,hmin⟩:=hB.exists_isMinOn ⟨t,le_refl ‖t‖⟩ (continuousOn_id.sub hcont).norm
 have fixed:x=F s x:=by
  by_contra ne
  let y:=F s x
  have hxy:0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hy:y∈B:=(hF s le_rfl x hx).le
  suffices ∀ u:Finset ι,u⊆s → ‖F u x-F u y‖ < ‖x-y‖ from
   (this s le_rfl).not_ge (hmin hy)
  intro u hu
  induction u using Finset.induction_on with
  | empty => simpa [F] using hxy
  | @insert i u h ih =>
    obtain ⟨hi,hus⟩:=Finset.insert_subset_iff.mp hu
    have e z (hz:z∈B):F (insert i u) z*(a i+z)=F u z*a i:=by
     unfold F
     rw [Finset.prod_insert h,mul_assoc,mul_right_comm (_/_),
      div_mul_cancel₀ _ (hn' z hz i hi)]
     ring
    have key:(F (insert i u) x-F (insert i u) y)*(a i+x) =
      (F u x-F u y)*a i+(y-x)*F (insert i u) y:=by
     linear_combination e x hx-e y hy
    rw [← mul_lt_mul_iff_left₀ (norm_pos_iff.mpr (hn' x hx i hi)), ← norm_mul,
     key,hn x hx i hi]
    apply (norm_add_le_max ..).trans_lt
    rw [max_lt_iff,norm_mul,norm_mul,norm_sub_rev y,hF _ hu _ hy]
    exact ⟨(mul_lt_mul_iff_left₀ (hr.trans_le (ha i hi))).mpr (ih hus),
     (mul_lt_mul_iff_right₀ hxy).mpr (ht.trans_le (ha i hi))⟩
 refine ⟨x,lt_of_le_of_lt hx ht, ?_⟩
 nth_rw 1 [fixed]
 unfold F
 rw [Finset.prod_div_distrib,mul_assoc,div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr (hn' x hx))]
 exact div_mul_cancel₀ _ (norm_pos_iff.mp hp)
end Solve
section Chart
open IntermediateField LocalFld WithZero Herbrand Br
open scoped LocalNorm
variable {K:Type} [NontriviallyNormedField K] [LocalFld K]
private structure Chart (χ:Br.Char K) (α:GalAbs K) (E:IntermediateField K (AlgebraicClosure K)):Prop where
 frob:IsLocalArithFrob K α
 fixed:α∈E.fixingSubgroup
 inertia {σ}:σ∈localInertia K → (σ∈E.fixingSubgroup ↔ σ∈χ.hom.ker)
 pairing (y:Eˣ):
  let u:=Units.map (Algebra.norm K) y
  localInv K (χ.symbol u)=(ord K u).toAdd•χ.val α
variable {χ:Br.Char K} {α:GalAbs K}
private lemma ratio (hf:IsLocalArithFrob K α):
  localFrob K/α∈localInertia K:=by
 rw [← localDegreeMap_eq_one_iff,map_div,localDegreeMap_frob,isLocalArithFrob_iff.mp hf,div_self']
private lemma exists_chart (χ:Br.Char K) (hf:IsLocalArithFrob K α):
  ∃ E:IntermediateField K (AlgebraicClosure K),FiniteDimensional K E∧IsGalois K E∧Chart χ α E:=by
 let u:=unram K (χ.val α)
 have hu:u.Unram:=unram_prop ..
 let c:Br.Char K:=⟨χ.hom/u.hom,by
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [χ.eventual 1,u.eventual 1] with g hg hg'
  change χ.val g-u.val g=0
  rw [hg,hg',χ.val_one,u.val_one,sub_self]⟩
 have hv (g):χ.val g=c.val g+u.val g:=(sub_add_cancel _ _).symm
 have hfix:c.extField.fixingSubgroup=c.hom.ker:=
  GalAbs.fixingSubgroup_fixedField _ c.open_ker
 refine ⟨_,c.finite_ext,c.galois_ext,hf, ?_, ?_, ?_⟩
 · have he:=hu (ratio hf)
   rw [MonoidHom.mem_ker,map_div,div_eq_one] at he
   rw [hfix]
   change χ.val α-u.val α=0
   rw [← show u.val (localFrob K)=u.val α from he,show u.val _=_ from unram_frob .., sub_self]
 · intro σ hσ
   rw [hfix,c.mem_ker,χ.mem_ker,hv,(u.mem_ker σ).mp (hu hσ),add_zero]
 · intro y x
   have h0:c.symbol x=0:=(c.symbol_zero x).mpr ⟨y,rfl⟩
   rw [χ.add_symbol c u hv,h0,zero_add,localInv_unram u hu]
   rw [show u.val _=_ from unram_frob ..]
namespace Chart
variable {E:IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [IsGalois K E]
  (h:Chart χ α E)
include h
omit h [LocalFld K] [FiniteDimensional K E] in
private lemma ker_iff (g:GalAbs K):
  GalAbs.quotient E.val g=1 ↔ g∈E.fixingSubgroup:=by
 rw [← GalAbs.quotient_ker_val]
 rfl
private lemma mem_lower (σ:Gal(E/K)):σ∈localLower K E 0:=by
 let q:=GalAbs.quotient E.val
 have hi (g) (hg:g∈localInertia K):q g∈localLower K E 0:=by
  rw [← map_localInertia_quotient K E E.val]
  exact ⟨g,hg,rfl⟩
 obtain ⟨g,rfl⟩:=GalAbs.quotient_surjective E.val σ
 induction g using GalAbs.local_induction with
 | inertia g hg => exact hi g hg
 | frob =>
   have he:=hi _ (ratio h.frob)
   rwa [map_div,show q α=1 from (ker_iff _).mpr h.fixed,div_one] at he
 | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
 | closed => exact (Set.toFinite (localLower K E 0:Set Gal(E/K))).isClosed.preimage q.continuous
private lemma deg:localDeg K E=1:=
 localDeg_of_inertia K E h.mem_lower
private lemma ram:localRam K E=Module.finrank K E:=by
 rw [← localRam_mul_localDeg,h.deg,mul_one]
private lemma degree:Module.finrank K E=χ.hom.ker.relIndex (localInertia K):=by
 obtain ⟨i,hi⟩:=GalAbs.embedding_surjective E.val
 rw [← h.ram, ← relIndex_range_restrict i,GalAbs.range_restrict,hi,fieldRange_val,
  Subgroup.relIndex_sup_left]
 unfold Subgroup.relIndex
 congr 1
 ext σ
 exact h.inertia σ.prop
omit [FiniteDimensional K E] in
private lemma kernel {g} (hg:g∈localInertia K):
  GalAbs.quotient E.val g=1 ↔ g∈χ.hom.ker:=
 (ker_iff _).trans (h.inertia hg)
omit [FiniteDimensional K E] in
private lemma nontrivial (hu : ¬ χ.Unram):Nontrivial Gal(E/K):=by
 by_contra! hs
 exact hu fun _ hg ↦ (h.kernel hg).mp (Subsingleton.elim _ _)
private lemma norm_pair {y:E} (hy:LocalFld.val E y=exp (-1)):
  ∃ B:Kˣ,(B:K)=Algebra.norm K y∧val K B=exp (-1) ∧
   localInv K (χ.symbol B)=χ.val α:=by
 lift y to Eˣ using isUnit_iff_ne_zero.mpr (fun he ↦ exp_ne_zero (hy.symm.trans (by rw [he,map_zero])))
 let B:=Units.map (Algebra.norm K) y
 have hv:val K B=exp (-1):=by
  change val K (Algebra.norm K (y:E))=_
  rw [val_norm,h.deg,pow_one,hy]
 refine ⟨B,rfl,hv,(h.pairing y).trans ?_⟩
 rw [val_eq_exp_neg_ord,exp_inj,neg_inj] at hv
 rw [hv,one_smul]
end Chart
end Chart
section Radius
open LocalFld WithZero Herbrand Br
open scoped LocalNorm
variable {K:Type} [NontriviallyNormedField K] [LocalFld K]
private lemma uni_pos {π:K} (hp:val K π=exp (-1)):0 < ‖π‖ :=
 norm_pos_iff.mpr (fun he ↦ exp_ne_zero (hp.symm.trans (by rw [he,map_zero])))
private lemma uni_lt {π:K} (hp:val K π=exp (-1)) : ‖π‖ < 1:=by
 rw [← val_lt_one,hp, ← exp_zero,exp_lt_exp]
 decide
variable {χ:Br.Char K} {α:GalAbs K}
  {E:IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [IsGalois K E]
  (h:Chart χ α E) {π:E} (hp:val E π=exp (-1)) {g:Gal(E/K)}
  (hg:g≠1)
open scoped Classical
namespace Chart
include h hp hg
private lemma dist_eq : ‖g π-π‖ = (‖π‖ ^ (jump (localLower K E)) g):=by
 rw [← norm_pow, ← val_eq_val,val_displacement _ _ _ (h.mem_lower _) hg π hp,
  map_pow,hp, ← exp_nsmul]
 simp
private lemma le:(‖π‖ ^ (jump (localLower K E)) g) ≤ ‖π‖ := by
 have:0<(jump (localLower K E)) g:=((isLower_localLower _ _).lt_jump hg 0).mpr (h.mem_lower _)
 exact pow_le_of_le_one (norm_nonneg _) (uni_lt hp).le this.ne'
omit hg in
private lemma pow_eq {x:K} (hx:val K x=exp (-1)):
  ‖π‖ ^ Module.finrank K E = ‖x‖ := by
 rw [← norm_algebraMap' E x, ← norm_pow, ← val_eq_val,map_pow,
  val_algebraMap,hp,hx,h.ram]
private lemma approx_chart {β:GalAbs K} (hb:GalAbs.quotient E.val β=g)
  {Y:IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K Y] [IsGalois K Y] (hy:Chart χ β Y):
  ∃ y:Y,val Y y=exp (-1) ∧ ‖(π:(AlgebraicClosure K))-y‖ ≤ (‖π‖ ^ (jump (localLower K E)) g):=by
 obtain ⟨p,hp'⟩:=val_surjective Y (exp (-1))
 have hn : ‖p‖ = ‖π‖ := by
  apply (pow_left_strictMonoOn₀ (Module.finrank_pos (R:=K) (M:=Y)).ne').injOn
   (norm_nonneg _) (norm_nonneg _)
  obtain ⟨x,hx⟩:=val_surjective K (exp (-1))
  dsimp only
  rw [hy.pow_eq hp' hx,hy.degree, ← h.degree,h.pow_eq hp hx]
 rcases (h.le hp hg).eq_or_lt with e|e
 · refine ⟨p,hp', ?_⟩
   rw [e,sub_eq_add_neg]
   apply (IsUltrametricDist.norm_add_le_max ..).trans
   rw [norm_neg]; exact max_le le_rfl hn.le
 obtain ⟨y,hy'⟩:=approx Y hy.frob hy.fixed π (by
  intro σ hs hs'
  exact IntermediateField.mem_fixingSubgroup_iff E σ |>.mp
   ((h.inertia hs).mpr ((hy.inertia hs).mp hs')) π π.2)
 have hd : ‖β (π:(AlgebraicClosure K))-(π:(AlgebraicClosure K))‖ = (‖π‖ ^ (jump (localLower K E)) g):=by
  change ‖β (E.val π)-E.val π‖ = _
  rw [← GalAbs.quotient_apply,hb]
  exact h.dist_eq hp hg
 rw [hd] at hy'
 refine ⟨y, ?_,hy'⟩
 rw [← hp',val_eq_val,hn]
 rw [sub_eq_add_neg] at hy'
 have he:=IsUltrametricDist.norm_eq_of_add_norm_lt_max
  ((hy'.trans_lt e).trans_le (le_max_left ..))
 rw [norm_neg] at he
 exact he.symm
omit hg in
private lemma pow_split:
  ‖π‖ ^ ((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ)=(‖π‖ ^ (jump (localLower K E)) g) * ∏ σ∈(Finset.univ.erase (1:Gal(E/K))), ‖σ π-π‖ := by
 rw [pow_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),jump_one,
  zero_add, ← Finset.prod_pow_eq_pow_sum]
 congr 1
 exact Finset.prod_congr rfl (fun σ hσ ↦ (h.dist_eq hp (Finset.mem_erase.mp hσ).1).symm)
omit hg in
private lemma min_dist (hm : ∀ σ,(jump (localLower K E)) σ≤(jump (localLower K E)) g) (σ) (hσ:σ∈(Finset.univ.erase (1:Gal(E/K)))):
  (‖π‖ ^ (jump (localLower K E)) g) ≤ ‖σ π-π‖ := by
 rw [h.dist_eq hp (Finset.mem_erase.mp hσ).1]
 exact pow_le_pow_of_le_one (norm_nonneg _) (uni_lt hp).le (hm σ)
private lemma lower (hm : ∀ σ,(jump (localLower K E)) σ≤(jump (localLower K E)) g):
  ∃ B:Kˣ,val K B=exp (-1) ∧ ‖Algebra.norm K π-B‖ ≤ ‖π‖ ^ ((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ) ∧
   localInv K (χ.symbol B)≠χ.val α:=by
 have hlow:=h.mem_lower g
 rw [← map_localInertia_quotient _ _ E.val] at hlow
 obtain ⟨σ,hσ,hq:GalAbs.quotient E.val σ=g⟩:=hlow
 have hf:IsLocalArithFrob K (σ*α):=by
  rw [isLocalArithFrob_iff,map_mul,isLocalArithFrob_iff.mp h.frob,
   localDegreeMap_eq_one_iff.mpr hσ,one_mul]
 have hb:GalAbs.quotient E.val (σ*α)=g:=by
  have hα:GalAbs.quotient E.val α=1:=by
   ext x
   change E.val _=_
   rw [GalAbs.quotient_apply]
   exact (E.mem_fixingSubgroup_iff _).mp h.fixed x x.prop
  rw [map_mul,hα,mul_one,hq]
 obtain ⟨Y,_,_,hy⟩:=exists_chart χ hf
 obtain ⟨y,hyp,hyd⟩:=h.approx_chart hp hg hb hy
 obtain ⟨B,hB,hv,he⟩:=hy.norm_pair hyp
 refine ⟨B,hv, ?_, ?_⟩
 · have hc:=norm_norm_sub_le K E.val Y.val (fun _ ↦ rfl)
    (h.degree.trans hy.degree.symm) hy.ram π hyp 0
   rw [sub_zero,map_zero,sub_zero, ← hB,norm_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)] at hc
   rw [h.pow_split hp]
   apply hc.trans
   refine mul_le_mul hyd (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun τ hτ ↦ ?_))
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
   rw [← sub_add_sub_cancel _ (E.val π)]
   exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le le_rfl (hyd.trans (h.min_dist hp hm τ hτ)))
 · rwa [he,χ.val_mul,Ne,add_eq_right, ← χ.mem_ker, ← h.kernel hσ,hq]
private lemma upper (hm : ∀ σ,(jump (localLower K E)) σ≤(jump (localLower K E)) g) (B:Kˣ)
  (hB : ‖Algebra.norm K π-B‖ < ‖π‖ ^ ((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ)):
  localInv K (χ.symbol B)=χ.val α:=by
 rw [h.pow_split hp, ← norm_algebraMap' E (_-_)] at hB
 obtain ⟨x,hx,hxe⟩:=solve (Finset.univ.erase (1:Gal(E/K))) (pow_pos (uni_pos hp) _) (h.min_dist hp hm) hB
 let y:=π-x
 have hy:val E y=exp (-1):=by
  rw [← hp,val_eq_val]
  exact norm_eq_of_close _ (by simpa [dist_eq_norm,y] using hx.trans_le (h.le hp hg))
 obtain ⟨B',hB',-,he⟩:=h.norm_pair hy
 have hc:=norm_norm_sub_le K (AlgHom.id K E) (AlgHom.id K E) (fun _ ↦ rfl)
  rfl h.ram π hy (Algebra.norm K π-B)
 rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hB',sub_sub_sub_cancel_left] at hc
 simp only [AlgHom.coe_id,id_eq,AlgEquiv.one_apply,
  show ∀ t,t-y=t-π+x from fun _ ↦ by unfold y; abel,
  sub_self,zero_add,hxe,norm_zero,norm_le_zero_iff] at hc
 rwa [show B=B' from Units.ext (sub_eq_zero.mp hc)]
end Chart
end Radius
section Cut
open LocalFld WithZero Herbrand Br
open scoped LocalNorm
variable {K:Type} [NontriviallyNormedField K] [LocalFld K]
structure Cut (χ:Br.Char K) (m:ℕ):Prop where
 upper (r:ℝ) : -1<r → (localUpper K r≤χ.hom.ker ↔ (m:ℝ)<r+1)
 ray (n:ℕ):m≤n ↔
  ∀ x:Kˣ, ‖(x:K)‖ = 1 → val K (x-1)≤exp (-(n:ℤ)) → χ.symbol x=0
section
variable {χ:Br.Char K} {α:GalAbs K}
  {E:IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [IsGalois K E]
  (h:Chart χ α E) {g:Gal(E/K)}
  (hg:g≠1)
open scoped Classical
include h hg in
private lemma upper_iff (hm : ∀ σ,(jump (localLower K E)) σ≤(jump (localLower K E)) g) (m:ℕ)
  (he:((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ)=Module.finrank K E*m) (r:ℝ) (hr : -1<r):
  localUpper K r≤χ.hom.ker ↔ (m:ℝ)<r+1:=by
 have hb:localUpper K r≤χ.hom.ker ↔ localUpperOver K E r=⊥:=by
  rw [← map_localUpper E.val,Subgroup.map_eq_bot_iff]
  exact ⟨fun hu _ hs ↦ (h.kernel (localUpper_le_inertia _ _ hs)).mpr (hu hs),
   fun hu _ hs ↦ (h.kernel (localUpper_le_inertia _ _ hs)).mp (hu hs)⟩
 have hl:=isLower_localLower K E
 have hd:localUpperOver K E r=⊥ ↔ g∉upper (localLower K E) r:=by
  rw [localUpperOver,upper_eq]
  constructor
  · intro H; rwa [H]
  · intro H
    rw [← hl.lt_jump hg,not_lt] at H
    apply le_bot_iff.mp
    intro σ hs
    by_contra ne
    exact ((hl.lt_jump ne _).mpr hs).not_ge ((hm σ).trans H)
 rw [hb,hd,hl.isUpper.mem_iff hg hr,not_le]
 rw [hl.mass_eq hg]
 have:(m:ℝ)=(((jump (localLower K E)) g:ℝ) + ∑ σ,((jump (localLower K E)) σ:ℝ))/Nat.card (localLower K E 0):=by
  rw [← Nat.cast_sum, ← Nat.cast_add,he,Nat.cast_mul,card_localLower_zero,h.ram,
   mul_div_cancel_left₀]
  exact_mod_cast Module.finrank_pos.ne'
 rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),
  ← Finset.add_sum_erase _ (fun σ ↦ ((jump (localLower K E)) σ:ℝ)) (Finset.mem_univ 1),jump_one,
  Nat.cast_zero,zero_add,add_div,Finset.sum_div,ite_eq_left rfl]
 apply iff_of_eq
 congr 2
 refine Finset.sum_congr rfl (fun σ hσ ↦ ?_)
 rw [ite_eq_right (Finset.mem_erase.mp hσ).1,hl.mass_eq (Finset.mem_erase.mp hσ).1,min_eq_right]
 gcongr
 exact hm σ
include h hg in
private lemma cut_ram (hm : ∀ σ,(jump (localLower K E)) σ≤(jump (localLower K E)) g):
  ∃ m,Cut χ m:=by
 obtain ⟨π,hp⟩:=val_surjective E (exp (-1))
 obtain ⟨A,hA,hAv,hAs⟩:=h.norm_pair hp
 have hub (B:Kˣ) (hB : ‖(A:K)-B‖ < ‖π‖ ^ ((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ)):χ.symbol A=χ.symbol B:=
  (localInv K).injective (hAs.trans (h.upper hp hg hm B (hA ▸ hB)).symm)
 obtain ⟨B,hBv,hlt,hne⟩:=h.lower hp hg hm
 rw [← hA] at hlt
 rw [← hAs,Ne,(localInv K).injective.eq_iff] at hne
 have hv:=hlt.antisymm (le_of_not_gt fun h ↦ hne (hub B h).symm)
 have he:val K ((A:K)-B)^Module.finrank K E=exp (-((((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ):ℕ):ℤ)):=by
  rw [← norm_algebraMap' E ((A:K)-B), ← norm_pow, ← val_eq_val,val_algebraMap,
   h.ram,map_pow,hp, ← exp_nsmul,nsmul_eq_mul,mul_neg_one] at hv
  exact hv
 have hd:Module.finrank K E∣((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ):=by
  apply Int.natCast_dvd_natCast.mp
  rw [← dvd_neg, ← log_exp (-((((jump (localLower K E)) g + ∑ σ,(jump (localLower K E)) σ):ℕ):ℤ)), ← he,log_pow,nsmul_eq_mul]
  exact dvd_mul_right _ _
 obtain ⟨m,hm'⟩:=hd
 have hval:val K ((A:K)-B)=exp (-(m:ℤ)):=by
  rw [hm',pow_mul,h.pow_eq hp hAv, ← norm_pow, ← val_eq_val,map_pow,hAv,
   ← exp_nsmul,nsmul_eq_mul,mul_neg_one] at hv
  exact hv
 refine ⟨m,upper_iff h hg hm m hm', ?_⟩
 intro n
 constructor
 · intro hmn x _ hx
   suffices χ.symbol A=χ.symbol (A*x) by
    rwa [χ.symbol_mul,left_eq_add] at this
   apply hub
   rw [← hv, ← val_lt_val,hval,Units.val_mul, ← mul_one_sub,map_mul,hAv,
    Valuation.map_sub_swap _ 1]
   apply (mul_le_mul_right hx _).trans_lt
   rw [← exp_add,exp_lt_exp]
   omega
 · intro hzero
   by_contra! hgt
   apply hne
   rw [← sub_eq_zero, ← χ.symbol_div]
   apply hzero
   · rw [← val_eq_one,Units.val_div_eq_div_val,map_div₀,hBv,hAv,div_self exp_ne_zero]
   · rw [Units.val_div_eq_div_val,div_sub_one A.ne_zero,map_div₀,
      Valuation.map_sub_swap,hval,hAv, ← exp_sub,exp_le_exp]
     omega
end
open scoped Classical
lemma cut (χ:Br.Char K) : ∃ m,Cut χ m:=by
 by_cases hu:χ.Unram
 · exact ⟨0,fun r hr ↦ iff_of_true (le_trans (localUpper_le_inertia _ _) hu)
    (by rw [Nat.cast_zero]; linarith),
    fun n ↦ iff_of_true (Nat.zero_le _) (fun x hx _ ↦ χ.unram_iff_units.mp hu x hx)⟩
 obtain ⟨L,_,_,h⟩:=exists_chart χ (localFrob_spec K)
 have:=h.nontrivial hu
 obtain ⟨σ,hσ⟩:=exists_ne (1:Gal(L/K))
 obtain ⟨g,-,hm⟩:=Finset.exists_max_image Finset.univ (jump (localLower K L))
  Finset.univ_nonempty
 apply cut_ram h _ (fun τ ↦ hm τ (Finset.mem_univ _))
 rintro rfl
 exact (((isLower_localLower K L).lt_jump hσ 0).mpr (h.mem_lower σ)).not_ge
  (by simpa using hm σ (Finset.mem_univ _))
end Cut
section Line
open LocalFld Herbrand
variable {K L:Type} [NontriviallyNormedField K] [LocalFld K]
 [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
 [FiniteDimensional K L] [IsGalois K L]
open MeasureTheory
open scoped Classical
lemma Cut.integral {χ:Br.Char K} {m:ℕ} (h:Cut χ m)
  (V:FiniteRep ℂ (GalAbs K)) (hd:V.dim=1) (hk:V.ρ.ker=χ.hom.ker):
  ∫ r in Set.Ioi (-1:ℝ),fee V (localUpper K r)=m:=by
 let b:ℝ:=m-1
 rw [setIntegral_congr_fun measurableSet_Ioi
  (g:=(Set.Iic b).indicator (fun _ ↦ (1:ℝ))),
  setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic,
  setIntegral_const,Real.volume_real_Ioc]
 · simp [b]
 · intro r hr
   simp only [fee_line V _ hd,hk,h.upper r hr,Set.indicator,Set.mem_Iic,b,
    sub_lt_iff_lt_add, ← not_lt,ite_not]
end Line
end CurveBSD.BSD.Common.Duty
section
open Filter
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
namespace Degree
open MeasureTheory
variable (D:Degree X)
def law:Measure ℝ:=
 Classical.epsilon fun μ ↦ IsFiniteMeasure μ∧μ.real univ=size (⊤:X) ∧
  (∀ s,μ.real (Ici s)=size (D.level s))∧(∀ s,μ.real (Ioi s)=size (D.strict s))
variable [CompleteSpace X]
private lemma spec:IsFiniteMeasure D.law∧D.law.real univ=size (⊤:X) ∧
  (∀ s,D.law.real (Ici s)=size (D.level s)) ∧
  (∀ s,D.law.real (Ioi s)=size (D.strict s)):=by
 unfold law
 refine Classical.epsilon_spec (P2.exists_law_of_tail (ge:=fun s ↦ size (D.level s))
  (mass:=size (⊤:X)) (gt:=fun s ↦ size (D.strict s))
  (fun _ _ h ↦ size_mono (D.strict_anti h)) ?_ ?_ ?_ ?_)
 · simpa only [size_bot] using! (continuous_size.tendsto _).comp (lim_high D.wins_strict)
 · exact (continuous_size.tendsto _).comp (lim_low D.wins_strict)
 · exact fun s ↦ (continuous_size.tendsto _).comp (lim_left D.wins_strict s)
 · exact fun s ↦ (continuous_size.tendsto _).comp (lim_right D.wins_strict s)
instance:IsFiniteMeasure D.law:=D.spec.1
lemma law_univ:D.law.real univ=size (⊤:X):=D.spec.2.1
lemma law_Ici (s:ℝ):D.law.real (Ici s)=size (D.level s):=D.spec.2.2.1 s
lemma law_Ioi (s:ℝ):D.law.real (Ioi s)=size (D.strict s):=D.spec.2.2.2 s
private lemma law_call_aux (s:ℝ):
  Integrable (fun t ↦ max (t-s) 0) D.law ∧ ∫ t,max (t-s) 0 ∂D.law=D.call s:=by
 refine P2.integral_call_eq measurable_id' ?_ D.lim_call s
 intro x y
 change (y-x) * -D.law.real (Ici x)≤_
 rw [law_Ici]
 exact (D.wins_level x).subgradient y
lemma integral_call (s:ℝ) : ∫ t,max (t-s) 0 ∂D.law=D.call s:=(D.law_call_aux s).2
lemma integrable_call (s:ℝ):Integrable (fun t ↦ max (t-s) 0) D.law:=
 (D.law_call_aux s).1
lemma law_Iic (s:ℝ):
  D.law.real (Iic s)=size (⊤:X)-size (D.strict s):=by
 rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,law_univ,law_Ioi]
private lemma law_put_aux (s:ℝ):
  Integrable (fun t ↦ max (s-t) 0) D.law ∧ ∫ t,max (s-t) 0 ∂D.law=D.put s:=by
 have key (x y:ℝ):
   (y-x) * -D.law.real {t | x ≤ -t}≤D.put (-y)-D.put (-x):=by
  have e:{t | x ≤ -t}=Iic (-x):=by
   ext t; change x ≤ -t ↔ t ≤ -x
   constructor <;> intro h <;> linarith
  rw [e,law_Iic,put,put]
  linarith only [(D.wins_strict (-x)).subgradient (-y)]
 simpa only [neg_neg,sub_neg_eq_add,add_comm _ s, ← sub_eq_add_neg] using!
  P2.integral_call_eq (S:=fun t ↦ -t) (f:=fun t ↦ D.put (-t)) measurable_id'.neg
   key (D.lim_put.comp tendsto_neg_atTop_atBot) (-s)
lemma integral_put (s:ℝ) : ∫ t,max (s-t) 0 ∂D.law=D.put s:=(D.law_put_aux s).2
lemma integrable_put (s:ℝ):Integrable (fun t ↦ max (s-t) 0) D.law:=
 (D.law_put_aux s).1
private lemma pos_neg (t:ℝ):max (t-0) 0-max (0-t) 0=t:=by
 rcases le_total t 0 with h | h
 · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
 · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
lemma integrable:Integrable (fun t ↦ t) D.law:=
 ((D.integrable_call 0).sub (D.integrable_put 0)).congr (Eventually.of_forall pos_neg)
lemma integral : ∫ t,t ∂D.law=D.val ⊤:=by
 have h:=integral_sub (D.integrable_call 0) (D.integrable_put 0)
 simp only [pos_neg,integral_call,integral_put,put] at h
 rw [h]
 ring
theorem call_zero_iff (s : ℝ) : D.call s = 0 ↔ ∀ᵐ t ∂D.law, t ≤ s := by
 rw [← integral_call,integral_eq_zero_iff_of_nonneg
  (by intro; exact le_max_right _ _) (D.integrable_call s)]
 simp only [EventuallyEq,Pi.zero_apply,max_eq_right_iff,sub_nonpos]
lemma law_eq {μ:Measure ℝ} [IsFiniteMeasure μ] (hi:Integrable (fun t ↦ t) μ)
  (h : ∀ s,D.call s = ∫ t,max (t-s) 0 ∂μ):D.law=μ:=
 P2.ext_of_integral_call D.integrable hi (fun s ↦ (D.integral_call s).trans (h s))
variable {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 (E:Degree Y)
def conv (s:ℝ) := ∫ t,D.call (s-t) ∂E.law
variable [CompleteSpace Y]
private lemma isum:
  Integrable (fun p ↦ p.1+p.2) (D.law.prod E.law):=
 (D.integrable.comp_fst _).add (E.integrable.comp_snd _)
private lemma inner (s y:ℝ):
  ∫ x,max (x+y-s) 0 ∂D.law=D.call (s-y):=by
 simp only [show ∀ x:ℝ,x+y-s=x-(s-y) from fun _ ↦ by ring,integral_call]
lemma conv_integrable (s:ℝ):Integrable (fun t ↦ D.call (s-t)) E.law:=
 (P2.integrable_call (D.isum E) s).integral_prod_right.congr (Eventually.of_forall (D.inner s))
lemma law_conv_integrable:Integrable (fun t ↦ t) (D.law∗E.law):=by
 unfold Measure.conv
 rw [integrable_map_measure (by fun_prop) (by fun_prop)]
 exact D.isum E
lemma law_conv (s:ℝ):
  ∫ t,max (t-s) 0 ∂(D.law∗E.law)=D.conv E s:=by
 unfold Measure.conv
 rw [integral_map (by fun_prop) (by fun_prop),integral_prod_symm _ (P2.integrable_call (D.isum E) s)]
 simp only [inner,conv]
lemma conv_comm (s:ℝ):D.conv E s=E.conv D s:=by
 rw [← law_conv, ← law_conv,Measure.conv_comm]
end Degree
end CurveBSD.BSD.H.Bundles
end
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
structure FrameOps (l:X → Z) (r:Y → Z):Prop where
 l_inf x y:l (x⊓y)=l x⊓l y
 l_sup x y:l (x⊔y)=l x⊔l y
 l_top:l ⊤=⊤
 r_inf x y:r (x⊓y)=r x⊓r y
 r_sup x y:r (x⊔y)=r x⊔r y
 r_top:r ⊤=⊤
 rect x y:size (l x⊓r y)=size x*size y
structure Frame (D:Degree X) (E:Degree Y) (P:Degree Z)
  (l:X → Z) (r:Y → Z):Prop extends FrameOps l r where
 lower_l (x):D.Rat x →
  ↑(D.val x*size (⊤:Y)+size x*E.val ⊤)≤P (l x)
 lower_r (y):E.Rat y →
  ↑(D.val ⊤*size y+size (⊤:X)*E.val y)≤P (r y)
 upper (p:Tilt X) (q:Tilt Y) (s:ℝ):
  (P.tilt (p.via l ++ q.via r)).call s≤(D.tilt p).conv (E.tilt q) s
namespace FrameOps
variable {l:X → Z} {r:Y → Z} (F:FrameOps l r)
include F
lemma swap:FrameOps r l where
 l_inf:=F.r_inf
 l_sup:=F.r_sup
 l_top:=F.r_top
 r_inf:=F.l_inf
 r_sup:=F.l_sup
 r_top:=F.l_top
 rect y x:=by rw [inf_comm,F.rect,mul_comm]
lemma l_mono:Monotone l:=by
 intro x y h
 rw [← inf_eq_left, ← F.l_inf,inf_eq_left.mpr h]
lemma r_mono:Monotone r:=F.swap.l_mono
lemma size_l (x:X):size (l x)=size x*size (⊤:Y):=by
 simpa only [F.r_top,inf_top_eq] using F.rect x ⊤
lemma l_bot:l ⊥=⊥:=by rw [← size_eq_zero,F.size_l]; simp
end FrameOps
namespace Frame
open MeasureTheory
variable {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z} (F:Frame D E P l r)
include F
lemma call_le (s:ℝ):P.call s≤D.conv E s:=by
 simpa using F.upper [] [] s
lemma l_rat {x:X} (hx:D.Rat x):P.Rat (l x):=
 Degree.rat_of_le (F.lower_l x hx)
lemma r_rat {y:Y} (hy:E.Rat y):P.Rat (r y):=
 Degree.rat_of_le (F.lower_r y hy)
variable [CompleteSpace X] [CompleteSpace Y]
lemma swap:Frame E D P r l where
 toFrameOps:=F.toFrameOps.swap
 lower_l x hx:=by convert F.lower_r x hx using 2; ring
 lower_r y hy:=by convert F.lower_l y hy using 2; ring
 upper q p s:=by
  rw [Degree.conv_comm]
  have:P.tilt (q.via r ++ p.via l)=P.tilt (p.via l ++ q.via r):=by
   apply Degree.ext; funext x; rw [Degree.tilt_apply,Degree.tilt_apply,Tilt.score_append,Tilt.score_append, add_comm (Tilt.score _ _)]

  rw [this]
  exact F.upper p q s
omit [CompleteSpace X] in
lemma no_pos (h : ∀ x,D x ≤ ↑(0:ℝ)) (k : ∀ y,E y ≤ ↑(0:ℝ)):
  ∀ z,P z ≤ ↑(0:ℝ):=by
 have d:D.call 0≤0:=Degree.call_le fun x hx ↦ by simpa using hx.ge_iff.mp (h x)
 have e:E.call 0≤0:=Degree.call_le fun y hy ↦ by simpa using hy.ge_iff.mp (k y)
 have e':=(E.call_zero_iff 0).mp (e.antisymm (E.call_nonneg _))
 have c:D.conv E 0≤0:=
  integral_nonpos_of_ae (e'.mono fun t ht ↦ (D.call_anti (sub_nonneg.mpr ht)).trans d)
 have p:=(F.call_le 0).trans c
 intro z
 by_cases hz:P z=⊥
 · rw [hz]; exact bot_le
 have hp:P.Rat z:=hz
 rw [hp.ge_iff]
 simpa using (Degree.le_call hp 0).trans p
end Frame
end CurveBSD.BSD.H.Bundles
end
