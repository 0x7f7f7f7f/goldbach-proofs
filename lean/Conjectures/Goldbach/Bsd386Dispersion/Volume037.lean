import Conjectures.Goldbach.Bsd386Dispersion.Volume014
import Conjectures.Goldbach.Bsd386Dispersion.Volume018
import Conjectures.Goldbach.Bsd386Dispersion.Volume031
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.Henselian
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Gates.Fan
def probe (k:Line) (z:Slot) (q:Bool):Triple Line:=
 fun i => if i=z then k.paired q else k
lemma probe_axis (k z q i):(probe k z q i).axis=k.axis:=by
 unfold probe; split <;> rfl
variable {W:Type} [CommRing W] {α:Type} {s:Scene W α}
structure Preliminary (s:Scene W α) (x y z:Slot) (l k:Line) (q:Bool)
  (A B:Triple Span) (T V R:ℝ):Prop where
 bounded (i):Bounded s i R
 hA (i):Holds s i l (A i)
 hB (i):Holds s i (probe k z q i) (B i)
 bA (i):(A i).bound T
 bB (i):(B i).bound T
 wA (i):(A i).width≤1/V
 wB (i):(B i).width≤1/V
 gap:1/T≤(A x).a-(A y).a
 neg:(B z).b ≤ -(1/T)
variable {x y z:Slot} {l k:Line} {q:Bool}
private lemma intervals {T} (t:1≤T)
  (xy:x≠y) (h:Signs s x y z l k q T):
  ∃ A B:Triple Span,(∀ i,(A i).bound T)∧(∀ i,(B i).bound T) ∧
   (∀ i,Holds s i l (A i))∧(∀ i,Holds s i (probe k z q i) (B i)) ∧
   1/T≤(A x).a∧(A y).b≤0∧(B z).b ≤ -(1/T):=by
 have n:=zero_lt_one.trans_le t
 have p:=one_div_pos.mpr n
 have r:1/T≤T:=(by simpa using one_div_le_one_div_of_le zero_lt_one t:
  1/T≤1).trans t
 let f:=Span.full T n.le
 let u:Span:=⟨1/T,T,r⟩
 let v:Span:=⟨-T,-(1/T),neg_le_neg r⟩
 have bf:f.bound T:=Span.bound_full ..
 have bu:u.bound T:=⟨(show -T≤1/T by linarith),le_rfl⟩
 have bv:v.bound T:=⟨le_rfl,(show -(1/T)≤T by linarith)⟩
 obtain ⟨b,hx,hy,hz⟩:=h
 refine ⟨fun i => if i=x then u else if i=y then v else f,
  fun i => if i=z then v else f, ?_,?_,?_,?_,?_,?_,?_⟩
 · intro i; dsimp only; split_ifs <;> assumption
 · intro i; dsimp only; split_ifs <;> assumption
 · intro i; dsimp only
   split_ifs with e g
   · rw [e]; exact hx
   · rw [g]; exact hy
   · exact b i l
 · intro i; dsimp only
   unfold probe
   split
   · subst i; exact hz
   · exact b i k
 · simp [u]
 · simpa [xy.symm,v] using p.le
 · simp [v]
lemma Fit.preliminary [Shop W] [Fintype α]
  {M:Clock W} {D:α → ℝ} {d:ℕ} (h:Fit M D d s)
  (r:Trio x y z) {a} (ne:a≠k.axis):
  Spread M D d (d+28) s (fun t =>
   Away s t a k.axis ∧
   ∃ (l:Line),l.axis=a ∧
   ∃ q A B,Preliminary t x y z l k q A B (M (d+8)) (M (d+9)) (M (d+28))):=by
 refine (h.signs r a k).bind (by omega) ?_
 rintro u hu ⟨o,l,rfl,q,sg⟩
 obtain ⟨A,B,ba,bb,ha,hb,g,g',ng⟩:=intervals (M.one _) r.xy sg
 refine (hu.trim_all (fun _ => l) (fun _ => rfl) A
  (fun i => (ba i).mono (M.mono (by omega))) ha).bind (by omega) ?_
 rintro v hv ⟨o',-,A',sa,wa,ha'⟩
 have vb (i):Holds v i (probe k z q i) (B i):=
  (hb i).keep (o' i _ (by rw [probe_axis]; exact ne.symm))
 refine (hv.trim_all (probe k z q) (probe_axis _ _ _) B
  (fun i => (bb i).mono (M.mono (by omega))) vb).map ?_
 rintro t ⟨o'',bd,B',sb,wb,hb'⟩
 refine ⟨fun i p pa pb => (o i p pa pb).trans ((o' i p pa).trans (o'' i p pb)),
  l,rfl,q,A',B',⟨bd,fun i => (ha' i).keep (o'' i _ ne),hb',
   fun i => (ba i).sub (sa i),fun i => (bb i).sub (sb i),
   wa,fun i => (wb i).trans (one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))),
   ?_,(sb z).2.trans ng⟩⟩
 linarith only [g,g',(sa x).1,(sa y).2,(A' y).ok]
namespace Preliminary
variable {A B:Triple Span} {T V R:ℝ}
variable (p:Preliminary s x y z l k q A B T V R)
include p
lemma off {i} (hi:i≠z):Holds s i k (B i):=by
 simpa [probe,hi] using p.hB i
lemma here:Holds s z (k.paired q) (B z):=by
 simpa [probe] using p.hB z
lemma interpolate (r:Trio x y z) (ht:0<T):
  ∃ L b:ℝ, |L| ≤ 2*T*T ∧
   ∀ i,i≠z → (B i).a-L*(A i).a=b:=by
 let L:=((B x).a-(B y).a)/((A x).a-(A y).a)
 have pos:0<(A x).a-(A y).a:=(one_div_pos.mpr ht).trans_le p.gap
 refine ⟨L,(B x).a-L*(A x).a, ?_, ?_⟩
 · rw [show |L| = _ from abs_div ..,abs_of_pos pos]
   calc
    _≤(2*T)/(1/T):=
     div_le_div₀ (by positivity) (by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (p.bB x).abs (p.bB y).abs))
      (by positivity) p.gap
    _=_:=by field_simp
 · intro i hi
   rcases r.cases i with e|e|e
   · rw [e]
   · have eq:L*((A x).a-(A y).a)=(B x).a-(B y).a:=
      div_mul_cancel₀ _ pos.ne'
     rw [e]
     linarith
   · exact (hi e).elim
end Preliminary
end CurveBSD.BSD.H.Gates.Fan
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real Filter Set
open scoped Topology
private lemma touch {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g:E → ℝ} {x:E} (h:ConvexOn ℝ univ f) (dg:DifferentiableAt ℝ g x)
  (le:f≤g) (eq:g x=f x):
  DifferentiableAt ℝ f x:=by
 obtain ⟨d,hd⟩:=dg
 rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd
 refine ⟨d,hasFDerivAt_iff_isLittleO_nhds_zero.mpr (.of_bound fun c hc => ?_)⟩
 have t:Tendsto Neg.neg (𝓝 (0:E)) (𝓝 0):=by simpa using continuous_neg.tendsto (0:E)
 filter_upwards [hd.bound hc,t.eventually (hd.bound hc)] with v hp hn
 have hm:=h.2 (mem_univ (x+v)) (mem_univ (x+ -v))
  (by norm_num:(0:ℝ)≤1/2) (by norm_num:(0:ℝ)≤1/2) (by norm_num)
 rw [show (1/2:ℝ)•(x+v)+(1/2:ℝ)•(x+ -v)=x by module,smul_eq_mul,smul_eq_mul] at hm
 rw [map_neg,norm_neg] at hn
 rw [norm_eq_abs,abs_le]
 constructor <;> linarith [le (x+v),le (x+ -v),
  (le_abs_self _).trans hp,(le_abs_self _).trans hn]
private lemma tangent_BX683cbe01c705 {g:ℝ → ℝ} (h:ConvexOn ℝ univ g):
  ∃ d, ∀ t,g 0+t*d≤g t:=by
 have z:0∈interior (univ:Set ℝ):=by simp
 refine ⟨derivWithin g (Ioi 0) 0,fun t => ?_⟩
 rcases lt_trichotomy t 0 with ht|rfl|ht
 · have k:=(h.slope_le_leftDeriv_of_mem_interior trivial z ht).trans
    (h.leftDeriv_le_rightDeriv_of_mem_interior z)
   rw [slope_def_field,div_le_iff₀ (by linarith)] at k
   linarith
 · simp
 · have k:=h.rightDeriv_le_slope_of_mem_interior z trivial ht
   rw [slope_def_field,le_div_iff₀ (by linarith)] at k
   linarith
variable {I:Type} [Fintype I] {f:(I → ℝ) → ℝ} {x:I → ℝ}
lemma Stack.linear (h:Stack f) (x u:I → ℝ):
  ConvexOn ℝ univ (fun t:ℝ => f (x+t•u)):=by
 convert! h.convex.comp_affineMap (AffineMap.lineMap x (x+u)) using 1
 ext t; simp [AffineMap.lineMap_apply,add_comm]
private lemma inf_diff (h:Stack f) {u v:I → ℝ}
  (hu:DifferentiableAt ℝ (fun t:ℝ => f (x+t•u)) 0)
  (hv:DifferentiableAt ℝ (fun t:ℝ => f (x+t•v)) 0):
  DifferentiableAt ℝ (fun t:ℝ => f (x+t•(u⊓v))) 0:=by
 obtain ⟨d,hd⟩:=tangent_BX683cbe01c705 (h.linear x (u⊔v))
 have k:DifferentiableAt ℝ (fun t => f x+t*d) 0:=by fun_prop
 refine touch (h.linear ..) ((hu.add hv).sub k) ?_ (by simp)
 intro t
 have p:=h.submod (x+t•u) (x+t•v)
 rw [← add_sup, ← add_inf] at p
 simp only [zero_smul,add_zero] at hd
 simp only [Pi.add_apply,Pi.sub_apply]
 rcases le_total 0 t with ht|ht
 · have a:t•u⊔t•v=t•(u⊔v):=funext fun _ => (mul_max_of_nonneg _ _ ht).symm
   have b:t•u⊓t•v=t•(u⊓v):=funext fun _ => (mul_min_of_nonneg _ _ ht).symm
   rw [a,b] at p
   linarith [hd t]
 · have r:Antitone (t*·):=fun _ _ q => mul_le_mul_of_nonpos_left q ht
   have a:t•u⊔t•v=t•(u⊓v):=funext fun _ => (r.map_min).symm
   have b:t•u⊓t•v=t•(u⊔v):=funext fun _ => (r.map_max).symm
   rw [a,b] at p
   linarith [hd t]
lemma Stack.diff [DecidableEq I] (h:Stack f)
  (hd : ∀ i:I,DifferentiableAt ℝ (fun t:ℝ => f (x+t•Pi.single i 1)) 0):
  DifferentiableAt ℝ f x:=by
 cases isEmpty_or_nonempty I
 · exact (differentiableAt_const (f x)).congr_of_eventuallyEq
    (.of_forall fun _ => congrArg _ (Subsingleton.elim ..))
 let c:ℝ:=Fintype.card I
 have hc:0<c:=by unfold c; positivity
 let u i (y:I → ℝ):=x+(c*(y i-x i))•Pi.single i (1:ℝ)
 have sum : ∑ _i:I,c⁻¹=1:=by simp [c]
 have d i:DifferentiableAt ℝ (fun y => f (u i y)) x:=by
  exact DifferentiableAt.comp x (g:=fun t:ℝ => f (x+t•Pi.single i 1))
   (f:=fun y => c*(y i-x i)) (by simpa using hd i) (by fun_prop)
 apply touch h.convex (g:=fun y => ∑ i,c⁻¹•f (u i y))
   (DifferentiableAt.fun_sum fun i _ => (d i).const_smul c⁻¹)
 · intro y
   have e : ∑ i,c⁻¹•u i y=y:=by
    simp only [u,smul_add,smul_smul,inv_mul_cancel_left₀ hc.ne',Finset.sum_add_distrib]
    rw [← Finset.sum_smul,sum,one_smul]
    ext; simp [Pi.single_apply]
   exact (congrArg f e).symm.le.trans
    (h.convex.map_sum_le (fun _ _ => by positivity) sum (fun _ _ => trivial))
 · simp only [u,sub_self,mul_zero,zero_smul,add_zero,← Finset.sum_smul,sum,one_smul]
structure Regular (f:(I → ℝ) → ℝ):Prop where
 stack:Stack f
 pos:0<f 1
 diff:DifferentiableAt ℝ f 1
def expect (f:(I → ℝ) → ℝ):(I → ℝ) →L[ℝ] ℝ:=
 (f 1)⁻¹•fderiv ℝ f 1
namespace Regular
omit [Fintype I] in
lemma mul (hf:Regular f) (u):f 1*expect f u=fderiv ℝ f 1 u:=by
 simp [expect,hf.pos.ne']
lemma line (hf:Regular f) (u):
  HasDerivAt (fun t:ℝ => f (1+t•u)) (f 1*expect f u) 0:=by
 rw [hf.mul]
 exact hf.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
  (show HasDerivAt (fun t:ℝ => 1+t•u) u 0 by
   simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add 1) (by simp)
lemma one (hf:Regular f):expect f 1=1:=by
 have d:HasDerivAt (fun t => (1+t)*f 1) (f 1) 0:=by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (f 1)
 apply mul_left_cancel₀ hf.pos.ne'
 rw [mul_one]
 apply (hf.line 1).unique (d.congr_of_eventuallyEq ?_)
 filter_upwards [le_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
 rw [← hf.stack.hom 1 (by linarith),add_smul,one_smul]
lemma support (hf:Regular f) (u):expect f u≤f u/f 1:=by
 have h:=(hf.stack.linear ..).le_slope_of_hasDerivAt trivial trivial
  zero_lt_one (hf.line (u-1))
 simp only [slope_def_field,one_smul,zero_smul,add_zero,add_sub_cancel,
  sub_zero,div_one,map_sub,hf.one] at h
 exact (le_div_iff₀ hf.pos).mpr (by linarith)
lemma mono (hf:Regular f):Monotone (expect f):=by
 intro u v huv
 rw [← sub_nonpos, ← map_sub]
 apply (hf.support _).trans
 exact div_nonpos_of_nonpos_of_nonneg
  ((hf.stack.mono (sub_nonpos.mpr huv)).trans_eq hf.stack.zero) hf.pos.le
variable {J:Type} [Fintype J] {g:(J → ℝ) → ℝ}
lemma marginal (hf:Regular f) (hg:Regular g)
  (projection:J → I) (c) (h : ∀ u,g (u∘projection)=f u*c) (u):
  expect g (u∘projection)=expect f u:=by
 have e:g 1=f 1*c:=h 1
 apply mul_left_cancel₀ hg.pos.ne'
 have d:=(hf.line u).mul_const c
 rw [mul_right_comm, ← e] at d
 exact (hg.line _).unique (d.congr_of_eventuallyEq
  (.of_forall fun t => h (1+t•u)))
lemma joint (hf:Regular f) (hg:Regular g)
  {p:(I×J → ℝ) → ℝ} (hp:Stack p)
  (fst : ∀ u,p (u∘Prod.fst)=f u*g 1)
  (snd : ∀ u,p (u∘Prod.snd)=g u*f 1):
  Regular p:=by
 classical
 have e:p 1=f 1*g 1:=fst 1
 refine ⟨hp,e.symm ▸ mul_pos hf.pos hg.pos,hp.diff ?_⟩
 rintro ⟨i,j⟩
 let u:I → ℝ:=Pi.single i 1
 let v:J → ℝ:=Pi.single j 1
 have eq:Pi.single (i,j) 1=u∘Prod.fst⊓v∘Prod.snd:=by
  ext ⟨a,b⟩
  simp [u,v,Pi.single_apply]
  split_ifs <;> norm_num <;> aesop
 rw [eq]
 apply inf_diff hp
 · exact (((hf.line u).mul_const _).congr_of_eventuallyEq
    (.of_forall fun t => fst (1+t•u))).differentiableAt
 · exact (((hg.line v).mul_const _).congr_of_eventuallyEq
    (.of_forall fun t => snd (1+t•v))).differentiableAt
end Regular
end CurveBSD.BSD.H.Row.Exchange
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
section
variable {S T:Subobject X}
lemma kernel_gradeπ (S T:Subobject X):
  kernelSubobject (gradeπ S T)=S.pull T.arrow:=by
 have h:=kernel_comp (gradeπ S T) (gradeι S T)
 rw [gradeπ_gradeι,kernel_comp,kernel_proj,
  (kernel_eq_bot_iff (f:=gradeι S T)).mpr inferInstance,pull_bot] at h
 exact h.symm
lemma image_gradeι (S T:Subobject X):
  imageSubobject (gradeι S T)=T.push S.proj:=
 image_arrow _
@[simp]
lemma ofLE_gradeπ (h:S≤T):ofLE S T h ≫ gradeπ S T=0:=by
 rw [← cancel_mono (gradeι S T),Category.assoc,gradeπ_gradeι,ofLE_arrow_assoc,
  cokernel.condition,zero_comp]
@[simp] lemma ofLE_gradeπ_assoc (h:S≤T)
  {BXZ} (BXw:_ ⟶ BXZ):
  ofLE S T h ≫ gradeπ S T ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply ofLE_gradeπ <;> assumption
lemma image_ofLE (h:S≤T):imageSubobject (ofLE S T h)=S.pull T.arrow:=by
 apply push_injective T.arrow
 rw [← image_comp,ofLE_arrow,image_arrow,push_pull,image_arrow,inf_eq_right.mpr h]
abbrev gradeSC (h:S≤T):ShortComplex C:=
 ShortComplex.mk _ _ (ofLE_gradeπ h)
lemma gradeSC_shortExact (h:S≤T):(gradeSC h).ShortExact where
 exact:=by
  rw [ShortComplex.exact_iff_image_eq_kernel]
  exact (image_ofLE h).trans (kernel_gradeπ S T).symm
 mono_f:=inferInstanceAs (Mono (ofLE S T h))
 epi_g:=inferInstanceAs (Epi (gradeπ S T))
@[simp]
lemma gradeι_quotOfLE (h:S≤T):gradeι S T ≫ quotOfLE h=0:=by
 rw [← cancel_epi (gradeπ S T),gradeπ_gradeι_assoc,proj_quotOfLE,
  cokernel.condition,comp_zero]
@[simp] lemma gradeι_quotOfLE_assoc (h:S≤T)
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeι S T ≫ quotOfLE h ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply gradeι_quotOfLE <;> assumption
lemma kernel_quotOfLE (h:S≤T):kernelSubobject (quotOfLE h)=T.push S.proj:=by
 apply pull_injective S.proj
 rw [← kernel_comp,proj_quotOfLE,kernel_proj,pull_push,kernel_proj,sup_eq_right.mpr h]
abbrev gradeSC' (h:S≤T):ShortComplex C:=
 ShortComplex.mk _ _ (gradeι_quotOfLE h)
instance gradeπ_bot_isIso (T:Subobject X):IsIso (gradeπ ⊥ T):=by
 rw [isIso_iff_mono_and_epi, ← kernel_eq_bot_iff,kernel_gradeπ,pull_bot]
 exact ⟨kernel_eq_bot_iff.mpr inferInstance,inferInstance⟩
instance gradeι_top_isIso (S:Subobject X):IsIso (gradeι S ⊤):=by
 rw [isIso_iff_mono_and_epi, ← image_eq_top_iff,image_gradeι,push_top]
 exact ⟨inferInstance,image_eq_top_iff.mpr inferInstance⟩
end
section Map
variable {S T:Subobject X} {S' T':Subobject Y} {S'' T'':Subobject Z}
lemma push_quotMap (f:X ⟶ Y) (h:S.push f≤S') (T:Subobject X):
  (T.push S.proj).push (quotMap f h)=(T.push f).push S'.proj:=by
 rw [← push_comp,proj_quotMap,push_comp]
def gradeMap (f:X ⟶ Y) (h:S.push f≤S') (k:T.push f≤T'):
  grade S T ⟶ grade S' T':=
 subRestrict (S:=T.push S.proj) (T:=T'.push S'.proj) (quotMap f h)
  (by rw [push_quotMap]; exact push_mono _ k)
variable (f:X ⟶ Y) (h:S.push f≤S') (k:T.push f≤T')
@[simp]
lemma gradeMap_gradeι:gradeMap f h k ≫ gradeι S' T'=gradeι S T ≫ quotMap f h:=
 subRestrict_arrow ..
@[simp] lemma gradeMap_gradeι_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeMap f h k ≫ gradeι S' T' ≫ BXw=gradeι S T ≫ quotMap f h ≫ BXw:=by
 apply BX.Follow.two
 apply gradeMap_gradeι <;> assumption
@[simp]
lemma gradeπ_gradeMap:gradeπ S T ≫ gradeMap f h k=subRestrict f k ≫ gradeπ S' T':=by
 rw [← cancel_mono (gradeι S' T'),Category.assoc,gradeMap_gradeι,gradeπ_gradeι_assoc,
  proj_quotMap,Category.assoc,gradeπ_gradeι,subRestrict_arrow_assoc]
@[simp] lemma gradeπ_gradeMap_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeπ S T ≫ gradeMap f h k ≫ BXw=subRestrict f k ≫ gradeπ S' T' ≫ BXw:=by
 apply BX.Follow.two
 apply gradeπ_gradeMap <;> assumption
@[simp]
lemma gradeMap_id (S T:Subobject X):
  gradeMap (𝟙 X) (push_id_le (le_refl S)) (push_id_le (le_refl T))=𝟙 _:=by
 rw [← cancel_mono (gradeι S T),gradeMap_gradeι,quotMap_id,
  Category.comp_id,Category.id_comp]
lemma gradeMap_comp (g:Y ⟶ Z) (h':S'.push g≤S'') (k':T'.push g≤T''):
  gradeMap (f ≫ g) (push_comp_le h h') (push_comp_le k k') =
   gradeMap f h k ≫ gradeMap g h' k':=by
 rw [← cancel_mono (gradeι S'' T''),gradeMap_gradeι,quotMap_comp f g h h',
  Category.assoc,gradeMap_gradeι,gradeMap_gradeι_assoc]
lemma gradeMap_eq_zero_iff:gradeMap f h k=0 ↔ T.push f≤S':=by
 rw [← cancel_mono (gradeι S' T'), ← cancel_epi (gradeπ S T),
  gradeMap_gradeι,gradeπ_gradeι_assoc,proj_quotMap,zero_comp,comp_zero,push_le_iff]
lemma image_gradeMap_push:
  (imageSubobject (gradeMap f h k)).push (gradeι S' T')=(T.push f).push S'.proj:=by
 rw [← image_comp,gradeMap_gradeι,image_comp,image_gradeι,push_quotMap]
lemma kernel_gradeMap_pull:
  (kernelSubobject (gradeMap f h k)).pull (gradeπ S T)=(S'.pull f).pull T.arrow:=by
 rw [← kernel_comp,gradeπ_gradeMap,kernel_comp,kernel_gradeπ,
  ← pull_comp,subRestrict_arrow,pull_comp]
lemma epi_gradeMap_iff:
  Epi (gradeMap f h k) ↔ T'≤S'⊔T.push f:=by
 rw [← image_eq_top_iff, ← top_le_iff, ← push_le_push_iff (gradeι S' T'),
  push_top,image_gradeMap_push,image_gradeι,push_le_iff_le_pull,
  pull_push,kernel_proj]
lemma mono_gradeMap_iff:
  Mono (gradeMap f h k) ↔ T⊓S'.pull f≤S:=by
 rw [← kernel_eq_bot_iff, ← le_bot_iff, ← pull_le_pull_iff (gradeπ S T),
  pull_bot,kernel_gradeMap_pull,kernel_gradeπ, ← push_le_iff_le_pull,
  push_pull,image_arrow]
end Map
section OfLE
variable {S T S' T':Subobject X}
def gradeOfLE (h:S≤S') (k:T≤T'):grade S T ⟶ grade S' T':=
 gradeMap (𝟙 X) (push_id_le h) (push_id_le k)
variable (h:S≤S') (k:T≤T')
@[simp]
lemma gradeOfLE_gradeι:
  gradeOfLE h k ≫ gradeι S' T'=gradeι S T ≫ quotOfLE h:=
 gradeMap_gradeι ..
@[simp] lemma gradeOfLE_gradeι_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeOfLE h k ≫ gradeι S' T' ≫ BXw=gradeι S T ≫ quotOfLE h ≫ BXw:=by
 apply BX.Follow.two
 apply gradeOfLE_gradeι <;> assumption
@[simp]
lemma gradeπ_gradeOfLE:
  gradeπ S T ≫ gradeOfLE h k=ofLE T T' k ≫ gradeπ S' T':=by
 rw [gradeOfLE,gradeπ_gradeMap,subRestrict_ofLE]
@[simp] lemma gradeπ_gradeOfLE_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeπ S T ≫ gradeOfLE h k ≫ BXw=ofLE T T' k ≫ gradeπ S' T' ≫ BXw:=by
 apply BX.Follow.two
 apply gradeπ_gradeOfLE <;> assumption
lemma mono_gradeOfLE_iff:Mono (gradeOfLE h k) ↔ T⊓S'≤S:=by
 rw [gradeOfLE,mono_gradeMap_iff,pull_id]
lemma epi_gradeOfLE_iff:Epi (gradeOfLE h k) ↔ T'≤S'⊔T:=by
 rw [gradeOfLE,epi_gradeMap_iff,push_id]
lemma gradeOfLE_eq_zero_iff:gradeOfLE h k=0 ↔ T≤S':=by
 rw [gradeOfLE,gradeMap_eq_zero_iff,push_id]
@[simp]
lemma gradeOfLE_refl (S T:Subobject X):
  gradeOfLE (le_refl S) (le_refl T)=𝟙 _:=
 gradeMap_id S T
@[simp]
lemma gradeOfLE_comp {S'' T'':Subobject X} (h':S'≤S'') (k':T'≤T''):
  gradeOfLE h k ≫ gradeOfLE h' k'=gradeOfLE (h.trans h') (k.trans k'):=by
 rw [gradeOfLE,gradeOfLE, ← gradeMap_comp]
 simp only [Category.id_comp]
 rfl
@[simp] lemma gradeOfLE_comp_assoc {S'' T'':Subobject X} (h':S'≤S'') (k':T'≤T'')
  {BXZ} (BXw:_ ⟶ BXZ):
  gradeOfLE h k ≫ gradeOfLE h' k' ≫ BXw=gradeOfLE (h.trans h') (k.trans k') ≫ BXw:=by
 apply BX.Follow.one
 apply gradeOfLE_comp <;> assumption
instance (S:Subobject X) (k:T≤T'):Mono (gradeOfLE (le_refl S) k):=
 (mono_gradeOfLE_iff ..).mpr inf_le_right
instance (h:S≤S') (T:Subobject X):Epi (gradeOfLE h (le_refl T)):=
 (epi_gradeOfLE_iff ..).mpr le_sup_right
abbrev gradeSC₃ {S T U:Subobject X} (h:S≤T) (k:T≤U):ShortComplex C:=
 ShortComplex.mk (gradeOfLE (le_refl S) k) (gradeOfLE h (le_refl U)) (by
  rw [gradeOfLE_comp,gradeOfLE_eq_zero_iff])
lemma kernel_gradeOfLE:
  kernelSubobject (gradeOfLE h k)=(S'.push S.proj).pull (gradeι S T):=by
 rw [← kernel_quotOfLE h, ← kernel_comp, ← gradeOfLE_gradeι h k,kernel_comp,
  (kernel_eq_bot_iff (f:=gradeι S' T')).mpr inferInstance,pull_bot]
lemma image_gradeOfLE_push:
  (imageSubobject (gradeOfLE h k)).push (gradeι S' T')=T.push S'.proj:=by
 rw [gradeOfLE,image_gradeMap_push,push_id]
lemma gradeSC₃_shortExact {S T U:Subobject X} (h:S≤T) (k:T≤U):
  (gradeSC₃ h k).ShortExact where
 exact:=by
  rw [ShortComplex.exact_iff_image_eq_kernel]
  change imageSubobject (gradeOfLE (le_refl S) k)=kernelSubobject (gradeOfLE h (le_refl U))
  apply push_injective (gradeι S U)
  rw [image_gradeOfLE_push,kernel_gradeOfLE,push_pull_of_le]
  rw [image_gradeι]
  exact push_mono _ k
 mono_f:=inferInstanceAs (Mono (gradeOfLE (le_refl S) k))
 epi_g:=inferInstanceAs (Epi (gradeOfLE h (le_refl U)))
end OfLE
instance (S T:Subobject X):IsIso (gradeOfLE (show S⊓T≤S from inf_le_left) (le_refl T)):=by
 rw [isIso_iff_mono_and_epi,mono_gradeOfLE_iff]
 exact ⟨(inf_comm ..).le,inferInstance⟩
instance (S T:Subobject X):IsIso (gradeOfLE (le_refl S) (show T≤S⊔T from le_sup_right)):=by
 rw [isIso_iff_mono_and_epi,epi_gradeOfLE_iff]
 exact ⟨inferInstance,le_rfl⟩
def gradeInfIso (S T:Subobject X):grade (S⊓T) T ≅ grade S T:=
 asIso (gradeOfLE inf_le_left (le_refl T))
def gradeSupIso (S T:Subobject X):grade S T ≅ grade S (S⊔T):=
 asIso (gradeOfLE (le_refl S) le_sup_right)
section Interval
variable (S T:Subobject X)
def ofGrade (U:Subobject (grade S T)):Subobject X:=
 (U.push (gradeι S T)).pull S.proj
def toGrade (U:Subobject X):Subobject (grade S T):=
 (U.push S.proj).pull (gradeι S T)
lemma le_ofGrade (U:Subobject (grade S T)):S≤ofGrade S T U:=
 (kernel_proj S).ge.trans (kernel_le_pull ..)
lemma ofGrade_top:ofGrade S T ⊤=S⊔T:=by
 rw [ofGrade,push_top,image_gradeι,pull_push,kernel_proj]
lemma ofGrade_le_ofGrade_iff {U V:Subobject (grade S T)}:
  ofGrade S T U≤ofGrade S T V ↔ U≤V:=by
 rw [ofGrade,ofGrade,pull_le_pull_iff,push_le_push_iff]
@[simp]
lemma toGrade_ofGrade (U:Subobject (grade S T)):
  toGrade S T (ofGrade S T U)=U:=by
 rw [toGrade,ofGrade,push_pull_of_epi,pull_push_of_mono]
lemma ofGrade_toGrade (U:Subobject X):
  ofGrade S T (toGrade S T U)=(S⊔T)⊓(S⊔U):=by
 rw [toGrade,ofGrade,push_pull,image_gradeι,pull_inf,pull_push,pull_push,kernel_proj]
variable {S T} in
def gradeInterval (h:S≤T):Subobject (grade S T) ≃o Set.Icc S T where
 toFun U:=⟨ofGrade S T U,le_ofGrade .., by
  exact ((ofGrade_le_ofGrade_iff ..).mpr le_top).trans_eq
   ((ofGrade_top ..).trans (sup_eq_right.mpr h))⟩
 invFun U:=toGrade S T U.1
 left_inv U:=toGrade_ofGrade ..
 right_inv U:=Subtype.ext (show ofGrade S T (toGrade S T U.1)=U.1 from by
  rw [ofGrade_toGrade,sup_eq_right.mpr h,sup_eq_right.mpr U.2.1,inf_eq_right.mpr U.2.2])
 map_rel_iff':=ofGrade_le_ofGrade_iff S T
end Interval
end CurveBSD.CategoryTheory.Subobject
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits BSD.SharedCat
open FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
variable {S T:Subobject X}
lemma disjoint_iff_mono_desc:
  Disjoint S T ↔ Mono (biprod.desc S.arrow T.arrow):=by
 rw [disjoint_iff, ← le_bot_iff,FM.le_iff,FM.mono_iff_injective,
  injective_iff_map_eq_zero]
 simp only [mem_inf,mem_bot,ap_biprod_desc]
 constructor
 · intro h p hp
   apply biprod_ext
   · apply injective_ap S.arrow
     rw [map_zero,map_zero]
     apply h
     refine ⟨arrow_mem _ _, ?_⟩
     rw [eq_neg_of_add_eq_zero_left hp]
     exact T.neg_mem (arrow_mem _ _)
   · apply injective_ap T.arrow
     rw [map_zero,map_zero]
     apply h
     refine ⟨?_,arrow_mem _ _⟩
     rw [eq_neg_of_add_eq_zero_right hp]
     exact S.neg_mem (arrow_mem _ _)
 · rintro h _ ⟨⟨x,rfl⟩,⟨y,e⟩⟩
   have:=congrArg (ap biprod.fst) (h (biPair x (-y)) (by simp [e]))
   simp at this
   rw [this,map_zero]
lemma codisjoint_iff_epi_desc:
  Codisjoint S T ↔ Epi (biprod.desc S.arrow T.arrow):=by
 rw [codisjoint_iff,sup_eq_image_desc,image_eq_top_iff]
lemma isCompl_iff_isIso_desc:
  IsCompl S T ↔ IsIso (biprod.desc S.arrow T.arrow):=by
 rw [isCompl_iff,disjoint_iff_mono_desc,codisjoint_iff_epi_desc,isIso_iff_mono_and_epi]
lemma hom_ext_of_codisjoint (h:Codisjoint S T) {f g:X ⟶ Y}
  (hs:S.arrow ≫ f=S.arrow ≫ g) (ht:T.arrow ≫ f=T.arrow ≫ g):f=g:=by
 have:=codisjoint_iff_epi_desc.mp h
 rw [← cancel_epi (biprod.desc S.arrow T.arrow)]
 ext <;> simpa
def splitIso (h:IsCompl S T):(S:C) ⊞ (T:C) ≅ X:=
 have:=isCompl_iff_isIso_desc.mp h
 asIso (biprod.desc S.arrow T.arrow)
def splitRet (h:IsCompl S T):X ⟶ (S:C):=
 (splitIso h).inv ≫ biprod.fst
def splitProj (h:IsCompl S T):X ⟶ X:=
 splitRet h ≫ S.arrow
section
variable (h:IsCompl S T)
lemma splitIso_hom:(splitIso h).hom=biprod.desc S.arrow T.arrow:=rfl
lemma splitIso_hom_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (splitIso h).hom ≫ BXw=biprod.desc S.arrow T.arrow ≫ BXw:=by
 apply eq_whisker
 apply splitIso_hom <;> assumption
@[simp]
lemma arrow_splitIso_inv_left:S.arrow ≫ (splitIso h).inv=biprod.inl:=by
 rw [← cancel_mono (splitIso h).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
  splitIso_hom,biprod.inl_desc]
@[simp] lemma arrow_splitIso_inv_left_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  S.arrow ≫ (splitIso h).inv ≫ BXw=biprod.inl ≫ BXw:=by
 apply BX.Follow.one
 apply arrow_splitIso_inv_left <;> assumption
@[simp]
lemma arrow_splitIso_inv_right:T.arrow ≫ (splitIso h).inv=biprod.inr:=by
 rw [← cancel_mono (splitIso h).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
  splitIso_hom,biprod.inr_desc]
@[simp] lemma arrow_splitIso_inv_right_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  T.arrow ≫ (splitIso h).inv ≫ BXw=biprod.inr ≫ BXw:=by
 apply BX.Follow.one
 apply arrow_splitIso_inv_right <;> assumption
@[simp]
lemma arrow_splitRet_left:S.arrow ≫ splitRet h=𝟙 _:=by simp [splitRet]
@[simp] lemma arrow_splitRet_left_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  S.arrow ≫ splitRet h ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply arrow_splitRet_left <;> assumption
@[simp]
lemma arrow_splitRet_right:T.arrow ≫ splitRet h=0:=by simp [splitRet]
@[simp] lemma arrow_splitRet_right_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  T.arrow ≫ splitRet h ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply arrow_splitRet_right <;> assumption
instance:Epi (splitRet h):=epi_of_epi_fac (arrow_splitRet_left h)
@[simp]
lemma arrow_splitProj_left:S.arrow ≫ splitProj h=S.arrow:=by simp [splitProj]
@[simp] lemma arrow_splitProj_left_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  S.arrow ≫ splitProj h ≫ BXw=S.arrow ≫ BXw:=by
 apply BX.Follow.one
 apply arrow_splitProj_left <;> assumption
@[simp]
lemma arrow_splitProj_right:T.arrow ≫ splitProj h=0:=by simp [splitProj]
@[simp] lemma arrow_splitProj_right_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  T.arrow ≫ splitProj h ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply arrow_splitProj_right <;> assumption
@[simp]
lemma splitProj_idem:splitProj h ≫ splitProj h=splitProj h:=by
 unfold splitProj; simp
@[simp] lemma splitProj_idem_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  splitProj h ≫ splitProj h ≫ BXw=splitProj h ≫ BXw:=by
 apply BX.Follow.one
 apply splitProj_idem <;> assumption
lemma splitProj_add:splitProj h+splitProj h.symm=𝟙 X:=by
 apply hom_ext_of_codisjoint h.codisjoint <;> simp [Preadditive.comp_add]
lemma splitProj_symm:splitProj h.symm=𝟙 X-splitProj h:=
 eq_sub_of_add_eq' (splitProj_add h)
@[simp]
lemma image_splitProj:imageSubobject (splitProj h)=S:=by
 rw [splitProj,image_comp,image_eq_top_iff.mpr inferInstance,push_arrow_top]
end
variable {e:X ⟶ X}
lemma kernel_id_sub_of_idem (h:e ≫ e=e):
  kernelSubobject (𝟙 X-e)=imageSubobject e:=by
 apply le_antisymm
 · rw [FM.le_iff]
   intro x hx
   rw [mem_kernelSubobject,ap_sub,ap_id,sub_eq_zero] at hx
   exact (mem_imageSubobject ..).mpr ⟨x,hx.symm⟩
 · rw [image_le_kernel_iff,Preadditive.comp_sub,Category.comp_id,h,sub_self]
lemma image_id_sub_of_idem (h:e ≫ e=e):
  imageSubobject (𝟙 X-e)=kernelSubobject e:=by
 have k:(𝟙 X-e) ≫ (𝟙 X-e)=𝟙 X-e:=by
  rw [Preadditive.comp_sub,Category.comp_id,Preadditive.sub_comp,
   Category.id_comp,h,sub_self,sub_zero]
 rw [← kernel_id_sub_of_idem k,sub_sub_cancel]
lemma isCompl_image_kernel (h:e ≫ e=e):
  IsCompl (imageSubobject e) (kernelSubobject e):=by
 apply IsCompl.of_eq
 · rw [← le_bot_iff, ← kernel_id_sub_of_idem h,FM.le_iff]
   intro x hx
   simp only [mem_inf,mem_kernelSubobject,ap_sub,ap_id,sub_eq_zero] at hx
   exact (mem_bot x).mpr (hx.1.trans hx.2)
 · rw [← image_id_sub_of_idem h, ← top_le_iff,FM.le_iff]
   intro x _
   rw [mem_sup]
   exact ⟨_,(mem_imageSubobject ..).mpr ⟨x,rfl⟩,_,(mem_imageSubobject ..).mpr ⟨x,rfl⟩,
    by rw [ap_sub,ap_id,add_sub_cancel]⟩
lemma image_le_image_idem_iff (f:Y ⟶ X) (h:e ≫ e=e):
  imageSubobject f ≤ imageSubobject e ↔ f ≫ e = f := by
 rw [← kernel_id_sub_of_idem h,image_le_kernel_iff,Preadditive.comp_sub,
  Category.comp_id,sub_eq_zero,eq_comm]
@[simp]
lemma kernel_splitProj (h:IsCompl S T):kernelSubobject (splitProj h)=T:=by
 rw [← image_id_sub_of_idem (splitProj_idem h), ← splitProj_symm h,image_splitProj]
lemma exists_idem_iff (S:Subobject X):
  (∃ e:X ⟶ X,e ≫ e=e∧imageSubobject e=S) ↔ IsComplemented S:=by
 constructor
 · rintro ⟨e,he,rfl⟩; exact ⟨_,isCompl_image_kernel he⟩
 · rintro ⟨T,h⟩; exact ⟨_,splitProj_idem h,image_splitProj h⟩
lemma exists_ret_iff (S:Subobject X):
  (∃ f,S.arrow ≫ f=𝟙 _) ↔ IsComplemented S:=by
 constructor
 · rintro ⟨f,hf⟩
   have:=epi_of_epi_fac hf
   exact (exists_idem_iff S).mp ⟨f ≫ S.arrow,
    by rw [Category.assoc, ← Category.assoc S.arrow,hf,Category.id_comp],
    by rw [image_comp,image_eq_top_iff.mpr inferInstance,push_arrow_top]⟩
 · rintro ⟨T,h⟩; exact ⟨_,arrow_splitRet_left h⟩
end CurveBSD.CategoryTheory.Subobject
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped ZeroObject ENNReal
variable {C:Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y Z:C}
@[simp] theorem elen_zero:elen (0:C)=0:=
 (LengthInf.std C).len_zero
@[simp] theorem elen_biprod (X Y:C):elen (X ⊞ Y)=elen X+elen Y:=
 (LengthInf.std C).len_biprod X Y
@[simp] theorem esize_mk (f:X ⟶ Y) [Mono f]:
  esize (Subobject.mk f)=elen X:=
 (LengthInf.std C).size_mk f
@[simp] theorem esize_top (X:C):esize (⊤:Subobject X)=elen X:=
 (LengthInf.std C).size_top X
@[simp] theorem esize_bot (X:C):esize (⊥:Subobject X)=0:=
 (LengthInf.std C).size_bot X
lemma esize_imageSubobject (f:X ⟶ Y):
  esize (imageSubobject f)=erk f:=
 (LengthInf.std C).size_imageSubobject f
@[simp] theorem erk_zero:erk (0:X ⟶ Y)=0:=
 (LengthInf.std C).rk_zero
@[simp] theorem erk_id (X:C):erk (𝟙 X)=elen X:=
 (LengthInf.std C).rk_id X
@[simp] theorem erk_arrow (S:Subobject X):erk S.arrow=esize S:=
 (LengthInf.std C).rk_arrow S
@[simp] theorem elen_eq_zero:elen X=0 ↔ IsZero X:=
 (LengthInf.std C).len_eq_zero LengthInf.faithful
@[simp] theorem esize_eq_zero (S:Subobject X):esize S=0 ↔ S=⊥:=
 (LengthInf.std C).size_eq_zero LengthInf.faithful S
@[simp] theorem erk_eq_zero (f:X ⟶ Y):erk f=0 ↔ f=0:=
 (LengthInf.std C).rk_eq_zero LengthInf.faithful f
omit [LengthInf C] in
lemma LengthInf.ext {L K:LengthInf C} (h : ∀ X,L.chosen X=K.chosen X):L=K:=by
 cases L; cases K
 dsimp at h
 cases Len.ext h
 rfl
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
private lemma stalk_point_eq {X Y:Scheme.{0}} {f g:X ⟶ Y} (x:X)
  (hx:X.fromSpecStalk x ≫ f=X.fromSpecStalk x ≫ g):f x=g x:=by
 have e (j:X ⟶ Y):(X.fromSpecStalk x ≫ j) (IsLocalRing.closedPoint _)=j x:=
  (Scheme.Hom.comp_apply (X.fromSpecStalk x) j _).trans (congrArg (fun y:X => j y) Scheme.fromSpecStalk_closedPoint)
 have ef:=e f
 rw [hx] at ef
 exact ef.symm.trans (e g)
lemma scheme_ext_local {X Y:Scheme.{0}} {f g:X ⟶ Y}
  (h : ∀ x,X.fromSpecStalk x ≫ f=X.fromSpecStalk x ≫ g):f=g:=by
 have base x:f x=g x:=by
  exact stalk_point_eq x (h x)
 refine Scheme.Hom.ext (by ext x; exact base x) (fun U => ?_)
 have test {V:X.Opens} {p q:Γ(Y,U) ⟶ Γ(X,V)}
   (k : ∀ x hx,p ≫ X.presheaf.germ V x hx=q ≫ X.presheaf.germ V x hx):p=q:=by
  ext s
  exact TopCat.Presheaf.section_ext X.sheaf _ _ _ (fun x hx => ConcreteCategory.congr_hom (k x hx) s)
 refine test (V:=g ⁻¹ᵁ U) (fun x hx => ?_)
 rw [Category.assoc,TopCat.Presheaf.germ_res]
 have fy:f x∈U:=(base x).symm ▸ (show g x∈U from hx)
 refine (f.germ_stalkMap U x fy).symm.trans (Eq.trans ?_ (g.germ_stalkMap U x hx))
 have aux {y z:Y} (hy:y∈U) (hz:z∈U) (e:y=z)
   (a:Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
   (b:Y.presheaf.stalk z ⟶ X.presheaf.stalk x)
   (k:Spec.map a ≫ Y.fromSpecStalk y=Spec.map b ≫ Y.fromSpecStalk z):
   Y.presheaf.germ U y hy ≫ a=Y.presheaf.germ U z hz ≫ b:=by
  subst z; rw [Spec.map_injective ((cancel_mono _).mp k)]
 exact aux _ _ (base x) _ _ (by rw [Scheme.SpecMap_stalkMap_fromSpecStalk,
  Scheme.SpecMap_stalkMap_fromSpecStalk,h])
namespace Sch
lemma pt_ext_local {X:Sch R} {a:R →+* S} {x y:X.pt a}
  (h : ∀ {T} [CommRing T] [IsLocalRing T] (i:S →+* T),
   X.map (g:=i.comp a) i rfl x=X.map i rfl y):
  x=y:=by
 apply X.probe_injective
 apply scheme_ext_local
 intro p
 obtain ⟨i,e⟩ : ∃ i:S →+* (Spec (.of S)).presheaf.stalk p,spMap i=(Spec (.of S)).fromSpecStalk p:=
  ⟨_,spMap_spPreimage _⟩
 rw [← e, ← probe_map i rfl, ← probe_map i rfl,h]
end Sch
variable {K L:Type} [Field K] [Field L] [Algebra K L]
variable {a:R →+* S}
namespace Sch
variable {X Y:Sch K}
end Sch
namespace GS
section
variable {X Y:GS R}
end
variable {X Y:GS K}
end GS
namespace Sch
variable {X Y:Sch R}
section
variable [Algebra R K] [Algebra R L]
variable [IsScalarTower R K L]
end
end Sch
namespace GS
variable {X Y:GS R}
section
variable [Algebra R K] [Algebra R L]
variable [IsScalarTower R K L]
end
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace Sch
variable {X Y Z:Sch R}
section
lemma bcProj_funcProbe (X:Sch R) (a:R →+* S):
  X.bcProj a ≫ X.funcProbe =
   (X.bc a).funcProbe ≫ spMap (X.funcBc a):=by
 apply test_ext_left
 intro T _ b x
 rw [← Category.assoc,bcProj_app, ← Category.assoc,
  ← spMap_eval, ← spMap_eval, ← spMap_comp]
 exact congrArg spMap (RingHom.ext fun w => (eval_funcBc a x w).symm)
end
lemma prop_func (X:Sch R) [X.Aff] (P:MorphismProperty Scheme.{0}) [P.RespectsIso]:
  P X.scheme.hom ↔ P (spMap (algebraMap R X.Func)):=by
 rw [← X.funcProbe_over,P.cancel_left_of_respectsIso]
noncomputable local instance projection426L60p1:BsdAux.TypeOf (@Aff.scheme) := @Aff.scheme
instance (X:Sch R) [X.Aff] (a:R →+* S):(X.bc a).Aff:=
 ⟨.of_isPullback (X.isPullback_bc a)⟩
private lemma of_spec {R S T U:CommRingCat.{0}} {f:R ⟶ S} {g:R ⟶ T} {i:S ⟶ U} {j:T ⟶ U}
  (h:IsPullback (Spec.map i) (Spec.map j) (Spec.map f) (Spec.map g)):
  IsPushout f g i j:=by
 have:IsPullback i.op j.op f.op g.op:=
  IsPullback.of_map_of_faithful Scheme.Spec h
 exact this.unop.flip
lemma isPushout_funcBc (X:Sch R) [X.Aff] (a:R →+* S):
  IsPushout (CommRingCat.ofHom (algebraMap R X.Func)) (CommRingCat.ofHom a)
   (CommRingCat.ofHom (X.funcBc a))
   (CommRingCat.ofHom (algebraMap S (X.bc a).Func)):=by
 apply of_spec
 refine (X.isPullback_bc a).of_iso
  (asIso (X.bc a).funcProbe) (asIso X.funcProbe) (.refl _) (.refl _)
  (bcProj_funcProbe _ _) ?_ ?_ ?_
 · exact (Category.comp_id _).trans (X.bc a).funcProbe_over.symm
 · exact (Category.comp_id _).trans X.funcProbe_over.symm
 · exact (Category.comp_id _).trans (Category.id_comp _).symm
section Pullback
variable {W:Sch R} {p:W ⟶ X} {q:W ⟶ Y} {u:X ⟶ Z} {v:Y ⟶ Z}
variable [X.Aff] [Y.Aff] [Z.Aff]
lemma PtPullback.aff (h:PtPullback p q u v):W.Aff:=
 ⟨.of_isPullback h.scheme⟩
instance (u:X ⟶ Z) (v:Y ⟶ Z):(fiberProd u v).Aff:=
 (fiberSquare _ _).aff
end Pullback
instance:(trivial R).Aff:=
 (aff_iff_model (trivialModel R)).mpr (inferInstanceAs (IsAffine (Spec (.of R))))
instance [X.Aff] [Y.Aff]:(X.prod Y).Aff:=
 let u (X:Sch R):X ⟶ trivial R:=⟨fun _ _ => ⟨⟩,fun _ _ _ => rfl⟩
 have h:PtPullback (prodFst X Y) (prodSnd X Y) (u X) (u Y):=
  ⟨rfl,fun h k => Prod.ext h k,fun x y _ => ⟨(x,y),rfl,rfl⟩⟩
 h.aff
section Product
open scoped TensorProduct
variable (X Y) [X.Aff] [Y.Aff]
def prodGpt:(X.prod Y).pts (X.Func ⊗[R] Y.Func):=
 (X.mapPts Algebra.TensorProduct.includeLeft X.gpt,
  Y.mapPts Algebra.TensorProduct.includeRight Y.gpt)
lemma eval_prodGpt_left (x:X.Func):
  (X.prod Y).eval (prodGpt X Y) ((prodFst X Y).pullFun x)=x ⊗ₜ[R] 1:=by
 rw [eval_pullFun]
 exact (X.eval_map_apply ..).trans (by simp)
lemma eval_prodGpt_right (y:Y.Func):
  (X.prod Y).eval (prodGpt X Y) ((prodSnd X Y).pullFun y)=1 ⊗ₜ[R] y:=by
 rw [eval_pullFun]
 exact (Y.eval_map_apply ..).trans (by simp)
lemma prod_func_ext {f g:(X.prod Y).Func →+* S}
  (h : ∀ x,f ((prodFst X Y).pullFun x)=g ((prodFst X Y).pullFun x))
  (k : ∀ y,f ((prodSnd X Y).pullFun y)=g ((prodSnd X Y).pullFun y)):
  f=g:=by
 have e:g.comp (algebraMap _ _)=f.comp (algebraMap R _):=by
  ext r
  simpa using (h (algebraMap _ _ r)).symm
 obtain ⟨p,hp⟩:=eval_surj (X:=X.prod Y) (u:=f) rfl
 obtain ⟨q,hq⟩:=eval_surj e
 rw [← hp, ← hq] at h k
 have h1:p.1=q.1:=X.eval_injective (RingHom.ext fun x =>
  (eval_pullFun (prodFst X Y) p x).symm.trans ((h x).trans (eval_pullFun _ _ _)))
 have h2:p.2=q.2:=Y.eval_injective (RingHom.ext fun y =>
  (eval_pullFun (prodSnd X Y) p y).symm.trans ((k y).trans (eval_pullFun _ _ _)))
 rw [← hq]
 exact hp.symm.trans (congrArg _ (Prod.ext h1 h2))
def prodFuncEquiv:(X.prod Y).Func ≃ₐ[R] (X.Func ⊗[R] Y.Func):=
 .ofAlgHom ((X.prod Y).evalPts (prodGpt X Y))
  (Algebra.TensorProduct.productMap (prodFst X Y).pullFun (prodSnd X Y).pullFun)
  (by ext <;> simp [evalPts, -eval_pullFun,eval_prodGpt_left,eval_prodGpt_right]) (by
   apply AlgHom.coe_ringHom_injective
   apply prod_func_ext <;> simp [evalPts, -eval_pullFun,eval_prodGpt_left,eval_prodGpt_right])
@[simp] lemma prodFuncEquiv_apply (w:(X.prod Y).Func):
  prodFuncEquiv X Y w=(X.prod Y).eval (prodGpt X Y) w:=rfl
@[simp] lemma prodFuncEquiv_symm_tmul (x:X.Func) (y:Y.Func):
  (prodFuncEquiv X Y).symm (x ⊗ₜ[R] y) =
   (prodFst X Y).pullFun x*(prodSnd X Y).pullFun y:=rfl
end Product
end Sch
open scoped TensorProduct
lemma equiv_of_isPushout (B C D:Type) [CommRing B] [CommRing C] [CommRing D]
  [Algebra R B] [Algebra R C] [Algebra B D] (g:C →+* D)
  (h:IsPushout (CommRingCat.ofHom (algebraMap R B)) (CommRingCat.ofHom (algebraMap R C))
   (CommRingCat.ofHom (algebraMap B D)) (CommRingCat.ofHom g)):
  ∃ e:(B ⊗[R] C) ≃ₐ[B] D, ∀ (b:B) (c:C),e (b ⊗ₜ c)=b•g c:=by
 let:=g.toAlgebra
 let:=((algebraMap B D).comp (algebraMap R B)).toAlgebra
 have:IsScalarTower R B D := .of_algebraMap_eq' rfl
 have:IsScalarTower R C D:=
  .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
 have:Algebra.IsPushout R B C D:=
  CommRingCat.isPushout_iff_isPushout.mp h
 exact ⟨Algebra.IsPushout.equiv R B C D,fun b c => by
  rw [Algebra.IsPushout.equiv_tmul,Algebra.smul_def]
  rfl⟩
namespace Sch
section
variable (X:Sch R) [X.Aff] (S:Type) [CommRing S] [Algebra R S]
def tensorFuncBc:
  (S ⊗[R] X.Func) ≃ₐ[S] (X.bc (algebraMap R S)).Func:=
 (equiv_of_isPushout _ _ _ (X.funcBc (algebraMap R S))
  (isPushout_funcBc ..).flip).choose
@[simp] lemma tensorFuncBc_tmul (s:S) (x:X.Func):
  X.tensorFuncBc S (s ⊗ₜ x)=s•X.funcBc (algebraMap R S) x:=
 (equiv_of_isPushout _ _ _ _ (isPushout_funcBc ..).flip).choose_spec ..
end
section Coord
variable {X:Sch R}
def Univ {a:R →+* S} (x:X.pt a):Prop:=IsIso (X.ofPt x)
lemma univ_specId (a:R →+* S):Univ (specId a):=by
 unfold Univ
 have:(spec a).ofPt (specId a)=𝟙 _:=hom_ext fun _ _ => rfl
 rw [this]
 infer_instance
variable {a:R →+* S} {x:X.pt a}
lemma univ_iff:Univ x ↔
  ∀ {T} [CommRing T] (b:R →+* T),Function.Bijective
   (fun i:{i:S →+* T // i.comp a=b} => X.map i.val i.property x):=
 isIso_iff_app (X.ofPt x)
lemma Univ.aff (h:Univ x):X.Aff:=by
 unfold Univ at h
 exact Aff.of_iso (asIso (X.ofPt x)).symm
lemma univ_gpt (X:Sch R) [X.Aff]:Univ X.gpt:=by
 rw [univ_iff]
 intro T _ b
 refine ⟨?_,fun x => ⟨⟨X.eval x,eval_over x⟩,map_eval_gpt x⟩⟩
 intro i j hij
 have:=congrArg X.eval hij
 rw [eval_map,eval_map,eval_gpt] at this
 exact Subtype.ext this
lemma Univ.bijective (h:Univ x):Function.Bijective (X.eval x):=by
 have:=h.aff
 rw [univ_iff] at h
 obtain ⟨⟨i,hi⟩,e⟩:=(h _).surjective X.gpt
 change X.map i hi x=X.gpt at e
 have hi₁:i.comp (X.eval x)=RingHom.id _:=by
  rw [← eval_map i hi,e,eval_gpt]
 have hi₂:(X.eval x).comp i=RingHom.id _:=by
  let w:=ringHom_triangle hi (eval_over x)
  have:(⟨_,w⟩:{j:S →+* S // j.comp a=a})=⟨.id _,rfl⟩:=(h a).injective (by
   change X.map _ w _=X.map (.id S) _ x
   rw [← map_map _ _ hi _ (eval_over x),e,map_eval_gpt,map_id])
  exact congrArg Subtype.val this
 exact ⟨Function.LeftInverse.injective (g:=i) (fun _ => DFunLike.congr_fun hi₁ _),
  fun s => ⟨i s,DFunLike.congr_fun hi₂ _⟩⟩
def Univ.algEquiv [Algebra R S] {x:X.pts S} (h:Univ x):X.Func ≃ₐ[R] S:=
 AlgEquiv.ofBijective (X.evalPts x) h.bijective
@[simp] lemma Univ.algEquiv_apply [Algebra R S] {x:X.pts S} (h:Univ x) (f:X.Func):
  h.algEquiv f=X.eval x f:=rfl
end Coord
end Sch
namespace GS
instance (G:GS R) [G.Aff] (a:R →+* S):(G.bc a).Aff:=
 inferInstanceAs (G.space.bc a).Aff
instance:(trivial R).Aff:=inferInstanceAs (Sch.trivial R).Aff
instance (G H:GS R) [G.Aff] [H.Aff]:(G.prod H).Aff:=
 inferInstanceAs (G.space.prod H.space).Aff
instance {G H J:GS R} [G.Aff] [H.Aff] [J.Aff] (i:G ⟶ J) (j:H ⟶ J):
  (fiberProd i j).Aff:=
 Sch.PtPullback.aff (fiberSquare i j)
instance {G H:GS R} [G.Aff] [H.Aff] (f:G ⟶ H):(ker f).Aff:=
 Sch.PtPullback.aff (kerSquare f)
abbrev Univ (G:GS R) {a:R →+* S} (x:G.pt a):=G.space.Univ x
instance:(Ga R).Aff:=(Sch.aff_iff_model (Ga.model R)).mpr (inferInstanceAs
 (IsAffine (Spec (.of (Polynomial R)))))
instance:(Gm R).Aff:=(Sch.aff_iff_model (Gm.model R)).mpr (inferInstanceAs
 (IsAffine (Spec (.of (LaurentPolynomial R)))))
end GS
end BSD.Common
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
structure SetPullback {P A B C:Type*} (p:P → A) (q:P → B)
  (i:A → C) (j:B → C):Prop where
 comm : ∀ x,i (p x)=j (q x)
 ext {x y}:p x=p y → q x=q y → x=y
 lift (a b):i a=j b → ∃ x,p x=a∧q x=b
variable {R P A B C:Type} [CommRing R] [CommRing P]
 [CommRing A] [CommRing B] [CommRing C]
 {p:P →+* A} {q:P →+* B} {i:A →+* C} {j:B →+* C}
structure NilSurj (p:P →+* A):Prop where
 surj:Function.Surjective p
 nil {x}:p x=0 → IsNilpotent x
lemma NilSurj.spec (h:NilSurj p):Function.Surjective (PrimeSpectrum.comap p):=by
 rw [← Set.range_eq_univ,range_comap_of_surjective _ _ h.surj,
  PrimeSpectrum.zeroLocus_eq_univ_iff]
 intro x hx
 exact mem_nilradical.mpr (h.nil hx)
lemma SetPullback.nilSurj (sq:SetPullback p q i j) (h:NilSurj j):NilSurj p where
 surj a:=by
  obtain ⟨b,hb⟩:=h.surj (i a)
  obtain ⟨x,hx,-⟩:=sq.lift a b hb.symm
  exact ⟨x,hx⟩
 nil {x} hx:=by
  obtain ⟨n,hn⟩:=h.nil (x:=q x) (by rw [← sq.comm,hx,map_zero])
  exact ⟨n+1,sq.ext (by rw [map_pow,hx,pow_succ,mul_zero,map_zero])
   (by rw [map_pow,pow_succ,hn,zero_mul,map_zero])⟩
lemma SetPullback.ringHom_lift (sq:SetPullback p q i j)
    (f:R →+* A) (g:R →+* B) (h:i.comp f=j.comp g):
    ∃ r:R →+* P,p.comp r=f∧q.comp r=g:=by
  choose r hp hq using fun x => sq.lift (f x) (g x) (RingHom.congr_fun h x)
  exact ⟨{ toFun:=r
           map_one':=sq.ext (by simp [hp]) (by simp [hq])
           map_zero':=sq.ext (by simp [hp]) (by simp [hq])
           map_mul' _ _:=sq.ext (by simp [hp]) (by simp [hq])
           map_add' _ _:=sq.ext (by simp [hp]) (by simp [hq]) },
    RingHom.ext hp,RingHom.ext hq⟩
namespace BasicLoc
abbrev loc (s:R):R →+* Localization.Away s:=
 algebraMap _ _
lemma unit (s:R):IsUnit (loc s s):=IsLocalization.Away.algebraMap_isUnit s
lemma lift (s:R) (f:R →+* A) (hf:IsUnit (f s)) : ∃ g,RingHom.comp g (loc s)=f:=
 ⟨IsLocalization.Away.lift s hf,RingHom.ext (IsLocalization.Away.lift_eq s hf)⟩
lemma ext {s:R} {f g:Localization.Away s →+* A}
  (h:f.comp (loc s)=g.comp (loc s)):f=g:=
 IsLocalization.ringHom_ext (.powers s) h
variable {s:P} {t:A}
def map (p:P →+* A) (hp:p s=t):
  Localization.Away s →+* Localization.Away t:=
 IsLocalization.Away.lift s (g:=(loc t).comp p)
  (by rw [RingHom.comp_apply,hp]; exact unit t)
lemma map_loc (hp:p s=t) (x):map p hp (loc s x)=loc t (p x):=
 IsLocalization.Away.lift_eq s (g:=(loc t).comp p) _ _
lemma map_comp (hp:p s=t):(map p hp).comp (loc s)=(loc t).comp p:=
 RingHom.ext (map_loc hp)
open Filter
private lemma ev_surj (s:R) (x:Localization.Away s):
  ∀ᶠ n:ℕ in atTop, ∃ a,loc s s^n*x=loc s a:=by
 obtain ⟨n,a,ha⟩:=IsLocalization.Away.surj s x
 filter_upwards [eventually_ge_atTop n] with m hm
 exact ⟨s^(m-n)*a,by rw [map_mul,map_pow, ← ha,mul_comm x, ← mul_assoc,
  ← pow_add,Nat.sub_add_cancel hm]⟩
private lemma ev_zero (s:R) {a} (ha:loc s a=0):
  ∀ᶠ n:ℕ in atTop,s^n*a=0:=by
 obtain ⟨n,hn⟩:=IsLocalization.Away.exists_of_eq s (ha.trans (map_zero _).symm)
 filter_upwards [eventually_ge_atTop n] with m hm
 rw [← Nat.sub_add_cancel hm,pow_add,mul_assoc,hn,mul_zero,mul_zero]
private lemma of_zero (s:R) {x:Localization.Away s} {n:ℕ}
  (h:loc s s^n*x=0):x=0:=
 ((unit s).pow n).mul_right_eq_zero.mp h
lemma nilSurj (h:NilSurj p) (hp:p s=t):NilSurj (map p hp) where
 surj a:=by
  obtain ⟨n,b,hb⟩:=(ev_surj t a).exists
  obtain ⟨b,rfl⟩:=h.surj b
  obtain ⟨x,hx⟩:=((unit s).pow n).dvd (a:=loc s b)
  exact ⟨x,((unit t).pow n).mul_left_cancel (by
   rw [hb, ← map_loc hp,hx,map_mul,map_pow,map_loc,hp])⟩
 nil {x} hx:=by
  obtain ⟨n,b,hb⟩:=(ev_surj s x).exists
  obtain ⟨m,hm⟩:=(ev_zero t (a:=p b) (by
   rw [← map_loc hp, ← hb,map_mul,hx,mul_zero])).exists
  obtain ⟨k,hk⟩:=h.nil (x:=s^m*b) (by rw [map_mul,map_pow,hp]; exact hm)
  refine ⟨k,of_zero s (n:=(m+n)*k) ?_⟩
  rw [pow_mul, ← mul_pow,pow_add,mul_assoc,hb, ← map_pow, ← map_mul, ← map_pow,hk,
   map_zero]
private lemma ev_ext (hp:p s=t) {x} (hx:map p hp x=0)
  {n:ℕ} {b:P} (hb:loc s s^n*x=loc s b):
  ∀ᶠ m:ℕ in atTop,p (s^m*b)=p 0:=by
 filter_upwards [ev_zero t (a:=p b) (by
  rw [← map_loc hp, ← hb,map_mul,hx,mul_zero])] with m hm
 rw [map_mul,map_pow,hp,hm,map_zero]
lemma setPullback (sq:SetPullback p q i j) {u:B} {v:C}
  (hp:p s=t) (hq:q s=u) (hi:i t=v) (hj:j u=v):
  SetPullback (map p hp) (map q hq) (map i hi) (map j hj) where
 comm:=by
  suffices (map i hi).comp (map p hp)=(map j hj).comp (map q hq) from RingHom.congr_fun this
  apply ext
  ext
  simp only [RingHom.comp_apply,map_loc,sq.comm]
 ext {x y} h k:=by
  obtain ⟨n,b,hb⟩:=(ev_surj s (x-y)).exists
  obtain ⟨m,h₁,h₂⟩:=((ev_ext hp (by rw [map_sub,h,sub_self]) hb).and
   (ev_ext hq (by rw [map_sub,k,sub_self]) hb)).exists
  apply sub_eq_zero.mp (of_zero s (n:=m+n) _)
  rw [pow_add,mul_assoc,hb, ← map_pow, ← map_mul,sq.ext h₁ h₂,map_zero]
 lift x y h:=by
  obtain ⟨n,⟨a,ha⟩,b,hb⟩:=((ev_surj t x).and (ev_surj u y)).exists
  have he:loc v (i a)=loc v (j b):=by
   rw [← map_loc hi, ← map_loc hj, ← ha, ← hb]
   simp only [map_mul,map_pow,map_loc,hi,hj,h]
  obtain ⟨m,hm⟩:=IsLocalization.Away.exists_of_eq v he
  obtain ⟨z,h₁,h₂⟩:=sq.lift (t^m*a) (u^m*b)
   (by simp only [map_mul,map_pow,hi,hj]; exact hm)
  obtain ⟨w,hw⟩:=
   ((unit s).pow (m+n)).dvd (a:=loc s z)
  refine ⟨w,((unit t).pow (m+n)).mul_left_cancel ?_,((unit u).pow (m+n)).mul_left_cancel ?_⟩
  · simpa only [map_loc,h₁,map_mul,map_pow,hp,pow_add,mul_assoc,ha]
     using congrArg (map p hp) hw.symm
  · simpa only [map_loc,h₂,map_mul,map_pow,hq,pow_add,mul_assoc,hb]
     using congrArg (map q hq) hw.symm
end BasicLoc
def BasicCover {I:Type*} (s:I → R):Prop:=
 ∀ x:PrimeSpectrum R, ∃ i,s i∉x.asIdeal
lemma BasicCover.map {I:Type*} {s:I → P} (h:BasicCover s) (p:P →+* A):
  BasicCover fun i => p (s i):=
 fun x => h (PrimeSpectrum.comap p x)
open BasicLoc
namespace Sch
variable {X:Sch R} {f:R →+* P} {a:R →+* A} {b:R →+* B} {c:R →+* C}
lemma probe_specMap (hp:p.comp f=a):
  (spec a).probe (specId a) ≫ (specMap p hp).scheme.left =
   spMap p ≫ (spec f).probe (specId f):=
 (probe_ofPt _).trans (probe_map p hp (specId f))
lemma prop_specMap (Q:MorphismProperty Scheme.{0}) [Q.RespectsIso] (hp:p.comp f=a):
  Q (specMap p hp).scheme.left ↔ Q (spMap p):=by
 rw [← Q.cancel_left_of_respectsIso ((spec a).probe (specId a)),probe_specMap,
  Q.cancel_right_of_respectsIso]
variable {I:Type*} {s:I → P}
lemma isCover_loc (f:R →+* P) (h:BasicCover s):
  IsCover (fun i => specMap (a:=f) (loc (s i)) rfl) where
 openImmersion i:=(prop_specMap (@IsOpenImmersion) _).mpr
  (IsOpenImmersion.of_isLocalization (s i))
 covers x:=by
  obtain ⟨x,rfl⟩:=((spec f).probe (specId f)).surjective x
  obtain ⟨i,hi⟩:=h x
  obtain ⟨x,rfl⟩:x∈Set.range (spMap (loc (s i))):=by
   exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (s i)) (s i)).ge hi
  refine ⟨i,(spec _).probe (specId _) x, ?_⟩
  rw [← Scheme.Hom.comp_apply,probe_specMap]
  rfl
abbrev atLoc (X:Sch R) (s:P) (x:X.pt f):X.pt ((loc s).comp f):=
 X.map (loc s) rfl x
lemma ext_loc (h:BasicCover s) {x y:X.pt f}
  (he : ∀ i,X.atLoc (s i) x=X.atLoc (s i) y):x=y:=
 (ofPtEquiv _ _).injective <| (isCover_loc f h).hom_ext fun i =>
  (specMap_ofPt _ _ _ _).trans <| (congrArg X.ofPt (he i)).trans (specMap_ofPt _ _ _ _).symm
lemma glue_loc_of_pair (h:BasicCover s)
  (x : ∀ i,X.pt ((loc (s i)).comp f))
  (he : ∀ (i j) {T:Type} [CommRing T] {t:R →+* T}
   (α:Localization.Away (s i) →+* T) (β:Localization.Away (s j) →+* T)
   (hα:α.comp ((loc (s i)).comp f)=t)
   (hβ:β.comp ((loc (s j)).comp f)=t),
   α.comp (loc (s i))=β.comp (loc (s j)) →
   X.map α hα (x i)=X.map β hβ (x j)):
  ∃ y:X.pt f, ∀ i,X.atLoc (s i) y=x i:=by
 obtain ⟨g,hg⟩:=(isCover_loc f h).exists_glue (fun i => X.ofPt (x i)) (by
  intro i j _ _ _ α β e
  exact he i j _ _ α.property β.property (congrArg Subtype.val e))
 obtain ⟨y,rfl⟩:=(ofPtEquiv _ _).surjective g
 exact ⟨y,fun i => (ofPtEquiv _ _).injective
  ((specMap_ofPt _ _ _ _).symm.trans (hg i))⟩
end Sch
namespace BasicLoc
variable {s t:P}
lemma exists_res (h:s∣t):
  ∃ g,RingHom.comp g (loc s)=loc t:=
 lift _ _ (isUnit_of_dvd_unit (map_dvd _ h) (unit t))
def res (h:s∣t):Localization.Away s →+* Localization.Away t:=
 (exists_res h).choose
lemma res_comp (h:s∣t):(res h).comp (loc s)=loc t:=
 (exists_res h).choose_spec
lemma res_comp_assoc (h:s∣t) (f:R →+* P):
  (res h).comp ((loc s).comp f)=(loc t).comp f:=
 congrArg (RingHom.comp · f) (res_comp h)
end BasicLoc
namespace Sch
variable {X:Sch R} {f:R →+* P} {a:R →+* A} {b:R →+* B} {c:R →+* C}
lemma glue_loc {I:Type*} {s:I → P} (h:BasicCover s)
  (x : ∀ i,X.pt ((loc (s i)).comp f))
  (he : ∀ i j,
   X.map _ (res_comp_assoc (dvd_mul_right (s i) (s j)) f) (x i) =
   X.map _ (res_comp_assoc (dvd_mul_left _ _) f) (x j)):
  ∃ y:X.pt f, ∀ i,X.atLoc (s i) y=x i:=by
 apply glue_loc_of_pair h
 intro i j T _ t α β hα hβ e
 obtain ⟨γ,hγ⟩:=BasicLoc.lift (s i*s j) (α.comp (loc _)) (by
  rw [map_mul]
  refine ((unit _).map α).mul ?_
  rw [e]
  exact (unit _).map β)
 have w:γ.comp ((loc _).comp f)=t:=by
  rw [← RingHom.comp_assoc,hγ]; exact hα
 have k:=congrArg (X.map γ w) (he i j)
 rw [X.map_map,X.map_map] at k
 refine (X.map_congr ?_ _).trans (k.trans (X.map_congr ?_ _))
 · apply BasicLoc.ext
   rw [RingHom.comp_assoc,res_comp,hγ]
 · apply BasicLoc.ext
   rw [RingHom.comp_assoc,res_comp,hγ,e]
variable {s t:P} {u v:A}
lemma mapBase_loc (e:p s=u) (hp:p.comp f=a):
  (BasicLoc.map p e).comp ((loc s).comp f)=(loc u).comp a:=by
 rw [← RingHom.comp_assoc,BasicLoc.map_comp,RingHom.comp_assoc,hp]
lemma map_atLoc (e:p s=u) (hp:p.comp f=a) (x:X.pt f):
  X.map _ (mapBase_loc e hp) (X.atLoc s x)=X.atLoc u (X.map p hp x):=by
 rw [atLoc,atLoc,map_map,map_map]
 exact X.map_congr (BasicLoc.map_comp e) _
lemma res_atLoc (h:s∣t) (x:X.pt f):
  X.map _ (res_comp_assoc h f) (X.atLoc s x)=X.atLoc t x:=
 X.map_map_eq (res_comp h) _
lemma map_res_loc (e:p s=u) (e':p t=v)
  (h:s∣t) (h':u∣v) (hp:p.comp f=a)
  (x:X.pt ((loc s).comp f)):
  X.map _ (mapBase_loc e' hp) (X.map _ (res_comp_assoc h f) x) =
   X.map _ (res_comp_assoc h' a) (X.map _ (mapBase_loc e hp) x):=by
 rw [map_map,map_map]
 apply X.map_congr
 apply BasicLoc.ext
 rw [RingHom.comp_assoc,res_comp,BasicLoc.map_comp,RingHom.comp_assoc,
  BasicLoc.map_comp, ← RingHom.comp_assoc,res_comp]
lemma AffChart.contains_of_nilSurj (d:X.AffChart)
  (h:NilSurj p) (hp:p.comp f=a) (x:X.pt f)
  (hx:d.contains (X.map p hp x)):d.contains x:=by
 rw [contains,probe_map] at hx
 rintro _ ⟨y,rfl⟩
 obtain ⟨y,rfl⟩:=h.spec y
 exact hx ⟨y,rfl⟩
lemma AffChart.exists_contains_atLoc (d:X.AffChart)
  (x:X.pt f) (m:PrimeSpectrum P) (hm:X.probe x m∈d.opens):
  ∃ s,s∉m.asIdeal∧d.contains (X.atLoc s x):=by
 obtain ⟨-,⟨s,rfl⟩,h₁,h₂⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
  (show m∈_ from hm) (d.opens.isOpen.preimage (X.probe x).continuous)
 refine ⟨s,h₁,?_⟩
 rw [contains,atLoc,probe_map]
 rintro _ ⟨y,rfl⟩
 exact h₂ ((PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).le ⟨y,rfl⟩)
variable (sq:SetPullback p q i j) (h:NilSurj j)
  (hp:p.comp f=a) (hq:q.comp f=b) (hi:i.comp a=c) (hj:j.comp b=c)
include sq h
private lemma setPullback_ext {x y:X.pt f}
  (h₁:X.map p hp x=X.map p hp y) (h₂:X.map q hq x=X.map q hq y):x=y:=by
 apply X.probe_injective
 let S:=Bool.rec (motive:=fun _ => CommRingCat) (.of A) (.of B)
 let k : ∀ t,CommRingCat.of P ⟶ S t:=Bool.rec (CommRingCat.ofHom p) (CommRingCat.ofHom q)
 apply Arch.eq_of_joint S k
 · exact fun _ _ he => sq.ext (he false) (he true)
 · exact fun x => ⟨false,(sq.nilSurj h).spec x⟩
 rintro (_ | _)
 · exact (probe_map p hp x).symm.trans ((congrArg _ h₁).trans (probe_map p hp y))
 · exact (probe_map q hq x).symm.trans ((congrArg _ h₂).trans (probe_map q hq y))
private lemma setPullback_chart (d:X.AffChart)
  (x:X.pt a) (y:X.pt b)
  (e:X.map i hi x=X.map j hj y)
  (hx:d.contains x):
  ∃ z:X.pt f,X.map p hp z=x∧X.map q hq z=y:=by
 have hy:=d.contains_of_nilSurj h hj y (e ▸ d.contains_map hx i hi)
 obtain ⟨f₁,h₁,rfl⟩:=d.exists_lift hx
 obtain ⟨f₂,h₂,rfl⟩:=d.exists_lift hy
 rw [map_map,map_map] at e
 obtain ⟨g,hg₁,hg₂⟩:=sq.ringHom_lift _ _ (d.map_inj e)
 have hg:g.comp d.a=f:=RingHom.ext fun z =>
  sq.ext
   (RingHom.congr_fun (show (p.comp g).comp d.a=p.comp f by rw [hg₁,hp,h₁]) z)
   (RingHom.congr_fun (show (q.comp g).comp d.a=q.comp f by rw [hg₂,hq,h₂]) z)
 exact ⟨X.map g hg d.pt,X.map_map_eq hg₁ _,X.map_map_eq hg₂ _⟩
lemma setPullback:
  SetPullback (X.map p hp) (X.map q hq) (X.map i hi) (X.map j hj) where
 comm x:=by rw [map_map,map_map]; exact X.map_congr (RingHom.ext sq.comm) _
 ext:=setPullback_ext sq h hp hq
 lift x y e:=by
  have locsq (s:P):=BasicLoc.setPullback sq (s:=s) rfl rfl (sq.comm s) rfl
  have key (m:PrimeSpectrum P):
    ∃ (s:P) (_:s∉m.asIdeal) (z:X.pt ((loc s).comp f)),
     X.map _ (mapBase_loc rfl hp) z=X.atLoc (p s) x ∧
     X.map _ (mapBase_loc rfl hq) z=X.atLoc (q s) y:=by
   obtain ⟨m,rfl⟩:=(sq.nilSurj h).spec m
   obtain ⟨d,hd⟩:=X.exists_affChart (X.probe x m)
   obtain ⟨t,hs,hx⟩:=d.exists_contains_atLoc x m hd
   obtain ⟨s,rfl⟩:=(sq.nilSurj h).surj t
   exact ⟨s,hs,setPullback_chart (locsq s) (BasicLoc.nilSurj h _)
    (mapBase_loc rfl hp) (mapBase_loc rfl hq)
    (mapBase_loc (sq.comm s) hi) (mapBase_loc rfl hj)
    d _ _ (by rw [map_atLoc _ hi,map_atLoc _ hj,e]) hx⟩
  choose s hs z hz using key
  have cov:BasicCover s:=fun m => ⟨m,hs m⟩
  obtain ⟨z',hz'⟩:=glue_loc cov z (by
   intro m n
   apply setPullback_ext (locsq _) (BasicLoc.nilSurj h _)
    (mapBase_loc rfl hp) (mapBase_loc rfl hq)
   · rw [map_res_loc rfl _ _ (map_dvd p (dvd_mul_right _ _)) hp,
      map_res_loc rfl _ _ (map_dvd p (dvd_mul_left _ _)) hp,
      (hz m).1,(hz n).1,res_atLoc,res_atLoc]
   · rw [map_res_loc rfl _ _ (map_dvd q (dvd_mul_right _ _)) hq,
      map_res_loc rfl _ _ (map_dvd q (dvd_mul_left _ _)) hq,
      (hz m).2,(hz n).2,res_atLoc,res_atLoc])
  refine ⟨z',ext_loc (cov.map p) (fun m => ?_),ext_loc (cov.map q) (fun m => ?_)⟩
  · rw [← map_atLoc rfl,hz',(hz m).1]
  · rw [← map_atLoc rfl,hz',(hz m).2]
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R A B C:Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
 {f:R →+* A} {g:R →+* B} {k:R →+* C}
 {M:Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
 {N:Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
 {P:Type} [AddCommGroup P] [Module A P] [Module Aᵐᵒᵖ P] [IsCentralScalar A P]
 {Q:Type} [AddCommGroup Q] [Module B Q] [Module Bᵐᵒᵖ Q] [IsCentralScalar B Q]
 {T:Type} [AddCommGroup T] [Module C T] [Module Cᵐᵒᵖ T] [IsCentralScalar C T]
namespace SplitSq
abbrev proj (A M:Type) [CommRing A] [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  TrivSqZeroExt A M →+* A:=
 (TrivSqZeroExt.fstHom A A M).toRingHom
lemma sq_proj {x y:TrivSqZeroExt A M}
  (hx:proj A M x=0) (hy:proj A M y=0):x*y=0:=by
 change x.fst=0 at hx
 change y.fst=0 at hy
 ext <;> simp [hx,hy]
variable (A M) in
lemma nilSurj_proj:NilSurj (proj A M) where
 surj x:=⟨⟨x,0⟩,rfl⟩
 nil hx:=⟨2,(pow_two _).trans (sq_proj hx hx)⟩
abbrev incl (A M:Type) [CommRing A] [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  A →+* TrivSqZeroExt A M:=
 algebraMap _ _
def map {i:A →+* B} (L:M →ₛₗ[i] Q):
  TrivSqZeroExt A M →+* TrivSqZeroExt B Q where
 toFun x:=⟨i x.fst,L x.snd⟩
 map_one':=by ext <;> simp
 map_zero':=by ext <;> simp
 map_add' x y:=TrivSqZeroExt.ext (map_add i x.fst y.fst) (map_add L x.snd y.snd)
 map_mul' x y:=by
  refine TrivSqZeroExt.ext (map_mul i x.fst y.fst) ?_
  change L (x.fst•y.snd+MulOpposite.op y.fst•x.snd) =
   i x.fst•L y.snd+MulOpposite.op (i y.fst)•L x.snd
  simp [op_smul_eq_smul]
variable {i:A →+* B}
@[simp] lemma fst_map (L:M →ₛₗ[i] Q) (x):(map L x).fst=i x.fst:=rfl
@[simp] lemma snd_map (L:M →ₛₗ[i] Q) (x):(map L x).snd=L x.snd:=rfl
lemma map_comp_incl (L:M →ₛₗ[i] Q):
  (map L).comp (incl A M)=(incl B Q).comp i:=by
 exact RingHom.ext fun _ => TrivSqZeroExt.ext rfl (map_zero L)
lemma map_comp (h:i.comp f=g) (L:M →ₛₗ[i] Q):
  (map L).comp ((incl A M).comp f)=(incl B Q).comp g:=by
 rw [← RingHom.comp_assoc,map_comp_incl,RingHom.comp_assoc,h]
variable (A M N) in
lemma setPullback:
  SetPullback (map (LinearMap.fst A M N)) (map (LinearMap.snd A M N))
   (proj A M) (proj A N) where
 comm _:=rfl
 ext h k:=by
  have h₁:=congrArg TrivSqZeroExt.fst h
  have h₂:=congrArg TrivSqZeroExt.snd h
  have h₃:=congrArg TrivSqZeroExt.snd k
  exact TrivSqZeroExt.ext h₁ (Prod.ext h₂ h₃)
 lift a b h:=⟨⟨a.fst,(a.snd,b.snd)⟩,rfl,TrivSqZeroExt.ext h rfl⟩
end SplitSq
open SplitSq (proj incl)
namespace Sch
variable {X Y Z:Sch R}
def Split (X:Sch R) (x:X.pt f) (M:Type) [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:Type:=
 {v:X.pt ((incl A M).comp f) // X.map (g:=f) (proj A M) rfl v=x}
abbrev Tangent (X:Sch R) (x:X.pt f):=
 X.Split x A
variable {x:X.pt f} {y:X.pt g} {z:X.pt k}
namespace Split
abbrev val (v:X.Split x M):X.pt ((incl A M).comp f):=Subtype.val v
lemma ext {u v:X.Split x M} (h:u.val=v.val):u=v:=Subtype.ext h
lemma reduce (v:X.Split x M):X.map (g:=f) (proj A M) rfl v.val=x:=
 v.property
instance:Zero (X.Split x M):=
 ⟨⟨X.map (incl A M) rfl x,by erw [map_map]; exact X.map_id _⟩⟩
lemma zero_val:(0:X.Split x M).val=X.map (incl A M) rfl x:=rfl
def map (i:A →+* B) (hi:i.comp f=g) (h:X.map i hi x=y) (L:M →ₛₗ[i] Q)
  (v:X.Split x M):X.Split y Q:=
 ⟨X.map _ (SplitSq.map_comp hi L) v.val,by
  have e:=(congrArg (X.map i hi) v.reduce).trans h
  erw [map_map] at e ⊢
  exact e⟩
variable (i:A →+* B) (hi:i.comp f=g) (h:X.map i hi x=y)
lemma map_val (L:M →ₛₗ[i] Q) (v:X.Split x M):
  (map i hi h L v).val=X.map _ (SplitSq.map_comp hi L) v.val:=rfl
lemma map_map_eq {i:A →+* B} {j:B →+* C} {r:A →+* C}
  {hi:i.comp f=g} {hj:j.comp g=k} {hr:r.comp f=k}
  {ei:X.map i hi x=y} {ej:X.map j hj y=z} {er:X.map r hr x=z}
  {L:M →ₛₗ[i] Q} {L':Q →ₛₗ[j] T} {L'':M →ₛₗ[r] T}
  (he:j.comp i=r) (hL : ∀ m,L' (L m)=L'' m) (v:X.Split x M):
  map j hj ej L' (map i hi ei L v)=map r hr er L'' v:=by
 apply Split.ext
 rw [map_val,map_val,map_val,X.map_map]
 apply X.map_congr
 ext
 · exact RingHom.congr_fun he _
 · exact hL _
@[simp]
lemma map_zero_coeff (v:X.Split x M):
  map i hi h (0:M →ₛₗ[i] Q) v=0:=by
 apply Split.ext
 rw [map_val,zero_val]
 have e:=(congrArg (X.map i hi) v.reduce).trans h
 erw [← e,X.map_map,X.map_map]
 apply X.map_congr
 ext <;> rfl
def post (L:M →ₗ[A] N) (v:X.Split x M):X.Split x N:=
 map (.id A) rfl (X.map_id _) L v
lemma post_val (L:M →ₗ[A] N) (v:X.Split x M):
  (post L v).val=X.map _ (SplitSq.map_comp (g:=f) (f:=f) rfl L) v.val:=rfl
@[simp]
lemma post_zero_coeff (v:X.Split x M):post (0:M →ₗ[A] N) v=0:=
 map_zero_coeff _ _ _ _
@[simp]
lemma post_id (v:X.Split x M):post LinearMap.id v=v:=
 ext (X.map_id v.val)
lemma post_post (L':N →ₗ[A] P) (L:M →ₗ[A] N) (v:X.Split x M):
  post L' (post L v)=post (L'.comp L) v:=
 map_map_eq rfl (fun _ => rfl) _
lemma exists_pair (u:X.Split x M) (v:X.Split x N):
  ∃ w:X.Split x (M×N),post (LinearMap.fst A M N) w=u ∧
   post (LinearMap.snd A M N) w=v:=by
 have sq:=Sch.setPullback (X:=X) (SplitSq.setPullback A M N) (SplitSq.nilSurj_proj A N)
  (c:=f) (SplitSq.map_comp (f:=f) (g:=f) rfl _) (SplitSq.map_comp (g:=f) rfl _) rfl rfl
 obtain ⟨w,h₁,h₂⟩:=sq.lift u.val v.val (u.reduce.trans v.reduce.symm)
 refine ⟨⟨w,?_⟩,ext h₁,ext h₂⟩
 have e:=u.reduce
 erw [← h₁,X.map_map] at e
 exact e
lemma pair_ext {u v:X.Split x (M×N)}
  (h₁:post (LinearMap.fst A M N) u=post (LinearMap.fst A M N) v)
  (h₂:post (LinearMap.snd A M N) u=post (LinearMap.snd A M N) v):
  u=v:=by
 have sq:=Sch.setPullback (X:=X) (SplitSq.setPullback A M N) (SplitSq.nilSurj_proj A N)
  (c:=f) (SplitSq.map_comp (f:=f) (g:=f) rfl _) (SplitSq.map_comp (g:=f) rfl _) rfl rfl
 have k₁:=congrArg val h₁
 have k₂:=congrArg val h₂
 exact ext (sq.ext k₁ k₂)
instance:Add (X.Split x M):=
 ⟨fun u v => post (LinearMap.fst A M M+LinearMap.snd A M M) (exists_pair u v).choose⟩
lemma post_sum (w:X.Split x (M×M)):
  post (LinearMap.fst A M M+LinearMap.snd A M M) w =
   post (LinearMap.fst A M M) w+post (LinearMap.snd A M M) w:=
 congrArg _ ((exists_pair (post (LinearMap.fst A M M) w)
  (post (LinearMap.snd A M M) w)).choose_spec.elim fun h₁ h₂ => pair_ext h₁.symm h₂.symm)
lemma post_map {Q':Type} [AddCommGroup Q'] [Module B Q'] [Module Bᵐᵒᵖ Q']
  [IsCentralScalar B Q'] (L':Q →ₗ[B] Q') (L:M →ₛₗ[i] Q) (v:X.Split x M):
  post L' (map i hi h L v)=map i hi h (L'.comp L) v:=
 map_map_eq rfl (fun _ => rfl) _
lemma map_post (L':N →ₛₗ[i] Q) (L:M →ₗ[A] N) (v:X.Split x M):
  map i hi h L' (post L v)=map i hi h (L'.comp L) v:=
 map_map_eq rfl (fun _ => rfl) _
lemma map_add_coeff (L L':M →ₛₗ[i] Q) (v:X.Split x M):
  map i hi h (L+L') v=map i hi h L v+map i hi h L' v:=by
 let K:M →ₛₗ[i] Q×Q:=
  { toFun:=fun a => (L a,L' a)
    map_add':=by intros; simp
    map_smul':=by intros; simp }
 have e:=post_sum (map i hi h K v)
 rw [post_map,post_map,post_map] at e
 exact e
lemma post_add_coeff (L L':M →ₗ[A] N) (v:X.Split x M):
  post (L+L') v=post L v+post L' v:=
 map_add_coeff _ _ _ _ _ _
@[simp]
lemma map_add_vec (L:M →ₛₗ[i] Q) (u v:X.Split x M):
  map i hi h L (u+v)=map i hi h L u+map i hi h L v:=by
 obtain ⟨w,rfl,rfl⟩:=exists_pair u v
 rw [← post_add_coeff,map_post,LinearMap.comp_add,map_add_coeff,map_post,map_post]
@[simp]
lemma post_add (L:M →ₗ[A] N) (u v:X.Split x M):
  post L (u+v)=post L u+post L v:=
 map_add_vec _ _ _ _ _ _
def scale (a:A) (v:X.Split x M):X.Split x M:=
 post (a•LinearMap.id) v
lemma scale_one (v:X.Split x M):scale 1 v=v:=by
 rw [scale,one_smul,post_id]
lemma scale_zero (v:X.Split x M):scale 0 v=0:=by
 rw [scale,zero_smul,post_zero_coeff]
lemma scale_add (a b:A) (v:X.Split x M):
  scale (a+b) v=scale a v+scale b v:=by
 rw [scale,add_smul,post_add_coeff]; rfl
lemma scale_mul (a b:A) (v:X.Split x M):
  scale (a*b) v=scale a (scale b v):=by
 rw [scale,scale,scale,post_post]
 congr 1
 ext
 simp [mul_smul]
instance:AddCommGroup (X.Split x M) :=
 { nsmul n:=scale n
 , nsmul_zero v:=by change scale _ _=_; rw [Nat.cast_zero,scale_zero]
 , nsmul_succ n v:=by
    change scale (n.succ:A) v=scale _ _+v; rw [Nat.cast_succ,scale_add,scale_one]
 , neg:=scale (-1)
 , zsmul n:=scale n
 , zsmul_zero' v:=by change scale _ _=_; rw [Int.cast_zero,scale_zero]
 , zsmul_succ' n v:=by
    change scale _ _=scale _ _+v
    rw [Int.cast_natCast,Nat.cast_succ,scale_add,scale_one,Int.cast_natCast]
 , zsmul_neg' n v:=by
    change scale _ _=scale (-1) (scale _ _)
    rw [← scale_mul,show Int.negSucc n = -(n.succ:ℤ) from rfl,Int.cast_neg,neg_one_mul]
 , neg_add_cancel v:=by
    simpa only [scale_one,neg_add_cancel,scale_zero] using (scale_add (-1) 1 v).symm
 , zero_add v:=by simpa only [scale_zero,scale_one,zero_add] using (scale_add 0 1 v).symm
 , add_zero v:=by simpa only [scale_zero,scale_one,add_zero] using (scale_add 1 0 v).symm
 , add_comm u v:=by
    obtain ⟨w,rfl,rfl⟩:=exists_pair u v
    rw [← post_add_coeff, ← post_add_coeff,add_comm]
 , add_assoc u v w:=by
    obtain ⟨a,rfl,rfl⟩:=exists_pair u v
    obtain ⟨b,rfl,rfl⟩:=exists_pair a w
    rw [post_post,post_post, ← post_add_coeff, ← post_add_coeff,
     ← post_add_coeff, ← post_add_coeff,add_assoc] }
@[simp] lemma map_zero_vec (L:M →ₛₗ[i] Q):map i hi h L 0=0:=
 (add_left_cancel ((map_add_vec i hi h L 0 0).symm.trans (by rw [add_zero,add_zero])))
@[simp] lemma post_zero (L:M →ₗ[A] N):post (x:=x) L 0=0:=
 map_zero_vec _ _ _ _
section
variable {D E:Type*} [CommSemiring D] [CommSemiring E] [Algebra D A] [Algebra E A]
instance:SMul D (X.Split x M):=⟨fun a => scale (algebraMap D A a)⟩
lemma smul_eq_scale (a:D) (v:X.Split x M):
  a•v=scale (algebraMap D A a) v:=rfl
instance:Module D (X.Split x M) :=
 { one_smul v:=by rw [smul_eq_scale,map_one,scale_one]
 , zero_smul v:=by rw [smul_eq_scale,map_zero,scale_zero]
 , mul_smul a b v:=by simp only [smul_eq_scale,map_mul,scale_mul]
 , add_smul a b v:=by simp only [smul_eq_scale,map_add,scale_add]
 , smul_zero _:=post_zero _
 , smul_add _ _ _:=post_add _ _ _ }
instance [SMul D E] [IsScalarTower D E A]:IsScalarTower D E (X.Split x M) where
 smul_assoc a b v:=by
  have h:=smul_assoc a b (1:A)
  rw [Algebra.smul_def,Algebra.smul_def a,Algebra.smul_def b,mul_one,mul_one] at h
  simp only [smul_eq_scale,h,scale_mul]
instance:SMulCommClass D E (X.Split x M) where
 smul_comm a b v:=by simp only [smul_eq_scale, ← scale_mul,mul_comm]
end
lemma smul_eq_post (a:A) (v:X.Split x M):
  a•v=post (a•LinearMap.id) v:=rfl
@[simp]
lemma map_smul_vec (L:M →ₛₗ[i] Q) (a:A) (v:X.Split x M):
  map i hi h L (a•v)=i a•map i hi h L v:=by
 rw [smul_eq_post,smul_eq_post,map_post,post_map]
 congr 1
 ext
 simp
@[simp]
lemma post_smul (L:M →ₗ[A] N) (a:A) (v:X.Split x M):
  post L (a•v)=a•post L v:=
 map_smul_vec _ _ _ _ _ _
lemma post_smul_coeff (a:A) (L:M →ₗ[A] N) (v:X.Split x M):
  post (a•L) v=a•post L v:=by
 rw [smul_eq_post,post_post]
 rfl
def mapLinear (L:M →ₛₗ[i] Q):
  X.Split x M →ₛₗ[i] X.Split y Q where
 toFun:=map i hi h L
 map_add':=map_add_vec _ _ _ _
 map_smul':=map_smul_vec _ _ _ _
@[simp]
lemma mapLinear_apply (L:M →ₛₗ[i] Q) (v):
  mapLinear i hi h L v=map i hi h L v:=rfl
def postLinear (X:Sch R) (x:X.pt f):
  (M →ₗ[A] N) →ₗ[A] (X.Split x M →ₗ[A] X.Split x N) where
 toFun:=mapLinear _ _ (X.map_id _)
 map_add' _ _:=LinearMap.ext (post_add_coeff _ _)
 map_smul' _ _:=LinearMap.ext (post_smul_coeff _ _)
@[simp]
lemma postLinear_apply (L:M →ₗ[A] N) (v:X.Split x M):
  postLinear X x L v=post L v:=rfl
lemma bijective_map (L:M →ₛₗ[i] Q) (hL:Function.Bijective L):
  Function.Bijective (map i hi h L):=by
 have sq₀:SetPullback (proj A M) (SplitSq.map L) i (proj B Q):=by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro _ _ h₁ h₂
    have e:=congrArg TrivSqZeroExt.snd h₂
    exact TrivSqZeroExt.ext h₁ (hL.1 e)
  · intro a b e
    obtain ⟨m,hm⟩:=hL.2 b.snd
    exact ⟨⟨a,m⟩,rfl,TrivSqZeroExt.ext e hm⟩
 have sq:=Sch.setPullback (X:=X) sq₀ (SplitSq.nilSurj_proj B Q)
  (a:=f) rfl (SplitSq.map_comp hi L) hi rfl
 constructor
 · intro v w e
   have k:=congrArg val e
   exact ext (sq.ext (v.reduce.trans w.reduce.symm) k)
 · intro v
   obtain ⟨w,h₁,h₂⟩:=sq.lift x v.val (h.trans v.reduce.symm)
   exact ⟨⟨w,h₁⟩,ext h₂⟩
end Split
def tangentMap (X:Sch R) {x:X.pt f} {y:X.pt g}
  (i:A →+* B) (hi:i.comp f=g) (h:X.map i hi x=y):
  X.Tangent x →ₛₗ[i] X.Tangent y:=
 Split.mapLinear i hi h i.toSemilinearMap
namespace NatHom
variable (u:X ⟶ Y) {x':Y.pt f} (hx:u.app f x=x')
  {y':Y.pt g} (hy:u.app g y=y')
def splitFn (v:X.Split x M):Y.Split x' M:=
 ⟨u.app _ v.val,by erw [← u.naturality,v.reduce,hx]⟩
lemma splitFn_post (L:M →ₗ[A] N) (v:X.Split x M):
  u.splitFn hx (Split.post L v)=Split.post L (u.splitFn hx v):=
 Split.ext (u.naturality _ (SplitSq.map_comp (f:=f) (g:=f) rfl L) _)
def splitTo (hx:u.app f x=x') (M:Type) [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  X.Split x M →ₗ[A] Y.Split x' M where
 toFun:=u.splitFn hx
 map_add' v w:=by
  obtain ⟨a,rfl,rfl⟩:=Split.exists_pair v w
  rw [← Split.post_add_coeff,splitFn_post,splitFn_post,splitFn_post,Split.post_add_coeff]
 map_smul' a v:=u.splitFn_post hx _ _
abbrev split (x:X.pt f) (M:Type) [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  X.Split x M →ₗ[A] Y.Split (u.app _ x) M:=
 u.splitTo rfl M
abbrev tangentTo (hx:u.app f x=x'):X.Tangent x →ₗ[A] Y.Tangent x':=
 u.splitTo hx A
abbrev tangent (x:X.pt f):X.Tangent x →ₗ[A] Y.Tangent (u.app _ x):=
 u.split x A
lemma splitTo_post (L:M →ₗ[A] N) (v:X.Split x M):
  u.splitTo hx N (Split.post L v)=Split.post L (u.splitTo hx M v):=
 u.splitFn_post hx L v
lemma splitTo_map (i:A →+* B) (hi:i.comp f=g)
  (h:X.map i hi x=y) (h':Y.map i hi x'=y') (L:M →ₛₗ[i] Q)
  (v:X.Split x M):
  u.splitTo hy Q (Split.map i hi h L v) =
   Split.map i hi h' L (u.splitTo hx M v):=
 Split.ext (u.naturality _ (SplitSq.map_comp hi L) _)
end NatHom
section
variable {a:R →+* B} {b:B →+* A}
end
end Sch
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Score
open SharedCat MeasureTheory Set Filter Topology
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 {f g:Score L}
namespace Stair
variable (f g)
def corner (a:ℝ×ℝ):=f.level a.1⊓g.level a.2
def cut (e:Finset (ℝ×ℝ)):=e.sup (corner f g)
def zone (e:Finset (ℝ×ℝ)) := ⋃ a∈e,Ici a
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma corner_anti:Antitone (corner f g):=
 fun _ _ h => inf_le_inf (f.antitone h.1) (g.antitone h.2)
lemma corner_measure (a):(f.pair g).real (Ici a)=size (corner f g a):=
 LawBase.pair_rect f g a.1 a.2
lemma measurable_zone (e):MeasurableSet (zone e):=
 MeasurableSet.biUnion (Finset.countable_toSet e) (fun _ _ => measurableSet_Ici)
lemma corner_cut (a) (e) (h : ∀ c∈e,c.1≤a.1):
  (f.pair g).real (Ici a∩zone e)=size (corner f g a⊓cut f g e):=by
 rcases e.eq_empty_or_nonempty with rfl|he
 · simp [zone,cut]
 obtain ⟨b,hb,hmin⟩:=Finset.exists_min_image e Prod.snd he
 have hI:Ici a∩zone e=Ici (a⊔b):=by
  ext x
  rw [mem_inter_iff,mem_Ici,zone,mem_iUnion₂,mem_Ici,sup_le_iff]
  constructor
  · rintro ⟨ha,c,hc,hx⟩
    exact ⟨ha,(h b hb).trans ha.1,(hmin c hc).trans hx.2⟩
  · exact fun ⟨ha,hx⟩ => ⟨ha,b,hb,hx⟩
 have hlow:cut f g e≤g.level b.2:=
  Finset.sup_le fun c hc => le_trans inf_le_right (g.antitone (hmin c hc))
 rw [hI,corner_measure]
 congr 1
 apply le_antisymm
 · exact le_inf (corner_anti f g le_sup_left) ((corner_anti f g le_sup_right).trans
    (Finset.le_sup hb))
 · change _≤f.level (a.1⊔b.1)⊓g.level (a.2⊔b.2)
   rw [sup_eq_left.mpr (h b hb)]
   refine le_inf (le_trans inf_le_left inf_le_left) ?_
   rcases le_total b.2 a.2 with hab|hab
   · rw [sup_eq_left.mpr hab]
     exact le_trans inf_le_left inf_le_right
   · rw [sup_eq_right.mpr hab]
     exact le_trans inf_le_right hlow
lemma measure (e):(f.pair g).real (zone e)=size (cut f g e):=by
 induction e using Finset.induction_on_max_value (Prod.fst:ℝ×ℝ → ℝ) with
 | empty => simp [zone,cut]
 | insert a e _ h ih =>
   have hμ:=measureReal_union_add_inter (μ:=f.pair g) (s:=Ici a) (measurable_zone e)
   rw [corner_cut f g _ _ h,corner_measure,ih] at hμ
   rw [show zone (insert a e)=Ici a∪zone e by simp [zone],cut,Finset.sup_insert]
   change _=size (corner f g a⊔cut f g e)
   linarith [size_inf_add_size_sup (corner f g a) (cut f g e)]
lemma zone_union (e d):zone (e∪d)=zone e∪zone d:=by
 ext; simp [zone,or_and_right,exists_or]
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma cut_union (e d):cut f g (e∪d)=cut f g e⊔cut f g d:=Finset.sup_union
lemma inter_measure (e d):
  (f.pair g).real (zone e∩zone d)=size (cut f g e⊓cut f g d):=by
 have h:=measureReal_union_add_inter (μ:=f.pair g) (s:=zone e) (measurable_zone d)
 rw [← zone_union,measure,measure,measure,cut_union] at h
 linarith [size_inf_add_size_sup (cut f g e) (cut f g d)]
lemma zone_meet (e d):
  zone (Finset.image₂ (· ⊔ ·) e d)=zone e∩zone d:=by
 ext x
 simp only [zone,mem_iUnion,Finset.mem_image₂,mem_inter_iff,mem_Ici]
 constructor
 · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,h⟩
   exact ⟨⟨a,ha,le_trans le_sup_left h⟩,⟨b,hb,le_trans le_sup_right h⟩⟩
 · rintro ⟨⟨a,ha,h⟩,⟨b,hb,h'⟩⟩
   exact ⟨_,⟨a,ha,b,hb,rfl⟩,sup_le h h'⟩
lemma cut_meet (e d):
  cut f g (Finset.image₂ (· ⊔ ·) e d)=cut f g e⊓cut f g d:=by
 apply eq_of_le_of_size_eq
 · apply Finset.sup_le
   intro c hc
   obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hc
   exact le_inf ((corner_anti f g le_sup_left).trans (Finset.le_sup ha))
    ((corner_anti f g le_sup_right).trans (Finset.le_sup hb))
 · rw [← measure,zone_meet,inter_measure]
end Stair
inductive Event (f g:Score L):L → Set (ℝ×ℝ) → Prop
 | stair (e):Event f g (Stair.cut f g e) (Stair.zone e)
 | congr {x} {s t:Set (ℝ×ℝ)}:Event f g x s → s =ᵐ[f.pair g] t → Event f g x t
 | inc {x:ℕ → L} {s}:Monotone x → Monotone s → (∀ i,Event f g (x i) (s i)) →
    Event f g (⨆ i,x i) (⋃ i,s i)
 | dec {x:ℕ → L} {s}:Antitone x → Antitone s → (∀ i,Event f g (x i) (s i)) →
    Event f g (⨅ i,x i) (⋂ i,s i)
namespace Event
variable {x y:L} {s t:Set (ℝ×ℝ)}
omit [CompleteSpace L] in
lemma nullMeasurableSet (h:Event f g x s):NullMeasurableSet s (f.pair g):=by
 induction h with
 | stair e => exact (Stair.measurable_zone _).nullMeasurableSet
 | congr _ h ih => exact ih.congr h
 | inc _ _ _ ih => exact NullMeasurableSet.iUnion ih
 | dec _ _ _ ih => exact NullMeasurableSet.iInter ih
lemma measure (h:Event f g x s):(f.pair g).real s=size x:=by
 induction h with
 | stair e => exact Stair.measure ..
 | congr _ h ih => exact (measureReal_congr h).symm.trans ih
 | inc hx hs _ ih =>
   exact tendsto_nhds_unique_of_frequently_eq
    ((ENNReal.tendsto_toReal (measure_ne_top (f.pair g) _)).comp
     (tendsto_measure_iUnion_atTop hs))
    ((continuous_size.tendsto _).comp (tendsto_atTop_iSup hx))
    (Eventually.of_forall ih).frequently
 | dec hx hs h ih =>
   exact tendsto_nhds_unique_of_frequently_eq
    ((ENNReal.tendsto_toReal (measure_ne_top (f.pair g) _)).comp
     (tendsto_measure_iInter_atTop (fun i => (h i).nullMeasurableSet) hs
      ⟨0,measure_ne_top _ _⟩))
    ((continuous_size.tendsto _).comp (tendsto_atTop_iInf hx))
    (Eventually.of_forall ih).frequently
private lemma union_aux
  (h : ∀ e,Event f g (x⊔Stair.cut f g e) (s∪Stair.zone e))
  (hy:Event f g y t):Event f g (x⊔y) (s∪t):=by
 induction hy with
 | stair e => exact h _
 | congr _ h ih => exact ih.congr (EventuallyEqSet.rfl.union h)
 | inc hy ht _ ih =>
   rw [sup_iSup,union_iUnion]
   exact .inc (monotone_const.sup hy) (monotone_const.sup ht) ih
 | dec hy ht _ ih =>
   rw [LengthLattice.sup_iInf _ hy.directed_ge,union_iInter]
   exact .dec (antitone_const.sup hy) (antitone_const.sup ht) ih
private lemma inter_aux
  (h : ∀ e,Event f g (x⊓Stair.cut f g e) (s∩Stair.zone e))
  (hy:Event f g y t):Event f g (x⊓y) (s∩t):=by
 induction hy with
 | stair e => exact h _
 | congr _ h ih => exact ih.congr (EventuallyEqSet.rfl.inter h)
 | inc hy ht _ ih =>
   rw [LengthLattice.inf_iSup _ hy.directed_le,inter_iUnion]
   exact .inc (monotone_const.inf hy) (monotone_const.inf ht) ih
 | dec hy ht _ ih =>
   rw [inf_iInf,inter_iInter]
   exact .dec (antitone_const.inf hy) (antitone_const.inf ht) ih
lemma union (hx:Event f g x s) (hy:Event f g y t):
  Event f g (x⊔y) (s∪t):=by
 refine union_aux (fun e => ?_) hy
 rw [sup_comm,union_comm]
 refine union_aux (fun d => ?_) hx
 rw [← Stair.cut_union, ← Stair.zone_union]
 exact .stair _
lemma inter (hx:Event f g x s) (hy:Event f g y t):
  Event f g (x⊓y) (s∩t):=by
 refine inter_aux (fun e => ?_) hy
 rw [inf_comm,inter_comm]
 refine inter_aux (fun d => ?_) hx
 rw [← Stair.cut_meet, ← Stair.zone_meet]
 exact .stair _
lemma measure_sdiff (hx:Event f g x s) (hy:Event f g y t):
  (f.pair g).real (s \ t)=dirDist x y:=by
 rw [dirDist_eq_size_sup_sub, ← (hx.union hy).measure, ← hy.measure]
 simp only [Measure.real]
 rw [show s \ t=(s∪t) \ t by ext; simp,
  MeasureTheory.measure_sdiff subset_union_right hy.nullMeasurableSet (measure_ne_top _ _),
  ENNReal.toReal_sub_of_le (measure_mono subset_union_right) (measure_ne_top _ _)]
lemma le_iff (hx:Event f g x s) (hy:Event f g y t):
  x≤y ↔ s ≤ᵐ[f.pair g] t:=by
 rw [ae_le_set, ← measureReal_eq_zero_iff,hx.measure_sdiff hy,dirDist_eq_zero]
lemma eq_iff (hx:Event f g x s) (hy:Event f g y t):
  x=y ↔ s =ᵐ[f.pair g] t:=by
 rw [le_antisymm_iff,hx.le_iff hy,hy.le_iff hx]
 refine ⟨fun h => h.1.antisymm h.2,fun h => ⟨?_,?_⟩⟩
 · filter_upwards [h] with a ha
   exact ha.mp
 · filter_upwards [h] with a ha
   exact ha.mpr
private lemma countable_aux {A B:Type*} [CompleteLattice A] [CompleteLattice B]
  (R:A → B → Prop) (hbot:R ⊥ ⊥)
  (hop : ∀ {x y s t},R x s → R y t → R (x⊔y) (s⊔t))
  (hlim : ∀ {x:ℕ → A} {s:ℕ → B},Monotone x → Monotone s →
   (∀ i,R (x i) (s i)) → R (⨆ i,x i) (⨆ i,s i))
  {ι:Sort*} [Countable ι] {x:ι → A} {s:ι → B} (h : ∀ i,R (x i) (s i)):
  R (⨆ i,x i) (⨆ i,s i):=by
 cases isEmpty_or_nonempty ι with
 | inl hempty => rw [iSup_of_empty,iSup_of_empty]; exact hbot
 | inr =>
   obtain ⟨e,he⟩:=exists_surjective_nat ι
   rw [← he.iSup_comp x, ← he.iSup_comp s, ← iSup_partialSups_eq,
    ← iSup_partialSups_eq (fun n => s (e n))]
   refine hlim (partialSups_monotone _) (partialSups_monotone _) (fun n => ?_)
   induction n with
   | zero => rw [partialSups_zero,partialSups_zero]; exact h _
   | succ n ih =>
     rw [← Order.succ_eq_add_one,partialSups_succ,partialSups_succ]
     exact hop ih (h _)
omit [CompleteSpace L] in
lemma empty:Event f g ⊥ ∅ := by
 simpa [Stair.cut,Stair.zone] using Event.stair (f:=f) (g:=g) ∅
lemma iUnion {ι:Sort*} [Countable ι] {x:ι → L} {s:ι → Set (ℝ×ℝ)}
  (h : ∀ i,Event f g (x i) (s i)):
  Event f g (⨆ i,x i) (⋃ i,s i):=
 countable_aux (Event f g) empty union inc h
omit [CompleteSpace L] in
lemma corner (a b:ℝ):Event f g (f.level a⊓g.level b) (Ici (a,b)):=by
 simpa [Stair.cut,Stair.zone,Stair.corner] using Event.stair (f:=f) (g:=g) {(a,b)}
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
private lemma exhaust (f:Score L) : ⨆ r:ℚ,f.level r=⊤:=by
 apply top_unique
 rw [← f.exhaustive]
 refine iSup_le (fun a => ?_)
 obtain ⟨r,hr⟩:=exists_rat_lt a
 exact le_iSup_of_le r (f.antitone hr.le)
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
private lemma directed_exhaust (f:Score L):
  Directed (· ≤ ·) (fun r:ℚ => f.level r):=by
 intro r s
 refine ⟨min r s,f.antitone ?_,f.antitone ?_⟩ <;> exact_mod_cast (by simp)
lemma fst (a):Event f g (f.level a) {z | a≤z.1}:=by
 have h:=iUnion (fun r:ℚ => corner (f:=f) (g:=g) a r)
 rw [← LengthLattice.inf_iSup _ (directed_exhaust g),exhaust,inf_eq_left.mpr le_top] at h
 convert h using 1
 ext z
 obtain ⟨r,hr⟩:=exists_rat_lt z.2
 rw [Set.mem_ofPred,mem_iUnion]
 exact ⟨fun h => ⟨r,h,hr.le⟩,fun ⟨_,h⟩ => h.1⟩
lemma snd (b):Event f g (g.level b) {z | b≤z.2}:=by
 have h:=iUnion (fun r:ℚ => corner (f:=f) (g:=g) r b)
 simp_rw [inf_comm _ (g.level b)] at h
 rw [← LengthLattice.inf_iSup _ (directed_exhaust f),exhaust,inf_eq_left.mpr le_top] at h
 convert h using 1
 ext z
 obtain ⟨r,hr⟩:=exists_rat_lt z.1
 rw [Set.mem_ofPred,mem_iUnion]
 exact ⟨fun h => ⟨r,hr.le,h⟩,fun ⟨_,h⟩ => h.2⟩
lemma univ:Event f g ⊤ univ:=by
 have h:=iUnion (fun r:ℚ => fst (f:=f) (g:=g) r)
 rw [exhaust] at h
 convert h using 1
 symm
 apply eq_univ_of_forall
 intro z
 obtain ⟨r,hr⟩:=exists_rat_lt z.1
 exact mem_iUnion.mpr ⟨r,hr.le⟩
lemma iInter {ι:Sort*} [Countable ι] {x:ι → L} {s:ι → Set (ℝ×ℝ)}
  (h : ∀ i,Event f g (x i) (s i)):
  Event f g (⨅ i,x i) (⋂ i,s i):=
 countable_aux (A:=Lᵒᵈ) (B:=(Set (ℝ×ℝ))ᵒᵈ) (fun x s => Event f g x.ofDual s.ofDual) univ inter dec h
lemma exists_compact (f g:Score L) {K:Set (ℝ×ℝ)} (hK:IsCompact K):
  ∃ x,Event f g x {z | ∃ w∈K,w≤z}:=by
 rcases K.eq_empty_or_nonempty with rfl|hne
 · exact ⟨_,by simpa using Event.empty (f:=f) (g:=g)⟩
 let C (q:ℚ×ℚ):={z:ℝ×ℝ | q.1≤z.1}∪{z | q.2≤z.2}
 have hc (q):Event f g (f.level q.1⊔g.level q.2) (C q):=
  union (fst _) (snd _)
 have hh:=iInter (fun q:{q // K⊆C q} => hc q.val)
 refine ⟨_,hh.congr (EventuallyEqSet.of_eq ?_)⟩
 symm
 apply Set.ext; intro z
 rw [Set.mem_ofPred,mem_iInter]
 constructor
 · rintro ⟨w,hw,hwz⟩ ⟨q,hq⟩
   exact (hq hw).imp (·.trans hwz.1) (·.trans hwz.2)
 · intro hz
   let m (w:ℝ×ℝ):=max (w.1-z.1) (w.2-z.2)
   obtain ⟨w,hw,hmin⟩:=hK.exists_isMinOn hne (f:=m) (by fun_prop)
   by_cases h:m w≤0
   · exact ⟨w,hw,by simpa [Prod.le_def,m] using h⟩
   push Not at h
   obtain ⟨a,a₁,a₂⟩:=exists_rat_btwn (show z.1<z.1+m w by linarith)
   obtain ⟨b,b₁,b₂⟩:=exists_rat_btwn (show z.2<z.2+m w by linarith)
   have hq:K⊆C (a,b):=by
    intro v hv
    change (a:ℝ)≤v.1∨(b:ℝ)≤v.2
    rcases le_max_iff.mp (show m w ≤ max _ _ from hmin hv) with h|h
    · left; linarith
    · right; linarith
   exact False.elim ((hz ⟨(a,b),hq⟩).elim (not_le.mpr a₁) (not_le.mpr b₁))
lemma exists_of_upper (hm:NullMeasurableSet s (f.pair g)) (hu:IsUpperSet s):
  ∃ x,Event f g x s:=by
 obtain ⟨t,ht,hmt,he⟩:=hm.exists_measurable_subset_ae_eq
 obtain ⟨ε,-,hp,hl⟩:=exists_seq_strictAnti_tendsto' (show (0:ENNReal)<1 by simp)
 choose K hK hc hμ using (fun n => hmt.exists_isCompact_sdiff_lt
  (measure_ne_top (f.pair g) _) (hp n).1.ne')
 let U n:={z | ∃ w∈K n,w≤z}
 have hu':(⋃ n,U n) =ᵐ[f.pair g] s:=by
  refine EventuallySubset.antisymm ?_ (he.superset.trans ?_)
  · apply Eventually.of_forall
    intro z hz
    obtain ⟨n,w,hw,hle⟩:=mem_iUnion.mp hz
    exact hu hle (ht (hK n hw))
  · rw [ae_le_set]
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' hl (fun n => le_trans (measure_mono ?_) (hμ n).le)
    exact fun z hz => ⟨hz.1,fun hk => hz.2 (mem_iUnion.mpr ⟨n,z,hk,le_rfl⟩)⟩
 choose x hx using (fun n => exists_compact f g (hc n))
 exact ⟨_,(iUnion hx).congr hu'⟩
end Event
end CurveBSD.BSD.P2.Score
end
section
open Filter
namespace CurveBSD.BSD.P2.Score
open SharedCat MeasureTheory Set Filter Topology
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
def Grid (f g x:Score L) (u:ℝ×ℝ → ℝ):Prop:=
 ∀ a,Event f g (x.level a) {z | a≤u z}
namespace Grid
variable {f g x y:Score L} {u v:ℝ×ℝ → ℝ}
lemma le_iff (hx:Grid f g x u) (hy:Grid f g y v):
  x≤y ↔ u ≤ᵐ[f.pair g] v:=by
 constructor
 · intro h
   have he : ∀ᵐ z ∂f.pair g, ∀ a:ℚ,a≤u z → a≤v z:=
    ae_all_iff.mpr fun a => ((hx _).le_iff (hy _)).mp (h a)
   filter_upwards [he] with z hz
   by_contra! hn
   obtain ⟨a,ha,ha'⟩:=exists_rat_btwn hn
   exact ha.not_ge (hz a ha'.le)
 · intro h a
   refine ((hx _).le_iff (hy _)).mpr ?_
   filter_upwards [h] with z hz
   exact fun hz' => le_trans hz' hz
omit [CompleteSpace L] in
lemma aemeasurable (hx:Grid f g x u):AEMeasurable u (f.pair g):=by
 apply NullMeasurable.aemeasurable
 change Measurable (fun z:NullMeasurableSpace _ (f.pair g) => u z)
 exact measurable_of_Ici (fun a => (hx a).nullMeasurableSet)
lemma law (hx:Grid f g x u):
  x.law=(f.pair g).map u:=by
 apply LawBase.ext_real_Ici
 intro a
 rw [LawBase.law_Ici,Measure.real,Measure.map_apply_of_aemeasurable hx.aemeasurable measurableSet_Ici]
 exact (hx a).measure.symm
lemma pair (hx:Grid f g x u) (hy:Grid f g y v):
  x.pair y=(f.pair g).map (fun z => (u z,v z)):=by
 apply LawBase.ext_real_rect
 intro a b
 rw [LawBase.pair_rect,Measure.real,
  Measure.map_apply_of_aemeasurable (hx.aemeasurable.prodMk hy.aemeasurable)
   (measurableSet_Ici.prod measurableSet_Ici)]
 exact ((hx a).inter (hy b)).measure.symm
omit [CompleteSpace L] in
private lemma event_monotone {x:L} {s} (h:Event f g x s):
  ∃ t∈ae (f.pair g), ∀ z∈t, ∀ w∈t,z≤w → z∈s → w∈s:=by
 induction h with
 | stair e =>
   refine ⟨_,univ_mem,fun z _ w _ h hz => ?_⟩
   obtain ⟨a,ha,haz⟩:=mem_iUnion₂.mp hz
   exact mem_iUnion₂.mpr ⟨a,ha,le_trans haz h⟩
 | @congr x s s' _ he ih =>
   obtain ⟨t,ht,ih⟩:=ih
   refine ⟨t∩{z | z∈s ↔ z∈s'},inter_mem ht (Filter.eventuallyEqSet_iff.mp he),
    fun z hz w hw h h' => ?_⟩
   exact hw.2.mp (ih _ hz.1 _ hw.1 h (hz.2.mpr h'))
 | inc _ _ _ ih =>
   choose t ht ih using ih
   refine ⟨⋂ i,t i,countable_iInter_mem.mpr ht,fun z hz w hw h h' => ?_⟩
   obtain ⟨i,hi⟩:=mem_iUnion.mp h'
   exact mem_iUnion.mpr ⟨i,ih i _ (mem_iInter.mp hz i) _ (mem_iInter.mp hw i) h hi⟩
 | dec _ _ _ ih =>
   choose t ht ih using ih
   exact ⟨⋂ i,t i,countable_iInter_mem.mpr ht,fun z hz w hw h h' =>
    mem_iInter.mpr fun i => ih i _ (mem_iInter.mp hz i) _ (mem_iInter.mp hw i) h
     (mem_iInter.mp h' i)⟩
omit [CompleteSpace L] in
lemma monotone_ae (hx:Grid f g x u) : ∃ s∈ae (f.pair g),MonotoneOn u s:=by
 choose t ht ih using (fun a:ℚ => event_monotone (hx a))
 refine ⟨⋂ a,t a,countable_iInter_mem.mpr ht,fun z hz w hw h => ?_⟩
 by_contra! h'
 obtain ⟨a,ha,ha'⟩:=exists_rat_btwn h'
 exact ha.not_ge (ih a _ (mem_iInter.mp hz a) _ (mem_iInter.mp hw a) h ha'.le)
private lemma level_exists (hm:AEMeasurable u (f.pair g)) {s} (hs:s∈ae (f.pair g))
  (hu:MonotoneOn u s) (a:ℝ) : ∃ z,Event f g z {p | a≤u p}:=by
 let t:=upperClosure ({p | a≤u p}∩s)
 have he:{p | a≤u p} =ᵐ[f.pair g] (t:Set _):=by
  apply Filter.eventuallyEqSet_iff.mpr
  filter_upwards [hs] with p hp
  rw [show p∈(t:Set _) ↔ _ from mem_upperClosure]
  constructor
  · exact fun h => ⟨p,⟨h,hp⟩,le_rfl⟩
  · rintro ⟨q,hq,h⟩
    exact le_trans hq.1 (hu hq.2 hp h)
 obtain ⟨z,hz⟩:=Event.exists_of_upper
  ((hm.nullMeasurable measurableSet_Ici).congr he) t.upper
 exact ⟨z,hz.congr he.symm⟩
lemma exists_of_monotoneOn (hm:AEMeasurable u (f.pair g)) {s} (hs:s∈ae (f.pair g))
  (hu:MonotoneOn u s) : ∃ x,Grid f g x u:=by
 choose l hl using level_exists hm hs hu
 refine ⟨⟨l,?_,?_,?_⟩,hl⟩
 · intro a
   refine le_antisymm (le_iInf₂ fun b hb => ((hl a).le_iff (hl b)).mpr
    (Eventually.of_forall (fun _ => le_trans hb.le))) ?_
   have h:=Event.iInter (fun q:{q:ℚ // (q:ℝ)<a} => hl q)
   refine le_trans (le_iInf fun q:{q:ℚ // (q:ℝ)<a} => iInf₂_le (q.val:ℝ) q.2) ((h.le_iff (hl a)).mpr ?_)
   refine Eventually.of_forall (fun z hz => ?_)
   change a≤u z
   by_contra! hn
   obtain ⟨q,hq,hqa⟩:=exists_rat_btwn hn
   exact hq.not_ge (mem_iInter.mp hz ⟨q,hqa⟩)
 · apply top_unique
   have h:=Event.iUnion (fun q:ℚ => hl q)
   refine le_trans ((Event.univ.le_iff h).mpr ?_) (iSup_le fun q => le_iSup l _)
   refine Eventually.of_forall (fun z _ => ?_)
   obtain ⟨q,hq⟩:=exists_rat_lt (u z)
   exact mem_iUnion.mpr ⟨q,hq.le⟩
 · apply bot_unique
   have h:=Event.iInter (fun q:ℚ => hl q)
   refine le_trans (le_iInf fun q => iInf_le l _) ((h.le_iff Event.empty).mpr ?_)
   refine Eventually.of_forall (fun z hz => ?_)
   obtain ⟨q,hq⟩:=exists_rat_gt (u z)
   exact (hq.not_ge (mem_iInter.mp hz q)).elim
lemma fst:Grid f g f Prod.fst:=fun _ => .fst _
lemma snd:Grid f g g Prod.snd:=fun _ => .snd _
lemma const (c:ℝ):Grid f g (const c) (fun _ => c):=by
 intro a
 rw [level_const]
 split
 · simpa [*] using (Event.univ (f:=f) (g:=g))
 · simpa [*] using (Event.empty (f:=f) (g:=g))
lemma zero:Grid f g 0 (fun _ => 0):=const _
lemma inf (hx:Grid f g x u) (hy:Grid f g y v):
  Grid f g (x⊓y) (fun z => min (u z) (v z)):=by
 intro a
 rw [level_inf]
 simp only [le_min_iff]
 exact (hx a).inter (hy a)
lemma sup (hx:Grid f g x u) (hy:Grid f g y v):
  Grid f g (x⊔y) (fun z => max (u z) (v z)):=by
 intro a
 rw [level_sup]
 simp only [le_max_iff]
 exact (hx a).union (hy a)
omit [CompleteSpace L] in
lemma shift (hx:Grid f g x u) (c:ℝ):
  Grid f g (x.shift c) (fun z => u z+c):=by
 intro a
 simp only [level_shift, ← sub_le_iff_le_add]
 exact hx _
lemma scale (hx:Grid f g x u) {c} (hc:0≤c):
  Grid f g (x.scale c) (fun z => c*u z):=by
 rcases hc.eq_or_lt with h|h
 · simpa [← h] using (zero (f:=f) (g:=g))
 · intro a
   rw [level_scale _ h]
   simp only [← div_le_iff₀' h]
   exact hx _
lemma add (hx:Grid f g x u) (hy:Grid f g y v):
  Grid f g (x+y) (fun z => u z+v z):=by
 obtain ⟨s,hs,h'u⟩:=hx.monotone_ae
 obtain ⟨t,ht,h'v⟩:=hy.monotone_ae
 obtain ⟨w,hw⟩:=exists_of_monotoneOn (u:=fun z => u z+v z)
  (hx.aemeasurable.add hy.aemeasurable) (inter_mem hs ht)
  ((h'u.mono inter_subset_left).add (h'v.mono inter_subset_right))
 suffices x+y=w by rwa [this]
 refine add_eq_iff.mpr (fun a b c => ⟨fun h => ?_,fun h => ?_⟩)
 · exact (((hx a).inter (hy b)).le_iff (hw c)).mpr (Eventually.of_forall fun z hz =>
    le_trans h.le (add_le_add hz.1 hz.2))
 · refine ((hw c).le_iff ((hx a).union (hy b))).mpr (Eventually.of_forall fun z hz => ?_)
   change a≤u z∨b≤v z
   change c≤u z+v z at hz
   by_contra!; linarith
lemma strict (hx:Grid f g x u) (a):
  Event f g (x.strict a) {z | a<u z}:=by
 have h:x.strict a = ⨆ q:{q:ℚ // a<q},x.level q:=by
  refine le_antisymm (iSup_le fun b => iSup_le fun hb => ?_)
   (iSup_le fun q => x.level_le_strict q.2)
  obtain ⟨q,haq,hqb⟩:=exists_rat_btwn hb
  exact le_iSup_of_le ⟨q,haq⟩ (x.antitone hqb.le)
 rw [h]
 refine (Event.iUnion (fun q:{q:ℚ // a<q} => hx q)).congr (Filter.eventuallyEqSet_iff.mpr ?_)
 refine Eventually.of_forall fun z => ⟨fun hz => ?_,fun hz => ?_⟩
 · obtain ⟨q,hq⟩:=mem_iUnion.mp hz
   exact lt_of_lt_of_le q.2 hq
 · obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show a<u z from hz)
   exact mem_iUnion.mpr ⟨⟨q,hq⟩,hq'.le⟩
variable {ι:Type*} {z:ι → Score L} {w:ι → ℝ×ℝ → ℝ}
lemma isLUB [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
  (hx:Grid f g x u) (hz : ∀ i,Grid f g (z i) (w i))
  (hc : ∀ᵐ p ∂f.pair g,Continuous (fun i => w i p))
  (hs : ∀ᵐ p ∂f.pair g,IsLUB (range (fun i => w i p)) (u p)):
  IsLUB (range z) x:=by
 constructor
 · rintro _ ⟨i,rfl⟩
   refine ((hz i).le_iff hx).mpr ?_
   filter_upwards [hs] with p hp using hp.1 (mem_range_self i)
 · intro y hy
   obtain ⟨D,hD,hd⟩:=TopologicalSpace.exists_countable_dense ι
   have:=hD.to_subtype
   refine (le_iff_strict _ _).mpr (fun a => ?_)
   have h:=Event.iUnion (fun i:D => (hz i).strict a)
   refine le_trans (((hx.strict a).le_iff h).mpr ?_)
    (iSup_le fun i => strict_mono (hy (mem_range_self i.val)) _)
   filter_upwards [hs,hc] with p hp hc
   intro hpa
   obtain ⟨_,⟨i,rfl⟩,hi,_⟩:=hp.exists_between hpa
   obtain ⟨j,hj,haj⟩:=hd.exists_mem_open (isOpen_lt continuous_const hc) ⟨i,hi⟩
   exact mem_iUnion.mpr ⟨⟨j,hj⟩,haj⟩
lemma trace (hx:Grid f g x u):x.trace = ∫ p,u p ∂f.pair g:=by
 rw [Score.trace,hx.law,integral_map hx.aemeasurable (by fun_prop)]
lemma d₂ (hx:Grid f g x u) (hy:Grid f g y v):
  x.d₂ y=Real.sqrt (∫ p,(u p-v p)^2 ∂f.pair g):=by
 rw [Score.d₂,hx.pair hy,
  integral_map (hx.aemeasurable.prodMk hy.aemeasurable) (by fun_prop)]
end Grid
namespace LawBase
variable (f g:Score L)
lemma pair_op:
  f.op.pair g.op=(f.pair g).map (fun z => (-z.1,-z.2)):=by
 apply ext_real_rect; intro a b
 rw [pair_rect,level_op,level_op]
 change size (OrderDual.toDual (f.strict (-a)⊔g.strict (-b)))=_
 rw [size_toDual]
 have huniv:=(Event.univ (f:=f) (g:=g)).measure
 have h:=((Grid.fst (f:=f) (g:=g)).strict (-a)).union (Grid.snd.strict (-b))
 rw [← huniv, ← h.measure, ← measureReal_compl,Measure.real,Measure.real,
  Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
 · congr 2
   ext z
   simp
   rw [le_neg,le_neg (a:=z.2)]
 · exact (measurableSet_lt measurable_const measurable_fst).union
    (measurableSet_lt measurable_const measurable_snd)
lemma pair_fst:(f.pair g).map Prod.fst=f.law:=Grid.fst.law.symm
lemma pair_snd:(f.pair g).map Prod.snd=g.law:=Grid.snd.law.symm
lemma law_add:(f+g).law=(f.pair g).map (fun z => z.1+z.2):=
 (Grid.fst.add Grid.snd).law
lemma law_sup:(f⊔g).law=(f.pair g).map (fun z => max z.1 z.2):=
 (Grid.fst.sup Grid.snd).law
lemma law_inf:(f⊓g).law=(f.pair g).map (fun z => min z.1 z.2):=
 (Grid.fst.inf Grid.snd).law
lemma law_univ:f.law.real univ=size (⊤:L):=by
 rw [← pair_fst f f,Measure.real,Measure.map_apply measurable_fst MeasurableSet.univ]
 exact (Event.univ (f:=f) (g:=f)).measure
lemma law_Ioi (a):f.law.real (Ioi a)=size (f.strict a):=by
 rw [← pair_fst f f,Measure.real,Measure.map_apply measurable_fst measurableSet_Ioi]
 exact ((Grid.fst (f:=f) (g:=f)).strict a).measure
end LawBase
end CurveBSD.BSD.P2.Score
end
section
open CategoryTheory
open CategoryTheory.Functor
namespace CurveBSD.BSD.SharedCat
open CategoryTheory MonoidalCategory
open CategoryTheory.Functor
variable {C D E:Type*} [Category* C] [Category* D] [Category* E]
 [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
 (F:C ⥤ D) (G:D ⥤ E)
 {ι:Type*}
namespace tensorList
section Lax
variable [F.LaxMonoidal]
protected def μ (X:ι → C):(s:List ι) →
  (tensorList (fun i => F.obj (X i)) s ⟶ F.obj (tensorList X s))
 | [] => LaxMonoidal.ε F
 | i :: s => F.obj (X i) ◁ tensorList.μ X s ≫ LaxMonoidal.μ F _ _
lemma μ_id (X:ι → C) (s:List ι):tensorList.μ (𝟭 C) X s=𝟙 _:=by
 induction s with
 | nil => rfl
 | cons => simp [tensorList.μ,tensorList, *]
lemma μ_comp [G.LaxMonoidal] (X:ι → C) (s:List ι):
  tensorList.μ (F ⋙ G) X s =
   tensorList.μ G (fun i => F.obj (X i)) s ≫ G.map (tensorList.μ F X s):=by
 induction s with
 | nil => rfl
 | cons => simp [tensorList.μ,tensorList, *]
lemma μ_natural {X Y:ι → C} (f : ∀ i,X i ⟶ Y i) (s:List ι):
  map (fun i => F.map (f i)) s ≫ tensorList.μ F Y s =
   tensorList.μ F X s ≫ F.map (map f s):=by
 induction s with
 | nil => simp [map,tensorList.μ,tensorList]
 | cons i s ih =>
   simp only [map,tensorList,tensorList.μ,Category.assoc]
   rw [tensorHom_comp_whiskerLeft_assoc,ih, ← whiskerLeft_comp_tensorHom_assoc,
    LaxMonoidal.μ_natural]
lemma μ_app {F F':C ⥤ D} [F.LaxMonoidal] [F'.LaxMonoidal]
  (τ:F ⟶ F') [NatTrans.IsMonoidal τ] (X:ι → C) (s:List ι):
  tensorList.μ F X s ≫ τ.app (tensorList X s) =
   map (fun i => τ.app (X i)) s ≫ tensorList.μ F' X s:=by
 induction s with
 | nil => simp [map,tensorList.μ,tensorList]
 | cons i s ih =>
   simp [map,tensorList.μ,tensorList]
   rw [whiskerLeft_comp_tensorHom_assoc,tensorHom_comp_whiskerLeft_assoc,ih]
end Lax
section Oplax
variable [F.OplaxMonoidal]
protected def δ (X:ι → C):(s:List ι) →
  (F.obj (tensorList X s) ⟶ tensorList (fun i => F.obj (X i)) s)
 | [] => OplaxMonoidal.η F
 | i :: s => OplaxMonoidal.δ F _ _ ≫ F.obj (X i) ◁ tensorList.δ X s
lemma δ_id (X:ι → C) (s:List ι):tensorList.δ (𝟭 C) X s=𝟙 _:=by
 induction s with
 | nil => rfl
 | cons => simp [tensorList.δ,tensorList, *]
lemma δ_comp [G.OplaxMonoidal] (X:ι → C) (s:List ι):
  tensorList.δ (F ⋙ G) X s =
   G.map (tensorList.δ F X s) ≫ tensorList.δ G (fun i => F.obj (X i)) s:=by
 induction s with
 | nil => rfl
 | cons => simp [tensorList.δ,tensorList, *]
lemma δ_natural {X Y:ι → C} (f : ∀ i,X i ⟶ Y i) (s:List ι):
  tensorList.δ F X s ≫ map (fun i => F.map (f i)) s =
   F.map (map f s) ≫ tensorList.δ F Y s:=by
 induction s with
 | nil => simp [map,tensorList.δ,tensorList]
 | cons i s ih =>
   simp only [map,tensorList,tensorList.δ,Category.assoc]
   rw [whiskerLeft_comp_tensorHom,ih, ← tensorHom_comp_whiskerLeft,
    OplaxMonoidal.δ_natural_assoc]
end Oplax
variable [F.Monoidal]
lemma μ_δ (X:ι → C) (s:List ι):
  tensorList.μ F X s ≫ tensorList.δ F X s=𝟙 _:=by
 induction s with
 | nil => exact Monoidal.ε_η F
 | cons i s ih =>
   simp only [tensorList.μ,tensorList.δ,tensorList,Category.assoc]
   rw [Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp,ih,
    MonoidalCategory.whiskerLeft_id]
lemma δ_μ (X:ι → C) (s:List ι):
  tensorList.δ F X s ≫ tensorList.μ F X s=𝟙 _:=by
 induction s with
 | nil => exact Monoidal.η_ε F
 | cons i s ih =>
   simp only [tensorList.μ,tensorList.δ,tensorList,Category.assoc]
   rw [← MonoidalCategory.whiskerLeft_comp_assoc,ih,
    MonoidalCategory.whiskerLeft_id,Category.id_comp,Monoidal.δ_μ]
end tensorList
namespace tensorPi
variable [Finite ι]
section Lax
variable [F.LaxMonoidal]
protected def μ (X:ι → C):
  tensorPi (fun i => F.obj (X i)) ⟶ F.obj (tensorPi X):=
 tensorList.μ F X (indices ι)
@[simp]
lemma μ_id (X:ι → C):tensorPi.μ (𝟭 C) X=𝟙 _:=
 tensorList.μ_id ..
@[simp]
lemma μ_comp [G.LaxMonoidal] (X:ι → C):
  tensorPi.μ (F ⋙ G) X =
   tensorPi.μ G (fun i => F.obj (X i)) ≫ G.map (tensorPi.μ F X):=
 tensorList.μ_comp ..
lemma μ_natural {X Y:ι → C} (f : ∀ i,X i ⟶ Y i):
  tensorPi.map (fun i => F.map (f i)) ≫ tensorPi.μ F Y =
   tensorPi.μ F X ≫ F.map (tensorPi.map f):=
 tensorList.μ_natural ..
lemma μ_natural_assoc {X Y:ι → C} (f : ∀ i,X i ⟶ Y i)
  {BXZ} (BXw:_ ⟶ BXZ):
  tensorPi.map (fun i => F.map (f i)) ≫ tensorPi.μ F Y ≫ BXw=tensorPi.μ F X ≫ F.map (tensorPi.map f) ≫ BXw:=by
 apply BX.Follow.two
 apply μ_natural <;> assumption
lemma μ_app {F F':C ⥤ D} [F.LaxMonoidal] [F'.LaxMonoidal]
  (τ:F ⟶ F') [NatTrans.IsMonoidal τ] (X:ι → C):
  tensorPi.μ F X ≫ τ.app (tensorPi X) =
   tensorPi.map (fun i => τ.app (X i)) ≫ tensorPi.μ F' X:=
 tensorList.μ_app ..
lemma μ_app_assoc {F F':C ⥤ D} [F.LaxMonoidal] [F'.LaxMonoidal] (τ:F ⟶ F') [NatTrans.IsMonoidal τ] (X:ι → C)
  {BXZ} (BXw:_ ⟶ BXZ):
  tensorPi.μ F X ≫ τ.app (tensorPi X) ≫ BXw=tensorPi.map (fun i => τ.app (X i)) ≫ tensorPi.μ F' X ≫ BXw:=by
 apply BX.Follow.two
 apply μ_app <;> assumption
end Lax
section Oplax
variable [F.OplaxMonoidal]
protected def δ (X:ι → C):
  F.obj (tensorPi X) ⟶ tensorPi (fun i => F.obj (X i)):=
 tensorList.δ F X (indices ι)
@[simp]
lemma δ_id (X:ι → C):tensorPi.δ (𝟭 C) X=𝟙 _:=
 tensorList.δ_id ..
@[simp]
lemma δ_comp [G.OplaxMonoidal] (X:ι → C):
  tensorPi.δ (F ⋙ G) X =
   G.map (tensorPi.δ F X) ≫ tensorPi.δ G (fun i => F.obj (X i)):=
 tensorList.δ_comp ..
lemma δ_natural {X Y:ι → C} (f : ∀ i,X i ⟶ Y i):
  tensorPi.δ F X ≫ tensorPi.map (fun i => F.map (f i)) =
   F.map (tensorPi.map f) ≫ tensorPi.δ F Y:=
 tensorList.δ_natural ..
lemma δ_natural_assoc {X Y:ι → C} (f : ∀ i,X i ⟶ Y i)
  {BXZ} (BXw:_ ⟶ BXZ):
  tensorPi.δ F X ≫ tensorPi.map (fun i => F.map (f i)) ≫ BXw=F.map (tensorPi.map f) ≫ tensorPi.δ F Y ≫ BXw:=by
 apply BX.Follow.two
 apply δ_natural <;> assumption
end Oplax
variable [F.Monoidal]
@[simp]
lemma μ_δ (X:ι → C):tensorPi.μ F X ≫ tensorPi.δ F X=𝟙 _:=
 tensorList.μ_δ ..
@[simp] lemma μ_δ_assoc (X:ι → C)
  {BXZ} (BXw:_ ⟶ BXZ):
  tensorPi.μ F X ≫ tensorPi.δ F X ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply μ_δ <;> assumption
@[simp]
lemma δ_μ (X:ι → C):tensorPi.δ F X ≫ tensorPi.μ F X=𝟙 _:=
 tensorList.δ_μ ..
@[simp] lemma δ_μ_assoc (X:ι → C)
  {BXZ} (BXw:_ ⟶ BXZ):
  tensorPi.δ F X ≫ tensorPi.μ F X ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply δ_μ <;> assumption
protected def μIso (X:ι → C):
  tensorPi (fun i => F.obj (X i)) ≅ F.obj (tensorPi X) where
 hom:=tensorPi.μ F X
 inv:=tensorPi.δ F X
instance (X:ι → C):IsIso (tensorPi.μ F X):=(tensorPi.μIso F X).isIso_hom
instance (X:ι → C):IsIso (tensorPi.δ F X):=(tensorPi.μIso F X).isIso_inv
@[simp]
lemma inv_μ (X:ι → C):inv (tensorPi.μ F X)=tensorPi.δ F X:=by
 rw [← cancel_epi (tensorPi.μ F X),IsIso.hom_inv_id,μ_δ]
@[simp]
lemma inv_δ (X:ι → C):inv (tensorPi.δ F X)=tensorPi.μ F X:=by
 rw [← cancel_epi (tensorPi.δ F X),IsIso.hom_inv_id,δ_μ]
end tensorPi
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory MonoidalCategory
universe v u
variable {C:Type u}
namespace Token
variable (C) in
abbrev Src:=List (ℕ×C)
namespace Src
def Ahead (i:ℕ):Src C → Prop
 | [] => True
 | a :: _ => i<a.1
inductive Merge:Src C → Src C → Src C → Type u where
 | nil:Merge [] [] []
 | left {a:ℕ×C} {s t r} (h:Ahead a.1 t) (m:Merge s t r):
    Merge (a::s) t (a::r)
 | right {a:ℕ×C} {s t r} (h:Ahead a.1 s) (m:Merge s t r):
    Merge s (a::t) (a::r)
namespace Merge
variable {s t r:Src C}
lemma ahead (i:ℕ) (m:Merge s t r):
  Ahead i r ↔ Ahead i s∧Ahead i t:=by
 have aux {i j:ℕ} {t:Src C} (h:Ahead j t) (h':i<j):Ahead i t:=by
  cases t with
  | nil => trivial
  | cons => exact lt_trans h' h
 cases m with
 | nil => simp [Ahead]
 | left h => exact ⟨fun h' => ⟨h',aux h h'⟩,And.left⟩
 | right h => exact ⟨fun h' => ⟨aux h h',h'⟩,And.right⟩
lemma output_eq (m:Merge s t r) {r'} (m':Merge s t r'):r=r':=by
 induction m generalizing r' with
 | nil => cases m'; rfl
 | left h _ ih =>
   cases m' with
   | left _ m' => rw [ih m']
   | right h' => exact (lt_asymm h h').elim
 | right h _ ih =>
   cases m' with
   | left h' => exact (lt_asymm h h').elim
   | right _ m' => rw [ih m']
instance:Subsingleton (Merge s t r):=⟨by
 intro m m'
 induction m with
 | nil => cases m'; rfl
 | left h _ ih =>
   cases m' with
   | left _ m' => rw [ih m']
   | right h' => exact (lt_asymm h h').elim
 | right h _ ih =>
   cases m' with
   | left h' => exact (lt_asymm h h').elim
   | right _ m' => rw [ih m']⟩
def flip {s t r:Src C}:Merge s t r → Merge t s r
 | .nil => .nil
 | .left h m => .right h (flip m)
 | .right h m => .left h (flip m)
def trivialRight (s:Src C):Merge s [] s:=match s with
 | [] => .nil
 | _::t => .left (by trivial) (trivialRight t)
end Merge
variable [Category.{v} C] [MonoidalCategory C]
def obj:Src C → C
 | [] => 𝟙_ C
 | a :: s => a.2 ⊗ obj s
variable [SymmetricCategory C]
namespace Merge
def hop (A X Y:C):A ⊗ X ⊗ Y ≅ X ⊗ A ⊗ Y:=
 (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _
def wire {s t r:Src C}:Merge s t r → (obj r ≅ obj s ⊗ obj t)
 | .nil => (ρ_ _).symm
 | .left (a:=a) _ m => whiskerLeftIso a.2 (wire m) ≪≫ (α_ _ _ _).symm
 | .right (a:=a) _ m => whiskerLeftIso a.2 (wire m) ≪≫ hop _ _ _
variable {s t r:Src C}
lemma wire_trivialRight (s:Src C):
  (trivialRight s).wire.hom=(ρ_ _).inv:=by
 induction s with
 | nil => rfl
 | cons a s ih =>
   change a.2 ◁ (trivialRight s).wire.hom ≫ (α_ a.2 (obj s) (obj (C:=C) [])).inv =
    (ρ_ (a.2 ⊗ obj s)).inv
   rw [ih]
   exact (rightUnitor_tensor_inv _ _).symm
open BraidedCategory
lemma hop_braid (A X Y:C):
  (α_ A X Y).inv ≫ (β_ _ _).hom=A ◁ (β_ X Y).hom ≫ (hop A Y X).hom:=by
 rw [braiding_tensor_left_hom]
 simp [hop]
lemma wire_flip (m:Merge s t r):
  m.flip.wire.hom=m.wire.hom ≫ (β_ _ _).hom:=by
 induction m with
 | nil =>
   simp only [obj,flip,wire,braiding_tensorUnit_left,Iso.symm_hom]
   monoidal
 | left h m ih =>
   simp only [obj,flip,wire,Iso.trans_hom,whiskerLeftIso_hom,ih,Iso.symm_hom]
   rw [Category.assoc,hop_braid,whiskerLeft_comp,Category.assoc]
 | right h m ih =>
   rw [← cancel_mono (β_ _ _).hom,Category.assoc,SymmetricCategory.symmetry,Category.comp_id]
   simp only [obj,flip,wire,Iso.trans_hom,whiskerLeftIso_hom,ih,Iso.symm_hom]
   rw [Category.assoc,hop_braid, ← whiskerLeft_comp_assoc]
   simp only [Category.assoc,SymmetricCategory.symmetry,Category.comp_id]
section
variable {X Y Z U V R:C}
def Square (m:U ⟶ X ⊗ Y) (n:R ⟶ U ⊗ Z)
  (p:V ⟶ Y ⊗ Z) (q:R ⟶ X ⊗ V):Prop:=
 n ≫ m ▷ Z ≫ (α_ X Y Z).hom=q ≫ X ◁ p
namespace Square
variable {m:U ⟶ X ⊗ Y} {n:R ⟶ U ⊗ Z} {p:V ⟶ Y ⊗ Z} {q:R ⟶ X ⊗ V}
omit [SymmetricCategory C] in
lemma first (h:Square m n p q) (A:C):
  Square (A ◁ m ≫ (α_ _ _ _).inv) (A ◁ n ≫ (α_ _ _ _).inv)
   p (A ◁ q ≫ (α_ _ _ _).inv):=by
 unfold Square at *
 calc
  _=A ◁ (n ≫ m ▷ Z ≫ (α_ X Y Z).hom) ≫ (α_ _ _ _).inv:=by monoidal
  _=_:=by rw [h]; monoidal
lemma hop_natural (A X:C) (f:Y ⟶ Z):
  A ◁ X ◁ f ≫ (hop _ _ _).hom=(hop _ _ _).hom ≫ X ◁ A ◁ f:=by
 simp [hop]
 rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,
  associator_naturality_right]
lemma hop_natural_assoc (A X:C) (f:Y ⟶ Z)
  {BXZ} (BXw:_ ⟶ BXZ):
  A ◁ X ◁ f ≫ (hop _ _ _).hom ≫ BXw=(hop _ _ _).hom ≫ X ◁ A ◁ f ≫ BXw:=by
 apply BX.Follow.two
 apply hop_natural <;> assumption
lemma hop_natural' (A Z:C) (f:X ⟶ Y):
  (hop A X Z).hom ≫ f ▷ _=A ◁ (f ▷ _) ≫ (hop _ _ _).hom:=by
 simp [hop]
 rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
  ← comp_whiskerRight_assoc,braiding_naturality_right]
lemma hop_natural'_assoc (A Z:C) (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  (hop A X Z).hom ≫ f ▷ _ ≫ BXw=A ◁ (f ▷ _) ≫ (hop _ _ _).hom ≫ BXw:=by
 apply BX.Follow.two
 apply hop_natural' <;> assumption
lemma second (h:Square m n p q) (A:C):
  Square (A ◁ m ≫ (hop _ _ _).hom) (A ◁ n ≫ (α_ _ _ _).inv)
   (A ◁ p ≫ (α_ _ _ _).inv) (A ◁ q ≫ (hop _ _ _).hom):=by
 unfold Square at *
 calc
  _=A ◁ (n ≫ m ▷ Z ≫ (α_ X Y Z).hom) ≫ (hop _ _ _).hom ≫
    X ◁ (α_ _ _ _).inv:=by
   simp only [hop,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
   monoidal
  _=_:=by
   rw [h,whiskerLeft_comp,Category.assoc,hop_natural_assoc,whiskerLeft_comp,
    Category.assoc]
lemma hop_tensor (A X Y Z:C):
  (hop A (X ⊗ Y) Z).hom ≫ (α_ _ _ _).hom =
   A ◁ (α_ _ _ _).hom ≫ (hop _ _ _).hom ≫ X ◁ (hop _ _ _).hom:=by
 simp only [hop,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
  braiding_tensor_right_hom]
 monoidal
lemma third (h:Square m n p q) (A:C):
  Square m (A ◁ n ≫ (hop _ _ _).hom)
   (A ◁ p ≫ (hop _ _ _).hom) (A ◁ q ≫ (hop _ _ _).hom):=by
 unfold Square at *
 rw [Category.assoc,hop_natural'_assoc,hop_tensor,
  ← whiskerLeft_comp_assoc _ (m ▷ _), ← whiskerLeft_comp_assoc,h,
  whiskerLeft_comp,Category.assoc,hop_natural_assoc,whiskerLeft_comp,Category.assoc]
end Square
end
lemma assoc (m:Merge s t r) {u v} (n:Merge r u v):
  ∃ w, ∃ p:Merge t u w, ∃ q:Merge s w v,
   Square m.wire.hom n.wire.hom p.wire.hom q.wire.hom:=by
 induction n generalizing s t with
 | nil =>
   cases m with
   | nil =>
     refine ⟨_, .nil, .nil, ?_⟩
     simp only [wire,Square,obj,Iso.symm_hom]
     monoidal
 | @left a _ _ _ h n ih =>
   cases m with
   | left h' m =>
     obtain ⟨_,p,q,w⟩:=ih m
     exact ⟨_,p, .left ((p.ahead _).mpr ⟨h',h⟩) q,w.first a.2⟩
   | right h' m =>
     obtain ⟨_,p,q,w⟩:=ih m
     exact ⟨_, .left h p, .right h' q,w.second a.2⟩
 | @right a _ _ _ h n ih =>
   obtain ⟨_,p,q,w⟩:=ih m
   obtain ⟨h₁,h₂⟩:=(m.ahead _).mp h
   exact ⟨_, .right h₂ p, .right h₁ q,w.third a.2⟩
end Merge
end Src
end Token
open Token
variable [Category.{v} C] [MonoidalCategory C]
inductive Token (X:C) where
 | blank
 | mk (s:Src C) (val:s.obj ⟶ X)
namespace Token
variable {W X Y Z:C}
def ap (f:X ⟶ Y):Token X → Token Y
 | .blank => .blank
 | .mk s v => .mk s (v ≫ f)
@[simp] theorem ap_blank (f:X ⟶ Y):ap f blank=blank:=rfl
@[simp] theorem ap_mk (f:X ⟶ Y) (s:Src C) (v:s.obj ⟶ X):
  ap f (mk s v)=mk s (v ≫ f):=rfl
@[simp] theorem ap_id (x:Token X):ap (𝟙 X) x=x:=by
 cases x <;> simp
@[simp] theorem ap_comp (f:X ⟶ Y) (g:Y ⟶ Z) (x:Token X):
  ap (f ≫ g) x=ap g (ap f x):=by
 cases x <;> simp
@[simp] theorem ap_inv_hom (e:X ≅ Y) (x:Token X):
  ap e.inv (ap e.hom x)=x:=by rw [← ap_comp,Iso.hom_inv_id,ap_id]
@[simp] theorem ap_hom_inv (e:X ≅ Y) (y:Token Y):
  ap e.hom (ap e.inv y)=y:=by rw [← ap_comp,Iso.inv_hom_id,ap_id]
lemma ap_inv_eq_iff (e:X ≅ Y) {y:Token Y} {x:Token X}:
  ap e.inv y=x ↔ y=ap e.hom x:=by
 constructor <;> rintro rfl <;> simp
def unit:Token (𝟙_ C):=mk [] (𝟙 _)
open Src
variable [SymmetricCategory C]
open Classical in
protected def tensor:Token X → Token Y → Token (X ⊗ Y)
 | mk s v,mk t w =>
   if h:Nonempty (Σ r,Merge s t r) then
    mk _ (h.some.2.wire.hom ≫ (v ⊗ₘ w))
   else blank
 | _,_ => blank
@[simp] theorem blank_tensor (y:Token Y):
  (blank:Token X).tensor y=blank:=rfl
@[simp] theorem tensor_blank (x:Token X):
  x.tensor (blank:Token Y)=blank:=by
 cases x <;> rfl
variable {s t:Src C}
lemma tensor_mk {r:Src C} (m:Merge s t r)
  (v:s.obj ⟶ X) (w:t.obj ⟶ Y):
  (mk s v).tensor (mk t w)=mk r (m.wire.hom ≫ (v ⊗ₘ w)):=by
 have h:Nonempty (Σ r,Merge s t r):=⟨_,m⟩
 rw [Token.tensor,dite_eq_left h]
 obtain ⟨r',m'⟩:=h.some
 obtain rfl:=m.output_eq m'
 rw [Subsingleton.elim m m']
lemma tensor_mk_of_no_merge (h : ¬ Nonempty (Σ r,Merge s t r))
  (v:s.obj ⟶ X) (w:t.obj ⟶ Y):
  (mk s v).tensor (mk t w)=blank:=by
 rw [Token.tensor,dite_eq_right h]
@[simp]
lemma ap_tensorHom (f:W ⟶ X) (g:Y ⟶ Z) (x:Token W) (y:Token Y):
  ap (f ⊗ₘ g) (x.tensor y)=(ap f x).tensor (ap g y):=by
 cases x with
 | blank => simp
 | mk s v =>
   cases y with
   | blank => simp
   | mk t w =>
     by_cases h:Nonempty (Σ r,Merge s t r)
     · obtain ⟨_,m⟩:=h
       rw [tensor_mk m,ap_mk,ap_mk,ap_mk,tensor_mk m,Category.assoc,
        tensorHom_comp_tensorHom]
     · rw [tensor_mk_of_no_merge h,ap_blank,ap_mk,ap_mk,tensor_mk_of_no_merge h]
@[simp]
lemma ap_whiskerLeft (f:Y ⟶ Z) (x:Token X) (y:Token Y):
  ap (X ◁ f) (x.tensor y)=x.tensor (ap f y):=by
 simpa using ap_tensorHom (𝟙 X) f x y
@[simp]
lemma ap_whiskerRight (f:X ⟶ Y) (x:Token X) (z:Token Z):
  ap (f ▷ Z) (x.tensor z)=(ap f x).tensor z:=by
 simpa using ap_tensorHom f (𝟙 Z) x z
open BraidedCategory
@[simp]
lemma ap_braiding_hom (x:Token X) (y:Token Y):
  ap (β_ _ _).hom (x.tensor y)=y.tensor x:=by
 cases x with
 | blank => simp
 | mk s v =>
   cases y with
   | blank => simp
   | mk t w =>
     by_cases h:Nonempty (Σ r,Merge s t r)
     · obtain ⟨_,m⟩:=h
       rw [tensor_mk m,tensor_mk m.flip,ap_mk,m.wire_flip,
        Category.assoc,Category.assoc,braiding_naturality]
     · have h' : ¬ Nonempty (Σ r,Merge t s r):=by
        rintro ⟨_,m⟩
        exact h ⟨_,m.flip⟩
       rw [tensor_mk_of_no_merge h,ap_blank,tensor_mk_of_no_merge h']
@[simp]
lemma ap_braiding_inv (x:Token X) (y:Token Y):
  ap (β_ _ _).inv (x.tensor y)=y.tensor x:=by
 rw [ap_inv_eq_iff,ap_braiding_hom]
@[simp]
lemma ap_rightUnitor_hom (x:Token X):
  ap (ρ_ _).hom (x.tensor unit)=x:=by
 cases x with
 | blank => simp
 | mk s v =>
   erw [unit,tensor_mk (Merge.trivialRight s),ap_mk,Merge.wire_trivialRight]
   simp [obj]
@[simp]
lemma ap_rightUnitor_inv (x:Token X):
  ap (ρ_ _).inv x=x.tensor unit:=by
 rw [ap_inv_eq_iff,ap_rightUnitor_hom]
@[simp]
lemma ap_leftUnitor_hom (x:Token X):
  ap (λ_ _).hom (unit.tensor x)=x:=by
 rw [← ap_braiding_hom, ← ap_comp,braiding_tensorUnit_right,Category.assoc,
  Iso.inv_hom_id,Category.comp_id,ap_rightUnitor_hom]
@[simp]
lemma ap_leftUnitor_inv (x:Token X):
  ap (λ_ _).inv x=unit.tensor x:=by
 rw [ap_inv_eq_iff,ap_leftUnitor_hom]
private lemma blank_of_not {r:Src C}
  (u:s.obj ⟶ X) (v:t.obj ⟶ Y) (w:r.obj ⟶ Z)
  (h : ¬ ∃ a b,Nonempty (Merge s t a)∧Nonempty (Merge a r b)):
  (mk s u |>.tensor (mk t v) |>.tensor (mk r w))=blank:=by
 by_cases h':Nonempty (Σ a,Merge s t a)
 · obtain ⟨_,m⟩:=h'
   rw [tensor_mk m,tensor_mk_of_no_merge]
   rintro ⟨_,n⟩
   exact h ⟨_,_,⟨m⟩,⟨n⟩⟩
 · rw [tensor_mk_of_no_merge h',blank_tensor]
@[simp]
lemma ap_associator_hom (x:Token X) (y:Token Y) (z:Token Z):
  ap (α_ _ _ _).hom ((x.tensor y).tensor z)=x.tensor (y.tensor z):=by
 rcases x with _ | ⟨s,u⟩
 · simp
 rcases y with _ | ⟨t,v⟩
 · simp
 rcases z with _ | ⟨r,w⟩
 · simp
 by_cases h : ∃ a b,Nonempty (Merge s t a)∧Nonempty (Merge a r b)
 · obtain ⟨a,b,⟨m⟩,⟨n⟩⟩:=h
   obtain ⟨c,p,q,e⟩:=m.assoc n
   unfold Merge.Square at e
   rw [tensor_mk m,tensor_mk n,tensor_mk p,tensor_mk q,ap_mk]
   congr 1
   rw [← whiskerRight_comp_tensorHom,Category.assoc,Category.assoc,
    associator_naturality,BX.Follow.threeTwo e,whiskerLeft_comp_tensorHom]
 · rw [blank_of_not u v w h,ap_blank]
   have k : ¬ ∃ a b,Nonempty (Merge r t a)∧Nonempty (Merge a s b):=by
    rintro ⟨_,_,⟨m⟩,⟨n⟩⟩
    obtain ⟨_,p,q,_⟩:=m.assoc n
    exact h ⟨_,_,⟨p.flip⟩,⟨q.flip⟩⟩
   rw [← ap_braiding_hom, ← ap_braiding_hom (mk r w), ← ap_whiskerRight,
    blank_of_not w v u k,ap_blank,ap_blank]
@[simp]
lemma ap_associator_inv (x:Token X) (y:Token Y) (z:Token Z):
  ap (α_ _ _ _).inv (x.tensor (y.tensor z))=(x.tensor y).tensor z:=by
 rw [ap_inv_eq_iff,ap_associator_hom]
@[simp]
lemma ap_tensorμ (w:Token W) (x:Token X) (y:Token Y) (z:Token Z):
  ap (tensorμ _ _ _ _) ((w.tensor x).tensor (y.tensor z)) =
   (w.tensor y).tensor (x.tensor z):=by
 simp only [tensorμ,ap_comp,ap_associator_hom,ap_whiskerLeft,ap_associator_inv,
  ap_whiskerRight,ap_braiding_hom]
@[simp]
lemma ap_tensorδ (w:Token W) (x:Token X) (y:Token Y) (z:Token Z):
  ap (tensorδ _ _ _ _) ((w.tensor x).tensor (y.tensor z)) =
   (w.tensor y).tensor (x.tensor z):=by
 simp only [tensorδ,ap_comp,ap_associator_hom,ap_whiskerLeft,ap_associator_inv,
  ap_whiskerRight,ap_braiding_inv]
variable {ι:Type*} {A B:ι → C}
def list (x : ∀ i,Token (A i)):(s:List ι) → Token (tensorList A s)
 | [] => unit
 | i :: s => (x i).tensor (list x s)
@[simp]
lemma ap_tensorList_map (f : ∀ i,A i ⟶ B i) (x : ∀ i,Token (A i)) (s:List ι):
  ap (tensorList.map f s) (list x s)=list (fun i => ap (f i) (x i)) s:=by
 induction s with
 | nil => exact ap_id _
 | cons i s ih =>
   simp only [tensorList.map,tensorList,list,ap_tensorHom,ih]
def pi [Finite ι] (x : ∀ i,Token (A i)):Token (tensorPi A):=
 list x (tensorPi.indices ι)
@[simp]
lemma ap_tensorPi_map [Finite ι] (f : ∀ i,A i ⟶ B i) (x : ∀ i,Token (A i)):
  ap (tensorPi.map f) (pi x)=pi (fun i => ap (f i) (x i)):=
 ap_tensorList_map ..
section Fresh
omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] in
lemma Src.merge_append (h : ∀ a∈s, ∀ b∈t,a.1<b.1):
  Nonempty (Merge s t (s ++ t)):=by
 induction s with
 | nil => exact ⟨(Merge.trivialRight t).flip⟩
 | cons a s ih =>
   simp only [List.mem_cons,forall_eq_or_imp] at h
   obtain ⟨m⟩:=ih h.2
   refine ⟨.left ?_ m⟩
   cases t with
   | nil => trivial
   | cons => exact h.1 _ (by simp)
def Fresh (x:Token X) (lo hi:ℕ):Prop:=
 ∃ s:Src C,(∀ a∈s,lo≤a.1∧a.1<hi) ∧
  ∃ e:s.obj ≅ X,x=mk s e.hom
lemma Fresh.tensor {x:Token X} {y:Token Y} {lo mid hi:ℕ}
  (hx:x.Fresh lo mid) (hy:y.Fresh mid hi)
  (hl : lo ≤ mid) (hr : mid ≤ hi) :
  (x.tensor y).Fresh lo hi:=by
 obtain ⟨s,hs,e,rfl⟩:=hx
 obtain ⟨t,ht,f,rfl⟩:=hy
 obtain ⟨m⟩:=Src.merge_append (s:=s) (t:=t)
  (fun a ha b hb => lt_of_lt_of_le (hs a ha).2 (ht b hb).1)
 refine ⟨_, ?_,m.wire ≪≫ tensorIso e f,tensor_mk m _ _⟩
 intro a ha
 rcases List.mem_append.mp ha with ha | ha
 · exact ⟨(hs a ha).1,lt_of_lt_of_le (hs a ha).2 hr⟩
 · exact ⟨hl.trans (ht a ha).1,(ht a ha).2⟩
end Fresh
variable {P Q:Type*}
def Generates (x:P → Token X):Prop:=
 ∀ lo:ℕ, ∃ hi≥lo, ∃ p:P,(x p).Fresh lo hi
namespace Generates
omit [SymmetricCategory C] in
lemma atom:Generates (fun x:Token X => x):=by
 intro lo
 refine ⟨lo+1,by omega,mk [(lo,X)] (ρ_ X).hom,[(lo,X)], ?_,ρ_ X,rfl⟩
 simp
lemma tensor {x:P → Token X} {y:Q → Token Y}
  (hx:Generates x) (hy:Generates y):
  Generates (fun p:P×Q => (x p.1).tensor (y p.2)):=by
 intro lo
 obtain ⟨mid,hl,p,hp⟩:=hx lo
 obtain ⟨hi,hr,q,hq⟩:=hy mid
 exact ⟨hi,hl.trans hr,(p,q),hp.tensor hq hl hr⟩
variable {R:ι → Type*}
omit [SymmetricCategory C] in
lemma ext {x:P → Token X} (hx:Generates x) {f g:X ⟶ Y}
  (h : ∀ p,ap f (x p)=ap g (x p)):f=g:=by
 obtain ⟨_,_,p,s,_,e,hp⟩:=hx 0
 specialize h p
 simpa [hp] using h
end Generates
end Token
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2.Device
open SharedCat
variable {C:Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable (X:Device C)
namespace Gem
structure Pre where
 A:C
 t:Token A
 x:X.pt A
variable {X}
def setoid:Setoid (Pre X) where
 r p q := ∃ f:p.A ≅ q.A,Token.ap f.hom p.t=q.t∧(Device.act _ f p.x)=q.x
 iseqv:={
  refl:=fun p ↦ ⟨Iso.refl _,by simp⟩
  symm:=by
   rintro p q ⟨f,h,k⟩
   exact ⟨f.symm,by rw [← h]; simp,by rw [← k]; simp⟩
  trans:=by
   rintro p q r ⟨f,h,k⟩ ⟨g,h',k'⟩
   exact ⟨f ≪≫ g,by simp [h,h'],by simp [k,k']⟩
 }
end Gem
def Gem:=Quotient (Gem.setoid (X:=X))
variable {X} {A B D E:C}
def gem (t:Token A) (x:X.pt A):X.Gem:=
 Quotient.mk _ ⟨_,t,x⟩
lemma gem_eq_iff (t:Token A) (x:X.pt A) (u:Token B) (y:X.pt B):
  gem t x=gem u y ↔ ∃ f:A ≅ B,Token.ap f.hom t=u∧(Device.act _ f x)=y:=
 ⟨Quotient.exact,fun h ↦ Quotient.sound h⟩
@[simp] theorem gem_act (f:A ≅ B) (x:X.pt A) (u:Token B):
  gem u ((Device.act _ f x))=gem (Token.ap f.inv u) x:=
 (gem_eq_iff ..).mpr ⟨f.symm,rfl,by simp⟩
instance:Mul X.Gem where
 mul:=Quotient.lift₂
  (fun (p q:Gem.Pre X) ↦ gem (p.t.tensor q.t) ((Device.ten _ p.x q.x))) (by
   rintro p p' q q' ⟨f,h,k⟩ ⟨g,h',k'⟩
   rw [gem_eq_iff]
   exact ⟨f ⊗ᵢ g,by simp [h,h'],by simp [k,k']⟩)
@[simp] theorem gem_tensor (t:Token A) (u:Token B) (x:X.pt A) (y:X.pt B):
  gem (t.tensor u) ((Device.ten _ x y))=gem t x*gem u y:=rfl
lemma gem_ind {motive:X.Gem → Prop} (z:X.Gem)
  (mk : ∀ {A} (t:Token A) (x:X.pt A),motive (gem t x)):motive z:=
 Quotient.inductionOn z (fun p ↦ mk p.t p.x)
instance:CommSemigroup X.Gem where
 mul_assoc x y z:=by
  cases x using gem_ind; cases y using gem_ind; cases z using gem_ind
  simp_rw [← gem_tensor]
  rw [gem_eq_iff]
  exact ⟨α_ _ _ _,by simp⟩
 mul_comm x y:=by
  cases x using gem_ind; cases y using gem_ind
  rw [←gem_tensor,←gem_tensor,gem_eq_iff]
  exact ⟨β_ _ _,by simp⟩
lemma gem_inj {t:Token A} {lo hi} (ht:t.Fresh lo hi):
  Function.Injective (fun x:X.pt A ↦ gem t x):=by
 intro x y h
 obtain ⟨f,a,b⟩:=(gem_eq_iff ..).mp h
 obtain ⟨s,_,e,rfl⟩:=ht
 have g:f=Iso.refl _:=by
  ext
  rw [← cancel_epi e.hom]
  simpa using a
 simpa [g] using b
lemma gem_test {x y:X.pt A} {P:Type*} {t:P → Token A} (h:Token.Generates t)
  (eqs : ∀ p,gem (t p) x=gem (t p) y):x=y:=by
 obtain ⟨_,_,p,hp⟩:=h 0
 exact gem_inj hp (eqs p)
@[simp] theorem ap_shuffle4 (a:Token A) (b:Token B) (d:Token D) (e:Token E):
  Token.ap (shuffle4 A B D E).hom ((a.tensor b).tensor (d.tensor e)) =
   (a.tensor d).tensor (b.tensor e):=by simp [shuffle4]
@[simp] theorem ap_shuffle4_inv (a:Token A) (b:Token B) (d:Token D) (e:Token E):
  Token.ap (shuffle4 A B D E).inv ((a.tensor d).tensor (b.tensor e)) =
   (a.tensor b).tensor (d.tensor e):=by simp [shuffle4]
@[simp] theorem ap_flipSnd (a a':Token A) (b b':Token B):
  Token.ap (flipSnd A B).hom ((a.tensor b).tensor (a'.tensor b')) =
   (a.tensor b').tensor (a'.tensor b):=by simp [flipSnd]
@[simp] theorem ap_flipSnd_inv (a a':Token A) (b b':Token B):
  Token.ap (flipSnd A B).inv ((a.tensor b).tensor (a'.tensor b')) =
   (a.tensor b').tensor (a'.tensor b):=by simp [flipSnd]
lemma swap_iff_gem (x:X.pt (A ⊗ B)):
  Swap x ↔ ∀ (a a':Token A) (b b':Token B),
   gem (a.tensor b') x*gem (a'.tensor b) x =
    gem (a.tensor b) x*gem (a'.tensor b') x:=by
 unfold Swap
 constructor
 · intro h a a' b b'
   simpa using congrArg (gem ((a.tensor b).tensor (a'.tensor b'))) h
 · intro h
   refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
   rintro ⟨⟨a,b⟩,⟨a',b'⟩⟩
   simpa using h a a' b b'
namespace Coherent
variable {c:X.Family}
end Coherent
example (x:X.pt (A ⊗ B)) (y:X.pt (D ⊗ E)):
  (Device.act _ (_ ◁ᵢ β_ B E) ((Device.act _ (shuffle4 ..) (((Device.ten _ x y)))))) =
   (Device.act _ (((β_ D A) ▷ᵢ _)) ((Device.act _ (shuffle4 ..) (((Device.ten _ y x)))))):=by
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
 simp
 ac_rfl
end CurveBSD.BSD.H2.Device
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory
variable {A:Arith} {X:A.C}
abbrev cutGrade (L U:Cut X):A.C:=(sat L).grade (sat U)
def cutGradeOut (L U:Cut X) (Q:Cut (cutGrade L U)):Cut X:=
 pullCut (sat L).proj (pushCut ((sat L).gradeι (sat U)) Q)
def cutGradeIn (L U P:Cut X):Cut (cutGrade L U):=
 pullCut ((sat L).gradeι (sat U)) (pushCut (sat L).proj P)
end CurveBSD.BSD.P2.H
end
namespace CurveBSD.BSD.Bound
section
variable {α β:Type*} {u v f g:α → ℝ}
namespace Growth
variable (P Q:Growth) (x c:ℝ)
lemma ext {P Q:Growth} (h : ∀ x,P x=Q x):P=Q:=by
 cases P
 cases Q
 congr
 exact funext h
def const (c:ℝ):Growth where
 toFun _ := |c|
 nonneg' _:=by positivity
 mono' _ _ _:=le_rfl
 power':=by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt |c| (show (1:ℝ)<2 by norm_num)
  exact ⟨n,fun x hx => hn.le.trans (by gcongr; linarith)⟩
def id:Growth where
 toFun x:=max 0 x
 nonneg' _:=le_max_left _ _
 mono' _ _ h:=by dsimp; gcongr
 power':=⟨1,fun x hx => by rw [pow_one,max_eq_right hx]; linarith⟩
instance:Add Growth:=⟨fun P Q => {
 toFun:=fun x => P x+Q x
 nonneg':=fun x => add_nonneg (P.nonneg x) (Q.nonneg x)
 mono':=fun _ _ h => add_le_add (P.mono h) (Q.mono h)
 power':=by
  obtain ⟨n,hn⟩:=P.power
  obtain ⟨m,hm⟩:=Q.power
  refine ⟨1+max n m,fun x hx => ?_⟩
  rw [pow_add,pow_one]
  calc
   _≤(2+x)^n+(2+x)^m:=add_le_add (hn x hx) (hm x hx)
   _≤(2+x)^(max n m)+(2+x)^(max n m):=by gcongr <;> grind
   _≤_:=by rw [← two_mul]; gcongr; linarith
}⟩
instance:Mul Growth:=⟨fun P Q => {
 toFun:=fun x => P x*Q x
 nonneg':=fun x => mul_nonneg (P.nonneg x) (Q.nonneg x)
 mono':=fun x y h => mul_le_mul (P.mono h) (Q.mono h) (Q.nonneg x) (P.nonneg y)
 power':=by
  obtain ⟨n,hn⟩:=P.power
  obtain ⟨m,hm⟩:=Q.power
  refine ⟨n+m,fun x hx => ?_⟩
  rw [pow_add]
  exact mul_le_mul (hn x hx) (hm x hx) (Q.nonneg x) (by positivity)
}⟩
instance:Pow Growth ℕ:=⟨fun P k => {
 toFun:=fun x => P x^k
 nonneg':=fun x => pow_nonneg (P.nonneg x) k
 mono':=fun x y h => pow_le_pow_left₀ (P.nonneg x) (P.mono h) k
 power':=by
  obtain ⟨n,hn⟩:=P.power
  refine ⟨n*k,fun x hx => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (P.nonneg x) (hn x hx) k
}⟩
@[simp] theorem add_apply:(P+Q) x=P x+Q x:=rfl
@[simp] theorem mul_apply:(P*Q) x=P x*Q x:=rfl
@[simp] theorem pow_apply (n:ℕ):(P^n) x=P x^n:=rfl
@[simp] theorem const_apply:const c x = |c| := rfl
@[simp] theorem id_apply:id x=max 0 x:=rfl
instance {n:ℕ}:OfNat Growth n:=⟨const n⟩
@[simp] theorem zero_apply:(0:Growth) x=0:=by
 change |((0:ℕ):ℝ)| = _
 simp
@[simp] theorem one_apply:(1:Growth) x=1:=by
 change |((1:ℕ):ℝ)| = _
 simp
@[simp] theorem ofNat_apply (n:ℕ) [n.AtLeastTwo]:
  (OfNat.ofNat n:Growth) x=OfNat.ofNat n:=abs_of_nonneg (by positivity)
@[simp] theorem two_apply:(2:Growth) x=2:=ofNat_apply x 2
def comp (P Q:Growth):Growth where
 toFun x:=P (Q x)
 nonneg' _:=P.nonneg _
 mono':=P.mono.comp Q.mono
 power':=by
  obtain ⟨n,hn⟩:=P.power
  obtain ⟨m,hm⟩:=((2+Q)^n).power
  refine ⟨m,fun x hx => (hn _ (Q.nonneg x)).trans ?_⟩
  simpa using hm x hx
@[simp] theorem comp_apply:(P.comp Q) x=P (Q x):=rfl
end Growth
@[simp] theorem ell_zero:ell 0=0:=by simp [ell]
@[simp] theorem ell_abs (x:ℝ):ell |x| = ell x:=by simp [ell]
@[simp] theorem ell_neg (x:ℝ):ell (-x)=ell x:=by simp [ell]
@[simp] theorem ell_le_iff {x y:ℝ}:ell x≤ell y ↔ |x| ≤ |y| := by
 rw [← Real.exp_le_exp,exp_ell,exp_ell,add_le_add_iff_left]
lemma ell_le (x:ℝ):ell x ≤ |x| := by
 rw [← Real.exp_le_exp,exp_ell]
 linarith [Real.add_one_le_exp |x|]
lemma ell_add (x y:ℝ):ell (x+y)≤ell x+ell y:=by
 rw [← Real.exp_le_exp,Real.exp_add,exp_ell,exp_ell,exp_ell]
 nlinarith [abs_add_le x y,abs_nonneg x,abs_nonneg y]
lemma ell_mul (x y:ℝ):ell (x*y)≤ell x+ell y:=by
 rw [← Real.exp_le_exp,Real.exp_add,exp_ell,exp_ell,exp_ell,abs_mul]
 linarith [abs_nonneg x,abs_nonneg y]
lemma Growth.ell_le (P:Growth):
  ∃ C:ℝ,0≤C ∧ ∀ x,ell (P x)≤C*(1+ell x):=by
 obtain ⟨n,hn⟩:=(1+P).power
 refine ⟨n,by positivity,fun x => ?_⟩
 rw [← Real.exp_le_exp,exp_ell,abs_of_nonneg (P.nonneg x),Real.exp_nat_mul,
  Real.exp_add,exp_ell]
 calc
  _≤1+P |x| := add_le_add le_rfl (P.mono (le_abs_self x))
  _≤_:=by
   specialize hn |x| (abs_nonneg x)
   rw [Growth.add_apply,Growth.one_apply] at hn
   apply hn.trans
   gcongr
   nlinarith [Real.add_one_le_exp 1,abs_nonneg x]
end
section
variable {α β:Type*} {u v f g:α → ℝ}
lemma Lin.const (u:α → ℝ) (c:ℝ):Lin u (fun _ => c):=
 ⟨|c|, by positivity,fun i => by nlinarith [abs_nonneg c,abs_nonneg (u i)]⟩
lemma Lin.poly (h:Lin u f):Poly u f:=by
 obtain ⟨C,hC,H⟩:=h
 exact ⟨Growth.const C*(1+Growth.id),fun i => by simpa [abs_of_nonneg hC] using H i⟩
lemma Poly.expLin (h:Poly u f):ExpLin u f:=by
 obtain ⟨P,H⟩:=h
 obtain ⟨C,hC,h⟩:=P.ell_le
 refine ⟨C,hC,fun i => ?_⟩
 rw [abs_of_nonneg (ell_nonneg _)]
 calc
  _≤ell (P |u i|):=ell_le_iff.mpr ((H i).trans (le_abs_self _))
  _≤C*(1+ell (u i)):=by simpa using h |u i|
  _≤_:=by gcongr; exact ell_le _
lemma Lin.expLin (h:Lin u f):ExpLin u f:=h.poly.expLin
lemma Lin.comp (h:Lin u f) (r:β → α):Lin (fun j => u (r j)) (fun j => f (r j)):=by
 obtain ⟨C,hC,H⟩:=h
 exact ⟨C,hC,fun j => H (r j)⟩
lemma Lin.trans (h:Lin u f) (k:Lin f g):Lin u g:=by
 obtain ⟨a,ha,h⟩:=h
 obtain ⟨b,hb,k⟩:=k
 refine ⟨b*(1+a),by positivity,fun i => (k i).trans ?_⟩
 rw [mul_assoc]
 gcongr ?_ * ?_
 linarith [h i,abs_nonneg (u i)]
lemma Lin.of_le (h:Lin u f) (h' : ∀ i, |g i| ≤ |f i|):Lin u g:=
 h.trans ⟨1,by norm_num,fun i => by linarith [h' i]⟩
lemma Lin.add (h:Lin u f) (k:Lin u g):Lin u (fun i => f i+g i):=by
 obtain ⟨a,ha,h⟩:=h
 obtain ⟨b,hb,k⟩:=k
 refine ⟨a+b,by positivity,fun i => ?_⟩
 rw [add_mul]
 exact (abs_add_le _ _).trans (add_le_add (h i) (k i))
lemma ExpLin.const (u:α → ℝ) (c:ℝ):ExpLin u (fun _ => c):=(Lin.const u c).expLin
lemma ExpLin.mono (h:ExpLin v f) (k:Lin u v):ExpLin u f:=k.trans h
lemma ExpLin.comp (h:ExpLin u f) (r:β → α):
  ExpLin (fun j => u (r j)) (fun j => f (r j)):=Lin.comp h r
lemma ExpLin.of_le (h:ExpLin u f) (k : ∀ i, |g i| ≤ |f i|):ExpLin u g:=by
 apply Lin.of_le h
 simpa only [abs_of_nonneg (ell_nonneg _),ell_le_iff] using k
lemma ExpLin.add (h:ExpLin u f) (k:ExpLin u g):ExpLin u (fun i => f i+g i):=by
 apply (Lin.add h k).of_le
 intro i
 rw [abs_of_nonneg (ell_nonneg _)]
 exact (ell_add _ _).trans (le_abs_self _)
lemma ExpLin.mul (h:ExpLin u f) (k:ExpLin u g):ExpLin u (fun i => f i*g i):=by
 apply (Lin.add h k).of_le
 intro i
 rw [abs_of_nonneg (ell_nonneg _)]
 exact (ell_mul _ _).trans (le_abs_self _)
namespace Lin
end Lin
namespace Poly
end Poly
namespace ExpLin
lemma congr (h:ExpLin u f) (k : ∀ i,f i=g i):ExpLin u g:=funext k ▸ h
lemma of_le' (h:ExpLin u f) (k : ∀ i, |g i| ≤ f i):ExpLin u g:=
 h.of_le fun i => (k i).trans (le_abs_self _)
lemma neg (h:ExpLin u f):ExpLin u (fun i => -f i):=h.of_le (by simp)
lemma sub (h:ExpLin u f) (k:ExpLin u g):ExpLin u (fun i => f i-g i):=h.add k.neg
lemma abs (h:ExpLin u f):ExpLin u (fun i => |f i|):=h.of_le (by simp)
lemma max (h:ExpLin u f) (k:ExpLin u g):ExpLin u (fun i => max (f i) (g i)):=by
 apply (h.abs.add k.abs).of_le'
 intro i; rcases max_choice (f i) (g i) with e|e <;> rw [e] <;> simp
lemma min (h:ExpLin u f) (k:ExpLin u g):ExpLin u (fun i => min (f i) (g i)):=by
 apply (h.abs.add k.abs).of_le'
 intro i; rcases min_choice (f i) (g i) with e|e <;> rw [e] <;> simp
lemma ite (p:α → Prop) [DecidablePred p] (h:ExpLin u f) (k:ExpLin u g):
  ExpLin u (fun i => if p i then f i else g i):=by
 apply (h.abs.add k.abs).of_le'; intro i; split <;> simp
lemma pow (h:ExpLin u f) (n:ℕ):ExpLin u (fun i => f i^n):=by
 induction n with
 | zero => simpa using const u 1
 | succ n ih => simpa only [pow_succ] using ih.mul h
end ExpLin
namespace Moderate
end Moderate
end
end CurveBSD.BSD.Bound
end
