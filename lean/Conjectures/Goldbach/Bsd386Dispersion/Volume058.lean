import Conjectures.Goldbach.Bsd386Dispersion.Volume041
import Conjectures.Goldbach.Bsd386Dispersion.Volume054
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Substitution
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R A B C D:Type} [CommRing R] [CommRing A] [CommRing B]
 [CommRing C] [CommRing D]
 {X:Sch R} {f:R →+* A}
 {p:A →+* C}
namespace Sch
section Descent
variable {P:Type} [CommRing P]
variable [Smooth X.scheme.hom]
lemma adjust_sqZero {i:A →+* B} (hi:Function.Surjective i)
  {p:B →+* C} (s:SqZero (p.comp i))
  (x:X.pt f) (y:X.pt (i.comp f))
  (e:X.map p rfl y=X.map (p.comp i) rfl x):
  ∃ z:X.pt f,X.map i rfl z=y:=by
 have s':SqZero p:=by
  refine ⟨fun c => ?_,fun {a b} ha hb => ?_⟩
  · obtain ⟨t,h⟩:=s.surj c
    exact ⟨i t,h⟩
  · obtain ⟨a,rfl⟩:=hi a
    obtain ⟨b,rfl⟩:=hi b
    rw [← map_mul,s.sq ha hb,map_zero]
 let L:RingHom.ker (p.comp i) →ₛₗ[i] RingHom.ker p:=
  { toFun:=fun a => ⟨i a,a.property⟩
    map_add':=fun _ _ => Subtype.ext (map_add i _ _)
    map_smul':=fun _ _ => Subtype.ext (map_mul i _ _) }
 have hL:Function.Surjective L:=by
  rintro ⟨b,hb⟩
  obtain ⟨a,rfl⟩:=hi b
  exact ⟨⟨a,hb⟩,rfl⟩
 obtain ⟨v,rfl⟩:=(Split.range_realize (x:=X.map i rfl x)
  s'.ker_sq s' rfl rfl y).mpr (by rw [X.map_map,e])
 obtain ⟨w,rfl⟩:=X.surjective_split_map i rfl rfl L hL v
 exact ⟨_,Split.map_realize s.ker_sq s'.ker_sq i rfl rfl L (fun _ => rfl) w⟩
lemma lift_of_larger {u:A →+* P} (hinj:Function.Injective u)
  {q:P →+* C} (s:SqZero q)
  (hp:Function.Surjective p) (e:q.comp u=p)
  (x:X.pt (p.comp f)) (y:X.pt (u.comp f))
  (hy:X.map q (congrArg (·.comp f) e) y=x):
  ∃ z:X.pt f,X.map p rfl z=x:=by
 subst p
 let I:Ideal P:=
  { carrier:={b | q b=0∧b∈u.range}
    , zero_mem':=⟨map_zero _,u.range.zero_mem⟩
    , add_mem':=by
       rintro _ _ ⟨h₁,h₂⟩ ⟨k₁,k₂⟩
       exact ⟨by rw [map_add,h₁,k₁,add_zero],u.range.add_mem h₂ k₂⟩
    , smul_mem':=by
       rintro a b ⟨h₁,h₂⟩
       refine ⟨by rw [smul_eq_mul,map_mul,h₁,mul_zero], ?_⟩
       obtain ⟨a',ha⟩:=hp (q a)
       have t:=s.sq (x:=u a'-a) (by rw [map_sub]; exact sub_eq_zero.mpr ha) h₁
       rw [sub_mul,sub_eq_zero] at t
       rw [smul_eq_mul, ← t]
       exact u.range.mul_mem ⟨_,rfl⟩ h₂ }
 let i:=Ideal.Quotient.mk I
 let d:=Ideal.Quotient.lift I q (fun _ h => h.1)
 let j:=(q.comp u).liftOfSurjective hp ⟨i.comp u,fun a h =>
  Ideal.Quotient.eq_zero_iff_mem.mpr ⟨h,_,rfl⟩⟩
 have hj:j.comp (q.comp u)=i.comp u:=RingHom.liftOfSurjective_comp ..
 have hj':j.comp ((q.comp u).comp f)=i.comp (u.comp f):=congrArg (·.comp f) hj
 have hd:d.comp j = .id _:=by
  ext b
  obtain ⟨a,rfl⟩:=hp b
  rw [RingHom.comp_apply, ← RingHom.comp_apply j,hj]
  rfl
 have hi:NilSurj i:=
  ⟨Ideal.Quotient.mk_surjective,fun h =>
   s.nilSurj.nil (Ideal.Quotient.eq_zero_iff_mem.mp h).1⟩
 have sq:SetPullback (q.comp u) u j i:=by
  refine ⟨RingHom.congr_fun hj,fun _ e => hinj e, ?_⟩
  intro c b h
  have e:c=q b:=(RingHom.congr_fun hd c).symm.trans (congrArg d h)
  obtain ⟨a,rfl⟩:=hp c
  have k:i (b-u a)=0:=by rw [map_sub, ← h, ← RingHom.comp_apply,hj]; exact sub_self _
  obtain ⟨-,t,ht⟩:=Ideal.Quotient.eq_zero_iff_mem.mp k
  have ht':u (t+a)=b:=by rw [map_add,ht,sub_add_cancel]
  exact ⟨_,(congrArg q ht').trans e.symm,ht'⟩
 obtain ⟨y',hy'⟩:=adjust_sqZero (p:=d) hi.surj s y (X.map j hj' x)
  (((X.map_map_eq hd x).trans (X.map_id x)).trans hy.symm)
 obtain ⟨z,hz,-⟩:=(setPullback sq hi (f:=f) rfl rfl hj' rfl).lift x y' hy'.symm
 exact ⟨z,hz⟩
lemma lift_via_pullback {i:A →+* B} {j:C →+* D} {r:B →+* D}
  (s:SqZero r) (hi:Function.Injective i)
  (hp:Function.Surjective p) (e:r.comp i=j.comp p)
  (x:X.pt (p.comp f)) (z:X.pt (i.comp f))
  (hz:X.map r (congrArg (·.comp f) e) z=X.map j rfl x):
  ∃ y:X.pt f,X.map p rfl y=x:=by
 let P:=RingHom.eqLocus (j.comp (RingHom.fst C B)) (r.comp (RingHom.snd C B))
 let q:=(RingHom.fst C B).comp P.subtype
 let v:=(RingHom.snd C B).comp P.subtype
 have sq:SetPullback q v j r:=
  ⟨fun a => a.property,fun h k => Subtype.ext (Prod.ext h k),
   fun a b h => ⟨⟨(a,b),h⟩,rfl,rfl⟩⟩
 have s':SqZero q:=by
  refine ⟨(sq.nilSurj s.nilSurj).surj, ?_⟩
  intro a b ha hb
  apply sq.ext
  · rw [map_mul,ha,zero_mul,map_zero]
  · rw [map_mul,map_zero]
    exact s.sq (by rw [← sq.comm,ha,map_zero]) (by rw [← sq.comm,hb,map_zero])
 let u:=(p.prod i).codRestrict P (RingHom.congr_fun e.symm)
 obtain ⟨y,hy,-⟩:=(setPullback sq s.nilSurj (f:=u.comp f) rfl rfl rfl _).lift x z hz.symm
 exact lift_of_larger (u:=u) (fun _ _ h => hi (congrArg v h)) s' hp rfl x y hy
end Descent
end Sch
open BasicLoc
variable {I:Type}
lemma BasicCover.finite {s:I → A} (h:BasicCover s):
  ∃ t:Finset I,BasicCover fun i:t => s i:=by
 let U (i:I):Set (PrimeSpectrum A):=PrimeSpectrum.basicOpen (s i)
 have hc:Set.univ ⊆ ⋃ i,U i:=by
  intro x _
  rw [Set.mem_iUnion]
  exact h x
 obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover U
  (fun i => (PrimeSpectrum.basicOpen (s i)).isOpen) hc
 refine ⟨t,fun x => ?_⟩
 have hx:=ht (Set.mem_univ x)
 rw [Set.mem_iUnion₂] at hx
 obtain ⟨i,hi,hx⟩:=hx
 exact ⟨⟨i,hi⟩,hx⟩
lemma BasicCover.injective {s:I → A} (h:BasicCover s):
  Function.Injective (RingHom.pi fun i => loc (s i)):=by
 intro x y e
 exact congrFun (Sch.ext_loc (X:=Sch.affineSpace A Unit) (f := .id A) h
  (x:=fun _ => x) (y:=fun _ => y) (fun i => funext fun _ => congrFun e i)) ()
namespace Sch
variable [Smooth X.scheme.hom]
lemma lift_via_cover [Finite I] {s:I → A} (hs:BasicCover s)
  (h:SqZero p) (x:X.pt (p.comp f))
  (y : ∀ k,X.pt ((loc (s k)).comp f))
  (hy : ∀ k,X.map _ (mapBase_loc (p:=p) rfl rfl) (y k)=X.atLoc _ x):
  ∃ z:X.pt f,X.map p rfl z=x:=by
 let i:=RingHom.pi fun k => loc (s k)
 let j:=RingHom.pi fun k => loc (p (s k))
 let r:=RingHom.pi fun k => (BasicLoc.map (s:=s k) p rfl).comp (Pi.evalRingHom _ k)
 have hr:SqZero r:=by
  refine ⟨?_,fun {a b} ha hb => funext fun k =>
   (h.locMap (s:=s k) rfl).sq (x:=a k) (y:=b k) (congrFun ha k) (congrFun hb k)⟩
  intro a
  choose b hb using fun k => (h.locMap rfl).surj (a k)
  exact ⟨b,funext hb⟩
 have e:r.comp i=j.comp p:=
  RingHom.ext fun _ => funext fun k => BasicLoc.map_loc (s:=s k) (p:=p) rfl _
 obtain ⟨z,hz⟩:=(X.ptPi_bijective _).2 y
 apply lift_via_pullback hr hs.injective h.surj e x z
 apply (X.ptPi_bijective (fun k => (loc (p (s k))).comp (p.comp f))).1
 funext k
 dsimp only at hz ⊢
 erw [X.map_map,X.map_map]
 have hk:=hy k
 erw [← hz,X.map_map] at hk
 exact hk
lemma lift_sq (h:SqZero p) (x:X.pt (p.comp f)):
  ∃ z:X.pt f,X.map p rfl z=x:=by
 choose s hs y hy using exists_local_lift_sq (f:=f) h rfl x
 have cov:BasicCover s:=fun m => ⟨m,hs m⟩
 obtain ⟨t,ht⟩:=cov.finite
 exact lift_via_cover ht h x (fun j => y j.val) (fun j => hy j.val)
lemma lift_nil (hp:Function.Surjective p) (h:IsNilpotent (RingHom.ker p))
  (x:X.pt (p.comp f)) : ∃ z:X.pt f,X.map p rfl z=x:=by
 obtain ⟨n,hn⟩:=h
 induction n using Nat.strong_induction_on generalizing C with
 | ind n ih =>
   let I:=RingHom.ker p
   by_cases hn':n≤2
   · have hz:I^2=⊥:=le_bot_iff.mp ((Ideal.pow_le_pow_right hn').trans hn.le)
     apply lift_sq ⟨hp,?_⟩ x
     intro a b ha hb
     rw [← Ideal.mem_bot, ← hz,pow_two]
     exact Ideal.mul_mem_mul ha hb
   let i:=Ideal.Quotient.mk (I^2)
   let j:=Ideal.Quotient.lift (I^2) p (fun _ e => show _∈I from Ideal.pow_le_self (by decide) e)
   have hj:SqZero j:=by
    refine ⟨fun c => by obtain ⟨a,h⟩:=hp c; exact ⟨i a,h⟩, ?_⟩
    intro a b ha hb
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective b
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,pow_two]
    exact Ideal.mul_mem_mul ha hb
   obtain ⟨y,hy⟩:=lift_sq hj (f:=i.comp f) x
   obtain ⟨z,hz⟩:=ih (n-1) (by omega) Ideal.Quotient.mk_surjective y (by
    rw [Ideal.mk_ker, ← pow_mul]
    exact le_bot_iff.mp ((Ideal.pow_le_pow_right (by omega:n≤2*(n-1))).trans hn.le))
   refine ⟨z,?_⟩
   rw [← hz,X.map_map] at hy
   exact hy
end Sch
namespace Arch.Impl
lemma smoothLiftSection {B C:CommRingCat.{0}} (i:B ⟶ C)
  (hi:Function.Surjective i.hom)
  (hn:IsNilpotent (RingHom.ker i.hom))
  {X:Scheme.{0}} (p:X ⟶ Spec B) [Smooth p]
  (x:Spec C ⟶ X) (h:x ≫ p=Spec.map i):
  ∃ z:Spec B ⟶ X,Spec.map i ≫ z=x∧z ≫ p=𝟙 _:=by
 obtain ⟨Y,e,he⟩:=Sch.exists_with_scheme (R:=B) X p
 have:Smooth Y.scheme.hom:=by rw [← he]; infer_instance
 obtain ⟨y,hy⟩:=Sch.exists_probe_of_over (X:=Y) (f:=i.hom) (x ≫ e.inv)
  (by rw [← he,Category.assoc,e.inv_hom_id_assoc]; exact h)
 obtain ⟨z,hz⟩:=Sch.lift_nil hi hn (f := .id B) y
 refine ⟨Y.probe z ≫ e.hom, ?_, ?_⟩
 · change spMap i.hom ≫ _=_
   rw [← Category.assoc, ← Sch.probe_map i.hom rfl,hz,hy,
    Category.assoc,e.inv_hom_id,Category.comp_id]
 · rw [Category.assoc,he,Sch.probe_over,spMap_id]
end Arch.Impl
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits AlgebraicGeometry
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace Arch
section
variable {A B C:CommRingCat.{0}} (i:B ⟶ C)
 (hi:Function.Surjective i.hom)
 (hn:IsNilpotent (RingHom.ker i.hom))
include hi hn
variable {X Y:Scheme.{0}}
lemma smoothLiftSection (p:X ⟶ Spec B) [Smooth p]
  (x:Spec C ⟶ X) (h:x ≫ p=Spec.map i):
  ∃ z:Spec B ⟶ X,Spec.map i ≫ z=x∧z ≫ p=𝟙 _:=by
 exact Impl.smoothLiftSection i hi hn p x h
lemma smoothLift (p:X ⟶ Y) [Smooth p]
  (x:Spec C ⟶ X) (y:Spec B ⟶ Y) (h:x ≫ p=Spec.map i ≫ y):
  ∃ z:Spec B ⟶ X,Spec.map i ≫ z=x∧z ≫ p=y:=by
 obtain ⟨z,hz,hy⟩:=smoothLiftSection i hi hn (pullback.snd p y)
  (pullback.lift _ _ h) (pullback.lift_snd _ _ _)
 refine ⟨z ≫ pullback.fst p y, ?_, ?_⟩
 · rw [← Category.assoc,hz,pullback.lift_fst]
 · rw [Category.assoc,pullback.condition, ← Category.assoc,hy,Category.id_comp]
end
end Arch
namespace Sch
variable {X Y:Sch R} {f:R →+* S} {g:R →+* T}
lemma surjective_map_nilpotent (X:Sch R) [Smooth X.scheme.hom]
  (i:S →+* T) (e:i.comp f=g)
  (hi:Function.Surjective i) (hn:IsNilpotent (RingHom.ker i)):
  Function.Surjective (X.map i e):=by
 intro x
 obtain ⟨z,hz,hy⟩:=Arch.smoothLift (CommRingCat.ofHom i) hi hn X.scheme.hom
  (X.model.equiv g x).left (spMap f)
  ((Over.w (X.model.equiv g x)).trans (Over.w (spOverMap i e)).symm)
 let z':spOver f ⟶ X.scheme:=Over.homMk z hy
 refine ⟨(X.model.equiv f).symm z',(X.model.equiv g).injective ?_⟩
 rw [X.model.naturality,Equiv.apply_symm_apply]
 ext1
 exact hz
end Sch
namespace GS
variable {G H:GS R} {f:R →+* S} {g:R →+* T}
lemma surjective_map_nilpotent (G:GS R) [G.IsSmooth]
  (i:S →+* T) (e:i.comp f=g)
  (hi:Function.Surjective i) (hn:IsNilpotent (RingHom.ker i)):
  Function.Surjective (G.map i e):=
 have:Smooth G.space.scheme.hom:=inferInstanceAs (Smooth G.scheme.hom)
 Sch.surjective_map_nilpotent G.space i e hi hn
end GS
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Rx
open Filter
variable {ι:Type*}
section Laws
variable {P Q:Rx} {F K:Level}
namespace Pinned
@[simp] lemma zero:(0:Rx).Pinned:=by constructor <;> simp
lemma transpose (hp:P.Pinned):P.transpose.Pinned:=
 ⟨hp.y,hp.x⟩
lemma add (hp:P.Pinned) (hq:Q.Pinned):
  (P+Q).Pinned:=
 ⟨hp.x.add hq.x,hp.y.add hq.y⟩
lemma inf (hp:P.Pinned) (hq:Q.Pinned):
  (P⊓Q).Pinned:=
 ⟨hp.x.inf hq.x,hp.y.inf hq.y⟩
lemma sup (hp:P.Pinned) (hq:Q.Pinned):
  (P⊔Q).Pinned:=
 ⟨hp.x.sup hq.x,hp.y.sup hq.y⟩
end Pinned
@[simp] lemma pinned_transpose:
  P.transpose.Pinned ↔ P.Pinned:=
 ⟨fun h => by simpa only [transpose_transpose] using h.transpose,Pinned.transpose⟩
namespace AtLevel
@[simp] lemma zero:(0:Rx).AtLevel F:=by constructor <;> simp
lemma transpose (hp:P.AtLevel F):P.transpose.AtLevel F:=
 ⟨hp.seam.transpose,hp.y,hp.x⟩
lemma add (hp:P.AtLevel F) (hq:Q.AtLevel F):
  (P+Q).AtLevel F:=
 ⟨hp.seam.add hq.seam,hp.x.add hq.x,hp.y.add hq.y⟩
lemma smul (hp:P.AtLevel F) (r:ℝ):
  (r•P).AtLevel F:=
 ⟨hp.seam.smul r,hp.x.smul r,hp.y.smul r⟩
lemma inf (hp:P.AtLevel F) (hq:Q.AtLevel F):
  (P⊓Q).AtLevel F:=
 ⟨hp.seam.inf hq.seam,hp.x.inf hq.x,hp.y.inf hq.y⟩
end AtLevel
@[simp] lemma atLevel_transpose:
  P.transpose.AtLevel F ↔ P.AtLevel F:=
 ⟨fun h => by simpa only [transpose_transpose] using h.transpose,AtLevel.transpose⟩
end Laws
variable (P Q:Rx)
@[simp] lemma transpose_zero:
  (0:Rx).transpose=0:=
 Rx.ext (Profile.transpose_zero) rfl rfl
@[simp] lemma transpose_add:
  (P+Q).transpose=P.transpose+Q.transpose:=
 Rx.ext (Profile.transpose_add ..) rfl rfl
@[simp] lemma transpose_neg:
  (-P).transpose = -P.transpose:=
 Rx.ext (Profile.transpose_neg ..) rfl rfl
@[simp] lemma transpose_sub:
  (P-Q).transpose=P.transpose-Q.transpose:=
 Rx.ext (Profile.transpose_sub ..) rfl rfl
@[simp] lemma transpose_smul (r:ℝ):
  (r•P).transpose=r•P.transpose:=
 Rx.ext (Profile.transpose_smul ..) rfl rfl
@[simp] lemma transpose_nsmul (n:ℕ):
  (n•P).transpose=n•P.transpose:=
 Rx.ext (Profile.transpose_nsmul ..) rfl rfl
@[simp] lemma transpose_zsmul (n:ℤ):
  (n•P).transpose=n•P.transpose:=
 Rx.ext (Profile.transpose_zsmul ..) rfl rfl
@[simp] lemma transpose_inf:
  (P⊓Q).transpose=P.transpose⊓Q.transpose:=
 Rx.ext (Profile.transpose_inf ..) rfl rfl
@[simp] lemma transpose_sup:
  (P⊔Q).transpose=P.transpose⊔Q.transpose:=
 Rx.ext (Profile.transpose_sup ..) rfl rfl
@[simp] lemma transpose_abs:
  (|P|).transpose = |P.transpose| :=
 Rx.ext (Profile.transpose_abs ..) rfl rfl
@[simp] lemma transpose_posPart:
  (P⁺).transpose=P.transpose⁺ :=
 Rx.ext (Profile.transpose_posPart ..) rfl rfl
@[simp] lemma transpose_negPart:
  (P⁻).transpose=P.transpose⁻:=
 Rx.ext (Profile.transpose_negPart ..) rfl rfl
@[simp] lemma transpose_le_transpose:P.transpose≤Q.transpose ↔ P≤Q:=by
 simp [le_iff,and_comm]
@[simp] lemma transpose_nonneg:0≤P.transpose ↔ 0≤P:=by
 simpa only [transpose_zero] using transpose_le_transpose 0 P
def transposeEquiv:Rx ≃+o Rx where
 toFun:=transpose
 invFun:=transpose
 left_inv:=transpose_transpose
 right_inv:=transpose_transpose
 map_add':=transpose_add
 map_le_map_iff':=transpose_le_transpose ..
@[simp] lemma transpose_sum (s:Finset ι) (f:ι → Rx):
  (∑ i∈s,f i).transpose = ∑ i∈s,(f i).transpose:=
 map_sum transposeEquiv _ _
def muLinear:Rx →ₗ[ℝ] ℝ:=
 Profile.muLinear.comp seamLinear+Pole.widthLinear.comp xLinear
@[simp] lemma muLinear_apply:muLinear P=P.mu:=rfl
@[simp] lemma mu_zero:
  mu (0)=0:=
 map_zero muLinear
@[simp] lemma mu_add:
  mu (P+Q)=mu P+mu Q:=
 map_add muLinear _ _
@[simp] lemma mu_neg:
  mu (-P) = -mu P:=
 map_neg muLinear _
@[simp] lemma mu_sub:
  mu (P-Q)=mu P-mu Q:=
 map_sub muLinear _ _
@[simp] lemma mu_smul (r:ℝ):
  mu (r•P)=r*mu P:=
 map_smul muLinear _ _
@[simp] lemma mu_nsmul (n:ℕ):
  mu (n•P)=n•mu P:=
 map_nsmul muLinear _ _
@[simp] lemma mu_zsmul (n:ℤ):
  mu (n•P)=n•mu P:=
 map_zsmul muLinear _ _
@[simp] lemma mu_sum (s:Finset ι) (g:ι → Rx):
  mu (∑ i∈s,g i) = ∑ i∈s,mu (g i):=
 map_sum muLinear _ _
@[simp] lemma mu_transpose:P.transpose.mu=P.nu:=by
 simp [mu,nu]
lemma mu_mono {P Q:Rx} (h:P≤Q):P.mu≤Q.mu:= add_le_add (Profile.mu_mono h.1) (Pole.width_le_width h.2.1)

def nuLinear:Rx →ₗ[ℝ] ℝ:=
 Profile.nuLinear.comp seamLinear+Pole.widthLinear.comp yLinear
@[simp] lemma nuLinear_apply:nuLinear P=P.nu:=rfl
@[simp] lemma nu_zero:
  nu (0)=0:=
 map_zero nuLinear
@[simp] lemma nu_add:
  nu (P+Q)=nu P+nu Q:=
 map_add nuLinear _ _
@[simp] lemma nu_neg:
  nu (-P) = -nu P:=
 map_neg nuLinear _
@[simp] lemma nu_sub:
  nu (P-Q)=nu P-nu Q:=
 map_sub nuLinear _ _
@[simp] lemma nu_smul (r:ℝ):
  nu (r•P)=r*nu P:=
 map_smul nuLinear _ _
@[simp] lemma nu_nsmul (n:ℕ):
  nu (n•P)=n•nu P:=
 map_nsmul nuLinear _ _
@[simp] lemma nu_zsmul (n:ℤ):
  nu (n•P)=n•nu P:=
 map_zsmul nuLinear _ _
@[simp] lemma nu_sum (s:Finset ι) (g:ι → Rx):
  nu (∑ i∈s,g i) = ∑ i∈s,nu (g i):=
 map_sum nuLinear _ _
@[simp] lemma nu_transpose:P.transpose.nu=P.mu:=by
 simp [mu,nu]
lemma nu_mono {P Q:Rx} (h:P≤Q):P.nu≤Q.nu:= add_le_add (Profile.nu_mono h.1) (Pole.width_le_width h.2.2)

section
variable (z z':Profile)
@[simp] lemma pinned_ofSeam:(ofSeam z).Pinned:=by
 simp [ofSeam]
@[simp] lemma atLevel_ofSeam (F):(ofSeam z).AtLevel F ↔ z.AtLevel F:=by
 simp [ofSeam]
@[simp] lemma mu_ofSeam:(ofSeam z).mu=z.mu:=by simp [mu]
@[simp] lemma nu_ofSeam:(ofSeam z).nu=z.nu:=by simp [nu]
@[simp] lemma transpose_ofSeam:(ofSeam z).transpose=ofSeam z.transpose:=by
 apply Rx.ext <;> simp
def ofSeamLinear:(Profile) →ₗ[ℝ] Rx where
 toFun:=ofSeam
 map_add' _ _:=by apply Rx.ext <;> simp
 map_smul' _ _:=by apply Rx.ext <;> simp
@[simp] lemma ofSeamLinear_apply:ofSeamLinear z=ofSeam z:=rfl
lemma ofSeam_add:
  ofSeam (z+z')=ofSeam z+ofSeam z':=
 map_add ofSeamLinear _ _
lemma ofSeam_smul (r:ℝ):
  ofSeam (r•z)=r•ofSeam z:=
 map_smul ofSeamLinear _ _
lemma ofSeam_sum (s:Finset ι) (g:ι → Profile):
  ofSeam (∑ i∈s,g i) = ∑ i∈s,ofSeam (g i):=
 map_sum ofSeamLinear _ _
lemma ofSeam_inf:ofSeam (z⊓z')=ofSeam z⊓ofSeam z':=by apply Rx.ext <;> simp
end
section
variable (z z':Pole)
@[simp] lemma pinned_ofX:(ofX z).Pinned ↔ z.IsPin:=by
 simp [ofX]
@[simp] lemma atLevel_ofX (F):(ofX z).AtLevel F ↔ z.AtLevel F:=by
 simp [ofX]
@[simp] lemma mu_ofX:(ofX z).mu=z.width:=by simp [mu]
@[simp] lemma nu_ofX:(ofX z).nu=0:=by simp [nu]
@[simp] lemma transpose_ofX:(ofX z).transpose=ofY z:=by
 apply Rx.ext <;> simp
def ofXLinear:(Pole) →ₗ[ℝ] Rx where
 toFun:=ofX
 map_add' _ _:=by apply Rx.ext <;> simp
 map_smul' _ _:=by apply Rx.ext <;> simp
@[simp] lemma ofXLinear_apply:ofXLinear z=ofX z:=rfl
end
section
variable (z z':Pole)
@[simp] lemma pinned_ofY:(ofY z).Pinned ↔ z.IsPin:=by
 simp [ofY]
@[simp] lemma atLevel_ofY (F):(ofY z).AtLevel F ↔ z.AtLevel F:=by
 simp [ofY]
@[simp] lemma mu_ofY:(ofY z).mu=0:=by simp [mu]
@[simp] lemma nu_ofY:(ofY z).nu=z.width:=by simp [nu]
@[simp] lemma transpose_ofY:(ofY z).transpose=ofX z:=by
 apply Rx.ext <;> simp
def ofYLinear:(Pole) →ₗ[ℝ] Rx where
 toFun:=ofY
 map_add' _ _:=by apply Rx.ext <;> simp
 map_smul' _ _:=by apply Rx.ext <;> simp
@[simp] lemma ofYLinear_apply:ofYLinear z=ofY z:=rfl
end
section
variable (z z':Pole×Pole)
@[simp] lemma pinned_ofPins:(ofPins z).Pinned ↔ z.1.IsPin∧z.2.IsPin:=by
 simp [ofPins]
@[simp] lemma atLevel_ofPins (F):(ofPins z).AtLevel F ↔ z.1.AtLevel F∧z.2.AtLevel F:=by
 simp [ofPins]
@[simp] lemma mu_ofPins:(ofPins z).mu=z.1.width:=by simp [mu]
@[simp] lemma nu_ofPins:(ofPins z).nu=z.2.width:=by simp [nu]
@[simp] lemma transpose_ofPins:(ofPins z).transpose=ofPins z.swap:=by
 apply Rx.ext <;> simp
def ofPinsLinear:(Pole×Pole) →ₗ[ℝ] Rx where
 toFun:=ofPins
 map_add' _ _:=by apply Rx.ext <;> simp
 map_smul' _ _:=by apply Rx.ext <;> simp
@[simp] lemma ofPinsLinear_apply:ofPinsLinear z=ofPins z:=rfl
end
end CurveBSD.BSD.P2.Rx
end
section
open Filter
namespace CurveBSD
open Real Filter Topology MeasureTheory
namespace BSD.H.Row.Laws
def call (s x:ℝ):=log (max 1 (exp s * |x|))
def chip (d x:ℝ) := |x| ^ (d⁻¹)
@[simp] lemma exp_call (s x):exp (call s x)=max 1 (exp s * |x|):=
 exp_log (by positivity)
lemma call_nonneg (s x):0≤call s x:=log_nonneg (le_max_left ..)
@[simp] lemma call_zero (s):call s 0=0:=by simp [call]
lemma call_eq (s:ℝ) {x:ℝ} (h:x≠0):call s x=max (s+log |x|) 0:=by
 apply exp_injective
 rw [exp_call,exp_monotone.map_max,exp_zero,exp_add,exp_log (by positivity),max_comm]
lemma continuous_call {X:Type*} [TopologicalSpace X] (s x:X → ℝ)
  (hs:Continuous s) (hx:Continuous x):
  Continuous (fun t => call (s t) (x t)):=by
 unfold call
 fun_prop (disch:=(intros; positivity))
lemma chip_nonneg (d x):0≤chip d x:=by unfold chip; positivity
variable {d:ℝ}
lemma chip_zero (hd:0<d):chip d 0=0:=by
 simp [chip,zero_rpow (inv_pos.mpr hd).ne']
lemma chip_eq (d) {x:ℝ} (h:x≠0):chip d x=exp (log |x|/d):=by
 rw [chip,rpow_def_of_pos (by positivity),div_eq_mul_inv]
lemma continuous_chip (hd:0<d):Continuous (chip d):=by
 unfold chip
 fun_prop (disch:=(intros; positivity))
@[simp] lemma chip_one (x):chip 1 x = |x| := by simp [chip]
lemma chip_exp (d z):chip d (exp z)=exp (z/d):=by
 rw [chip_eq _ (exp_pos z).ne',abs_of_pos (exp_pos _),log_exp]
def coupon (s t x:ℝ):=t*(exp (call s x/t)-1)
lemma call_le_coupon {t:ℝ} (ht:0<t) (s x):call s x≤coupon s t x:=
 (div_le_iff₀' ht).mp (le_sub_iff_add_le.mpr (add_one_le_exp _))
private lemma error {y t:ℝ} (hy:0≤y) (ht:2≤t):
  exp (y/t)-1≤y/t+(2/t)^2*exp y:=by
 have t0:0<t:=by linarith
 have hi:0≤1-2/t:=by rwa [sub_nonneg,div_le_one t0]
 have hi₂:exp (y/t)-1≤(2/t)*exp (y/2):=by
  have e:=convexOn_exp.2 (x:=y/2) (y:=0) (Set.mem_univ _) (Set.mem_univ _)
   (show 0≤2/t by positivity) hi (by ring)
  rw [smul_eq_mul,smul_zero,add_zero,show 2/t*(y/2)=y/t by ring,exp_zero,
   smul_eq_mul,smul_eq_mul] at e
  linarith [show 0≤2/t by positivity]
 have ha:=add_one_le_exp (y/t)
 have hb:=mul_le_mul_of_nonneg_right (add_one_le_exp (-(y/t))) (exp_pos (y/t)).le
 rw [← exp_add,neg_add_cancel,exp_zero] at hb
 have he:exp (y/t)-1≤y/t+(exp (y/t)-1)^2:=by
  have hn:0≤y/t:=by positivity
  nlinarith
 refine he.trans (add_le_add le_rfl ((pow_le_pow_left₀ (sub_nonneg.mpr
  (one_le_exp_iff.mpr (by positivity))) hi₂ 2).trans_eq ?_))
 rw [mul_pow,sq (exp _),← exp_add,add_halves]
lemma coupon_le {t:ℝ} (ht:2≤t) (s x):
  coupon s t x≤call s x+4/t*(1+exp s * |x|):=by
 have t0:0<t:=by linarith
 have e:=error (call_nonneg s x) ht
 rw [exp_call] at e
 calc
  _≤t*(call s x/t+(2/t)^2*(1+exp s * |x|)):=by
   apply mul_le_mul_of_nonneg_left (e.trans ?_) t0.le
   gcongr
   exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
  _=_:=by field_simp; ring
lemma coupon_tendsto {ι:Type*} {l:Filter ι} {t:ι → ℝ} (ht:Tendsto t l atTop)
  {μ:ι → Measure ℝ} [∀ i,IsFiniteMeasure (μ i)] {B:ℝ}
  (hb : ∀ᶠ i in l,(μ i).real Set.univ≤B∧Integrable abs (μ i) ∧ ∫ x, |x| ∂μ i≤B)
  {s C:ℝ} (hi : ∀ᶠ i in l,Integrable (call s) (μ i))
  (h:Tendsto (fun i => ∫ x,call s x ∂μ i) l (𝓝 C)):
  Tendsto (fun i => ∫ x,coupon s (t i) x ∂μ i) l (𝓝 C):=by
 have upper:=h.add ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop ht |>.mul_const (B+exp s*B))
 rw [zero_mul,add_zero] at upper
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h upper
 all_goals
  filter_upwards [hb,hi,ht.eventually (eventually_ge_atTop 2)] with i hb hi ht
  have tp:0<t i:=by linarith
  have bound:=hi.add (((integrable_const (1:ℝ)).add (hb.2.1.const_mul (exp s))).const_mul (4/t i))
  have ci:Integrable (coupon s (t i)) (μ i):=by
   refine bound.mono' (by unfold coupon; have := @continuous_call; fun_prop) (.of_forall (fun x => ?_))
   rw [Real.norm_of_nonneg ((call_nonneg s x).trans (call_le_coupon tp s x))]
   exact coupon_le ht s x
 · exact integral_mono hi ci (call_le_coupon tp s)
 · refine (integral_mono ci bound (coupon_le ht s)).trans ?_
   rw [integral_add' hi (((integrable_const (1:ℝ)).add (hb.2.1.const_mul (exp s))).const_mul _),
    integral_const_mul,integral_add' (integrable_const (1:ℝ)) (hb.2.1.const_mul _),
    integral_const,smul_eq_mul,mul_one,integral_const_mul]
   gcongr
   · exact hb.1
   · exact hb.2.2
end BSD.H.Row.Laws
namespace BSD.H.Row.Laws
structure Reads (μ:Measure ℝ) (n:ℝ) (f:ℝ → ℝ):Prop where
 mass:μ.real Set.univ=n
 calls (s):Integrable (call s) μ∧(∫ x,call s x ∂μ)=f s
def tail (s : ℝ) : Set ℝ := {x | x ≠ 0 ∧ 0 ≤ s + log |x|}
lemma measurableSet_tail (s):MeasurableSet (tail s):=by
 unfold tail
 measurability
private def diff (s h x:ℝ):=(call (s+h) x-call s x)/h
private lemma diff_limit (s x):Tendsto (fun h => diff s h x) (𝓝[>] 0)
  (𝓝 ((tail s).indicator (fun _ => 1) x)):=by
 apply tendsto_const_nhds.congr'
 by_cases hx:x=0
 · exact .of_forall fun h => by simp [diff,hx,tail]
 by_cases hi:0≤s+log |x|
 · rw [Set.indicator_of_mem (show x∈tail s from ⟨hx,hi⟩)]
   filter_upwards [self_mem_nhdsWithin] with h hh
   have hh':0<h:=hh
   rw [diff,call_eq _ hx,call_eq _ hx,max_eq_left hi,
    max_eq_left (by linarith),eq_div_iff hh'.ne']
   ring
 rw [Set.indicator_of_notMem (show x∉tail s from fun v => hi v.2)]
 have hn:=lt_of_not_ge hi
 filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr hn))] with h hh
 rw [diff,call_eq _ hx,call_eq _ hx,max_eq_right hn.le,
  max_eq_right (by linarith),sub_self,zero_div]
namespace Reads
variable {μ:Measure ℝ} [IsFiniteMeasure μ] {n:ℝ} {f:ℝ → ℝ}
  (r:Reads μ n f)
include r
lemma slope (s):
  Tendsto (fun h => (f (s+h)-f s)/h) (𝓝[>] 0) (𝓝 (μ.real (tail s))):=by
 rw [← setIntegral_one_eq_measureReal, ← integral_indicator (measurableSet_tail s)]
 simp_rw [← (r.calls _).2, ← integral_sub (r.calls _).1 (r.calls s).1, ← integral_div]
 refine tendsto_integral_filter_of_dominated_convergence (F:=diff s) (fun _ => 1)
  (.of_forall (fun _ => by unfold diff; have := @continuous_call; fun_prop)) ?_ (integrable_const _) (.of_forall (diff_limit s))
 filter_upwards [self_mem_nhdsWithin] with h hh
 have hh':0<h:=hh
 refine .of_forall fun x => ?_
 rw [diff,norm_div,Real.norm_of_nonneg hh'.le,div_le_one hh',Real.norm_eq_abs,abs_le]
 by_cases hx:x=0
 · simpa [hx] using hh'.le
 rw [call_eq _ hx,call_eq _ hx]
 grind
omit r in
lemma tail_limit (μ:Measure ℝ) [IsFiniteMeasure μ]:
  Tendsto (fun s => μ.real (tail s)) atTop (𝓝 (μ.real {x | x≠0})):=by
 have mono:Monotone tail:=fun _ _ h _ v => ⟨v.1,v.2.trans (by gcongr)⟩
 have all : ⋃ s,tail s={x | x≠0}:=
  Set.Subset.antisymm (Set.iUnion_subset (fun _ _ v => v.1)) fun x hx =>
   Set.mem_iUnion.mpr ⟨-log |x|, hx,by simp⟩
 rw [← all]
 exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop mono)
lemma support {b a : ℝ} (h : ∀ s : ℝ, 0 ≤ s → f s = s*b+a) :
  μ.real {x | x≠0}=b ∧ ∀ᵐ x ∂μ,x≠0 → x∈tail 0:=by
 have step (s) (hs : 0 ≤ s) : μ.real (tail s) = b := by
  refine tendsto_nhds_unique (r.slope s) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht':0<t:=ht
  rw [eq_div_iff ht'.ne',h s hs,h (s+t) (by positivity)]
  ring
 have full:=tendsto_nhds_unique (tail_limit μ)
  (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun s hs => (step s hs).symm))
 refine ⟨full, ?_⟩
 have ae:tail 0 =ᵐ[μ] {x | x≠0}:=
  ae_eq_of_subset_of_measure_ge (fun _ v => v.1)
   ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (full.trans (step 0 le_rfl).symm).le)
   (measurableSet_tail _).nullMeasurableSet (measure_ne_top _ _)
 exact ae.mono fun _ hx => hx.mpr
theorem expand {b a : ℝ} (h : ∀ s : ℝ, 0 ≤ s → f s = s*b+a)
  (hi : ∀ t,0<t → Integrable (chip t) μ):
  Tendsto (fun t => t*((∫ x,chip t x ∂μ)-b)) atTop (𝓝 a):=by
 have hi₁:Integrable abs μ:=(hi 1 zero_lt_one).congr (.of_forall chip_one)
 have ca:=(r.calls 0).2
 rw [h 0 le_rfl,zero_mul,zero_add] at ca
 have lim:=coupon_tendsto tendsto_id
  (μ:=fun _ => μ) (.of_forall fun _ => ⟨le_max_left ..,hi₁,le_max_right ..⟩)
  (.of_forall fun _ => (r.calls 0).1)
  (tendsto_const_nhds.congr (fun _ => ca.symm))
 obtain ⟨mass,sa⟩:=r.support h
 let A:Set ℝ:={x | x≠0}
 have ha:MeasurableSet A:=by unfold A; measurability
 refine lim.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
 change _=t*((∫ x,chip t x ∂μ)-b)
 rw [← mass, ← setIntegral_one_eq_measureReal, ← integral_indicator ha,
  ← integral_sub (hi t ht) ((integrable_const _).indicator ha), ← integral_const_mul]
 refine integral_congr_ae (sa.mono fun x sx => ?_)
 dsimp only [id,coupon]
 by_cases hx:x=0
 · simp [hx,A,chip_zero ht]
 rw [Set.indicator_of_mem (show x∈A from hx),call_eq _ hx,max_eq_left (sx hx).2,
  chip_eq _ hx,zero_add]
end Reads
end BSD.H.Row.Laws
namespace BSD.H.Row.Laws
variable {μ:Measure ℝ} [IsFiniteMeasure μ] {d n:ℝ} {f:ℝ → ℝ}
lemma Reads.moment (r:Reads μ n f) (hd:0<d)
  (hf:Integrable (fun s => kernel d s*f s)):
  Integrable (chip d) μ ∧
   ∫ x,chip d x ∂μ = ∫ s,kernel d s*f s:=by
 have k (x) : ∫ s,kernel d s*call s x=chip d x:=by
  by_cases hx:x=0
  · simp [hx,chip_zero hd]
  rw [chip_eq _ hx, ← kernel_mgf hd]
  simp_rw [call_eq _ hx,sub_neg_eq_add,posPart_def,add_comm _ (log |x|)]
 exact mgf_transfer_of μ call (by unfold Function.uncurry; have := @continuous_call; fun_prop) call_nonneg
  _ k f hf r.calls
def covering (d:ℝ) (c:ℝ → ℝ) (s:ℝ):=
 let t:=if s≤0 then d/2 else 2*d
 kernel d s*(t*exp (s/t)*c t)
private lemma costs (hd:0<d) (c:ℝ → ℝ):Integrable (covering d c):=by
 rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a:=(0:ℝ))]
 have e (s t:ℝ):
   kernel d s*(t*exp (s/t)*c t)=exp ((t⁻¹-d⁻¹)*s)*(t*c t/d^2):=by
  rw [show (t⁻¹-d⁻¹)*s = -s/d+s/t by ring,exp_add,kernel]; ring
 have lo:0<(d/2)⁻¹-d⁻¹:=sub_pos.mpr ((inv_lt_inv₀ hd (by positivity)).mpr (by linarith))
 have hi:(2*d)⁻¹-d⁻¹<0:=sub_neg.mpr ((inv_lt_inv₀ (by positivity) hd).mpr (by linarith))
 apply IntegrableOn.union
 · exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic lo 0).mul_const _)
    (fun s hs => by unfold covering; rw [ite_eq_left (Set.mem_Iic.mp hs)]; exact (e s _).symm) measurableSet_Iic
 · exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi hi 0).mul_const _)
    (fun s hs => by unfold covering; rw [ite_eq_right (not_le.mpr hs)]; exact (e s _).symm)
    measurableSet_Ioi
lemma bound_moment (hd:0<d) (c:ℝ → ℝ) (i : ∀ s,Integrable (call s) μ)
  (h : ∀ t:ℝ,0<t → t≤2*d → ∀ s, ∫ x,call s x ∂μ≤t*exp (s/t)*c t):
  Integrable (chip d) μ∧(∫ x,chip d x ∂μ) ≤ ∫ s,covering d c s:=by
 let f s := ∫ x,call s x ∂μ
 have r:Reads μ _ f:=⟨rfl,fun s => ⟨i s,rfl⟩⟩
 have le (s):kernel d s*f s≤covering d c s:=by
  unfold covering
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (kernel_nonneg ..)
  exact h _ (by split <;> positivity) (by split <;> linarith) s
 have hf:Integrable (fun s => kernel d s*f s):=by
  have fc:Continuous (Function.uncurry call):=by unfold Function.uncurry; have := @continuous_call; fun_prop
  refine (costs hd c).mono' ((continuous_kernel d).stronglyMeasurable.mul
   fc.stronglyMeasurable.integral_prod_right).aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) (integral_nonneg (call_nonneg s)))]
  exact le s
 obtain ⟨i,e⟩:=r.moment hd hf
 exact ⟨i,e.trans_le (integral_mono hf (costs hd c) le)⟩
private def floorAtZero (x:ℝ):=exp (call 0 x)
private lemma meas:Measurable floorAtZero:=by unfold floorAtZero; have := @continuous_call; fun_prop
private lemma floor_call (s x:ℝ):
  call s (floorAtZero x)=max s 0+call (min s 0) x:=by
 rw [floorAtZero,call_eq _ (by positivity),abs_of_nonneg (by positivity),log_exp]
 by_cases hx:x=0
 · simp [hx]
 rw [call_eq _ hx,call_eq _ hx]
 grind
lemma Reads.merge (r:Reads μ n f) {g:ℝ → ℝ}
  (eq : ∀ s,g s=max s 0*n+f (min s 0))
  (hd:0<d) (hf:Integrable (fun s => kernel d s*f s))
  (hg:Integrable (fun s => kernel d s*g s)):
  (∫ s,kernel d s*f s) ≤ ∫ s,kernel d s*g s:=by
 have q:Reads (μ.map floorAtZero) n g:=by
  have ic (s):AEStronglyMeasurable (call s) (μ.map floorAtZero):=by have := @continuous_call; fun_prop
  refine ⟨?_,fun s => ⟨?_,?_⟩⟩
  · rw [measureReal_def,Measure.map_apply meas MeasurableSet.univ]
    exact r.mass
  · apply (integrable_map_measure (ic s) meas.aemeasurable).mpr
    exact ((integrable_const _).add (r.calls _).1).congr (.of_forall fun _ => (floor_call ..).symm)
  · rw [integral_map meas.aemeasurable (ic s)]
    simp_rw [floor_call]
    rw [integral_add (integrable_const _) (r.calls _).1,
     (r.calls _).2,integral_const,smul_eq_mul,r.mass,mul_comm,eq]
 obtain ⟨i,k⟩:=r.moment hd hf
 obtain ⟨j,l⟩:=q.moment hd hg
 rw [← k,← l,integral_map meas.aemeasurable j.aestronglyMeasurable]
 refine integral_mono i ((integrable_map_measure j.aestronglyMeasurable meas.aemeasurable).mp j)
  (fun x => ?_)
 change chip d x≤chip d (floorAtZero x)
 rw [chip,chip,floorAtZero,abs_of_nonneg (by positivity:0≤exp _),exp_call,
  exp_zero,one_mul]
 gcongr
 exact le_max_right ..
end BSD.H.Row.Laws
end CurveBSD
end
namespace CurveBSD.BSD.P2
section
open MeasureTheory Set Displacement Guard
open scoped ENNReal
variable {F:Level}
variable (w:FPlace F)
namespace Displacement
@[simp] lemma atom_t (j g):(atom w j g).t=j*Real.log w.p:=rfl
@[simp] lemma atom_g (j g):(atom w j g).g=g:=rfl
@[simp] lemma atom_zero_one:atom w 0 1=1:=TimeType.ext (by simp) rfl
lemma log_pos:0<Real.log w.p:=period_pos w
lemma atom_inj {j k g h}:atom w j g=atom w k h ↔ j=k∧g=h:=by
 rw [TimeType.ext_iff,atom_t,atom_t,atom_g,atom_g,mul_left_inj' (log_pos w).ne',
  Int.cast_inj]
lemma weight_nonneg (j g):0≤weight w j g:=by
 unfold weight
 split
 · split
   · exact le_rfl
   · exact mul_nonneg (period_pos w).le (integral_nonneg fun _ => Common.Law.nonneg ..)
 · exact mul_nonneg (mul_nonneg (period_pos w).le (by positivity)) (Common.Law.nonneg ..)
@[simp] lemma weight_zero_one:weight w 0 1=0:=by simp [weight]
lemma weight_eq_zero {j g} (h:g∉w.frobCoset ℚ j):weight w j g=0:=by
 classical
 by_cases hj:j=0
 · subst j
   have he (u:ℝ):w.ramDist ℚ u g=0:=by
    simp [FPlace.ramDist_apply,show g∉w.upper ℚ u from
     fun hh => h (by simpa using w.upper_le ℚ u hh)]
   simp [weight,he]
 · simp [weight,hj,FPlace.frobDist_apply,h]
open Classical in
private lemma ofReal_ramDist (g:F.G) (u:ℝ):
  ENNReal.ofReal (w.ramDist ℚ u g)=if g∈w.upper ℚ u then density w u else 0:=by
 rw [FPlace.ramDist_apply]
 split
 · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos),ENNReal.ofReal_natCast]
   rfl
 · simp
lemma measurable_ramDist (g:F.G):Measurable fun u ↦ w.ramDist ℚ u g:=by
 classical
 have hm:Measurable fun u ↦ ENNReal.ofReal (w.ramDist ℚ u g):=by
  simp_rw [ofReal_ramDist]
  refine Measurable.ite ?_ (measurable_density w) measurable_const
  apply OrdConnected.measurableSet
  apply IsLowerSet.ordConnected
  exact fun _ _ uv h => w.antitone_upper ℚ uv h
 simpa only [ENNReal.toReal_ofReal (Common.Law.nonneg ..)] using hm.ennreal_toReal
lemma integrableOn_ramDist {g:F.G} (hg:g≠1):
  IntegrableOn (fun u ↦ w.ramDist ℚ u g) (Ioi (-1:ℝ)):=by
 classical
 have h:Integrable ((Ioc (-1:ℝ) (w.breakBound ℚ)).indicator fun _ ↦ (1:ℝ)):=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
 refine h.integrableOn.mono' (measurable_ramDist w g).aestronglyMeasurable ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
 rw [Real.norm_of_nonneg (Common.Law.nonneg ..)]
 rcases le_or_gt u (w.breakBound ℚ) with hu' | hu'
 · rw [indicator_of_mem (show u∈Ioc (-1) (w.breakBound ℚ) from ⟨hu,hu'⟩), ← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ofReal_ramDist,ENNReal.ofReal_one]
   split
   · exact density_le_one ..
   · simp
 · rw [indicator_of_notMem (show u∉Ioc (-1) (w.breakBound ℚ) from fun h => hu'.not_ge h.2),FPlace.ramDist_apply,
    ite_eq_right (by simpa [w.upper_eq_bot ℚ hu'] using hg)]
lemma ofReal_weight_eq_M {j g} (hc:g∈w.frobCoset ℚ j) (hn:atom w j g≠1):
  ENNReal.ofReal (weight w j g)=M w (some 1) (some (atom w j g)):=by
 classical
 rw [weight,M,radius_some,radius_some]
 split
 next hj =>
  subst j
  have hg:g≠1:=by rintro rfl; simp at hn
  simp only [TimeType.R,show (1:F.Time).t=0 by rfl,atom_t,Int.cast_zero,zero_mul,Real.exp_zero,
   ENNReal.ofReal_one,min_self,mul_one]
  rw [ite_eq_right hg,ENNReal.ofReal_mul (log_pos w).le]
  change ENNReal.ofReal (period w)*_=_
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_ramDist w hg)
   (ae_of_all _ fun _ => Common.Law.nonneg ..)]
  rw [← Ioc_union_Ioi_eq_Ioi (show (-1:ℝ)≤0 by norm_num),
   lintegral_union measurableSet_Ioi (show Disjoint (Ioc (-1:ℝ) 0) (Ioi 0) from
    disjoint_left.mpr fun u hu hu' => not_lt.mpr hu.2 hu')]
  congr 1
  · have e {u:ℝ} (hu:u∈Ioc (-1) 0):
      ENNReal.ofReal (w.ramDist ℚ u g)=(index w:ℝ≥0∞)⁻¹:=by
     simp [ofReal_ramDist,density,w.upper_nonpos ℚ hu.2,index,show g∈w.inertiaOver ℚ by simpa using hc]
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu => e hu)]
    simp
  · let s:=indices w (some 1) (some (atom w 0 g))
    have es {u:ℝ} (hu:u∈Ioi 0):
      ENNReal.ofReal (w.ramDist ℚ u g)=s.indicator (density w) u:=by
     rw [ofReal_ramDist,indicator_apply]
     simp [s,show 0<u from hu]
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun u hu => es hu),
     lintegral_indicator (measurableSet_indices ..),
     Measure.restrict_restrict (measurableSet_indices ..),
     inter_eq_self_of_subset_left (indices_subset ..)]
 next hj =>
  have eh:indices w (some 1) (some (atom w j g)) = ∅ := by
   ext u
   have h:(0:ℝ)≠j*Real.log w.p:=
    (mul_ne_zero (Int.cast_ne_zero.mpr hj) (log_pos w).ne').symm
   simp [h]
  rw [FPlace.frobDist_apply,ite_eq_left hc,
   ENNReal.ofReal_mul (mul_nonneg (log_pos w).le (by positivity)),
   ENNReal.ofReal_mul (log_pos w).le,ENNReal.ofReal_min,
   ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos)]
  simp [index,period,eh,TimeType.R]
lemma atomBand_apply (j:ℤ) (s:Set F.Time):
  atomBand w j s = ∑' g,ENNReal.ofReal (weight w j g)*s.indicator 1 (atom w j g):=by
 simp [atomBand,Measure.dirac_apply]
instance instIsFiniteMeasureAtomBand (j:ℤ):IsFiniteMeasure (atomBand w j):=
 ⟨by simp [atomBand_apply]⟩
end Displacement
lemma gamma_finite_apply (s:Set F.Time):
  gamma F (.finite w) s = ∑' j,atomBand w j s:=
 Measure.sum_apply_of_countable ..
lemma gamma_finite_atom (j g):
  gamma F (.finite w) {atom w j g}=ENNReal.ofReal (weight w j g):=by
 classical
 rw [gamma_finite_apply]
 rw [tsum_eq_single j]
 · simp [atomBand_apply,indicator_apply,atom_inj]
 · intro k hk
   simp [atomBand_apply,atom_inj,hk]
lemma gamma_finite_one:gamma F (.finite w) {1}=0:=by
 simpa using gamma_finite_atom w 0 1
lemma ae_gamma_mem_deck : ∀ᵐ x ∂gamma F (.finite w),x∈deck w:=by
 classical
 rw [ae_iff,gamma_finite_apply,ENNReal.tsum_eq_zero]
 intro j
 rw [atomBand_apply,ENNReal.tsum_eq_zero]
 intro g
 rw [indicator_apply]
 split
 next h =>
  rw [weight_eq_zero w (g:=g) (fun hg => h ⟨j,rfl,hg⟩)]
  simp
 · simp
lemma gamma_finite_singleton_of_notMem {x} (hx:x∉deck w):
  gamma F (.finite w) {x}=0:=
 measure_mono_null (singleton_subset_iff.mpr hx) (ae_gamma_mem_deck w)
lemma gamma_finite_singleton_of_mem {x} (hx:x∈deck w) (hn:x≠1):
  gamma F (.finite w) {x}=M w (some 1) (some x):=by
 rcases hx with ⟨j,ht,hg⟩
 have e:x=atom w j x.g:=TimeType.ext ht rfl
 rw [e,gamma_finite_atom,ofReal_weight_eq_M w hg ((Ne.symm hn).trans_eq e).symm]
lemma gamma_finite_singleton_lt_top (x):
  gamma F (.finite w) {x} < ∞ := by
 by_cases hx:x∈deck w
 · by_cases hn:x=1
   · simp [hn,gamma_finite_one]
   rw [gamma_finite_singleton_of_mem w hx hn]
   exact M_lt_top w (by simpa using Ne.symm hn)
 rw [gamma_finite_singleton_of_notMem w hx]
 simp
lemma M_eq_gamma {x y:F.Time} (ho:SameOrbit w x y) (hn:x≠y):
  M w (some x) (some y)=ENNReal.ofReal x.R*gamma F (.finite w) {x⁻¹*y}:=by
 rw [M_eq_radius_mul,gamma_finite_singleton_of_mem w ho (by simpa [inv_mul_eq_one])]
lemma lintegral_gamma_finite (f:F.Time → ℝ≥0∞):
  (∫⁻ x,f x ∂gamma F (.finite w)) =
   ∑' x:deck w,f x*gamma F (.finite w) {x.val}:=
 calc
  _ = ∫⁻ x in deck w,f x ∂gamma F (.finite w):=by
   rw [Measure.restrict_eq_self_of_ae_mem (ae_gamma_mem_deck w)]
  _=_:=lintegral_countable _ (deck_countable w)
lemma lintegral_gamma_finite_M {f:F.Time → ℝ≥0∞} (hf:f 1=0):
  (∫⁻ x,f x ∂gamma F (.finite w)) =
   ∑' x:deck w,f x*M w (some 1) (some x):=by
 rw [lintegral_gamma_finite]
 apply tsum_congr
 intro x
 by_cases h:(x:F.Time)=1
 · simp [h,hf]
 rw [gamma_finite_singleton_of_mem w x.2 h]
lemma gamma_finite_inv_singleton (x:F.Time):
  gamma F (.finite w) {x}=ENNReal.ofReal x.R*gamma F (.finite w) {x⁻¹}:=by
 by_cases hx:x∈deckGroup w
 · by_cases hn:x=1
   · simp [hn]
   rw [gamma_finite_singleton_of_mem w hx hn,M_comm,M_eq_gamma]
   · simp
   · rw [SameOrbit,mul_one]
     exact (deckGroup w).inv_mem hx
   · exact hn
 have hx':x⁻¹∉deckGroup w:=by simpa
 rw [gamma_finite_singleton_of_notMem w hx,gamma_finite_singleton_of_notMem w hx',mul_zero]
lemma lintegral_gamma_finite_inv (f:F.Time → ℝ≥0∞):
  (∫⁻ x,ENNReal.ofReal x⁻¹.R*f x⁻¹ ∂gamma F (.finite w)) =
   ∫⁻ x,f x ∂gamma F (.finite w):=by
 let e:deck w ≃ deck w:=Equiv.inv (deckGroup w)
 rw [lintegral_gamma_finite,lintegral_gamma_finite, ← e.tsum_eq]
 apply tsum_congr
 intro x
 rw [show (e x).val=x.val⁻¹ from rfl,inv_inv,
  gamma_finite_inv_singleton w x,mul_left_comm]
 ring
lemma gamma_finite_lt_top {s} (hs:IsCompact s):
  gamma F (.finite w) s<⊤:=by
 have hi:(s∩deck w).Finite:=
  (hs.inter_right (deck_closed_discrete w).1).finite
   ((deck_closed_discrete w).2.mono inter_subset_right)
 have hh:=measure_biUnion_lt_top hi (fun x _ => gamma_finite_singleton_lt_top w x)
 rw [biUnion_of_singleton] at hh
 refine lt_of_eq_of_lt (measure_congr ?_) hh
 filter_upwards [ae_gamma_mem_deck w] with x hx using (and_iff_left hx).symm
open Level in
lemma lintegral_gamma_finite_restr {E:Level} (h:E≤F)
  {f:E.Time → ℝ≥0∞} (hf:f 1=0):
  (∫⁻ x,f (restrTime h x) ∂gamma F (.finite w)) =
   ∫⁻ x,f x ∂gamma E (below h (.finite w)):=by
 rw [below_finite,lintegral_gamma_finite_M w (by simpa),lintegral_gamma_finite_M _ hf]
 have hh:=tsum_orbit_M_restr h w 1 f
 rw [map_one,orbit_one,orbit_one] at hh
 exact hh
namespace Displacement
lemma atomBand_univ {j:ℤ} (hj:j≠0):
  atomBand w j univ =
   ENNReal.ofReal (Real.log w.p*min 1 (Real.exp (j*Real.log w.p))):=by
 rw [atomBand_apply]
 simp only [indicator_univ,Pi.one_apply,mul_one,tsum_fintype]
 rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => weight_nonneg ..)]
 simp [weight,hj, ← Finset.mul_sum]
lemma atomBand_time (j:ℤ) (s:Set ℝ):
  atomBand w j {x | x.t∈s} =
   s.indicator (fun _ => atomBand w j univ) (j*Real.log w.p):=by
 by_cases h:(j:ℝ)*Real.log w.p∈s <;> simp [h,atomBand_apply]
 refine Finset.sum_congr rfl fun g _ => ?_
 have hx:atom w j g∈{x:F.Time | x.t∈s}:=h
 erw [Set.indicator_of_mem hx]
 exact mul_one _
end Displacement
lemma gamma_finite_time (s:Set ℝ):
  gamma F (.finite w) {x | x.t∈s} =
   ∑' j:ℤ,s.indicator (fun _ => atomBand w j univ) (j*Real.log w.p):=by
 simp_rw [gamma_finite_apply,atomBand_time]
lemma gamma_finite_time_singleton (j:ℤ):
  gamma F (.finite w) {x | x.t=j*Real.log w.p}=atomBand w j univ:=by
 change gamma F _ {x | x.t∈({j*Real.log w.p}:Set ℝ)}=_
 rw [gamma_finite_time]
 classical
 simp [indicator_apply,mul_left_inj' (log_pos w).ne']
lemma gamma_finite_time_singleton_pos {j:ℤ} (hj:0<j):
  gamma F (.finite w) {x | x.t=j*Real.log w.p} =
   ENNReal.ofReal (Real.log w.p):=by
 rw [gamma_finite_time_singleton,atomBand_univ w hj.ne',
  min_eq_left (Real.one_le_exp (mul_nonneg (by positivity) (log_pos w).le)),mul_one]
end
section
open MeasureTheory Set Displacement
open scoped ENNReal
variable {F:Level}
namespace Displacement
lemma idDensity_nonneg (t) : 0 ≤ idDensity t := by unfold idDensity; positivity
lemma conjDensity_pos (t):0<conjDensity t:=by unfold conjDensity; positivity
lemma conjDensity_le (t):conjDensity t≤1/2:=by
 unfold conjDensity
 gcongr
 linarith [Real.exp_pos (-t)]
lemma measurable_idDensity:Measurable idDensity:=by unfold idDensity; fun_prop
lemma continuous_conjDensity:Continuous conjDensity:=by
 unfold conjDensity
 fun_prop (disch:=intro; positivity)
lemma continuousAt_idDensity {t} (ht:t≠0):ContinuousAt idDensity t:=by
 have:1-Real.exp (-t)≠0:=sub_ne_zero.mpr (Ne.symm (by simpa using ht))
 unfold idDensity
 fun_prop (disch:=positivity)
lemma idDensity_neg (t):idDensity (-t)=Real.exp (-t)*idDensity t:=by
 have h:1-Real.exp (- -t) = -(Real.exp t*(1-Real.exp (-t))):=by
  rw [mul_sub, ← Real.exp_add]; simp
 unfold idDensity
 rw [h,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg]
 simp only [one_div,mul_inv]
 ac_rfl
lemma conjDensity_neg (t):conjDensity (-t)=Real.exp (-t)*conjDensity t:=by
 have h:1+Real.exp (- -t)=Real.exp t*(1+Real.exp (-t)):=by
  rw [mul_add, ← Real.exp_add]; simp [add_comm]
 unfold conjDensity
 rw [h,Real.exp_neg]
 simp only [one_div,mul_inv]
 ac_rfl
lemma idDensity_of_pos {t} (ht:0<t):idDensity t=1/(2*(1-Real.exp (-t))):=by
 rw [idDensity,abs_of_pos (sub_pos.mpr <| Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))]
lemma idDensity_pos_sub {t} (ht:0<t):
  idDensity t-idDensity (-t)=1/2:=by
 rw [idDensity_neg,idDensity_of_pos ht]
 have:0<1-Real.exp (-t):=sub_pos.mpr <| Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
 field_simp
lemma conjDensity_add_neg (t):conjDensity t+conjDensity (-t)=1/2:=by
 rw [conjDensity_neg,conjDensity]
 field_simp
lemma conjDensity_le_idDensity {t} (ht : t ≠ 0) : conjDensity t ≤ idDensity t := by
 have:1-Real.exp (-t)≠0:=sub_ne_zero.mpr (Ne.symm (by simpa using ht))
 unfold conjDensity idDensity
 gcongr
 rw [abs_le]; constructor <;> linarith [Real.exp_pos (-t)]
lemma idDensity_le {t a} (ha : 0 < a) (ht : a ≤ t) : idDensity t ≤ idDensity a := by
 have:0<1-Real.exp (-a):=sub_pos.mpr <| Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
 rw [idDensity_of_pos ha,idDensity_of_pos (ha.trans_le ht)]
 gcongr
lemma abs_mul_idDensity_le (t) : |t| * idDensity t≤(1 + |t|)/2:=by
 have h (s:ℝ) (hs:0<s):s*idDensity (-s)≤1/2:=by
  have hp:=Real.add_one_le_exp s
  have:0<Real.exp s-1:=by linarith
  rw [idDensity,neg_neg,abs_sub_comm,abs_of_pos this]
  field_simp
  linarith
 rcases lt_trichotomy t 0 with ht | ht | ht
 · rw [abs_of_neg ht]
   specialize h (-t) (by linarith)
   rw [neg_neg] at h
   linarith
 · simp [ht]
 · rw [abs_of_pos ht,sub_eq_iff_eq_add.mp (idDensity_pos_sub ht)]
   linarith [h t ht]
variable (g:F.G) {ρ:ℝ → ℝ}
lemma isClosedEmbedding_slice:
  Topology.IsClosedEmbedding fun t => (⟨t,g⟩:F.Time):=
 Function.LeftInverse.isClosedEmbedding (f:=TimeType.t) (fun _ => rfl)
  TimeType.continuous_t (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const)
lemma archSlice_apply (ρ) (s:Set F.Time):
  archSlice g ρ s =
   ∫⁻ t in {t | (⟨t,g⟩:F.Time)∈s},ENNReal.ofReal (ρ t):=by
 rw [archSlice,(isClosedEmbedding_slice g).measurableEmbedding.map_apply,withDensity_apply']
 rfl
lemma lintegral_archSlice (hm:Measurable ρ) {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,f x ∂archSlice g ρ) =
   ∫⁻ t,ENNReal.ofReal (ρ t)*f ⟨t,g⟩:=by
 erw [archSlice,lintegral_map hf (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable,
  lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (hf.comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable)]
 <;> rfl
lemma integrable_archSlice_iff (hm:Measurable ρ) (hn : ∀ t,0≤ρ t) (f:F.Time → ℝ):
  Integrable f (archSlice g ρ) ↔ Integrable fun t => ρ t*f ⟨t,g⟩:=by
 rw [archSlice,(isClosedEmbedding_slice g).measurableEmbedding.integrable_map_iff]
 change Integrable _ (volume.withDensity fun t => (Real.toNNReal (ρ t):ℝ≥0∞)) ↔ _
 rw [integrable_withDensity_iff_integrable_smul₀ hm.real_toNNReal.aemeasurable]
 simp [NNReal.smul_def,hn]
lemma integral_archSlice (hm:Measurable ρ) (hn : ∀ t,0≤ρ t) (f:F.Time → ℝ):
  (∫ x,f x ∂archSlice g ρ) =
   ∫ t,ρ t*f ⟨t,g⟩:=by
 rw [archSlice,(isClosedEmbedding_slice g).measurableEmbedding.integral_map]
 change (∫ t,_ ∂volume.withDensity fun t => (Real.toNNReal (ρ t):ℝ≥0∞))=_
 rw [integral_withDensity_eq_integral_smul hm.real_toNNReal]
 simp [NNReal.smul_def,hn]
lemma lintegral_archSlice_inv (hg:g⁻¹=g)
  (hm:Measurable ρ) (he : ∀ t,ρ (-t)=Real.exp (-t)*ρ t)
  {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,ENNReal.ofReal x⁻¹.R*f x⁻¹ ∂archSlice g ρ) =
   ∫⁻ x,f x ∂archSlice g ρ:=by
 erw [lintegral_archSlice _ hm (((TimeType.measurable_R.comp measurable_inv).ennreal_ofReal).mul (hf.comp measurable_inv)),lintegral_archSlice _ hm hf]
 refine Eq.trans ?_ (lintegral_neg_eq_self _)
 apply lintegral_congr
 intro t
 change ENNReal.ofReal (ρ t)*(ENNReal.ofReal (Real.exp (-t))*f ⟨-t,g⁻¹⟩) =
  ENNReal.ofReal (ρ (-t))*f ⟨-t,g⟩
 rw [hg,he,ENNReal.ofReal_mul (Real.exp_pos _).le]
 ac_rfl
instance (ρ):NullSingletonClass (archSlice g ρ):=by
 constructor
 intro x
 rw [archSlice_apply]
 have he:{t | (⟨t,g⟩:F.Time)∈({x}:Set _)}⊆{x.t}:=
  fun _ h => mem_singleton_iff.mpr (congrArg TimeType.t (mem_singleton_iff.mp h))
 rw [Measure.restrict_eq_zero.mpr (measure_mono_null he (measure_singleton _))]
 simp
lemma archSlice_lt_top {s:Set F.Time} (hs:IsCompact s)
  (hc : ∀ t,(⟨t,g⟩:F.Time)∈s → ContinuousAt ρ t) (hn : ∀ t,0≤ρ t):
  archSlice g ρ s < ∞ := by
 rw [archSlice_apply]
 have hi:IntegrableOn ρ {t | (⟨t,g⟩:F.Time)∈s}:=
  ContinuousOn.integrableOn_compact ((isClosedEmbedding_slice g).isCompact_preimage hs)
   (fun t ht => (hc t ht).continuousWithinAt)
 rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
 exact ENNReal.ofReal_lt_top
end Displacement
variable (w:IPlace F)
lemma gamma_infinite_apply (s:Set F.Time):
  gamma F (.infinite w) s =
   (∫⁻ t in {t | (⟨t,1⟩:F.Time)∈s},ENNReal.ofReal (idDensity t)) +
   ∫⁻ t in {t | (⟨t,w.conjOver ℚ⟩:F.Time)∈s},ENNReal.ofReal (conjDensity t):=by
 rw [gamma,Measure.add_apply,archSlice_apply,archSlice_apply]
instance:NullSingletonClass (gamma F (.infinite w)):=by
 rw [gamma]
 exact ⟨fun x => by simp⟩
lemma ae_gamma_infinite : ∀ᵐ x ∂gamma F (.infinite w),x.g=1∨x.g=w.conjOver ℚ:=by
 rw [ae_iff,gamma_infinite_apply]
 simp
lemma ae_gamma_infinite_sq : ∀ᵐ x ∂gamma F (.infinite w),x.g^2=1:=by
 filter_upwards [ae_gamma_infinite w] with x hx
 rcases hx with h | h
 · simp [h]
 rw [h]
 exact w.conjOver_sq ℚ
lemma gamma_infinite_lt_top {s:Set F.Time} (hs:IsCompact s) (h1:1∉s):
  gamma F (.infinite w) s < ∞ := by
 rw [gamma,Measure.add_apply]
 refine ENNReal.add_lt_top.mpr ⟨archSlice_lt_top _ hs ?_ idDensity_nonneg,
  archSlice_lt_top _ hs (fun _ _ => continuous_conjDensity.continuousAt)
   (fun t => (conjDensity_pos t).le)⟩
 intro t ht
 apply continuousAt_idDensity
 rintro rfl
 exact h1 ht
lemma lintegral_gamma_infinite {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,f x ∂gamma F (.infinite w)) =
   (∫⁻ t,ENNReal.ofReal (idDensity t)*f ⟨t,1⟩) +
   ∫⁻ t,ENNReal.ofReal (conjDensity t)*f ⟨t,w.conjOver ℚ⟩:=by
 rw [gamma,lintegral_add_measure,lintegral_archSlice _ measurable_idDensity hf,
  lintegral_archSlice _ continuous_conjDensity.measurable hf]
lemma lintegral_gamma_infinite_inv {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,ENNReal.ofReal x⁻¹.R*f x⁻¹ ∂gamma F (.infinite w)) =
   ∫⁻ x,f x ∂gamma F (.infinite w):=by
 have hc:(w.conjOver ℚ)⁻¹=w.conjOver ℚ:=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact w.conjOver_sq ℚ)
 rw [gamma,lintegral_add_measure,lintegral_add_measure,
  lintegral_archSlice_inv _ inv_one measurable_idDensity idDensity_neg hf,
  lintegral_archSlice_inv _ hc continuous_conjDensity.measurable conjDensity_neg hf]
open Level in
lemma lintegral_gamma_infinite_restr {E:Level} (h:E≤F)
  {f:E.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,f (restrTime h x) ∂gamma F (.infinite w)) =
   ∫⁻ x,f x ∂gamma E (below h (.infinite w)):=by
 rw [lintegral_gamma_infinite w (show Measurable (fun x:F.Time => f (restrTime h x)) from hf.comp (Level.continuous_restrTime h).measurable),below_infinite,lintegral_gamma_infinite _ hf]
 simp [restr_conjOver]
lemma integrable_gamma_infinite_iff (f:F.Time → ℝ):
  Integrable f (gamma F (.infinite w)) ↔
   (Integrable fun t => idDensity t*f ⟨t,1⟩) ∧
   (Integrable fun t => conjDensity t*f ⟨t,w.conjOver ℚ⟩):=by
 rw [gamma,integrable_add_measure,integrable_archSlice_iff _ measurable_idDensity idDensity_nonneg,
  integrable_archSlice_iff _ continuous_conjDensity.measurable (fun t => (conjDensity_pos t).le)]
lemma integral_gamma_infinite {f:F.Time → ℝ} (hi:Integrable f (gamma F (.infinite w))):
  (∫ x,f x ∂gamma F (.infinite w)) =
   (∫ t,idDensity t*f ⟨t,1⟩)+(∫ t,conjDensity t*f ⟨t,w.conjOver ℚ⟩):=by
 rw [gamma,integrable_add_measure] at hi
 rw [gamma,integral_add_measure hi.1 hi.2,integral_archSlice _ measurable_idDensity idDensity_nonneg,
  integral_archSlice _ continuous_conjDensity.measurable (fun t => (conjDensity_pos t).le)]
lemma integrable_gamma_infinite {f:F.Time → ℝ}
  (hm:Measurable f) (hk:HasCompactSupport f)
  {C D:ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ t, |f ⟨t,1⟩| ≤ D * |t|):
  Integrable f (gamma F (.infinite w)):=by
 have hD':0≤D:=by
  have:=hD 1
  rw [abs_one,mul_one] at this
  exact (abs_nonneg _).trans this
 have aux (g:F.G) (ρ B:ℝ → ℝ) (hρ:Measurable ρ) (hB:Continuous B)
   (h : ∀ t, |ρ t*f ⟨t,g⟩| ≤ B t):
   Integrable fun t => ρ t*f ⟨t,g⟩:=by
  have hs:=(isClosedEmbedding_slice g).isCompact_preimage hk
  have hsub:Function.support (fun t => ρ t*f ⟨t,g⟩) ⊆
    (fun t => (⟨t,g⟩:F.Time)) ⁻¹' tsupport f:=by
   intro t ht
   apply subset_tsupport f
   intro h
   exact ht (mul_eq_zero_of_right _ h)
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  exact (hB.continuousOn.integrableOn_compact hs).mono'
   (hρ.mul (hm.comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable)).aestronglyMeasurable
   (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using h t)
 rw [integrable_gamma_infinite_iff]
 constructor
 · refine aux _ _ (fun t => D*((1+|t|)/2)) measurable_idDensity (by fun_prop) ?_
   intro t
   rw [abs_mul,abs_of_nonneg (idDensity_nonneg _)]
   refine (mul_le_mul_of_nonneg_left (hD t) (idDensity_nonneg _)).trans ?_
   rw [mul_left_comm,mul_comm (idDensity t)]
   exact mul_le_mul_of_nonneg_left (abs_mul_idDensity_le t) hD'
 · refine aux _ _ (fun _ => (1/2)*C) continuous_conjDensity.measurable continuous_const ?_
   intro t
   rw [abs_mul,abs_of_pos (conjDensity_pos _)]
   exact mul_le_mul (conjDensity_le _) (hC _) (abs_nonneg _) (by norm_num)
end
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2
open MeasureTheory Set Displacement Guard
open scoped ENNReal
variable {F:Level}
open Filter Level
section PlaceWise
variable (F) (w:Place F)
@[simp] lemma gamma_one:gamma F w {1}=0:=by
 cases w with
 | finite w => exact gamma_finite_one w
 | infinite w => simp
lemma ae_gamma_ne_one : ∀ᵐ x ∂gamma F w,x≠1:=by
 rw [ae_iff]
 rw [show {x:F.Time | ¬x≠1}={1} by ext; simp,gamma_one]
lemma gamma_lt_top {s} (hs:IsCompact s) (h1:1∉s):gamma F w s < ∞ := by
 cases w with
 | finite w => exact gamma_finite_lt_top w hs
 | infinite w => exact gamma_infinite_lt_top w hs h1
lemma lintegral_gamma_inv {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,ENNReal.ofReal x⁻¹.R*f x⁻¹ ∂gamma F w) =
   ∫⁻ x,f x ∂gamma F w:=by
 cases w with
 | finite w => exact lintegral_gamma_finite_inv w _
 | infinite w => exact lintegral_gamma_infinite_inv w hf
lemma lintegral_gamma_restr {E:Level} (h:E≤F)
  {f:E.Time → ℝ≥0∞} (hf:Measurable f) (h1:f 1=0):
  (∫⁻ x,f (restrTime h x) ∂gamma F w) = ∫⁻ x,f x ∂gamma E (below h w):=by
 cases w with
 | finite w => exact lintegral_gamma_finite_restr w h h1
 | infinite w => exact lintegral_gamma_infinite_restr w h hf
lemma gamma_preimage_restr {E:Level} (h:E≤F) {s:Set E.Time}
  (hs:MeasurableSet s) (h1:1∉s):
  gamma F w (restrTime h ⁻¹' s)=gamma E (below h w) s:=by
 have hh:=lintegral_gamma_restr F w h ((measurable_const (a:=(1:ℝ≥0∞))).indicator hs)
  (indicator_of_notMem h1 _)
 simp_rw [← indicator_comp_right] at hh
 have ht:MeasurableSet (restrTime h ⁻¹' s):=hs.preimage (Level.continuous_restrTime h).measurable
 simpa [Function.comp_def,lintegral_indicator hs,lintegral_indicator ht] using hh
lemma ae_gamma_smul : ∀ᵐ x ∂gamma F w,x.g•w=w:=by
 cases w with
 | finite w =>
   filter_upwards [ae_gamma_mem_deck w] with x hx
   rcases hx with ⟨j, -, hg⟩
   rw [Place.smul_finite,FPlace.mem_decompOver.mp (w.frobCoset_subset ℚ hg)]
 | infinite w =>
   filter_upwards [ae_gamma_infinite w] with x hx
   rw [Place.smul_infinite,IPlace.smul_eq_iff.mpr hx]
lemma integrable_gamma {f:F.Time → ℝ}
  (hm:Measurable f) (hk:HasCompactSupport f)
  {C D:ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ t, |f ⟨t,1⟩| ≤ D * |t|):
  Integrable f (gamma F w):=by
 cases w with
 | infinite w => exact integrable_gamma_infinite w hm hk hC hD
 | finite w =>
   apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
   exact (integrableOn_const (gamma_finite_lt_top w hk).ne).mono' hm.aestronglyMeasurable
    (ae_of_all _ (by simpa [Real.norm_eq_abs] using hC))
private lemma sigmaFinite_aux (μ:Measure F.Time) (h1:μ {1}=0)
  (h : ∀ s,IsCompact s → 1∉s → μ s < ∞):SigmaFinite μ:=by
 let U:=({1}:Set F.Time)ᶜ
 have:LocallyCompactSpace U:=isClosed_singleton.isOpen_compl.locallyCompactSpace
 obtain ⟨K,hK,hc⟩:=SigmaCompactSpace.exists_compact_covering (X:=U)
 let s (n:ℕ):=Subtype.val '' (K n)
 refine Measure.sigmaFinite_of_countable ((countable_range s).insert {1}) ?_ ?_
 · rintro _ (rfl|⟨n,rfl⟩)
   · rw [h1]; simp
   refine h _ ((hK n).image continuous_subtype_val) ?_
   rintro ⟨x, -, hx⟩
   exact x.prop (mem_singleton_iff.mpr hx)
 rw [sUnion_insert,sUnion_range, ← image_iUnion,hc,image_univ,Subtype.range_val]
 exact union_compl_self _
instance:SigmaFinite (gamma F w):=
 sigmaFinite_aux F _ (gamma_one F w) (fun _ => gamma_lt_top F w)
end PlaceWise
lemma eventually_inertiaOver_eq_bot (F:Level):
  ∀ᶠ w:FPlace F in cofinite,w.inertiaOver ℚ=⊥:=by
 filter_upwards [FPlace.tendsto_p.eventually (eventually_unram F)] with w hw
 rw [← Subgroup.card_eq_one,w.card_inertiaOver ℚ]
 exact (unram_iff_ramificationIdx w).mp hw
lemma tendsto_log_p (F:Level):
  Tendsto (fun w:FPlace F => Real.log w.p) cofinite atTop:=by
 refine Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
 rw [← Nat.cofinite_eq_atTop]
 exact Subtype.val_injective.tendsto_cofinite.comp FPlace.tendsto_p
lemma ae_gamma_unram (w:FPlace F) (hw:w.inertiaOver ℚ=⊥):
  ∀ᵐ x ∂gamma F (.finite w),
   ∃ j:ℤ,j≠0∧x=atom w j (w.frobOver ℚ ^ j):=by
 filter_upwards [ae_gamma_mem_deck w,ae_gamma_ne_one F (.finite w)] with x hx hn
 rcases hx with ⟨j,ht,hg⟩
 rw [FPlace.mem_frobCoset,hw,Subgroup.mem_bot,inv_mul_eq_one] at hg
 have e:x=atom w j (w.frobOver ℚ ^ j):=TimeType.ext ht hg.symm
 refine ⟨j, ?_,e⟩
 rintro rfl
 exact hn (by simpa using e)
lemma gamma_unram_log (w:FPlace F) (hw:w.inertiaOver ℚ=⊥):
  (gamma F (.finite w)).restrict {x | x.t=Real.log w.p} =
   ENNReal.ofReal (Real.log w.p)•Measure.dirac (⟨Real.log w.p,w.frobOver ℚ⟩:F.Time):=by
 set μ:=(gamma F (.finite w)).restrict {x | x.t=Real.log w.p}
 let y:F.Time:=⟨Real.log w.p,w.frobOver ℚ⟩
 have h0 : ∀ᵐ x ∂μ,x.t=Real.log w.p:=ae_restrict_mem (measurableSet_eq_fun TimeType.measurable_t measurable_const)
 have h : ∀ᵐ x ∂μ,x=y:=by
  filter_upwards [h0,ae_restrict_of_ae (ae_gamma_unram w hw)] with x hx he
  rcases he with ⟨j,_,rfl⟩
  have hj:(j:ℝ)=1:=(mul_left_inj' (log_pos w).ne').mp (by simpa using hx)
  have:j=1:=by exact_mod_cast hj
  subst j
  simp [atom,y]
 have he:μ univ=ENNReal.ofReal (Real.log w.p):=by
  simpa [μ] using gamma_finite_time_singleton_pos w (show (0:ℤ)<1 by decide)
 calc
  _=Measure.map (fun x => x) μ:=Measure.map_id.symm
  _=Measure.map (fun _ => y) μ:=Measure.map_congr h
  _=_:=by rw [Measure.map_const,he]
lemma eventually_gamma_eq_zero {s:Set F.Time} (hs:IsCompact s):
  ∀ᶠ w in cofinite,gamma F w s=0:=by
 obtain ⟨C,hC⟩:=(hs.image (show Continuous fun x:F.Time => |x.t| from TimeType.continuous_t.abs)).bddAbove
 have h : ∀ᶠ w:FPlace F in cofinite,gamma F (.finite w) s=0:=by
  filter_upwards [eventually_inertiaOver_eq_bot F,
   (tendsto_log_p F).eventually (eventually_gt_atTop C)] with w hw hlog
  suffices ∀ᵐ x ∂gamma F (.finite w),x∉s by
   simpa [ae_iff] using this
  filter_upwards [ae_gamma_unram w hw] with x hx
  rcases hx with ⟨j,hj,rfl⟩
  intro hs
  have he := @hC _ (mem_image_of_mem _ hs)
  rw [atom_t,abs_mul,abs_of_pos (log_pos w)] at he
  apply hlog.not_ge
  refine le_trans (le_mul_of_one_le_left (log_pos w).le ?_) he
  exact_mod_cast Int.one_le_abs hj
 apply eventually_cofinite.mpr
 refine (((eventually_cofinite.mp h).image Place.finite).union
  (finite_range Place.infinite)).subset ?_
 rintro (w|w) h
 · exact Or.inl ⟨w,h,rfl⟩
 · exact Or.inr ⟨w,rfl⟩
section Total
variable (F)
lemma gammaTotal_apply (s):
  gammaTotal F s = ∑' w,ENNReal.ofReal (F.mass w)*gamma F w s:=by
 rw [gammaTotal,Measure.sum_apply_of_countable]
 simp
@[simp] lemma gammaTotal_one:gammaTotal F {1}=0:=by simp [gammaTotal_apply]
lemma gammaTotal_lt_top {s} (hs:IsCompact s) (h1:1∉s):
  gammaTotal F s < ∞ := by
 rw [gammaTotal_apply]
 let t:=(eventually_cofinite.mp (eventually_gamma_eq_zero hs)).toFinset
 rw [tsum_eq_sum (s:=t)]
 · exact ENNReal.sum_lt_top.mpr fun w _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (gamma_lt_top F w hs h1)
 · intro w hw
   have:gamma F w s=0:=by simpa [t] using hw
   rw [this,mul_zero]
instance:SigmaFinite (gammaTotal F):=
 sigmaFinite_aux F _ (gammaTotal_one F) (fun _ => gammaTotal_lt_top F)
lemma lintegral_gammaTotal (f:F.Time → ℝ≥0∞):
  (∫⁻ x,f x ∂gammaTotal F) =
   ∑' w,ENNReal.ofReal (F.mass w) * ∫⁻ x,f x ∂gamma F w:=by
 rw [gammaTotal,lintegral_sum_measure]
 simp [lintegral_smul_measure]
lemma eventually_ae_gamma_eq_zero {f:F.Time → ℝ} (hk:HasCompactSupport f):
  ∀ᶠ w in cofinite,f =ᵐ[gamma F w] 0:=by
 filter_upwards [eventually_gamma_eq_zero hk] with w hw
 rw [EventuallyEq,ae_iff]
 exact measure_mono_null (subset_tsupport _) hw
lemma integrable_gammaTotal_of_all {f:F.Time → ℝ} (hk:HasCompactSupport f)
  (h : ∀ w,Integrable f (gamma F w)):
  Integrable f (gammaTotal F):=by
 unfold gammaTotal
 refine integrable_sum_measure (fun w => (h w).smul_measure ENNReal.ofReal_ne_top) ?_
 apply summable_of_hasFiniteSupport
 refine eventually_cofinite.mp ?_
 filter_upwards [eventually_ae_gamma_eq_zero F hk] with w hw
 rw [integral_smul_measure,integral_congr_ae (show (fun x => ‖f x‖) =ᵐ[gamma F w] 0 by
  filter_upwards [hw] with x hx; simp [hx])]
 simp
lemma integrable_gammaTotal {f:F.Time → ℝ}
  (hm:Measurable f) (hk:HasCompactSupport f)
  {C D:ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ t, |f ⟨t,1⟩| ≤ D * |t|):
  Integrable f (gammaTotal F):=
 integrable_gammaTotal_of_all F hk (fun _ => integrable_gamma F _ hm hk hC hD)
lemma hasSum_integral_gammaTotal {f:F.Time → ℝ} (hi:Integrable f (gammaTotal F)):
  HasSum (fun w => F.mass w * ∫ x,f x ∂gamma F w) (∫ x,f x ∂gammaTotal F):=by
 rw [gammaTotal] at *
 simpa only [integral_smul_measure,ENNReal.toReal_ofReal (F.mass_pos _).le,smul_eq_mul]
  using hasSum_integral_measure hi
end Total
lemma Level.tsum_mass_below {L:Level} (h:F≤L) (v:Place F):
  (∑' w:{w:Place L // below h w=v},L.mass w.val)=F.mass v:=by
 let:Algebra F L:=(incl h).toAlgebra
 letI:Module.Free (F:Type) (L:Type):=Module.Free.of_divisionRing _ _
 change (∑' w:{w:Place L // w.below F=v},L.mass w.val)=_
 rw [tsum_fintype]
 unfold Level.mass Level.degree
 rw [← Finset.sum_div, ← Nat.cast_sum,v.sum_localDegree L,
  ← Module.finrank_mul_finrank ℚ F L,Nat.cast_mul,Nat.cast_mul,
  mul_div_mul_right _ _ (by exact_mod_cast (Module.finrank_pos (R:=(F:Type)) (M:=(L:Type))).ne')]
lemma Level.tsum_ofReal_mass_below {L:Level} (h:F≤L) (v:Place F):
  (∑' w:{w:Place L // below h w=v},ENNReal.ofReal (L.mass w.val)) =
   ENNReal.ofReal (F.mass v):=by
 have:Finite {w:Place L // below h w=v}:=by
  let:Algebra F L:=(incl h).toAlgebra
  change Finite {w:Place L // w.below F=v}
  infer_instance
 let:=Fintype.ofFinite {w:Place L // below h w=v}
 rw [← Level.tsum_mass_below h v,tsum_fintype,tsum_fintype,
  ENNReal.ofReal_sum_of_nonneg (fun _ _ => (L.mass_pos _).le)]
lemma gammaTotal_preimage_restr {E:Level} (h:E≤F) {s:Set E.Time}
  (hs:MeasurableSet s) (h1:1∉s):
  gammaTotal F (restrTime h ⁻¹' s)=gammaTotal E s:=by
 rw [gammaTotal_apply,gammaTotal_apply,
  ← ENNReal.tsum_fiberwise _ (below h)]
 apply tsum_congr
 intro v
 rw [← Level.tsum_ofReal_mass_below h v, ← ENNReal.tsum_mul_right]
 apply tsum_congr
 intro w
 rw [gamma_preimage_restr F _ h hs h1,
  show below h w=v from w.2]
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
structure Local (μ:Measure ℝ):Prop where
 finite {s}:IsCompact s → 0∉s → μ s < ∞
 zero:μ {0} < ∞
def Compose (μ:Bool → Measure ℝ):Prop:=
 ∀ (i j:Bool) (a b c d:ℝ),a≤b → c≤d →
  0∉Icc a b → 0∉Icc c d → 0∉Icc (a+c) (b+d) →
  Disjoint (Icc a b) (Icc (a+c) (b+d)) →
  min (μ i (Icc a b)) (ENNReal.ofReal (Real.exp a)*μ j (Icc c d)) ≤
   μ (i ^^ j) (Icc (a+c) (b+d))
def rate:Bool → ℝ → ℝ
 | false => idDensity
 | true => conjDensity
def ideal (i:Bool):Measure ℝ:=
 volume.withDensity fun t => ENNReal.ofReal (rate i t)
def Scaled (s:Set ℝ) (i:Bool) (μ:Measure ℝ) (c:ℝ):Prop:=
 μ.restrict s=ENNReal.ofReal c•(ideal i).restrict s
variable {Ω:Type*} [MeasurableSpace Ω]
structure Tint (P:Measure Ω) where
 clean:Set ℝ
 clean_meas:MeasurableSet clean
 clean_pos:clean⊆Ioi 0
 clean_full : ∀ᵐ t ∂volume,0<t → t∈clean
 clean_near : ∃ δ>(0:ℝ),Ioo 0 δ⊆clean
 μ:Ω → Bool → Measure ℝ
 loc (ω i):Local (μ ω i)
 meas (i) {s}:MeasurableSet s → Measurable (fun ω => μ ω i s)
 finite (i) {s}:IsCompact s → 0∉s → (∫⁻ ω,μ ω i s ∂P) ≠ ∞
 mean (i) {s}:MeasurableSet s → s⊆clean →
  (∫⁻ ω,μ ω i s ∂P)=ideal i s
 comp : ∀ᵐ ω ∂P,Compose (μ ω)
 reflect : ∀ᵐ ω ∂P, ∀ c,
  Scaled clean false (μ ω false) c → Scaled (-clean) false (μ ω false) c
lemma rate_nonneg (i t):0≤rate i t:=by
 cases i
 · exact idDensity_nonneg t
 · exact (conjDensity_pos t).le
lemma measurable_rate (i):Measurable (rate i):=by
 cases i
 · exact measurable_idDensity
 · exact continuous_conjDensity.measurable
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
variable {μ ν:Measure ℝ}
private lemma le_of_balls [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
  (h : ∀ x, ∀ᶠ r in 𝓝[>] (0:ℝ),μ (Metric.closedBall x r)≤ν (Metric.closedBall x r)):
  μ≤ν:=by
 have cmp:μ.rnDeriv μ ≤ᵐ[μ] ν.rnDeriv μ:=by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ μ,
   Besicovitch.ae_tendsto_rnDeriv ν μ] with x h₁ h₂
  exact le_of_tendsto_of_tendsto h₁ h₂ ((h x).mono fun _ hr => ENNReal.div_le_div_right hr _)
 exact le_trans (withDensity_one.ge.trans (withDensity_mono ((Measure.rnDeriv_self μ).symm.le.trans cmp)))
  (ν.withDensity_rnDeriv_le μ)
def zoom (μ:Measure ℝ) (a:ℝ):Measure ℝ:=
 μ.comap fun x => Real.exp (a+x)
lemma zoom_apply (μ:Measure ℝ) (a s):
  zoom μ a s=μ ((fun x => Real.exp (a+x)) '' s):=
 MeasurableEmbedding.comap_apply ((by fun_prop:Continuous _).measurableEmbedding
  (fun _ _ h => add_left_cancel (Real.exp_injective h))) μ s
lemma translate_Icc (a l u:ℝ):
  (a + ·) '' Icc l u=Icc (a+l) (a+u):=by
 rw [image_add_left]
 ext x
 simp only [mem_preimage,mem_Icc]
 constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
lemma zoom_Icc (μ:Measure ℝ) (a l u):
  zoom μ a (Icc l u)=μ (Icc (Real.exp (a+l)) (Real.exp (a+u))):=by
 rw [zoom_apply, ← Real.image_exp_Icc, ← translate_Icc,image_image]
private lemma zero_not {x:ℝ} (hx:0<x) {y}:0∉Icc x y:=fun h => hx.not_ge h.1
lemma Local.zoom_lf (h:Local μ) (a):IsLocallyFiniteMeasure (zoom μ a):=by
 refine ⟨fun x => ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
 rw [zoom_Icc]
 exact h.finite isCompact_Icc (zero_not (Real.exp_pos _))
private lemma zoom_step (h:Local μ) (k:Local ν) {n:ℝ} (hn:0<n)
  (cmp : ∀ x y,0<x → x≤y → y<2*x → μ (Icc x y)≤ν (Icc (n*x) (n*y)))
  (a):zoom μ a≤zoom ν (a+Real.log n):=by
 have:=h.zoom_lf a
 have:=k.zoom_lf (a+Real.log n)
 apply le_of_balls
 intro x
 have ht : ∀ᶠ r in 𝓝[>] (0:ℝ),Real.exp (a+(x+r))<2*Real.exp (a+(x-r)):=
  mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by
   simp; linarith [Real.exp_pos (a+x)]))
 have shift y:Real.exp (a+Real.log n+y)=n*Real.exp (a+y):=by
  rw [add_comm a,add_assoc,Real.exp_add,Real.exp_log hn]
 filter_upwards [ht,self_mem_nhdsWithin] with r hr (pos:0<r)
 rw [Real.closedBall_eq_Icc,zoom_Icc,zoom_Icc,shift,shift]
 exact cmp _ _ (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) hr
variable {M:Bool → Measure ℝ}
private lemma Compose.step (h:Compose M)
  (i:Bool) {x y z t:ℝ} (hx:0<x) (hxy:x≤y) (hzt:z≤t)
  (hy:y<x+z)
  (hle:M i (Icc x y)≤M i (Icc z t)):
  M i (Icc x y)≤M false (Icc (x+z) (y+t)):=by
 have ht:=h i i _ _ _ _ hxy hzt (zero_not hx)
  (zero_not (by linarith)) (zero_not (by linarith))
  (disjoint_left.mpr fun _ a b => hy.not_ge (b.1.trans a.2))
 rw [Bool.xor_self] at ht
 refine le_trans (le_min le_rfl (hle.trans (le_mul_of_one_le_left' ?_))) ht
 simpa using hx.le
lemma Compose.amplify (h:Compose M) (l:Local (M false)) (a) (n:ℕ) (hn:1≤n):
  zoom (M false) a≤zoom (M false) (a+Real.log n):=by
 refine zoom_step l l (by positivity) ?_ a
 intro x y hx hxy hy
 induction n,hn using Nat.le_induction with
 | base => simp
 | succ n hn ih =>
   rw [Nat.cast_succ,add_comm _ 1]
   simp only [add_mul,one_mul]
   refine h.step false hx hxy (by gcongr) ?_ ih
   have:x≤(n:ℝ)*x:=le_mul_of_one_le_left hx.le (by exact_mod_cast hn)
   linarith
lemma Compose.double_minus (h:Compose M) (l : ∀ i,Local (M i))
  {s:Set ℝ} (hs:s⊆Ioi 0):
  M true s≤M false ((2*·) '' s):=by
 have amp:=zoom_step (l true) (l false) zero_lt_two (by
  intro x y hx hxy hy
  simpa [two_mul] using h.step true hx hxy hxy (by linarith) le_rfl) 0
 have t:=amp (Real.log '' s)
 rw [zoom_apply,zoom_apply,image_image,image_image,zero_add] at t
 have left:(fun x => Real.exp (0+Real.log x)) '' s=s:=
  (image_congr (g:=id) fun _ hx => by rw [zero_add,Real.exp_log (hs hx)]; rfl).trans (image_id _)
 rwa [left,image_congr (g:=(2*·)) (fun _ hx => by
  rw [Real.exp_add,Real.exp_log (hs hx),Real.exp_log zero_lt_two])] at t
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
section Meet
variable {X:Type*} [MeasurableSpace X]
private lemma meet_apply {μ:ℕ → Measure X} (h:Antitone μ)
  {s:Set X} (hs:MeasurableSet s) (fin:μ 0 s < ∞):
  (⨅ j,μ j) s = ⨅ j,μ j s:=by
 refine le_antisymm (le_iInf fun j => (iInf_le μ j) s) ?_
 let ν j:=(μ j).restrict s
 have hν:Antitone ν:=fun _ _ e => Measure.restrict_mono Subset.rfl (h e)
 have:IsFiniteMeasure (ν 0):=isFiniteMeasure_restrict.mpr fin.ne
 have add {f:ℕ → Set X} (hf : ∀ i,MeasurableSet (f i)) (hd:Pairwise (Function.onFun Disjoint f)):
   (⨅ j,ν j (⋃ i,f i)) = ∑' i, ⨅ j,ν j (f i):=by
  have eq j:(∫⁻ i,ν j (f i) ∂Measure.count)=ν j (⋃ i,f i):=by
   rw [lintegral_count,measure_iUnion hd hf]
  rw [← lintegral_count,lintegral_iInf (f:=fun j i => ν j (f i)) (fun _ => measurable_of_countable _)
   (fun _ _ e _ => hν e _) (by rw [eq]; exact measure_ne_top _ _)]
  simp only [eq]
 let m:=Measure.ofMeasurable (fun t _ => ⨅ j,ν j t) (by simp) @add
 have le:m ≤ ⨅ j,μ j:=le_iInf fun j => Measure.le_iff.mpr fun t ht =>
  (Measure.ofMeasurable_apply _ ht).trans_le ((iInf_le _ j).trans (Measure.restrict_le_self t))
 refine le_trans ?_ (le s)
 unfold m
 rw [Measure.ofMeasurable_apply _ hs]
 simp [ν]
end Meet
private lemma density_bounds {t:ℝ} (ht:0<t):
  t*idDensity t∈Icc (1/2) ((1+t)/2):=by
 constructor
 · have hp:0<1-Real.exp (-t):=by simpa using ht
   rw [idDensity_of_pos ht]
   field_simp
   linarith [Real.add_one_le_exp (-t)]
 · simpa [abs_of_pos ht] using abs_mul_idDensity_le t
private lemma log_integral (g:ℝ → ℝ≥0∞) (a l u:ℝ):
  (∫⁻ t in Icc (Real.exp (a+l)) (Real.exp (a+u)),g t) =
  ∫⁻ x in Icc l u,ENNReal.ofReal (Real.exp (a+x))*g (Real.exp (a+x)):=by
 rw [← Real.image_exp_Icc, ← translate_Icc,image_image]
 apply lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
 · intro x _
   apply HasDerivAt.hasDerivWithinAt
   simpa using ((hasDerivAt_id' x).const_add a).exp
 · exact fun _ _ _ _ h => Real.exp_le_exp.mpr (by gcongr)
private lemma ideal_bounds (a l u:ℝ):
  ideal false (Icc (Real.exp (a+l)) (Real.exp (a+u))) ∈
   Icc (ENNReal.ofReal (1/2)*volume (Icc l u))
    (ENNReal.ofReal ((1+Real.exp (a+u))/2)*volume (Icc l u)):=by
 rw [ideal,withDensity_apply _ measurableSet_Icc,log_integral]
 simp_rw [rate, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← setLIntegral_const]
 constructor
 · exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (density_bounds (Real.exp_pos _)).1
 · refine setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal
    ((density_bounds (Real.exp_pos _)).2.trans ?_)
   gcongr
   exact hx.2
def offset (j:ℕ):ℝ := -(j*Real.log 2)
namespace Tint
variable {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} (T:Tint P)
def lens (ω:Ω) (j:ℕ):=zoom (T.μ ω false) (offset j)
def tangent (ω:Ω):Measure ℝ := ⨅ j,T.lens ω j
instance (ω j):IsLocallyFiniteMeasure (T.lens ω j):=(T.loc ω false).zoom_lf _
lemma tangent_le (ω j):T.tangent ω≤T.lens ω j:=iInf_le _ _
instance (ω):IsLocallyFiniteMeasure (T.tangent ω):=
 ⟨fun x => ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),
  (T.tangent_le ω 0 _).trans_lt isCompact_Icc.measure_lt_top⟩⟩
lemma anti : ∀ᵐ ω ∂P,Antitone (T.lens ω):=by
 filter_upwards [T.comp] with ω h
 apply antitone_nat_of_succ_le
 intro j
 have e:=h.amplify (T.loc ω false) (offset (j+1)) 2 (by decide)
 push_cast at e
 rwa [show offset (j+1)+Real.log 2=offset j by unfold offset; push_cast; ring] at e
variable (l u:ℝ)
private lemma lens_mean_limit:
  Tendsto (fun j => ∫⁻ ω,T.lens ω j (Icc l u) ∂P) atTop
   (𝓝 (ENNReal.ofReal (1/2)*volume (Icc l u))):=by
 have hoff:Tendsto offset atTop atBot:=
  tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))
 have hsmall:Tendsto (fun j => Real.exp (offset j+u)) atTop (𝓝 0):=
  Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_right atBot u tendsto_id).comp hoff)
 obtain ⟨δ,hδ,h⟩:=T.clean_near
 have hi:Tendsto (fun j => ENNReal.ofReal ((1+Real.exp (offset j+u))/2)*volume (Icc l u)) atTop
   (𝓝 (ENNReal.ofReal (1/2)*volume (Icc l u))):=by
  simpa only [add_zero] using
   (ENNReal.Tendsto.mul_const (b:=volume (Icc l u)) (ENNReal.tendsto_ofReal ((hsmall.const_add 1).div_const 2))
    (Or.inr (isCompact_Icc.measure_ne_top)))
 refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
  (fun j => (ideal_bounds _ _ _).1) (fun j => (ideal_bounds _ _ _).2)).congr' ?_
 filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with j hj
 simp only [lens,zoom_Icc]
 exact (T.mean _ measurableSet_Icc fun x hx =>
  h ⟨(Real.exp_pos _).trans_le hx.1,hx.2.trans_lt hj⟩).symm
lemma tangent_paid:
  Paid P (fun ω => T.tangent ω (Icc l u))
   (ENNReal.ofReal (1/2)*volume (Icc l u)):=by
 have hm j:AEMeasurable (fun ω => T.lens ω j (Icc l u)) P:=by
  simp only [lens,zoom_Icc]
  exact (T.meas _ measurableSet_Icc).aemeasurable
 have lim : ∀ᵐ ω ∂P,Tendsto (fun j => T.lens ω j (Icc l u)) atTop
   (𝓝 (T.tangent ω (Icc l u))):=by
  filter_upwards [T.anti] with ω h
  rw [tangent,meet_apply h measurableSet_Icc isCompact_Icc.measure_lt_top]
  exact tendsto_atTop_iInf fun _ _ e => h e _
 refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hm lim,
  tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_antitone hm
   (T.anti.mono fun _ h _ _ e => h e _) ?_ lim) (T.lens_mean_limit _ _)⟩
 simp only [lens,zoom_Icc]
 exact T.finite _ isCompact_Icc fun h => (Real.exp_pos _).not_ge h.1
end Tint
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
def g (μ:Measure ℝ) (x:ℝ):ℝ:=
 (μ.rnDeriv volume x).toReal
def window (x r:ℝ):=Icc (x-r) (x+r)
structure Spot (μ:Measure ℝ) (x:ℝ):Prop where
 ne:x≠0
 finite : ∀ᶠ r in 𝓝[>] (0:ℝ),μ (window x r) < ∞
 lim:Tendsto (fun r => μ.real (window x r)/(2*r)) (𝓝[>] 0) (𝓝 (g μ x))
variable {μ:Measure ℝ}
abbrev Patches:={p:ℚ×ℚ // (0:ℝ)∉Icc (p.1:ℝ) p.2}
def patch (p:Patches):Set ℝ:=Icc p.val.1 p.val.2
lemma patch_nhds {x:ℝ} (hx:x≠0) : ∃ p,patch p∈𝓝 x:=by
 rcases hx.lt_or_gt with h|h
 · obtain ⟨a,ha⟩:=exists_rat_lt x
   obtain ⟨b,hb,hb0⟩:=exists_rat_btwn h
   exact ⟨⟨(a,b),fun e => hb0.not_ge e.2⟩,Icc_mem_nhds ha hb⟩
 · obtain ⟨a,ha0,ha⟩:=exists_rat_btwn h
   obtain ⟨b,hb⟩:=exists_rat_gt x
   exact ⟨⟨(a,b),fun e => ha0.not_ge e.1⟩,Icc_mem_nhds ha hb⟩
lemma Local.sf (h:Local μ):SigmaFinite μ:=by
 refine Measure.sigmaFinite_of_countable ((countable_range patch).insert {0}) ?_ ?_
 · rintro _ (rfl|⟨p,rfl⟩)
   · exact h.zero
   · exact h.finite isCompact_Icc p.prop
 · apply eq_univ_of_forall
   intro x
   by_cases hx:x=0
   · exact ⟨_,Or.inl rfl,hx⟩
   · obtain ⟨p,hp⟩:=patch_nhds hx
     exact ⟨_,Or.inr ⟨p,rfl⟩,mem_of_mem_nhds hp⟩
lemma Local.spot (h:Local μ) : ∀ᵐ x ∂volume,Spot μ x:=by
 have:=h.sf
 have step (p:Patches) : ∀ᵐ x ∂volume,patch p∈𝓝 x → Spot μ x:=by
  let s:=patch p
  have fin:μ s < ∞ := h.finite isCompact_Icc p.prop
  have:=isFiniteMeasure_restrict.mpr fin.ne
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (μ.restrict s) volume,
   μ.rnDeriv_lt_top volume,μ.rnDeriv_restrict volume (s:=s) measurableSet_Icc] with x lim lt e hx
  have hx':x∈s:=mem_of_mem_nhds hx
  obtain ⟨r,hr,sub⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hx
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ),Metric.closedBall x t⊆s:=by
   filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with t ht
   exact (Metric.closedBall_subset_closedBall ht).trans sub
  rw [e,indicator_of_mem hx'] at lim
  refine ⟨fun e => p.prop (e ▸ hx'),hs.mono ?_,
   ((ENNReal.tendsto_toReal lt.ne).comp lim).congr' ?_⟩
  · intro t ht
    rw [window, ← Real.closedBall_eq_Icc]
    exact (measure_mono ht).trans_lt fin
  · filter_upwards [hs,self_mem_nhdsWithin] with t ht (pos:0<t)
    rw [Function.comp_apply,Measure.restrict_eq_self _ ht,Real.volume_closedBall,
     ENNReal.toReal_div,ENNReal.toReal_ofReal (by positivity),Real.closedBall_eq_Icc]; rfl
 filter_upwards [ae_all_iff.mpr step,show ∀ᵐ x ∂volume,x≠(0:ℝ) by simp [ae_iff]] with x hstep hx
 obtain ⟨p,hp⟩:=patch_nhds hx
 exact hstep p hp
lemma g_nonneg (μ x):0≤g μ x:=ENNReal.toReal_nonneg
lemma measurable_g (μ):Measurable (g μ):=(μ.measurable_rnDeriv _).ennreal_toReal
variable {x:ℝ}
lemma scaled_rad {a:ℝ} (ha:0<a):Tendsto (a * ·) (𝓝[>] 0) (𝓝[>] 0):=
 tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
  (s:=Ioi (0:ℝ)) (a:=0) (tendsto_id.const_mul a)),Eventually.mono self_mem_nhdsWithin fun _ => mul_pos ha⟩
lemma Spot.scaled (h:Spot μ x) {a:ℝ} (ha:0<a):
  Tendsto (fun r => μ.real (window x (a*r))/(2*r)) (𝓝[>] 0) (𝓝 (a*g μ x)):=by
 refine ((h.lim.comp (scaled_rad ha)).const_mul a).congr' ?_
 filter_upwards [self_mem_nhdsWithin] with r (hr:0<r)
 rw [Function.comp_apply]
 field_simp
lemma avoid_zero (hx:x≠0):
  ∀ᶠ r in 𝓝[>] (0:ℝ),0∉window x r:=by
 filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr hx))] with r hr e
 exact hr.not_ge (abs_le.mpr ⟨by linarith [e.2],by linarith [e.1]⟩)
variable {M:Bool → Measure ℝ} {i j:Bool} {y:ℝ}
lemma Compose.central (h:Compose M) {a b:ℝ} (ha:0<a) (hb:0<b)
  (hx:Spot (M i) x) (hy:Spot (M j) y) (hz:Spot (M (i ^^ j)) (x+y)):
  min (a*g (M i) x) (Real.exp x*(b*g (M j) y)) ≤
   (a+b)*g (M (i ^^ j)) (x+y):=by
 have hab:=add_pos ha hb
 have te:Tendsto (fun r => Real.exp (x-a*r)) (𝓝[>] 0) (𝓝 (Real.exp x)):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using (show Continuous (fun r => Real.exp (x-a*r)) by fun_prop).tendsto 0
 refine le_of_tendsto_of_tendsto ((hx.scaled ha).min (te.mul (hy.scaled hb))) (hz.scaled hab) ?_
 filter_upwards [self_mem_nhdsWithin,(scaled_rad ha).eventually hx.finite,
  (scaled_rad hb).eventually hy.finite,(scaled_rad hab).eventually hz.finite,
  (scaled_rad ha).eventually (avoid_zero hx.ne),
  (scaled_rad hb).eventually (avoid_zero hy.ne),
  (scaled_rad hab).eventually (avoid_zero hz.ne),
  (scaled_rad (add_pos ha hab)).eventually (avoid_zero hy.ne)]
  with r (hr:0<r) fx fy fz nx ny nz nd
 have e:=h i j _ _ _ _
  (by linarith [mul_pos ha hr]) (by linarith [mul_pos hb hr]) nx ny
 rw [show x-a*r+(y-b*r)=x+y-(a+b)*r by ring,
  show x+a*r+(y+b*r)=x+y+(a+b)*r by ring] at e
 have dis:Disjoint (window x (a*r)) (window (x+y) ((a+b)*r)):=
  disjoint_left.mpr fun _ tx tz => nd ⟨by linarith [tx.2,tz.1],by linarith [tx.1,tz.2]⟩
 have ht:=ENNReal.toReal_mono fz.ne (e nz dis)
 change (min ((M i) (window x _)) (_*(M j) (window y _))).toReal≤_ at ht
 rw [ENNReal.toReal_min fx.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fy.ne),
  ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht
 rw [← mul_div_assoc,min_div_div_right (by positivity)]
 exact div_le_div_of_nonneg_right ht (by positivity)
lemma Compose.double (h:Compose M)
  (hx:Spot (M i) x) (hy:Spot (M false) (2*x)):
  g (M i) x≤(1+Real.exp (-x))*g (M false) (2*x):=by
 have z:Spot (M (i ^^ i)) (x+x):=by simpa [two_mul] using hy
 simpa [← mul_assoc, ← Real.exp_add,two_mul] using h.central one_pos (Real.exp_pos (-x)) hx hx z
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {μ:Measure ℝ} [IsLocallyFiniteMeasure μ]
omit [IsLocallyFiniteMeasure μ] in
private lemma dense_shifts (h : ∀ n:ℕ,0<n → μ.map (Real.log n + ·)=μ):
  Dense {x | μ.map (x + ·)=μ}:=by
 have ratio {r s:ℝ} (hr:μ.map (r + ·)=μ) (hs:μ.map (s + ·)=μ):
   μ.map (r-s + ·)=μ:=by
  calc
   _=(μ.map (s + ·)).map (r-s + ·):=by rw [hs]
   _=_:=by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, ← add_assoc]
 refine dense_of_exists_between fun a b hab => ?_
 obtain ⟨q,hq,kq⟩:=exists_rat_btwn (Real.exp_lt_exp.mpr hab)
 have pos:(0:ℝ)<q:=(Real.exp_pos _).trans hq
 have hn:0<q.num:=Rat.num_pos.mpr (by exact_mod_cast pos)
 have hd:=q.den_pos
 refine ⟨Real.log q, ?_,(Real.lt_log_iff_exp_lt pos).mpr hq,(Real.log_lt_iff_lt_exp pos).mpr kq⟩
 rw [Rat.cast_def,Real.log_div (by positivity) (by positivity)]
 apply ratio _ (h _ hd)
 simpa only [show (q.num.toNat:ℝ)=(q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn.le]
  using h q.num.toNat (by omega)
private lemma all_shifts (h : ∀ n:ℕ,0<n → μ.map (Real.log n + ·)=μ):
  μ.IsAddLeftInvariant:=by
 refine ⟨fun x => ?_⟩
 have:IsLocallyFiniteMeasure (μ.map (x + ·)):=by
  refine ⟨fun y => ⟨Icc (y-1) (y+1),Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc,
   show x = - -x by simp, ← image_add_left,translate_Icc]
  exact isCompact_Icc.measure_lt_top
 refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
 have cont:Continuous fun a => ∫ t,f t ∂μ.map (a + ·):=by
  conv => enter [1,a]; rw [integral_map (by fun_prop) (by exact f.continuous.aestronglyMeasurable)]
  rw [continuous_iff_continuousAt]
  intro b
  refine ContinuousOn.continuousAt (s:=Icc (b-1) (b+1)) ?_ (Icc_mem_nhds (by linarith) (by linarith))
  refine continuousOn_integral_of_compact_support
   (IsCompact.add f.hasCompactSupport (isCompact_Icc (a:=b-1) (b:=b+1)).neg) ?_ ?_
  · unfold Function.uncurry
    fun_prop
  · intro a t ha ht
    by_contra ff
    exact ht ⟨a+t,subset_closure ff, -a,neg_mem_neg.mpr ha,by ring⟩
 exact closure_minimal (by intro a (ha:μ.map _=μ); rw [Set.mem_ofPred,ha])
  (isClosed_eq cont continuous_const) (dense_shifts h x)
namespace Tint
variable {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} (T:Tint P)
private lemma shift_le (n:ℕ) (hn:0<n):
  ∀ᵐ ω ∂P,(T.tangent ω).map (Real.log n + ·)≤T.tangent ω:=by
 filter_upwards [T.comp] with ω h
 refine le_iInf fun j => Measure.le_iff.mpr fun s hs => ?_
 rw [Measure.map_apply (by fun_prop) hs]
 refine (T.tangent_le ω j _).trans ?_
 refine (h.amplify (T.loc ω false) (offset j) n hn _).trans ?_
 rw [zoom_apply,lens,zoom_apply]
 apply measure_mono
 rintro _ ⟨x,hx,rfl⟩
 exact ⟨Real.log n+x,hx,by simp only [add_assoc]⟩
private lemma shift_eq (n:ℕ) (hn:0<n):
  ∀ᵐ ω ∂P,(T.tangent ω).map (Real.log n + ·)=T.tangent ω:=by
 refine Paid.saturate_measure (fun j:ℕ => Icc (-(j:ℝ)) j) ?_ ?_ (T.shift_le n hn)
 · apply eq_univ_of_forall
   intro x
   obtain ⟨j,hj⟩:=exists_nat_ge |x|
   exact mem_iUnion.mpr ⟨j,abs_le.mp hj⟩
 · intro j
   refine ⟨_,ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_ne_top,
    ?_,T.tangent_paid _ _⟩
   rw [show Real.log n = - -Real.log n by simp]
   simp_rw [Measure.map_apply (measurable_const_add _) measurableSet_Icc, ← image_add_left,translate_Icc]
   simpa only [Real.volume_Icc,add_sub_add_left_eq_sub] using
    T.tangent_paid (-Real.log n + -(j:ℝ)) (-Real.log n+j)
private lemma invariant : ∀ᵐ ω ∂P,(T.tangent ω).IsAddLeftInvariant:=by
 filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (T.shift_eq n))] with ω h
 exact all_shifts h
private lemma normalized:Paid P (fun ω => T.tangent ω (Icc 0 2)) 1:=by
 have h:=T.tangent_paid 0 2
 rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)] at h
 norm_num at h
 exact h
lemma haar : ∃ c:Ω → ℝ,UnitPaid P c ∧
  ∀ᵐ ω ∂P,ENNReal.ofReal (c ω/2)•volume≤zoom (T.μ ω false) 0:=by
 let c ω:=(T.normalized.meas.mk _ ω).toReal
 have eq:(fun ω => T.tangent ω (Icc 0 2)) =ᵐ[P] (fun ω => ENNReal.ofReal (c ω)):=by
  filter_upwards [T.normalized.meas.ae_eq_mk] with ω h
  dsimp [c]
  rw [← h,ENNReal.ofReal_toReal isCompact_Icc.measure_ne_top]
 refine ⟨c,⟨fun _ => ENNReal.toReal_nonneg,T.normalized.meas.measurable_mk.ennreal_toReal,
  T.normalized.congr eq⟩, ?_⟩
 filter_upwards [T.invariant,eq] with ω h e
 let d:ℝ≥0∞ := (T.tangent ω).addHaarScalarFactor volume
 have eqν:T.tangent ω=d•volume:=
  Measure.isAddLeftInvariant_eq_smul_of_regular (T.tangent ω) volume
 rw [eqν,Measure.smul_apply,smul_eq_mul,Real.volume_Icc] at e
 norm_num at e
 rw [ENNReal.ofReal_div_of_pos (by norm_num), ← e]
 norm_num
 rw [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num), ← eqν]
 simpa [lens,offset] using T.tangent_le ω 0
end Tint
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
def smooth (μ:Measure ℝ):Measure ℝ:=
 volume.withDensity fun x => ENNReal.ofReal (g μ x)
lemma smooth_le (μ:Measure ℝ):smooth μ≤μ:=
 (withDensity_mono (Eventually.of_forall fun _ => ENNReal.ofReal_toReal_le)).trans
  (μ.withDensity_rnDeriv_le volume)
variable {μ:Measure ℝ} {i:Bool} {c:ℝ} {s:Set ℝ}
lemma Local.smooth_restrict (h:Local μ) (hs:MeasurableSet s)
  (ac:μ.restrict s≪volume):
  (smooth μ).restrict s=μ.restrict s:=by
 have:=h.sf
 calc
  _=volume.withDensity ((μ.restrict s).rnDeriv volume):=by
   rw [smooth,restrict_withDensity hs, ← withDensity_indicator hs]
   apply withDensity_congr_ae
   filter_upwards [μ.rnDeriv_restrict volume hs,μ.rnDeriv_lt_top volume] with x hx fin
   rw [hx]
   by_cases hx:x∈s <;> simp [hx,g,ENNReal.ofReal_toReal fin.ne]
  _=_:=Measure.withDensity_rnDeriv_eq _ _ ac
lemma Scaled.ac (e:Scaled s i μ c):μ.restrict s≪volume:=by
 rw [e]
 apply Measure.AbsolutelyContinuous.smul_left
 exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
  (withDensity_absolutelyContinuous _ _)
lemma smul_ideal (hc:0≤c):
  ENNReal.ofReal c•ideal i=volume.withDensity (fun x => ENNReal.ofReal (c*rate i x)):=by
 simp_rw [ENNReal.ofReal_mul hc]
 exact (withDensity_smul _ (measurable_rate i).ennreal_ofReal).symm
lemma Scaled.density (e:Scaled s i μ c) (hc:0≤c) (h:Local μ) (hs:MeasurableSet s):
  ∀ᵐ x ∂volume,x∈s → g μ x=c*rate i x:=by
 have eq:=(h.smooth_restrict hs e.ac).trans e
 rw [← Measure.restrict_smul,smul_ideal hc,smooth,restrict_withDensity hs,restrict_withDensity hs,
  withDensity_eq_iff_of_sigmaFinite (measurable_g μ).ennreal_ofReal.aemeasurable
   ((measurable_rate i).const_mul c).ennreal_ofReal.aemeasurable] at eq
 rw [← ae_restrict_iff' hs]
 filter_upwards [eq] with x hx
 exact (ENNReal.ofReal_eq_ofReal_iff (g_nonneg μ x) (mul_nonneg hc (rate_nonneg _ _))).mp hx
namespace Tint
variable {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} (T:Tint P)
lemma fill {c} (hc:UnitPaid P c)
  (lo : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,0<x → c ω*rate i x≤g (T.μ ω i) x):
  ∀ᵐ ω ∂P,Scaled T.clean i (T.μ ω i) (c ω):=by
 change (fun ω => (T.μ ω i).restrict T.clean) =ᵐ[P] _
 have p₀:Nonempty Patches:=(patch_nhds one_ne_zero).nonempty
 refine (Paid.saturate_measure (fun p => patch p∪T.cleanᶜ) ?_ ?_ ?_).symm
 · apply eq_univ_of_forall
   intro x
   by_cases hx:x∈T.clean
   · obtain ⟨p,h⟩:=patch_nhds (show 0<x from T.clean_pos hx).ne'
     exact mem_iUnion.mpr ⟨p,Or.inl (mem_of_mem_nhds h)⟩
   · exact mem_iUnion.mpr ⟨p₀.some,Or.inr hx⟩
 · intro p
   have hm:=(show MeasurableSet (patch p) from measurableSet_Icc).inter T.clean_meas
   have e:=T.mean i hm inter_subset_right
   simp only [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' T.clean_meas,
    union_inter_distrib_right,compl_inter_self,union_empty]
   refine ⟨_, ?_,hc.mul _,(T.meas i hm).aemeasurable,e⟩
   rw [← e]
   exact ne_top_of_le_ne_top (T.finite i isCompact_Icc p.prop)
    (lintegral_mono fun _ => measure_mono inter_subset_left)
 · filter_upwards [lo] with ω h
   refine le_trans ?_ (Measure.restrict_mono Subset.rfl (smooth_le _))
   rw [← Measure.restrict_smul,smul_ideal (hc.nonneg ω),smooth,
    restrict_withDensity T.clean_meas,restrict_withDensity T.clean_meas]
   exact withDensity_mono ((ae_restrict_iff' T.clean_meas).mpr (h.mono fun x hx hx' =>
    ENNReal.ofReal_le_ofReal (hx (T.clean_pos hx'))))
end Tint
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.H.Approx
open H2 Set Filter Filter MeasureTheory
open scoped Topology
section Stochastic
variable {X:Type*} [Lattice X] [Shifted X] [FiniteArea X] {y z:X}
lemma displacement_tail (x:X) (h:y≤z) (t:ℝ):
  disp x y (Ici t)≤disp x z (Ici t):=by
 have grad (v:X) (a b:ℝ):
   (b-a) * -((disp x v (Ici a)).toReal)≤gap v (shift b x)-gap v (shift a x):=by
  rw [← disp_call, ← disp_call]
  exact P2.subgradient_call measurable_id' (disp_integrable ..) _ _
 obtain ⟨s,sm,l,hs⟩:=exists_seq_strictMono_tendsto t
 have eq:Ici t = ⋂ n,Ici (s n):=by
  ext
  rw [mem_iInter]
  exact ⟨fun e n => (l n).le.trans e,fun e => le_of_tendsto' hs e⟩
 have anti:Antitone (fun n => Ici (s n)):=
  fun _ _ e => Ici_subset_Ici.mpr (sm.monotone e)
 conv_rhs => rw [eq,anti.measure_iInter
  (fun _ => measurableSet_Ici.nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
 refine le_iInf fun n => (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  (le_of_mul_le_mul_left ?_ (sub_pos.mpr (l n)))
 linarith only [grad y t (s n),grad z (s n) t,
  gap_rect h (monotone_shift_left x (l n).le)]
lemma displacement_upper (x:X) (h:y≤z) {S:Set ℝ} (m:MeasurableSet S)
  (up:IsUpperSet S):disp x y S≤disp x z S:=by
 rw [m.measure_eq_iSup_isCompact (disp x y)]
 refine iSup_le fun K => iSup_le fun hs => iSup_le fun hc => ?_
 rcases K.eq_empty_or_nonempty with rfl | ne
 · simp
 obtain ⟨t,mem,low⟩:=hc.exists_isLeast ne
 exact le_trans (measure_mono low) ((displacement_tail x h t).trans
  (measure_mono fun _ he => up he (hs mem)))
lemma displacement_lower (x:X) (h:y≤z) {S:Set ℝ} (m:MeasurableSet S)
  (lo:IsLowerSet S):disp x z S≤disp x y S:=by
 rw [← compl_compl S,measure_compl m.compl (measure_ne_top _ _),
  measure_compl m.compl (measure_ne_top _ _),disp_univ,disp_univ]
 exact tsub_le_tsub_left (displacement_upper x h m.compl lo.compl) _
private lemma integral_layer_le {μ ν:Measure ℝ} {f:ℝ → ℝ}
  (i:Integrable f μ) (j:Integrable f ν) (pos : ∀ r,0≤f r)
  (h : ∀ t,μ {r | t≤f r}≤ν {r | t≤f r}):
  ∫ r,f r ∂μ ≤ ∫ r,f r ∂ν:=by
 have step (p:Measure ℝ) (a:Integrable f p):=
  (ofReal_integral_eq_lintegral_ofReal a (.of_forall pos)).trans
   (lintegral_eq_lintegral_meas_le p (.of_forall pos) a.aemeasurable)
 rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg pos),step μ i,step ν j]
 exact lintegral_mono h
lemma displacement_mono {x:X} (h:y≤z) {f:ℝ → ℝ} (m:Monotone f)
  (i:Integrable f (disp x y)) (j:Integrable f (disp x z)):
  ∫ r,f r ∂disp x y ≤ ∫ r,f r ∂disp x z:=by
 have step (μ:Measure ℝ) (hi:Integrable f μ):
   (∫ r,f r ∂μ)=(∫ r,max (f r) 0 ∂μ)-(∫ r,max (-f r) 0 ∂μ):=by
  refine Eq.trans ?_ (integral_sub hi.pos_part hi.neg.pos_part)
  exact integral_congr_ae (.of_forall fun _ => (posPart_sub_negPart _).symm)
 rw [step _ i,step _ j]
 refine sub_le_sub (integral_layer_le i.pos_part j.pos_part (fun _ => le_max_right ..) ?_)
  (integral_layer_le j.neg.pos_part i.neg.pos_part (fun _ => le_max_right ..) ?_)
 · intro t
   exact displacement_upper x h
    (measurableSet_le measurable_const (m.measurable.max measurable_const))
    (fun _ _ e l => l.trans (max_le_max (m e) le_rfl))
 · intro t
   exact displacement_lower x h
    (measurableSet_le measurable_const (m.measurable.neg.max measurable_const))
    (fun _ _ e l => l.trans (max_le_max (neg_le_neg (m e)) le_rfl))
end Stochastic
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
 {x y z:X} {u d j a b c C:ℝ}
structure Moment (x y:X) (d a:ℝ):Prop where
 integrable:Integrable (fun r => Real.exp (r/d)) (disp x y)
 integral:(∫ r,Real.exp (r/d) ∂disp x y)=Real.exp (a/d)
namespace Moment
open Real (exp)
lemma shift_both (h:Moment x y d a) (r s:ℝ):
  Moment (shift r x) (shift s y) d (a+(s-r)):=by
 constructor
 · rw [disp_shift,integrable_map_measure (by fun_prop) (by fun_prop)]
   simp only [Function.comp_def,add_div,Real.exp_add]
   exact h.integrable.mul_const _
 · rw [disp_shift,integral_map (by fun_prop) (by fun_prop)]
   simp only [add_div,Real.exp_add,integral_mul_const,h.integral]
lemma shift_right (h:Moment x y d a) (s:ℝ):
  Moment x (shift s y) d (a+s):=by simpa using h.shift_both 0 s
lemma shift_left (h:Moment x y d a) (s:ℝ):
  Moment (shift s x) y d (a-s):=by simpa [sub_eq_add_neg] using h.shift_both s 0
lemma mono (hd:0<d) (h:Moment x y d a) (k:Moment x z d b)
  (l:y≤z):a≤b:=by
 rw [← div_le_div_iff_of_pos_right hd, ← Real.exp_le_exp,
  ← h.integral, ← k.integral]
 exact displacement_mono l (fun _ _ e =>
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right e hd.le)) h.integrable k.integrable
private def rem (d r:ℝ):ℝ:=exp (r/d)-1-r/d-r^2/(2*d^2)
private lemma rem_mono (hd:0<d):Monotone (rem d):=by
 refine monotone_of_hasDerivAt_nonneg
  (f':=fun r => (exp (r/d)-1-r/d)/d) (fun r => ?_)
  (fun r => div_nonneg (by linarith [Real.add_one_le_exp (r/d)]) hd.le)
 have D:=(hasDerivAt_id' r).div_const d
 convert!  ((D.exp.sub_const 1).sub D).sub
  (((hasDerivAt_id' r).pow 2).div_const (2*d^2)) using 1
 field_simp
 ring
private lemma irem (h:Moment x y d a):Integrable (rem d) (disp x y):=
 ((h.integrable.sub (integrable_const 1)).sub
  ((disp_integrable ..).div_const _)).sub ((disp_integrable_sq ..).div_const _)
variable (mass1:mass X=1)
include mass1
private lemma rem_eq [Tight X] (h:Moment x y d a):
  (∫ r,rem d r ∂disp x y) =
   exp (a/d)-1-(vol y-vol x)/d-dist x y^2/(2*d^2):=by
 have I:=h.integrable
 have U:=integrable_const (μ:=disp x y) (1:ℝ)
 have V:=(disp_integrable x y).div_const d
 unfold rem
 erw [integral_sub ((I.sub U).sub V) ((disp_integrable_sq ..).div_const _),
  integral_sub (I.sub U) V,integral_sub I U,
  integral_div,integral_div,h.integral,disp_mean,
  (near x y).disp_sq,integral_const,disp_real_univ,mass1,one_smul]
private lemma bracket [Tight X] (hd:0<d) (h:Moment x y d a) (k:Moment x z d a)
  (center:vol x=vol z) (hc:0≤c) (cs:c≤d)
  (lo : shift (-c) z ≤ y) (hi : y ≤ shift c z) :
  |d*(vol z-vol y)-(dist x y^2-dist x z^2)/2| ≤
   2*d*c*(exp (a/d)-1)+2*c^2*exp (a/d):=by
 let R (w:X):=d^2 * ∫ r,rem d r ∂disp x w
 have mono {v w:X} {p q:ℝ} (l:Moment x v d p) (r:Moment x w d q) (e:v≤w):
   R v≤R w:=
  mul_le_mul_of_nonneg_left (displacement_mono e (rem_mono hd) l.irem r.irem) (sq_nonneg _)
 have rform {v:X} {p} (l:Moment x v d p):
   R v=d^2*(exp (p/d)-1)-d*(vol v-vol z)-dist x v^2/2:=by
  unfold R
  rw [l.rem_eq mass1,center]
  field_simp
 have eq:R y-R z =
   d*(vol z-vol y)-(dist x y^2-dist x z^2)/2:=by rw [rform h,rform k]; ring
 rw [← eq]
 have H:=k.shift_right c
 have L:=k.shift_right (-c)
 calc |R y-R z|
  _≤R (shift c z)-R (shift (-c) z):=by
   rw [abs_sub_le_iff]
   exact ⟨sub_le_sub (mono h H hi) (mono L k (shift_le_self (neg_nonpos.mpr hc) z)),
    sub_le_sub (mono k H (le_shift_self hc z)) (mono L h lo)⟩
  _=d^2*exp (a/d)*(exp (c/d)-exp (-c/d))-2*d*c:=by
   rw [rform H,rform L,dist_sq_shift_right,dist_sq_shift_right,
    center,vol_shift,vol_shift,mass1,add_div a,add_div a,Real.exp_add,Real.exp_add]
   ring
  _≤d^2*exp (a/d)*(2*(c/d)+2*(c/d)^2)-2*d*c:=by
   gcongr
   have hb : |c/d| ≤ 1:=by
    rw [abs_of_nonneg (by positivity:0≤c/d)]
    exact (div_le_one hd).mpr cs
   linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hb)).2,
    Real.add_one_le_exp (-c/d),sq_nonneg (c/d),neg_div d c]
  _=_:=by field_simp; ring
omit mass1 in
private lemma small_exp (hj:2≤j) (w:ℝ):
  exp (w/j)≤1+w/j+4/j^2*(exp w+exp (-w)):=by
 have jpos:0<j:=by linarith
 have f (v:ℝ) (hv:0≤v):
   exp (v/j)+exp (-(v/j))-2≤4/j^2*exp v:=by
  have low:1≤exp (v/j):=Real.one_le_exp (by positivity)
  have h:exp (v/j)-1≤(2/j)*exp (v/2):=by
   have hc:=convexOn_exp.2 (mem_univ (v/2)) (mem_univ 0)
    (show 0≤2/j from by positivity) (sub_nonneg.mpr ((div_le_one jpos).mpr hj))
    (add_sub_cancel ..)
   rw [smul_eq_mul,show (2/j)*(v/2)=v/j by ring,
    smul_zero,add_zero,smul_eq_mul,smul_eq_mul,Real.exp_zero] at hc
   linarith [show 0≤2/j from by positivity]
  calc
   _=(exp (v/j)-1)^2/exp (v/j):=by
    rw [Real.exp_neg]
    field_simp
    ring
   _≤(exp (v/j)-1)^2:=div_le_self (sq_nonneg _) low
   _≤((2/j)*exp (v/2))^2:=pow_le_pow_left₀ (sub_nonneg.mpr low) h _
   _=_:=by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
 have hn:=Real.add_one_le_exp (-(w/j))
 rcases le_total 0 w with hw|hw
 · linarith [f w hw,show 0≤4/j^2*exp (-w) by positivity]
 · have h:=f (-w) (by linarith)
   rw [neg_div,neg_neg] at h
   linarith [show 0≤4/j^2*exp w by positivity]
private lemma small (hj:2≤j) (center:vol x=vol z)
  (f:Moment x z (u*j) a) (g:Moment x z u b) (h:Moment z x u c):
  exp (a/(u*j))≤1+4/j^2*(exp (b/u)+exp (c/u)):=by
 have k:Integrable (fun r => exp (-(r/u))) (disp x z):=by
  have:=h.integrable
  rw [disp_swap x z,integrable_map_measure (by fun_prop) (by fun_prop)] at this
  simpa [Function.comp_def,neg_div] using this
 rw [← f.integral, ← g.integral, ← h.integral,disp_swap x z,
  integral_map (by fun_prop) (by fun_prop)]
 simp_rw [neg_div]
 have p:=integrable_const (μ:=disp x z) (1:ℝ)
 have q:=(disp_integrable x z).div_const (u*j)
 have le:=integral_mono f.integrable
  ((p.add q).add ((g.integrable.add k).const_mul (4/j^2)))
  (fun r => by simpa only [Pi.add_apply, ← div_div] using small_exp hj (r/u))
 erw [integral_add (p.add q) ((g.integrable.add k).const_mul _),
  integral_add p q,integral_div,disp_mean,center,sub_self,zero_div,add_zero,
  integral_const,disp_real_univ,mass1,one_smul,
  integral_const_mul,integral_add g.integrable k] at le
 exact le
variable [Tight X] {B:ℝ}
private lemma matching (hj:2≤j) (upos:0<u) (center:vol x=vol z)
  (h:Moment x y (u*j) a) (k:Moment x z (u*j) a)
  (plus:Moment x z u b) (minus:Moment z x u c)
  (hp:b≤u*C) (hm:c≤u*C)
  (bp:0≤B) (big:2*B≤u*j)
  (lo : shift (-(2*B)) z ≤ y) (hi : y ≤ shift (2*B) z) :
  |j*(vol z-vol y)-(dist x y^2-dist x z^2)/(2*u)| ≤
   (4*B*(8*exp C))/j+(8*B^2*(1+8*exp C))/u:=by
 have jp:0<j:=by linarith
 have m:exp (a/(u*j))-1≤8*exp C/j^2:=by
  have l:=small mass1 hj center k plus minus
  apply (sub_le_iff_le_add'.mpr l).trans
  calc
   _≤4/j^2*(exp C+exp C):=by
    gcongr
    · exact (div_le_iff₀' upos).mpr hp
    · exact (div_le_iff₀' upos).mpr hm
   _=_:=by ring
 have m':exp (a/(u*j))≤1+8*exp C:=
  sub_le_iff_le_add'.mp (m.trans (div_le_self (by positivity) (by nlinarith [hj])))
 apply le_of_mul_le_mul_left _ upos
 conv_lhs => lhs; rw [← abs_of_pos upos]
 rw [← abs_mul,mul_sub, ← mul_assoc]
 rw [← div_div,mul_div_cancel₀ _ upos.ne']
 apply (bracket mass1 (by positivity) h k center (by positivity) big lo hi).trans
 calc
  _≤2*(u*j)*(2*B)*(8*exp C/j^2)+2*(2*B)^2*(1+8*exp C):= add_le_add (mul_le_mul_of_nonneg_left m (by positivity))

    (mul_le_mul_of_nonneg_left m' (by positivity))
  _=_:=by field_simp; ring
omit [Tight X] in
lemma volume (hd:0<d) (h:Moment x y d a):
  vol y-vol x≤a:=by
 have k:=h.shift_right (-a)
 rw [add_neg_cancel] at k
 have t:=(disp_integrable x (shift (-a) y)).div_const d
 have le:=integral_mono (t.add (integrable_const (1:ℝ))) k.integrable
  (fun r => Real.add_one_le_exp (r/d))
 erw [integral_add t (integrable_const _),integral_div,disp_mean,integral_const,
  k.integral,zero_div,Real.exp_zero,disp_real_univ,vol_shift,mass1,
  one_smul,mul_one] at le
 have g:=(div_le_iff₀ hd).mp (add_le_iff_nonpos_left.mp le)
 linarith
lemma estimate {p q v:ℝ} (hj:2≤j) (upos:0<u)
  (h:Moment x y (u*j) a) (k:Moment x z (u*j) b)
  (plus:Moment x z u p) (minus:Moment z x u q)
  (hp:p≤u*C) (hm:q≤u*C)
  (vx:vol x-vol z=u*v)
  (bp:0≤B) (big:2*B≤u*j)
  (lo : shift (-B) z ≤ y) (hi : y ≤ shift B z) :
  |j*(a-b)-(j+v)*(vol y-vol z) -
   (dist x y^2-dist x z^2)/(2*u)| ≤
   (4*B*(8*exp (2*C)))/j+(8*B^2*(1+8*exp (2*C)))/u+(2*B^2)/u:=by
 have dp:0<u*j:=mul_pos upos (by linarith)
 let r := -(u*v)
 let s:=b-a
 have vr:vol (shift r x)=vol z:=by rw [vol_shift,mass1]; dsimp [r]; linarith
 have sr : |s| ≤ B:=by
  have l:=mono dp (k.shift_right _) h lo
  have u':=mono dp h (k.shift_right _) hi
  rw [abs_le]; dsimp [s]; constructor <;> linarith
 have vy : |vol y-vol z| ≤ B:=by
  have l:=vol_mono lo; have u':=vol_mono hi
  rw [vol_shift,mass1] at l u'
  rw [abs_le]; constructor <;> linarith
 have n:=h.shift_both r s
 rw [show a+(s-r)=b-r by dsimp [s]; ring] at n
 have l : shift (-(2*B)) z ≤ shift s y := by
  apply le_trans _ (monotone_shift _ lo)
  rw [shift_shift]; apply monotone_shift_left; linarith [(abs_le.mp sr).1]
 have u' : shift s y ≤ shift (2*B) z := by
  apply (monotone_shift _ hi).trans
  rw [shift_shift]; apply monotone_shift_left; linarith [(abs_le.mp sr).2]
 have main:=matching mass1 (C:=2*C) hj upos vr n (k.shift_left r)
  (plus.shift_left r) (minus.shift_right r)
  (by dsimp [r]; linarith only [vx,hp,hm,minus.volume mass1 upos])
  (by dsimp [r]; linarith only [vx,hp,hm,plus.volume mass1 upos])
  bp big l u'
 let err:=(2*s*(vol y-vol z)+s^2)/(2*u)
 have e : |err| ≤ 2*B^2/u:=by
  dsimp [err]
  rw [abs_div,abs_of_pos (by positivity:0<2*u), ← div_div]
  apply div_le_div_of_nonneg_right _ upos.le
  apply (div_le_iff₀ (by norm_num:(0:ℝ)<2)).mpr
  refine (abs_add_le ..).trans ?_
  calc
   _≤2*B*B+B^2:=by rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num:(0:ℝ)<2)]; gcongr
   _≤_:=by nlinarith
 apply le_trans _ (add_le_add main e)
 apply le_trans _ (abs_add_le ..)
 rw [dist_sq_shift_right,vr,dist_sq_shift,dist_sq_shift,vol_shift,mass1]
 apply le_of_eq
 congr 1
 dsimp [r,s,err]
 field_simp
 ring
end Moment
end CurveBSD.BSD.H.Approx
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Pencil.Lens
open PowerSeries Filter Real
open scoped Classical
variable {P:Pencil}
structure Guide (e:P.Lens) where
 B:P.Ray → e.R
 total : ∑ i,B i=1
 dvd : ∀ i f,f∈e.J → e.delta i∣B i*f
variable (e:P.Lens)
lemma guide (full:P.IsFull):Nonempty (Guide e):=by
 let T (i):Ideal e.R:=Submodule.colon (Ideal.span {e.delta i}) e.J
 let I := ⨆ i,T i
 suffices one:1∈I by
  obtain ⟨B,hB,h⟩:=(Submodule.mem_iSup_iff_exists_finsupp T 1).mp one
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  exact ⟨⟨_,h,fun i f hf ↦
   Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp (hB i) f hf)⟩⟩
 apply e.patch full I
 · refine Ideal.span_le.mpr ?_
   rintro _ ⟨i,rfl⟩
   exact le_iSup T i (Submodule.mem_colon.mpr (fun _ _ ↦
    Ideal.mem_span_singleton.mpr (dvd_mul_right ..)))
 intro x
 obtain ⟨i,hi⟩:=e.exists_regular x full
 have fg:Submodule.FG e.J:=Submodule.fg_span (Set.finite_range _)
 obtain ⟨b,hb,hb'⟩:=Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
  (I:=e.center x) fg le_rfl (e.cotangent full x hi)
 refine ⟨b,le_iSup T i (Submodule.mem_colon.mpr (fun f hf ↦
  hb' (Submodule.smul_mem_pointwise_smul f b e.J hf))), ?_⟩
 have h:e.value x x (b-1)=0:=hb
 rwa [map_sub,map_one,sub_eq_zero] at h
lemma value_height (f:e.R):
  ∃ C:ℝ, ∀ x,e.scale x=1 →
   hgt (e.value x x f)≤C*(1+P.ht x):=by
 have hc (i) : ∃ C:ℝ, ∀ x,e.scale x=1 →
   hgt (e.c x i)≤C*(1+P.ht x):=by
  refine ⟨P.lLoss+P.very*P.deg,fun x hx ↦ ?_⟩
  rw [c,beam,constant_raw,hx,one_pow,inv_one,one_mul]
  apply (P.uMon_hgt x i).trans
  nlinarith [mul_nonneg P.lLoss_nonneg (P.ht_nonneg' x),
   show (0:ℝ)≤P.very*P.deg by positivity]
 induction f using e.R_induction with
 | right i => exact hc i
 | left i => simpa only [value_left] using hc i
 | scalar a =>
   exact ⟨hgt a,fun x _ ↦ by
    rw [AlgHom.commutes]; exact le_mul_of_one_le_right (hgt_nonneg a)
     (le_add_of_nonneg_right (P.ht_nonneg' x))⟩
 | add f g hf hg =>
   obtain ⟨A,hA⟩:=hf
   obtain ⟨B,hB⟩:=hg
   refine ⟨A+B+log 2,fun x hx ↦ ?_⟩
   rw [map_add,add_mul,add_mul]
   exact (hgt_add_le ..).trans (add_le_add (add_le_add (hA x hx) (hB x hx))
    (le_mul_of_one_le_right (log_nonneg (by norm_num)) (le_add_of_nonneg_right (P.ht_nonneg' x))))
 | mul f g hf hg =>
   obtain ⟨A,hA⟩:=hf
   obtain ⟨B,hB⟩:=hg
   exact ⟨A+B,fun x hx ↦ by
    rw [map_mul,add_mul]
    exact (hgt_mul_le ..).trans (add_le_add (hA x hx) (hB x hx))⟩
namespace Guide
variable {e} (g:Guide e)
def b (x:e.FieldOfView) (i):=e.value x x (g.B i)
lemma total_b (x) : ∑ i,g.b x i=1:=by
 unfold b; rw [← map_sum,g.total,map_one]
def S (i j):=(g.dvd i _ (e.delta_mem j)).choose
lemma relation (i j):g.B i*e.delta j=e.delta i*g.S i j:=
 (g.dvd i _ (e.delta_mem j)).choose_spec
lemma local_eq (x i j):
  e.eval x x (g.B i)*e.T x j=e.T x i*e.eval x x (g.S i j):=by
 rw [← eval_T, ← eval_T, ← map_mul, ← map_mul,relation]
lemma differential (x i j):
  g.b x i*e.deriv x j=e.deriv x i*e.value x x (g.S i j):=by
 have h:=congrArg (coeff 1) (g.local_eq x i j)
 rw [mul_comm]
 simpa only [coeff_one_mul,constant_T,coeff_one_T,constant_eval,
  mul_zero,zero_add,add_zero,b] using h
lemma regular (full:P.IsFull) {x i} (h:g.b x i≠0):e.deriv x i≠0:=by
 obtain ⟨j,hj⟩:=e.exists_regular x full
 intro he
 exact mul_ne_zero h hj (by rw [g.differential,he,zero_mul])
lemma exists_b (x) : ∃ i,g.b x i≠0:=by
 by_contra! h
 exact one_ne_zero ((g.total_b x).symm.trans (Finset.sum_eq_zero (fun i _ ↦ h i)))
private lemma vec_le {ι:Type} [Fintype ι] (z f:ι → Qbar) (a:Qbar)
  (h : ∀ i,z i=a*f i):
  (Pole.vecGrowth z).width ≤ ∑ i,hgt (f i):=by
 unfold Pole.vecGrowth; dsimp
 split
 swap
 · simpa using Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ hgt_nonneg (f i))
 have he:(Pole.growth a + ∑ i,(Pole.growth (f i))⁺).width = ∑ i,hgt (f i):=by simp [hgt]
 rw [← he]
 apply Pole.width_le_width
 refine Finset.sup'_le _ _ (fun i hi ↦ ?_)
 have hn:z i≠0:=(Finset.mem_filter.mp hi).2
 rw [h,mul_ne_zero_iff] at hn
 rw [h,Pole.growth_mul hn.1 hn.2]
 exact add_le_add le_rfl ((le_posPart _).trans
  (Finset.single_le_sum (f:=fun j ↦ (Pole.growth (f j))⁺) (fun j _ ↦ posPart_nonneg _) (Finset.mem_univ i)))
lemma height (i):
  ∃ C:ℝ, ∀ x,e.scale x=1 → g.b x i≠0 →
   P.omegaHt x≤C*(1+P.ht x):=by
 let f (jk:P.Ray×P.Ray):=e.right jk.1*g.S i jk.2-e.right jk.2*g.S i jk.1
 choose C hC using fun jk ↦ e.value_height (f jk)
 refine ⟨∑ jk,C jk,fun x hx hi ↦ ?_⟩
 rw [omegaHt,beta,Pole.width_sub,Pole.width_smul,Finset.sum_mul]
 refine (sub_le_self _ (mul_nonneg (by positivity)
  (Pole.width_nonneg (P.baseGrow_nonneg x)))).trans ?_
 refine (vec_le _ (fun jk ↦ e.value x x (f jk)) (e.deriv x i/g.b x i) ?_).trans
  (Finset.sum_le_sum (fun jk _ ↦ hC jk x hx))
 rintro ⟨j,k⟩
 dsimp only [f]
 rw [e.wr x,hx,one_pow,one_mul,map_sub,map_mul,map_mul,
  value_right,value_right,div_mul_eq_mul_div,eq_div_iff hi]
 linear_combination e.c x j*g.differential x i k -
  e.c x k*g.differential x i j
end Guide
end BSD.P2.Pencil.Lens
namespace BSD.P2.Pencil
lemma IsFull.omegaHt_le {P:Pencil} (h:P.IsFull):
  ∃ C:ℝ,0≤C ∧ ∀ x,(P.omegaHt x)⁺ ≤ C*(1+P.ht x):=by
 let g (e:P.Lens):=(e.guide h).some
 choose C hC using fun p:P.Lens×P.Ray ↦ (g p.1).height p.2
 obtain ⟨c,hc⟩:=(Set.finite_range C).bddAbove
 refine ⟨c⁺, posPart_nonneg _,fun x ↦ ?_⟩
 obtain ⟨e,he⟩ : ∃ e:P.Lens,P.uVal x e.edge=1:=by
  rcases P.y0_cases x with hy|⟨hx,_⟩
  · refine ⟨.y0,(P.uVal_uY x).trans hy⟩
  · refine ⟨.x0,(P.uVal_uX x).trans hx⟩
 let y:e.FieldOfView:=⟨x,by rw [he]; exact one_ne_zero⟩
 obtain ⟨i,hi⟩:=(g e).exists_b y
 have hh:=add_nonneg zero_le_one (P.ht_nonneg' x)
 exact max_le ((hC (e,i) y he hi).trans (mul_le_mul_of_nonneg_right
  ((hc (Set.mem_range_self _)).trans (le_posPart _)) hh)) (mul_nonneg (posPart_nonneg _) hh)
end BSD.P2.Pencil
namespace BSD.P2.Pencil.Lens.Guide
open PowerSeries Real
variable {P:Pencil} {e:P.Lens} (g:Guide e)
lemma pick (x:e.FieldOfView) (v:AbsPlace):
  ∃ i,g.b x i≠0 ∧
   v.abs (g.b x i)⁻¹≤exp (log (Fintype.card P.Ray)*Pole.H (.inl v)):=by
 obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ (fun j ↦ v.abs (g.b x j)) Finset.univ_nonempty
 obtain ⟨j,hj⟩:=g.exists_b x
 have hp:=(v.abs.pos hj).trans_le (hi j (Finset.mem_univ _))
 refine ⟨i,v.abs.pos_iff.mp hp, ?_⟩
 rw [map_inv₀, ← one_div,div_le_iff₀ hp, ← map_one v.abs, ← g.total_b x]
 rw [Pole.H_inl]
 split
 · rw [mul_one,exp_log (by exact_mod_cast Fintype.card_pos)]
   exact (v.abs.sum_le ..).trans (by simpa using Finset.sum_le_sum hi)
 · rw [mul_zero,exp_zero,one_mul]
   exact AbsPlace.abs_sum_le_of_not_isArch ‹_› hp.le hi
def inv (x:e.FieldOfView) (i):=(e.eval x x (g.B i))⁻¹
def tail (x:e.FieldOfView) (i):=1-C (g.b x i)*g.inv x i
variable {x:e.FieldOfView} {i:P.Ray}
lemma mul_inv (hi:g.b x i≠0):
  e.eval x x (g.B i)*g.inv x i=1:=
 PowerSeries.mul_inv_cancel _ hi
lemma inv_eq (hi:g.b x i≠0):
  g.inv x i=C (g.b x i)⁻¹*(1-g.tail x i):=by
 rw [tail,sub_sub_cancel, ← mul_assoc]
 change _=(C ((g.b x i)⁻¹)*C (g.b x i))*_
 rw [← map_mul,inv_mul_cancel₀ hi,map_one,one_mul]
def glyph (x:e.FieldOfView) (i:P.Ray):Option P.Ray → Qbar⟦X⟧
 | none => g.tail x i
 | some j => e.T x j
lemma glyph_eq (k:Option P.Ray):
  ∃ w, ∀ x,g.b x i≠0 →
   g.glyph x i k=e.T x i*(e.eval x x w*g.inv x i*g.inv x i):=by
 cases k with
 | some j =>
   refine ⟨g.S i j*g.B i,fun x hi ↦ ?_⟩
   rw [glyph,map_mul,mul_assoc (e.eval x x _),g.mul_inv hi,mul_one,
    ← mul_assoc, ← g.local_eq]
   rw [mul_comm (e.eval x x _),mul_assoc,g.mul_inv hi,mul_one]
 | none =>
   obtain ⟨f,hf,ef⟩:=e.retract (g.B i)
   obtain ⟨w,hw⟩:=g.dvd i _ hf
   refine ⟨w,fun x hi ↦ ?_⟩
   rw [glyph, ← mul_assoc, ← mul_assoc, ← eval_T, ← map_mul, ← hw,map_mul,map_sub,ef]
   rw [mul_comm (e.eval x x _),mul_assoc _ (e.eval x x _) (g.inv x i),g.mul_inv hi]
   rw [mul_one,sub_mul,g.mul_inv hi]
   rfl
end BSD.P2.Pencil.Lens.Guide
end CurveBSD
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Pencil.Lens
open PowerSeries
lemma change_series (T:Qbar⟦X⟧)
  (ht:constantCoeff T=0) (hd:coeff 1 T≠0):
  ∃ σ:Qbar⟦X⟧ →ₐ[Qbar] Qbar⟦X⟧,σ T=X:=by
 have h:=isUnit_iff_ne_zero.mpr hd
 refine ⟨substAlgHom (HasSubst.substInvOfIsUnit T h), ?_⟩
 rw [coe_substAlgHom,subst_substInvOfIsUnit_right]
 exact ht
variable {P:Pencil} {e:P.Lens}
structure View (e:P.Lens) where
 x:e.FieldOfView
 i:P.Ray
 reg:e.deriv x i≠0
namespace View
variable (a:View e)
def turn:=(change_series (e.T a.x a.i) (e.constant_T ..)
 (by rw [coeff_one_T]; exact a.reg)).choose
lemma turn_T:a.turn (e.T a.x a.i)=X:=
 (change_series _ (e.constant_T ..) (by rw [coeff_one_T]; exact a.reg)).choose_spec
lemma turn_C (r):a.turn (C r)=C r:=
 a.turn.commutes _
lemma T_eq : ∃ u,e.T a.x a.i=X*u∧constantCoeff u=e.deriv a.x a.i:=by
 obtain ⟨u,hu⟩:=X_dvd_iff.mpr (e.constant_T a.x a.i)
 refine ⟨u,hu,?_⟩
 rw [← coeff_one_T,hu,coeff_one_mul]; simp
lemma T_dvd_X:e.T a.x a.i∣X:=by
 obtain ⟨u,hu,he⟩:=a.T_eq
 have hn:IsUnit u:=by rw [isUnit_iff_constantCoeff,he]; exact isUnit_iff_ne_zero.mpr a.reg
 rw [hu,hn.mul_right_dvd]
lemma constant_turn (f:Qbar⟦X⟧):constantCoeff (a.turn f)=constantCoeff f:=by
 obtain ⟨u,hu⟩:e.T a.x a.i∣f-C (constantCoeff f):=
  a.T_dvd_X.trans (X_dvd_iff.mpr (by simp))
 have h:=congrArg (fun p ↦ constantCoeff (a.turn p)) hu
 simpa [turn_C,turn_T,sub_eq_zero] using h
def series (k:ℕ):P.USec →ₗ[Qbar] Qbar⟦X⟧:=
 a.turn.toLinearMap ∘ₗ e.raw a.x k
lemma series_eq (k s):a.series k s=a.turn (e.raw a.x k s):=rfl
lemma series_edge:a.series 1 e.edge=1:=by rw [series_eq,raw_edge,map_one]
lemma series_mul (k n s t):
  a.series (k+n) (s*t)=a.series k s*a.series n t:=by
 rw [series_eq,raw_mul,map_mul]; rfl
lemma series_diff (y):
  a.series P.very (e.diff y a.i)=X-C (e.c y a.i-e.c a.x a.i):=by
 rw [series_eq,raw_diff,map_sub,turn_C,map_sub, ← a.turn_T,
  T,map_sub,turn_C]
 abel
private lemma at_coeff (f:Qbar⟦X⟧) (j:ℕ):
  coeff j (X^j*f)=constantCoeff f:=by
 simpa using coeff_X_pow_mul f j 0
def factor (k j:ℕ):=e.scale a.x^k*e.deriv a.x a.i^j
lemma factor_ne (k j):a.factor k j≠0:=
 mul_ne_zero (pow_ne_zero _ (e.ne_scale _)) (pow_ne_zero _ a.reg)
lemma lead (k : ℕ) (s : P.USec) (j : ℕ) (h : ↑j ≤ s.order () a.x) :
  P.uJet a.x j s=a.factor k j*coeff j (a.series k s):=by
 rw [← e.order_raw a.x k] at h
 obtain ⟨f,hf⟩:e.T a.x a.i^j∣e.raw a.x k s:=
  (pow_dvd_pow_of_dvd a.T_dvd_X j).trans (X_pow_dvd_iff.mpr
   (fun _ ih ↦ coeff_of_lt_order _ ((Nat.cast_lt.mpr ih).trans_le h)))
 change coeff j (P.uExpansion a.x s)=_
 obtain ⟨u,hu,he⟩:=a.T_eq
 rw [← raw_pow_mul e a.x k,series_eq,hf,map_mul a.turn,map_pow a.turn,
  turn_T,at_coeff,constant_turn,hu,mul_pow,mul_assoc,mul_left_comm,
  at_coeff,map_mul,map_pow,constant_unit,map_mul,map_pow,he, ← mul_assoc]
 rfl
lemma order (k s):(a.series k s).order=s.order () a.x:=by
 rw [P.order_unit]
 have h (j:ℕ) (hj : ↑j≤(P.uExpansion a.x s).order):
   coeff j (P.uExpansion a.x s)=0 ↔ coeff j (a.series k s)=0:=by
  change P.uJet a.x j s=0 ↔ _
  rw [a.lead k _ _ (by rwa [P.order_unit]),mul_eq_zero,or_iff_right (a.factor_ne _ _)]
 by_contra hn
 rcases lt_or_gt_of_ne hn with lt | lt
 · obtain ⟨j,hj⟩:=ENat.ne_top_iff_exists.mp (lt.trans_le le_top).ne
   rw [← hj] at lt
   exact (order_eq_nat.mp hj.symm).1 ((h j lt.le).mp (coeff_of_lt_order _ lt))
 · obtain ⟨j,hj⟩:=ENat.ne_top_iff_exists.mp (lt.trans_le le_top).ne
   rw [← hj] at lt
   exact (order_eq_nat.mp hj.symm).1 ((h j hj.le).mpr (coeff_of_lt_order _ lt))
end View
end BSD.P2.Pencil.Lens
namespace BSD.P2.Pencil.Lens
open PowerSeries Filter Real
variable {P:Pencil} {e:P.Lens}
structure Sky (g:e.Guide) extends View e where
 chosen:g.b x i≠0
 v:AbsPlace
 F:IntermediateField ℚ Qbar
namespace Sky
variable {g:e.Guide} (s:Sky g)
def arch:=Pole.H (.inl s.v)
lemma arch_nonneg : 0 ≤ s.arch := Pole.H_nonneg _
def Cost (a:Qbar) (r:ℝ):=
 a∈s.F∧s.v.abs a≤exp r
lemma cost_zero (r):s.Cost 0 r:=⟨zero_mem _,by rw [map_zero]; positivity⟩
lemma cost_one:s.Cost 1 0:=⟨one_mem _,by simp⟩
namespace Cost
variable {s} {a b:Qbar} {r u:ℝ} (ha:s.Cost a r)
include ha
lemma mono (h:r≤u):s.Cost a u:=⟨ha.1,ha.2.trans (exp_le_exp.mpr h)⟩
lemma mul (hb:s.Cost b u):s.Cost (a*b) (r+u):=
  ⟨mul_mem ha.1 hb.1, by rw [map_mul, exp_add]
                         exact mul_le_mul ha.2 hb.2 (s.v.abs.nonneg _) (exp_nonneg _)⟩
lemma neg:s.Cost (-a) r:=⟨neg_mem ha.1,by rw [AbsoluteValue.map_neg]; exact ha.2⟩
lemma add {δ:ℝ} (hδ:0<δ) (hb:s.Cost b (r+log δ*s.arch)):
  s.Cost (a+b) (r+δ*s.arch):=by
 refine ⟨add_mem ha.1 hb.1, ?_⟩
 by_cases hv:s.v.IsArch
 · apply ((s.v.abs.add_le ..).trans (add_le_add ha.2 hb.2)).trans
   rw [arch,Pole.H_inl,ite_eq_left hv,mul_one,mul_one,exp_add,exp_add,exp_log hδ]
   simpa [mul_add] using (mul_le_mul_of_nonneg_left
    (show 1+δ≤exp δ from add_comm 1 δ ▸ add_one_le_exp δ) (exp_nonneg r))
 · rw [arch,Pole.H_inl,ite_eq_right hv,mul_zero,add_zero] at hb ⊢
   exact (AbsPlace.nonarch hv ..).trans (max_le ha.2 hb.2)
end Cost
def read (j:ℕ) (f):=coeff j (s.turn f)
lemma read_zero (f):s.read 0 f=constantCoeff f:=by simp [read,View.constant_turn]
lemma read_add (j f k):s.read j (f+k)=s.read j f+s.read j k:=by simp [read]
lemma read_T (j f):s.read (j+1) (e.T s.x s.i*f)=s.read j f:=by
 rw [read,map_mul,View.turn_T]; simp [read]
lemma read_C (j a f):s.read j (C a*f)=a*s.read j f:=by
 rw [read,map_mul,View.turn_C,coeff_C_mul]; rfl
def word (L:List (Option P.Ray)):=(L.map (g.glyph s.x s.i)).prod
lemma word_nil:s.word []=1:=List.prod_nil
lemma word_cons (k L):s.word (k::L)=g.glyph s.x s.i k*s.word L:=by simp [word]
lemma constant_glyph (k):constantCoeff (g.glyph s.x s.i k)=0:=by
 obtain ⟨_,h⟩:=g.glyph_eq (i:=s.i) k
 rw [h s.x s.chosen,map_mul,constant_T,zero_mul]
def Pack (j:ℕ) (f:Qbar⟦X⟧) (r:ℝ):Prop:=
 ∀ L,s.Cost (s.read j (f*s.word L)) r
def Fee (f:Qbar⟦X⟧) (r:ℝ):Prop:=
 ∀ ⦃j k u⦄,s.Pack j k u → s.Pack j (f*k) (r+u)
lemma pack_zero {f r} (h:s.Cost (constantCoeff f) r):s.Pack 0 f r:=by
 intro L
 rw [read_zero]
 cases L with
 | nil => rwa [word_nil,mul_one]
 | cons k L =>
   rw [word_cons,map_mul,map_mul,constant_glyph,zero_mul,mul_zero]
   exact s.cost_zero _
lemma fee_glyph (k):s.Fee (g.glyph s.x s.i k) 0:=by
 intro j f u hf L
 rw [mul_comm _ f,mul_assoc, ← word_cons,zero_add]
 exact hf _
lemma fee_one:s.Fee 1 0:=by
 intro _ _ _ h
 rwa [one_mul,zero_add]
variable {s} {f k:Qbar⟦X⟧} {r u:ℝ}
lemma Cost.fee {a} (ha:s.Cost a r):s.Fee (C a) r:=by
 intro j f u hf L
 rw [mul_assoc,read_C]
 exact ha.mul (hf L)
namespace Pack
variable {j:ℕ} (hf:s.Pack j f r)
include hf
lemma cost:s.Cost (s.read j f) r:=by simpa [word_nil] using hf []
lemma mono (h:r≤u):s.Pack j f u:=fun _ ↦ (hf _).mono h
lemma add {δ:ℝ} (hδ:0<δ) (hk:s.Pack j k (r+log δ*s.arch)):
  s.Pack j (f+k) (r+δ*s.arch):=by
 intro L
 rw [add_mul,read_add]
 exact (hf L).add hδ (hk L)
lemma rise:s.Pack (j+1) (e.T s.x s.i*f) r:=by
 intro L
 rw [mul_assoc,read_T]
 exact hf L
end Pack
namespace Fee
variable (hf:s.Fee f r)
include hf
lemma mono (h:r≤u):s.Fee f u:=by
 intro _ _ _ hk
 exact (hf hk).mono (add_le_add h le_rfl)
lemma mul (hk:s.Fee k u):s.Fee (f*k) (r+u):=by
 intro _ _ _ h
 rw [mul_assoc,add_assoc]
 exact hf (hk h)
lemma neg:s.Fee (-f) r:=by
 simpa using s.cost_one.neg.fee.mul hf
lemma add (hk:s.Fee k r):s.Fee (f+k) (r+s.arch):=by
 intro j w a h
 rw [add_mul,add_right_comm]
 simpa using (hf h).add zero_lt_one (k:=k*w) (by simpa using hk h)
lemma constant:s.Cost (constantCoeff f) r:=by
 have hone:s.Pack 0 1 0:=s.pack_zero (by rw [map_one]; exact s.cost_one)
 simpa [read_zero] using (hf hone).cost
end Fee
end Sky
end BSD.P2.Pencil.Lens
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil.Lens
open PowerSeries Filter Real
variable {P:Pencil} {e:P.Lens}
namespace Sky
variable {g:e.Guide} (s:Sky g)
structure Primed (q:ℝ):Prop where
 beam (k):s.Fee (e.beam s.x k) q
 rise (k) : ∃ f,s.Fee f q∧g.glyph s.x s.i k=e.T s.x s.i*f
namespace Primed
variable {s} {q:ℝ} (h:s.Primed q)
include h
lemma mono {r} (hr:q≤r):s.Primed r where
 beam k:=(h.beam k).mono hr
 rise k:=by
  obtain ⟨f,hf,ef⟩:=h.rise k
  exact ⟨_,hf.mono hr,ef⟩
lemma one (j:ℕ):s.Pack j 1 (j*q):=by
 induction j with
 | zero =>
   simpa using s.pack_zero (f:=1) (r:=0) (by rw [map_one]; exact s.cost_one)
 | succ j ih =>
   rintro (_|⟨k,L⟩)
   · simp [word_nil,read,s.cost_zero]
   obtain ⟨f,hf,ef⟩:=h.rise k
   have hr:=hf ih
   rw [mul_one] at hr
   rw [one_mul,word_cons,ef,mul_assoc,read_T,Nat.cast_succ,add_comm,add_mul,one_mul]
   exact hr L
variable {d δ:ℝ} (hδ:δ∈Set.Ioc (0:ℝ) 1) (hd:0≤d)
include hδ hd
lemma pow {k} (hc:s.Cost (e.c s.x k) d) (n j:ℕ):
  s.Pack j (e.beam s.x k^n)
   (j*(q-log δ*s.arch)+n*(d+δ*s.arch)):=by
 induction n generalizing j with
 | zero =>
   rw [pow_zero,Nat.cast_zero,zero_mul,add_zero]
   rw [sub_eq_add_neg]
   exact (h.one j).mono (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
     (log_nonpos hδ.1.le hδ.2) s.arch_nonneg))) (Nat.cast_nonneg _))
 | succ n ih =>
   have b:=hc.fee (ih j)
   obtain ⟨f,hf,ef⟩:=h.rise (.some k)
   have e1:e.beam s.x k=C (e.c s.x k)+e.T s.x s.i*f:=by
    rw [← ef]
    exact (add_sub_cancel ..).symm
   rw [pow_succ']
   nth_rw 1 [e1]
   rw [add_mul,mul_assoc,Nat.cast_succ,add_mul,one_mul]
   refine (b.add hδ.1 ?_).mono (by linarith)
   cases j with
   | zero =>
     exact s.pack_zero (by rw [map_mul,constant_T,zero_mul]; exact s.cost_zero _)
   | succ j =>
     exact (hf (ih j)).rise.mono (by push_cast; linarith)
lemma estimate (hd':s.v.abs (e.c s.x e.binary)≤exp d)
  (n j:ℕ) (m:P.HMon n):
  s.Cost (coeff j (s.series n (P.uMon m.1)))
   (q+(j*(q-log δ*s.arch)+n*(d+δ*s.arch))):=by
 obtain ⟨k,l,hl,eq⟩:=e.decompose m
 rw [View.series_eq,eq]
 have hc:s.Cost (e.c s.x e.binary) d:=⟨(h.beam _).constant.1,hd'⟩
 refine (h.beam k (h.pow hδ hd hc l j)).cost.mono ?_
 exact add_le_add le_rfl (add_le_add le_rfl
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (add_nonneg hd (mul_nonneg hδ.1.le s.arch_nonneg))))
end Primed
def atV (p:Pole):=p (.inl s.v)
lemma atV_add (p q):s.atV (p+q)=s.atV p+s.atV q:=rfl
structure Bright (p:Pole):Prop where
 coord (k):s.Cost (e.c s.x k) (s.atV p)
 back:s.v.abs (g.b s.x s.i)⁻¹≤exp (s.atV p)
end Sky
namespace Guide
variable (g:e.Guide)
private lemma eval_fee {p:Pole} (hp:0≤p) (f:e.R):
  ∃ q, ∀ᶠ F : Level in atTop, ∀ s : Sky g, F.toIntermediateField ≤ s.F → s.Bright p →
   s.Fee (e.eval s.x s.x f) (s.atV q):=by
 induction f using e.R_induction with
 | right i =>
   refine ⟨p+Pole.H, .of_forall (fun _ s _ h ↦ ?_)⟩
   have r:s.Fee (e.T s.x i) (s.atV p):=(s.fee_glyph (.some i)).mono (hp _)
   rw [eval_right, ← sub_add_cancel (e.beam s.x i) (C (e.c s.x i))]
   exact r.add (h.coord i).fee
 | left i =>
   exact ⟨p, .of_forall (fun _ s _ h ↦ (h.coord i).fee)⟩
 | scalar a =>
   refine ⟨Pole.growth a, ?_⟩
   filter_upwards [Level.eventually_mem a] with F hF s h _
   exact Sky.Cost.fee ⟨h hF,Pole.Fits.self a s.v⟩
 | add f k hf hk =>
   obtain ⟨q,hq⟩:=hf
   obtain ⟨r,hr⟩:=hk
   refine ⟨q⊔r+Pole.H, ?_⟩
   filter_upwards [hq,hr] with F h1 h2 s hs h
   rw [map_add,Sky.atV_add]
   exact ((h1 s hs h).mono (le_max_left ..)).add ((h2 s hs h).mono (le_max_right ..))
 | mul f k hf hk =>
   obtain ⟨q,hq⟩:=hf
   obtain ⟨r,hr⟩:=hk
   refine ⟨q+r, ?_⟩
   filter_upwards [hq,hr] with F h1 h2 s hs h
   rw [map_mul]
   exact (h1 s hs h).mul (h2 s hs h)
private lemma batch_fee {p:Pole} (hp:0≤p) {ι:Type} [Finite ι] (f:ι → e.R):
  ∃ q, ∀ᶠ F : Level in atTop, ∀ s : Sky g, F.toIntermediateField ≤ s.F → s.Bright p →
   ∀ i,s.Fee (e.eval s.x s.x (f i)) (s.atV q):=by
 choose r hr using fun i ↦ g.eval_fee hp (f i)
 obtain ⟨q,hq⟩:=(Set.finite_range r).bddAbove
 refine ⟨q, ?_⟩
 filter_upwards [eventually_all.mpr hr] with F h1 s hs h i
 exact (h1 i s hs h).mono (hq (Set.mem_range_self i) _)
lemma prepare {p:Pole} (hp:0≤p):
  ∃ q : Pole, 0 ≤ q ∧ ∀ᶠ F : Level in atTop, ∀ s : Sky g, F.toIntermediateField ≤ s.F → s.Bright p →
   s.Primed (s.atV q):=by
 choose w hw using fun ik:P.Ray×Option P.Ray ↦ g.glyph_eq (i:=ik.1) ik.2
 obtain ⟨a,ha⟩:=g.batch_fee hp e.right
 obtain ⟨_,hb⟩:=g.batch_fee hp g.B
 obtain ⟨c,hc⟩:=g.batch_fee hp w
 let r:=p+Pole.H
 let q:=(a⊔(c+r+r))⁺
 have h1:a≤q:=le_sup_left.trans (le_posPart _)
 have h2:c+r+r≤q:=le_sup_right.trans (le_posPart _)
 refine ⟨q,posPart_nonneg _, ?_⟩
 filter_upwards [ha,hb,hc] with F ha' hb' hc' s hs h
 have fi:s.Fee (g.inv s.x s.i) (s.atV r):=by
  have hm:g.b s.x s.i∈s.F:=(hb' s hs h s.i).constant.1
  have ht:s.Fee (-g.tail s.x s.i) 0:=(s.fee_glyph none).neg
  rw [g.inv_eq s.chosen,sub_eq_add_neg]
  have he:s.Cost (g.b s.x s.i)⁻¹ (s.atV p):=⟨inv_mem hm,h.back⟩
  exact he.fee.mul (by simpa [Sky.arch] using s.fee_one.add ht)
 refine ⟨fun k ↦ (ha' s hs h k).mono (h1 _),fun k ↦ ?_⟩
 exact ⟨_,(((hc' s hs h (s.i,k)).mul fi).mul fi).mono (h2 _),
  hw (s.i,k) s.x s.chosen⟩
lemma coarse (a:e.View) (ha:g.b a.x a.i≠0):
  ∃ p:Pole,0≤p ∧ ∃ F:Level,
   ∀ (n j:ℕ) (m:P.HMon n) (v:AbsPlace),
    coeff j (a.series n (P.uMon m.1))∈F.toIntermediateField ∧
    v.abs (coeff j (a.series n (P.uMon m.1))) ≤
     exp (((j:ℝ)+n+1)*p (.inl v)):=by
 obtain ⟨p,hp,hc,hb⟩:
   ∃ p:Pole,0≤p∧(∀ k,p.Fits (e.c a.x k))∧p.Fits (g.b a.x a.i)⁻¹:=by
  obtain ⟨d,hd⟩:=(Set.finite_range (fun k ↦ Pole.growth (e.c a.x k))).bddAbove
  refine ⟨(d⊔Pole.growth ((g.b a.x a.i)⁻¹))⁺, posPart_nonneg _,fun k ↦ ?_,
   (Pole.Fits.self _).mono (le_sup_right.trans (le_posPart _))⟩
  exact (Pole.Fits.self _).mono (((hd (Set.mem_range_self k)).trans le_sup_left).trans
   (le_posPart _))
 obtain ⟨q,hq,h⟩:=g.prepare hp
 obtain ⟨F,hF,hmem⟩:=(h.and (Level.eventually_mem_all (e.c a.x))).exists
 refine ⟨q⊔(p+Pole.H),hq.trans le_sup_left,F,fun n j m v ↦ ?_⟩
 let s:Sky g:=⟨a,ha,v,F.toIntermediateField⟩
 have prim:=hF s le_rfl ⟨fun k ↦ ⟨hmem k,hc k v⟩,hb v⟩
 refine (prim.estimate (δ:=1) ⟨zero_lt_one,le_rfl⟩ (hp (.inl v)) (hc _ v) n j m).mono ?_
 rw [log_one,zero_mul,sub_zero,one_mul,add_mul,one_mul,add_mul]
 conv_rhs => rw [add_comm]
 exact add_le_add (le_max_left ..) (add_le_add
  (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))
  (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)))
def Picked (x:e.FieldOfView) (i:P.Ray) (v:AbsPlace):Prop:=
 g.b x i≠0∧v.abs (g.b x i)⁻¹≤exp (log (Fintype.card P.Ray)*Pole.H (.inl v))
end Guide
def View.Valid (a:e.View) (v:AbsPlace) (q:ℝ) (F:IntermediateField ℚ Qbar):Prop:=
 ∀ δ∈Set.Ioc (0:ℝ) 1, ∀ (n j:ℕ) (m:P.HMon n),
  coeff j (a.series n (P.uMon m.1))∈F ∧
  v.abs (coeff j (a.series n (P.uMon m.1))) ≤
   exp (q+(j*(q-log δ*Pole.H (.inl v))+n*(δ*Pole.H (.inl v))))
lemma sharp (g:(e:P.Lens) → e.Guide):
  ∃ q:Pole,0≤q ∧ ∀ᶠ E:Level in atTop,
   ∀ F≥E.toIntermediateField, ∀ (e:P.Lens) (a:e.View) (v:AbsPlace),
   (∀ k,e.c a.x k∈F) →
   e.Normal a.x v → (g e).Picked a.x a.i v → a.Valid v (q (.inl v)) F:=by
 let p:=P.lFee⊔(log (Fintype.card P.Ray)•Pole.H)
 have hp:0≤p:=P.lFee_nonneg.trans le_sup_left
 choose q hq h using fun e ↦ (g e).prepare hp
 obtain ⟨d,hd⟩:=(Set.finite_range q).bddAbove
 refine ⟨d⁺, posPart_nonneg _, ?_⟩
 filter_upwards [eventually_all.mpr h] with E hF F le e a v mem normal pick δ hδ n j m
 let s:Sky (g e):=⟨a,pick.1,v,F⟩
 have bright:s.Bright p:=⟨fun k ↦
  ⟨mem k,(normal.c_le k).trans (exp_le_exp.mpr (le_max_left ..))⟩,
  pick.2.trans (exp_le_exp.mpr (le_max_right ..))⟩
 have prim:s.Primed (d⁺ (.inl v)):=
  (hF e s le bright).mono (((hd (Set.mem_range_self e)).trans (le_posPart _)) _)
 have hbin:s.v.abs (e.c s.x e.binary)≤exp 0:=by rw [exp_zero]; exact normal.binary_le
 have he:=prim.estimate hδ le_rfl hbin n j m
 rw [zero_add] at he
 exact he
end CurveBSD.BSD.P2.Pencil.Lens
end
namespace CurveBSD.BSD.P2
open H
variable {ι:Type} {P:ι → Pencil}
variable {A:Arith} {T:Tape A}
structure Tape.Jets (T:Tape A) (P:ι → Pencil) where
 jet : ∀ w i,(P i).Point → ℝ → Cut (T.obj w)
namespace Tape.Jets
def table (J:T.Jets P) (w:ℝ):Table P (Cut (T.obj w)) where
 cut:=T.cut w
 jet:=J.jet w
structure Models (J:T.Jets P) (r:ℝ → Term (Marker P) → ℝ → ℝ):Prop where
 tables (w):(J.table w).Models r w
 clear (w i x a):Clear (J.jet w i x a)
 push {w v:ℝ} {Q:Pole}
   (hw:0≤w) (hq:0≤Q) (hp:Q.IsPin) (hv:v=w+Q.width) (i x a):
  pushCut (T.incl w v Q) (J.jet w i x a)=J.jet v i x a⊓T.cut v Q
end Tape.Jets
end CurveBSD.BSD.P2
end
