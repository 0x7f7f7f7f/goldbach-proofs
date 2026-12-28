import Conjectures.Goldbach.Bsd386Dispersion.Volume093
import Conjectures.Goldbach.Bsd386Dispersion.Volume094
import Conjectures.Goldbach.Bsd386Dispersion.Volume096
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Filter Topology
namespace BSD.H.Bundles.ALimit
open P2 P2.H SharedCat
variable {I:Type} {A:I → Arith.{0}} {u:Ultrafilter I}
  [CountablyIncomplete u] [∀ i,FrameCompat (A i)]
variable (r:Receipt A u)
lemma Receipt.qualities (h : ∀ i,Qualities (A i)):Qualities r.arith:=by
 have deck:=r.nonempty_bitDeck (fun i => (h i).deck)
 refine {
  frame:=inferInstance
  deck:=deck
  neutral := ?_
 }
 intro m hm
 choose x hn hx using fun i => (h i).neutral hm
 let X:Fam A u:=Fam.ofNeutral x ⟨m,.of_forall (fun i => (hx i).le)⟩
 exact ⟨_,r.neutral X (.of_forall hn),
  tendsto_nhds_unique (r.tendsto_mass X)
   (tendsto_const_nhds.congr (fun i => (hx i).symm))⟩
lemma Receipt.provider (h : ∀ i,Qualities (A i)) (d : ∀ i,Pole → Depth (A i))
  (hd : ∀ F, ∀ᶠ i in u,Mat.Data (d i) F):
  ∃ _:Shifts r.arith,Provider r.arith ∧
   ∀ p,r.arith.depth p=r.depth (fun i => d i p):=by
 let hmat:=fun F => r.matData d (hd F)
 let:=Mat.shifts _ hmat
 exact ⟨inferInstance,⟨r.qualities h,Mat.world _ hmat⟩,fun _ => rfl⟩
lemma sector_pole (B:Arith.{0}) [Shifts B] (v:Sector) (t:ℝ):
  B.sector v t=B.depth (t⁺ • v.pole):=by
 rcases le_total t 0 with h|h
 · rw [posPart_eq_zero.mpr h,zero_smul,B.depth_zero]
   exact (B.sector v).of_nonpos h
 · rw [posPart_eq_self.mpr h]
   cases v with
   | whole p => exact (B.depth_base _ h).symm
   | single F w => exact (B.depth_place _ _ h).symm
lemma Receipt.provider_sector [∀ i,Shifts (A i)] (h : ∀ i,Provider (A i)):
  ∃ _:Shifts r.arith,Provider r.arith ∧
   ∀ v t,r.arith.sector v t=r.depth (fun i => (A i).sector v t):=by
 obtain ⟨s,p,e⟩:=r.provider (fun i => (h i).toQualities) (fun i => (A i).depth)
  (fun F => .of_forall fun i => (h i).world.data F)
 refine ⟨s,p,fun v t => ?_⟩
 simp_rw [sector_pole,e]
omit [CountablyIncomplete u] [∀ i,FrameCompat (A i)] in
lemma sector_cost [∀ i,Shifts (A i)] (v:Sector) (t:ℝ):
  CostBound u (fun i => (A i).sector v t):=by
 have h (i:I):((A i).sector v t).cost=(t⁺ • v.pole).width:=by
  rw [sector_pole]
  obtain ⟨F,hv⟩ : ∃ F,Mat.Effective F v.pole:=by
   cases v with
   | whole p => exact ⟨Classical.ofNonempty,.base _ _⟩
   | single F w => exact ⟨F,.place _ _⟩
  have h:=hv.smul (posPart_nonneg t)
  exact (A i).depth_cost h.nonneg h.valid.1
 exact .of_tendsto (tendsto_const_nhds.congr (fun i => (h i).symm))
namespace Receipt
variable {r}
def Paid (r:Receipt A u) (X:Fam A u) (K : ∀ i,Cut (X.rep i)):Prop:=
 (∀ᶠ i in u,Rational (K i))∧Rational (r.cut X K)
lemma tendsto_miss {X:Fam A u} {K S T : ∀ i,Cut (X.rep i)}
  (hk:r.Paid X K) (hs:r.Paid X S) (ht:r.Paid X T)
  {d : ∀ i,Depth (A i)} (hd:CostBound u d)
  {D:Depth r.arith} (hD:D=r.depth d):
  Tendsto (fun i => (d i).miss (K i) (S i) (T i)) u
   (𝓝 (D.miss (r.cut X K) (r.cut X S) (r.cut X T))):=by
 obtain ⟨l,hvol,h⟩:=r.specialize X hd D hD
 unfold Depth.miss
 rw [← h K hk.1 hk.2, ← h S hs.1 hs.2, ← h T ht.1 ht.2]
 simp_rw [dirDist_eq_size_sup_sub]
 have e (x y):l x⊔l y=l (x⊔y):=(l.map_sup' x y).symm
 rw [e,e]
 exact (hvol _).sub (hvol _)
end Receipt
end BSD.H.Bundles.ALimit
end CurveBSD
end
noncomputable section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Probe
open H SharedCat
variable {A:Arith}
open Subobject
lemma down_pair (X Y:A.C) (d e:Depth A):
  (d.down X).tensor (e.down Y)=(d+e).down (X ⊗ Y):=by
 have right (x y:A.C) (k:Depth A):
   k.down (x ⊗ y)=Subobject.tensor (⊤:Subobject x) (k.down y):=by
  rw [k.down_tensor,← push_top,← tensor_top_top,push_tensor_whiskerLeft,push_top]
  rfl
 have left:d.down (X ⊗ Y)=Subobject.tensor (d.down X) ⊤:=by
  rw [← d.push_down_of_epi (β_ Y X).hom,right,push_tensor_braiding]
 rw [Depth.add_down,left, ← push_arrow_top (d.down X), ← push_tensor_whiskerRight,
  ← push_tensor_whiskerRight,tensor_top_top,Depth.onSub_push,Depth.onSub_top,right]
open Film Tape.K10.Far
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {z:TimeAxis} {a b:ℝ} {m:Mesh}
variable (r:Nat.Primes)
structure Pass (F:Level) (m:Mesh) (z:TimeAxis) (a b:ℝ) where
 u:Axis F m 1 a
 v:Axis F m z b
def eval (a b:ℝ) (P:Block F 1) (Q:Block F z):=
 (P.evaluate T a ⊗ₘ Q.evaluate T b)
namespace Pass
variable (U:Pass F m z a b)
def cut (s:TimeAxis):=
 (BSD.P2.H.tensorCut (U.u.cut T r s) (U.v.cut T r s))
def S (n:ℝ):=sat (U.cut T r (low n))
lemma orbit:T.Orbit F (U.cut T r 1) (U.cut T r):=(U.u.orbit T r).tensor (U.v.orbit T r)
lemma lift (n):liftCut (U.S T r n)=U.cut T r (low n):=
 ((U.u.rational ..).tensor (U.v.rational ..)).liftCut_sat
lemma cheap:Tendsto (fun n => subdeg (U.S T r n)) atTop (𝓝 0):=by
 simp only [S,subdeg_sat,cut,(U.u.rational ..).cutDeg_tensor (U.v.rational ..),
  (U.u.orbit T r).size,(U.v.orbit T r).size]
 simpa using ((U.v.cheap T r).const_mul (size (U.u.cut T r 1))).add
  ((U.u.cheap T r).mul_const (size (U.v.cut T r 1)))
variable (P:Block F 1) (Q:Block F z)
def radix:=U.u.radix_dur r P+U.v.radix_dur r Q
lemma radix_nonneg:0≤U.radix r P Q:=add_nonneg (posPart_nonneg _) (posPart_nonneg _)
lemma radix_fall {s} (hs:s≤U.radix r P Q) (n):
  (U.S T r n).push (eval T a b P Q)≤(A.shiftP r s).down _:=by
 refine le_trans ?_ (Depth.down_mono ((A.shiftP r).monotone hs) _)
 rw [radix,Shift.map_add,← down_pair,S,cut,
  (U.u.rational ..).sat_tensor (U.v.rational ..),eval,push_tensor]
 · exact tensor_mono (U.u.radix_fall ..) (U.v.radix_fall ..)
 · exact posPart_nonneg _
 · exact posPart_nonneg _
def cross (i:Index F):=U.u.cross_dur P i+U.v.cross_dur Q i
lemma cross_nonneg (i):0≤U.cross P Q i:=add_nonneg (posPart_nonneg _) (posPart_nonneg _)
lemma cross_fall {i} {W:Stripe F}
  (sp:W.Sends (based m 1 i) P.stripe) (sq:W.Sends (based m z i) Q.stripe)
  {s} (hs:s≤U.cross P Q i):
  ∀ᶠ n in atTop,(U.S T r n).push (eval T a b P Q)≤(W.depth A s n).down _:=by
 filter_upwards [U.u.cross_fall T r P sp,U.v.cross_fall T r Q sq] with n x y
 refine le_trans ?_ (Depth.down_mono (W.depth_mono A hs _) _)
 rw [cross,Stripe.depth_add,← down_pair,S,cut,
  (U.u.rational ..).sat_tensor (U.v.rational ..),eval,push_tensor]
 · exact tensor_mono x y
 · exact posPart_nonneg _
 · exact posPart_nonneg _
def credit:Step F m:=U.u.step+U.v.step.scale z.R_pos.le
def claim:ℝ:=U.u.drop+z.R*U.v.drop
lemma bound:U.credit.prof.mu+U.claim≤a+z.R*b:=by
 simp only [credit,Step.add_prof,Step.scale_prof,Profile.mu_add,Profile.mu_smul,claim,Axis.drop]
 linarith only [U.u.room,mul_le_mul_of_nonneg_left U.v.room.le z.R_pos.le]
variable (L:Block.Flight F 1) (R:Block.Flight F z)
def trials:Filter (ℕ×ℕ):=atTop.curry atTop
lemma trials_fst:Tendsto Prod.fst trials atTop:=tendsto_fst.mono_left curry_le_prod
lemma trials_snd:Tendsto Prod.snd trials atTop:=tendsto_snd.mono_left curry_le_prod
lemma radix_limit:
  Tendsto (fun j => U.radix r (L.b j.2) (R.b j.1)) trials (𝓝 U.claim):=by
 have l:=L.base r U.u.nonneg
 simp only [TimeType.one_R,one_mul] at l
 exact (l.comp trials_snd).add ((R.base r U.v.nonneg).comp trials_fst)
lemma cross_limit (i):
  Tendsto (fun j => U.cross (L.b j.2) (R.b j.1) i) trials (𝓝 (U.credit.h i)):=by
 have l:=L.cross (U.u.step.nn i)
 simp only [TimeType.one_R,one_mul] at l
 exact (l.comp trials_snd).add ((R.cross (U.v.step.nn i)).comp trials_fst)
end Pass
end BSD.P2.Edges.Probe
end CurveBSD
end
namespace CurveBSD.BSD.P2.Wild
lemma Scores.construct {E:Type*} [CostSpace E] (S:Scores E):
  ∃ C:Casting,Nonempty (Record S C):=by
 exact S.construct_impl
lemma Casting.Law.literal {C:Casting} (h:C.Law):C.Literal:=by
 exact h.literal_impl
end CurveBSD.BSD.P2.Wild
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
section
namespace Universal
open MvPolynomial
abbrev Base:=MvPolynomial (Fin 5) ℤ
def curve:WeierstrassCurve Base:=⟨X 0,X 1,X 2,X 3,X 4⟩
def classify (W:WeierstrassCurve R):Base →+* R:=
 eval₂Hom (Int.castRingHom _) ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]
lemma map_classify (W:WeierstrassCurve R):curve.map (classify W)=W:=by
 ext <;> simp [curve,classify]
lemma classify_map (f:Base →+* R):classify (curve.map f)=f:=by
 apply MvPolynomial.ringHom_ext
 · exact DFunLike.congr_fun (Subsingleton.elim ((classify (curve.map f)).comp C) (f.comp C))
 · intro i; fin_cases i <;> simp [curve,classify]
lemma exists_map (W:WeierstrassCurve R) : ∃ f,curve.map f=W:=⟨_,map_classify W⟩
end Universal
structure SmoothLaw where
 group {R:Type} [CommRing R] (W:WeierstrassCurve R):AddCommGroup (SmPoint W)
 zero {R:Type} [CommRing R] (W:WeierstrassCurve R):
  letI:=group W; (0:SmPoint W) = .origin W
 map_add {R S:Type} [CommRing R] [CommRing S]
   (W:WeierstrassCurve R) (p q:SmPoint W) (i:R →+* S):
  letI:=group W; letI:=group (W.map i)
  (p+q).map i rfl=p.map i rfl+q.map i rfl
 interp_add {K:Type} [Field K] [DecidableEq K]
   (W:WeierstrassCurve K) (p q:W.toAffine.Point):
  letI:=group W
  SmPoint.interp W (p+q)=SmPoint.interp W p+SmPoint.interp W q
end
namespace Universal
private abbrev specialize (f:Base →+* R) {W:WeierstrassCurve R} (h:curve.map f=W):
  AddCommGroup (SmPoint W):=
 h ▸ (realization curve).group f
private abbrev group (W:WeierstrassCurve R):AddCommGroup (SmPoint W):=
 specialize _ (map_classify W)
private lemma group_map (f:Base →+* R):
  group (curve.map f)=(realization curve).group f:=by
 simp only [group,classify_map]
private lemma build:Nonempty SmoothLaw:=by
 refine ⟨group,?_,?_,?_⟩
 · intro R _ W
   obtain ⟨f,rfl⟩:=exists_map W
   rw [group_map]; rfl
 · intro R S _ _ W p q i
   obtain ⟨f,rfl⟩:=exists_map W
   rw [group_map f]
   erw [group_map (i.comp f)]
   exact ((realization curve).add.naturality i rfl (p,q)).symm
 · intro K _ _ W p q
   obtain ⟨f,rfl⟩:=exists_map W
   rw [group_map f]
   simpa only [sumRule,SmPoint.read,Equiv.symm_apply_apply] using!
    ((realization curve).hadd f (SmPoint.interp _ p,SmPoint.interp _ q)).symm
end Universal
section
lemma smoothLaw_exists:Nonempty SmoothLaw:=Universal.build
def smoothLaw:SmoothLaw:=Classical.choice smoothLaw_exists
namespace SmPoint
variable {W:WeierstrassCurve R}
instance:AddCommGroup (SmPoint W):=smoothLaw.group W
lemma zero_eq_origin:(0:SmPoint W)=origin _:=smoothLaw.zero W
lemma map_zero (i:R →+* S) {V:WeierstrassCurve S} (h:W.map i=V):
  (0:SmPoint W).map i h=0:=by
 rw [zero_eq_origin,map_origin,zero_eq_origin]
lemma map_add (p r:SmPoint W) (i:R →+* S) {V:WeierstrassCurve S} (h:W.map i=V):
  (p+r).map i h=p.map i h+r.map i h:=by
 subst V; exact smoothLaw.map_add ..
lemma interp_add [DecidableEq K] (V:WeierstrassCurve K) (p q:V.toAffine.Point):
  interp V (p+q)=interp V p+interp V q:=smoothLaw.interp_add ..
end SmPoint
variable (W:WeierstrassCurve R)
abbrev sm:GS R where
 pt f:=SmPoint (W.map f)
 group f:=smoothLaw.group (W.map f)
 map i h:=
  ⟨⟨(fun x => x.map i (map_triangle W h)),SmPoint.map_zero i (map_triangle W h)⟩,
   fun _ _ => SmPoint.map_add _ _ i (map_triangle W h)⟩
 representable:=(smSpace W).representable
variable {f:R →+* S} {g:R →+* T}
def toSm [DecidableEq K] (f:R →+* K):(W.map f).toAffine.Point ≃+ (sm W).pt f where
 toEquiv:=SmPoint.interp _
 map_add':=SmPoint.interp_add _
@[simp] theorem toSm_some_val [DecidableEq K] (f:R →+* K) {x y:K}
  (h:(W.map f).toAffine.Nonsingular x y):
  (toSm W f (.some x y h)).val = .affine x y h.1:=rfl
section
variable {F:Type} [Field F] [DecidableEq K] [DecidableEq F]
 [Algebra R K] [Algebra R F]
end
instance:(sm W).IsSmooth where
 exists_model:=⟨(smSpace W).model,inferInstance⟩
instance:(sm W).Separated where
 exists_model:=⟨(smSpace W).model,inferInstance⟩
instance:(sm W).FiniteType where
 exists_model:=⟨(smSpace W).model,inferInstance,inferInstance⟩
instance:SmoothOfRelativeDimension 1 (sm W).space.scheme.hom:=
 inferInstanceAs (SmoothOfRelativeDimension 1 (smSpace W).scheme.hom)
instance:GeometricallyIntegral (sm W).space.scheme.hom:=
 inferInstanceAs (GeometricallyIntegral (smSpace W).scheme.hom)
def asSmooth [W.IsElliptic]:Point W ≃ SmPoint W where
 toFun p:=⟨p,Point.regular_of_isElliptic p⟩
 invFun:=Subtype.val
def fullLaw:Law where
 group V:=(asSmooth V).addCommGroup
 zero _:=congrArg Subtype.val SmPoint.zero_eq_origin
 map_add V _ p q i:=congrArg Subtype.val
  (SmPoint.map_add (asSmooth V p) (asSmooth V q) i rfl)
 interp_add V _ p q:=congrArg Subtype.val (SmPoint.interp_add V p q)
end
end CurveBSD.BSD.Common.Cubic
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
lemma law_exists:Nonempty Law:=by
 exact ⟨fullLaw⟩
lemma space_good (W:WeierstrassCurve R) [W.IsElliptic]:
  SmoothOfRelativeDimension 1 (space W).scheme.hom ∧
  GeometricallyIntegral (space W).scheme.hom:=by
 exact ⟨smooth_space W,inferInstance⟩
def law:Law:=Classical.choice law_exists
namespace Point
variable {W:WeierstrassCurve R} [W.IsElliptic]
instance:AddCommGroup (Point W):=law.group W
lemma zero_eq_origin:(0:Point W)=origin _:=law.zero W
lemma map_zero (i:R →+* S) {V:WeierstrassCurve S} [V.IsElliptic] (h:W.map i=V):
  (0:Point W).map i h=0:=by
 rw [zero_eq_origin,map_origin,zero_eq_origin]
lemma map_add (p r:Point W) (i:R →+* S)
  {V:WeierstrassCurve S} [V.IsElliptic] (h:W.map i=V):
  (p+r).map i h=p.map i h+r.map i h:=by
 subst V; exact law.map_add ..
end Point
variable (W:WeierstrassCurve R) [W.IsElliptic]
abbrev grp:GS R where
 pt f:=Point (W.map f)
 group f:=law.group (W.map f)
 map i h:=
  ⟨⟨(fun x => x.map i (map_triangle W h)),Point.map_zero i (map_triangle W h)⟩,
   fun _ _ => Point.map_add _ _ i (map_triangle W h)⟩
 representable:=(space W).representable
def aff (f:R →+* S) (x y:S) (h:(W.map f).toAffine.Equation x y):
  (grp W).pt f:=Point.affine x y h
variable {f:R →+* S} {g:R →+* T}
@[simp] theorem aff_eq_aff {x y x' y':S} {h:(W.map f).toAffine.Equation x y}
  {h':(W.map f).toAffine.Equation x' y'}:
  aff W f x y h=aff W f x' y' h' ↔ x=x'∧y=y':=
 Point.affine_eq_affine
@[simp] theorem aff_ne_zero [Nontrivial S] (x y:S) (h:(W.map f).toAffine.Equation x y):
  aff W f x y h≠0:=by
 change Point.affine x y h≠(0:Point (W.map f))
 rw [Point.zero_eq_origin]
 exact Point.affine_ne_origin _ _ h
@[simp] theorem map_aff (i:S →+* T) (e:i.comp f=g)
  (x y:S) (h:(W.map f).toAffine.Equation x y):
  (grp W).map i e (aff W f x y h) =
   aff W g (i x) (i y) (by subst g; exact h.map i):=
 Point.map_affine i (map_triangle W e) x y h
section FieldPoints
variable [DecidableEq K] (fK:R →+* K)
def ofPt:(W.map fK).toAffine.Point ≃+ (grp W).pt fK where
 toEquiv:=Equiv.ofBijective Point.interp Point.interp_bijective
 map_add':=law.interp_add _
@[simp] theorem ofPt_some {x y:K} (h:(W.map fK).toAffine.Nonsingular x y):
  ofPt W fK (.some x y h)=aff W fK x y h.1:=rfl
@[simp] theorem ofPt_mk {x y:K} (h:(W.map fK).toAffine.Equation x y):
  ofPt W fK (.mk h)=aff W fK x y h:=rfl
@[simp] theorem ofPt_symm_aff {x y:K} (h:(W.map fK).toAffine.Equation x y):
  (ofPt W fK).symm (aff W fK x y h) = .mk h:=
 (ofPt W fK).symm_apply_apply (.mk h)
end FieldPoints
instance isAV (V:WeierstrassCurve K) [V.IsElliptic]:(grp V).IsAV where
 exists_model:=
  have:=(space_good V).1
  ⟨(space V).model,SmoothOfRelativeDimension.smooth 1 _,inferInstance,
   (space_good V).2⟩
@[simp] theorem dim (V:WeierstrassCurve K) [V.IsElliptic]:
  (grp V).dim=1:=by
 have:Nonempty (space V).scheme.left:=
  ⟨(space V).support (0:(grp V).pts K)⟩
 have:=(space_good V).1
 exact (space V).dim_eq 1
section Algebra
variable {F:Type} [Field F] [DecidableEq K] [DecidableEq F]
 [Algebra R K] [Algebra R F]
end Algebra
end CurveBSD.BSD.Common.Cubic
end
section
open Filter
namespace CurveBSD.BSD.H.Model
open Ink NumberField P2 Count Filter MeasureTheory Topology
variable {σ:Scale} {p:Nat.Primes} {K:Type} [Field K] [NumberField K] {c:Coords σ}
namespace Job
def spot (U:Job p K c) (n:ℕ) (r:ℝ):=len ⊤ (U n r)
def due (U:Job p K c) (n:ℕ):=(∫ r,U.spot n r ∂ringMeasure p)/normalizer σ n
def cost (U:Job p K c):=limUnder σ.f U.due
variable {U:Job p K c} {x t:ℝ} {f:Trace p (digits K c p x)}
lemma Presents.spot_eq (h:U.Presents f):
  ∀ᶠ n in σ.f,U.spot n =ᵐ[ringMeasure p] (fun r => len ⊤ (f.ker n r)):=by
 filter_upwards [h] with n hn
 filter_upwards [belt_ae p] with r hr
 rw [spot, ← hn r hr,len_top_comap_surj (print_surj K c p x n)]
lemma Presents.tendsto (h:U.Presents f):Tendsto U.due σ.f (𝓝 f.cost):=by
 refine f.cost_limit.congr' ?_
 filter_upwards [h.spot_eq] with n hn
 exact congrArg (· / _) (integral_congr_ae hn.symm)
lemma Presents.cost_eq (h:U.Presents f):U.cost=f.cost:=h.tendsto.limUnder_eq
lemma Finishes.tendsto (h:U.Finishes t):Tendsto U.due σ.f (𝓝 U.cost):=by
 obtain ⟨_,_,_,hf⟩:=h
 exact hf.cost_eq.symm ▸ hf.tendsto
lemma Finishes.integrable (h:U.Finishes t):
  ∀ᶠ n in σ.f,Integrable (U.spot n) (ringMeasure p):=by
 obtain ⟨_,f,_,hf⟩:=h
 filter_upwards [hf.spot_eq] with n hn using ((f.val n).integrable _).congr hn.symm
lemma Finishes.thin (h:U.Finishes t):
  ∀ᶠ n in σ.f, ∀ r∈belt p,Thin (U n r):=by
 obtain ⟨_,f,_,hf⟩:=h
 filter_upwards [hf] with n hn r hr
 rw [← hn r hr]
 exact ((f.val n).thin _ _ |>.comap _)
variable {ι:Type} [Fintype ι]
private lemma len_multi {M:Type*} [AddCommGroup M] [Module (Ink p) M]
  (V:ι → Submodule (Ink p) M) (hv : ∀ i,Thin (V i))
  (h : ∀ s:Finset ι, ∀ i∉s,V i⊔(⨅ j∈s,V j)=⊤):
  len ⊤ (⨅ i,V i) = ∑ i,len ⊤ (V i):=by
 classical
 suffices ∀ s:Finset ι,len ⊤ (⨅ i∈s,V i) = ∑ i∈s,len ⊤ (V i) by
  simpa using this Finset.univ
 intro s
 induction s using Finset.induction with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi,← ih,Finset.iInf_insert,
    ← len_sup_inf (hv i) (Thin.iInf_finset fun j _ => hv j),h s i hi,len_top,zero_add]
lemma cost_multi (U:ι → Job p K c) (hu : ∀ i,(U i).Finishes t)
  (h : ∀ n, ∀ r∈belt p, ∀ s:Finset ι, ∀ i∉s,
   U i n r⊔(⨅ j∈s,U j n r)=⊤):
  cost (⨅ i,U i) = ∑ i,cost (U i):=by
 refine tendsto_nhds_unique (Finishes.iInf hu).tendsto
  ((tendsto_finsetSum _ (fun i _ => (hu i).tendsto)).congr' ?_)
 filter_upwards [eventually_all.mpr fun i => (hu i).thin,
  eventually_all.mpr fun i => (hu i).integrable] with n hv hi
 dsimp only [due]
 rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hi i)]
 congr 1
 refine integral_congr_ae ?_
 filter_upwards [belt_ae p] with r hr
 simp only [spot,iInf_apply]
 exact (len_multi _ (fun i => hv i _ hr) (h n r hr)).symm
end Job
namespace Wash
lemma cost_multi {ι:Type} [Fintype ι] (W:ι → Wash p K) (B:ι → FreqBox)
  (c:Coords σ) {t D:ℝ} (ht:0≤t) (hd:t≤D)
  (h : ∀ n, ∀ r∈belt p,Pairwise (fun i j =>
   cellIdeal p σ (W i).gen D (B i) n r⊔cellIdeal p σ (W j).gen D (B j) n r=⊤)):
  Job.cost (⨅ i,(W i).job (B i) c t) = ∑ i,Job.cost ((W i).job (B i) c t):=by
 refine Job.cost_multi _ (fun i => ((W i).steep _ _).finishes ht) ?_
 intro n r hr s i hi
 let V j:=cellIdeal p σ (W j).gen t (B j) n r
 have mono j:=cell_duration p σ (W j).gen hd (B j) n (belt_pos p hr).le
 have hv:V i⊔(⨅ j∈s,V j)=⊤:=
  Ideal.sup_iInf_eq_top fun j hj => top_unique
   ((h n r hr (ne_of_mem_of_not_mem hj hi).symm).ge.trans (sup_le_sup (mono _) (mono _)))
 apply top_unique
 intro x _
 have he (k):x k∈V i⊔(⨅ j∈s,V j):=hv.symm ▸ Submodule.mem_top
 choose y hy z hz hx using fun k => Submodule.mem_sup.mp (he k)
 refine Submodule.mem_sup.mpr ⟨y,(mem_job ..).mpr hy,z,?_,funext hx⟩
 simp only [Submodule.mem_iInf,mem_job]
 simp only [Submodule.mem_iInf] at hz
 exact fun j hj k => hz k j hj
end Wash
lemma integral_affine (B:FreqBox) (N t w:ℝ) (g:ℝ → ℝ)
  (on_ : ∀ r∈belt p, ∀ j,r∈slice p B j → g r=N*(r*t-w/stretch p j))
  (off : ∀ r∈belt p,(∀ j,r∉slice p B j) → g r=0):
  ∫ r,g r ∂ringMeasure p =
   N*(t*B.len-w*(B.a⁻¹-B.b⁻¹)):=by
 have:IsFiniteMeasure (Lam.restrict (Set.Ioc B.a B.b)):=
  ⟨by rw [Measure.restrict_apply_univ]; exact Lam_finite_Ioc B.a_pos _⟩
 have hw:IntegrableOn (fun _ => w) (Set.Ioc B.a B.b) Lam:=integrable_const _
 have ht:IntegrableOn (fun r => t*r) (Set.Ioc B.a B.b) Lam:=
  (integrable_Lam B.a_pos _).const_mul _
 have hu (r) (hr:r∈belt p) (j) (hj:r∈slice p B j):
   g r=N*(t*(stretch p j*r)-w)/stretch p j:=by
  rw [on_ r hr j hj]
  have:=stretch_pos p j
  field_simp
 have hi:IntegrableOn (fun r => N*(t*r-w)) (Set.Ioc B.a B.b) Lam:=
  (ht.sub hw).const_mul _
 rw [(band_integral p B hi hu off).2,integral_const_mul,integral_sub ht hw,
  integral_const_mul,setIntegral_const,integral_Lam B.a_pos B.a_lt_b.le]
 rw [B.len_eq,mass_Lam B.a_pos B.a_lt_b.le,smul_eq_mul]
 ring
omit [NumberField K] in
lemma Job.cost_affine (U:Job p K c) (B:FreqBox) (t:ℝ) {fee:ℕ → ℝ} {w}
  (hw:Tendsto (fun n => fee n/σ.k n) σ.f (𝓝 w))
  (on_ : ∀ᶠ n in σ.f, ∀ r∈belt p, ∀ j,r∈slice p B j →
   U.spot n r=c.card n*(rounds σ B.h n*(σ.k n*r*t-fee n/stretch p j)))
  (off : ∀ᶠ n in σ.f, ∀ r∈belt p,(∀ j,r∉slice p B j) → U.spot n r=0):
  U.cost=t*(c.volume*B.μ)-c.volume*B.ν*w:=by
 have hx:t*(c.volume*B.μ)-c.volume*B.ν*w =
   c.volume*B.h*(t*B.len-w*(B.a⁻¹-B.b⁻¹)):=by rw [FreqBox.μ,B.ν_eq]; ring
 rw [hx]
 refine Tendsto.limUnder_eq ?_
 refine ((c.tendsto.mul (rounds_tendsto σ B.pos.le)).mul
  (tendsto_const_nhds.sub (hw.mul_const _))).congr' ?_
 filter_upwards [on_,off] with n hn hoff
 have hi:=integral_affine B (c.card n*rounds σ B.h n) (σ.k n*t) (fee n) (U.spot n)
  (fun r hr j hj => by rw [hn r hr j hj]; ring) hoff
 dsimp [Job.due]
 rw [hi,normalizer]
 have:=Radix.k_pos σ n
 field_simp
lemma other_prime_unit {q:Nat.Primes} (hq:q≠p):IsUnit (q:Ink p):=by
 have h:=(Nat.coprime_primes q.prop p.prop).mpr (fun h => hq (Subtype.ext h))
 have hz:(p:Tilt p (CPlus p))=0:=CharP.cast_eq_zero _ _
 rw [Font.unit_iff,map_natCast]
 have hc:=h.isCoprime.map (Int.castRingHom (Tilt p (CPlus p)))
 rw [map_natCast,map_natCast,hz] at hc
 exact hc.isUnit_of_dvd (dvd_zero _)
omit [NumberField K] in
lemma Job.pull_other (U:Job p K c) {q:Nat.Primes} (hq:q≠p) (e:ℕ → ℕ):
  Job.pull (scal K c (fun n => (q:ℕ)^e n)) U=U:=by
 funext n r
 ext x
 rw [scal_mem, ← Nat.cast_smul_eq_nsmul (Ink p),Nat.cast_pow]
 obtain ⟨a,ha⟩:=isUnit_iff_dvd_one.mp ((other_prime_unit hq).pow (e n))
 refine ⟨fun h => ?_,fun h => (U n r).smul_mem _ h⟩
 simpa only [← mul_smul,mul_comm a,← ha,one_smul] using (U n r).smul_mem a h
lemma precision_loss {τ D:ℝ} (hτ:0<τ) (hD:0≤D) (C B:ℝ) (f:ℝ → ℝ)
  (hs : ∀ t,0≤t → t+t≤D → f (t+t)≤f t+f t)
  (hu : ∀ t,0≤t → t≤D → ∀ x y:ℝ,τ+C*t<x → τ≤x → 0≤y → y<τ →
   f t≤t*(B*(x-y))):f D≤0:=by
 have bound (t:ℝ) (ht:0≤t) (hd:t≤D):f t≤B*C⁺*t^2:=by
  have hz:Continuous (fun e:ℝ => t*(B*((τ+C⁺*t+e)-(τ-e)))):=by fun_prop
  have he:t*(B*((τ+C⁺*t+0)-(τ-0)))=B*C⁺*t^2:=by ring
  rw [← he]
  refine ge_of_tendsto ((hz.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hτ)] with e he hk
  change 0<e at he
  change e≤τ at hk
  have ha:=mul_le_mul_of_nonneg_right (le_posPart C) ht
  have hb:=mul_nonneg (posPart_nonneg C) ht
  exact hu t ht hd _ _ (by linarith) (by linarith) (by linarith) (by linarith)
 have refine_bound (n:ℕ) (t:ℝ) (ht:0≤t) (hd:t≤D):
   f t≤B*C⁺*t^2/2^n:=by
  induction n generalizing t with
  | zero => simpa using bound t ht hd
  | succ n ih =>
    have h:=hs (t/2) (by positivity) (by simpa using hd)
    rw [add_halves] at h
    have h':=ih (t/2) (by positivity) (by linarith)
    refine h.trans ((add_le_add h' h').trans ?_)
    exact le_of_eq (by rw [pow_succ]; ring)
 exact ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  fun n => refine_bound n D hD le_rfl
def pScale (p:Nat.Primes) (K:Type) [Field K] (c:Coords σ) (e:ℕ → ℕ):Lines K c K c:=
 scal K c (fun n => (p:ℕ)^e n)
namespace Wash
open Job
variable (τ:K →+* CPlus p) (B:FreqBox) (c:Coords σ)
private lemma on_job (t:ℝ) (n:ℕ) {r:ℝ} {j:ℤ} (hj:r∈slice p B j):
  (basic τ).job B c t n r =
   Submodule.pi Set.univ (fun _ =>
    tintSub j τ (rounds σ B.h n) (σ.k n*r*t)):=by
 unfold job
 rw [cell_on _ _ _ _ _ hj]
 simp only [slab,basic,tintSub,Ink.pair,Ideal.span_insert]
lemma off_job (t:ℝ) (n:ℕ) {r:ℝ} (hr : ∀ j,r∉slice p B j):
  (basic τ).job B c t n r=⊤:=by
 apply top_unique
 intro x _
 rw [mem_job,cell_off _ _ _ _ _ hr]
 exact fun _ => Submodule.mem_top
lemma cost_basic {t:ℝ} (ht:0≤t):
  ((basic τ).job B c t).cost=t*(c.volume*B.μ):=by
 have hw:Tendsto (fun n => (0:ℝ)/σ.k n) σ.f (𝓝 0):=by
  simp only [zero_div]; exact tendsto_const_nhds
 rw [Job.cost_affine _ B t (fee:=fun _ => 0) hw]
 · ring
 · filter_upwards with n r hr j hj
   rw [spot,on_job _ _ _ _ _ hj,len_top_pi (fun _ => thin_tintSub _ _ _ _)]
   have h0:0≤σ.k n*r*t:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (belt_pos p hr).le) ht
   simp [len_tintSub,posPart_of_nonneg h0,Index.card]
 · filter_upwards with n r _ hr
   rw [spot,off_job _ _ _ _ _ hr,len_top]
private lemma on_pull (t:ℝ) (n:ℕ) (e:ℕ → ℕ) {r:ℝ} {j:ℤ} (hj:r∈slice p B j):
  pull (pScale p K c e) ((basic τ).job B c t) n r =
   Submodule.pi Set.univ (fun _ =>
    (tintSub j τ (rounds σ B.h n) (σ.k n*r*t)).comap
     (LinearMap.mulLeft (Ink p) ((p:Twist (Ink p) K)^e n))):=by
 ext
 rw [pScale,scal_mem,on_job _ _ _ _ _ hj]
 simp only [Submodule.mem_pi,Submodule.mem_comap,LinearMap.mulLeft_apply,Pi.smul_apply]
 simp only [nsmul_eq_mul,Nat.cast_pow]
lemma cost_saving {e:ℕ → ℕ} {w}
  (hw:Tendsto (fun n => e n*Real.log p/σ.k n) σ.f (𝓝 w)):
  ∀ᶠ t in atTop,(pull (pScale p K c e) ((basic τ).job B c t)).cost =
   t*(c.volume*B.μ)-c.volume*B.ν*w:=by
 filter_upwards [eventually_ge_atTop (0:ℝ),
  eventually_gt_atTop ((B.h*Real.log p+w)/B.a)] with t ht hb
 rw [div_lt_iff₀ B.a_pos] at hb
 refine cost_affine _ B t (fee:=fun n => e n*Real.log p) hw ?_ ?_
 · have hh:=((rounds_tendsto σ B.pos.le).mul_const (Real.log p)).add hw
   filter_upwards [hh.eventually (ge_mem_nhds hb)] with n hn r _ j hj
   have hk:=Radix.k_pos σ n
   have hu:=hn.trans
    (mul_le_mul_of_nonneg_left ((mem_slice p B).mp hj).1.le ht)
   rw [div_mul_eq_mul_div, ← add_div, ← add_mul,div_le_iff₀ hk] at hu
   have hz:(rounds σ B.h n+(e n:ℝ))*(Real.log p/(p:ℝ)^j)≤σ.k n*r*t:=by
    rw [← mul_div_assoc,div_le_iff₀ (pz_pos p j)]
    exact hu.trans (le_of_eq (by unfold stretch; ring))
   rw [spot,on_pull _ _ _ _ _ _ hj,len_top_pi
    (fun _ => (thin_tintSub _ _ _ _).comap _)]
   simp only [len_comap_pow_tintSub _ _ _ _ hz,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Index.card,stretch]
   ring
 · filter_upwards with n r _ hr
   rw [spot,pull,off_job _ _ _ _ _ hr,Submodule.comap_top,len_top]
end Wash
end CurveBSD.BSD.H.Model
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CountCat Module Filter Topology
namespace Count
variable {σ:Scale} {c d:Coords σ} {F:Level} {p q:Pole} {I:Index}
lemma cost_le_dimVol (U:Spaces c Qbar)
  (hp:p.Valid F) {x:Lists I c} (hx:BB σ F p x)
  (h : ∀ᶠ r in pairs σ I,delta x r∈U r.n):
  cost σ x≤ENNReal.ofReal
   (dimVol σ (fun n => finrank Qbar (U n))*F.degree*p.width⁺):=by
 classical
 let:=(AbsoluteValue.trivial:AbsoluteValue Qbar ℝ).toNormedField
 let J:Index:={
  val n:=Fin (finrank Qbar (U n))
 }
 have ht:=tendsto_dimVol_finrank U
 have ht':Tendsto (fun n => (σ.k n:ℝ)*J.card n/σ.s n) σ.f
   (𝓝 (dimVol σ (fun n => finrank Qbar (U n)))):=by
  simpa [Index.card,J] using ht
 let d:Coords σ:=⟨J,Index.fits_of_tendsto ht'⟩
 let P (n):=Linear.pivot (U n)
 let y:Lists I d:=fun n i j => x n i ((P n).key j)
 have hy:BB σ F p y:=
  Bound.reindex hx (fun n (ij:I n×d n) => (ij.1,(P n).key ij.2))
 apply le_trans (b:=cost σ y)
 · apply cost_le_of_pairs
   filter_upwards [h] with r hr e
   have e':delta x r∘(P r.n).key=0:=
    show delta y r=0 from sub_eq_zero.mpr e
   have hh:delta x r=0:=by
    rw [← (P _).cols_mulVec_pick _ hr,e',Matrix.mulVec_zero]
   exact sub_eq_zero.mp hh
 · have hvol:=d.volume_eq ht'
   rw [← charge_roomRead hp hy, ← hvol, ← len_room, ← weight_eq]
   exact charge_le_weight _
lemma dimVol_finrank_nonneg {K:Type} [Field K] (U:Spaces c K):
  0≤dimVol σ (fun n => finrank K (U n)):=
 ge_of_tendsto' (tendsto_dimVol_finrank U)
  (fun n => by have:=σ.s_pos n; positivity)
lemma tendsto_dimVol_rank {K:Type} [Field K] (M:Mat c d K):
  Tendsto (fun n => (σ.k n:ℝ)*(M n).rank/σ.s n) σ.f
   (𝓝 (dimVol σ (fun n => (M n).rank))):=
 tendsto_dimVol_finrank (c:=d) (fun n => (M n).mulVecLin.range)
lemma dimVol_finrank_ker {K:Type} [Field K] (M:Mat c d K):
  dimVol σ (fun n => finrank K (M n).mulVecLin.ker) =
   c.volume-dimVol σ (fun n => (M n).rank):=by
 rw [eq_sub_iff_add_eq,add_comm]
 apply tendsto_nhds_unique ((tendsto_dimVol_rank M).add
  (tendsto_dimVol_finrank (c:=c) (fun n => (M n).mulVecLin.ker)))
 apply c.tendsto.congr
 intro n
 rw [← add_div, ← mul_add, ← Nat.cast_add,Matrix.rank,
  LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]
 rfl
variable {M:Mat c d}
lemma rk_roomMap_le (hp:p.Valid F) (hq:q.Valid F)
  (hM:MatBound σ F (q-p) M):
  rk (roomMap c d F p q M)≤dimVol σ (fun n => (M n).rank)*F.degree*q.width⁺ := by
 let U:Spaces d Qbar:=fun n => (M n).mulVecLin.range
 have hnn:0≤dimVol σ (fun n => (M n).rank):=dimVol_finrank_nonneg U
 rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← size_imageSubobject]
 obtain ⟨I,y,hy,he⟩:=exists_charge (imageSubobject (roomMap c d F p q M))
 obtain ⟨x,rfl⟩:=in_image.mp hy
 obtain ⟨x,hx,rfl⟩:=roomRead_surj hp x
 rw [← he,roomMap_read hp hq hM hx,charge_roomRead hq (hM.run hx)]
 exact cost_le_dimVol U hq (hM.run hx) (Eventually.of_forall fun r =>
  ⟨delta x r,(delta_run M x r).symm⟩)
lemma le_rk_roomMap (hp:p.Valid F) (hq:q.Valid F)
  (hM:MatBound σ F (q-p) M):
  dimVol σ (fun n => (M n).rank)*F.degree*p.width⁺ ≤ rk (roomMap c d F p q M):=by
 let U:Spaces c Qbar:=fun n => (M n).mulVecLin.ker
 have:=dimVol_finrank_nonneg U
 have h:size (kernelSubobject (roomMap c d F p q M)) ≤
   dimVol σ (fun n => finrank Qbar (U n))*F.degree*p.width⁺ := by
  obtain ⟨I,x,hx,he⟩:=exists_charge (kernelSubobject (roomMap c d F p q M))
  obtain ⟨x,hx',rfl⟩:=roomRead_surj hp x
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← he,charge_roomRead hp hx']
  exact cost_le_dimVol U hp hx' ((in_kernel_roomMap hp hq hM hx').mp hx)
 rw [dimVol_finrank_ker M,sub_mul,sub_mul, ← len_room,
  ← size_kernel_add_rk (roomMap c d F p q M),add_sub_assoc] at h
 exact sub_nonneg.mp (nonneg_of_le_add_right h)
end CurveBSD.BSD.P2.Count
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
namespace BSD.H2.Binary
open Obs
structure Alphabet where
 carrier:Type
 [finAlphabet:FinAlphabet carrier]
namespace Alphabet
instance:CoeSort Alphabet Type:=⟨carrier⟩
noncomputable instance projection2484L31p1:BsdAux.TypeOf (@finAlphabet) := @finAlphabet
abbrev of (α:Type) [FinAlphabet α]:Alphabet:=⟨α⟩
variable {A B C D:Alphabet}
structure Hom (A B:Alphabet) where
 e:A ≃ B
instance:Groupoid Alphabet where
 Hom:=Hom
 id _:=⟨.refl _⟩
 comp f g:=⟨f.e.trans g.e⟩
 inv f:=⟨f.e.symm⟩
 id_comp _:=rfl
 comp_id _:=rfl
 assoc _ _ _:=rfl
 inv_comp f:=congrArg Hom.mk (Equiv.symm_trans_self f.e)
 comp_inv f:=congrArg Hom.mk (Equiv.self_trans_symm f.e)
instance:CoeFun (A ⟶ B) (fun _ => A → B):=⟨fun f => f.e⟩
lemma hom_ext {f g:A ⟶ B} (h : ∀ x,f x=g x):f=g:=
 congrArg Hom.mk (Equiv.ext h)
def iso (e:A ≃ B):A ≅ B:=
 ⟨⟨e⟩,Groupoid.inv ⟨e⟩,Groupoid.comp_inv _,Groupoid.inv_comp _⟩
instance:MonoidalCategory Alphabet where
 tensorObj A B:=of (A×B)
 tensorUnit:=of Unit
 whiskerLeft _ _ _ f:=⟨Equiv.prodCongr (.refl _) f.e⟩
 whiskerRight f _:=⟨Equiv.prodCongr f.e (.refl _)⟩
 tensorHom f g:=⟨Equiv.prodCongr f.e g.e⟩
 associator A B C:=iso (.prodAssoc A B C)
 leftUnitor A:=iso (.punitProd A)
 rightUnitor A:=iso (.prodPUnit A)
 tensorHom_def _ _:=rfl
 id_tensorHom_id _ _:=rfl
 tensorHom_comp_tensorHom _ _ _ _:=rfl
 whiskerLeft_id _ _:=rfl
 id_whiskerRight _ _:=rfl
 associator_naturality _ _ _:=rfl
 leftUnitor_naturality _:=rfl
 rightUnitor_naturality _:=rfl
 pentagon _ _ _ _:=rfl
 triangle _ _:=rfl
instance:SymmetricCategory Alphabet where
 braiding A B:=iso (.prodComm A B)
 braiding_naturality_left _ _:=rfl
 braiding_naturality_right _ _ _ _:=rfl
 hexagon_forward _ _ _:=rfl
 hexagon_reverse _ _ _:=rfl
 symmetry _ _:=rfl
@[simp] theorem id_apply (x:A):(𝟙 A) x=x:=rfl
@[simp] theorem comp_apply (f:A ⟶ B) (g:B ⟶ C) (x:A):
  (f ≫ g) x=g (f x):=rfl
@[simp] theorem tensor_apply (f:A ⟶ C) (g:B ⟶ D) (x:(A ⊗ B:Alphabet)):
  (f ⊗ₘ g) x=(f x.1,g x.2):=rfl
@[simp] theorem braiding_apply (x:(A ⊗ B:Alphabet)):
  (β_ A B).hom x=(x.2,x.1):=rfl
end Alphabet
open P2.Count
noncomputable local instance projection2484L98p1:BsdAux.TypeOf (@FinAlphabet.finite) := @FinAlphabet.finite
noncomputable local instance projection2484L98p2:BsdAux.TypeOf (@FinAlphabet.nonempty) := @FinAlphabet.nonempty
def encode (X:Type) [Finite X] [Nonempty X]:Letter:=
 have:NeZero (Nat.card X):=⟨Nat.card_pos.ne'⟩
 .atom (Nat.card X) inferInstance
def decode (X:Type) [Finite X] [Nonempty X]:encode X ≃ X:=
 (Letter.Point.equiv _ _).trans (Finite.equivFin X).symm
variable (σ:Scale)
abbrev I (n:ℕ):=Fin ⌊σ.s n⌋₊
lemma rate_encode (A:Alphabet):
  rate σ (fun n => Nat.card (encode (I σ n → A))) =
   ENNReal.ofReal (Real.log (Nat.card A)):=by
 apply rate_of_tendsto
 simp only [Nat.card_congr (decode _),Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
  mul_div_right_comm]
 simpa using (tendsto_nat_floor_div_atTop.comp σ.s_top).mul_const (Real.log (Nat.card A))
def register (A:Alphabet):Label σ where
 val n:=encode (I σ n → A)
 bounded:=(rate_encode σ A).trans_ne ENNReal.ofReal_ne_top
lemma alphabetRate (A:Alphabet):
  (register σ A).rate=Real.log (Nat.card A):=by
 dsimp only [Label.rate,register]
 rw [rate_encode,ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast Nat.card_pos))]
def wordE {σ:Scale} {A:Alphabet} {n:ℕ}:register σ A n ≃ (I σ n → A):=
 decode _
def word {σ:Scale} {A:Alphabet} {n:ℕ} (x:register σ A n):I σ n → A:=
 @wordE σ A n x
variable {A B:Alphabet}
lemma ext {C:Label σ} {f g:C ⟶ register σ A}
  (h : ∀ n x i,word (f n x) i=word (g n x) i):f=g:=
 Label.hom_ext fun n x => wordE.injective (funext (h n x))
def move (f:A ⟶ B):register σ A ⟶ register σ B:=
 ⟨fun _ => wordE.trans (((Equiv.refl _).arrowCongr f.e).trans wordE.symm)⟩
@[simp] theorem word_move (f:A ⟶ B) (n x i):
  word (move σ f n x) i=f (word x i):=by
 exact congrFun (Equiv.apply_symm_apply wordE _) i
abbrev power:Alphabet ⥤ Label σ where
 obj:=register σ
 map:=move σ
 map_id _:=ext σ (fun _ _ _ => by simp)
 map_comp _ _:=ext σ (fun _ _ _ => by simp)
def pair (A B:Alphabet):
  register σ A ⊗ register σ B ≅ register σ (A ⊗ B):=
 Label.iso fun n =>
  (wordE.prodCongr wordE).trans
   ((Equiv.arrowProdEquivProdArrow ..).symm.trans (@wordE σ (A ⊗ B) n).symm)
@[simp] theorem word_pair (n) (x:(register σ A ⊗ register σ B) n) (i):
  word ((pair σ A B).hom n x) i=(word x.1 i,word x.2 i):=
 congrFun (Equiv.apply_symm_apply wordE _) i
def unit:(𝟙_ (Label σ)) ≅ register σ (𝟙_ Alphabet):=
 Label.iso fun n =>
  (Equiv.ofUnique Unit (I σ n → Unit)).trans (@wordE σ (𝟙_ Alphabet) n).symm
section
variable {σ} {C D E:Label σ}
lemma left (f:C ⟶ D) (n) (x:(C ⊗ E) n):
  (f ▷ E) n x=(f n x.1,x.2):=rfl
lemma right (f:C ⟶ D) (n) (x:(E ⊗ C) n):
  (E ◁ f) n x=(x.1,f n x.2):=rfl
end
instance:(power σ).Monoidal:=by
 refine Functor.CoreMonoidal.toMonoidal ⟨unit σ,pair σ, ?_, ?_, ?_, ?_, ?_⟩
 all_goals
  intros
  apply ext σ
  intro n x i
  simp only [power,Label.comp_apply,word_pair,word_move]
  simp only [left,right,word_pair,word_move]
  rfl
instance:(power σ).Braided where
 braided A B:=by
  change (pair σ A B).hom ≫ move σ _=(β_ _ _).hom ≫ (pair σ B A).hom
  apply ext σ
  intro n x i
  simp only [Label.comp_apply,word_move,word_pair]
  simp only [Label.braiding_apply]
  rfl
open Opposite
def turn:Alphabet ⥤ Alphabetᵒᵖ where
 obj:=op
 map f:=(Groupoid.inv f).op
 map_id _:=rfl
 map_comp _ _:=rfl
instance:turn.Monoidal:=by
 refine Functor.CoreMonoidal.toMonoidal
  ⟨Iso.refl _,fun _ _ => Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
 all_goals intros; rfl
instance:turn.Braided where braided _ _:=rfl
section
variable {X Y X' Y':Type} [Nonempty X] [Nonempty Y] [Nonempty Y']
lemma controlled_repr (e:X×Y ≃ X'×Y')
  (h : ∀ a b,a.1=b.1 ↔ (e a).1=(e b).1):
  ∃ (g:X ≃ X') (t:Y ≃ Y') (f:X → Equiv.Perm Y),
   ∀ a,e a=(g a.1,t (f a.1 a.2)):=by
 inhabit X
 inhabit Y
 inhabit Y'
 let g x:=(e (x,default)).1
 have hg (a):g a.1=(e a).1:=(h _ _).mp rfl
 have bi:Function.Bijective g:=by
  refine ⟨fun _ _ he => (h _ _).mpr he,fun x => ?_⟩
  obtain ⟨a,ha⟩:=e.surjective (x,default)
  exact ⟨a.1,by rw [hg,ha]⟩
 have bib (x:X):Function.Bijective (fun y => (e (x,y)).2):=by
  constructor
  · intro y y' hy
    exact congrArg Prod.snd (e.injective (Prod.ext ((h (x,y) (x,y')).mp rfl) hy))
  · intro y'
    obtain ⟨⟨x₀,y⟩,he⟩:=e.surjective (g x,y')
    have hx:x₀=x:=bi.1 (by simpa [he] using hg (x₀,y))
    subst x₀
    exact ⟨y,congrArg Prod.snd he⟩
 let tx (x:X):=Equiv.ofBijective _ (bib x)
 let t:=tx default
 refine ⟨Equiv.ofBijective _ bi,t,fun x => (tx x).trans t.symm,fun a => ?_⟩
 exact Prod.ext (hg a).symm (t.apply_symm_apply ((tx a.1) a.2)).symm
end
lemma controls_first {σ:Option Scale} {X Y X' Y':Label σ}
  {D:Device (Label σ)} {c d:D.Family}
  (hc:Device.Coherent c) (hd:Device.Coherent d)
  (h:Device.Control c d) (e:X ⊗ Y ≅ X' ⊗ Y')
  (he : ∀ n a b,a.1=b.1 ↔ (e.hom n a).1=(e.hom n b).1):
  (Device.act _ e (((Device.ten _ (c X) (d Y)))))=(Device.ten _ (c X') (d Y')):=by
 choose g t f hf using fun n => controlled_repr (e.hom.e n) (he n)
 have ee:e=Label.control f ≪≫ (Label.iso g ⊗ᵢ Label.iso t):=
  Iso.ext (Label.hom_ext hf)
 rw [ee,Device.act_trans,h f,Device.act_tensor,hc.act,hd.act]
end BSD.H2.Binary
open CategoryTheory MonoidalCategory Functor.Monoidal
namespace BSD.H2.Binary
open Obs P2.Count
variable {P:Places} {G:Rig} {σ:Scale}
variable (S:Anchored P G σ) {A B:Alphabet}
abbrev Wire (S:Anchored P G σ):Alphabet ⥤ G.Ob:=
 power σ ⋙ S.F
abbrev Point (A:Alphabet):=S.gen.pt ((Wire S).obj A)
def pole (t:ℝ) (A:Alphabet):Point S A:=
 S.c none t (register σ A)
lemma move_pole (t:ℝ) (e:A ≅ B):
  (Device.act _ ((Wire S).mapIso e) (pole S t A))=pole S t B:=
 S.act_c none trivial ((power σ).mapIso e)
lemma pair_merge (x:Point S A) (y:Point S B):
  (Device.act _ (μIso (Wire S) A B) (((Device.ten _ x y))))=S.act (pair σ A B) (S.ten x y):=
 S.gen.act_trans (μIso S.F _ _) (S.F.mapIso (pair σ A B)) _
lemma pair_pole (t:ℝ) (A B:Alphabet):
  (Device.act _ (μIso (Wire S) A B) (((Device.ten _ (pole S t A) (pole S t B))))) =
   pole S t (A ⊗ B):=by
 rw [pair_merge,pole,pole,S.ten_c _ trivial,S.act_c _ trivial]
 rfl
def Shows (o:Obs A) (x:Point S A):Prop:=
 ∃ (X Y:Label σ) (e:X ⊗ Y ≅ register σ A),
  (∀ n a b,a.1=b.1 ↔ ∀ i,o (word (e.hom n a) i) (word (e.hom n b) i)) ∧
  X.rate=o.entropy ∧
  S.act e (S.ten (S.c none 1 X) (S.c none 0 Y))=x
lemma Shows.unique {o:Obs A} {x y:Point S A}
  (hx:Shows S o x) (hy:Shows S o y):x=y:=by
 obtain ⟨X,Y,e,he,_,rfl⟩:=hx
 obtain ⟨X',Y',e',he',_,rfl⟩:=hy
 let d:=e ≪≫ e'.symm
 have ed:e=d ≪≫ e':=by simp [d]
 rw [ed] at he ⊢
 rw [Assignment.act_trans]
 congr 1
 exact controls_first ((S.coil none).coherent _ trivial)
  ((S.coil none).coherent _ trivial)
  ((S.coil none).control trivial trivial zero_le_one) d
  (fun n a b => (he n a b).trans (he' n _ _).symm)
lemma Shows.move {o:Obs A} {x:Point S A}
  (hx:Shows S o x) (e:A ≅ B):
  Shows S (o.comap e.hom.e.symm) ((Device.act _ ((Wire S).mapIso e) x)):=by
 obtain ⟨X,Y,d,hd,hr,rfl⟩:=hx
 refine ⟨X,Y,d ≪≫ (power σ).mapIso e, ?_,by simpa,S.act_trans ..⟩
 intro n a b
 simpa [Functor.mapIso,power] using hd n a b
lemma Shows.pair {o:Obs A} {p:Obs B} {x:Point S A} {y:Point S B}
  (hx:Shows S o x) (hy:Shows S p y):
  Shows S (A:=A ⊗ B) (o.prod p) ((Device.act _ (μIso (Wire S) A B) (((Device.ten _ x y))))):=by
 obtain ⟨X,Y,e,he,re,rfl⟩:=hx
 obtain ⟨X',Y',e',he',re',rfl⟩:=hy
 refine ⟨X ⊗ X',Y ⊗ Y',shuffle4 .. ≪≫ (e ⊗ᵢ e') ≪≫ Binary.pair σ A B, ?_, ?_, ?_⟩
 · intro n a b
   simp only [Iso.trans_hom,Label.comp_apply,word_pair,tensorIso_hom]
   simp only [Label.tensor_apply,Obs.prod_rel,forall_and]
   exact Prod.ext_iff.trans
    ((he n (a.1.1,a.2.1) (b.1.1,b.2.1)).and (he' n (a.1.2,a.2.2) (b.1.2,b.2.2)))
 · rw [Label.rate_tensor,re,re']
   exact (Obs.entropy_prod ..).symm
 · have hd:S.act (shuffle4 X X' Y Y')
      (S.ten (S.c none 1 (X ⊗ X')) (S.c none 0 (Y ⊗ Y'))) =
     S.ten (S.ten (S.c none 1 X) (S.c none 0 Y))
      (S.ten (S.c none 1 X') (S.c none 0 Y')):=by
    rw [← S.ten_c _ trivial, ← S.ten_c _ trivial]
    exact (S.dev S.gen).act_shuffle4 ..
   rw [Assignment.act_trans,hd,Assignment.act_trans,Assignment.act_tensor,pair_merge]
lemma unit_const:
  S.c none 1 (𝟙_ _)=S.c none 0 (𝟙_ _):=
 dist_eq_zero.mp (by simp only [S.dist_c,Label.rate_unit,Real.sqrt_zero,mul_zero])
lemma shows_full (A:Alphabet):Shows S full (pole S 1 A):=by
 refine ⟨_,_,ρ_ _, ?_,by rw [alphabetRate,entropy_full], ?_⟩
 · intro n a b
   exact ⟨fun h i => congrArg (word · i) h,fun h => wordE.injective (funext h)⟩
 · rw [← unit_const,S.ten_c _ trivial,S.act_c _ trivial]
   rfl
private lemma shows_blank (A:Alphabet):Shows S (A:=A) blank 0:=by
 refine ⟨_,_,λ_ _, ?_,by simp, ?_⟩
 · exact fun _ _ _ => iff_of_true rfl (fun _ => trivial)
 · rw [unit_const,S.ten_c _ trivial,S.act_c _ trivial,S.c_zero]
lemma exists_shows (o:Obs A) : ∃ x,Shows S o x:=by
 obtain ⟨U,V,_,_,e,rfl⟩:=o.exists_split
 have h:=Shows.pair S (shows_full S (.of U)) (shows_blank S (.of V))
 rw [Obs.prod_blank] at h
 exact ⟨_,h.move S (Alphabet.iso e.symm)⟩
def sight (o:Obs A):Point S A:=
 (exists_shows S o).choose
lemma shows_sight (o:Obs A):Shows S o (sight S o):=
 (exists_shows S o).choose_spec
lemma sight_full (A:Alphabet):sight S full=pole S 1 A:=
 Shows.unique S (shows_sight ..) (shows_full ..)
lemma move_sight (e:A ≅ B) (o:Obs A):
  (Device.act _ ((Wire S).mapIso e) (sight S o))=sight S (o.comap e.hom.e.symm):=
 Shows.unique S ((shows_sight ..).move S e) (shows_sight ..)
lemma pair_sight (o:Obs A) (p:Obs B):
  (Device.act _ (μIso (Wire S) A B) (((Device.ten _ (sight S o) (sight S p))))) =
   sight S (A:=A ⊗ B) (o.prod p):=
 Shows.unique S ((shows_sight ..).pair S (shows_sight ..)) (shows_sight ..)
@[simp] theorem h_pole (t:ℝ) (A:Alphabet):S.h (pole S t A)=0:=
 S.h_c trivial _
@[simp] theorem h_sight (o:Obs A):S.h (sight S o)=0:=by
 obtain ⟨X,Y,e,_,_,he⟩:=shows_sight S o
 change S.h (A:=S.F.obj (register σ A)) _=_
 rw [← he,Assignment.h_label_act,Assignment.h_label_ten,S.h_c trivial,S.h_c trivial, add_zero]

lemma norm_pole (t:ℝ) (A:Alphabet):
  dist 0 (pole S t A)^2=t^2*Real.log (Nat.card A):=by
 let X:=register σ A
 have hd:=S.dist_c none X 0 t
 rw [S.c_zero] at hd
 change dist 0 (S.c none t X)^2=_
 rw [hd,mul_pow,sq_abs,Real.sq_sqrt X.rate_nonneg,alphabetRate]
 ring
lemma norm_sight (o:Obs A):
  dist 0 (sight S o)^2=o.entropy:=by
 obtain ⟨X,Y,e,_,hr,he⟩:=shows_sight S o
 rw [← he]
 change @dist (S.st none (register σ A)) _ 0 _ ^2=_
 rw [← S.c_zero, ← S.act_c _ trivial e,S.dist_act, ← S.ten_c _ trivial,S.dist_ten_right,
  S.dist_c,mul_pow,Real.sq_sqrt X.rate_nonneg,hr]
 norm_num
lemma sight_full_plus (A:Alphabet):
  CAT.plus (sight S full) (pole S (-1) A)=0:=by
 rw [sight_full]
 apply Eq.symm
 apply dist_eq_zero.mp
 apply sq_eq_zero_iff.mp
 rw [CAT.dist_zero_plus_sq,CAT.pair,norm_pole,norm_pole]
 let X:=register σ A
 have hd:dist (pole S 1 A) (pole S (-1) A)=_:=
  S.dist_c none X 1 (-1)
 rw [hd,mul_pow,sq_abs,Real.sq_sqrt X.rate_nonneg,alphabetRate]
 ring
lemma pole_mem (Q:Bouquet S) (t:ℝ) (A:Alphabet):
  pole S t A∈Q.set none (register σ A):=
 Q.anchor ..
lemma sight_mem (Q:Bouquet S) (o:Obs A):
  sight S o∈Q.set none (register σ A):=by
 obtain ⟨X,Y,e,_,_,he⟩:=shows_sight S o
 rw [← he]
 exact Q.act e (Q.ten (Q.anchor ..) (Q.anchor ..))
end BSD.H2.Binary
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
variable {P:Places} {G:Rig} {σ:Scale} {A C:Label σ}
namespace PRE
variable (B:PRE P G σ)
def thinAnchor:(j:Option P) → ℝ → (A:Label σ) →
  (B.toHSystem.dense.site j).pt (B.F.obj A)
 | none,t,A => ⟨B.c none (max t 0) A,B.mem_denseRegion _ (by
    rw [B.h_c (le_max_right t 0)]
    simp)⟩
 | some v,t,A => B.c (some v) (max t 0) A
abbrev thin:PRE P G σ where
 toHSystem:=B.toHSystem.dense
 toAssignment:=B.toAssignment
 c:=B.thinAnchor
 c_zero j A:=by
  cases j with
  | none =>
    apply Subtype.ext
    rw [thinAnchor]
    exact (by simp:B.c none (max 0 0) A=0)
  | some v => simp [thinAnchor]
 coil j:=by
  cases j with
  | none =>
    exact (B.coil none).induce (fun _ x => x.1) 1 one_pos
     (fun x y => (one_mul (dist x y)).symm) (fun _ _ => rfl) (fun _ _ => rfl)
     (fun t ht _ => by simp [thinAnchor,max_eq_left (show 0≤t from ht)]; rfl)
  | some v =>
    exact (B.coil (some v)).induce (fun _ x => x) 1 one_pos
     (fun x y => (one_mul (dist x y)).symm) (fun _ _ => rfl) (fun _ _ => rfl)
     (fun t ht _ => by simp [thinAnchor,max_eq_left (show 0≤t from ht)]; rfl)
 ray_c j A:=by
  intro s t hs ht
  have h:dist (B.c j (max s 0) A) (B.c j (max t 0) A) = |s-t| * √A.rate:=by
   rw [max_eq_left hs,max_eq_left ht]
   exact B.ray_c _ A hs ht
  cases j <;> exact h
 centered_c j {t} _ A:=by
  have h:=B.centered_c j (le_max_right t 0) A
  cases j <;> exact h
 h_c {t} _ A:=B.h_c (le_max_right t 0) A
 R_c v t A:=B.R_c v (max t 0) A
lemma thin_dense (Z):Dense {x:B.thin.gen.pt Z | B.thin.h x≠⊤}:=
 B.dense_finite Z
lemma thin_c_loc (v:P) {t} (ht:0≤t) (A):
  B.thin.c (some v) t A=B.c (some v) t A:=
 congrArg (fun t => B.c (some v) t A) (max_eq_left ht)
def inflate (x:B.thin.st none A):B.st none A:=x.1
lemma exists_inflate {x:B.st none A} (hx:B.h x≠⊤) : ∃ y,B.inflate y=x:=
 ⟨⟨x,B.mem_denseRegion x hx⟩,rfl⟩
@[simp] theorem dist_inflate (x y:B.thin.st none A):
  dist (B.inflate x) (B.inflate y)=dist x y:=rfl
@[simp] theorem inflate_zero (A):B.inflate (0:B.thin.st none A)=0:=rfl
@[simp] theorem centered_inflate (x:B.thin.st none A):
  Centered (B.inflate x) ↔ Centered x := .rfl
@[simp] theorem inflate_act (e:A ≅ C) (x:B.thin.st none A):
  B.inflate (B.thin.act e x)=B.act e (B.inflate x):=rfl
@[simp] theorem inflate_ten (x:B.thin.st none A) (y:B.thin.st none C):
  B.inflate (B.thin.ten x y)=B.ten (B.inflate x) (B.inflate y):=rfl
@[simp] theorem inflate_mix (t) (x y:B.thin.st none A):
  B.inflate (mix t x y)=mix t (B.inflate x) (B.inflate y):=
 map_mix_of_dist B.inflate 1 (fun x y => (one_mul (dist x y)).symm) ..
@[simp] theorem inflate_scale (t) (x:B.thin.st none A):
  B.inflate (scale t x)=scale t (B.inflate x):=
 map_scale_of_mix _ (B.inflate_zero A) B.inflate_mix ..
@[simp] theorem inflate_inj (x y:B.thin.st none A):B.inflate x=B.inflate y ↔ x=y:=
 ⟨Subtype.ext,congrArg _⟩
@[simp] theorem emits_inflate (x:B.thin.st none A) (f:Label.Map A C)
  (y:B.thin.st none C):
  B.emits (B.inflate x) f (B.inflate y) ↔ B.thin.emits x f y:=
 B.inflate_inj (B.thin.act (Label.S f) (B.thin.ten x y)) (B.thin.ten x y)
@[simp] theorem h_inflate (x:B.thin.st none A):B.h (B.inflate x)=B.thin.h x:=rfl
@[simp] theorem R_inflate (v:P) (x:B.thin.st none A):
  B.R v (B.inflate x)=B.thin.R v x:=rfl
lemma thin_R_scale (v:P) (x:B.thin.st none A) (t):
  B.thin.R v (scale t x)=B.R v (scale t (B.inflate x)):=by
 rw [← B.inflate_scale,B.R_inflate]
end PRE
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
open Filter Filter Topology Set
namespace Nest
variable {σ:Scale} (W:Nest σ) {A B C:Label σ}
def Bath (A:Label σ):Type:=closure {x:W.pt A | W.Emitter x}
namespace Bath
variable {W}
def val (x:W.Bath A):W.pt A:=x.1
lemma closed_mem (x:W.Bath A):x.val∈closure {x:W.pt A | W.Emitter x}:=
 x.2
def ofEmitter {x:W.pt A} (h:W.Emitter x):W.Bath A:=
 ⟨x,subset_closure h⟩
@[simp] theorem val_ofEmitter {x:W.pt A} (h:W.Emitter x):(ofEmitter h).val=x:=rfl
@[simp] theorem val_inj {x y:W.Bath A}:x.val=y.val ↔ x=y:=
 ⟨Subtype.ext,congrArg _⟩
instance:MetricSpace (W.Bath A):=by unfold Bath; infer_instance
@[simp] theorem dist_val (x y:W.Bath A):dist x.val y.val=dist x y:=rfl
lemma continuous_val:Continuous (val:W.Bath A → W.pt A):=continuous_subtype_val
instance:CompleteSpace (W.Bath A):=isClosed_closure.completeSpace_coe
local instance:MixClosed (closure {x:W.pt A | W.Emitter x}):=
 MixClosed.closure ⟨by intros; apply W.emitter_mix; assumption; assumption⟩
instance:CAT0 (W.Bath A):=inferInstanceAs (CAT0 (closure {x:W.pt A | W.Emitter x}))
@[simp] theorem val_mix (t:ℝ) (x y:W.Bath A):
  (mix t x y).val=mix t x.val y.val:=coe_mix t x y
lemma dense:Dense {x:W.Bath A | W.Emitter x.val}:=by
 intro x
 rw [Metric.mem_closure_iff]
 intro ε hε
 obtain ⟨y,hy,d⟩:=Metric.mem_closure_iff.mp x.closed_mem ε hε
 exact ⟨ofEmitter hy,hy,d⟩
lemma self (x:W.Bath A):Emits x.val x.val:=
 closure_minimal (s:={x:W.pt A | W.Emitter x}) (t:={x | Emits x x})
  (fun _ h => Therm.Emitter.self_emit h)
  ((W.closed_emit _).preimage (continuous_id.prodMk continuous_id))
  x.closed_mem
instance:PartialOrder (W.Bath A) where
 le x y:=Emits y.val x.val
 le_refl x:=self x
 le_trans _ _ _ h k:=Emit.trans k h
 le_antisymm _ _ h k:=Subtype.ext (W.antisymm k h)
@[simp] theorem emits_iff (x y:W.Bath A):Emits x.val y.val ↔ y≤x := .rfl
instance:Zero (W.Bath A):=
 ⟨ofEmitter (x:=0) (by simpa using W.emitter_c 0 A)⟩
@[simp] theorem val_zero:(0:W.Bath A).val=0:=rfl
@[simp] theorem norm_val (x:W.Bath A):dist 0 x.val=dist 0 x:=rfl
def translate (t:ℝ) (x:W.Bath A):W.Bath A:=
 ⟨W.move t x.val,MapsTo.closure (f:=fun x => W.move t x)
  (fun _ => W.emitter_move t) (CurveBSD.Continuous.splitShift (W.tr A) (continuous_const (y:=t)) continuous_id') x.closed_mem⟩
@[simp] theorem val_translate (t:ℝ) (x:W.Bath A):
  (translate t x).val=W.move t x.val:=rfl
@[simp] theorem val_translate_zero (t:ℝ):
  (translate t (0:W.Bath A)).val=W.c t A:=W.tr_origin ..
lemma bounds_iff {a b} (x:W.Bath A):
  W.Bounds a b x.val ↔ x∈Icc (translate a 0) (translate b 0):=by
 rw [mem_Icc, ← emits_iff, ← emits_iff,val_translate_zero,val_translate_zero]
 exact ⟨fun h => ⟨h.low,h.high⟩,fun h => ⟨h.1,h.2⟩⟩
lemma emitter {a b} (x:W.Bath A) (h:W.Bounds a b x.val):W.Emitter x.val:=
 ⟨h.capped,x.self⟩
def turn {e:A ≅ B} (h:W.Gate e) (x:W.Bath A):W.Bath B:=
 ⟨(Device.act _ e x.val),MapsTo.closure (fun _ hx => Therm.Emitter.act hx h)
  (W.continuous_act e) x.closed_mem⟩
@[simp] theorem val_turn {e:A ≅ B} (h:W.Gate e) (x:W.Bath A):
  (turn h x).val=(Device.act _ e x.val):=rfl
def pairUp (x:W.Bath A) (y:W.Bath B):W.Bath (A ⊗ B):=
 ⟨(Device.ten _ x.val y.val),by
  have h:(x.val,y.val)∈closure ({x | W.Emitter x} ×ˢ {y | W.Emitter y}):=by
   rw [closure_prod_eq]
   exact ⟨x.closed_mem,y.closed_mem⟩
  exact MapsTo.closure (fun z (hz:z∈({x | W.Emitter x} ×ˢ {y | W.Emitter y})) => Therm.Emitter.tensor hz.1 hz.2) (W.continuous_ten A B) h⟩
@[simp] theorem val_pairUp (x:W.Bath A) (y:W.Bath B):
  (pairUp x y).val=(Device.ten _ x.val y.val):=rfl
@[simp] theorem pairUp_le (x x':W.Bath A) (y y':W.Bath B):
  pairUp x y≤pairUp x' y' ↔ x≤x'∧y≤y':=
 W.emits_tensor_iff ..
section
variable [Conic W]
instance:IsCone (W.Bath A) where
 exists_dilations:=by
  refine ⟨fun t x => ⟨scale t x.val,
   MapsTo.closure (f:=scale t) (fun _ h => W.emitter_scale h t)
    (Continuous.catScale (continuous_const (y:=t)) continuous_id') x.closed_mem⟩, ?_⟩
  exact ⟨fun x => Subtype.ext (scale_zero x.val),
   fun x => Subtype.ext (scale_one x.val),fun x => dilations_scale.ray x.val,
   fun ht x y => dilations_scale.dist_eq ht x.val y.val⟩
@[simp] theorem val_scale (t) (x:W.Bath A):
  (scale t x).val=scale t x.val:=
 map_scale_of_mix _ val_zero val_mix ..
end
end Bath
namespace Grade
variable {W} {x x':W.pt A} {y y':W.pt B} {z w:W.pt (A ⊗ B)}
lemma dist_left (h:W.Grade z x y) (k:W.Grade w x' y'):dist x x'≤dist z w:=
 (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.dist_le k))
lemma dist_right (h:W.Grade z x y) (k:W.Grade w x' y'):dist y y'≤dist z w:=
 (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  ((le_add_of_nonneg_left (sq_nonneg _)).trans (h.dist_le k))
lemma limit {f:ℕ → W.pt (A ⊗ B)} {g:ℕ → W.pt A} {h:ℕ → W.pt B}
  (hf:Tendsto f atTop (𝓝 z)) (hg:Tendsto g atTop (𝓝 x)) (hh:Tendsto h atTop (𝓝 y))
  (k : ∀ i,W.Grade (f i) (g i) (h i)):W.Grade z x y:=by
 have hp:Tendsto (fun i => (Device.ten _ (g i) (h i))) atTop (𝓝 ((Device.ten _ x y))):=
  ((W.continuous_ten A B).tendsto _).comp (hg.prodMk_nhds hh)
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 have a:0<ε/3:=by positivity
 obtain ⟨i,h1,h3⟩:=((Metric.tendsto_nhds.mp hf _ a).and
  (Metric.tendsto_nhds.mp hp _ a)).exists
 filter_upwards [Metric.tendsto_nhds.mp (k i).tendsto _ a] with t h2
 rw [dist_comm] at h1
 refine lt_of_le_of_lt (dist_triangle4 _ (W.bake t (f i)) ((Device.ten _ (g i) (h i))) _) ?_
 linarith only [W.dist_bake t z (f i),h1,h2,h3]
end Grade
namespace Bath
variable {W}
private lemma lim_of_short {X Y:Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
  {f:ℕ → X} {g:ℕ → Y} {x}
  (hf:Tendsto f atTop (𝓝 x)) (h : ∀ i j,dist (g i) (g j)≤dist (f i) (f j)):
  ∃ y,Tendsto g atTop (𝓝 y):=by
 refine cauchy_iff_exists_le_nhds.mp (show CauchySeq g from Metric.cauchySeq_iff.mpr ?_)
 intro ε hε
 obtain ⟨i,hi⟩:=Metric.cauchySeq_iff.mp hf.cauchySeq ε hε
 exact ⟨i,fun m hm n hn => lt_of_le_of_lt (h m n) (hi m hm n hn)⟩
lemma exists_grade (z:W.Bath (A ⊗ B)):
  ∃ x:W.Bath A, ∃ y:W.Bath B,W.Grade z.val x.val y.val ∧
   Emit z.val (fun _ a => a.1) x.val∧Emit y.val (fun _ a => (0,a)) z.val:=by
 obtain ⟨f,hf,h⟩:=mem_closure_iff_seq_limit.mp z.closed_mem
 choose g j k p q using fun i => W.exists_grade_emitter (hf i)
 obtain ⟨x,hx⟩:=lim_of_short h (fun i l => (k i).dist_left (k l))
 obtain ⟨y,hy⟩:=lim_of_short h (fun i l => (k i).dist_right (k l))
 refine ⟨⟨x,mem_closure_iff_seq_limit.mpr ⟨g,fun i => ((k i).emitter (hf i)).1,hx⟩⟩,
     ⟨y,mem_closure_iff_seq_limit.mpr ⟨j,fun i => ((k i).emitter (hf i)).2,hy⟩⟩,
     Grade.limit h hx hy k, ?_, ?_⟩
 · exact (W.closed_emit _).mem_of_tendsto (h.prodMk_nhds hx) (.of_forall p)
 · exact (W.closed_emit _).mem_of_tendsto (hy.prodMk_nhds h) (.of_forall q)
def fstGrade (z:W.Bath (A ⊗ B)):W.Bath A:=
 z.exists_grade.choose
def sndGrade (z:W.Bath (A ⊗ B)):W.Bath B:=
 z.exists_grade.choose_spec.choose
lemma grade (z:W.Bath (A ⊗ B)):
  W.Grade z.val z.fstGrade.val z.sndGrade.val:=
 z.exists_grade.choose_spec.choose_spec.1
lemma fst (z:W.Bath (A ⊗ B)):
  Emit z.val (fun _ a => a.1) z.fstGrade.val:=
 z.exists_grade.choose_spec.choose_spec.2.1
lemma inr (z:W.Bath (A ⊗ B)):
  Emit z.sndGrade.val (fun _ a => (0,a)) z.val:=
 z.exists_grade.choose_spec.choose_spec.2.2
variable (z:W.Bath (A ⊗ B))
lemma emit_inr (v:W.pt C) (f:Label.Map C B):
  Emit v (fun n a => (0,f n a)) z.val ↔ Emit v f z.sndGrade.val:=by
 exact ⟨z.grade.inr f,fun h => h.comp z.inr
  (fun _ _ _ => Prod.ext (zero_add _).symm rfl)⟩
lemma emit_fst (v:W.pt C) (f:Label.Map A C)
  (hf : ∀ n a b,f n (a+b)=f n a+f n b):
  Emit z.val (fun n a => f n a.1) v ↔ Emit z.fstGrade.val f v:=
 ⟨z.grade.fst f,fun h => z.fst.comp h hf⟩
lemma grade_mono {z w:W.Bath (A ⊗ B)} (e:z≤w):
  z.fstGrade≤w.fstGrade∧z.sndGrade≤w.sndGrade:=
 w.grade.mono z.grade e
@[simp] theorem fstGrade_pairUp (x:W.Bath A) (y:W.Bath B):
  (pairUp x y).fstGrade=x:=
 Subtype.ext ((pairUp x y).grade.unique (W.grade_tensor ..)).1
@[simp] theorem sndGrade_pairUp (x:W.Bath A) (y:W.Bath B):
  (pairUp x y).sndGrade=y:=
 Subtype.ext ((pairUp x y).grade.unique (W.grade_tensor ..)).2
end Bath
end Nest
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
namespace Nest
variable {σ:Scale} {W:Nest σ} {A B C:Label σ}
lemma emit_col_iff (x:W.pt A) (f:Label.Map A B) (g:Label.Map A C)
  (y:W.Bath B) (z:W.Bath C):
  Emit x (fun n a => (f n a,g n a)) ((Device.ten _ y.val z.val)) ↔
   Emit x f y.val∧Emit x g z.val:=
 ⟨fun h => ⟨h.comp (y.self.fst _) (fun _ _ _ => rfl),
  h.comp (z.self.snd _) (fun _ _ _ => rfl)⟩,fun h => h.1.col h.2⟩
lemma emit_sum_iff (x y:W.Bath A) (v:W.pt A):
  Emit ((Device.ten _ x.val y.val)) (fun _ a => a.1+a.2) v ↔
   Emits x.val v∧Emits y.val v:=by
 refine ⟨fun h => ?_,fun h => h.1.row h.2⟩
 exact ⟨((x.self.inl _).comp h (fun _ _ _ => add_add_add_comm ..)).congr
   (fun _ a => add_zero a),
  ((y.self.inr _).comp h (fun _ _ _ => add_add_add_comm ..)).congr
   (fun _ a => zero_add a)⟩
namespace Bath
open OrderDual
abbrev sumShear (A:Label σ):=Label.Sleft A.identity
lemma sumShear_add (A:Label σ) (n a b):
  (sumShear A).hom n (a+b)=(sumShear A).hom n a+(sumShear A).hom n b:=
 Prod.ext (add_add_add_comm ..) rfl
lemma sumShear_fix (x y:W.pt A) (h:Emits y x):
  (Device.act _ (sumShear A) (((Device.ten _ x y))))=(Device.ten _ x y):=by
 rw [sumShear,Label.Sleft,Device.act_trans,Device.act_trans,Device.act_braid]
 change (Device.act _ _ (((Device.act _ (Label.S (fun _ x => x)) _))))=_
 rw [h,Device.act_braid]
def tumble (x y:W.Bath A):W.Bath (A ⊗ A):=
 turn (.of_add (sumShear A) (sumShear_add A)) (pairUp x y)
lemma emits_tumble_fst (x y:W.Bath A) (v:W.pt A):
  Emits (tumble x y).fstGrade.val v ↔ Emits x.val v∧Emits y.val v:=by
 rw [Emits, ← (tumble x y).emit_fst v A.identity (fun _ _ _ => rfl),
  tumble,val_turn,Emit.act_src_iff]
 exact emit_sum_iff x y v
lemma emit_tumble_snd (x y:W.Bath A) (v:W.pt C) (f:Label.Map C A):
  Emit v f (tumble x y).sndGrade.val ↔ Emit v f x.val∧Emit v f y.val:=by
 rw [← (tumble x y).emit_inr,tumble,val_turn,val_pairUp]
 let u:Label.Map C (A ⊗ A):=fun n a => (-f n a,f n a)
 have e:(fun n a => (0,f n a):Label.Map C (A ⊗ A)) =
   fun n => (sumShear A).hom n∘u n:=by
  funext n a
  exact Prod.ext (neg_add_cancel _).symm rfl
 rw [e,Emit.act_tgt_iff _ (sumShear_add A)]
 change Emit (B:=A ⊗ A) v (fun n a => ((-f) n a,f n a)) _ ↔ _
 rw [emit_col_iff]
 exact and_congr_left' ⟨fun h => by simpa using h.neg,Emit.neg⟩
lemma le_tumble_fst (x y z:W.Bath A):
  z≤(tumble x y).fstGrade ↔ z≤x∧z≤y:=
 emits_tumble_fst x y z.val
lemma tumble_snd_le (x y z:W.Bath A):
  (tumble x y).sndGrade≤z ↔ x≤z∧y≤z:=
 emit_tumble_snd x y z.val A.identity
instance:Lattice (W.Bath A) where
 inf x y:=(tumble x y).fstGrade
 sup x y:=(tumble x y).sndGrade
 inf_le_left x y:=((le_tumble_fst x y _).mp le_rfl).1
 inf_le_right x y:=((le_tumble_fst x y _).mp le_rfl).2
 le_inf _ _ _ h k:=(le_tumble_fst ..).mpr ⟨h,k⟩
 le_sup_left x y:=((tumble_snd_le x y _).mp le_rfl).1
 le_sup_right x y:=((tumble_snd_le x y _).mp le_rfl).2
 sup_le _ _ _ h k:=(tumble_snd_le ..).mpr ⟨h,k⟩
lemma sort (x y:W.Bath A):
  W.Grade ((Device.act _ (sumShear A) (((Device.ten _ x.val y.val))))) (x⊓y).val (x⊔y).val:=
 (tumble x y).grade
lemma compare (x y:W.Bath A) (h:y≤x) {u v:W.pt A} (e:Emits v u):
  dist u y.val^2+dist v x.val^2≤dist u x.val^2+dist v y.val^2:=by
 have g:W.Grade ((Device.act _ (sumShear A) (((Device.ten _ u v))))) u v:=by
  rw [sumShear_fix _ _ e]
  exact W.grade_tensor ..
 have d:=g.dist_le (sort x y)
 rwa [inf_of_le_right h,sup_of_le_left h,Device.dist_act,W.dist_tensor] at d
lemma norm_test {v:W.pt A} {x:W.Bath A} (hx:0≤x) (e:Emits v x.val):
  dist 0 x^2+dist v x.val^2≤dist 0 v^2:=by
 have h:=compare x 0 hx e
 rw [val_zero,dist_comm x.val 0,norm_val,dist_self,dist_comm v 0] at h
 simpa using h
lemma length_le_of_emits {u v:W.pt A} (e:Emits v u):
  W.length u≤W.length v:=by
 have h:=compare (translate 1 0) 0 ?_ e
 · rw [val_zero,val_translate,val_zero,
    dist_comm v (W.move 1 _),dist_comm u (W.move 1 _),
    dist_move_sq,dist_move_sq,dist_comm u,dist_comm v] at h
   linarith only [h]
 · rw [← emits_iff,val_translate_zero,val_zero]
   exact W.anchor_emit_zero zero_le_one _
instance:Shifted (W.Bath A) where
 mass:=A.rate
 vol x:=W.length x.val
 shift:=translate
 mass_nonneg:=A.rate_nonneg
 vol_mono:=fun _ _ h => length_le_of_emits h
 vol_modular x y:=by rw [(sort x y).length,length_act,length_tensor]
 shift_zero x:=val_inj.mp ((W.tr A).shift_zero _)
 shift_shift s t x:=val_inj.mp ((W.tr A).shift_add s t x.val).symm
 vol_shift t x:=W.length_move t x.val
 shift_mono {s t x y} h k:=by
  rw [← emits_iff,val_translate,val_translate]
  have e:=W.emit_move_left ((W.emit_move s y.val A.identity x.val).mpr k)
   (sub_nonneg.mpr h)
  rwa [move,move, ← Splitter.shift_add,sub_add_cancel] at e
instance:Based (W.Bath A) where
 vol_zero:=W.length_zero A
instance:Loose (W.Bath A) where
 dist_sq_shift t x y:=W.dist_move_sq t x.val y.val
 dist_sq_sort x y z w:=by
  have h:=(sort x y).dist_le (sort z w)
  rw [Device.dist_act,W.dist_tensor] at h
  exact h
@[simp] theorem val_anchor (t):(shift t (0:W.Bath A)).val=W.c t A:=
 val_translate_zero t
@[simp] theorem low_iff (x:W.Bath A) (t):W.Low t x.val ↔ shift t 0≤x:=by
 rw [Therm.Low, ← val_anchor,emits_iff]
@[simp] theorem high_iff (x : W.Bath A) (t) : W.High t x.val ↔ x ≤ shift t 0 := by
 rw [Therm.High, ← val_anchor,emits_iff]
lemma window (x:W.Bath A) (a b):
  W.Bounds a b x.val ↔ shift a 0 ≤ x ∧ x ≤ shift b 0 := x.bounds_iff
lemma emitter_iff (x:W.Bath A):W.Emitter x.val ↔ Bound 0 x:=by
 constructor
 · intro h
   obtain ⟨a,b,hb⟩:=h.capped.exists_bounds
   let r:=max (max (-a) b) 0
   have ha : -r≤a:=neg_le.mp ((le_max_left ..).trans (le_max_left ..))
   have hr:b≤r:=(le_max_right ..).trans (le_max_left ..)
   exact ⟨r,le_max_right .., (x.window ..).mp (hb.mono ha hr)⟩
 · rintro ⟨r,_,h⟩
   exact x.emitter ((x.window ..).mpr h)
instance:Tight (W.Bath A) where
 near x y:=by
  have h (z:W.Bath A):Near 0 z:=
   closure_mono (s:={x:W.Bath A | W.Emitter x.val})
    (fun x => (x.emitter_iff).mp) (dense z)
  exact (h x).symm.trans (h y)
@[simp] theorem length_val (x:W.Bath A):W.length x.val=vol x:=rfl
@[simp] theorem mass_eq:mass (W.Bath A)=A.rate:=rfl
lemma vol_grade (z:W.Bath (A ⊗ B)):
  vol z=vol z.fstGrade+vol z.sndGrade:=
 z.grade.length.symm
@[simp] theorem vol_pairUp (x:W.Bath A) (y:W.Bath B):
  vol (pairUp x y)=vol x+vol y:=W.length_tensor x.val y.val
@[simp] theorem vol_turn {e:A ≅ B} (h:W.Gate e) (x:W.Bath A):
  vol (turn h x)=vol x:=W.length_act e x.val
lemma eq_of_grade {z w:W.Bath (A ⊗ B)} (h:z≤w)
  (hl:w.fstGrade≤z.fstGrade) (hr:w.sndGrade≤z.sndGrade):z=w:=by
 by_contra e
 have hv:=vol_strictMono (lt_of_le_of_ne h e)
 rw [vol_grade z,vol_grade w] at hv
 exact hv.not_ge (add_le_add (vol_mono hl) (vol_mono hr))
@[simp] theorem pairUp_zero:pairUp (0:W.Bath A) (0:W.Bath B)=0:=
 val_inj.mp (W.tensor_zero ..)
@[simp] theorem pairUp_anchor (s):
  pairUp (shift s (0:W.Bath A)) (shift s (0:W.Bath B))=shift s 0:=by
 rw [← val_inj,val_pairUp,val_anchor,val_anchor,val_anchor, ← W.c_tensor]
@[simp] theorem fstGrade_anchor (s):
  (shift s (0:W.Bath (A ⊗ B))).fstGrade=shift s 0:=by
 rw [← pairUp_anchor,fstGrade_pairUp]
@[simp] theorem sndGrade_anchor (s):
  (shift s (0:W.Bath (A ⊗ B))).sndGrade=shift s 0:=by
 rw [← pairUp_anchor,sndGrade_pairUp]
lemma inf_axis {z:W.Bath (A ⊗ B)} {a b} (h:W.Bounds a b z.val):
  z⊓pairUp (shift b 0) (shift a 0)=pairUp z.fstGrade (shift a 0):=by
 symm
 apply eq_of_grade
 · refine le_inf ?_ ((pairUp_le ..).mpr
    ⟨(high_iff ..).mp (z.grade.bounds h).1.high,le_rfl⟩)
   rw [← emits_iff,val_pairUp,val_anchor]
   exact z.fst.col (h.low.emit (fun _ p => p.2))
 · rw [fstGrade_pairUp]
   exact (grade_mono inf_le_left).1
 · rw [sndGrade_pairUp]
   exact (grade_mono inf_le_right).2.trans_eq (sndGrade_pairUp ..)
lemma sup_axis {z:W.Bath (A ⊗ B)} {a b} (h:W.Bounds a b z.val):
  z⊔pairUp (shift b 0) (shift a 0)=pairUp (shift b 0) z.sndGrade:=by
 apply eq_of_grade
 · refine sup_le ?_ ((pairUp_le ..).mpr
    ⟨le_rfl,(low_iff ..).mp (z.grade.bounds h).2.low⟩)
   rw [← emits_iff,val_pairUp,val_anchor]
   exact ((h.high.emit (fun _ x => (x,0))).row z.inr).congr
    (fun n p => Prod.ext (add_zero p.1) (zero_add p.2))
 · rw [fstGrade_pairUp]
   exact (fstGrade_pairUp ..).symm.trans_le (grade_mono le_sup_right).1
 · rw [sndGrade_pairUp]
   exact (grade_mono le_sup_left).2
end Bath
end Nest
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
open Set
namespace Nest
variable {σ:Scale} {W:Nest σ} {A B:Label σ}
namespace Bath
lemma box (x:W.Bath A) (t:ℝ):
  W.Bounds 0 t x.val ↔ x∈Icc 0 (shift t 0):=by
 simp [window]
lemma box_pairUp (x:W.Bath A) (y:W.Bath B) (t:ℝ):
  pairUp x y∈Icc 0 (shift t 0) ↔
   x∈Icc 0 (shift t 0)∧y∈Icc 0 (shift t 0):=by
 rw [mem_Icc, ← pairUp_anchor,pairUp_le, ← pairUp_zero,pairUp_le]
 exact and_and_and_comm
lemma ind_pairUp (x:W.Bath A) (y:W.Bath B):
  IsInd (pairUp x y) ↔ IsInd x∧IsInd y:=by
 have e:dist 0 (pairUp x y)^2=dist 0 x^2+dist 0 y^2:=
  W.norm_tensor ..
 constructor
 · intro h
   obtain ⟨hx,hy⟩:=(box_pairUp ..).mp ⟨h.nonneg,h.le⟩
   rw [h.dist_sq,vol_pairUp] at e
   have hx':=dist_sq_le_vol_unit hx.1 hx.2
   have hy':=dist_sq_le_vol_unit hy.1 hy.2
   exact ⟨⟨hx.1,hx.2,by linarith only [hx',hy',e]⟩,
    ⟨hy.1,hy.2,by linarith only [hx',hy',e]⟩⟩
 · rintro ⟨hx,hy⟩
   have h:=(box_pairUp ..).mpr ⟨⟨hx.nonneg,hx.le⟩,⟨hy.nonneg,hy.le⟩⟩
   exact ⟨h.1,h.2,by rw [e,vol_pairUp,hx.dist_sq,hy.dist_sq]⟩
end Bath
structure Window (W:Nest σ) where
 t:ℝ
 nonneg:0≤t
 set (A:Label σ):Set (W.Bath A)
 closed (A:_):IsClosed (set A)
 sub (A:_):set A⊆Icc 0 (shift t 0)
 cold (A:_):0∈set A
 hot (A:_):shift t 0∈set A
 inf_mem {A:_} {x y}:x∈set A → y∈set A → x⊓y∈set A
 sup_mem {A:_} {x y}:x∈set A → y∈set A → x⊔y∈set A
 pair_mem {A B:_} (x:W.Bath A) (y:W.Bath B):
  x.pairUp y∈set (A ⊗ B) ↔ x∈set A∧y∈set B
 turn_mem {A B:_} {x:W.Bath A} {e:A ≅ B} (h:W.Gate e):x∈set A → x.turn h∈set B
lemma Bath.box_turn {t} {x:W.Bath A} {e:A ≅ B} (h:W.Gate e)
  (hx:x∈Icc 0 (shift t 0)):x.turn h∈Icc 0 (shift t 0):=
 (Bath.box ..).mp (((Bath.box ..).mpr hx).act h)
variable (W)
def all (s:ℝ):Window W where
 t:=max s 0
 nonneg:=le_max_right ..
 set _:=Icc 0 (shift (max s 0) 0)
 closed _:=isClosed_Icc
 sub _:=Subset.rfl
 cold _:=⟨le_rfl,by simpa using shift_mono (le_max_right s 0) le_rfl⟩
 hot _:=⟨by simpa using shift_mono (le_max_right s 0) le_rfl,le_rfl⟩
 inf_mem hx hy:=⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
 sup_mem hx hy:=⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
 pair_mem x y:=Bath.box_pairUp x y _
 turn_mem:=Bath.box_turn
def spark [Conic W]:Window W where
 t:=1
 nonneg:=zero_le_one
 set _:={x | IsInd x}
 sub _:=fun _ hx => ⟨IsInd.nonneg hx,IsInd.le hx⟩
 cold _:=isInd_zero
 hot _:=isInd_top
 inf_mem:=IsInd.inf
 sup_mem:=IsInd.sup
 pair_mem:=Bath.ind_pairUp
 turn_mem {A B x} {e} h hx:=by
  change IsInd x at hx
  have k:=Bath.box_turn h ⟨hx.nonneg,hx.le⟩
  have d:dist 0 (x.turn h)=dist 0 x:=W.norm_act ..
  exact ⟨k.1,k.2,by rw [d,hx.dist_sq,Bath.vol_turn]⟩
 closed A:=by
  have:{x:W.Bath A | IsInd x}=Icc 0 (shift 1 0)∩{x | dist 0 x^2=vol x}:=
   Set.ext fun _ => ⟨fun h => let ⟨a,b,c⟩:=h; ⟨⟨a,b⟩,c⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [this]
  exact isClosed_Icc.inter (isClosed_eq (by fun_prop) continuous_vol)
variable {W}
namespace Window
variable (P:Window W)
lemma grade_mem {z:W.Bath (A ⊗ B)} (h:z∈P.set (A ⊗ B)):
  z.fstGrade∈P.set A∧z.sndGrade∈P.set B:=by
 have hb:=(Bath.box ..).mpr (P.sub _ h)
 have ha:=(P.pair_mem ..).mpr ⟨P.hot A,show shift 0 0∈P.set B by simpa using P.cold B⟩
 have hi:=P.inf_mem h ha
 have hu:=P.sup_mem h ha
 rw [Bath.inf_axis hb,P.pair_mem] at hi
 rw [Bath.sup_axis hb,P.pair_mem] at hu
 exact ⟨hi.1,hu.2⟩
def Pane (X:Lab σ):Type:=P.set X.label
namespace Pane
variable {P} {X Y:Lab σ}
def val (x:P.Pane X):W.Bath X.label:=x.1
instance:Lattice (P.Pane X):=
 letI:Lattice (P.set X.label):=Subtype.lattice (fun _ _ => P.sup_mem) (fun _ _ => P.inf_mem)
 inferInstanceAs (Lattice (OrderDual (P.set X.label)))
instance:MetricSpace (P.Pane X):=by unfold Pane; infer_instance
instance:CompleteSpace (P.Pane X):=(P.closed _).completeSpace_coe
@[simp] theorem val_le {x y:P.Pane X}:x.val≤y.val ↔ y≤x := .rfl
@[simp] theorem val_inf (x y:P.Pane X):(x⊓y).val=x.val⊔y.val:=rfl
@[simp] theorem val_sup (x y:P.Pane X):(x⊔y).val=x.val⊓y.val:=rfl
lemma isometry:Isometry (val:P.Pane X → W.Bath X.label):=fun _ _ => rfl
lemma continuous_val:Continuous (val:P.Pane X → W.Bath X.label):=
 isometry.continuous
instance:TopologicalLattice (P.Pane X) where
 continuous_inf:=isometry.isEmbedding.continuous_iff.mpr <|
  (continuous_val.comp continuous_fst).sup (continuous_val.comp continuous_snd)
 continuous_sup:=isometry.isEmbedding.continuous_iff.mpr <|
  (continuous_val.comp continuous_fst).inf (continuous_val.comp continuous_snd)
lemma low (x:P.Pane X):0≤x.val:=(P.sub _ x.2).1
theorem high (x : P.Pane X) : x.val ≤ shift P.t 0 := (P.sub _ x.2).2
instance:BoundedOrder (P.Pane X) where
 top:=⟨0,P.cold _⟩
 bot:=⟨_,P.hot _⟩
 le_top:=low
 bot_le:=high
@[simp] theorem val_top:(⊤:P.Pane X).val=0:=rfl
@[simp] theorem val_bot:(⊥:P.Pane X).val=shift P.t 0:=rfl
def weight (x:P.Pane X):ℝ:=P.t*X.label.rate-vol x.val
lemma continuous_weight:Continuous (weight:P.Pane X → ℝ):=
 continuous_const.sub (continuous_vol.comp continuous_val)
@[simp] theorem weight_bot:weight (⊥:P.Pane X)=0:=by simp [weight]
@[simp] theorem weight_top:weight (⊤:P.Pane X)=P.t*X.label.rate:=by simp [weight]
lemma strict:StrictMono (weight:P.Pane X → ℝ):=fun x y h =>
 sub_lt_sub_left (vol_strictMono (show y.val<x.val from h)) _
lemma dist_sq_le {x y:P.Pane X} (h:x≤y):
  dist x y^2≤(P.t+1)*(weight y-weight x):=by
 rw [dist_comm, ← isometry.dist_eq,weight,weight,sub_sub_sub_cancel_left]
 refine dist_sq_le_vol h (x.high.trans (shift_mono (by simp) y.low))
lemma close {ε:ℝ} (hε:0<ε):
  ∃ δ>0, ∀ x y:P.Pane X,x≤y → weight y-weight x<δ → dist x y<ε:=by
 have h:0<P.t+1:=by have:=P.nonneg; positivity
 exact ⟨ε^2/(P.t+1),by positivity,fun _ _ hxy hw =>
  (sq_lt_sq₀ dist_nonneg hε.le).mp ((dist_sq_le hxy).trans_lt ((lt_div_iff₀' h).mp hw))⟩
abbrev state (x:P.Pane X):=x.val.val
lemma bounds (x:P.Pane X):W.Bounds 0 P.t x.state:=
 (Bath.box ..).mpr ⟨x.low,x.high⟩
lemma emitter (x:P.Pane X):W.Emitter x.state:=x.val.emitter x.bounds
lemma lower (x:P.Pane X):W.Lower x.state:=x.emitter.lower
lemma upper (x:P.Pane X):W.Upper x.state:=x.emitter.upper
def pair (x:P.Pane X) (y:P.Pane Y):P.Pane (X.prod Y):=
 ⟨x.val.pairUp y.val,(P.pair_mem ..).mpr ⟨x.2,y.2⟩⟩
def proj (z:P.Pane (X.prod Y)):P.Pane X:=
 ⟨Bath.fstGrade z.val,(P.grade_mem z.2).1⟩
def ker (z:P.Pane (X.prod Y)):P.Pane Y:=
 ⟨Bath.sndGrade z.val,(P.grade_mem z.2).2⟩
def shear {u:X ⟶ Y} {f:Lab.Map X Y} (hf:Lab.Rep u f)
  (z:P.Pane (Y.prod X)):P.Pane (Y.prod X):=
 ⟨_,P.turn_mem (.shearLeft hf.almostAdd) z.2⟩
end Pane
end Window
namespace Bath
variable {X Y:Lab σ} {u:X ⟶ Y} {f:Lab.Map X Y}
def swirl (hf:Lab.Rep u f) (x:W.Bath X.label) (y:W.Bath Y.label):
  W.Bath (Y.label ⊗ X.label):=
 (y.pairUp x).turn (.shearLeft hf.almostAdd)
@[simp] theorem vol_swirl (hf:Lab.Rep u f) (x:W.Bath X.label) (y:W.Bath Y.label):
  vol (swirl hf x y)=vol y+vol x:=by simp [swirl]
variable (hf:Lab.Rep u f) {x:W.Bath X.label} {y:W.Bath Y.label}
lemma swirl_test (hx:W.Capped x.val) (hy:W.Capped y.val)
  {p:W.pt X.label} (hp:W.Lower p):
  Emits p (swirl hf x y).sndGrade.val ↔ Emit p f y.val∧Emits p x.val:=by
 let g:Label.Map X.label (Y.label ⊗ X.label):=fun n a => (-f n a,a)
 have e:(fun _ a => (0,a):Label.Map X.label (Y.label ⊗ X.label)) =
   fun n => (Label.Sleft (show Label.Map X.label Y.label from f)).hom n∘g n:=by
  funext n a
  exact Prod.ext (neg_add_cancel _).symm rfl
 rw [Emits, ← emit_inr,swirl,val_turn,val_pairUp]
 change Emit (B:=Y.label ⊗ X.label) p (fun _ a => (0,a)) _ ↔ _
 rw [e,Therm.Gate.shearLeft hf.almostAdd hp (hy.tensor hx) g]
 refine (emit_col_iff p (-f) X.label.identity y x).trans ?_
 exact and_congr_left' ⟨fun h => by simpa using h.neg,Emit.neg⟩
end Bath
end Nest
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory CategoryTheory MonoidalCategory
open SharedCat
namespace Nest.Window
open Pane
variable {σ:Scale} {W:Nest σ} (P:Window W) {X Y:Lab σ}
def pred:Pred P.Pane where
 carry x u y:=Carries x.state u y.state
 carry_id {_ x y}:=Carries.id_iff x.lower y.upper
 comp {_ _ _ x y z} _ _ h k:=h.comp k x.lower y.lower z.upper
 zero _ _:=Carries.zero ..
 add:=Carries.add
 neg:=Carries.neg
lemma carry {x:P.Pane X} {y:P.Pane Y} {u:X ⟶ Y} {f}
  (hf:Lab.Rep u f):
  P.pred.carry x u y ↔ Emit x.state f y.state:=
 Carries.iff_emit x.lower y.upper hf
lemma split (x:P.Pane X) (y:P.Pane Y):
  P.pred.Split (X.frame Y) x y (pair x y):=
 ⟨(P.carry .fst).mpr (x.val.self.fst _),(P.carry .snd).mpr (y.val.self.snd _),
  (P.carry .inl).mpr (x.val.self.inl _),(P.carry .inr).mpr (y.val.self.inr _)⟩
lemma sums:P.pred.Sums:=fun _ _ x y => ⟨_,_,_,P.split x y⟩
lemma grade (z:P.Pane (X.prod Y)):
  P.pred.Grade (X.frame Y) z z.proj z.ker where
 push:=by
  intro _ g t
  constructor
  · exact P.pred.comp ((P.carry .fst).mpr (Bath.fst z.val))
  · obtain ⟨f,hf⟩:=Lab.exists_rep g
    rw [P.carry hf,P.carry (Lab.Rep.fst.comp hf)]
    exact (Bath.grade z.val).fst f
 pull:=by
  intro _ g t
  obtain ⟨f,hf⟩:=Lab.exists_rep g
  rw [P.carry hf,P.carry (hf.comp Lab.Rep.inr)]
  exact (Bath.emit_inr z.val _ f).symm
lemma trans {u:X ⟶ Y} {f} (hf:Lab.Rep u f) (z:P.Pane (Y.prod X)):
  P.pred.Trans z ((Y.frame X).swap.shearIso u) (z.shear hf):=by
 obtain ⟨h,k⟩:=z.emitter.carried_shearLeft hf
 exact ⟨h,k⟩
lemma sorts {u:X ⟶ Y} {f} (hf:Lab.Rep u f) (x:P.Pane X) (y:P.Pane Y):
  P.pred.Sorts x u y ((pair y x).shear hf).ker ((pair y x).shear hf).proj:=
 Pred.sorts_of_grade (P.split y x) (P.trans hf _) (P.grade _)
lemma ranked:P.pred.Ranked weight where
 bot u y:=by
  obtain ⟨f,hf⟩:=Lab.exists_rep u
  rw [P.carry hf,state,val_bot,Bath.val_anchor]
  exact y.bounds.high.emit f
 top x u:=by
  obtain ⟨f,hf⟩:=Lab.exists_rep u
  rw [P.carry hf,state,state,val_top,Bath.val_zero, ← W.c_zero]
  exact x.bounds.low.emit f
 strictMono h:=Pane.strict h
 len_bot _:=weight_bot
 sorts x u y:=by
  obtain ⟨f,hf⟩:=Lab.exists_rep u
  refine ⟨_,_,P.sorts hf x y, ?_⟩
  have e:vol y.val+vol x.val =
    vol ((pair y x).shear hf).proj.val+vol ((pair y x).shear hf).ker.val:=
   (Bath.vol_swirl hf x.val y.val).symm.trans (Bath.vol_grade _)
  unfold weight
  linarith only [e]
lemma exists_model:Nonempty (Pred.Model.{0} P.pred weight):=
 have:Nonempty (Lab σ):=⟨⟨𝟙_ _⟩⟩
 P.ranked.realize P.sums
def model:Pred.Model.{0} P.pred weight:=P.exists_model.some
instance:Length.Complete P.model.C:=
 P.model.complete (fun _ => continuous_weight) (fun _ => close)
def cab:Cabinet (Lab σ) where
 C:=P.model.C
 inc:=P.model.F
def read:P.cab.Cut X ≃o P.Pane X:=
 P.model.chart.sub.symm
def mark (x:P.cab.Cut X):W.Bath X.label:=
 (P.read x).val
lemma mem (x:P.cab.Cut X):P.mark x∈P.set X.label:=(P.read x).2
lemma bounds (x:P.cab.Cut X):W.Bounds 0 P.t (P.mark x).val:=
 (P.read x).bounds
def write {x:W.Bath X.label} (hx:x∈P.set X.label):P.cab.Cut X:=
 P.read.symm ⟨x,hx⟩
@[simp] theorem mark_write {x:W.Bath X.label} (hx:x∈P.set X.label):
  P.mark (P.write hx)=x:=by
   exact congrArg (fun t:P.Pane X => t.val) (P.read.apply_symm_apply ⟨x,hx⟩)
@[simp] theorem mark_le {x y:P.cab.Cut X}:P.mark x≤P.mark y ↔ y≤x:=by
 simp [mark]
@[simp] theorem mark_inj {x y:P.cab.Cut X}:P.mark x=P.mark y ↔ x=y:=by
 rw [le_antisymm_iff,mark_le,mark_le,and_comm, ← le_antisymm_iff]
@[simp] theorem mark_bot (X):P.mark (⊥:P.cab.Cut X)=shift P.t 0:=by simp [mark]
@[simp] theorem mark_top (X):P.mark (⊤:P.cab.Cut X)=0:=by simp [mark]
@[simp] theorem mark_inf (x y:P.cab.Cut X):P.mark (x⊓y)=P.mark x⊔P.mark y:=by
 simp [mark]
@[simp] theorem mark_sup (x y:P.cab.Cut X):P.mark (x⊔y)=P.mark x⊓P.mark y:=by
 simp [mark]
lemma sub_read (x:P.cab.Cut X):P.model.chart.sub (P.read x)=x:=
 P.read.symm_apply_apply x
lemma size_eq (x:P.cab.Cut X):
  size x=P.t*X.label.rate-vol (P.mark x):=
 (congrArg (fun z:P.cab.Cut X => size z) (P.sub_read x)).symm.trans (P.model.size_sub _)
lemma len_eq (X):len (P.cab.inc.obj X)=P.t*X.label.rate:=by
 simpa using P.size_eq (⊤:P.cab.Cut X)
variable {u:X ⟶ Y} {f:Lab.Map X Y}
lemma le_pull (hf:Lab.Rep u f) (x:P.cab.Cut X) (y:P.cab.Cut Y):
  x≤P.cab.pull u y ↔ Emit (P.mark x).val f (P.mark y).val:=by
 refine Iff.trans ?_ (P.carry (x:=P.read x) (y:=P.read y) hf)
 rw [P.model.chart.carry_iff_le_pull,sub_read,sub_read]
 rfl
lemma vol_mark_dual (x:OrderDual (P.cab.Cut X)):
  vol (P.mark x.ofDual)=size x:=by
 obtain ⟨x,rfl⟩:=OrderDual.toDual.surjective x
 simp [size_toDual,len_eq,size_eq]
lemma mark_sub (x:P.Pane X):P.mark (P.model.chart.sub x)=x.val:=
 congrArg val (P.read.apply_symm_apply x)
lemma sort (hf:Lab.Rep u f) (x:P.cab.Cut X) (y:P.cab.Cut Y):
  P.mark (x⊓P.cab.pull u y)=(Bath.swirl hf (P.mark x) (P.mark y)).sndGrade ∧
  P.mark (P.cab.push u x⊔y)=(Bath.swirl hf (P.mark x) (P.mark y)).fstGrade:=by
 have h:=P.model.chart.sorts_iff.mp (P.sorts hf (P.read x) (P.read y))
 rw [sub_read,sub_read] at h
 exact ⟨(congrArg P.mark h.1.symm).trans (P.mark_sub _),
  (congrArg P.mark h.2.symm).trans (P.mark_sub _)⟩
lemma pull_test (hf:Lab.Rep u f) (p:W.pt X.label) (hp:Emits p 0)
  (y:P.cab.Cut Y):
  Emits p (P.mark (P.cab.pull u y)).val ↔ Emit p f (P.mark y).val:=by
 have h:=(P.sort hf ⊤ y).1
 have hl:W.Lower p:=⟨0,by simpa [Therm.Low] using hp⟩
 rw [inf_of_le_right le_top] at h
 rw [h,Bath.swirl_test hf (P.bounds ⊤).capped (P.bounds y).capped hl,mark_top,
  Bath.val_zero,and_iff_left hp]
lemma scalar (u:X ⟶ Y) {d} (hd:0≤d) (y:P.cab.Cut Y)
  (hy : P.mark y ≤ shift d 0) :
  P.mark (P.cab.pull u y) ≤ shift d 0 := by
 obtain ⟨f,hf⟩:=Lab.exists_rep u
 rw [← Bath.high_iff] at hy ⊢
 exact (P.pull_test hf _ (W.anchor_emit_zero hd _) y).mpr (hy.emit f)
lemma dist_mark (x y:P.cab.Cut X):
  dist (P.mark x) (P.mark y)^2≤(P.t+1)*dist x y:=by
 rw [LengthLattice.dist_eq x y,size_eq,size_eq,
  ← (Tight.near _ _).dist_sup_inf, ← mark_inf, ← mark_sup]
 exact Pane.dist_sq_le (P.read.monotone (inf_le_left.trans le_sup_left))
lemma continuous_mark (X):Continuous (P.mark (X:=X)):=by
 rw [Metric.continuous_iff]
 intro x ε hε
 have h:0<P.t+1:=by have:=P.nonneg; positivity
 exact ⟨ε^2/(P.t+1),by positivity,fun _ he =>
  (sq_lt_sq₀ dist_nonneg hε.le).mp ((P.dist_mark ..).trans_lt ((lt_div_iff₀' h).mp he))⟩
end Nest.Window
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory CategoryTheory MonoidalCategory
open H.Restrict SharedCat
variable {P:Places} {G:Rig} {σ:Scale}
 {B:Anchored P G σ}
abbrev Assignment.send (F:Assignment G σ) {X:Raw G} {A:Label σ}
  (x y:F.point X A):Prop:=
 F.emits x (fun _ a => a) y
structure Portal (Q:Bouquet B) (j:Option P) (A:Label σ) (X:Type)
  [Lattice X] [Shifted X] [MetricSpace X] [Zero X] where
 view:X → B.st j A
 view_mem (x):view x∈Q.set j A
 view_dist (x y):dist (view x) (view y)=dist x y
 view_zero:view 0=0
 view_shift (t x):view (shift t x)=(B.spin j A).shift t (view x)
 view_send (x y):B.send (view x) (view y) ↔ y≤x
 onto {x}:x∈Q.set j A → B.send x x →
  ∀ {s t},B.send x (B.c j s A) → B.send (B.c j t A) x → ∃ y,view y=x
 norm_test {x}:x∈Q.set j A →
  ∀ {y}, 0 ≤ y → ∀ {t}, y ≤ shift t 0 → B.send x (view y) →
  dist 0 y^2+dist x (view y)^2≤dist 0 x^2
variable {L:Type*} [Category* L] [Preadditive L]
structure Realm (Q:Bouquet B) (F:L ⥤ Lab σ) where
 atlas:Atlas.{0} L P.weight
 body (X:L):Body (atlas.Emit X) P.weight
 link:atlas.Link body
 gen (X:L):Portal Q none (F.obj X).label (body X).C
 loc (v:P) (X:L):Portal Q (some v) (F.obj X).label ((body X).L v)
 tight (v:P) (X:L):Tight ((body X).L v)
 loc_R (v:P) (X:L) (x):
  (loc v X).view ((body X).R v x)=B.R v ((gen X).view x)
 height (X:L) (x):
  B.h ((gen X).view x)=(body X).h x
 mini (X:L) (s:Finset P) {x y}:
  Bound 0 x → Bound 0 y →
   (gen X).view ((body X).mini s x y) =
    prox (expense P.weight (B.solar _) B.h s
     (fun v => B.R v ((gen X).view y)) ((gen X).view x))
 pull {X Y:L} {u:X ⟶ Y} {f}:Lab.Rep (F.map u) f →
  ∀ {x},x∈Q.set none (F.obj X).label → B.send x 0 →
  ∀ y:atlas.Emit Y,
   (B.send x ((gen X).view ((body X).χ (atlas.carry u y))) ↔
    B.emits x f ((gen Y).view ((body Y).χ y)))
 local_pull (v:P) {D} (h:0≤D) {X Y:L} {u:X ⟶ Y} {f}:Lab.Rep (F.map u) f →
  ∀ {x},x∈Q.set (some v) (F.obj X).label → B.send x 0 →
  ∀ y:atlas.LocalEmit v D Y,
   (B.send x ((loc v X).view (link.loc v h (atlas.travel v D u y))) ↔
    B.emits x f ((loc v Y).view (link.loc v h y)))
namespace Portal
@[simp] theorem rewrite2203L90p1:BsdAux.TypeOf (@view_zero) := @view_zero
@[simp] theorem rewrite2203L90p2:BsdAux.TypeOf (@view_dist) := @view_dist
@[simp] theorem rewrite2203L90p3:BsdAux.TypeOf (@view_send) := @view_send
variable {j:Option P} {Q:Bouquet B} {A:Label σ} {X:Type}
  [Lattice X] [Shifted X] [MetricSpace X] [Zero X] (V:Portal Q j A X)
lemma isometry:Isometry V.view:=
 Isometry.of_dist_eq V.view_dist
@[simp] theorem view_inj {x y}:V.view x=V.view y ↔ x=y:=
 V.isometry.injective.eq_iff
@[simp] theorem norm_view (x):dist 0 (V.view x)=dist 0 x:=by
 simpa using V.view_dist 0 x
lemma view_const (t):V.view (shift t 0)=B.c j t A:=by
 rw [view_shift,view_zero,B.spin_zero]
@[simp] theorem send_zero (x):B.send (V.view x) 0 ↔ 0≤x:=by
 rw [← V.view_zero,view_send]
@[simp] theorem send_c (x t):B.send (V.view x) (B.c j t A) ↔ shift t 0≤x:=by
 rw [← V.view_const,view_send]
@[simp] theorem c_send (x t) : B.send (B.c j t A) (V.view x) ↔ x ≤ shift t 0 := by
 rw [← V.view_const,view_send]
include V in
lemma mass_eq [Loose X]:mass X=A.rate:=by
 have h:=dist_sq_shift 1 (0:X) 0
 rw [← V.view_dist,V.view_const,V.view_zero,dist_comm,B.dist_c_sq] at h
 simpa using h.symm
@[simp] theorem coord_view [Loose X] [Based X] (x):
  B.coord j (V.view x)=vol x:=by
 have h:=dist_sq_shift 1 0 x
 rw [← V.view_dist,V.view_const,dist_comm,B.dist_c_sq,V.mass_eq,norm_view,
  vol_zero] at h
 linarith only [h]
lemma view_mix [CAT0 X] (t x y):
  V.view (mix t x y)=mix t (V.view x) (V.view y):=
 map_mix_of_dist _ 1 (by simp) ..
lemma view_scale [CAT0 X] [IsCone X] (W:Portal Q none A X) (t x):
  W.view (scale t x)=scale t (W.view x):=
 map_scale_of_mix _ W.view_zero W.view_mix ..
end Portal
namespace Realm
variable {Q:Bouquet B} {F:L ⥤ Lab σ} (r:Realm Q F)
@[simp] theorem rewrite2203L145p1:BsdAux.TypeOf (@loc_R) := @loc_R
@[simp] theorem rewrite2203L145p2:BsdAux.TypeOf (@height) := @height
def precomp {L':Type*} [Category* L'] [Preadditive L']
  (K:L' ⥤ L) [K.Additive]:Realm Q (K ⋙ F) where
 atlas:=r.atlas.precomp K
 body X:=r.body (K.obj X)
 link:=r.link.precomp K
 gen X:=r.gen (K.obj X)
 loc v X:=r.loc v (K.obj X)
 tight v X:=r.tight v (K.obj X)
 loc_R v X:=r.loc_R v (K.obj X)
 height X:=r.height (K.obj X)
 mini X:=r.mini (K.obj X)
 pull {_ _ u}:=r.pull (u:=K.map u)
 local_pull v _ h {_ _ u}:=r.local_pull v h (u:=K.map u)
open OrderDual
variable {X Y:L}
def flag (x:r.atlas.gen.Cut X):B.st none (F.obj X).label:=
 (r.gen X).view ((r.body X).χ (toDual x))
lemma flag_mem (x:r.atlas.gen.Cut X):r.flag x∈Q.set none (F.obj X).label:=
 (r.gen X).view_mem _
@[simp] theorem send_flag (x y:r.atlas.gen.Cut X):
  B.send (r.flag x) (r.flag y) ↔ x≤y:=by
 rw [flag,flag,Portal.view_send,Body.χ_le]
 rfl
@[simp] theorem flag_inj {x y:r.atlas.gen.Cut X}:r.flag x=r.flag y ↔ x=y:=
 ⟨fun h => le_antisymm ((r.send_flag ..).mp (by rw [h,send_flag]))
  ((r.send_flag ..).mp (by rw [h,send_flag])),congrArg r.flag⟩
lemma flag_norm_sq (x:r.atlas.gen.Cut X):
  dist 0 (r.flag x)^2=B.coord none (r.flag x):=by
 rw [flag,Portal.norm_view,Portal.coord_view]
 exact ((r.body X).χ_ind _).dist_sq
lemma coord_flag (x:r.atlas.gen.Cut X):
  B.coord none (r.flag x)=len (r.atlas.gen.inc.obj X)-size x:=by
 simp [flag,size_toDual]
lemma ht (x:r.atlas.gen.Cut X):
  r.atlas.ht x=Cost.enn (B.h (r.flag x)):=by
 rw [flag,height]
 exact r.link.ht (toDual x)
lemma exists_flag {x} (hx:x∈Q.set none (F.obj X).label)
  (self:B.send x x) (low:B.send x 0)
  (high:B.send (B.c none 1 (F.obj X).label) x)
  (norm:dist 0 x^2=B.coord none x) : ∃ y:r.atlas.gen.Cut X,r.flag y=x:=by
 obtain ⟨z,rfl⟩:=(r.gen X).onto hx self (s:=0) (by simpa using low) high
 rw [Portal.norm_view,Portal.coord_view] at norm
 rw [Portal.send_zero] at low
 rw [Portal.c_send] at high
 obtain ⟨y,rfl⟩:=(r.body X).χ_onto ⟨low,high,norm⟩
 exact ⟨y.ofDual,rfl⟩
@[simp] theorem flag_bot (X):
  r.flag (⊥:r.atlas.gen.Cut X)=B.c none 1 (F.obj X).label:=by
 rw [flag, ← (r.gen X).view_const]
 apply congrArg
 apply le_antisymm (((r.body X).χ_ind _).le)
 obtain ⟨y,hy⟩:=(r.body X).χ_onto isInd_top
 rw [← hy,Body.χ_le]
 exact le_top
@[simp] theorem flag_top (X):r.flag (⊤:r.atlas.gen.Cut X)=0:=by
 rw [flag, ← (r.gen X).view_zero]
 apply congrArg
 apply le_antisymm _ (((r.body X).χ_ind _).nonneg)
 obtain ⟨y,hy⟩:=(r.body X).χ_onto isInd_zero
 rw [← hy,Body.χ_le]
 exact bot_le
variable (v:P) {D:ℝ} (h:0≤D)
include h
def patch (x:(r.atlas.loc v D).Cut X):(r.body X).L v:=
 r.link.loc v h (toDual x)
lemma patch_low (x:(r.atlas.loc v D).Cut X):0≤r.patch v h x:=
 (r.link.loc_mem v h _).1
lemma patch_high (x:(r.atlas.loc v D).Cut X):
  r.patch v h x ≤ shift D 0 :=
 (r.link.loc_mem v h _).2
theorem exists_patch {x : (r.body X).L v} (hx : 0 ≤ x) (hx' : x ≤ shift D 0) :
  ∃ y,r.patch v h y=x:=by
 obtain ⟨y,hy⟩:=r.link.onto v h ⟨hx,hx'⟩
 exact ⟨y.ofDual,hy⟩
@[simp] theorem patch_le (x y:(r.atlas.loc v D).Cut X):
  r.patch v h x≤r.patch v h y ↔ y≤x:=r.link.loc_le v h
@[simp] theorem patch_inj {x y:(r.atlas.loc v D).Cut X}:
  r.patch v h x=r.patch v h y ↔ x=y:=by
 rw [le_antisymm_iff,patch_le,patch_le,and_comm, ← le_antisymm_iff]
@[simp] theorem patch_inf (x y:(r.atlas.loc v D).Cut X):
  r.patch v h (x⊓y)=r.patch v h x⊔r.patch v h y:=by
 refine le_antisymm ?_ (sup_le ((r.patch_le ..).mpr inf_le_left)
  ((r.patch_le ..).mpr inf_le_right))
 obtain ⟨z,e⟩:=r.exists_patch v h ((r.patch_low v h x).trans le_sup_left)
  (sup_le (r.patch_high ..) (r.patch_high v h y))
 rw [← e,patch_le,le_inf_iff, ← r.patch_le v h, ← r.patch_le v h,e]
 exact ⟨le_sup_left,le_sup_right⟩
@[simp] theorem patch_sup (x y:(r.atlas.loc v D).Cut X):
  r.patch v h (x⊔y)=r.patch v h x⊓r.patch v h y:=by
 refine le_antisymm (le_inf ((r.patch_le ..).mpr le_sup_left)
  ((r.patch_le ..).mpr le_sup_right)) ?_
 obtain ⟨z,e⟩:=r.exists_patch v h (le_inf (r.patch_low v h x) (r.patch_low v h y))
  (inf_le_left.trans (r.patch_high ..))
 rw [← e,patch_le,sup_le_iff, ← r.patch_le v h, ← r.patch_le v h,e]
 exact ⟨inf_le_left,inf_le_right⟩
@[simp] theorem patch_bot (X):r.patch v h (⊥:(r.atlas.loc v D).Cut X)=shift D 0:=by
 refine le_antisymm (r.patch_high ..) ?_
 have lo : (0 : (r.body X).L v) ≤ shift D 0 := by simpa using shift_mono h le_rfl
 obtain ⟨x,hx⟩:=r.exists_patch v h lo le_rfl
 rw [← hx,patch_le]
 exact bot_le
@[simp] theorem patch_top (X):r.patch v h (⊤:(r.atlas.loc v D).Cut X)=0:=by
 refine le_antisymm ?_ (r.patch_low ..)
 have lo : (0 : (r.body X).L v) ≤ shift D 0 := by simpa using shift_mono h le_rfl
 obtain ⟨x,hx⟩:=r.exists_patch v h le_rfl lo
 rw [← hx,patch_le]
 exact le_top
lemma vol_patch (x:(r.atlas.loc v D).Cut X):
  vol (r.patch v h x)=len ((r.atlas.loc v D).inc.obj X)-size x:=by
 simp [patch,r.link.vol_loc,size_toDual]
def stamp (x:(r.atlas.loc v D).Cut X):B.st (some v) (F.obj X).label:=
 (r.loc v X).view (r.patch v h x)
lemma stamp_mem (x:(r.atlas.loc v D).Cut X):
  r.stamp v h x∈Q.set (some v) (F.obj X).label:=
 (r.loc v X).view_mem _
@[simp] theorem stamp_bot (X):
  r.stamp v h (⊥:(r.atlas.loc v D).Cut X)=B.c (some v) D (F.obj X).label:=by
 rw [stamp,patch_bot,Portal.view_const]
@[simp] theorem stamp_top (X):r.stamp v h (⊤:(r.atlas.loc v D).Cut X)=0:=by
 simp [stamp]
@[simp] theorem send_stamp (x y:(r.atlas.loc v D).Cut X):
  B.send (r.stamp v h x) (r.stamp v h y) ↔ x≤y:=by
 simp [stamp]
@[simp] theorem stamp_inj {x y:(r.atlas.loc v D).Cut X}:
  r.stamp v h x=r.stamp v h y ↔ x=y:=by
 rw [stamp,stamp,Portal.view_inj,patch_inj]
lemma stamp_low (x:(r.atlas.loc v D).Cut X):B.send (r.stamp v h x) 0:=by
 rw [stamp,Portal.send_zero]
 exact r.patch_low ..
lemma stamp_high (x:(r.atlas.loc v D).Cut X):
  B.send (B.c (some v) D (F.obj X).label) (r.stamp v h x):=by
 rw [stamp,Portal.c_send]
 exact r.patch_high ..
lemma coord_stamp (x:(r.atlas.loc v D).Cut X):
  B.coord (some v) (r.stamp v h x)=len ((r.atlas.loc v D).inc.obj X)-size x:=by
 rw [stamp,Portal.coord_view,vol_patch]
lemma loc_len (X):
  len ((r.atlas.loc v D).inc.obj X)=D*(F.obj X).label.rate:=by
 simpa using (r.coord_stamp v h (⊥:(r.atlas.loc v D).Cut X)).symm
lemma pull_stamp {u:X ⟶ Y} {f} (hf:Lab.Rep (F.map u) f)
  {x} (hx:x∈Q.set (some v) (F.obj X).label) (low:B.send x 0)
  (y:(r.atlas.loc v D).Cut Y):
  B.send x (r.stamp v h ((r.atlas.loc v D).pull u y)) ↔ B.emits x f (r.stamp v h y):=
 r.local_pull v h hf hx low (toDual y)
lemma emits_stamp {u:X ⟶ Y} {f} (hf:Lab.Rep (F.map u) f)
  (x:(r.atlas.loc v D).Cut X) (y:(r.atlas.loc v D).Cut Y):
  B.emits (r.stamp v h x) f (r.stamp v h y) ↔ x≤(r.atlas.loc v D).pull u y:=by
 rw [← r.pull_stamp v h hf (r.stamp_mem ..) (r.stamp_low ..),send_stamp]
lemma stamp_red (x:r.atlas.gen.Cut X):
  r.stamp v h (r.atlas.red v D x)=B.R v (scale D (r.flag x)):=by
 have e:r.patch v h (r.atlas.red v D x)=(r.body X).red v D (toDual x):=
  r.link.loc_reduce v h (toDual x)
 rw [stamp,e,Body.red,loc_R,Portal.view_scale]
 rfl
lemma norm_test {x} (hx:x∈Q.set (some v) (F.obj X).label)
  (y:(r.atlas.loc v D).Cut X) (e:B.send x (r.stamp v h y)):
  dist 0 (r.stamp v h y)^2+dist x (r.stamp v h y)^2≤dist 0 x^2:=by
 rw [stamp,Portal.norm_view]
 exact (r.loc v X).norm_test hx (r.patch_low ..) (r.patch_high ..) e
end Realm
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
namespace Bouquet
variable {P:Places} {G:Rig} {σ:Scale} {B:Anchored P G σ}
 (Q:Bouquet B) (j:Option P) {A C:Label σ}
def device:Device.{0,0,0} (Label σ) where
 pt A:=Q.set j A
 act e x:=⟨B.act e x.1,Q.act e x.2⟩
 ten x y:=⟨B.ten x.1 y.1,Q.ten x.2 y.2⟩
 act_refl x:=Subtype.ext (B.act_refl x.1)
 act_trans e f x:=Subtype.ext (B.act_trans e f x.1)
 dist_act e x y:=B.dist_act e x.1 y.1
 dist_ten_left x y y':=B.dist_ten_left x.1 y.1 y'.1
 dist_ten_right x x' y:=B.dist_ten_right x.1 x'.1 y.1
 act_tensor e f x y:=Subtype.ext (B.act_tensor e f x.1 y.1)
 act_assoc x y z:=Subtype.ext (B.act_assoc x.1 y.1 z.1)
 act_braid x y:=Subtype.ext (B.act_braid x.1 y.1)
local instance:MixClosed (Q.set j A):=
 ⟨by intros; apply Q.mix; assumption; assumption⟩
lemma distTen (x x':(Q.device j).pt A) (y y':(Q.device j).pt C):
  dist ((Device.ten _ x y)) ((Device.ten _ x' y'))^2=dist x x'^2+dist y y'^2:=
 B.dist_ten_of_centered (Q.centered x.2) (Q.centered x'.2) y.1 y'.1
def nest:Nest σ where
 toDevice:=Q.device j
 c t A:=⟨B.c j t A,Q.anchor ..⟩
 coil:=(B.coil j).induce (fun _ x => x.1) 1 one_pos
  (fun x y => (one_mul (dist x y)).symm) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
 c_eq {A} h s t:=Subtype.ext (dist_eq_zero.mp (by simp [B.dist_c,h]))
 ten_injective {A C x x' y y'} h:=by
  have d:=Q.distTen j x x' y y'
  rw [h,dist_self] at d
  constructor <;> apply dist_eq_zero.mp <;>
   nlinarith only [d,sq_nonneg (dist x x'),sq_nonneg (dist y y')]
 cat A:=inferInstanceAs (CAT0 (Q.set j A))
 complete A:=(Q.closed j A).completeSpace_coe
 zero A:=⟨⟨0,Q.zero ..⟩⟩
 tr A:=(B.spin j A).restrict (Q.set j A) (fun t _ h => Q.spin h t)
 tr_origin A t:=Subtype.ext (B.spin_zero ..)
 speed_sq A:=B.speed_sq ..
 dist_tensor:=Q.distTen j
 tensor_mix {A C} x x' y y' s:=by
  apply Subtype.ext
  change B.ten (CAT.mix (X:=Q.set j A) s x x').val (CAT.mix (X:=Q.set j C) s y y').val =
   (CAT.mix (X:=Q.set j (A ⊗ C)) s _ _).val
  erw [coe_mix,coe_mix,coe_mix]
  exact B.ten_mix ..
 swap {A C z} h:=by
  obtain ⟨x,hx,y,hy,eq⟩:=Q.swap z.2 (congrArg (fun t => t.1) h)
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,Subtype.ext eq⟩
variable {j}
instance:(Q.nest none).Conic where
 cone A:=by
  refine ⟨fun t x => ⟨CAT.scale t x.1,Q.scale t x.2⟩, ?_⟩
  exact ⟨fun x => Subtype.ext (scale_zero x.1),
   fun x => Subtype.ext (scale_one x.1),fun x => dilations_scale.ray x.1,
   fun ht x y => dilations_scale.dist_eq ht x.1 y.1⟩
def reveal (x:(Q.nest j).pt A):B.st j A:=x.1
lemma reveal_mem (x:(Q.nest j).pt A):
  Q.reveal x∈Q.set j A:=x.2
lemma exists_reveal {x} (hx:x∈Q.set j A) : ∃ y,Q.reveal y=x:=
 ⟨⟨x,hx⟩,rfl⟩
@[simp] theorem reveal_dist (x y:(Q.nest j).pt A):
  dist (Q.reveal x) (Q.reveal y)=dist x y:=rfl
@[simp] theorem reveal_inj (x y:(Q.nest j).pt A):
  Q.reveal x=Q.reveal y ↔ x=y:=⟨Subtype.ext,congrArg _⟩
@[simp] theorem reveal_zero (j A):Q.reveal (0:(Q.nest j).pt A)=0:=rfl
@[simp] theorem reveal_act (x:(Q.nest j).pt A) (e:A ≅ C):
  Q.reveal ((Device.act _ e x))=B.act e (Q.reveal x):=rfl
@[simp] theorem reveal_tensor (x:(Q.nest j).pt A) (y:(Q.nest j).pt C):
  Q.reveal ((Device.ten _ x y))=B.ten (Q.reveal x) (Q.reveal y):=rfl
@[simp] theorem reveal_c (j t A):
  Q.reveal ((Q.nest j).c t A)=B.c j t A:=rfl
@[simp] theorem reveal_move (x:(Q.nest j).pt A) (t):
  Q.reveal ((Q.nest j).move t x)=(B.spin j A).shift t (Q.reveal x):=rfl
@[simp] theorem reveal_emits (x:(Q.nest j).pt A) (f:Label.Map A C) (y:(Q.nest j).pt C):
  B.emits (Q.reveal x) f (Q.reveal y) ↔ Emit x f y:=
 Q.reveal_inj ((Device.act _ (Label.S f) (((Device.ten _ x y))))) ((Device.ten _ x y))
@[simp] theorem reveal_coord (x:(Q.nest j).pt A):
  B.coord j (Q.reveal x)=(Q.nest j).length x:=by
 simpa only [(Q.nest j).pair_c,B.pair_c,one_mul]
  using (show pair (Q.reveal x) (B.c j 1 A)=pair x ((Q.nest j).c 1 A) from rfl)
@[simp] theorem reveal_mix (t) (x y:(Q.nest j).pt A):
  Q.reveal (CAT.mix t x y)=CAT.mix t (Q.reveal x) (Q.reveal y):=
 map_mix_of_dist _ 1 (by simp) ..
@[simp] theorem reveal_scale (t) (x:(Q.nest none).pt A):
  Q.reveal (CAT.scale t x)=CAT.scale t (Q.reveal x):=
 map_scale_of_mix _ (Q.reveal_zero ..) Q.reveal_mix ..
def reduce (v:P) (x:(Q.nest none).pt A):(Q.nest (some v)).pt A:=
 ⟨B.R v x.1,Q.spec v x.2⟩
@[simp] theorem reveal_reduce (v:P) (x:(Q.nest none).pt A):
  Q.reveal (Q.reduce v x)=B.R v (Q.reveal x):=rfl
variable (v:P)
lemma dist_reduce (x y:(Q.nest none).pt A):
  dist (Q.reduce v x) (Q.reduce v y)≤dist x y:=B.dist_R v x.1 y.1
@[simp] theorem reduce_zero (A):Q.reduce v (0:(Q.nest none).pt A)=0:=
 Subtype.ext (B.R_zero ..)
@[simp] theorem norm_reduce (x:(Q.nest none).pt A):
  dist 0 (Q.reduce v x)=dist 0 x:=B.norm_R v x.1
@[simp] theorem reduce_c (t A):
  Q.reduce v ((Q.nest none).c t A)=(Q.nest (some v)).c t A:=
 Subtype.ext (B.R_c ..)
@[simp] theorem reduce_length (x:(Q.nest none).pt A):
  (Q.nest (some v)).length (Q.reduce v x)=(Q.nest none).length x:=by
 rw [← reveal_coord,reveal_reduce,B.coord_R,reveal_coord]
@[simp] theorem reduce_move (x:(Q.nest none).pt A) (t:ℝ):
  Q.reduce v ((Q.nest none).move t x)=(Q.nest (some v)).move t (Q.reduce v x):=
 Subtype.ext (B.R_spin v x.1 t)
lemma reduce_emit {x:(Q.nest none).pt A} {y:(Q.nest none).pt C}
  {f:Label.Map A C} (h:Emit x f y):Emit (Q.reduce v x) f (Q.reduce v y):=
 (Q.reveal_emits ..).mp (B.emits_R _ v ((Q.reveal_emits x f y).mpr h))
lemma reduce_bounds {x:(Q.nest none).pt A} {a b} (h:(Q.nest none).Bounds a b x):
  (Q.nest (some v)).Bounds a b (Q.reduce v x):=by
 constructor
 · rw [Therm.Low, ← reduce_c]
   exact Q.reduce_emit v h.low
 · rw [Therm.High, ← reduce_c]
   exact Q.reduce_emit v h.high
lemma reduce_emitter {x:(Q.nest none).pt A} (h:(Q.nest none).Emitter x):
  (Q.nest (some v)).Emitter (Q.reduce v x):=by
 obtain ⟨a,b,hb⟩:=h.capped.exists_bounds
 exact ⟨(Q.reduce_bounds v hb).capped,Q.reduce_emit v h.self_emit⟩
end Bouquet
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
open Filter Filter Topology Set
variable {P:Places} {G:Rig} {σ:Scale} {A C:Label σ}
 {B:Anchored P G σ} (Q:Bouquet B) {j:Option P}
namespace Bouquet
open Nest Bath
abbrev Core (A:Label σ):=(Q.nest none).Bath A
abbrev Local (v:P) (A:Label σ):=(Q.nest (some v)).Bath A
def view (x:(Q.nest j).Bath A):=Q.reveal x.val
@[simp] theorem view_dist (x y:(Q.nest j).Bath A):
  dist (Q.view x) (Q.view y)=dist x y:=rfl
lemma isometry:Isometry (Q.view (A:=A) (j:=j)):=
 Isometry.of_dist_eq Q.view_dist
lemma continuous_view:Continuous (Q.view (A:=A) (j:=j)):=
 Q.isometry.continuous
@[simp] theorem view_zero:Q.view (0:(Q.nest j).Bath A)=0:=rfl
lemma view_plus (x y:Q.Core A):Q.view (plus x y)=plus (Q.view x) (Q.view y):=by
 simp [view,plus,mid]
@[simp] theorem pair_view (x y:(Q.nest j).Bath A):
  pair (Q.view x) (Q.view y)=pair x y:=rfl
def height (x:Q.Core A):WithTop ℝ:=B.h (Q.view x)
@[simp] theorem height_zero:Q.height (0:Q.Core A)=0:=B.h_zero _
@[simp] theorem view_scale (t) (x:Q.Core A):
  Q.view (CAT.scale t x)=CAT.scale t (Q.view x):=by simp [view]
@[simp] theorem view_shift (t) (x:(Q.nest j).Bath A):
  Q.view (shift t x)=(B.spin j A).shift t (Q.view x):=rfl
@[simp] theorem norm_view (x:(Q.nest j).Bath A):dist 0 (Q.view x)=dist 0 x:=rfl
private lemma height_shift_le (t) (x:Q.Core A):
  Q.height (shift t x)≤Q.height x:=by
 rw [height,view_shift, ← B.plus_c]
 refine (B.h_plus ..).trans ?_
 rw [B.h_c trivial,add_zero]; exact le_rfl
@[simp] theorem height_shift (t) (x:Q.Core A):Q.height (shift t x)=Q.height x:=
 le_antisymm (Q.height_shift_le ..) (by simpa using Q.height_shift_le (-t) (shift t x))
@[simp] theorem height_pairUp (x:Q.Core A) (y:Q.Core C):
  Q.height (pairUp x y)=Q.height x+Q.height y:=
 B.h_label_ten B.toHSystem (Q.view x) (Q.view y)
@[simp] theorem height_turn {e:A ≅ C} (h:(Q.nest none).Gate e) (x:Q.Core A):
  Q.height (turn h x)=Q.height x:=
 B.h_label_act B.toHSystem e (Q.view x)
lemma lsc_height (A):LowerSemicontinuous (Q.height (A:=A)):=
 (B.lsc_h _).comp Q.continuous_view
def sun (A:Label σ) (v:P):Solar (Q.Core A) (Q.Local v A) where
 toFun x:=⟨Q.reduce v x.val,MapsTo.closure (f:=Q.reduce v) (fun _ => Q.reduce_emitter v)
  (LipschitzWith.of_dist_le_mul (K:=1)
   (fun x y => by simpa using Q.dist_reduce v x y)).continuous x.closed_mem⟩
 monotone' _ _ e:=Q.reduce_emit v e
 shift' t x:=Subtype.ext (Q.reduce_move v x.val t)
 norm' x:=Q.norm_reduce v x.val
 dist_le' x y:=Q.dist_reduce v x.val y.val
@[simp] theorem view_sun (v:P) (x:Q.Core A):
  Q.view (Q.sun A v x)=B.R v (Q.view x):=rfl
lemma J_view (v:P) (x:Q.Core A) (y:Q.Local v A):
  (B.solar _ v).J (Q.view x) (Q.view y)=(Q.sun A v).J x y:=by
 apply le_antisymm
 · refine Solar.J_le _ _ _ (dist 0 y^2/2) ?_
   intro t ht
   rw [← view_scale,HeightSystem.solar_apply, ← view_sun,pair_view]
   exact Solar.pair_le_J _ ht ..
 · refine Solar.le_J _ _ _ 0 ?_
   intro t ht
   rw [← view_scale,HeightSystem.solar_apply, ← view_sun,pair_view,add_zero]
   exact Solar.J_le_pair _ ht ..
lemma view_pairUp (x:(Q.nest j).Bath A) (y:(Q.nest j).Bath C):
  Q.view (pairUp x y)=B.ten (Q.view x) (Q.view y):=rfl
lemma view_turn {e:A ≅ C} (h:(Q.nest j).Gate e) (x:(Q.nest j).Bath A):
  Q.view (turn h x)=B.act e (Q.view x):=rfl
lemma centered_view (x:(Q.nest j).Bath A):Centered (Q.view x):=
 Q.centered (Q.reveal_mem _)
lemma sun_pairUp (v:P) (x:Q.Core A) (y:Q.Core C):
  Q.sun _ v (pairUp x y)=pairUp (Q.sun _ v x) (Q.sun _ v y):=by
 apply Q.isometry.injective
 rw [view_sun,view_pairUp,view_pairUp,view_sun,view_sun,Assignment.R_label_ten]
lemma sun_turn (v:P) {e:A ≅ C} (h:(Q.nest none).Gate e)
  (k:(Q.nest (some v)).Gate e) (x:Q.Core A):
  Q.sun _ v (turn h x)=turn k (Q.sun _ v x):=by
 apply Q.isometry.injective
 rw [view_sun,view_turn,view_turn,view_sun,Assignment.R_label_act]
lemma J_pairUp (v:P) (x:Q.Core A) (y:Q.Core C)
  (z:Q.Local v A) (w:Q.Local v C):
  (Q.sun _ v).J (pairUp x y) (pairUp z w) =
   (Q.sun _ v).J x z+(Q.sun _ v).J y w:=by
 rw [← J_view,view_pairUp,view_pairUp,Assignment.ten,Assignment.ten,
  HeightSystem.J_act,HeightSystem.J_ten,J_view,J_view,
  (centered_iff _).mp (Q.centered_view x),(centered_iff _).mp (Q.centered_view y)]
 ring
variable (S:Finset P) (z : ∀ v,Q.Local v A)
abbrev fuel:Q.Core A → WithTop ℝ:=
 aug P.weight (Q.sun _) Q.height S z
lemma aug_view (x:Q.Core A):
  aug P.weight (B.solar _) B.h S (fun v => Q.view (z v)) (Q.view x) =
   Q.fuel S z x:=by
 simp only [fuel,aug,Jsum,J_view,height]
lemma lsc_fuel:LowerSemicontinuous (Q.fuel S z):=by
 have h:=((B.isAR _).isExpense_aug S (fun v => Q.view (z v))).lsc.comp (Q.continuous_view (A:=A) (j:=none))
 simpa only [Function.comp_def,aug_view] using h
lemma fuel_plus (x y:Q.Core A):
  Q.fuel S z (plus x y)≤Q.fuel S z x+Q.fuel S z y:=by
 rw [← aug_view, ← aug_view, ← aug_view,view_plus]
 exact ((B.isAR _).isExpense_aug ..).subadd ..
@[simp] theorem fuel_anchor (t):
  Q.fuel S z (shift t 0) = ↑(-(t * ∑ v∈S,P.weight v*vol (z v)):ℝ):=by
 simp only [fuel,aug,Jsum_shift_left,height_shift,height_zero,Jsum_zero_left,zero_add]
@[simp] theorem fuel_zero:Q.fuel S z 0=0:=by
 simpa using Q.fuel_anchor S z 0
variable (w : ∀ v,Q.Local v C)
lemma fuel_pairUp (x:Q.Core A) (y:Q.Core C):
  Q.fuel S (fun v => pairUp (z v) (w v)) (pairUp x y) =
   Q.fuel S z x+Q.fuel S w y:=by
 simp only [fuel,aug,Jsum,J_pairUp,height_pairUp,mul_add,Finset.sum_add_distrib,
  neg_add,WithTop.coe_add]
 exact add_add_add_comm ..
private def flash (t:ℝ) (x:Q.Core (A ⊗ C)):Q.Core (A ⊗ C):=
 plus (plus x (pairUp (shift t 0) 0)) (pairUp (shift (-t) 0) 0)
private lemma fuel_flash (t:ℝ) (x:Q.Core (A ⊗ C)):
  Q.fuel S (fun v => pairUp (z v) (w v)) (Q.flash t x) ≤
   Q.fuel S (fun v => pairUp (z v) (w v)) x:=by
 refine (Q.fuel_plus ..).trans ((add_le_add (Q.fuel_plus ..) le_rfl).trans ?_)
 simp only [add_assoc,fuel_pairUp,fuel_anchor,fuel_zero,add_zero, ← WithTop.coe_add,
  neg_mul,neg_neg,neg_add_cancel,WithTop.coe_zero,le_refl]
private lemma val_plus (x y:Q.Core A):
  (plus x y).val=plus x.val y.val:=by simp [plus,mid]
private lemma val_flash {t} (ht:0≤t) (x:Q.Core (A ⊗ C)):
  (Q.flash t x).val=(Q.nest none).bake t x.val:=by
 have e (D:Direction ((Q.nest none).pt (A ⊗ C))) (p):
   plus p (D.flow 0 t)=D.flow p t:=by
  rw [D.flow_eq_plus,plus_zero_left,D.flow_eq_plus]
 rw [flash,val_plus,val_plus,val_pairUp,val_pairUp,val_anchor,val_anchor,
  val_zero, ← (Q.nest none).hot_origin A C ht, ← (Q.nest none).cold_origin A C ht,e,e]
 rfl
private lemma flash_limit (x:Q.Core (A ⊗ C)):
  Tendsto (fun t => Q.flash t x) atTop (𝓝 (pairUp (fstGrade x) (sndGrade x))):=by
 have h:Isometry (Bath.val:Q.Core (A ⊗ C) → _):=fun _ _ => rfl
 apply h.isEmbedding.tendsto_nhds_iff.mpr
 exact (Bath.grade x).tendsto.congr'
  ((eventually_ge_atTop 0).mono (fun t ht => (Q.val_flash ht x).symm))
lemma fuel_grade (x:Q.Core (A ⊗ C)):
  Q.fuel S z (fstGrade x)+Q.fuel S w (sndGrade x) ≤
   Q.fuel S (fun v => pairUp (z v) (w v)) x:=by
 rw [← fuel_pairUp]
 exact ((Q.lsc_fuel S _).isClosed_preimage _).mem_of_tendsto (Q.flash_limit x)
  (.of_forall fun _ => Q.fuel_flash ..)
private lemma fuel_fix (e:A ≅ A) (h:(Q.nest none).Gate e)
  (k : ∀ v,(Device.act _ e ((z v).val))=(z v).val) (x:Q.Core A):
  Q.fuel S z (turn h x)=Q.fuel S z x:=by
 have hk:(fun v => (Device.act _ (B.F.mapIso e) (Q.view (z v))))=fun v => Q.view (z v):=
  funext fun v => congrArg Q.reveal (k v)
 have eq:=B.aug_act S (B.F.mapIso e) (fun v => Q.view (z v)) (Q.view x)
 rw [hk] at eq
 rw [← aug_view, ← aug_view]
 exact eq
lemma fuel_submod (x y:Q.Core A):
  Q.fuel S z (x⊓y)+Q.fuel S z (x⊔y)≤Q.fuel S z x+Q.fuel S z y:=by
 refine (Q.fuel_grade S z z (tumble x y)).trans ?_
 rw [tumble,fuel_fix,fuel_pairUp]
 exact fun v => sumShear_fix _ _ (Bath.self (z v))
lemma ar (A):IsAR P.weight (Q.sun A) Q.height where
 wt_pos:=P.pos
 zero:=Q.height_zero
 nonneg x:=B.h_nonneg (Q.view x)
 lsc:=Q.lsc_height _
 map_scale ht x:=by rw [height,view_scale,B.h_scale ht]; rfl
 map_shift:=Q.height_shift
 aug_submod:=Q.fuel_submod
end Bouquet
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
namespace Sat
open Set Filter Filter Topology
open Device Stab Functor.LaxMonoidal Functor.Monoidal
section
variable {W:Type*} [MetricSpace W] [CAT0 W] [Zero W]
def arc (q t:ℝ) (a:ℝ → W) (x:W):W:=
 mix q (mix q x (a (-t))) (a ((1-q)*t))
def echo (q t:ℝ) (a:ℝ → W) (x:W):ℝ:=
 dist (arc q t a x) (arc q t (fun _ => 0) x)
def Bounces (a:ℝ → W):Prop:=
 ∀ (q:ℝ),q∈Icc 0 1 → ∀ t x,echo q t a x=0
variable (q t:ℝ)
omit [Zero W] in
lemma dist_arc (a:ℝ → W) (x y:W):dist (arc q t a x) (arc q t a y)≤dist x y:=
 (dist_mix_left_change ..).trans (dist_mix_left_change ..)
lemma echo_le_of_zero (a:ℝ → W) (x y:W) (h:echo q t a y=0):
  echo q t a x≤2*dist x y:=by
 rw [echo,dist_eq_zero] at h
 refine (dist_triangle _ (arc q t a y) _).trans ?_
 rw [two_mul]
 apply add_le_add (dist_arc ..)
 rw [h,dist_comm]
 exact dist_arc ..
lemma bounces (S:Splitter W):Bounces (fun t => S.shift t 0):=by
 intro q hq t x
 rw [echo,dist_eq_zero]
 unfold arc
 nth_rw 1 [← S.shift_zero x]
 rw [S.mix_shift hq,S.mix_shift hq,show (1-q)*((1-q)*0+q*(-t))+q*((1-q)*t)=0 by ring,
  S.shift_zero]
variable [CompleteSpace W]
lemma Bounces.split {a:ℝ → W} (b:Bounces a) {r:ℝ}
  (ha:a 0=0) (line : ∀ t u,dist (a t) (a u) = |t-u| * r):
  ∃ S:Splitter W, ∀ t,S.shift t 0=a t:=by
 have f:Ray a r:=fun _ _ _ _ => line ..
 have g:Ray (fun t => a (-t)) r:=by
  intro s t _ _
  rw [line,neg_sub_neg,abs_sub_comm]
 have inv (x : W) (s : ℝ) (hs : 0 ≤ s) :
   f.dir.flow (g.dir.flow x s) s=x:=by
  let y:=g.dir.flow x s
  have h₁:Tendsto (fun t => mix (s/t) x (a (-t))) atTop (𝓝 y):=
   g.approx.project x hs
  have h₂:Tendsto (fun t => mix (s/t) y (a t)) atTop (𝓝 (f.dir.flow y s)):=
   f.approx.project y hs
  have hc : Continuous (fun q => mix q (mix q x 0) 0) := Continuous.catMix continuous_id' (Continuous.catMix continuous_id' (continuous_const (y := x)) continuous_const) continuous_const
  have hq:Tendsto (fun t => s/t) atTop (𝓝 0):=
   tendsto_const_nhds.div_atTop tendsto_id
  have h₃:Tendsto (fun t => mix (s/t) (mix (s/t) x 0) 0) atTop (𝓝 x):=by
   simpa [Function.comp_def] using (hc.tendsto 0).comp hq
  apply dist_le_zero.mp
  rw [← show dist y y+0*(|s| * r)=0 by simp]
  apply le_of_tendsto_of_tendsto (h₂.dist h₃)
   ((tendsto_const_nhds.dist h₁).add (hq.mul_const _))
  filter_upwards [eventually_gt_atTop s] with t ht
  have e:=b _ (in_div hs ht.le) t x
  rw [echo,dist_eq_zero,arc,arc] at e
  rw [← e]
  refine (dist_triangle _ (mix (s/t) (mix (s/t) x (a (-t))) (a t)) _).trans ?_
  apply add_le_add (dist_mix_left_change ..)
  refine (dist_mix_right_le (in_div hs ht.le) ..).trans_eq ?_
  rw [line,show t-(1-s/t)*t=s by rw [sub_mul,div_mul_cancel₀ _ (hs.trans_lt ht).ne']; ring]
 refine ⟨.ofInverse _ _ inv,fun t => ?_⟩
 rcases le_total 0 t with ht | ht
 · rw [Splitter.ofInverse_shift _ _ _ _ ht, ← ha]
   exact f.dir_flow ht
 · rw [← neg_neg t,Splitter.ofInverse_shift_neg _ _ _ _ (neg_nonneg.mpr ht)]
   simpa [ha] using g.dir_flow (neg_nonneg.mpr ht)
end
variable {P:Places} {G:Rig} {σ:Scale}
section
variable {U:Raw G} [U.Geo] {A B Z:G}
lemma echo_act (q t:ℝ) (a:ℝ → U.pt A) (x:U.pt A) (e:A ≅ B):
  echo q t (fun s => (Device.act _ e (a s))) ((Device.act _ e x))=echo q t a x:=by
 unfold echo arc
 rw [← U.act_zero e, ← Raw.act_mix, ← Raw.act_mix, ← Raw.act_mix, ← Raw.act_mix,dist_act]
lemma bounces_of_act (a:ℝ → U.pt A) (e:A ≅ B)
  (h:Bounces (fun s => (Device.act _ e (a s)))):Bounces a:=by
 intro q hq t x
 rw [← echo_act _ _ _ _ e]
 exact h _ hq t _
lemma echo_ten (q t:ℝ) (a:ℝ → U.pt A) (b:ℝ → U.pt B)
  (x:U.pt A) (y:U.pt B) (h:echo q t b y=0):
  echo q t (fun s => (Device.ten _ (a s) (b s))) ((Device.ten _ x y))=echo q t a x:=by
 unfold echo arc at *
 rw [dist_eq_zero] at h
 rw [← U.ten_zero_zero A B, ← Raw.ten_mix, ← Raw.ten_mix,
  ← Raw.ten_mix, ← Raw.ten_mix,h,dist_ten_right]
lemma echo_cyl (q t:ℝ) (a:ℝ → U.pt A) (x:U.pt A) (B:G):
  echo q t (fun s => (Device.ten _ (a s) (0:U.pt B))) ((Device.ten _ x 0))=echo q t a x:=
 echo_ten q t a (fun _ => 0) x _ (dist_self _)
def gap (x:U.pt (A ⊗ Z)):ℝ:=
 dist ((Device.act _ (slots A (β_ Z Z)) (((Device.ten _ x 0))))) ((Device.ten _ x 0))
lemma echo_le (a:ℝ → U.pt A) (b:ℝ → U.pt Z)
  (hb:Bounces b) (hab:Bounces (fun s => (Device.ten _ (a s) (b s))))
  {q:ℝ} (hq:q∈Icc 0 1) (t:ℝ) (x:U.pt (A ⊗ Z)):
  echo q t (fun s => (Device.ten _ (a s) 0)) x≤2*gap x:=by
 rw [← echo_ten _ _ _ b x 0 (hb _ hq t 0), ← echo_act _ _ _ _ (slots _ (β_ Z Z))]
 have e (s):(Device.act _ (slots _ (β_ Z Z)) (((Device.ten _ (((Device.ten _ (a s) 0))) (b s)))))=(Device.ten _ (((Device.ten _ (a s) (b s)))) 0):=by
  simp [slots]
 simp only [e]
 exact echo_le_of_zero _ _ _ _ ((Device.ten _ x 0)) ((echo_cyl ..).trans (hab _ hq t x))
end
variable {A B C D:Label σ} {U:Raw G} {Z W:G}
section
variable (F:Assignment G σ)
def frame (x:U.pt (Z ⊗ F.F.obj A)) (y:F.point U B):
  U.pt (Z ⊗ F.F.obj (A ⊗ B)):=
 (Device.act _ (Z ◁ᵢ μIso F.F A B) ((Device.act _ (α_ _ _ _) (((Device.ten _ x y))))))
def drift (x:U.pt (Z ⊗ F.F.obj A)) (f:Label.Map A B) (y:F.point U B):ℝ:=
 dist ((Device.act _ ((Z ◁ᵢ F.F.mapIso (Label.S f))) (frame F x y))) (frame F x y)
lemma drift_cyl (x:F.point U A) (f:Label.Map A B) (y:F.point U B) (Z:G):
  drift F ((Device.ten _ (0:U.pt Z) x)) f y =
   displacement (X:=F.dev U) x f y:=by
 simp only [drift,frame,act_assoc,act_whiskerLeft,dist_ten_left]
 rfl
lemma frame_act (x:U.pt (Z ⊗ F.F.obj A)) (y:F.point U B) (e:Z ≅ W):
  frame F ((Device.act _ (e ▷ᵢ _) x)) y=(Device.act _ (e ▷ᵢ _) (frame F x y)):=by
 unfold frame
 rw [← act_whiskerRight]
 simp only [← act_trans]
 apply act_congr
 simp
 rw [associator_naturality_left_assoc,whisker_exchange]
lemma drift_act (x:U.pt (Z ⊗ F.F.obj A)) (f:Label.Map A B) (y:F.point U B)
  (e:Z ≅ W):drift F ((Device.act _ (e ▷ᵢ _) x)) f y=drift F x f y:=by
 unfold drift
 rw [frame_act, ← dist_act _ (e ▷ᵢ _) _ (frame F x y)]
 congr 1
 rw [← act_trans, ← act_trans]
 exact act_congr (whisker_exchange _ _).symm _
lemma frame_assoc (x:U.pt (F.F.obj D ⊗ F.F.obj A)) (y:F.point U B):
  (Device.act _ (μIso F.F D (A ⊗ B)) (frame F x y)) =
   F.act (α_ _ _ _) (F.ten ((Device.act _ (μIso F.F D A) x)) y):=by
 unfold frame Assignment.ten Assignment.act
 rw [← act_whiskerRight]
 simp only [← act_trans,Iso.trans_assoc]
 exact act_congr (associativity ..).symm _
lemma shear_assoc (D:Label σ) (f:Label.Map A B):
  α_ D A B ≪≫ (D ◁ᵢ Label.S f) =
   Label.S (A:=D ⊗ A) (B:=B) (fun n p => f n p.2) ≪≫ α_ D A B:=by
 apply CategoryTheory.Iso.ext; apply Label.hom_ext; intro n x
 rfl
lemma act_slide (e:B ≅ C) (x:U.pt (F.F.obj D ⊗ F.F.obj B)):
  (Device.act _ (μIso F.F D C) ((Device.act _ (_ ◁ᵢ F.F.mapIso e) x))) =
   F.act (D ◁ᵢ e) ((Device.act _ (μIso F.F D B) x)):=by
 unfold Assignment.act
 rw [← act_trans, ← act_trans]
 exact act_congr (μ_natural_right ..) _
lemma drift_assigned (x:U.pt (F.F.obj D ⊗ F.F.obj A))
  (f:Label.Map A B) (y:F.point U B):
  drift F x f y =
   displacement (X:=F.dev U) (A:=D ⊗ A) (B:=B) (U.act (μIso F.F D A) x)
    (fun n p => f n p.2) y:=by
 unfold drift
 rw [← dist_act _ (μIso F.F D (A ⊗ B)),act_slide,frame_assoc,
  ← F.act_trans,shear_assoc,F.act_trans,F.dist_act]
 rfl
end
structure Durable (F:Assignment G σ) (U:Raw G) [U.Geo]
  (c:ℝ → ∀ A,F.point U A) (Z:G):Prop where
 echo_le {A:Label σ} {q:ℝ} (hq:q∈Icc 0 1) (t:ℝ) (x:U.pt (F.F.obj A ⊗ Z)):
  echo q t (fun s => (Device.ten _ (c s A) 0)) x≤2*gap x
 ea {A B C:Label σ} (t:ℝ) (f:Label.Map A B) (g:Label.Map B C)
   (x:U.pt (Z ⊗ F.F.obj A)):
  drift F (A:=A) x (fun n => g n∘f n) (c t C)≤4*drift F x f (c t B)
variable (X:Anchored P G σ) (j:Option P)
abbrev Hard (Z:G):=
 Durable X.toAssignment (X.site j) (X.c j) Z
lemma anchor_bounces (A:Label σ):Bounces (fun s => X.c j s A):=by
 simpa only [X.spin_zero] using bounces (X.spin j A)
lemma hard (e:Z ≅ X.F.obj D):Hard X j Z where
 echo_le {A _} hq t x:=by
  let b (s:ℝ):=(Device.act _ e.symm (X.c j s D))
  apply Sat.echo_le (b:=b) _ _ _ hq t x
  · apply bounces_of_act _ e
    simpa only [b,act_symm_act] using anchor_bounces X j D
  · let r:=(X.F.obj A ◁ᵢ e) ≪≫ μIso X.F A D
    have hr (s:ℝ):(Device.act _ r (((Device.ten _ (X.c j s A) (b s)))))=X.c j s (A ⊗ D):=by
     dsimp only [r,b]
     rw [act_trans,act_whiskerLeft,act_symm_act]
     exact X.ten_c j (mem_univ s) A D
    apply bounces_of_act _ r
    simp only [hr]
    exact anchor_bounces X j _
 ea {A _ _} t f g x:=by
  rw [← drift_act _ _ _ _ e, ← drift_act _ _ f _ e,drift_assigned,drift_assigned]
  exact (X.coil j).ea t trivial (A:=D ⊗ A) (fun n p => f n p.2) g _
end Sat
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
namespace Sat
open scoped Real
def factor:ℝ:=(√2)⁻¹
lemma factor_pos:0<factor:=by unfold factor; positivity
lemma factor_sq:factor^2=2⁻¹:=by
 rw [factor,inv_pow,Real.sq_sqrt (by norm_num)]
variable {P:Places} {G:Rig} {σ:Scale}
structure Shrink (X:Anchored P G σ) (U:HSystem P G) where
 forward (j):(X.site j).Embedding (U.site j) (𝟭 _) factor
 backward (j):(U.site j).Embedding (X.site j) (𝟭 _) factor⁻¹
 left (j) {A} (x:(X.site j).pt A):
  (backward j).map ((forward j).map x)=x
 map_R (v) {A} (x:X.gen.pt A):
  (forward (some v)).map (X.R v x)=U.R v ((forward none).map x)
 h_map {A} (x:X.gen.pt A):
  U.h ((forward none).map x)=(factor^2).toNNReal•X.h x
namespace Shrink
variable {X:Anchored P G σ} {U:HSystem P G} (s:Shrink X U)
variable {j:Option P}
section
variable {A B:G}
def go (j) (x:(X.site j).pt A):(U.site j).pt A:=(s.forward j).map x
def back (j) (x:(U.site j).pt A):(X.site j).pt A:=(s.backward j).map x
@[simp] lemma go_inj (x y:(X.site j).pt A):
  s.go j x=s.go j y ↔ x=y:=(s.forward j).map_inj ..
@[simp] lemma go_zero (j) (A:G):
  s.go j (0:(X.site j).pt A)=0:=(s.forward j).map_zero _
@[simp] lemma go_act (e:A ≅ B) (x:(X.site j).pt A):
  s.go j ((Device.act _ e x))=(Device.act _ e (s.go j x)):=(s.forward j).map_act ..
@[simp] lemma go_ten (x:(X.site j).pt A) (y:(X.site j).pt B):
  s.go j ((Device.ten _ x y))=(Device.ten _ (s.go j x) (s.go j y)):=
 ((s.forward j).map_ten ..).trans ((U.site j).act_refl _)
@[simp] lemma centered_go (x:(X.site j).pt A):
  Centered (s.go j x) ↔ Centered x:=(s.forward j).centered_map ..
lemma dist_go (x y:(X.site j).pt A):
  dist (s.go j x) (s.go j y)=factor*dist x y:=(s.forward j).dist_map ..
@[simp] lemma back_inj (x y:(U.site j).pt A):
  s.back j x=s.back j y ↔ x=y:=(s.backward j).map_inj ..
@[simp] lemma back_zero (j) (A:G):
  s.back j (0:(U.site j).pt A)=0:=(s.backward j).map_zero _
@[simp] lemma back_act (e:A ≅ B) (x:(U.site j).pt A):
  s.back j ((Device.act _ e x))=(Device.act _ e (s.back j x)):=(s.backward j).map_act ..
@[simp] lemma back_ten (x:(U.site j).pt A) (y:(U.site j).pt B):
  s.back j ((Device.ten _ x y))=(Device.ten _ (s.back j x) (s.back j y)):=
 ((s.backward j).map_ten ..).trans ((X.site j).act_refl _)
@[simp] lemma centered_back (x:(U.site j).pt A):
  Centered (s.back j x) ↔ Centered x:=(s.backward j).centered_map ..
lemma dist_back (x y:(U.site j).pt A):
  dist (s.back j x) (s.back j y)=factor⁻¹*dist x y:=(s.backward j).dist_map ..
@[simp] lemma back_go (x:(X.site j).pt A):
  s.back j (s.go j x)=x:=s.left ..
@[simp] lemma go_back (x:(U.site j).pt A):
  s.go j (s.back j x)=x:=
 (s.back_inj ..).mp (s.back_go _)
lemma go_R (v:P) (x:X.gen.pt A):
  s.go (some v) (X.R v x)=U.R v (s.go none x):=s.map_R ..
lemma h_go (x:X.gen.pt A):
  U.h (s.go none x)=(factor^2).toNNReal•X.h x:=s.h_map x
def shrinkSpin (p:Splitter ((X.site j).pt A)):
  Splitter ((U.site j).pt A) where
 shift t x:=s.go j (p.shift t (s.back j x))
 speed:=factor*p.speed
 shift_zero _:=by simp
 line x t u:=by rw [s.dist_go,p.line,mul_left_comm]
 short x y t:=by
  rw [s.dist_go]
  refine (mul_le_mul_of_nonneg_left (p.short ..) factor_pos.le).trans ?_
  rw [s.dist_back,mul_inv_cancel_left₀ factor_pos.ne']
end
variable {A B:Label σ}
abbrev reindex (X:Anchored P G σ):Assignment G σ where
 F:=Label.square σ ⋙ X.F
 count _:=X.count _
lemma reindex_ten {V:Raw G} (x:X.point V (A ⊗ A)) (y:X.point V (B ⊗ B)):
  (reindex X).ten x y=X.act (shuffle4 ..) (X.ten x y):=by
 exact Device.pull_comp_ten ..
lemma square_coil (X:Anchored P G σ) (j):
  Device.Coil (X:=(reindex X).dev (X.site j)) Set.univ (fun t A => X.c j t (A ⊗ A)):=
 Device.coil_pull_comp _ _ _ _ (X.coil j).square
def target:Anchored P G σ where
 toHSystem:=U
 toAssignment:=reindex X
 c j t A:=s.go j (X.c j t (A ⊗ A))
 c_zero j A:=by rw [X.c_zero,s.go_zero]
 coil j:=(square_coil X j).induce (fun _ => s.back j)
  factor⁻¹ (inv_pos.mpr factor_pos) s.dist_back
  (fun _ _ => s.back_act ..)
  (by intros; erw [Assignment.dev_ten,Assignment.ten,s.back_act,s.back_ten] <;> rfl)
  (fun _ _ _ => s.back_go _)
 ray_c j A t u ht hu:=by
  rw [s.dist_go,X.ray_c j _ ht hu,mul_left_comm,Label.rate_tensor,
   ← two_mul,factor,Real.sqrt_mul (by norm_num),inv_mul_cancel_left₀ (by positivity)]
 centered_c j _ ht A:=(s.centered_go _).mpr (X.centered_c j ht _)
 h_c ht A:=by rw [s.h_go,X.h_c ht,smul_zero]
 R_c v t A:=by rw [← s.go_R,X.R_c]
 spin j A:=s.shrinkSpin (X.spin j (A ⊗ A))
 spin_zero j A t:=by
  change s.go j ((X.spin ..).shift t (s.back j 0))=_
  rw [s.back_zero,X.spin_zero]
def join (x y:X.st j A):s.target.st j A:=s.go j (X.ten x y)
lemma join_centered {x y:X.st j A} (hx:Centered x) (hy:Centered y):
  Centered (s.join x y):=
 (s.centered_go (X.ten x y)).mpr (hx.as_ten hy)
lemma dist_join {x x':X.st j A} (hx:Centered x) (hx':Centered x') (y y':X.st j A):
  dist (s.join x y) (s.join x' y')^2=(dist x x'^2+dist y y'^2)/2:=by
 change dist (s.go j (X.ten x y)) (s.go j (X.ten x' y'))^2=_
 rw [s.dist_go,mul_pow,factor_sq,Assignment.dist_ten,hx.dist_ten hx',inv_mul_eq_div]
lemma join_act (e:A ≅ B) (x y:X.st j A):
  s.join (X.act e x) (X.act e y)=s.target.act e (s.join x y):=by
 change s.go j (X.ten _ _)=X.act (e ⊗ᵢ e) (s.go j (X.ten x y))
 rw [← Assignment.act_tensor]
 exact s.go_act ..
lemma join_ten (x x':X.st j A) (y y':X.st j B):
  s.join (X.ten x y) (X.ten x' y')=s.target.ten (s.join x x') (s.join y y'):=by
 have h:(reindex X).ten (X.ten x x') (X.ten y y') =
   X.ten (X.ten x y) (X.ten x' y'):=(reindex_ten ..).trans
    (Device.act_shuffle4 (X:=X.dev _) ..)
 exact (congrArg (s.go j) h.symm).trans
  ((s.go_act ..).trans (congrArg ((Device.act _ _ ·)) (s.go_ten ..)))
lemma join_R (v:P) (x y:X.st none A):
  s.join (j:=some v) (X.R v x) (X.R v y)=s.target.R v (s.join x y):=
 (congrArg (s.go _) (Assignment.R_label_ten ..).symm).trans (s.go_R ..)
lemma h_join_self (x:X.st none A):
  s.target.h (s.join x x)=X.h x:=by
 refine (s.h_go (X.ten x x)).trans ?_
 rw [Assignment.h_label_ten,smul_add, ← add_smul,factor_sq]
 have h:(2⁻¹:ℝ).toNNReal+(2⁻¹:ℝ).toNNReal=1:=by
  rw [← Real.toNNReal_add (by norm_num) (by norm_num)]; norm_num
 rw [h,one_smul]
def step:Step X s.target where
 map _ {_} x:=s.join x x
 centered hx:=s.join_centered hx hx
 dist_map hx hy:=by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [s.dist_join hx hy]; ring
 map_c j t A:=congrArg (s.go j) (X.ten_c j (Set.mem_univ t) A A)
 map_act _:=fun _ => s.join_act ..
 map_ten _ _:=s.join_ten ..
 map_R _:=fun _ => s.join_R ..
 h_le _:=(s.h_join_self _).le
end Shrink
open MeasureTheory
structure Doubler (X Y:Anchored P G σ) extends Step X Y where
 combine {A:Label σ}:X.st none A → X.st none A → Y.st none A
 combine_self {A:Label σ} (x:X.st none A):combine x x=map none x
 center {A:Label σ} {x y:X.st none A}:
  Centered x → Centered y → Centered (combine x y)
 square {A:Label σ} {x x' y y':X.st none A}:
  Centered x → Centered x' → dist (combine x y) (combine x' y')^2 =
   (dist x x'^2+dist y y'^2)/2
 char_rule {A:Label σ} (x:X.st none A) (t:ℝ):
  charFun (disp 0 (map none x)) t=charFun (disp 0 x) (factor*t)^2
 swap {A B:Label σ} (z : ∀ j,X.st j A) (w : ∀ j,X.st j B)
   (x:X.st none (A ⊗ B)) (t:Finset P):
  Y.optimum t (fun j => map j (X.ten (z j) (w j)))=map none x →
  X.act (flipSnd A B) (X.ten x x)=X.ten x x
lemma optimum_fixed {X:Anchored P G σ} {A:Label σ}
  (e:X.F.obj A ≅ X.F.obj A) (t:Finset P) {z : ∀ j,X.st j A}
  (hz : ∀ j,(Device.act _ e (z j))=z j):
  (Device.act _ e (X.optimum t z))=X.optimum t z:=by
 have h:X.optimum t (fun j => (Device.act _ e (z j)))=(Device.act _ e (X.optimum t z)):=
  X.prox_expense_act ..
 rw [funext hz] at h
 exact h.symm
section
variable {V:Raw G} {A B:G}
lemma tensorFactor (V:Raw G) [V.Factor] (A B:G):
  IsTensorFactor (fun x:V.pt A => fun y:V.pt B => (Device.ten _ x y)) where
 massX:=V.mass_eq _
 massY:=V.mass_eq _
 mono:=Raw.ten_mono
 shiftL:=V.shift_ten
 shiftR t x y:=Raw.ten_shift ..
 dist_sq x y x' y':=by rw [dist_ten_sq,Raw.Factor.eq]; ring
lemma disp_act (e:A ≅ B) (x y:V.pt A):
  disp ((Device.act _ e x)) ((Device.act _ e y))=disp x y:=
 disp_eq_of_gap fun t => by simp [← V.act_shift,H2.gap, ← V.act_sup]
lemma disp_emb {H:Rig} {W:Raw H} {F:G ⥤ H} [F.Additive] [F.Braided] {c:ℝ}
  (i:V.Embedding W F c) (x y:V.pt A):
  disp (i.map x) (i.map y)=(disp x y).map (fun u => c*u):=
 disp_covariant i.pos fun t => by
  rw [← i.map_shift,H2.gap,H2.gap, ← i.map_sup,i.vol_map,i.vol_map,mul_sub]
end
namespace Shrink
variable {X:Anchored P G σ} {U:HSystem P G} (s:Shrink X U)
variable {A B:Label σ} {j:Option P}
lemma char_go (x y:X.st none A) (t:ℝ):
  charFun (disp (s.go none (X.ten x x)) (s.go none (X.ten y y))) t =
   charFun (disp x y) (factor*t)^2:=by
 have e:disp (s.go none (X.ten x x)) (s.go none (X.ten y y)) =
   (disp (X.ten x x) (X.ten y y)).map (factor * ·):=
  disp_emb (s.forward none) ..
 rw [e,charFun_map_mul,Assignment.ten,Assignment.ten,disp_act,
  (tensorFactor X.gen _ _).convolution,charFun_conv,sq]
lemma fixes (z:X.st j A) (w:X.st j B):
  (Device.act _ (X.F.mapIso (flipSnd A B)) (s.go j (X.ten (X.ten z w) (X.ten z w)))) =
   s.go j (X.ten (X.ten z w) (X.ten z w)):=
 (s.go_act ..).symm.trans (congrArg (s.go j)
  (Device.act_flipSnd (X:=X.dev _) ..))
def doubler:Doubler X s.target where
 toStep:=s.step
 combine:=s.join
 combine_self _:=rfl
 center:=s.join_centered
 square hx hy:=s.dist_join hx hy ..
 char_rule x t:=by
  have h:=s.char_go 0 x t
  rw [Assignment.ten_zero_zero,s.go_zero] at h
  exact h
 swap {A B} z w x t h:=by
  apply (s.go_inj ..).mp
  rw [Assignment.act,s.go_act]
  have k:=optimum_fixed (X:=s.target) (A:=A ⊗ B)
   (z:=fun j => s.step.map j (X.ten (z j) (w j)))
   (X.F.mapIso (flipSnd A B)) t (fun _ => s.fixes ..)
  rw [h] at k
  exact k
end Shrink
end Sat
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory CategoryTheory MonoidalCategory
namespace IsAR
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
 [Zero X] [Based X] [CAT0 X] [Tight X] [IsCone X]
variable {V:Type*} {Y:V → Type*}
  [∀ v,Lattice (Y v)] [∀ v,Shifted (Y v)] [∀ v,MetricSpace (Y v)]
  [∀ v,Zero (Y v)] [∀ v,CAT0 (Y v)] [∀ v,CompleteSpace (Y v)]
variable {wt:V → ℝ} {R : ∀ v,Solar X (Y v)} {h:X → WithTop ℝ}
variable [CompleteSpace X] [∀ v,Loose (Y v)] [∀ v,Based (Y v)]
lemma meeting_cost (H:IsAR wt R h) (v:V) {x y:X}
  {t:ℝ} (ht:0<t) (he:R v (scale t x)=R v (scale t y)):
  (↑(wt v*(t*dist x y^2/4):ℝ):WithTop ℝ)≤h x+h y:=by
 let z : ∀ i,Y i:=fun i => R i (scale t x)
 let L (a:X):=wt v*(R v).J a (z v)
 suffices t*dist x y^2/4 ≤
   (R v).J x (z v)+(R v).J y (z v)-(R v).J (plus x y) (z v) by
  have k:=mul_le_mul_of_nonneg_left this (H.wt_pos v).le
  rw [mul_sub,mul_add] at k
  refine (WithTop.coe_le_coe.mpr k).trans ?_
  change (↑(L x+L y-L (plus x y):ℝ):WithTop ℝ)≤h x+h y
  have hm:=(H.isExpense_aug {v} z).subadd x y
  simp only [aug,Jsum,Finset.sum_singleton] at hm
  have hm':(↑(-L (plus x y):ℝ):WithTop ℝ)≤h x + ↑(-L x:ℝ)+(h y + ↑(-L y:ℝ)):=
   (le_add_of_nonneg_left (H.nonneg _)).trans hm
  rw [add_add_add_comm, ← WithTop.coe_add] at hm'
  have hm'':=add_le_add_left hm' (↑(L x+L y:ℝ):WithTop ℝ)
  rw [← WithTop.coe_add] at hm''
  rw [← neg_add,add_assoc (h x+h y), ← WithTop.coe_add,neg_add_cancel,
   WithTop.coe_zero,add_zero] at hm''
  rwa [sub_eq_neg_add]
 have same:dist 0 x=dist 0 y:=by
  apply mul_left_cancel₀ ht.ne'
  rw [← dist_zero_scale ht.le, ← dist_zero_scale ht.le,
   ← (R v).norm,he,Solar.norm]
 have hx:t*dist 0 x^2≤(R v).J x (z v):=by
  simpa [z,pair_scale_right ht.le] using (R v).pair_le_map x (scale t x)
 have hy:t*dist 0 y^2≤(R v).J y (z v):=by
  simpa [z,he,pair_scale_right ht.le] using (R v).pair_le_map y (scale t y)
 have hz:=(abs_le.mp ((R v).abs_J (plus x y) (z v))).2
 have dz:dist 0 (z v)=t*dist 0 y:=by rw [show z v=_ from he,Solar.norm,dist_zero_scale ht.le]
 rw [dz] at hz
 have hgap:dist x y^2/4≤2*dist 0 y^2-dist 0 (plus x y)*dist 0 y:=by
  have k:=dist_zero_plus_sq x y
  rw [pair,same] at k
  linarith only [k,sq_nonneg (2*dist 0 y-dist 0 (plus x y))]
 rw [same] at hx
 linarith only [hx,hy,hz,mul_le_mul_of_nonneg_left hgap ht.le]
lemma inj_of_scale (H:IsAR wt R h) (v:V) {x y:X}
  (hx:h x≠⊤) (hy:h y≠⊤)
  (e : ∀ t:ℝ,0<t → R v (scale t x)=R v (scale t y)):x=y:=by
 obtain ⟨b,hb⟩:=WithTop.ne_top_iff_exists.mp (WithTop.add_ne_top.mpr ⟨hx,hy⟩)
 by_contra hne
 let a:=wt v*(dist x y)^2/4
 have ha:0<a:=div_pos (mul_pos (H.wt_pos v) (sq_pos_of_pos (dist_pos.mpr hne))) (by norm_num)
 obtain ⟨t,ht⟩:=exists_gt (max 0 (b/a))
 obtain ⟨ht,htb⟩:=max_lt_iff.mp ht
 have hm:=H.meeting_cost v ht (e t ht)
 rw [← hb,WithTop.coe_le_coe] at hm
 have hlt:b<t*(wt v*(dist x y)^2/4):=(div_lt_iff₀ ha).mp htb
 linarith only [hm,hlt]
end IsAR
variable {P:Places} {G:Rig} {σ:Scale}
lemma HSystem.inj_of_R_scale (T:HSystem P G) (v:P) {A:G} {x y:T.gen.pt A}
  (hx:T.h x≠⊤) (hy:T.h y≠⊤)
  (e : ∀ t:ℝ,0<t → T.R v (scale t x)=T.R v (scale t y)):x=y:=
 (T.isAR A).inj_of_scale v hx hy e
lemma Assigned.emits_of_R_scale (T:Assigned P G σ) (v:P)
  {A C:Label σ} {x:T.st none A} {y:T.st none C} {f:Label.Map A C}
  (hx:T.h x≠⊤) (hy:T.h y≠⊤)
  (e : ∀ t:ℝ,0<t → T.emits (T.R v (scale t x)) f (T.R v (scale t y))):
  T.emits x f y:=by
 have k:T.h (T.ten x y)≠⊤:=by
  rw [Assignment.h_label_ten]
  exact WithTop.add_ne_top.mpr ⟨hx,hy⟩
 refine T.inj_of_R_scale v (by rw [Assignment.h_label_act]; exact k) k ?_
 intro t ht
 rw [← Assignment.act_scale, ← Assignment.ten_scale,
  Assignment.R_label_act,Assignment.R_label_ten]
 exact e _ ht
namespace Realm
variable {B:Anchored P G σ} {Q:Bouquet B}
variable {L:Type*} [Category* L] [Preadditive L]
 {F:L ⥤ Lab σ} (r:Realm Q F)
lemma exists_flag_of_stamp {X:L} {x} (hx:x∈Q.set none (F.obj X).label)
  (hf:B.h x≠⊤)
  (norm:dist 0 x^2=B.coord none x)
  (v:P)
  (h : ∀ (t) (ht:0<t), ∃ y:(r.atlas.loc v t).Cut X,
   r.stamp v ht.le y=B.R v (scale t x)):
  ∃ y:r.atlas.gen.Cut X,r.flag y=x:=by
 refine r.exists_flag hx ?_ ?_ ?_ norm
 · apply B.emits_of_R_scale v hf hf
   intro t ht
   obtain ⟨y,hy⟩:=h t ht
   rw [← hy]
   exact (r.send_stamp v ht.le y y).mpr le_rfl
 · apply B.emits_of_R_scale v hf (by simp)
   intro t ht
   obtain ⟨y,hy⟩:=h t ht
   rw [← hy,scale_zero_right,B.R_zero]
   exact r.stamp_low ..
 · apply B.emits_of_R_scale v (by rw [B.h_c trivial]; simp) hf
   intro t ht
   obtain ⟨y,hy⟩:=h t ht
   rw [← hy,B.scale_c ht.le,mul_one,B.R_c]
   exact r.stamp_high ..
end Realm
end CurveBSD.BSD.H2
end
end
