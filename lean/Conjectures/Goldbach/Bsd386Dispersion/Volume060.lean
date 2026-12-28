import Conjectures.Goldbach.Bsd386Dispersion.Volume054
import Conjectures.Goldbach.Bsd386Dispersion.Volume057
import Mathlib.Order.SupIndep
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.CategoryTheory.Linear.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common.Sch
variable {R:Type} [CommRing R] {X:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
instance:Subsingleton (Equation (X:=X) (genericPoint _)):=by
 let p:=genericPoint X.scheme.left
 have h (f:X.ff):RegularFnAt f p:=X.stalkFF_generic.2 f
 have z (a:Equation p):a=0:=by
  obtain ⟨f,rfl⟩:=eqn_surjective p a
  exact (eqn_zero_iff_regular _).mpr ⟨h _,h _⟩
 exact ⟨fun a b => (z a).trans (z b).symm⟩
namespace Cartier
variable (D:X.Cartier)
private def patch (f:X.ffˣ):X.OpenSub:=
 OpenSub.ofOpens ⟨_,D.isOpen_eq (principal f)⟩
private lemma mem_patch (f:X.ffˣ) (x):
  x∈(D.patch f).opens ↔ D x=eqn x f:=by
 rw [patch,OpenSub.opens_ofOpens]
 rfl
private lemma patch_eta (f):(D.patch f).contains X.eta:=by
 rw [OpenSub.contains_local,support_eta,mem_patch]
 exact Subsingleton.elim ..
private def pair_eta (f g):(D.patch f⊓D.patch g).obj.pts X.ff:=
 ⟨X.eta,(OpenSub.contains_inf ..).mpr ⟨D.patch_eta f,D.patch_eta g⟩⟩
private lemma exists_transition (f g:X.ffˣ):
  ∃ u:(D.patch f⊓D.patch g).obj.Func,
   (D.patch f⊓D.patch g).obj.eval (D.pair_eta f g) u=(g/f).val:=by
 apply OpenSub.exists_func_of_regular
 rw [OpenSub.opens_inf]
 rintro p ⟨hf,hg⟩
 apply eqn_nonneg.mp
 rw [eqn_div, ← (D.mem_patch f p).mp hf, ← (D.mem_patch g p).mp hg,sub_self]
private def transFn (f g):=(D.exists_transition f g).choose
open LineBundle
variable {p:X.Arg} {f g k:X.ffˣ}
private def rat (s:Has D.patch p f) (t:Has D.patch p g):p:=
 (D.patch f⊓D.patch g).obj.eval (f:=p.ι)
  ⟨p.x,(OpenSub.contains_inf ..).mpr ⟨s,t⟩⟩ (D.transFn f g)
private lemma rat_eta (f g:X.ffˣ):
  D.rat (p:=Arg.of X.eta) (f:=f) (g:=g)
   (D.patch_eta f) (D.patch_eta g)=(g/f).val:=
 (D.exists_transition f g).choose_spec
private lemma trans_id (f):D.transFn f f=1:=by
 have h:=(D.exists_transition f f).choose_spec
 apply (D.patch f⊓D.patch f).eval_eta_injective (D.pair_eta f f).2
 rw [map_one]
 exact h.trans (by rw [div_self']; rfl)
private lemma rat_mul (s:Has D.patch p f) (t:Has D.patch p g) (u:Has D.patch p k):
  D.rat s t*D.rat t u=D.rat s u:=by
 let P:=D.patch f⊓D.patch g⊓D.patch k
 have a:P≤D.patch f⊓D.patch g:=inf_le_left
 have b:P≤D.patch g⊓D.patch k:=inf_le_inf inf_le_right le_rfl
 have c:P≤D.patch f⊓D.patch k:=inf_le_inf inf_le_left le_rfl
 have h:(OpenSub.inclusion a).pullFun (D.transFn f g) *
   (OpenSub.inclusion b).pullFun (D.transFn g k) =
    (OpenSub.inclusion c).pullFun (D.transFn f k):=by
  apply P.eval_eta_injective ((OpenSub.contains_inf ..).mpr
   ⟨(D.pair_eta f g).2,D.patch_eta k⟩)
  rw [map_mul,eval_pullFun,eval_pullFun,eval_pullFun]
  change D.rat (p:=Arg.of X.eta) (D.patch_eta f) (D.patch_eta g) *
   D.rat (p:=Arg.of X.eta) (D.patch_eta g) (D.patch_eta k) =
    D.rat (p:=Arg.of X.eta) (D.patch_eta f) (D.patch_eta k)
  rw [rat_eta,rat_eta,rat_eta,mul_comm, ← Units.val_mul,div_mul_div_cancel]
 have z:=congrArg (P.obj.eval (f:=p.ι) ⟨p.x,(OpenSub.contains_inf ..).mpr
  ⟨(OpenSub.contains_inf ..).mpr ⟨s,t⟩,u⟩⟩) h
 rw [map_mul,eval_pullFun,eval_pullFun,eval_pullFun] at z
 exact z
private lemma rat_inv (s:Has D.patch p f) (t:Has D.patch p g):
  D.rat s t*D.rat t s=1:=by
 rw [rat_mul,rat,trans_id,map_one]
private def cocycle:ZCocycle D.patch where
 g s t:=⟨D.rat s t,D.rat t s,D.rat_inv s t,D.rat_inv t s⟩
 cocycle s t u:=Units.ext (D.rat_mul s t u)
 naturality:=by
  intro p q h f g s t
  apply Units.ext
  change D.rat (has_map _ h s) (has_map _ h t)=h.φ (D.rat s t)
  rw [rat,rat, ← eval_map_apply h.φ h.base.w]
  exact congrArg (fun x => (D.patch f⊓D.patch g).obj.eval x (D.transFn f g))
   (Subtype.ext h.comm.symm)
lemma exists_div : ∃ (L:LineBundle X) (s:L.RFrame),L.div s=D:=by
 obtain ⟨L,⟨u⟩⟩:=D.cocycle.effective (fun x =>
  let ⟨f,e⟩:=eqn_surjective x (D x)
  ⟨f,(D.mem_patch f x).mpr e.symm⟩)
 let frame (f):L.RFrame:=u.frame (p:=Arg.of X.eta) (D.patch_eta f)
 have ratio (f):(frame 1).ratio (frame f)=f:=by
  refine (u.ratio (p:=Arg.of X.eta) (D.patch_eta 1) (D.patch_eta f)).trans ?_
  exact Units.ext ((D.rat_eta 1 f).trans (by rw [div_one]))
 refine ⟨L,frame 1,Cartier.ext (fun x => ?_)⟩
 obtain ⟨f,e⟩:=eqn_surjective x (D x)
 have s:Has D.patch (Arg.of (X.localPt x)) f:=
  (D.patch f).contains_localPt.mpr ((D.mem_patch f x).mpr e.symm)
 have k:(L.germFF x).frame (u.frame s)=frame f:=
  u.naturality (Arg.hom _ _ (X.map_stalkFF x)) s
 rw [div_apply _ (u.frame s),k,ratio,e]
section
def line:LineBundle X:=D.exists_div.choose
def ratFrame:D.line.RFrame:=D.exists_div.choose_spec.choose
lemma div_ratFrame:D.line.div D.ratFrame=D:=D.exists_div.choose_spec.choose_spec
def sectionsLine:D.line.Section ≃ₗ[R] D.sections:=
 (sectionsEquiv D.ratFrame).trans (LinearEquiv.ofEq _ _ (congrArg _ D.div_ratFrame))
lemma sectionsLine_apply (t:D.line.Section):
  (D.sectionsLine t).val=D.ratFrame.coord (t.app X.eta):=rfl
def canonical (h:0≤D):D.line.Section:=
 D.sectionsLine.symm ⟨1,D.one_mem_sections.mpr h⟩
lemma canonical_eta (h:0≤D):
  (D.canonical h).app X.eta=D.ratFrame.val:=by
 apply D.ratFrame.coord.injective
 rw [← sectionsLine_apply,canonical,LinearEquiv.apply_symm_apply]
 exact D.ratFrame.coord_val.symm
lemma canonical_open (h:0≤D) (x):
  x∈(D.canonical h).basicOpen.opens ↔ D x=0:=by
 rw [← Section.basisAt_iff,canonical_eta, ← div_apply_zero,div_ratFrame]
end
end Cartier
end BSD.Common.Sch
end CurveBSD
end
namespace CurveBSD.BSD.P2
open MeasureTheory Common Real Set
variable (F:Level)
namespace Displacement
variable (p q:Profile)
def wave (y:F.Time):ℝ:=
 ∫ x:F.Time,x.R*p.down F x*q.down F (x*y)
lemma wave_integrable (y:F.Time):
  Integrable (fun x:F.Time ↦ x.R*p.down F x*q.down F (x*y)):=by
 obtain ⟨C,h⟩:=q.bounded
 apply (p.integrable_R_down F).mul_bdd (c:=C) ((q.measurable_down F).comp (show Measurable (fun x:F.Time => x*y) by fun_prop)).aestronglyMeasurable
 filter_upwards with x
 exact h _
lemma wave_bounded : ∃ C, ∀ y, |wave F p q y| ≤ C:=by
 obtain ⟨C,h⟩:=q.bounded
 have hi:=(p.integrable_R_down F).abs.mul_const C
 refine ⟨_,fun y ↦ abs_integral_le_integral_abs.trans
  (integral_mono (wave_integrable F p q y).abs hi fun x ↦ ?_)⟩
 dsimp only
 rw [abs_mul]
 exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
variable {p q}
lemma wave_nonneg (hp:0≤p) (hq:0≤q) (y:F.Time):
  0≤wave F p q y:=
 integral_nonneg fun x ↦ mul_nonneg (mul_nonneg x.R_pos.le (hp _)) (hq _)
lemma wave_eq_zero (y:F.Time)
  (h : ∀ x z:TimeAxis,p x≠0 → q z≠0 → z.t≠x.t+y.t):
  wave F p q y=0:=by
 apply integral_eq_zero_of_ae
 filter_upwards with x
 by_cases hx:p.down F x=0
 · simp [hx]
 have:q.down F (x*y)=0:=by
  by_contra hz
  exact h _ _ hx hz rfl
 simp [this]
lemma wave_support (hp:p.Compact) (hq:q.Compact):
  ∃ R, ∀ y:F.Time,R < |y.t| → wave F p q y=0:=by
 obtain ⟨a,ha⟩:=hp
 obtain ⟨b,hb⟩:=hq
 refine ⟨a+b,fun y hy ↦ wave_eq_zero F y fun x z hx hz h ↦ ?_⟩
 exact hy.not_ge ((show |y.t| ≤ |x.t| + |z.t| by
  simpa [h] using abs_add_le (-x.t) z.t).trans (add_le_add (ha x hx) (hb z hz)))
variable (p q) (r:Profile)
lemma wave_add_left (y:F.Time):
  wave F (p+q) r y=wave F p r y+wave F q r y:=by
 simp only [wave,Profile.down_add,mul_add,add_mul]
 exact integral_add (wave_integrable F _ _ y) (wave_integrable F _ _ y)
lemma wave_add_right (y:F.Time):
  wave F p (q+r) y=wave F p q y+wave F p r y:=by
 simp only [wave,Profile.down_add,mul_add]
 exact integral_add (wave_integrable F _ _ y) (wave_integrable F _ _ y)
lemma wave_smul_left (c:ℝ) (y:F.Time):
  wave F (c•p) q y=c*wave F p q y:=by
 simp only [wave,Profile.down_smul,mul_left_comm _ c,mul_assoc c,integral_const_mul]
lemma wave_smul_right (c:ℝ) (y:F.Time):
  wave F p (c•q) y=c*wave F p q y:=by
 simp only [wave,Profile.down_smul,mul_left_comm _ c,integral_const_mul]
variable (a:ℝ)
private lemma down_U (x:F.Time):
  (p.U ⟨a,1⟩).down F x=exp (-a/2)*p.down F (x*⟨-a,1⟩):=by
 simp [Profile.down,Level.liftTime]
 exact congrArg _ (TimeType.ext rfl (by simp))
lemma wave_U_right (y:F.Time):
  wave F p (q.U ⟨a,1⟩) y=exp (-a/2)*wave F p q (y*⟨-a,1⟩):=by
 simp only [wave,down_U,mul_left_comm _ (exp _),mul_assoc,integral_const_mul]
lemma wave_U (y:F.Time):
  wave F (p.U ⟨a,1⟩) (q.U ⟨a,1⟩) y=wave F p q y:=by
 rw [wave, ← integral_mul_left_eq_self _ ⟨a,1⟩]
 have e (x:F.Time):⟨a,1⟩*x*⟨-a,1⟩=x:=
  TimeType.ext (by simp) (by simp)
 refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
 dsimp only
 rw [down_U,e,mul_assoc (⟨a,1⟩:F.Time),down_U,e,TimeType.mul_R]
 have h:(TimeType.mk a (1:F.G)).R*exp (-a/2)*exp (-a/2)=1:=by
  rw [TimeType.R, ← exp_add, ← exp_add,exp_eq_one_iff]
  dsimp; ring
 linear_combination x.R*p.down F x*q.down F (x*y)*h
end Displacement
open Displacement
variable (l:Nat.Primes) (primes:Set Nat.Primes) (J:Set ℕ+) (j:ℕ)
 (p q r:Profile)
section Band
lemma primeBand_eq:
  primeBand F l j p q=log l *
   (frobLaw F l j).expect (fun g ↦ wave F p q ⟨j*log l,g⟩):=rfl
lemma primeBand_U (a:ℝ):
  primeBand F l j (p.U ⟨a,1⟩) (q.U ⟨a,1⟩)=primeBand F l j p q:=by
 simp only [primeBand_eq,wave_U]
lemma primeBand_add_left:
  primeBand F l j (p+q) r=primeBand F l j p r+primeBand F l j q r:=by
 simp only [primeBand_eq,wave_add_left,Law.expect_add,mul_add]
lemma primeBand_add_right:
  primeBand F l j p (q+r)=primeBand F l j p q+primeBand F l j p r:=by
 simp only [primeBand_eq,wave_add_right,Law.expect_add,mul_add]
private lemma expect_mul (L:Common.Law F.G) (c:ℝ) (f:F.G → ℝ):
  L.expect (fun g ↦ c*f g)=c*L.expect f:=
 L.expect_smul c f
lemma primeBand_smul_left (c:ℝ):
  primeBand F l j (c•p) q=c*primeBand F l j p q:=by
 simp only [primeBand_eq,wave_smul_left,expect_mul,mul_left_comm _ c]
lemma primeBand_smul_right (c:ℝ):
  primeBand F l j p (c•q)=c*primeBand F l j p q:=by
 simp only [primeBand_eq,wave_smul_right,expect_mul,mul_left_comm _ c]
variable {p q}
lemma primeBand_nonneg (hp:0≤p) (hq:0≤q):
  0≤primeBand F l j p q:=
 mul_nonneg (P1.log_prime_pos _).le
  (Law.expect_nonneg _ fun _ ↦ wave_nonneg F hp hq _)
variable {F l j}
lemma primeBand_wave_zero (h : ∀ g,wave F p q ⟨j*log l,g⟩=0):
  primeBand F l j p q=0:=by
 simp [primeBand_eq,h]
lemma primeBand_eq_zero
  (h : ∀ x z:TimeAxis,p x≠0 → q z≠0 → z.t≠x.t+j*log l):
  primeBand F l j p q=0:=
 primeBand_wave_zero fun _ ↦ wave_eq_zero F _ h
end Band
lemma primeSum_univ:
  primeSum F l univ p q = ∑' j:ℕ+, (primeBand F l j p q+primeBand F l j q p):=
 tsum_univ (f:=fun j:ℕ+ ↦ primeBand F l j p q+primeBand F l j q p)
lemma primeSum_comm:primeSum F l J p q=primeSum F l J q p:=by
 simp only [primeSum,add_comm]
lemma primeSum_U (a:ℝ):
  primeSum F l J (p.U ⟨a,1⟩) (q.U ⟨a,1⟩)=primeSum F l J p q:=by
 simp only [primeSum,primeBand_U]
lemma primeSum_smul_left (c:ℝ):
  primeSum F l J (c•p) q=c*primeSum F l J p q:=by
 simp only [primeSum,primeBand_smul_left,primeBand_smul_right, ← mul_add,tsum_mul_left]
lemma primePair_comm:
  primePair F primes J p q=primePair F primes J q p:=by
 simp only [primePair,add_comm,primeSum_comm]
lemma primePair_smul_left (c:ℝ):
  primePair F primes J (c•p) q=c*primePair F primes J p q:=by
 simp only [primePair,primeSum_smul_left,tsum_mul_left,Profile.mu_smul,Profile.nu_smul]
 ring
@[simp] lemma primePair_zero_left:primePair F primes J 0 q=0:=by
 simpa using primePair_smul_left F primes J 0 q 0
@[simp] lemma primePair_zero_right:primePair F primes J p 0=0:=by
 rw [primePair_comm,primePair_zero_left]
lemma primePair_U (a:ℝ):
  primePair F primes J (p.U ⟨a,1⟩) (q.U ⟨a,1⟩)=primePair F primes J p q:=by
 simp only [primePair,primeSum_U,Profile.mu_U,Profile.nu_U]
 have h:exp (-a/2)*exp (a/2)=1:=by
  rw [← exp_add,exp_eq_one_iff]; ring
 linear_combination (p.mu*q.nu+q.mu*p.nu)*h
variable {p q r}
lemma primeSum_nonneg (hp:0≤p) (hq:0≤q):
  0≤primeSum F l J p q:=
 tsum_nonneg fun _ ↦ add_nonneg (primeBand_nonneg F l _ hp hq) (primeBand_nonneg F l _ hq hp)
lemma finite_support_primeBand (hp:p.Compact) (hq:q.Compact):
  (Function.support (fun i:Nat.Primes×ℕ+ ↦ primeBand F i.1 i.2 p q)).Finite:=by
 obtain ⟨R,hR⟩:=wave_support F hp hq
 exact (P1.finite_primeTime_le R).subset fun i hi ↦ le_of_not_gt fun h ↦
  hi (primeBand_wave_zero fun _ ↦ hR _ (h.trans_le (le_abs_self (P1.primeTime i))))
lemma summable_primeBand (hp:p.Compact) (hq:q.Compact):
  Summable (fun j:ℕ+ ↦ primeBand F l j p q):=
 (summable_of_hasFiniteSupport (finite_support_primeBand F hp hq)).prod_factor l
lemma hasSum_primeSum (hp:p.Compact) (hq:q.Compact):
  HasSum (fun j:J ↦ primeBand F l j.val p q+primeBand F l j.val q p) (primeSum F l J p q):=
 (((summable_primeBand F l hp hq).add (summable_primeBand F l hq hp)).subtype (· ∈ J)).hasSum
lemma primeSum_add_compl (hp:p.Compact) (hq:q.Compact):
  primeSum F l J p q+primeSum F l Jᶜ p q=primeSum F l univ p q:=by
 rw [primeSum_univ]
 have hs:=(summable_primeBand F l hp hq).add (summable_primeBand F l hq hp)
 exact (hs.subtype (· ∈ J)).tsum_add_tsum_compl (hs.subtype (· ∈ Jᶜ))
lemma primeSum_add_left (hp:p.Compact) (hq:q.Compact) (hr:r.Compact):
  primeSum F l J (p+q) r=primeSum F l J p r+primeSum F l J q r:=by
 unfold primeSum
 rw [← (hasSum_primeSum F l J hp hr).summable.tsum_add
  (hasSum_primeSum F l J hq hr).summable]
 refine tsum_congr fun j ↦ ?_
 rw [primeBand_add_left,primeBand_add_right,add_add_add_comm]
lemma primeSum_eq_zero
  (h : ∀ j∈J,primeBand F l j p q=0∧primeBand F l j q p=0):
  primeSum F l J p q=0:=by
 unfold primeSum
 exact (tsum_congr (g:=fun _ ↦ 0) fun j ↦ by
  rw [(h _ j.prop).1,(h _ j.prop).2,add_zero]).trans tsum_zero
lemma finite_support_primeSum (hp:p.Compact) (hq:q.Compact):
  (Function.support (fun l ↦ primeSum F l J p q)).Finite:=by
 apply (((finite_support_primeBand F hp hq).union
  (finite_support_primeBand F hq hp)).image Prod.fst).subset
 intro l hl
 by_contra h
 apply hl
 apply primeSum_eq_zero
 intro j _
 exact ⟨of_not_not fun hz ↦ h ⟨(l,j), .inl hz,rfl⟩,
  of_not_not fun hz ↦ h ⟨(l,j), .inr hz,rfl⟩⟩
lemma summable_primeSum (hp:p.Compact) (hq:q.Compact):
  Summable (fun l ↦ primeSum F l J p q):=
 summable_of_hasFiniteSupport (finite_support_primeSum F J hp hq)
lemma primePair_add_left (hp:p.Compact) (hq:q.Compact) (hr:r.Compact):
  primePair F primes J (p+q) r=primePair F primes J p r+primePair F primes J q r:=by
 simp only [primePair,Profile.mu_add,Profile.nu_add,primeSum_add_left F _ J hp hq hr]
 rw [Summable.tsum_add]
 · ring
 · exact (summable_primeSum F J hp hr).subtype (· ∈ primes)
 · exact (summable_primeSum F J hq hr).subtype (· ∈ primes)
variable {ι:Type*} {s:Finset ι} {f:ι → Profile}
end P2
namespace H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
namespace Degree
section Flatten
variable {a b:X} {c d:Icc a b}
def flatten:Icc c d ≃o Icc c.val d.val where
 toFun x:=⟨x.val,x.property⟩
 invFun x:=⟨⟨x,c.property.1.trans x.property.1,x.property.2.trans d.property.2⟩,x.property⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_rel_iff':=Iff.rfl
variable (D:Degree X) [Fact (a≤b)] [Fact (c.val≤d.val)]
  (ha:D.Rat a) (hb:D.Rat b) (hc:D.Rat c) (hd:D.Rat d)
lemma iso_flatten:
  ((D.interval ha hb).interval ((interval_rat ..).mpr hc) ((interval_rat ..).mpr hd)).Iso
   (D.interval hc hd) flatten where
 size_eq x:=by
  rw [size_Icc,size_Icc x,size_Icc,size_Icc c]
  change size x.val.val-_=_
  ring
 deg_eq x:=by
  rw [interval_apply,interval_apply,interval_apply,D.interval_val ha hb hc,add_assoc,
   ← WithBot.coe_add]
  have : -D.val a + -(D.val c-D.val a) = -D.val c:=by ring
  rw [this]; rfl
end Flatten
section Transpose
variable {a b c d e:X} (hec:e≤c) (hcb:c⊓b=a) (heb:e⊔b=d) [Fact (c≤d)]
include hec hcb heb
omit hcb [Fact (c≤d)] in
lemma pasted {x:X} (hx:x∈Icc c d):e⊔(x⊓b)=x:=by
 rw [inf_comm, ← sup_inf_assoc_of_le _ (hec.trans hx.1),heb,inf_eq_right.mpr hx.2]
def transpose:Icc c d ≃o Icc a b where
 toFun x:=⟨x.val⊓b,hcb ▸ inf_le_inf x.property.1 le_rfl,inf_le_right⟩
 invFun y:=⟨e⊔y.val,
  ((pasted hec heb (left_mem_Icc.mpr Fact.out)).ge.trans
   (sup_le_sup le_rfl (hcb.le.trans y.property.1))),
  (sup_le_sup le_rfl y.property.2).trans heb.le⟩
 left_inv x:=Subtype.ext (pasted hec heb x.property)
 right_inv y:=Subtype.ext <| by
  change (e⊔y.val)⊓b=_
  rw [sup_comm,sup_inf_assoc_of_le _ y.property.2]
  exact sup_eq_left.mpr (((inf_le_inf hec le_rfl).trans hcb.le).trans y.property.1)
 map_rel_iff' {x y}:=⟨fun h ↦ show x.val≤y.val from
  (pasted hec heb x.property).ge.trans ((sup_le_sup le_rfl (show x.val⊓b≤_ from h)).trans
   (pasted hec heb y.property).le),
  fun h ↦ inf_le_inf (show x.val≤_ from h) le_rfl⟩
omit hcb [Fact (c≤d)] [BoundedOrder X] [MetricSpace X] [LengthLattice X] in
private lemma pasted2 {x:X} (hx:x∈Icc c d):x⊔b=d:=
 le_antisymm (sup_le hx.2 (le_sup_right.trans heb.le))
  (heb.ge.trans (sup_le_sup (hec.trans hx.1) le_rfl))
variable {D:Degree X} (hb:D.Rat b) (he:D.Rat e)
  (h:D.val e+D.val b=D.val (e⊓b)+D.val d)
include hb he h
omit hcb [Fact (c≤d)] in
private lemma pasted_deg {x:X} (hx:x∈Icc c d):
  D (x⊓b)=D x + ↑(D.val b-D.val d):=by
 by_cases hr:D.Rat x
 · rw [← (hr.inf hb).coe, ← hr.coe, ← WithBot.coe_add,WithBot.coe_eq_coe]
   have k:=val_super hr hb
   rw [pasted2 hec heb hx] at k
   have l:=val_super he (hr.inf hb)
   rw [pasted hec heb hx, ← inf_assoc,inf_eq_left.mpr (hec.trans hx.1)] at l
   linarith only [h,k,l]
 · rw [not_not.mp hr,WithBot.bot_add]
   by_contra hm
   exact hr ((pasted hec heb hx) ▸ he.sup hm)
lemma iso_transpose [Fact (a≤b)] (hc:D.Rat c) (hd:D.Rat d) (ha:D.Rat a):
  (D.interval hc hd).Iso (D.interval ha hb) (transpose hec hcb heb) where
 size_eq x:=by
  rw [size_Icc,size_Icc x]
  change size (x.val⊓b)-_=_
  have f:=size_inf_add_size_sup x.val b
  have g:=size_inf_add_size_sup c b
  rw [pasted2 hec heb x.property] at f
  rw [hcb,pasted2 hec heb (left_mem_Icc.mpr Fact.out)] at g
  linarith only [f,g]
 deg_eq x:=by
  rw [interval_apply,interval_apply]
  change D (x.val⊓b)+_=_
  rw [pasted_deg hec heb hb he h x.property,add_assoc, ← WithBot.coe_add]
  have k:=pasted_deg hec heb hb he h (left_mem_Icc.mpr Fact.out)
  rw [hcb, ← ha.coe, ← hc.coe, ← WithBot.coe_add,WithBot.coe_eq_coe] at k
  rw [show D.val b-D.val d + -D.val a = -D.val c by rw [k]; ring]
end Transpose
end Degree
namespace Frame
open Degree
variable {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z}
 [CompleteSpace X] [CompleteSpace Y]
 (F:Frame D E P l r)
include F
lemma val_top:P.val ⊤=D.val ⊤*size (⊤:Y)+size (⊤:X)*E.val ⊤:=by
 rw [← F.l_top,F.val_l D.rat_top]
variable {a b:X} {c d:Y} {u v:Z} [Fact (a≤b)] [Fact (c≤d)] [Fact (u≤v)]
 (ha:D.Rat a) (hb:D.Rat b) (hc:E.Rat c) (hd:E.Rat d)
 (hu:P.Rat u) (hv:P.Rat v)
lemma box {l':Icc a b → Icc u v} {r':Icc c d → Icc u v}
  (e₁:u=l a⊓r d⊔l b⊓r c) (e₂:v=l b⊓r d)
  (el : ∀ x,(l' x).val=u⊔l x⊓r d)
  (er : ∀ y,(r' y).val=u⊔l b⊓r y):
  Frame (D.interval ha hb) (E.interval hc hd) (P.interval hu hv) l' r':=by
 have ab:l a≤l b:=F.l_mono Fact.out
 have:Fact (l a≤l b):=⟨ab⟩
 let C:=F.right a b c
 let K:=F.right a b d
 have G:=(F.restrict ha hb).swap
 have:Fact (C≤K):=⟨G.l_mono Fact.out⟩
 have H:=(G.restrict hc hd).swap
 have hC:P.Rat C:=(F.l_rat ha).sup ((F.l_rat hb).inf (F.r_rat hc))
 have hK:P.Rat K:=(F.l_rat ha).sup ((F.l_rat hb).inf (F.r_rat hd))
 have I:=P.iso_flatten (F.l_rat ha) (F.l_rat hb) hC hK
 have aC:l a≤C:=le_sup_left
 have av:l a⊓v=l a⊓r d:=by rw [e₂, ← inf_assoc,inf_eq_left.mpr ab]
 have Cv:C.val⊓v=u:=by
  change (l a⊔l b⊓r c)⊓v=_
  have:l b⊓r c≤v:=by rw [e₂]; exact inf_le_inf le_rfl (F.r_mono Fact.out)
  rw [e₁,sup_comm,sup_inf_assoc_of_le _ this,av,sup_comm]
 have Kv:l a⊔v=K:=by rw [e₂]; rfl
 have deg:P.val (l a)+P.val v=P.val (l a⊓v)+P.val K:=by
  rw [av, ← Kv,e₂,F.val_rect ha hd,F.val_rect hb hd]
  linarith only [F.right_eq ha hb hd]
 have J:=I.trans (iso_transpose aC Cv Kv hv (F.l_rat ha) deg hC hK hu)
 have au:l a⊔u=C:=by rw [e₁, ← sup_assoc,sup_eq_left.mpr (inf_le_left (a:=l a))]; rfl
 refine H.iso (Iso.refl _) (Iso.refl _) J ?_ ?_
 · intro x
   rw [← OrderIso.eq_symm_apply]
   apply Subtype.ext
   apply Subtype.ext
   change C.val⊔(K.val⊓l x)=l a⊔(l' x).val
   have vx:v⊓l x=l x⊓r d:=by
    rw [inf_comm,e₂, ← inf_assoc,inf_eq_left.mpr (F.l_mono x.property.2)]
   rw [el, ← Kv,sup_inf_assoc_of_le _ (F.l_mono x.property.1),vx, ← sup_assoc,
    sup_eq_left.mpr aC, ← sup_assoc _ u,au]
 · intro y
   rw [← OrderIso.eq_symm_apply]
   apply Subtype.ext
   apply Subtype.ext
   change l a⊔l b⊓r y=l a⊔(r' y).val
   rw [er, ← sup_assoc _ u,au]
   change _=(l a⊔l b⊓r c)⊔_
   rw [sup_assoc,sup_eq_right.mpr (inf_le_inf le_rfl (F.r_mono y.property.1))]
lemma box_iso
  {X':Type*} [Lattice X'] [BoundedOrder X'] [MetricSpace X'] [LengthLattice X']
  {Y':Type*} [Lattice Y'] [BoundedOrder Y'] [MetricSpace Y'] [LengthLattice Y']
  {Z':Type*} [Lattice Z'] [BoundedOrder Z'] [MetricSpace Z'] [LengthLattice Z']
  [CompleteSpace Y']
  {D':Degree X'} {E':Degree Y'} {P':Degree Z'}
  {l':X' → Z'} {r':Y' → Z'}
  {f:X' ≃o Icc a b} {g:Y' ≃o Icc c d} {h:Z' ≃o Icc u v}
  (e₁:u=l a⊓r d⊔l b⊓r c) (e₂:v=l b⊓r d)
  (ef:D'.Iso (D.interval ha hb) f)
  (eg:E'.Iso (E.interval hc hd) g)
  (eh:P'.Iso (P.interval hu hv) h)
  (el : ∀ x,(h (l' x)).val=u⊔l (f x)⊓r d)
  (er : ∀ y,(h (r' y)).val=u⊔l b⊓r (g y)):
  Frame D' E' P' l' r':=by
 refine (F.box (l':=h∘l'∘f.symm) (r':=h∘r'∘g.symm)
  ha hb hc hd hu hv e₁ e₂ ?_ ?_).iso ef.symm eg.symm eh.symm
  (fun _ ↦ h.symm_apply_apply _) (fun _ ↦ h.symm_apply_apply _)
 · intro x; simp [el]
 · intro y; simp [er]
end Frame
end CurveBSD.BSD.H.Bundles
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat
variable {R A:Type u}
 [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
 [SmallCategory A] [Abelian A]
 {F:R ⥤ A}
 {X Y Z X' Y' Z':R}
namespace Cyl
open Functor.LaxMonoidal
variable [MonoidalCategory A] [TensorExact A]
structure Action (T F:R ⥤ A) [F.Monoidal] where
 iso (X Y:R):T.obj X ⊗ F.obj Y ≅ T.obj (X ⊗ Y)
 naturality {X Y X' Y':R} (f:X ⟶ X') (g:Y ⟶ Y'):
  (T.map f ⊗ₘ F.map g) ≫ (iso X' Y').hom=(iso X Y).hom ≫ T.map (f ⊗ₘ g)
 assoc (X Y Z:R):
  (iso X Y).hom ▷ _ ≫ (iso (X ⊗ Y) Z).hom ≫ T.map (α_ X Y Z).hom =
   (α_ _ _ _).hom ≫ _ ◁ μ F Y Z ≫ (iso X (Y ⊗ Z)).hom
 unit (X:R):
  _ ◁ ε F ≫ (iso X (𝟙_ R)).hom ≫ T.map (ρ_ X).hom=(ρ_ (T.obj X)).hom
variable {T:R ⥤ A}
omit [MonoidalCategory A] [TensorExact A] in
private lemma push_top {X Y:A} (f:X ⟶ Y) [Epi f]:Subobject.push f ⊤=⊤:=by
 rw [Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
def Action.cyl [F.Monoidal] (d:Action T F):Cyl T where
 left Y a:=(a.tensor ⊤).push (d.iso _ Y).hom
 left_bot _ _:=by rw [Subobject.bot_tensor,Subobject.push_bot]
 left_top _ _:=by rw [Subobject.tensor_top_top,push_top]
 left_inf _ _ _:=by rw [Subobject.inf_tensor,Subobject.push_inf]
 left_sup _ _ _:=by rw [Subobject.sup_tensor,Subobject.push_sup]
 left_maps g _ _ h:=by
  rw [Subobject.MapsTo, ← Subobject.push_comp, ← d.naturality,Subobject.push_comp,
   Subobject.push_tensor]
  exact Subobject.push_mono _ (Subobject.tensor_mono h le_top)
 left_unit {X} a:=by
  simpa only [Subobject.push_comp,Subobject.push_tensor_whiskerLeft,push_top] using
   ((congrArg (Subobject.push · (a.tensor ⊤)) (d.unit X)).trans
    (Subobject.push_tensor_top_rightUnitor _))
 left_assoc {X} Y Z a:=by
  simpa only [Subobject.push_comp,Subobject.push_tensor_whiskerRight,
   Subobject.push_tensor_associator,Subobject.tensor_top_top,
   Subobject.push_tensor_whiskerLeft,push_top] using
   congrArg (Subobject.push · ((a.tensor ⊤).tensor ⊤)) (d.assoc X Y Z)
section Self
variable (F)
def Action.self [F.Monoidal]:Action F F where
 iso:=Functor.Monoidal.μIso F
 naturality:=μ_natural F
 assoc:=associativity F
 unit X:=(right_unitality F X).symm
variable [SymmetricCategory A] [F.Braided]
def ofBraided:Cyl F:=(Action.self F).cyl
lemma ofBraided_left_eq (Y:R) (a:Subobject (F.obj X)):
  (ofBraided F).left Y a=(a.tensor ⊤).push (μ F X Y):=rfl
lemma ofBraided_right_eq (X:R) (b:Subobject (F.obj Y)):
  (ofBraided F).right X b =
   ((⊤:Subobject (F.obj X)).tensor b).push (μ F X Y):=by
 rw [right,ofBraided_left_eq, ← Subobject.push_comp,Functor.LaxBraided.braided,
  Subobject.push_comp,Subobject.push_tensor_braiding]
lemma ofBraided_left (Y:R) (a:Subobject (F.obj X)):
  (ofBraided F).left Y a=leftCut F Y a:=by
 rw [ofBraided_left_eq,leftCut,Subobject.image_comp,Subobject.tensor_top]
 rfl
lemma ofBraided_right (X:R) (b:Subobject (F.obj Y)):
  (ofBraided F).right X b=rightCut F X b:=by
 rw [ofBraided_right_eq,rightCut,Subobject.image_comp,Subobject.top_tensor]
 rfl
lemma ofBraided_rect (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  (ofBraided F).rect a b=(a.tensor b).push (μ F X Y):=by
 rw [rect,ofBraided_left_eq,ofBraided_right_eq, ← Subobject.push_inf,
  ← Subobject.tensor_eq_inf]
variable [Length A] [Length.Multiplicative A]
lemma size_ofBraided_rect (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  size ((ofBraided F).rect a b)=size a*size b:=by
 rw [ofBraided_rect,size_push_of_mono,size_tensor]
end Self
end Cyl
variable [MonoidalCategory A]
abbrev pref (F:R ⥤ A) (S:A):R ⥤ A where
 obj X:=S ⊗ F.obj X
 map f:=S ◁ F.map f
 map_id X:=by rw [F.map_id,whiskerLeft_id]
 map_comp f g:=by rw [F.map_comp,whiskerLeft_comp]
instance [Preadditive R] [F.Additive] [MonoidalPreadditive A] (S:A):
  (pref F S).Additive:=
 inferInstanceAs (F ⋙ tensorLeft S).Additive
omit [Abelian A] [MonoidalCategory R] [SymmetricCategory R] in
lemma pref_obj (F:R ⥤ A) (S:A) (X:R):
  (pref F S).obj X=S ⊗ F.obj X:=rfl
omit [Abelian A] [MonoidalCategory R] [SymmetricCategory R] in
lemma pref_map (F:R ⥤ A) (S:A) (f:X ⟶ Y):
  (pref F S).map f=S ◁ F.map f:=rfl
namespace Cyl
open Functor.LaxMonoidal
variable (F) (S:A)
section
variable [F.Monoidal]
def prefIso (X Y:R):(S ⊗ F.obj X) ⊗ F.obj Y ≅ S ⊗ F.obj (X ⊗ Y):=
 α_ _ _ _ ≪≫ whiskerLeftIso S (Functor.Monoidal.μIso F X Y)
omit [Abelian A] [SymmetricCategory R] in
lemma prefIso_hom (X Y:R):
  (prefIso F S X Y).hom=(α_ _ _ _).hom ≫ S ◁ μ F X Y:=rfl
def prefAction:Action (pref F S) F where
 iso:=prefIso F S
 naturality f g:=by
  simp only [pref_map,pref_obj,prefIso_hom]
  rw [← id_tensorHom S (F.map f),associator_naturality_assoc,id_tensorHom,
   ← whiskerLeft_comp,μ_natural,whiskerLeft_comp,Category.assoc]
 assoc X Y Z:=by
  simp only [pref_map,pref_obj,prefIso_hom,comp_whiskerRight,Category.assoc]
  rw [associator_naturality_middle_assoc,
   ← whiskerLeft_comp, ← whiskerLeft_comp,associativity]
  simp only [whiskerLeft_comp]
  rw [pentagon_assoc,associator_naturality_right_assoc]
 unit X:=by
  simp only [pref_map,pref_obj,prefIso_hom,Category.assoc]
  rw [associator_naturality_right_assoc,
   ← whiskerLeft_comp, ← whiskerLeft_comp, ← right_unitality, ← rightUnitor_tensor_hom]
end
variable [TensorExact A] [SymmetricCategory A] [F.Braided]
def byObject:Cyl (pref F S):=(prefAction F S).cyl
lemma byObject_left (Y:R) (a:Subobject (S ⊗ F.obj X)):
  (byObject F S).left Y a=(a.tensor ⊤).push (prefIso F S X Y).hom:=rfl
lemma prefIso_push (s:Subobject S) (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  ((s.tensor a).tensor b).push (prefIso F S X Y).hom =
   s.tensor ((ofBraided F).rect a b):=by
 rw [prefIso_hom,Subobject.push_comp,Subobject.push_tensor_associator,
  Subobject.push_tensor_whiskerLeft,ofBraided_rect]
lemma byObject_left_tensor (Y:R) (s:Subobject S) (a:Subobject (F.obj X)):
  (byObject F S).left Y (s.tensor a)=s.tensor (leftCut F Y a):=by
 rw [byObject_left,prefIso_push,rect_top,ofBraided_left]
lemma byObject_right_tensor (X:R) (s:Subobject S) (b:Subobject (F.obj Y)):
  (byObject F S).right X (s.tensor b)=s.tensor (rightCut F X b):=by
 rw [right,byObject_left_tensor,pref_map,Subobject.push_tensor_whiskerLeft,
  ← ofBraided_left,left_braid,ofBraided_right]
lemma byObject_rect_right (a:Subobject (S ⊗ F.obj X)) (b:Subobject (F.obj Y)):
  (byObject F S).rect a ((⊤:Subobject S).tensor b) =
   (a.tensor b).push (prefIso F S X Y).hom:=by
 rw [rect,byObject_left,byObject_right_tensor, ← ofBraided_right, ← top_rect,
  ← prefIso_push, ← Subobject.push_inf,Subobject.tensor_top_top, ← Subobject.tensor_eq_inf]
variable [Length A] [Length.Multiplicative A]
lemma size_byObject_rect_right (a:Subobject (S ⊗ F.obj X)) (b:Subobject (F.obj Y)):
  size ((byObject F S).rect a ((⊤:Subobject S).tensor b))=size a*size b:=by
 rw [byObject_rect_right,size_push_of_mono,size_tensor]
lemma size_byObject_left (Y:R) (a:Subobject (S ⊗ F.obj X)):
  size ((byObject F S).left Y a)=size a*len (F.obj Y):=by
 rw [byObject_left,size_push_of_mono,size_tensor,size_top]
lemma size_byObject_right (X:R) (b:Subobject (S ⊗ F.obj Y)):
  size ((byObject F S).right X b)=len (F.obj X)*size b:=by
 rw [right,size_push_of_mono,size_byObject_left,mul_comm]
end Cyl
end CurveBSD.BSD.H.Bundles
end
section
open Filter
namespace CurveBSD.BSD.H.Gates.Knob
open Filter Topology Spectral
variable (k:Knob)
lemma plus_mono:Monotone k.plus:=by
 intro i j hij
 unfold plus
 gcongr
 exact k.pos.le
lemma minus_mono:Monotone k.minus:=
 fun _ _ e => neg_le_neg (k.plus_mono (neg_le_neg e))
lemma plus_pos (i):0<k.plus i:=Real.exp_pos _
lemma minus_neg (i):k.minus i<0:=neg_neg_of_pos (k.plus_pos _)
lemma gap (i j):0<k.plus i-k.minus j:=
 sub_pos.mpr ((k.minus_neg _).trans (k.plus_pos _))
lemma plus_step (i):k.plus (i+1)≤k.plus i*(1+2*k.h):=by
 unfold plus
 rw [Int.cast_add,Int.cast_one,add_mul,one_mul,Real.exp_add]
 apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
 have h:k.h<1:=by linarith [k.tiny]
 refine (Real.exp_bound_div_one_sub_of_interval k.pos.le h).trans
  ((div_le_iff₀ (sub_pos.mpr h)).mpr ?_)
 nlinarith [k.tiny,k.pos]
lemma minus_step (j):k.minus (j+1)≤k.minus j*(1-k.h):=by
 unfold minus plus
 simp only [Int.cast_neg,Int.cast_add,Int.cast_one]
 rw [show -(↑j+1)*k.h = -↑j*k.h + -k.h by ring,
  Real.exp_add,neg_mul _ (1-k.h)]
 exact neg_le_neg (mul_le_mul_of_nonneg_left
  (by linarith [Real.add_one_le_exp (-k.h)]) (Real.exp_pos _).le)
lemma low_geom {I:Band} {i j} {x y r}
  (hx:0≤x) (hy:0≤y) (hs:r=x+y)
  (hr:r∈Set.Icc I.a I.b) (hl:x≤(k.mid I).a):
  k.plus (i+1)*x+k.minus (j+1)*y≤k.slope i j*r:=by
 have e:x≤(k.t-2*k.h)*r:=
  hl.trans (mul_le_mul (by linarith [k.pos]) hr.1 I.pos.le (by linarith [k.tiny,k.left]))
 let D:=2*k.h*(k.plus i-k.minus j)
 have a:k.plus (i+1)≤k.plus i+D:=
  (k.plus_step i).trans (by
   dsimp [D]; linarith [mul_neg_of_pos_of_neg k.pos (k.minus_neg j)])
 have b:k.minus (j+1)≤k.minus j+D:=
  (k.minus_step j).trans (by
   dsimp [D]; linarith [mul_pos k.pos (k.plus_pos i),
    mul_neg_of_pos_of_neg k.pos (k.minus_neg j)])
 refine (add_le_add (mul_le_mul_of_nonneg_right a hx)
  (mul_le_mul_of_nonneg_right b hy)).trans ?_
 subst r
 dsimp [D,slope]
 linarith only [mul_le_mul_of_nonneg_left e (k.gap i j).le]
lemma high_geom {I i j} {x y r} (hI:Thin k.h I)
  (hs:r=x+y) (hr:r∈Set.Icc I.a I.b) (hh:(k.mid I).b≤x):
  k.slope i j*r+(k.plus i-k.minus j)*(k.h*I.a)≤k.plus i*x+k.minus j*y:=by
 have e:k.t*r+k.h*I.a≤x:=by
  refine (add_le_add (mul_le_mul_of_nonneg_left (hr.2.trans hI)
   (show 0≤k.t by linarith [k.left])) le_rfl).trans (le_trans ?_ hh)
  dsimp [mid]
  linarith only [mul_nonneg (show 0≤9-k.t by linarith [k.right])
   (mul_pos k.pos I.pos).le]
 subst r
 unfold slope
 linarith only [mul_le_mul_of_nonneg_left e (k.gap i j).le]
lemma pair_mid_freq {I} {x y r} (hI:Thin k.h I)
  (hs:r=x+y) (hr:r∈Set.Icc I.a I.b)
  (hm:x∈Set.Icc (k.mid I).a (k.mid I).b):
  (k.other I).a<y∧y<(k.other I).b:=by
 obtain ⟨a,b⟩:=hm
 have lo:=hr.1
 have hi:=hr.2.trans hI
 dsimp [mid] at a b
 dsimp [other]
 constructor <;> linarith [mul_pos k.pos I.pos]
variable {R:Type} [CommRing R] [Spectra R] [Spectral R]
variable {I:Band} {l:Line} {i j:ℤ} {x y:R}
lemma pair_low
  (hx:Zone l x (k.plus i) (k.plus (i+1)))
  (hy:Zone l y (k.minus j) (k.minus (j+1)))
  {δ} (hd:0<δ):
  listen I (up l (k.slope i j) δ (lo (k.mid I).a x*y))=0:=by
 refine listen_up_zero hd ?_
 intro z hz hr
 obtain ⟨u,w,a,b,s⟩:=live_mul hz
 obtain ⟨a,h⟩:=live_lo a
 obtain ⟨_,es,-,p⟩:=hx.real a rfl
 obtain ⟨_,et,-,q⟩:=hy.real b rfl
 rw [s.s_eq l rfl _ _ es et,EReal.coe_lt_coe_iff]
 exact ((add_le_add p q).trans (k.low_geom (live_nonneg a) (live_nonneg b)
  s.r_eq hr h)).trans_lt (lt_add_of_pos_right _ hd)
lemma pair_high (hI:Thin k.h I)
  (hx:Zone l x (k.plus i) (k.plus (i+1)))
  (hy:Zone l y (k.minus j) (k.minus (j+1))):
  ∀ᶠ δ in 𝓝[>] 0,
   listen I (up l (k.slope i j) δ (upper (k.mid I).b x*y)) =
    listen I (upper (k.mid I).b x*y):=by
 filter_upwards [Ioo_mem_nhdsGT (mul_pos (k.gap i j)
  (mul_pos k.pos I.pos))] with δ hd
 refine listen_up_full hd.1 ?_
 intro z hz hr
 obtain ⟨u,w,a,b,s⟩:=live_mul hz
 obtain ⟨a,h⟩:=live_upper a
 obtain ⟨_,es,p,-⟩:=hx.real a rfl
 obtain ⟨_,et,q,-⟩:=hy.real b rfl
 rw [s.s_eq l rfl _ _ es et,EReal.coe_lt_coe_iff]
 exact (add_lt_add_right hd.2 _).trans_le
  ((k.high_geom hI s.r_eq hr h).trans (add_le_add p q))
lemma pair_middle (hI:Thin k.h I) (x y:R):
  listen I (listen (k.mid I) x*y) =
   listen I (listen (k.mid I) x*listen (k.other I) y):=by
 rw [← sub_eq_zero, ← map_sub, ← mul_sub]
 refine listen_eq_zero compat_empty ?_
 intro z hz hr
 obtain ⟨u,w,a,b,s⟩:=live_mul hz
 obtain ⟨p,q⟩:=k.pair_mid_freq hI s.r_eq hr (live_listen a).2
 exact (live_rest b).2.elim p.not_ge q.not_ge
lemma pair_formula (hI:Thin k.h I)
  (hx:Zone l x (k.plus i) (k.plus (i+1)))
  (hy:Zone l y (k.minus j) (k.minus (j+1))):
  ∀ᶠ δ in 𝓝[>] 0,
   listen I (up l (k.slope i j) δ (x*y)) =
   listen I (upper (k.mid I).b x*y) +
   listen I (up l (k.slope i j) δ (listen (k.mid I) x*listen (k.other I) y)):=by
 filter_upwards [k.pair_high hI hx hy,self_mem_nhdsWithin] with δ h hd
 have e:x=upper (k.mid I).b x+lo (k.mid I).a x+listen (k.mid I) x:=by
  rw [upper_apply,listen_apply]
  abel
 nth_rw 1 [e]
 rw [add_mul,add_mul,map_add,map_add,map_add,map_add,h,k.pair_low hx hy hd,add_zero,
  listen_up,k.pair_middle hI,← listen_up]
omit [Spectra R] [Spectral R] in
private lemma evsum {ι α:Type*} {s:Finset ι} {r:Filter α} {f g:ι → α → R}
  (h : ∀ i∈s, ∀ᶠ a in r,f i a=g i a):
  ∀ᶠ a in r, ∑ i∈s,f i a = ∑ i∈s,g i a:=
 ((eventually_all_finset s).mpr h).mono fun _ hh => Finset.sum_congr rfl hh
variable {F G:ℤ → R} {n:ℕ} {S T:ℝ}
def uppers (l:Line) (F G:ℤ → R) (I:Band) (n:ℕ) (δ:ℝ):=
 ∑ i∈bins n, ∑ j∈bins n,listen I (up l (k.slope i j) δ (F i*G j))
lemma piece_formula (hI:Thin k.h I)
  (hf:Sliced l k.plus n S x F)
  (hg:Sliced l k.minus n T y G)
  (hx:Zone l x (k.plus (-n)) (k.plus n))
  (hy:Zone l y (k.minus (-n)) (k.minus n)):
  ∀ᶠ δ in 𝓝[>] 0,k.uppers l F G I n δ =
   listen I (upper (k.mid I).b x*y) +
   listen I (k.core l (n,δ) (listen (k.mid I) x) (listen (k.other I) y)):=by
 have sum:listen I (upper (k.mid I).b x*y) =
   ∑ i∈bins n, ∑ j∈bins n,listen I (upper (k.mid I).b (F i)*G j):=by
  rw [← hf.sum, ← hg.sum,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum]
 simp only [uppers,sum,core,map_sum,← Finset.sum_add_distrib]
 refine evsum fun i _ => evsum fun j _ => ?_
 filter_upwards [k.pair_formula hI (hf.cell k.plus_mono hx i)
  (hg.cell k.minus_mono hy j),hf.proj (k.mid I) i,hg.proj (k.other I) j]
  with δ e f g
 rw [e,f,g]
omit [Spectral R] in
lemma uppers_expand
  (hf:Sliced l k.plus n S x F)
  (hg:Sliced l k.minus n T y G)
  {m} (hm : n ≤ m) (I : Band) (δ) :
  k.uppers l F G I n δ=k.uppers l F G I m δ:=by
 have sub:bins n⊆bins m:=by
  intro i hi
  rw [mem_bins] at *
  omega
 unfold uppers
 rw [Finset.sum_subset sub]
 · refine Finset.sum_congr rfl fun i _ => Finset.sum_subset sub fun j _ hj => ?_
   simp [hg.zero hj]
 · intro i _ hi
   simp [hf.zero hi]
lemma listen_of_cuts
  {H:ℤ → ℤ → R} {U}
  (hh : ∀ i∈bins n, ∀ j∈bins n,CutPair l (k.slope i j) U
   (F i*G j) (H i j) (F i*G j-H i j))
  (I:Band):
  ∀ᶠ δ in 𝓝[>] 0,listen I (∑ i∈bins n, ∑ j∈bins n,H i j) =
   k.uppers l F G I n δ:=by
 simp only [map_sum,uppers]
 refine evsum fun i hi => evsum fun j hj => ?_
 filter_upwards [(hh i hi j hj).eventually_listen I] with δ e
 rw [listen_up,e.1]
def SameLine (l:Line) (x y z:R):=
 ∀ I,Thin k.h I → ∀ᶠ c in cues,listen I z =
  listen I (upper (k.mid I).b x*y) +
  listen I (k.core l c (listen (k.mid I) x) (listen (k.other I) y))
lemma same_of_cuts (hn:0<n) (hS:0≤S) (hT:0≤T)
  (hf:Sliced l k.plus n S x F)
  (hg:Sliced l k.minus n T y G)
  (hx:Zone l x (k.plus (-n)+1/S) (k.plus n-1/S))
  (hy:Zone l y (k.minus (-n)+1/T) (k.minus n-1/T))
  {H:ℤ → ℤ → R} {U}
  (hh : ∀ i∈bins n, ∀ j∈bins n,CutPair l (k.slope i j) U
   (F i*G j) (H i j) (F i*G j-H i j)):
  k.SameLine l x y (∑ i∈bins n, ∑ j∈bins n,H i j):=by
 intro I hI
 refine eventually_curry_iff.mpr ?_
 filter_upwards [eventually_ge_atTop n] with m hm
 have mn : (n:ℤ) ≤ m := by exact_mod_cast hm
 have zx:Zone l x (k.plus (-m)) (k.plus m):=
  hx.mono ((k.plus_mono (neg_le_neg mn)).trans
   (le_add_of_nonneg_right (one_div_nonneg.mpr hS)))
   ((sub_le_self _ (one_div_nonneg.mpr hS)).trans (k.plus_mono mn))
 have zy:Zone l y (k.minus (-m)) (k.minus m):=
  hy.mono ((k.minus_mono (neg_le_neg mn)).trans
   (le_add_of_nonneg_right (one_div_nonneg.mpr hT)))
   ((sub_le_self _ (one_div_nonneg.mpr hT)).trans (k.minus_mono mn))
 filter_upwards [k.listen_of_cuts hh I,k.piece_formula hI
  (hf.expand hn k.plus_mono hx hm) (hg.expand hn k.minus_mono hy hm) zx zy]
  with δ e f
 rw [e,k.uppers_expand hf hg hm,f]
end CurveBSD.BSD.H.Gates.Knob
end
section
open Filter
namespace CurveBSD.BSD.H.Gates
namespace Knob
open Filter
variable (k:Knob)
variable {W:Type} [CommRing W] [Shop W] {M:Clock W} {d:ℕ}
lemma truncation (hk:1/M d≤k.h):
  ∃ n:ℕ,0<n∧(2:ℝ)*n≤M (d+1) ∧
   ∀ i>d,k.plus (-n)+1/M i≤1/M d∧M d≤k.plus n-1/M i:=by
 let n := ⌈M d^3⌉₊
 have mp:=M.pos d
 have pn:0<M d^3:=pow_pos mp _
 refine ⟨n,Nat.ceil_pos.mpr pn, ?_, ?_⟩
 · calc
    _≤4*M d^3:=by
     linarith [one_le_pow₀ (n:=3) (M.one d),Nat.ceil_lt_add_one pn.le]
    _≤M d^4:=by
     rw [pow_succ' _ 3]
     exact mul_le_mul_of_nonneg_right (by linarith [M.huge d]) pn.le
    _≤_:=M.step (by omega) (by decide)
 intro i hi
 have a:2*M d≤(n:ℝ)*k.h:=
  calc
   _≤M d^2:=by rw [sq]; exact mul_le_mul_of_nonneg_right (M.two d) mp.le
   _=M d^3*(1/M d):=by field_simp
   _≤_:=mul_le_mul (Nat.le_ceil _) hk (by positivity) (Nat.cast_nonneg _)
 have b:2*M d≤k.plus n:=by
  rw [plus,Int.cast_natCast]; linarith [Real.add_one_le_exp ((n:ℝ)*k.h)]
 constructor
 · rw [show k.plus (-n)=1/k.plus n by simp [plus,neg_mul,Real.exp_neg]]
   have p:0<2*M d:=by positivity
   refine (add_le_add (one_div_le_one_div_of_le p b)
    (one_div_le_one_div_of_le p (M.step_two hi))).trans ?_
   exact le_of_eq (by field_simp; norm_num)
 · linarith [one_div_le_one_div_of_le zero_lt_one (M.one i),M.one d]
variable {B C:ℝ} {x y:W}
private lemma runGrid (l:Line) {F G:ℤ → W} {n:ℕ}
  (hf : ∀ i,M.Fits d (F i) B) (hg : ∀ j,M.Fits d (G j) C)
  (hc:(bins n).card≤M d):
  M.Run d (d+3) (fun u => ∃ H:ℤ → ℤ → W,
   (∀ i∈bins n, ∀ j∈bins n,M.Fits (d+3) (H i j) (B*C)) ∧
   ∀ t∈u, ∀ i∈bins n, ∀ j∈bins n,
    CutPair l (k.slope i j) (M (d+3)) (t (F i)*t (G j))
     (t (H i j)) (t (F i)*t (G j)-t (H i j))):=by
 have p (i j):=((hf i).mul (hg j) (show d<d+2 by omega)).high
  l (k.slope i j) (show d+2<d+3 by omega)
 have q (i):=Clock.Run.finset (i:=d+1) (bins n) (fun j _ => p i j)
  (by omega) (by omega) (hc.trans (M.mono (by omega)))
 refine (Clock.Run.finset (bins n) (fun i _ => q i) (by omega) (by omega) hc).map ?_
 intro u hu
 have ex (i) (hi:i∈bins n) (j) (hj:j∈bins n):
   ∃ z,M.Fits (d+3) z (B*C) ∧ ∀ t∈u,CutPair l (k.slope i j) (M (d+3))
    (t (F i)*t (G j)) (t z) (t (F i)*t (G j)-t z):=by
  obtain ⟨_,e,h⟩:=hu i hi
  obtain ⟨_,e',z,f,c⟩:=h j hj
  exact ⟨_,f,fun t ht => by simpa using c t (e' (e ht))⟩
 choose! H f c using ex
 exact ⟨_,f,fun t ht i hi j hj => c i hi j hj t ht⟩
lemma runLine (hk:1/M d≤k.h) (l:Line)
  (hx:M.Fits d x B) (hy:M.Fits d y C):
  M.Run d (d+8) (fun u => ∃ z,M.Fits (d+8) z (B*C) ∧
   ∀ t∈u,Zone l (t x) (1/M d) (M d) → Zone l (t y) (-M d) (-(1/M d)) →
    k.SameLine l (t x) (t y) (t z)):=by
 obtain ⟨n,hn,hc,tr⟩:=k.truncation hk
 have hc':(n:ℝ)≤M (d+1):=by linarith
 have card {i} (h : d+1 ≤ i) : (bins n).card ≤ M i := by
  simpa using hc.trans (M.mono h)
 refine Clock.Run.before ?_ (show d≤d+1 by omega)
 refine ((hx.mono (by omega)).slice (j:=d+2) l k.plus hn hc' (by omega)).bind ?_
 rintro u ⟨F,f,c⟩
 refine ((hy.mono (by omega)).slice (j:=d+3) l k.minus hn
  (hc'.trans (M.mono (by omega))) (by omega)).bind ?_
 rintro v ⟨G,g,c'⟩
 refine (k.runGrid l (fun i => (f i).mono (by omega)) g (card (by omega))).bind ?_
 rintro w ⟨H,h,c''⟩
 refine .pure (by omega)
  ⟨∑ i∈bins n, ∑ j∈bins n,H i j, ?_, ?_⟩
 · have ne:(bins n).Nonempty:=⟨0,mem_bins.mpr (by omega)⟩
   refine Clock.Fits.sum' (i:=d+7) ?_ (by omega) (card (by omega)) ne
   exact fun i hi => .sum' (h i hi) (by omega) (card (by omega)) ne
 · rintro t ⟨a,b,ct,-⟩ zx zy
   obtain ⟨lm,rm⟩:=tr (d+2) (by omega)
   simp only [map_sum]
   refine k.same_of_cuts hn (M.nn _) (M.nn _) (c t a) (c' t b) (zx.mono lm rm)
    ?_ (c'' t ct)
   obtain ⟨ll,rr⟩:=tr (d+3) (by omega)
   rw [minus,neg_neg,minus]
   exact zy.mono (by linarith only [rr]) (by linarith only [ll])
lemma assemble {R:Type} [CommRing R] [Spectra R] [Spectral R]
  {x y:R} {F:Bool → R} {G H:Bool → Bool → R} {S T}
  (hf:Signed first S x F)
  (hg : ∀ p,Signed (next p) T y (G p))
  (hh : ∀ p q,k.SameLine (both p q) (F p) (G p q) (H p q)):
  k.Selects x y (∑ p, ∑ q,H p q):=by
 intro I hI
 filter_upwards [eventually_all.mpr fun p => eventually_all.mpr fun q => hh p q I hI,
  eventually_all.mpr fun p => cues_small (hf.proj (k.mid I) p),
  eventually_all.mpr fun p => eventually_all.mpr fun q =>
   cues_small ((hg p).proj (k.other I) q)] with c eh ef eg
 simp only [map_sum,eh,ef,eg,Finset.sum_add_distrib]
 simp only [← map_sum,← Finset.mul_sum,fun p => (hg p).sum,← Finset.sum_mul,
  hf.sum,kernel,heart,map_add]
lemma run (hk:1/M d≤k.h) (hx:M.Fits d x B) (hy:M.Fits d y C):
  M.Run d (d+14) (fun u => ∃ z,M.Fits (d+14) z (B*C) ∧
   ∀ t∈u,k.Selects (t x) (t y) (t z)):=by
 have cb (i):Fintype.card Bool≤M i:=by simpa using M.two i
 refine (hx.sign first (show d<d+1 by omega)).bind ?_
 rintro u ⟨F,f,c⟩
 refine (Clock.Run.many (fun p => (hy.mono (show d≤d+2 by omega)).sign
  (next p) (show d+2<d+3 by omega)) (by omega) (by omega) (cb _)).bind ?_
 intro v hv
 choose v' ev G g c' using hv
 have hk':1/M (d+4)≤k.h:=
  (one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))).trans hk
 have buy (s:Bool×Bool):=k.runLine hk' (both s.1 s.2)
  ((f s.1).mono (by omega)) ((g s.1 s.2).mono (by omega))
 have card:Fintype.card (Bool×Bool)≤M (d+3):=by
  exact le_trans (by norm_num) (M.huge _)
 refine (Clock.Run.many buy (by omega) (by omega) card).bind ?_
 intro w hw
 choose w' ew H h c'' using hw
 refine .pure (by omega) ⟨∑ p, ∑ q,H (p,q), ?_, ?_⟩
 · refine .total (i:=d+13) (fun p => .total (fun q => h (p,q)) (by omega) (cb _))
    (by omega) (cb _)
 · rintro t ⟨tu,tv,tw,-⟩
   simp only [map_sum]
   have cf:=(c t tu).mono (M.mono (show d+1≤d+4 by omega))
   have cg (p):=(c' p t (ev p tv)).mono (M.mono (show d+3≤d+4 by omega))
   refine k.assemble cf cg fun p q =>
    c'' (p,q) t (ew _ tw) (cf.plus p q) ?_
   exact Signed.minus (l:=first.dir p) (cg p) q
end Knob
end CurveBSD.BSD.H.Gates
end
section
open Filter
namespace CurveBSD.BSD.H.Gates.Knob
open Filter
namespace Selects
variable {R:Type} [CommRing R] [Spectra R] {k:Knob}
variable {x x' y y' z z':R}
lemma add_left (h:k.Selects x y z) (h':k.Selects x' y z'):
  k.Selects (x+x') y (z+z'):=by
 intro I hi
 filter_upwards [h I hi,h' I hi] with c a b
 rw [(k.lace I c).add_left,map_add,map_add,a,b]
lemma add_right (h:k.Selects x y z) (h':k.Selects x y' z'):
  k.Selects x (y+y') (z+z'):=by
 intro I hi
 filter_upwards [h I hi,h' I hi] with c a b
 rw [(k.lace I c).add_right,map_add,map_add,a,b]
lemma scale_left (h:k.Selects x y z) (n:ℕ):
  k.Selects ((n:R)*x) y ((n:R)*z):=by
 induction n with
 | zero =>
   intro I _
   exact Eventually.of_forall fun c => by simp [(k.lace I c).zero_left]
 | succ n ih => simpa [add_mul] using ih.add_left h
lemma scale_right (h:k.Selects x y z) (n:ℕ):
  k.Selects x ((n:R)*y) ((n:R)*z):=by
 induction n with
 | zero =>
   intro I _
   exact Eventually.of_forall fun c => by simp [(k.lace I c).zero_right]
 | succ n ih => simpa [add_mul] using ih.add_right h
end Selects
variable (k:Knob) {W:Type} [CommRing W] [Shop W]
variable {N B C:ℝ} {x y:W}
def headExp:ℕ:=100^14
lemma offer_head (hN:base W≤N) (hk:1/N≤k.h)
  (hx:Small x (base W)) (hy:Small y (base W)):
  Offers N (N^headExp) (fun t z => k.Selects (t x) (t y) (t z)):=by
 let M:=Clock.start N hN
 have p:M 0=N:=Clock.start_zero ..
 have nom:M.Nom 0 1:=⟨le_rfl,by simpa using M.nn 0⟩
 have a:base W≤1*M 0:=by rwa [p,one_mul]
 have run:=k.run (M:=M) (d:=0) (by rwa [p])
  ⟨nom,hx.mono a⟩ ⟨nom,hy.mono a⟩
 have b:=run.buys
 rw [p,one_mul] at b
 refine b.map ?_
 rintro u ⟨z,f,d⟩
 have s:=f.small
 rw [one_mul] at s
 exact ⟨z,s,d⟩
variable [Digits W]
lemma offer_right (hN:base W≤N) (hk:1/N≤k.h)
  (hx:Small x (base W)) (hC:1≤C) (hy:Small y C):
  Offers N (C*N^(Boost.bump headExp)) (fun t z => k.Selects (t x) (t y) (t z)):=by
 rw [← mul_one C]
 refine Boost.scale _ hN zero_le_one (fun y t z => k.Selects (t x) (t y) (t z)) ?_ ?_ hC hy
 · intro n t _ _ _ _ h h'
   simpa using (h.scale_right n).add_right h'
 · intro M hm _ hs
   rw [one_mul]
   have pos:0<N:=lt_of_lt_of_le (by norm_num) (Shop.base_ge.trans hN)
   exact k.offer_head (hN.trans hm) ((one_div_le_one_div_of_le pos hm).trans hk) hx hs
def exponent:=Boost.bump (Boost.bump headExp)
lemma offer (hN:base W≤N) (hk:1/N≤k.h)
  (hB:1≤B) (hx:Small x B)
  (hC:1≤C) (hy:Small y C):
  Offers N (B*C*N^exponent) (fun t z => k.Selects (t x) (t y) (t z)):=by
 refine Boost.scale _ hN (zero_le_one.trans hC)
  (fun x t z => k.Selects (t x) (t y) (t z)) ?_ ?_ hB hx
 · intro n t _ _ _ _ h h'
   simpa using (h.scale_left n).add_left h'
 · intro M hm _ hs
   have pos:0<N:=lt_of_lt_of_le (by norm_num) (Shop.base_ge.trans hN)
   exact k.offer_right (hN.trans hm) ((one_div_le_one_div_of_le pos hm).trans hk)
    hs hC hy
end CurveBSD.BSD.H.Gates.Knob
end
end
namespace CurveBSD
open OrderDual Set
namespace BSD.SharedCat
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
lemma size_sup_indep_eq {ι:Type*} {s:Finset ι} {f:ι → X} (h:s.SupIndep f):
  size (s.sup f) = ∑ i∈s,size (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   have hs:=Finset.subset_insert i s
   rw [Finset.sup_insert,Finset.sum_insert hi, ← ih (h.subset hs),
    ← size_inf_add_size_sup,(h hs (Finset.mem_insert_self ..) hi).eq_bot,size_bot,zero_add]
end BSD.SharedCat
namespace BSD.P2.Tape
open H SharedCat Film
variable {A:Arith} [Shifts A] (T:Tape A) [T.Good]
 {a w:ℝ} {F:Level} {p:Nat.Primes} {D:ℝ} {d:Depth A} {ι:Type}
private lemma indep_tests (hd:d≤A.shiftP p D)
  (s:Finset ι) (B:ι → FreqBox) (t:ι → Tint)
  (hw : ∀ i∈s,(B i).Active p w)
  (ht : ∀ i∈s, ∀ r⊆s,i∉r → PeriodTest p (B i) r (t i) B t):
  s.SupIndep (fun i => toDual (d.spec (T.cut w ((B i).pole (t i))))):=by
 classical
 let k:=fun i => T.cut w ((B i).pole (t i))
 have rk i:Rational (k i):=T.rational_cut _ (FreqBox.pole_nonneg _ _)
 have rat (r:Finset ι):Rational (r.inf k):=by
  induction r using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact rational_top _
  | insert _ _ _ ih => rw [Finset.inf_insert]; exact (rk _).inf ih
 intro r hr i hi h
 rcases r.eq_empty_or_nonempty with rfl|hne
 · simp
 rw [disjoint_iff]
 change d.spec (k i)⊔r.inf (fun j => d.spec (k j))=⊤
 have hspan:=Depth.sup_spec_eq_top_of_le hd
  (T.spec_span (ht i hi r hr h) hne (hw i hi) D)
 rw [Finset.inf'_eq_inf] at hspan
 refine top_unique (hspan.symm.trans_le (sup_le_sup le_rfl (Finset.le_inf ?_)))
 exact fun j hj => d.spec_mono (rat _) (rk _) (Finset.inf_le hj)
lemma periodPack (hu:F.Unram p) (hd:d≤A.shiftP p D)
  (ha:0≤a) (hw:a*logPeriod p≤w)
  (s:Finset ι) (I:ι → Stripe F) (x:ℝ)
  (hx : ∀ i∈s,(I i).band⊆Ico x (x+logPeriod p))
  (h:(s:Set ι).Pairwise (fun i j => Disjoint (I i).band (I j).band ∨
   ((I i).band=(I j).band∧(I i).g≠(I j).g))):
  s.SupIndep (fun i => toDual (d.spec (T.K w (I i) a))):=by
 classical
 rcases ha.eq_or_lt with rfl | ha
 · intro r hr i hi _
   simp
 let b i:=(I i).box ha
 let t:=s.image b
 let r B:=s.filter (fun i => b i=B)
 let g i:=(I i).g
 have rows:t.biUnion r=s:=by
  ext i
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨_,_,hi⟩ => (Finset.mem_filter.mp hi).1,
   fun hi => ⟨_,Finset.mem_image_of_mem b hi,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩⟩
 have band B (hB:B∈t):B.band⊆Ico x (x+logPeriod p):=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hB; exact hx i hi
 have high B (hB:B∈t):B.h=a:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hB; rfl
 have disj:(t:Set FreqBox).PairwiseDisjoint FreqBox.band:=by
  intro B hB C hC ne
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hC
  rcases h hi hj (ne∘congrArg b) with hd | ⟨he,_⟩
  · exact hd
  · obtain ⟨ex,ey⟩:=FreqBox.band_eq.mp (show (b i).band=(b j).band from he)
    exact (ne (FreqBox.ext ex ey rfl)).elim
 have act B (hB:B∈t):B.Active p w:=by rwa [FreqBox.Active,high B hB]
 have rowsIndep:=T.indep_tests hd t id (fun _ => .all) act <| by
  intro B hB u hs hn
  exact .period x id (band _ hB) (fun _ hi => band _ (hs hi))
   (fun _ hi => (high _ (hs hi)).trans (high _ hB).symm)
   (fun _ hi => disj hB (hs hi) (ne_of_mem_of_not_mem hi hn).symm)
   (fun _ hi _ hj => disj (hs hi) (hs hj))
 rw [← rows]
 change (t.biUnion r).SupIndep (fun i =>
  toDual (d.spec (T.cut w ((b i).pole (.single F (g i))))))
 refine Finset.SupIndep.biUnion (rowsIndep.mono ?_) ?_
 · intro B _
   refine Finset.sup_le fun i hi => ?_
   obtain ⟨_,rfl⟩:=Finset.mem_filter.mp hi
   exact T.spec_cut_antitone d w ((b i).pole_nonneg _) ((b i).pole_le_all _)
 · intro B hB
   have inj:InjOn g (r B):=by
    intro i hi j hj e
    obtain ⟨hi,ei⟩:=Finset.mem_filter.mp hi
    obtain ⟨hj,ej⟩:=Finset.mem_filter.mp hj
    by_contra hij
    have dd:Disjoint (b i).band (b j).band:=
     (h hi hj hij).resolve_right (fun he => he.2 e)
    rw [ei,ej] at dd
    exact B.band_nonempty.ne_empty (by simpa using dd)
   have ok:=T.indep_tests hd (r B) (fun _ => B)
    (fun i => .single F (g i)) (fun _ _ => act B hB)
    (fun i hi _ hs hn => .colors F hu _ _ (fun _ hj =>
     inj.ne hi (hs hj) (ne_of_mem_of_not_mem hj hn).symm) (inj.mono hs))
   refine ok.mono fun i hi => ?_
   rw [(Finset.mem_filter.mp hi).2]
end BSD.P2.Tape
end CurveBSD
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Tape
open H SharedCat Film
namespace Rest
open CategoryTheory CategoryTheory Real Set OrderDual
variable {A:Arith} {T:Tape A}
variable {σ:Shift A} {D w:ℝ} {p:Nat.Primes} {F:Level}
variable {I J:Stripe F} {H a b η l t:ℝ}
private structure Fill (x y:ℝ) (s:Finset (Stripe F)):Prop where
 bounds : ∀ J∈s,x≤J.x∧J.y≤y
 sum : ∑ J∈s,J.κ=y-x
 sep:(s:Set (Stripe F)).Pairwise (fun J K =>
  Disjoint J.band K.band∨(J.band=K.band∧J.g≠K.g))
private lemma one_band (I:Stripe F) : ∃ s,I∈s∧Fill I.x I.y s:=by
 classical
 let:=Fintype.ofFinite F.G
 let k (g:F.G):Stripe F:={I with g}
 refine ⟨Finset.univ.image k,Finset.mem_image.mpr ⟨I.g,Finset.mem_univ _,rfl⟩,
  ⟨?_,?_,?_⟩⟩
 · intro J hJ
   obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hJ
   exact ⟨le_rfl,le_rfl⟩
 · rw [Finset.sum_image (fun _ _ _ _ h => congrArg Stripe.g h)]
   change ∑ _:F.G,(I.y-I.x)/(F.degree:ℝ)=_
   rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card,F.card_G]
   exact mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')
 · intro J hJ K hK h
   obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hJ
   obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hK
   exact Or.inr ⟨rfl,fun h' => h (congrArg k h')⟩
private lemma fill (I:Stripe F) (p):
  ∃ s,I∈s∧Fill I.x (I.x+logPeriod p) s:=by
 classical
 suffices ∀ n:ℕ, ∀ y,I.y≤y → y≤I.y+n/(2:ℝ) →
   ∃ s,I∈s∧Fill I.x y s by
  obtain ⟨n,hn⟩:=exists_nat_gt (2*logPeriod p)
  apply this n
  · linarith only [lt_logPeriod p,I.len_le]
  · linarith only [hn,I.xy]
 intro n
 induction n with
 | zero =>
   intro y hy hy'
   rw [le_antisymm (by simpa using hy') hy]
   exact one_band I
 | succ n ih =>
   intro y hy hy'
   let z:=I.y+n/(2:ℝ)
   rcases le_or_gt y z with e|e
   · exact ih y hy e
   have h:I.y≤z:=le_add_of_nonneg_right (by positivity)
   obtain ⟨s,hs,fs⟩:=ih z h le_rfl
   have hd:y-z≤0.54:=by
    rw [Nat.cast_succ] at hy'
    unfold z
    linarith only [hy']
   obtain ⟨m,_,(fm:Fill z y m)⟩:=one_band (F:=F) ⟨z,y,1,e,hd⟩
   have eq (J) (hJ:J∈s) (K) (hK:K∈m):J.y≤K.x:=
    (fs.bounds J hJ).2.trans (fm.bounds K hK).1
   refine ⟨s∪m,Finset.mem_union_left _ hs,⟨?_,?_,?_⟩⟩
   · intro J hJ
     rcases Finset.mem_union.mp hJ with l|r
     · exact ⟨(fs.bounds J l).1,(fs.bounds J l).2.trans e.le⟩
     · exact ⟨(I.xy.le.trans h).trans (fm.bounds J r).1,(fm.bounds J r).2⟩
   · rw [Finset.sum_union,fs.sum,fm.sum]
     · ring
     · exact Finset.disjoint_left.mpr (fun {J} l r => J.xy.not_ge (eq J l J r))
   · rw [Finset.coe_union,pairwise_union]
     refine ⟨fs.sep,fm.sep,fun J l K r _ => ?_⟩
     have d:Disjoint J.band K.band:=Set.disjoint_left.mpr
      (fun _ h₁ h₂ => h₁.2.not_ge ((eq J l K r).trans h₂.1))
     exact ⟨Or.inl d,Or.inl d.symm⟩
private lemma isolate {L ι:Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
  {s:Finset ι} {f g:ι → L} (h:s.SupIndep g) (le : ∀ i,f i≤g i)
  {i} (hi:i∈s):s.sup f⊓g i=f i:=by
 classical
 have d:Disjoint ((s.erase i).sup f) (g i):=
  (h (s.erase_subset i) hi (s.notMem_erase i)).symm.mono_left
   (Finset.sup_mono_fun (fun _ _ => le _))
 rw [← Finset.insert_erase hi,Finset.sup_insert,
  sup_inf_assoc_of_le _ (le i),d.eq_bot,sup_bot_eq]
variable {u s:ℝ}
structure Att (p:Nat.Primes) (w u s:ℝ):Prop where
 nonneg : 0 ≤ s
 eq:u-w=s*logPeriod p
lemma Att.le (e:Att p w u s):w≤u:=
 sub_nonneg.mp (e.eq.symm ▸ mul_nonneg e.nonneg (logPeriod_pos p).le)
variable [ChainComplete A]
abbrev C (T:Tape A) (σ:Shift A) (D w) (I:Stripe F):=
 cap D (P T σ D w) (X T σ D w I)
namespace Active
variable [Shifts A] [T.Good]
variable (h:Active T σ D w p F H)
include h
private lemma period (hη:0<η) (hi:η≤exp I.x*logPeriod p)
  (ht:t≤H):
  cap D (P T σ D w) (Y T σ D w p) η t H⊓X T σ D w I H =
   C T σ D w I η t H:=by
 obtain ⟨s,hI,f⟩:=fill I p
 let R (J:Stripe F):=C T σ D w J η t H
 have ind:s.SupIndep (fun J => X T σ D w J H):=
  T.periodPack h.unram (h.at_p D) h.height h.fit s id I.x
   (fun J hJ => Ico_subset_Ico (f.bounds J hJ).1 (f.bounds J hJ).2) f.sep
 have le (J):R J≤X T σ D w J H:=(h.grid J).cap_le_age h.bound
 suffices s.sup R=cap D (P T σ D w) (Y T σ D w p) η t H by
  rw [← this]
  exact isolate ind le hI
 apply eq_of_le_of_size_eq
 · exact Finset.sup_le (fun J hJ =>
    (h.grid J).cap_cross h.digits hη ht h.bound (h.cross_digit (hi.trans
     (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (f.bounds J hJ).1) (logPeriod_pos p).le))))
 · rw [size_sup_indep_eq (ind.mono (fun J _ => le J)),cap,
    h.digits.size_shade (run_anti hη) (run_mem h.bound)]
   refine (Finset.sum_congr rfl (fun J _ =>
    (h.grid J).size_shade (run_anti hη) (run_mem h.bound))).trans ?_
   rw [← Finset.sum_mul, ← Finset.mul_sum,f.sum,add_sub_cancel_left]
private lemma φ_cap_digit (e:Att p w u s):
  φ p w (cap D (P T σ D u) (Y T σ D u p) η t H) ≤
   cap D (P T σ D w) (Y T σ D w p) η (t-s) H:=by
 apply (φ_gc _ _).mpr
 apply (h.larger e.le).digits.cap_le h.bound
 intro x hx hx' d hd ht
 apply (φ_gc _ _).mp
 rcases le_total s x with r|r
 · refine le_trans (le_inf
    ((φ_mono inf_le_left).trans (φ_digit e.le e.eq hx.le (sub_nonneg.mpr r)
     (by linarith only)))
    ((φ_mono inf_le_right).trans (φ_pref d))) ?_
   exact h.digits.rect_le_cap h.bound (sub_nonneg.mpr r)
    ((sub_le_self _ e.nonneg).trans hx') hd (by linarith only [ht])
 · refine (φ_mono inf_le_left).trans ((φ_digit e.le e.eq hx.le le_rfl (by simpa)).trans ?_)
   rw [h.digits.start_age h.height]
   exact bot_le
lemma φ_C (e:Att p w u s) (hη:0<η) (hi:η≤exp I.x*logPeriod p)
  (ht:t≤H) (ha:a∈Icc 0 H):
  φ p w (C T σ D u I η t a)≤C T σ D w I η (t-s) a:=by
 have j:=h.larger e.le
 have hx:φ p w (C T σ D u I η t a)≤X T σ D w I a:=
  (φ_mono ((j.grid I).cap_le_age ha)).trans (φ_packet e.le ha.1)
 unfold C
 rw [← (h.grid I).cap_clip hη ha.1 ha.2 le_rfl]
 refine le_inf ?_ hx
 apply le_trans _ (h.period hη hi ((sub_le_self _ e.nonneg).trans ht)).le
 exact le_inf ((φ_mono
  ((j.grid I).cap_cross j.digits hη ht ha (j.cross_digit hi))).trans (h.φ_cap_digit e))
  (hx.trans ((h.grid I).mono ha h.bound ha.2))
lemma C_mono (ha:a∈Icc 0 H) (hη:0<η) {θ} (hθ:η≤θ) (hIJ:I≤J):
  C T σ D w I η t a≤C T σ D w J θ t a:=
 (h.grid I).cap_le ha fun _ hx hx' _ hd ht =>
  (inf_le_inf (X_mono hIJ hx.le le_rfl) le_rfl).trans
   ((h.grid J).rect_le_cap ha hx.le hx' hd (ht.trans
    (sub_le_sub_left (div_le_div_of_nonneg_left hd.1 hη hθ) _)))
end Active
section
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
lemma plus {x y:L} (h:Disjoint x y):size (x⊔y)=size x+size y:=by
 simpa [h.eq_bot] using size_inf_add_size_sup x y
private lemma grid_inf {x y u v m n:L} (d:Disjoint m n)
  (hx : x ≤ m) (hy : y ≤ n) (hu : u ≤ m) (hv : v ≤ n) :
  (x⊔y)⊓(u⊔v)=(x⊓u)⊔(y⊓v):=by
 symm
 apply eq_of_le_of_size_eq
 · exact sup_le
    (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right)
 have k:=size_inf_add_size_sup (x⊔y) (u⊔v)
 rw [sup_sup_sup_comm,plus (d.mono (sup_le hx hu) (sup_le hy hv)),
  plus (d.mono hx hy),plus (d.mono hu hv)] at k
 rw [plus (d.mono (inf_le_left.trans hx) (inf_le_left.trans hy))]
 linarith only [k,size_inf_add_size_sup x u,size_inf_add_size_sup y v]
end
def dy (T:Tape A) (σ:Shift A) (D w:ℝ) (I:Stripe F) (l t a:ℝ):ℕ → Box T σ D w
 | 0 => C T σ D w I (exp I.x*l) t a
 | n+1 => dy T σ D w I.halfL l t a n⊔dy T σ D w I.halfR l t a n
namespace Active
variable [Shifts A] [T.Good]
variable (h:Active T σ D w p F H)
include h
omit [ChainComplete A] in
lemma halves (I:Stripe F) (ha:a∈Icc 0 H):
  X T σ D w I a=X T σ D w I.halfL a⊔X T σ D w I.halfR a:=
 congrArg toDual (T.K_spec_half I ha.1 (h.fits ha.2) (h.at_p D))
omit [ChainComplete A] in
lemma separate (I:Stripe F) (ha:a∈Icc 0 H):
  Disjoint (X T σ D w I.halfL a) (X T σ D w I.halfR a):=
 disjoint_iff.mpr (congrArg toDual (T.K_spec_half_span I ha.1 (h.fits ha.2) (h.at_p D)))
lemma dy_le (ha:a∈Icc 0 H) (n):
  dy T σ D w I l t a n≤X T σ D w I a:=by
 induction n generalizing I with
 | zero =>
   rw [dy]
   exact (h.grid I).cap_le_age ha
 | succ n ih =>
   rw [dy,h.halves I ha]
   exact sup_le_sup ih ih
lemma C_halves (I:Stripe F) (ha:a∈Icc 0 H) (hη:0<η):
  C T σ D w I η t a=C T σ D w I.halfL η t a⊔C T σ D w I.halfR η t a:=by
 symm
 apply eq_of_le_of_size_eq
 · exact sup_le (h.C_mono ha hη le_rfl I.halfL_le) (h.C_mono ha hη le_rfl I.halfR_le)
 unfold C
 rw [plus ((h.separate I ha).mono ((h.grid _).cap_le_age ha) ((h.grid _).cap_le_age ha))]
 unfold cap
 simp_rw [(h.grid _).size_shade (run_anti hη) (run_mem ha)]
 rw [← I.half_κ]
 ring
lemma dy_mono (ha:a∈Icc 0 H) (hl:0<l):Monotone (dy T σ D w I l t a):=by
 apply monotone_nat_of_le_succ
 intro n
 induction n generalizing I with
 | zero =>
   rw [dy,dy,dy,dy,h.C_halves I ha (mul_pos (exp_pos _) hl)]
   apply sup_le_sup <;> apply h.C_mono ha (mul_pos (exp_pos _) hl) _ le_rfl
    <;> apply mul_le_mul_of_nonneg_right _ hl.le <;> apply exp_le_exp.mpr
   · exact (Stripe.le_iff.mp I.halfL_le).1
   · exact (Stripe.le_iff.mp I.halfR_le).1
 | succ n ih =>
   rw [dy]
   conv_rhs => rw [dy]
   exact sup_le_sup ih ih
lemma dy_clip (hl:0<l) (ha:0≤a) (hab:a≤b) (hb:b≤H) (n):
  dy T σ D w I l t b n⊓X T σ D w I a=dy T σ D w I l t a n:=by
 induction n generalizing I with
 | zero =>
   rw [dy,dy]
   exact (h.grid I).cap_clip (mul_pos (exp_pos _) hl) ha hab hb
 | succ n ih =>
   have j:b∈Icc 0 H:=⟨ha.trans hab,hb⟩
   rw [dy,dy,h.halves I ⟨ha,hab.trans hb⟩,
    grid_inf (h.separate I j) (h.dy_le j n) (h.dy_le j n)
     (X_mono le_rfl ha hab) (X_mono le_rfl ha hab),ih,ih]
end Active
def W (T:Tape A) (σ:Shift A) (D w) (I:Stripe F) (l t a:ℝ):=
 ⨆ n,dy T σ D w I l t a n
lemma C_le_W:C T σ D w I (exp I.x*l) t a≤W T σ D w I l t a:=
 le_iSup_of_le 0 (by rw [dy])
namespace Active
variable [Shifts A] [T.Good]
variable (h:Active T σ D w p F H)
include h
lemma W_le (ha:a∈Icc 0 H):
  W T σ D w I l t a≤X T σ D w I a:=
 iSup_le (h.dy_le ha)
lemma W_clip (hl:0<l) (ha:0≤a) (hab:a≤b) (hb:b≤H):
  W T σ D w I l t b⊓X T σ D w I a=W T σ D w I l t a:=by
 unfold W
 rw [inf_comm,LengthLattice.inf_iSup _ (h.dy_mono ⟨ha.trans hab,hb⟩ hl).directed_le]
 exact iSup_congr fun n => (inf_comm ..).trans (h.dy_clip hl ha hab hb n)
lemma W_halves (I:Stripe F) (ha:a∈Icc 0 H) (hl:0<l):
  W T σ D w I l t a=W T σ D w I.halfL l t a⊔W T σ D w I.halfR l t a:=by
 unfold W
 rw [← iSup_sup_eq]
 apply le_antisymm
 · exact iSup_le fun n => (h.dy_mono ha hl (Nat.le_succ n)).trans
    (le_iSup_of_le n (by rw [dy]))
 · exact iSup_le fun n => le_iSup_of_le (n+1) (by conv_rhs => rw [dy])
end Active
end Rest
end CurveBSD.BSD.P2.Tape
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Tape
open H SharedCat Film
namespace Rest
open CategoryTheory CategoryTheory Real Set OrderDual
variable {A:Arith} {T:Tape A}
variable {σ:Shift A} {D w:ℝ} {p:Nat.Primes} {F:Level}
variable {I J:Stripe F} {H a b η l t:ℝ}
private lemma halves_mass (I:Stripe F):
  I.halfL.ικ+I.halfR.ικ=I.ικ:=by
 unfold Stripe.ικ
 rw [← add_div,show I.halfL.y=I.halfR.x from rfl]
 congr 1
 rw [show I.halfL.x=I.x from rfl,show I.halfR.y=I.y from rfl]
 ring
private lemma integrate {c:ℝ} (hc:0≤c) (f:Stripe F → ℝ)
  (bounds : ∀ J≤I,f J∈Icc (exp J.x*J.κ*c) (exp J.y*J.κ*c))
  (add : ∀ J,f J=f J.halfL+f J.halfR):
  f I=I.ικ*c:=by
 have err (n:ℕ) (J) (hJ:J≤I) : |f J-J.ικ*c| ≤ J.len*J.ικ*c/2^n:=by
  induction n generalizing J with
  | zero =>
    obtain ⟨hl,hr⟩:=bounds J hJ
    rw [pow_zero,div_one,show J.len*J.ικ=exp J.y*J.κ-exp J.x*J.κ by
     unfold Stripe.κ Stripe.ικ; ring,mul_comm (_-_),mul_sub]
    apply abs_le.mpr
    constructor
    · linarith only [hl,mul_le_mul_of_nonneg_right J.le_upper hc]
    · linarith only [hr,mul_le_mul_of_nonneg_right J.lower_le hc]
  | succ n ih =>
    rw [add J,← halves_mass J,add_mul,add_sub_add_comm]
    refine (abs_add_le ..).trans ((add_le_add
     (ih _ (J.halfL_le.trans hJ)) (ih _ (J.halfR_le.trans hJ))).trans_eq ?_)
    rw [pow_succ,Stripe.halfL_len,Stripe.halfR_len]
    ring
 have:=ge_of_tendsto' (tendsto_const_nhds.div_atTop
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)))
  (fun n => err n I le_rfl)
 exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
namespace Active
variable [Shifts A] [ChainComplete A] [T.Good]
omit [Shifts A] [T.Good] in
private lemma W_le_of_all {Z:Box T σ D w}
  (k : ∀ J≤I,C T σ D w J (exp J.x*l) t a≤Z):
  W T σ D w I l t a≤Z:=by
 apply iSup_le
 intro n
 induction n generalizing I with
 | zero =>
   rw [dy]
   exact k I le_rfl
 | succ n ih =>
   rw [dy]
   exact sup_le (ih fun J hj => k J (hj.trans I.halfL_le))
    (ih fun J hj => k J (hj.trans I.halfR_le))
variable (h:Active T σ D w p F H)
include h
private lemma above (hl:0<l) (ha:a∈Icc 0 H):
  W T σ D w I l t a≤C T σ D w I (exp I.y*l) t a:=
 W_le_of_all (fun J hj => h.C_mono ha (mul_pos (exp_pos _) hl)
  (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr (J.xy.le.trans (Stripe.le_iff.mp hj).2.1)) hl.le) hj)
lemma area (hl:0<l) (ha:a∈Icc 0 H) (ht:a≤t)
  (hD:exp I.y*l*t≤D):
  size (W T σ D w I l t a) =
   σ.weight*I.ικ*l*a*(t-a/2):=by
 have hc:0≤σ.weight*l*a*(t-a/2):=
  mul_nonneg (mul_nonneg (mul_nonneg σ.weight_pos.le hl.le) ha.1)
   (sub_nonneg.mpr ((half_le_self ha.1).trans ht))
 refine (integrate hc (fun J => size (W T σ D w J l t a)) ?_ ?_).trans (by ring)
 · intro J hj
   have calc' (x) (hx:x≤I.y):
     size (C T σ D w J (exp x*l) t a) =
      exp x*J.κ*(σ.weight*l*a*(t-a/2)):=
    ((h.grid J).size_cap (mul_pos (exp_pos x) hl) ha ht
     ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hl.le)
      (ha.1.trans ht)).trans hD)).trans (by ring)
   have hy:=(Stripe.le_iff.mp hj).2.1
   rw [← calc' J.x (J.xy.le.trans hy), ← calc' J.y hy]
   exact ⟨size_mono C_le_W,size_mono (h.above hl ha)⟩
 · intro J
   rw [h.W_halves J ha hl]
   exact plus ((h.separate J ha).mono (h.W_le ha) (h.W_le ha))
lemma rect_le_W (ha:a∈Icc 0 H)
  {x d:ℝ} (hx:0≤x) (hxa:x≤a) (hd:d∈Icc 0 D)
  (het:x≤t-d/(exp I.x*l)):
  X T σ D w I x⊓P T σ D w d≤W T σ D w I l t a:=
 ((h.grid I).rect_le_cap ha hx hxa hd het).trans C_le_W
private lemma compare (hl:0<l) {l' t':ℝ} (hl':0<l')
  (ha:a∈Icc 0 H) (hb:b∈Icc 0 H)
  (k : ∀ x,0≤x → x≤a → x≤t → x≤b∧l*(t-x)≤l'*(t'-x)):
  W T σ D w I l t a≤W T σ D w I l' t' b:=by
 apply iSup_mono
 intro n
 induction n generalizing I with
 | zero =>
   rw [dy,dy]
   apply (h.grid I).cap_le ha
   intro x hx hxa d hd ht
   obtain ⟨hxb,hle⟩:=k x hx.le hxa (ht.trans
    (sub_le_self _ (div_nonneg hd.1 (mul_pos (exp_pos _) hl).le)))
   apply (h.grid I).rect_le_cap hb hx.le hxb hd
   rw [le_sub_comm,div_le_iff₀' (mul_pos (exp_pos _) hl),mul_assoc] at ht
   rw [le_sub_comm,div_le_iff₀' (mul_pos (exp_pos _) hl'),mul_assoc]
   exact ht.trans (mul_le_mul_of_nonneg_left hle (exp_pos _).le)
 | succ n ih =>
   simp only [dy]
   exact sup_le_sup ih ih
lemma shrink (hl:0<l) (ha:a∈Icc 0 H) (hb:b∈Icc 0 H) (ht:t≤b):
  W T σ D w I l t a≤W T σ D w I l t b:=
 h.compare hl hl ha hb fun _ _ _ hxt => ⟨hxt.trans ht,le_rfl⟩
lemma vanish (hl:0<l) (ha:a∈Icc 0 H) (ht:t≤0):
  W T σ D w I l t a=⊥:=by
 have hz:(0:ℝ)∈Icc 0 H:=⟨le_rfl,h.height⟩
 exact bot_unique (((h.shrink hl ha hz ht).trans (h.W_le hz)).trans_eq
  ((h.grid I).start_age h.height))
lemma time_mono (hl:0<l) (ha:a∈Icc 0 H):
  Monotone (fun t => W T σ D w I l t a):=
 fun _ _ ht => h.compare hl hl ha ha
  (fun _ _ hxa _ => ⟨hxa,mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) hl.le⟩)
lemma age_mono (hl:0<l) (ha:0≤a) (hab:a≤b) (hb:b≤H):
  W T σ D w I l t a≤W T σ D w I l t b:=
 (h.W_clip hl ha hab hb).symm.trans_le inf_le_left
variable {u s:ℝ}
lemma attenuate (e:Att p w u s) (ht:t≤H) (ha:a∈Icc 0 H):
  φ p w (W T σ D u I (logPeriod p) t a) ≤
   W T σ D w I (logPeriod p) (t-s) a:=by
 unfold W
 have g:=φ_gc (T:=T) (σ:=σ) (D:=D) (p:=p) (w:=w) (u:=u)
 rw [g.l_iSup]
 apply iSup_mono
 intro n
 induction n generalizing I with
 | zero =>
   rw [dy,dy]
   exact h.φ_C e (mul_pos (exp_pos _) (logPeriod_pos _)) le_rfl ht ha
 | succ n ih =>
   simp only [dy,g.l_sup]
   exact sup_le_sup ih ih
lemma extra (e:Att p w u s) {q:ℝ} (hq:1<q) (ht:t≤H) (hb:b∈Icc 0 H):
  φ p w (W T σ D u J (logPeriod p/q) t b) ≤
   W T σ D w J (logPeriod p/q) (t-s-(q-1)*(s-b)) b:=by
 have hp:=logPeriod_pos p
 have hq':0<q:=by positivity
 have hq1:=sub_nonneg.mpr hq.le
 have hr:=div_pos hp hq'
 have ht':(t+(q-1)*b)/q≤H:=by
  rw [div_le_iff₀ hq']
  linarith only [mul_le_mul_of_nonneg_left hb.2 hq1,ht]
 refine le_trans (φ_mono ?before)
  ((h.attenuate (I:=J) e ht' hb).trans ?after)
 case before =>
  apply (h.larger e.le).compare hr hp hb hb
  intro x _ hx _
  refine ⟨hx,?_⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx hq1]
 case after =>
  apply h.compare hp hr hb hb
  intro x hx hxb _
  refine ⟨hxb,?_⟩
  field_simp
  linarith only [mul_nonneg hq1 hx]
end Active
structure Paired [Shifts A] (σ:Shift A) (p:Nat.Primes) (I J:Stripe F) (q:ℝ):
  Prop where
 gap:1<q
 jump : ∃ (v:FPlace F) (i:ℤ),v.p=p ∧
  (∀ d,σ d≤A.shiftAt F (.finite v) d) ∧
  I.shift (F.jump v i)=J∧(F.jump v i).R=q
namespace Paired
variable [Shifts A] {q:ℝ} (k:Paired σ p I J q)
include k
lemma pos:0<q:=zero_lt_one.trans k.gap
lemma scale:0<logPeriod p/q:=div_pos (logPeriod_pos p) k.pos
lemma lo:exp J.x*(logPeriod p/q)=exp I.x*logPeriod p:=by
 obtain ⟨v,i,_,_,rfl,r⟩:=k.jump
 rw [Stripe.shift_x,exp_add,mul_assoc,
  show exp (F.jump v i).t=q from r,mul_div_cancel₀ _ k.pos.ne']
lemma hi:exp J.y*(logPeriod p/q)=exp I.y*logPeriod p:=by
 obtain ⟨v,i,_,_,rfl,r⟩:=k.jump
 rw [Stripe.shift_y,exp_add,mul_assoc,
  show exp (F.jump v i).t=q from r,mul_div_cancel₀ _ k.pos.ne']
lemma area_coeff:
  σ.weight*J.ικ*(logPeriod p/q)=σ.weight*I.ικ*logPeriod p:=by
 obtain ⟨v,i,_,_,rfl,r⟩:=k.jump
 rw [Stripe.shift_ικ,r,mul_comm q I.ικ, ← mul_assoc,mul_assoc _ q,mul_div_cancel₀ _ k.pos.ne']
lemma halves:
  Paired σ p I.halfL J.halfL q∧Paired σ p I.halfR J.halfR q:=by
 obtain ⟨v,i,hp,hv,rfl,r⟩:=k.jump
 rw [Stripe.shift_halfL,Stripe.shift_halfR]
 exact ⟨⟨k.gap,v,i,hp,hv,rfl,r⟩,⟨k.gap,v,i,hp,hv,rfl,r⟩⟩
end Paired
namespace Active
variable [Shifts A] [ChainComplete A] [T.Good]
variable (h:Active T σ D w p F H)
include h
lemma match_W {q} (k:Paired σ p I J q) (ht:t≤H):
  W T σ D w I (logPeriod p) t H=W T σ D w J (logPeriod p/q) t H:=by
 apply iSup_congr
 intro n
 induction n generalizing I J with
 | zero =>
   rw [dy,dy,k.lo]
   have he:=mul_pos (exp_pos I.x) (logPeriod_pos p)
   have hlo:exp I.x≤exp J.x:=by
    apply le_of_mul_le_mul_right _ (logPeriod_pos p)
    rw [← k.lo]
    exact mul_le_mul_of_nonneg_left (div_le_self (logPeriod_pos p).le k.gap.le)
     (exp_pos _).le
   obtain ⟨v,i,hp,hv,hJ,_⟩:=k.jump
   apply eq_of_le_of_size_eq
   · exact (h.grid I).cap_cross (h.grid J) he ht h.bound
      (h.cross_jump hp hv hJ (by rw [min_eq_left hlo]))
   · unfold C cap
     rw [(h.grid I).size_shade (run_anti he) (run_mem h.bound),
      (h.grid J).size_shade (run_anti he) (run_mem h.bound),
      ← hJ,Stripe.shift_κ]
 | succ n ih =>
   rw [dy,dy,ih k.halves.1,ih k.halves.2]
end Active
end Rest
end CurveBSD.BSD.P2.Tape
end
namespace CurveBSD.BSD.H.Row
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
variable {x y x' y':Band m A} {z w:Band m B}
variable {p q:Plane m A} {u:Plane m B}
def bind (x:Band m A) (z:Band m B):Band m (A*B):=
 ⨅ (C:Shape J) (a:Mat C A K) (_:m.Limited a) (p:Plane m C)
   (_:x≤pull a (sheet p))
   (D:Shape J) (b:Mat D B K) (_:m.Limited b) (u:Plane m D)
   (_:z≤pull b (sheet u)),
  pull ((Mat.kron a b)) (sheet (p.ten u))
lemma le_bind (w:Band m (A*B)):
  w≤bind x z ↔
   ∀ {C} (a:Mat C A K),m.Limited a → ∀ (p:Plane m C),x≤pull a (sheet p) →
   ∀ {D} (b:Mat D B K),m.Limited b → ∀ (u:Plane m D),z≤pull b (sheet u) →
    w≤pull ((Mat.kron a b)) (sheet (p.ten u)):=by
 simp only [bind,le_iInf_iff]
lemma bind_le {a:Mat C A K} {b:Mat D B K} (ha:m.Limited a) (hb:m.Limited b)
  {p:Plane m C} {u:Plane m D}
  (hp:x≤pull a (sheet p)) (hu:z≤pull b (sheet u)):
  bind x z≤pull ((Mat.kron a b)) (sheet (p.ten u)):=
 (le_bind _).mp le_rfl _ ha _ hp _ hb _ hu
lemma bind_mono (hx:x≤y) (hz:z≤w):bind x z≤bind y w:=
 (le_bind _).mpr fun _ ha _ hp _ _ hb _ hu =>
  bind_le ha hb (hx.trans hp) (hz.trans hu)
lemma bind_push {a:Mat C A K} {b:Mat D B K} (ha:m.Limited a) (hb:m.Limited b)
  (x:Band m A) (z:Band m B):
  push ((Mat.kron a b)) (bind x z)≤bind (push a x) (push b z):=by
 rw [le_bind]
 intro _ _ hi _ hp _ _ hj _ hu
 rw [push_le,pull_pull,kron_mm]
 rw [push_le,pull_pull] at hp hu
 exact bind_le (hi.mm ha) (hj.mm hb) hp hu
lemma bind_basis {a:Mat C A K} {b:Mat D B K} {a' b'} (ha:m.Basis a a')
  (hb:m.Basis b b') (x:Band m A) (z:Band m B):
  push ((Mat.kron a b)) (bind x z)=bind (push a x) (push b z):=by
 refine (bind_push ha.ha hb.ha _ _).antisymm ?_
 rw [← (ha.kron hb).symm.pull_eq,← push_le]
 exact (bind_push ha.hb hb.hb _ _).trans_eq (by rw [ha.push_ba,hb.push_ba])
lemma bind_raise (x:Band m A) (z:Band m B) (v):
  bind (raise v x) z=raise v (bind x z):=by
 unfold raise
 simpa using (bind_basis (m.cash_basis A v) (m.frame_one B).basis x z).symm
lemma bind_presentation {i:Mat C A K} {j:Mat D B K}
  {a:Mat A' C K} {b:Mat B' D K}
  (s:m.Split i a) (t:m.Split j b) (p:Plane m C) (u:Plane m D):
  bind (pull i (sheet p)) (pull j (sheet u)) =
   pull ((Mat.kron i j)) (sheet (p.ten u)):=by
 refine (bind_le s.hi.limited t.hi.limited le_rfl le_rfl).antisymm ?_
 rw [le_bind]
 intro _ _ ha _ h _ _ hb _ k
 obtain ⟨_,_,s⟩:=s
 obtain ⟨_,_,t⟩:=t
 obtain ⟨_,ha',rfl,h'⟩:=lift _ _ s.hr.limited s.ri s.hi.limited ha h
 obtain ⟨_,hb',rfl,k'⟩:=lift _ _ t.hr.limited t.ri t.hi.limited hb k
 rw [← kron_mm,← pull_pull]
 apply pull_mono
 rw [le_pull _ _ (ha'.kron hb'),kron_ten]
 exact ten_le h' k'
@[simp] theorem bind_sheet (p:Plane m A) (u:Plane m B):
  bind (sheet p) (sheet u)=sheet (p.ten u):=by
 simpa using bind_presentation (m.frame_one A).splitIncl (m.frame_one B).splitIncl p u
@[simp] theorem bind_blank:
  bind (blank m A) (blank m B)=blank m (A*B):=by
 simp [blank]
namespace Ready
variable {e':Axis}
lemma bind_pull {i:Mat A C K} {a:Mat D A K}
  (hx:Ready e g x) (hz:Ready e' l z) (s:m.Split i a):
  bind (pull i x) z=pull ((Mat.kron i (1:Mat B B K))) (bind x z):=by
 obtain ⟨_,_,_,rfl⟩:=hx.out
 obtain ⟨_,_,_,rfl⟩:=hz.out
 rw [bind_presentation (m.split_left ..) (m.split_left ..),pull_pull,pull_pull,kron_mm,mm_one]
 exact bind_presentation (s.incl (m.split_left ..)).choose_spec (m.split_left ..) _ _
lemma bind_pull' {i:Mat B C K} {a:Mat D B K}
  (hx:Ready e g x) (hz:Ready e' l z) (s:m.Split i a):
  bind x (pull i z)=pull ((Mat.kron (1:Mat A A K) i)) (bind x z):=by
 obtain ⟨_,_,_,rfl⟩:=hx.out
 obtain ⟨_,_,_,rfl⟩:=hz.out
 rw [bind_presentation (m.split_left ..) (m.split_left ..),pull_pull,pull_pull,kron_mm,mm_one]
 exact bind_presentation (m.split_left ..) (s.incl (m.split_left ..)).choose_spec _ _
lemma bound (hx:Ready e g x) (hz:Ready e l z):
  Ready e (g*l) (bind x z):=by
 obtain ⟨_,_,hp,rfl⟩:=hx.out
 obtain ⟨_,_,hu,rfl⟩:=hz.out
 rw [bind_presentation (m.split_left ..) (m.split_left ..)]
 exact (hp.ten hu).ready.restrict
  ((m.split_left ..).kronIncl (m.split_left ..)).choose_spec
lemma bind_swap (hx:Ready e g x) (hz:Ready e' l z):
  push ((Reindex.swap A B).mat K) (bind x z)=bind z x:=by
 obtain ⟨C,p,_,rfl⟩:=hx.out
 obtain ⟨D,u,_,rfl⟩:=hz.out
 rw [bind_presentation (m.split_left ..) (m.split_left ..),
   bind_presentation (m.split_left ..) (m.split_left ..)]
 rw [← (m.frame_mat _).symm.pull_eq,pull_pull]
 conv_rhs => rw [← ten_swap,(m.frame_mat _).basis.sheet_pull,pull_pull]
 congr 1
 rw [← (m.frame_mat (Reindex.swap (A+C) (B+D))).ba_assoc ((Mat.kron (inl A C K) (inl B D K))),
  Reindex.swap_nat]
 simp
lemma bind_assoc {l':Lot J} {e'':Axis} {d:Band m C}
  (hx:Ready e g x) (hz:Ready e' l z) (hd:Ready e'' l' d):
  push ((Reindex.assoc A B C).mat K) (bind (bind x z) d)=bind x (bind z d):=by
 obtain ⟨D,p,_,rfl⟩:=hx.out
 obtain ⟨E,u,_,rfl⟩:=hz.out
 obtain ⟨F,v,_,rfl⟩:=hd.out
 rw [bind_presentation (m.split_left ..) (m.split_left ..),
   bind_presentation ((m.split_left ..).kronIncl (m.split_left ..)).choose_spec (m.split_left ..),
   bind_presentation (m.split_left ..) (m.split_left ..),
   bind_presentation (m.split_left ..) ((m.split_left ..).kronIncl (m.split_left ..)).choose_spec]
 rw [← (m.frame_mat _).symm.pull_eq,pull_pull]
 conv_rhs => rw [← ten_assoc,(m.frame_mat _).basis.sheet_pull,pull_pull]
 congr 1
 rw [← (m.frame_mat (Reindex.assoc _ _ _)).ba_assoc ((Mat.kron (((Mat.kron (inl A D K) (inl B E K)))) (inl C F K))),
  Reindex.assoc_nat]
 simp
end Ready
lemma bind_push_L {a:Mat C A K} (ha:m.Limited a)
  (x:Band m A) (z:Band m B):
  push ((Mat.kron a (1:Mat B B K))) (bind x z)≤bind (push a x) z:=by
 simpa using bind_push ha (m.limited_one _) x z
lemma bind_push_R {a:Mat C B K} (ha:m.Limited a)
  (x:Band m A) (z:Band m B):
  push ((Mat.kron (1:Mat A A K) a)) (bind x z)≤bind x (push a z):=by
 simpa using bind_push (m.limited_one _) ha x z
lemma bind_blocks (x:Band m A) (y:Band m C) (z:Band m B):
  bind (blockSum x y) z =
   push ((Mat.kron (inl A C K) (1:Mat B B K))) (bind x z) ⊔
   push ((Mat.kron (inr A C K) (1:Mat B B K))) (bind y z):=by
 apply le_antisymm
 · let d:=bind (blockSum x y) z
   have h:push ((Mat.kron (fst A C K) (1:Mat B B K))) d≤bind x z:=by
    simpa using bind_push_L (m.limited_fst ..) (blockSum x y) z
   have k:push ((Mat.kron (snd A C K) (1:Mat B B K))) d≤bind y z:=by
    simpa using bind_push_L (m.limited_snd ..) (blockSum x y) z
   refine le_trans ?_ (sup_le_sup (push_mono _ h) (push_mono _ k))
   rw [push_push,push_push]
   refine le_trans ?_ (push_add _ _ _)
   rw [kron_mm,kron_mm,← add_kron,sum_proj,one_mm,kron_one,push_one]
 · exact sup_le ((bind_push_L (m.limited_inl ..) x z).trans (bind_mono le_sup_left le_rfl))
    ((bind_push_L (m.limited_inr ..) y z).trans (bind_mono le_sup_right le_rfl))
lemma Ready.bind_inf {e'} (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e' l z):
  bind (x⊓y) z=bind x z⊓bind y z:=by
 apply le_antisymm (le_inf (bind_mono inf_le_left le_rfl) (bind_mono inf_le_right le_rfl))
 have eq:pull (rows (1:Mat A A K) (-1)) (blockSum x y)=x⊓y:=by simp
 conv_rhs => rw [← eq]
 rw [(hx.blocks hy).bind_pull hz (m.split_add A),bind_blocks,← push_le]
 rw [rows_eq,add_kron,mm_one,mm_neg,mm_one,neg_kron]
 refine (push_add _ _ _).trans ?_
 rw [push_neg]
 exact sup_le_sup (push_mono _ inf_le_left) (push_mono _ inf_le_right)
end CurveBSD.BSD.H.Row
section
namespace CurveBSD.BSD.P2
open P1
end P2
section
open P1
lemma P1.HasDecay.variationBound {J:Type*} {f:J → ℝ → ℝ} {a:ℝ}
  (hf:HasDecay a f) (ha:0<a) (j:J):
  VariationBound (f j) Set.univ ((2/a)*decayNorm a 1 f):=by
 refine (VariationBound.of_integral_deriv
  (fun x => ((hf.smooth j).differentiable (by simp) x).hasDerivAt)
  (hf.deriv.integrable ha j)).mono ?_
 rw [mul_comm (2/a)]
 exact (hf.deriv.integral_norm_le ha j).trans
  (mul_le_mul_of_nonneg_right (hf.norm_deriv 0) (by positivity))
end
namespace P2
open P1
namespace Profile
variable {p:Profile} {a:ℝ}
lemma HasDecay.hasVariation (hp:p.HasDecay a) (ha:0<a):
  p.HasVariation ((2/a)*p.decayNorm a 1):=
 fun g => hp.decay.variationBound ha g
lemma HasDecay.bv (hp:p.HasDecay a) (ha:0<a):p.BV:=
 (hp.hasVariation ha).bv
lemma Smooth.bv (hp:p.Smooth):p.BV:=
 (hp.hasDecay le_rfl).bv (by norm_num)
end Profile
lemma Seam.bv (p:Seam):p.BV:=p.smooth.bv
end CurveBSD.BSD.P2
end
namespace CurveBSD
open MeasureTheory ProbabilityTheory Real Set
namespace BSD.H.Restrict
open Prob
variable {ι:Type}
namespace Round
variable (r:Round ι)
def endpoint:StrongDual ℝ (r.Cell → ℝ):=
 (1/2:ℝ)•(coord 0+coord ⊤)
def baseV:ℝ:=(1+r.corr 0 ⊤)/2
lemma base_range:r.baseV∈Set.Icc (1/2) 1:=by
 have lo:=abs_le.mp (r.center_bound 0 0)
 have hi:=abs_le.mp (r.center_bound 0 ⊤)
 unfold baseV corr
 constructor
 · have : |r.center 0 0-r.center 0 ⊤| ≤ 1:=abs_le.mpr (by constructor <;> linarith [r.ε_pos])
   linarith only [this]
 · linarith only [abs_nonneg (r.center 0 0-r.center 0 ⊤)]
lemma base_pos:0<r.baseV:=(by norm_num:(0:ℝ)<1/2).trans_le r.base_range.1
lemma corr_end (c):(r.corr 0 c+r.corr ⊤ c)/2=r.baseV:=by
 have cen (a b:r.Cell) (h:a≤b):r.center 0 a≤r.center 0 b:=by
  rw [← sub_nonneg,r.center_sub]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Fin.le_def.mp h)) r.spacing_pos.le
 unfold baseV corr
 rw [abs_of_nonpos (sub_nonpos.mpr (cen 0 c (Fin.zero_le _))),
  abs_of_nonneg (sub_nonneg.mpr (cen c ⊤ le_top)),
  abs_of_nonpos (sub_nonpos.mpr (cen 0 ⊤ le_top))]
 ring
end Round
variable {r:Round ι}
namespace Stage
variable [Fintype ι] (s:Stage r)
def good (z:ℝ) (c:r.Cell):Set (r.Cell → ℝ):=
 (s.hit z c∩wins c)∩{x | |r.endpoint x-r.baseV*s.T| ≤ r.N}
lemma mgood (z c):MeasurableSet (s.good z c):=
 ((s.mhit _ _).inter (measurable_wins _)).inter
  (measurableSet_le (by fun_prop) measurable_const)
end Stage
namespace Round.CenterLaw
variable {P} (hP:r.CenterLaw P)
include hP
lemma endpoint_mean:avg P r.endpoint=0:=by simp [endpoint,hP.mean]
lemma endpoint_cov (c):cvs P r.endpoint (coord c)=r.baseV:=by
 rw [← r.corr_end c]
 simp [endpoint,hP.cov]; ring
lemma endpoint_var:cvs P r.endpoint r.endpoint=r.baseV:=by
 conv_lhs => rhs; rw [endpoint]
 simp [hP.endpoint_cov]; ring
lemma translate (u:ℝ):
  P.map (· + (fun _ => u*r.baseV))=shift P (u•r.endpoint):=by
 let:=hP.gaussian
 have i (c):Integrable (coord c) P:=
  (coord c).integrable_comp IsGaussian.hasGaussianLaw_id.integrable
 apply gaussian_ext_coord
 · intro c
   rw [avg_shift,map_smul,avg_eq,avg_eq,integral_map] <;> try fun_prop
   simp only [map_add,integral_add (i c) (integrable_const _)]
   simp [hP.endpoint_cov]
 · intro c d
   rw [cvs_shift,cvs_eq,cvs_eq,covariance_map] <;> try fun_prop
   change cov[fun x => coord c x+u*r.baseV,fun x => coord d x+u*r.baseV; P]=_
   rw [covariance_add_const_left (i c),covariance_add_const_right (i d)]
variable [Fintype ι] (hr:r.Ok) (s:Stage r)
include hr
private lemma bad (z) (c:r.Cell):
  P.real (s.hit z c∩{x | (r.N:ℝ)/2 ≤ |r.endpoint x-r.baseV*s.T|}) ≤
   s.q*exp (-z-2*r.N):=by
 let:=hP.gaussian
 let A (m : ℝ) := s.hit z c ∩ {x | 4*r.N ≤ m*(r.endpoint x - r.baseV*s.T)}
 let b := -(s.T^2/2+z+3*r.N)
 have tail (m:ℝ) (hm:m^2=64):P.real (A m)≤exp b:=by
  let X:=s.T•coord c+m•r.endpoint
  refine chernoff _ X ((s.mhit _ _).inter (measurableSet_le measurable_const (by fun_prop))) ?_
  rintro x ⟨hx,hx'⟩
  have h:=mul_le_mul_of_nonneg_left (show s.cut z≤x c from hx) (hr.T_pos s).le
  rw [hr.T_mul_cut] at h
  change 4*r.N ≤ m*(r.endpoint x - r.baseV*s.T) at hx'
  have e:cg P X=s.T^2/2+m*s.T*r.baseV+32*r.baseV:=by
   rw [cg_add,cvs_comm P (_•coord _) (_•r.endpoint)]
   simp [cg,hP.mean,hP.cov,corr_self,hP.endpoint_mean,hP.endpoint_cov,hP.endpoint_var]
   linear_combination r.baseV/2*hm
  rw [e]
  change _ ≤ s.T*x c + m*r.endpoint x - _
  linarith only [r.base_range.2,h,hx',hr.steps,hr.cliff]
 calc
  _≤P.real (A 8∪A (-8)):=measureReal_mono (by
   rintro x ⟨hx,g⟩
   rw [Set.mem_ofPred] at g
   rcases le_abs.mp g with h | h
   · exact Or.inl ⟨hx,show 4*r.N≤(8:ℝ)*(r.endpoint x-r.baseV*s.T) from by linarith⟩
   · exact Or.inr ⟨hx,show 4*r.N≤(-8:ℝ)*(r.endpoint x-r.baseV*s.T) from by linarith⟩)
  _≤2*exp b:=(measureReal_union_le _ _).trans
   (two_mul (exp b) ▸ add_le_add (tail _ (by norm_num)) (tail _ (by norm_num)))
  _≤_:=by
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
   rw [Stage.q]
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   dsimp only [b]
   linarith only [hr.steps,hr.T_log s,hr.cliff]
private lemma transfer {z y:ℝ} (h : |z-y| ≤ (r.N:ℝ)^5) (c):
  P.real (s.hit z c∩wins c) ≤
   exp (-(z-y-1/r.N))*P.real (s.good y c)+s.q*exp (-z-2*r.N):=by
 let:=hP.gaussian
 let u:=(z-y)/(s.T*r.baseV)
 let v:=r.baseV
 have ht:=hr.T_pos s
 have hn:=hr.N_pos
 have hv:0<v:=r.base_pos
 have he:u*v*s.T=z-y:=by
  change (z-y)/(s.T*v)*v*s.T=_
  field_simp
 have small : |u| ≤ 1/(r.N:ℝ)^2:=calc
  _≤(r.N:ℝ)^5/(s.T*(1/2)):=by
   change |(z-y)/(s.T*v)| ≤ _
   rw [abs_div,abs_of_pos (mul_pos ht hv)]
   gcongr; exact r.base_range.1
  _≤_:=by
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linarith only [hr.steps,hr.climb s]
 have hu : |u| * r.N≤1/(r.N:ℝ):=by
  rw [le_div_iff₀ hn,mul_assoc, ←sq]
  exact (le_div_iff₀ (by positivity)).mp small
 have ub : |u| ≤ 1:=
  small.trans (div_le_self (by norm_num) (one_le_pow₀ hr.one_le_N))
 have uv : |u*v| ≤ 1:=by
  rw [abs_mul,abs_of_pos hv]
  exact le_trans (mul_le_of_le_one_left hv.le ub) r.base_range.2
 let A:=(s.hit z c∩wins c)∩{x | |r.endpoint x-v*s.T| ≤ r.N/2}
 let B:=s.hit z c∩{x | (r.N:ℝ)/2 ≤ |r.endpoint x-v*s.T|}
 have sub:s.hit z c∩wins c⊆A∪B:=by
  intro x hx
  rcases le_total |r.endpoint x-v*s.T| (r.N/2) with h|h
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr ⟨hx.1,h⟩
 have m:MeasurableSet A:=
  ((s.mhit _ _).inter (measurable_wins _)).inter (measurableSet_le (by fun_prop) measurable_const)
 refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
  (add_le_add ?_ (hP.bad hr s z c)))
 have charge (x) (hx:x∈A):
   z-y-1/r.N≤(u•r.endpoint) x-cg P (u•r.endpoint):=by
  have e:cg P (u•r.endpoint)=u*(u*v)/2:=by
   simp [cg,hP.endpoint_var,hP.endpoint_mean,v]
  rw [e]
  change _≤u*r.endpoint x-_
  have a : |u*(r.endpoint x-v*s.T)| ≤ |u| * (r.N/2):=by
   rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
  have b:u*(u*v) ≤ |u| * r.N:=calc
   _ ≤ |u| * |u*v| := abs_mul u (u*v) ▸ le_abs_self _
   _≤_:=mul_le_mul_of_nonneg_left (uv.trans hr.one_le_N) (abs_nonneg _)
  linarith only [he,abs_le.mp a,b,hu]
 refine (real_le_shift P _ m charge).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
 rw [← hP.translate,Measure.real,Measure.map_apply (by fun_prop) m]
 refine measureReal_mono ?_
 rintro x ⟨⟨xh,xw⟩,xe⟩
 change s.cut z≤x c+u*v at xh
 refine ⟨⟨?_,?_⟩,?_⟩
 · change s.cut y≤x c
   apply le_of_mul_le_mul_left _ ht
   have g:=mul_le_mul_of_nonneg_left xh ht.le
   rw [hr.T_mul_cut] at g ⊢
   linarith only [g,he]
 · simpa [wins] using xw
 · change |r.endpoint x-v*s.T| ≤ r.N
   have k:r.endpoint (fun _ => u*r.baseV)=u*v:=by
    simp [endpoint,v]; ring
   rw [Set.mem_ofPred,map_add,k] at xe
   exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp xe,abs_le.mp uv,hr.big_N])
lemma ticket_shift {z:ℝ} (hz : |z| ≤ (r.N:ℝ)^5) (c):
  exp (-z-1/r.N)*(s.ticket c-s.q*exp (-(2*r.N)))≤P.real (s.good z c):=by
 have h:=hP.transfer hr s (z:=0) (y:=z) (by simpa) c
 rw [← s.ticket_eq hP,neg_zero,zero_sub,zero_sub] at h
 rw [← le_div_iff₀' (exp_pos _),div_eq_inv_mul, ← exp_neg]
 linarith only [h]
lemma threshold_bound {z:ℝ} (hz : |z| ≤ log r.L):
  P.real (⋃ c,s.hit z c)≤exp (-z)*(1+r.ε)*s.purse:=by
 let:=hP.gaussian
 have h : |z-0| ≤ (r.N:ℝ)^5:=by
  rw [sub_zero]
  exact (hr.window hz).trans (le_self_pow₀ hr.one_le_N (by decide))
 rw [Stage.mass_eq]
 have hp:=hr.purse_pos s
 have hn:=hr.N_pos
 have hk:=r.ε_pos
 have e:exp (1/r.N)≤1+r.ε/2:=by
  rw [← neg_neg (1/_:ℝ),exp_neg, ←one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  have k:(1+r.ε/2)*(1/r.N)≤r.ε/2:=calc
   _≤2*(1/(r.N:ℝ)):=by gcongr; linarith only [r.ε_lt]
   _≤_:=by (refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_; simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]); linarith only [hr.steps]
  linarith only [k]
 calc
  _ ≤ ∑ c,(exp (-(z-0-1/r.N))*s.ticket c+s.q*exp (-z-2*r.N)):=
   Finset.sum_le_sum fun c _ => by
    refine (hP.transfer hr s h c).trans ?_
    rw [s.ticket_eq hP]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (exp_pos _).le) _
  _=exp (-z)*(exp (1/r.N)*s.purse+(r.M*exp (-(2*r.N)))*s.q):=by
   rw [Finset.sum_add_distrib,← Finset.mul_sum, ←Stage.purse,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show -(z-0-1/r.N) = -z+1/r.N by ring,exp_add,sub_eq_add_neg (-z),exp_add]
   ring
  _≤exp (-z)*((1+r.ε/2)*s.purse+(r.ε/2)*s.purse):=by
   have:=hr.q_pos s
   have hm:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
   gcongr
   · (refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_; simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]); linarith only [hr.steps,hr.cliff,hr.M_log]
   · exact hr.q_le_purse s
  _=_:=by ring
end Round.CenterLaw
end BSD.H.Restrict
end CurveBSD
section
open CategoryTheory
namespace CurveBSD.BSD.P2
namespace Count
lemma residue_equiv (F:Level) (v:FPlace F) (m:ℕ):
  Nonempty (residue F v m ≃+ (Fin v.localDegree → ZMod ((v.p:ℕ)^m))):=by
 exact Proof.residue_equiv F v m
def finitePacket (σ:Scale) (F:Level) (v:FPlace F) (d:ℝ):Packet σ where
 word n:=residue F v (tailLog F v (σ.k n) d)
 idx:=Fin v.localDegree
 radix n:=(v.p:ℕ)^tailLog F v (σ.k n) d
 radix_pos _:=pow_pos v.p.property.pos _
 equiv _:=residue_equiv ..
 width:=d⁺
 width_nonneg:=posPart_nonneg _
 limit:=limit_tailLog ..
def slotPacket (σ:Scale) (F:Level) (v:Place F) (d:ℝ):Packet σ:=
 match v with
 | .finite v => finitePacket σ F v d
 | .infinite v => digitPacket σ (Fin v.localDegree) d
def slot {σ:Scale} (c:Coords σ) (F:Level) (v:Place F) (_h d:ℝ):CountCat σ:=
 (slotPacket σ F v d).tape c
variable {σ:Scale} (c:Coords σ) (F:Level)
def archLift (v:IPlace F) (h d:ℝ) (σ:Scale) (n:ℕ)
  (z:Fin v.localDegree → Digit (σ.k n) d):v.Completion:=
 (Module.finBasis ℝ v.Completion).equivFun.symm
  (fun i => ((z i).val:ℝ)*σ.rad n (h-d))
def slotLift (v:Place F) (h d:ℝ) (n:ℕ):
  slot c F v h d n → c n → v.Completion:=
 match v with
 | .finite v => fun z j =>
   let a:residue F v (tailLog F v (σ.k n) d):=z j
   rho F v (σ.k n) h*(a.out:v.Completion)
 | .infinite v => fun z j => archLift F v h d σ n (z j)
def Near (σ:Scale) {I A:ℕ → Type} {K:Type} [SeminormedAddCommGroup K]
  (r:ℝ) (x:Lists I A K):Prop:=
 ∃ y,LocalBB σ r y∧cost σ (x-y)=0
variable (v:Place F) (h d:ℝ) (I:Index)
def slotDecode (z : ∀ n,I n → slot c F v h d n):Lists I c v.Completion:=
 fun n i => slotLift c F v h d n (z n i)
open Classical in
def slotRead (x:Lists I c v.Completion):(slot c F v h d).Test I:=
 if g : ∃ z,Near σ (h-d) (x-slotDecode c F v h d I z) then
  (slot c F v h d).test I g.choose
 else 0
structure SlotRealization:Prop where
 bound (z):LocalBB σ h (slotDecode c F v h d I z)
 carry (z z'):Near σ (h-d) (slotDecode c F v h d I (z+z') -
  (slotDecode c F v h d I z+slotDecode c F v h d I z'))
 cover {x:Lists I c v.Completion} (hx:LocalBB σ h x):
  ∃ z,Near σ (h-d) (x-slotDecode c F v h d I z)
 faithful (z) (hz:Near σ (h-d) (slotDecode c F v h d I z)):cost σ z=0
open CategoryTheory
def slotMap (c c':Coords σ) (F:Level) (v:Place F) (h d h' d':ℝ)
  (M:Mat c c' v.Completion):
  slot c F v h d ⟶ slot c' F v h' d':=
 CountCat.byRule fun I u u' =>
  ∃ x,LocalBB σ h x∧slotRead c F v h d I x=u ∧
   slotRead c' F v h' d' I (run M x)=u'
end CurveBSD.BSD.P2.Count
end
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.Bound
class Controls (P:Type*) [AddCommGroup P] where
 controlled : ∀ {I:Type},(I → ℝ) → (I → P) → Prop
 const : ∀ {I:Type} (u:I → ℝ) (x:P),controlled u (fun _ => x)
 add : ∀ {I:Type} {u:I → ℝ} {f g:I → P},
  controlled u f → controlled u g → controlled u (fun i => f i+g i)
 neg : ∀ {I:Type} {u:I → ℝ} {f:I → P},controlled u f → controlled u (fun i => -f i)
 ite : ∀ {I:Type} {u:I → ℝ} {f g:I → P} (p:I → Prop) [DecidablePred p],
  controlled u f → controlled u g → controlled u (fun i => if p i then f i else g i)
 reindex : ∀ {I J:Type} {u:I → ℝ} {v:J → ℝ} {f:I → P} (r:J → I),
  Lin v (u∘r) → controlled u f → controlled v (f∘r)
variable {I J:Type} {u:I → ℝ} {v:J → ℝ}
variable {P:Type*} [AddCommGroup P] [Controls P]
def Controlled (u:I → ℝ) (f:I → P):Prop:=Controls.controlled u f
namespace Controlled
variable {f g:I → P}
lemma const (u:I → ℝ) (x:P):Controlled u (fun _ => x):=Controls.const u x
lemma add (hf:Controlled u f) (hg:Controlled u g):
  Controlled u (fun i => f i+g i):=Controls.add hf hg
lemma neg (hf:Controlled u f):Controlled u (fun i => -f i):=Controls.neg hf
lemma sub (hf:Controlled u f) (hg:Controlled u g):
  Controlled u (fun i => f i-g i):=by simpa [sub_eq_add_neg] using hf.add hg.neg
lemma reindex (hf:Controlled u f) (r:J → I) (hr:Lin v (u∘r)):
  Controlled v (fun j => f (r j)):=
 Controls.reindex r hr hf
end Controlled
instance:Controls ℝ where
 controlled u f:=ExpLin u f
 const:=ExpLin.const
 add:=ExpLin.add
 neg:=ExpLin.neg
 ite p:=ExpLin.ite p
 reindex r hr h:=(h.comp r).mono hr
structure Ctrl (u:I → ℝ) (P:Type*) [AddCommGroup P] [Controls P] where
 val:I → P
 controlled:Controlled u val
lemma Ctrl.ext {u:I → ℝ} {P:Type*} [AddCommGroup P] [Controls P] {a₁ a₂:Ctrl u P}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Ctrl.mk.injEq]
 exact h1
namespace Ctrl
instance:CoeFun (Ctrl u P) (fun _ => I → P):=⟨val⟩
@[simp]
lemma mk_apply (f:I → P) (h:Controlled u f) (i:I):
  (Ctrl.mk f h) i=f i:=rfl
lemma expLin (f:Ctrl u ℝ):ExpLin u f:=f.controlled
lemma inj:Function.Injective (val (u:=u) (P:=P)):=fun _ _ h => Ctrl.ext h
instance:Zero (Ctrl u P):=⟨⟨0,Controlled.const _ _⟩⟩
instance:Add (Ctrl u P):=⟨fun f g => ⟨f.val+g.val,f.controlled.add g.controlled⟩⟩
instance:Neg (Ctrl u P):=⟨fun f => ⟨-f.val,f.controlled.neg⟩⟩
instance:Sub (Ctrl u P):=⟨fun f g => ⟨f.val-g.val,f.controlled.sub g.controlled⟩⟩
def subgp (u:I → ℝ):AddSubgroup (I → P) :=
 { carrier:={f | Controlled u f}
 , add_mem':=Controlled.add
 , zero_mem':=Controlled.const _ _
 , neg_mem':=Controlled.neg }
instance:SMul ℕ (Ctrl u P):=
 ⟨fun n f => ⟨n•f.val,(subgp (u:=u)).nsmul_mem f.controlled _⟩⟩
instance:SMul ℤ (Ctrl u P):=
 ⟨fun n f => ⟨n•f.val,(subgp (u:=u)).zsmul_mem f.controlled _⟩⟩
instance:AddCommGroup (Ctrl u P):=
 inj.addCommGroup val rfl (by intros; rfl) (by intros; rfl) (by intros; rfl)
  (by intros; rfl) (by intros; rfl)
@[simp] theorem zero_apply (i):(0:Ctrl u P) i=0:=rfl
@[simp] theorem add_apply (f g:Ctrl u P) (i):(f+g) i=f i+g i:=rfl
@[simp] theorem neg_apply (f:Ctrl u P) (i):(-f) i = -f i:=rfl
@[simp] theorem sub_apply (f g:Ctrl u P) (i):(f-g) i=f i-g i:=rfl
@[simp] theorem nsmul_apply (n:ℕ) (f:Ctrl u P) (i):(n•f) i=n•f i:=rfl
@[simp] theorem zsmul_apply (n:ℤ) (f:Ctrl u P) (i):(n•f) i=n•f i:=rfl
def eval (u:I → ℝ) (i:I):Ctrl u P →+ P:=
 ⟨⟨fun f => f i,rfl⟩,by intros; rfl⟩
@[simp] theorem sum_apply {K:Type*} (s:Finset K) (f:K → Ctrl u P) (i):
  (∑ j∈s,f j) i = ∑ j∈s,f j i:=map_sum (eval u i) f s
def const (u:I → ℝ):P →+ Ctrl u P:=
 ⟨⟨fun p => ⟨_,Controlled.const u p⟩,rfl⟩,by intros; rfl⟩
@[simp] theorem const_apply (p:P) (i):const u p i=p:=rfl
def reindex (r:J → I) (hr:Lin v (u∘r)):Ctrl u P →+ Ctrl v P:=
 ⟨⟨fun f => ⟨_,f.controlled.reindex r hr⟩,rfl⟩,by intros; rfl⟩
@[simp] theorem reindex_apply (r:J → I) (hr:Lin v (u∘r)) (f:Ctrl u P) (j):
  reindex r hr f j=f (r j):=rfl
instance [PartialOrder P]:PartialOrder (Ctrl u P) := .lift val inj
instance [PartialOrder P] [IsOrderedAddMonoid P]:IsOrderedAddMonoid (Ctrl u P) :=
 { add_le_add_left _ _ h f i:=add_le_add_left (h i) (f i) }
end Ctrl
class ControlsLattice (P:Type*) [AddCommGroup P] [Controls P] [Lattice P]:Prop where
 sup : ∀ {I:Type} {u:I → ℝ} {f g:I → P},
  Controlled u f → Controlled u g → Controlled u (fun i => f i⊔g i)
 inf : ∀ {I:Type} {u:I → ℝ} {f g:I → P},
  Controlled u f → Controlled u g → Controlled u (fun i => f i⊓g i)
instance:ControlsLattice ℝ where
 sup:=ExpLin.max
 inf:=ExpLin.min
namespace Ctrl
section Lattice
variable [Lattice P] [ControlsLattice P]
instance:Max (Ctrl u P):=⟨fun f g => ⟨_,ControlsLattice.sup f.controlled g.controlled⟩⟩
instance:Min (Ctrl u P):=⟨fun f g => ⟨_,ControlsLattice.inf f.controlled g.controlled⟩⟩
instance:Lattice (Ctrl u P):=
 inj.lattice val Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)
@[simp] theorem sup_apply (f g:Ctrl u P) (i):(f⊔g) i=f i⊔g i:=rfl
@[simp] theorem inf_apply (f g:Ctrl u P) (i):(f⊓g) i=f i⊓g i:=rfl
@[simp] theorem abs_apply (f:Ctrl u P) (i) : |f| i = |f i| := rfl
end Lattice
instance [Apart P]:Apart (Ctrl u P) where
 apart f g := ∀ i,apart (f i) (g i)
 symm _ _ h i:=Apart.symm (h i)
 zero_left _ _:=Apart.zero_left _
instance [Nulls P]:Nulls (Ctrl u P) where
 subgroup:=
  { carrier:={f | ∀ i,f i∈nulls P}
    , zero_mem':=fun _ => AddSubgroup.zero_mem _
    , add_mem':=fun hf hg i => (nulls P).add_mem (hf i) (hg i)
    , neg_mem':=fun hf i => (nulls P).neg_mem (hf i) }
end Ctrl
section Mass
variable [PartialOrder P] [Mass P ℝ]
variable (P) in
class ControlsMass:Prop where
 mass_control : ∀ {I:Type} {u:I → ℝ} {f:I → P},
  Controlled u f → ExpLin u (fun i => mass (f i))
variable [ControlsMass P]
instance:Mass (Ctrl u P) (Ctrl u ℝ) where
 mass:=
  { toFun:=fun f => ⟨_,ControlsMass.mass_control f.controlled⟩
    map_zero':=Ctrl.ext (funext fun _ => map_zero mass)
    map_add':=fun _ _ => Ctrl.ext (funext fun _ => map_add mass _ _)
    monotone':=fun _ _ h i => mass.monotone' (h i) }
@[simp] theorem Ctrl.mass_apply (f:Ctrl u P) (i):mass f i=mass (f i):=rfl
end Mass
section Flip
variable [PartialOrder P] [SeamFlip P]
variable (P) in
class ControlsFlip:Prop where
 rev_control : ∀ {I:Type} {u:I → ℝ} {f:I → P},
  Controlled u f → Controlled u (fun i => rev (f i))
variable [ControlsFlip P]
instance:SeamFlip (Ctrl u P) where
 rev:=
  { toFun:=fun f => ⟨_,ControlsFlip.rev_control f.controlled⟩
    map_zero':=Ctrl.ext (funext fun _ => map_zero rev)
    map_add':=fun _ _ => Ctrl.ext (funext fun _ => map_add rev _ _)
    monotone':=fun _ _ h i => rev.monotone' (h i) }
 rev_rev _:=Ctrl.ext (funext fun _ => SeamFlip.rev_rev _)
@[simp] theorem Ctrl.rev_apply (f:Ctrl u P) (i):rev f i=rev (f i):=rfl
end Flip
namespace Ctrl
instance:One (Ctrl u ℝ):=⟨const u 1⟩
instance:NatCast (Ctrl u ℝ):=⟨fun n => const u n⟩
instance:IntCast (Ctrl u ℝ):=⟨fun n => const u n⟩
instance:Mul (Ctrl u ℝ):=
 ⟨fun f g => ⟨_,f.expLin.mul g.expLin⟩⟩
instance:Pow (Ctrl u ℝ) ℕ:=
 ⟨fun f n => ⟨_,f.expLin.pow n⟩⟩
instance:CommRing (Ctrl u ℝ):=by
 apply inj.commRing val <;> intros <;> rfl
@[simp] theorem one_apply (i):(1:Ctrl u ℝ) i=1:=rfl
@[simp] theorem natCast_apply (n:ℕ) (i):(n:Ctrl u ℝ) i=n:=rfl
@[simp] theorem intCast_apply (n:ℤ) (i):(n:Ctrl u ℝ) i=n:=rfl
@[simp] theorem mul_apply (f g:Ctrl u ℝ) (i):(f*g) i=f i*g i:=rfl
@[simp] theorem pow_apply (f:Ctrl u ℝ) (n:ℕ) (i):(f^n) i=(f i)^n:=rfl
instance:IsOrderedRing (Ctrl u ℝ) where
 zero_le_one _:=zero_le_one
 mul_le_mul_of_nonneg_left _ h _ _ h' i:=mul_le_mul_of_nonneg_left (h' i) (h i)
 mul_le_mul_of_nonneg_right _ h _ _ h' i:=mul_le_mul_of_nonneg_right (h' i) (h i)
end Ctrl
section Module
variable [Module ℝ P]
variable (P) in
class ControlsSMul:Prop where
 smul_control : ∀ {I:Type} {u:I → ℝ} {c:I → ℝ} {f:I → P},
  ExpLin u c → Controlled u f → Controlled u (fun i => c i•f i)
instance:ControlsSMul ℝ where smul_control:=ExpLin.mul
variable [ControlsSMul P]
instance:Module (Ctrl u ℝ) (Ctrl u P) :=
 { smul c f:=⟨_,ControlsSMul.smul_control c.expLin f.controlled⟩
 , mul_smul _ _ _:=Ctrl.ext (funext fun _ => mul_smul _ _ _)
 , one_smul _:=Ctrl.ext (funext fun _ => one_smul ℝ _)
 , smul_zero _:=Ctrl.ext (funext fun _ => smul_zero _)
 , zero_smul _:=Ctrl.ext (funext fun _ => zero_smul ℝ _)
 , smul_add _ _ _:=Ctrl.ext (funext fun _ => smul_add _ _ _)
 , add_smul _ _ _:=Ctrl.ext (funext fun _ => add_smul _ _ _) }
def Ctrl.constRing (u:I → ℝ):ℝ →+* Ctrl u ℝ where
 __:=Ctrl.const u
 map_one':=rfl
 map_mul' _ _:=rfl
instance:Module ℝ (Ctrl u P):=Module.compHom _ (Ctrl.constRing u)
@[simp] theorem Ctrl.smul_apply (c:Ctrl u ℝ) (f:Ctrl u P) (i):
  (c•f) i=c i•f i:=rfl
@[simp] theorem Ctrl.real_smul_apply (c:ℝ) (f:Ctrl u P) (i):
  (c•f) i=c•f i:=rfl
end Module
end CurveBSD.BSD.P2
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {G H:GS R}
namespace Biext
variable (P:Biext G H)
variable {f:R →+* S} {g:R →+* T} {k:R →+* U}
@[simp] theorem map_id (x:(P.obj f).E):P.map (g:=f) (.id S) rfl x=x:=by
 apply P.frame.injective
 rw [frame_map,LineBundle.mapTotal_id]
@[simp] theorem map_smul (i:S →+* T) (h:i.comp f=g) (r:Sˣ) (x:(P.obj f).E):
  P.map i h (r•x)=Units.map i.toMonoidHom r•P.map i h x:=by
 apply P.frame.injective
 rw [frame_map,frame_smul,frame_smul,frame_map,LineBundle.mapTotal_smul]
@[simp] theorem fst_frame_symm (x:P.line.Total f):
  (P.obj f).fst (P.frame.symm x)=x.point.1:=by
 simpa using (congrArg Prod.fst (P.point_frame (P.frame.symm x))).symm
@[simp] theorem snd_frame_symm (x:P.line.Total f):
  (P.obj f).snd (P.frame.symm x)=x.point.2:=by
 simpa using (congrArg Prod.snd (P.point_frame (P.frame.symm x))).symm
def pick [IsLocalRing S] (a:G.pt f) (b:H.pt f):(P.obj f).E:=
 P.frame.symm ⟨(a,b),(inferInstance:Nonempty _).some⟩
@[simp] theorem fst_pick [IsLocalRing S] (a:G.pt f) (b:H.pt f):
  (P.obj f).fst (P.pick a b)=a:=P.fst_frame_symm _
@[simp] theorem snd_pick [IsLocalRing S] (a:G.pt f) (b:H.pt f):
  (P.obj f).snd (P.pick a b)=b:=P.snd_frame_symm _
@[simp] theorem fst_map_eq (i:S →+* T) (h:i.comp f=g) (x):
  (P.obj g).fst (P.map i h x)=G.map i h ((P.obj f).fst x):=P.fst_map ..
@[simp] theorem snd_map_eq (i:S →+* T) (h:i.comp f=g) (x):
  (P.obj g).snd (P.map i h x)=H.map i h ((P.obj f).snd x):=P.snd_map ..
end Biext
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
variable {G H:Rig} {A B C:G} {X:Raw G}
abbrev tPow (A:G) (n:ℕ):G:=Nat.rec (𝟙_ G) (fun _ Q => Q ⊗ A) n
def tenPow (x:X.pt A):(n:ℕ) → X.pt (tPow A n)
 | 0 => 0
 | n+1 => (Device.ten _ (tenPow x n) x)
lemma tenPow_zero (x:X.pt A):tenPow x 0=(0:X.pt (𝟙_ G)):=rfl
lemma tenPow_succ (x:X.pt A) (n:ℕ):tenPow x (n+1)=(Device.ten _ (tenPow x n) x):=rfl
lemma tenPow_zero_state (X:Raw G) (A:G) (n:ℕ):
  tenPow (0:X.pt A) n=0:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [tenPow_succ,ih,Raw.ten_zero_zero]
@[simp] theorem vol_tenPow (x:X.pt A) (n:ℕ):
  vol (tenPow x n)=n*vol x:=by
 induction n with
 | zero => rw [tenPow_zero,vol_zero,Nat.cast_zero,zero_mul]
 | succ n ih => rw [tenPow_succ,Raw.vol_ten,ih,Nat.cast_succ,add_mul,one_mul]
lemma dist_tenPow_le (x y:X.pt A) (n:ℕ):
  dist (tenPow x n) (tenPow y n)≤n*dist x y:=by
 induction n with
 | zero => rw [tenPow_zero,tenPow_zero,dist_self,Nat.cast_zero,zero_mul]
 | succ n ih =>
   rw [tenPow_succ,tenPow_succ,Nat.cast_succ,add_mul,one_mul]
   exact (Device.dist_ten_le ..).trans (add_le_add_left ih _)
lemma tenPow_shift (t:ℝ) (x:X.pt A) (n:ℕ):
  tenPow (shift t x) n=shift (n*t) (tenPow x n):=by
 induction n with
 | zero => simp only [tenPow_zero,Nat.cast_zero,zero_mul,shift_zero]
 | succ n ih =>
   rw [tenPow_succ,tenPow_succ,Nat.cast_succ,ih,Raw.shift_ten,
    Raw.ten_shift,add_mul,one_mul,shift_shift]
def tPowMul (A B:G):(n:ℕ) → (tPow (A ⊗ B) n ≅ tPow A n ⊗ tPow B n)
 | 0 => (λ_ (𝟙_ G)).symm
 | n+1 => (tPowMul A B n ▷ᵢ (A ⊗ B)) ≪≫ shuffle4 ..
lemma act_tPowMul (x:X.pt A) (y:X.pt B) (n:ℕ):
  (Device.act _ (tPowMul A B n) (tenPow ((Device.ten _ x y)) n))=(Device.ten _ (tenPow x n) (tenPow y n)):=by
 induction n with
 | zero => rw [tenPow_zero,tenPow_zero,tenPow_zero,Raw.ten_zero_zero,Raw.act_zero]
 | succ n ih =>
   rw [tenPow_succ,tenPow_succ,tenPow_succ,tPowMul,Device.act_trans,
    Device.act_whiskerRight,ih,Device.act_shuffle4]
open Functor.Monoidal
lemma map_tenPow {Y:Raw G} (f : ∀ {A},X.pt A → Y.pt A)
  (zero:f (0:X.pt (𝟙_ G))=0)
  (ten : ∀ {A B} (x:X.pt A) (y:X.pt B),f ((Device.ten _ x y))=(Device.ten _ (f x) (f y)))
  (x:X.pt A) (n:ℕ):
  f (tenPow x n)=tenPow (f x) n:=by
 induction n with
 | zero => exact zero
 | succ n ih => rw [tenPow_succ,tenPow_succ,ten,ih]
inductive Test {G:Rig}:G → Type
 | zero (A:G):Test A
 | shift {A:G} (r:ℝ) (x:Test A):Test A
 | act {A B:G} (e:A ≅ B) (x:Test A):Test B
 | blk {A B C:G} (s:SumFrame A B C) (x:Test A) (y:Test B):Test C
 | ten {A B:G} (x:Test A) (y:Test B):Test (A ⊗ B)
namespace Test
def eval (X:Raw G):{A:G} → Test A → X.pt A
 | _, .zero .. => 0
 | _, .shift r x => H2.shift r (x.eval X)
 | _, .act e x => (Device.act _ e (x.eval X))
 | _, .blk s x y => (Raw.blk _ s (x.eval X) (y.eval X))
 | _, .ten x y => (Device.ten _ (x.eval X) (y.eval X))
@[simp] theorem eval_zero (X:Raw G) (A:G):eval X (.zero A)=0:=rfl
@[simp] theorem eval_shift (X:Raw G) (r:ℝ) (x:Test A):
  eval X (.shift r x)=H2.shift r (x.eval X):=rfl
@[simp] theorem eval_act (X:Raw G) (e:A ≅ B) (x:Test A):
  eval X (.act e x)=(Device.act _ e (x.eval X)):=rfl
@[simp] theorem eval_blk (X:Raw G) (s:SumFrame A B C) (x y):
  eval X (.blk s x y)=(Raw.blk _ s (x.eval X) (y.eval X)):=rfl
@[simp] theorem eval_ten (X:Raw G) (x:Test A) (y:Test B):
  eval X (.ten x y)=(Device.ten _ (x.eval X) (y.eval X)):=rfl
def pow (x:Test A):(n:ℕ) → Test (tPow A n)
 | 0 => .zero _
 | n+1 => .ten (pow x n) x
@[simp] theorem eval_pow (X:Raw G) (x:Test A) (n:ℕ):
  eval X (x.pow n)=tenPow (x.eval X) n:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [pow,eval_ten,ih,tenPow_succ]
def rescale (t:ℝ):{A:G} → Test A → Test A
 | _, .zero .. => .zero _
 | _, .shift r x => .shift (t*r) (x.rescale t)
 | _, .act e x => .act e (x.rescale t)
 | _, .blk s x y => .blk s (x.rescale t) (y.rescale t)
 | _, .ten x y => .ten (x.rescale t) (y.rescale t)
@[simp] theorem rescale_one (x:Test A):x.rescale 1=x:=by
 induction x <;> simp [rescale, *]
@[simp] theorem rescale_rescale (s t:ℝ) (x:Test A):
  (x.rescale t).rescale s=x.rescale (s*t):=by
 induction x <;> simp only [rescale, *, mul_assoc]
def map (F:G ⥤ H) [F.Monoidal] [F.Additive]:
  {A:G} → Test A → Test (F.obj A)
 | _, .zero .. => .zero _
 | _, .shift r x => .shift r (x.map F)
 | _, .act e x => .act (F.mapIso e) (x.map F)
 | _, .blk s x y => .blk (s.image F) (x.map F) (y.map F)
 | _, .ten x y => .act (μIso F _ _) (.ten (x.map F) (y.map F))
lemma naturality {Y:Raw H} (F:G ⥤ H) [F.Monoidal] [F.Additive] (t:ℝ)
  (f : ∀ {A},X.pt A → Y.pt (F.obj A))
  (z : ∀ A,f (0:X.pt A)=0)
  (sh : ∀ {A} (r:ℝ) (x:X.pt A),f (H2.shift r x)=H2.shift (t*r) (f x))
  (ac : ∀ {A B} (e:A ≅ B) x,f ((Device.act _ e x))=(Device.act _ (F.mapIso e) (f x)))
  (bl : ∀ {A B C} (s:SumFrame A B C) x y,f (Raw.blk _ s x y)=(Raw.blk _ (s.image F) (f x) (f y)))
  (te : ∀ {A B} (x:X.pt A) (y:X.pt B),
   f ((Device.ten _ x y))=(Device.act _ (μIso F _ _) (((Device.ten _ (f x) (f y))))))
  (x:Test A):
  f (x.eval X)=((x.rescale t).map F).eval Y:=by
 induction x <;> simp [*, rescale,map]
lemma naturality_id {Y:Raw G} (t:ℝ)
  (f : ∀ {A},X.pt A → Y.pt A)
  (z : ∀ A,f (0:X.pt A)=0)
  (sh : ∀ {A} (r:ℝ) (x:X.pt A),f (H2.shift r x)=H2.shift (t*r) (f x))
  (ac : ∀ {A B} (e:A ≅ B) x,f ((Device.act _ e x))=(Device.act _ e (f x)))
  (bl : ∀ {A B C} (s:SumFrame A B C) x y,f (Raw.blk _ s x y)=(Raw.blk _ s (f x) (f y)))
  (te : ∀ {A B} (x:X.pt A) (y:X.pt B),f ((Device.ten _ x y))=(Device.ten _ (f x) (f y)))
  (x:Test A):
  f (x.eval X)=(x.rescale t).eval Y:=by
 induction x <;> simp [*, rescale]
end Test
namespace Raw
def isoSetoid (X:Raw G):Setoid (Σ A,X.pt A) where
 r x y := ∃ e:x.1 ≅ y.1,(Device.act _ e x.2)=y.2
 iseqv:={
  refl _:=⟨.refl _,Device.act_refl ..⟩
  symm:=fun ⟨e,h⟩ => ⟨e.symm,by rw [← h,Device.symm_act_act]⟩
  trans:=fun ⟨e,h⟩ ⟨f,k⟩ => ⟨e ≪≫ f,by rw [Device.act_trans,h,k]⟩ }
def Orbit (X:Raw G):=Quotient X.isoSetoid
def orb (X:Raw G) (x:X.pt A):X.Orbit:=Quotient.mk _ ⟨A,x⟩
lemma orb_eq {x:X.pt A} {y:X.pt B}:
  X.orb x=X.orb y ↔ ∃ e:A ≅ B,(Device.act _ e x)=y:=
 Quotient.eq
@[simp] theorem orb_act (e:A ≅ B) (x:X.pt A):
  X.orb ((Device.act _ e x))=X.orb x:=(orb_eq.mpr ⟨e,rfl⟩).symm
lemma Orbit.induction {motive:X.Orbit → Prop}
  (h : ∀ A (x:X.pt A),motive (X.orb x)) (t:X.Orbit):motive t:=
 Quotient.inductionOn t (fun _ => h ..)
universe u
def Orbit.lift {α:Sort u} (f : ∀ {A},X.pt A → α)
  (h : ∀ {A B} (e:A ≅ B) (x:X.pt A),f ((Device.act _ e x))=f x):X.Orbit → α:=
 Quotient.lift (fun x => f x.2) (fun _ _ ⟨e,k⟩ => by rw [← k,h])
@[simp] theorem Orbit.lift_orb {α:Sort u} (f : ∀ {A},X.pt A → α) (h)
  (x:X.pt A):lift f h (X.orb x)=f x:=rfl
instance:Mul X.Orbit where
 mul:=Quotient.lift₂ (fun a b => X.orb ((Device.ten _ a.2 b.2)))
  (fun _ _ _ _ ⟨e,h⟩ ⟨f,k⟩ => orb_eq.mpr ⟨e ⊗ᵢ f,by rw [Device.act_tensor,h,k]⟩)
instance:One X.Orbit:=⟨X.orb (0:X.pt (𝟙_ G))⟩
@[simp] theorem orb_ten (x:X.pt A) (y:X.pt B):
  X.orb ((Device.ten _ x y))=X.orb x*X.orb y:=rfl
@[simp] theorem orb_unit (X:Raw G):X.orb (0:X.pt (𝟙_ G))=1:=rfl
instance:CommMonoid X.Orbit where
 one_mul:=by
  refine Orbit.induction fun A x => ?_
  exact orb_eq.mpr ⟨λ_ A,act_leftUnitor x⟩
 mul_one:=by
  refine Orbit.induction fun A x => ?_
  exact orb_eq.mpr ⟨ρ_ A,act_rightUnitor x⟩
 mul_comm:=by
  refine Orbit.induction fun A x => Orbit.induction fun B y => ?_
  exact orb_eq.mpr ⟨β_ A B,X.act_braid x y⟩
 mul_assoc:=by
  refine Orbit.induction fun A x => Orbit.induction fun B y => Orbit.induction fun C z => ?_
  exact orb_eq.mpr ⟨α_ A B C,X.act_assoc x y z⟩
@[simp] theorem orb_tenPow (x:X.pt A) (n:ℕ):
  X.orb (tenPow x n)=X.orb x^n:=by
 induction n with
 | zero => rw [pow_zero]; rfl
 | succ n ih => rw [pow_succ,tenPow_succ,orb_ten,ih]
lemma orb_blk_congr {A' B' C':G} {x:X.pt A} {y:X.pt B}
  {x':X.pt A'} {y':X.pt B'}
  (s:SumFrame A B C) (s':SumFrame A' B' C')
  (hx:X.orb x=X.orb x') (hy:X.orb y=X.orb y'):
  X.orb (Raw.blk _ s x y)=X.orb (Raw.blk _ s' x' y'):=by
 obtain ⟨e,he⟩:=orb_eq.mp hx
 obtain ⟨f,hf⟩:=orb_eq.mp hy
 exact orb_eq.mpr ⟨s.mapIso s' e f,by rw [act_mapIso_blk,he,hf]⟩
end Raw
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2.Raw
variable {G:Rig} {X:Raw G} {A B D E:G}
private def Paid (x y:X.Orbit) (a:ℝ):Prop:=
 ∀ ⦃A⦄ (p:X.pt A),X.orb p=x → ∃ E,Gd E (𝟙_ G) ∧
  ∃ (t:Test E) (q:X.pt A),
   X.orb q=y*X.orb (t.eval X)∧dist p q^2≤a
private lemma Paid.mk (p q:X.pt A) {y:X.Orbit} {a:ℝ}
  (h:Gd E (𝟙_ G)) (t:Test E)
  (hq:X.orb q=y*X.orb (t.eval X)) (hd:dist p q^2≤a):
  Paid (X.orb p) y a:=by
 intro A' p' h'
 obtain ⟨e,rfl⟩:=orb_eq.mp h'.symm
 exact ⟨E,h,t,(Device.act _ e q),by rwa [orb_act],by rwa [Device.dist_act]⟩
private lemma Paid.shift {x y:X.pt A} {r a:ℝ} (h:dist x (shift r y)^2≤a):
  Paid (X.orb x) (X.orb y) a:=by
 refine mk _ _ (.refl _) (.shift r (.zero _)) ?_ h
 symm
 rw [← orb_ten,Test.eval_shift,Test.eval_zero,ten_shift]
 exact orb_eq.mpr ⟨ρ_ A,by rw [Raw.act_shift,act_rightUnitor]⟩
private lemma Paid.append {x y:X.Orbit} {a:ℝ} (h:Paid x y a) (v:X.Orbit):
  Paid (x*v) (y*v) a:=by
 induction v using Orbit.induction with
 | _ B b =>
   induction x using Orbit.induction with
   | _ A x =>
     obtain ⟨E,g,t,q,hq,hd⟩:=h x rfl
     rw [← orb_ten]
     refine mk _ ((Device.ten _ q b)) g t ?_ (by rwa [Device.dist_ten_right])
     rw [orb_ten,hq,mul_right_comm]
private lemma Paid.stack (s:SumFrame A B D)
  {x:X.pt A} {y:X.pt B} {z:X.Orbit} {a b:ℝ}
  (hx:Paid (X.orb x) z a) (hy:Paid (X.orb y) z b):
  Paid (X.orb (Raw.blk _ s x y)) z (share A B*a+share B A*b):=by
 induction z using Orbit.induction with
 | _ C z =>
   obtain ⟨E,g,t,p,hp,h₁⟩:=hx x rfl
   obtain ⟨E',g',t',q,hq,h₂⟩:=hy y rfl
   obtain ⟨_,⟨d⟩⟩:=(g.trans g'.symm).sum
   refine mk _ (Raw.blk _ s p q) (d.gd₁.symm.trans g) (.blk d t t') ?_ ?_
   · rw [Test.eval_blk, ← orb_ten,ten_blk]
     exact orb_blk_congr _ _ hp hq
   · rw [dist_blk_sq]
     exact add_le_add (mul_le_mul_of_nonneg_left h₁ (share_pos ..).le)
      (mul_le_mul_of_nonneg_left h₂ (share_pos ..).le)
private lemma Paid.node (s:SumFrame A A D)
  {x y:X.pt A} {v z:X.Orbit} {a b:ℝ}
  (hx:Paid (X.orb x*v) z a) (hy:Paid (X.orb y*v) z b):
  Paid (X.orb (Raw.blk _ s x y)*v) z (1/2*a+1/2*b):=by
 induction v using Orbit.induction with
 | _ B w =>
   rw [← orb_ten] at hx hy ⊢
   rw [blk_ten, ← share_self (A ⊗ B)]
   exact stack _ hx hy
private lemma Paid.leaf {x y:X.Orbit} {C:ℝ}
  (hx : ∀ k:ℕ,Paid (x^k) (y^k) (C*k))
  (hy : ∀ k:ℕ,Paid (y^k) (x^k) (C*k))
  {n i j:ℕ} (h:i+j=2*n):
  Paid (x^i*y^j) (x^n*y^n) (C*|(i:ℝ)-n|):=by
 rcases le_total n i with hni | hin
 · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hni
   have h':=(hx k).append (x^n*y^j)
   rw [← mul_assoc, ← pow_add,mul_left_comm (y^k), ← pow_add,
    show k+j=n by omega,show k+n=i by omega] at h'
   have:(k:ℝ)=i-(n:ℝ):=by simp [hk]
   rwa [← this,abs_of_nonneg (Nat.cast_nonneg k)]
 · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hin
   have h':=(hy k).append (x^i*y^n)
   rw [mul_left_comm (y^k), ← pow_add, ← mul_assoc (x^k), ← pow_add,
    show k+n=j by omega,show k+i=n by omega] at h'
   have:(k:ℝ)=n-(i:ℝ):=by simp [hk]
   rwa [abs_sub_comm, ← this,abs_of_nonneg (Nat.cast_nonneg k)]
lemma balance (s:SumFrame A A D)
  {x y:X.pt A} {C:ℝ} (hC:0≤C)
  (thin : ∀ k:ℕ, ∃ t:ℝ,dist (tenPow x k) (shift t (tenPow y k))^2≤C*k)
  (n:ℕ):
  ∃ E,Gd E (𝟙_ G) ∧ ∃ (m:Test E) (e:(tPow A n ⊗ tPow A n) ⊗ E ≅ tPow D (2*n)),
   dist (tenPow (Raw.blk _ s x y) (2*n))
    ((Device.act _ e (((Device.ten _ (((Device.ten _ (tenPow x n) (tenPow y n)))) (m.eval X))))))^2 ≤
    C*Real.sqrt (2*n):=by
 let P (i j r:ℕ) (a:ℝ):=
  Paid (X.orb x^i*X.orb y^j*X.orb (Raw.blk _ s x y)^r)
   (X.orb x^n*X.orb y^n) (C*a)
 have hx (k:ℕ):Paid (X.orb x^k) (X.orb y^k) (C*k):=by
  obtain ⟨t,ht⟩:=thin k
  simpa only [orb_tenPow] using Paid.shift ht
 have hy (k:ℕ):Paid (X.orb y^k) (X.orb x^k) (C*k):=by
  obtain ⟨t,ht⟩:=thin k
  rw [← orb_tenPow, ← orb_tenPow]
  apply Paid.shift (r := -t)
  rw [dist_comm,dist_sq_shift] at ht ⊢
  rw [dist_comm]
  linarith only [ht]
 obtain ⟨a,ha,h⟩:=Budgeting.burn (2*n) (p:=1/2) (q:=1/2)
  (by norm_num) (by norm_num) (by norm_num) P (by
   intro i j hij
   unfold P
   rw [pow_zero,mul_one,Nat.cast_mul,Nat.cast_ofNat, ← mul_assoc (1/2:ℝ)]
   norm_num
   exact Paid.leaf hx hy hij) (by
   intro i j r a b _ hi hj
   unfold P at *
   rw [pow_succ',mul_assoc (X.orb x),mul_assoc (X.orb x)] at hi
   rw [pow_succ',mul_left_comm,mul_assoc] at hj
   rw [pow_succ',mul_left_comm,mul_add,mul_left_comm C,mul_left_comm C]
   exact Paid.node s hi hj)
 unfold P at h
 rw [pow_zero,pow_zero,mul_one,one_mul] at h
 obtain ⟨E,hE,m,q,hq,hd⟩:=h _ (orb_tenPow ..)
 rw [← orb_tenPow, ← orb_tenPow, ← orb_ten, ← orb_ten] at hq
 obtain ⟨e,rfl⟩:=orb_eq.mp hq.symm
 refine ⟨E,hE,m,e,hd.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hC)⟩
 simpa using ha
lemma padding {α:Type*} [AddCommMonoid α]
  (P : ∀ {A},X.pt A → α → Prop)
  (zero : ∀ A,P (0:X.pt A) 0)
  (act : ∀ {A B} (e:A ≅ B) {x a},P x a → P ((Device.act _ e x)) a)
  (peel : ∀ {A B D} (s:SumFrame A B D) {y a},P (Raw.blk _ s 0 y) a → P y a)
  (double : ∀ {A D} (s:SumFrame A A D) {x y a b},P x a → P y b → P (Raw.blk _ s x y) (a+b))
  (s:SumFrame A B D) {x y a b}
  (hx:P x a) (hy:P y b):P (Raw.blk _ s x y) (a+b):=by
 induction n:cnt D using Nat.strong_induction_on generalizing A B D x y a b with
 | ind n ih =>
   suffices aux : ∀ {A B} (s:SumFrame A B D),cnt A≤cnt B →
     ∀ {x y a b},P x a → P y b → P (Raw.blk _ s x y) (a+b) by
    rcases le_total (cnt A) (cnt B) with h | h
    · exact aux s h hx hy
    · rw [← blk_swap,add_comm]
      exact aux s.swap h hy hx
   intro A B s h x y a b hx hy
   obtain ⟨_,⟨t⟩⟩:=(Gd.refl B).sum
   rcases h.eq_or_lt with h | h
   · obtain ⟨e⟩:=s.gd.iso h
     simpa using act (t.mapIso s e.symm (.refl _)) (double t (act e hx) hy)
   obtain ⟨U,g,k⟩:=gd_count B (cnt B-cnt A) (by omega)
   obtain ⟨l⟩:=gd_frame g.symm s.gd (by omega)
   apply peel (t.assoc l s)
   rw [blk_assoc]
   apply double t _ hy
   simpa using ih (cnt B) (by have:=s.cnt_eq; have:=cnt_pos A; omega)
    l (zero _) hx rfl
lemma padding_closure
  (P : ∀ {A},X.pt A → Prop)
  (zero : ∀ A,P (0:X.pt A))
  (act : ∀ {A B} (e:A ≅ B) {x},P x → P ((Device.act _ e x)))
  (peel : ∀ {A B D} (s:SumFrame A B D) {y},P (Raw.blk _ s 0 y) → P y)
  (double : ∀ {A D} (s:SumFrame A A D) {x y},P x → P y → P (Raw.blk _ s x y))
  (s:SumFrame A B D) {x y}
  (hx:P x) (hy:P y):P (Raw.blk _ s x y):=
 padding (fun x (_:ℕ) => P x) zero
  (by intros; exact act _ ‹_›)
  (by intros; exact peel _ ‹_›)
  (by intros; exact double _ ‹_› ‹_›)
  s (a:=0) (b:=0) hx hy
lemma balance_gap {g L C:ℝ}
  (h : ∀ n:ℕ, ∃ d:ℝ,d^2≤C*Real.sqrt (2*n) ∧
   (2*n)*g≤L*Real.sqrt (2*n)*d):g≤0:=by
 by_contra! hg
 have hh (n:ℕ):n*(2*g^2)≤(L^2*C)*Real.sqrt (2*n):=by
  obtain ⟨d,hd,hd'⟩:=h n
  by_cases hn:n=0
  · simp [hn]
  have hp:0<(2*(n:ℝ)):=by positivity
  have H:=pow_le_pow_left₀ (mul_nonneg hp.le hg.le) hd' 2
  rw [mul_pow,mul_pow (L*_),mul_pow L,Real.sq_sqrt hp.le] at H
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [H,mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg L) hp.le)]
 have bad:=Budgeting.vanish (a:=2*g^2) (C:=L^2*C) (L:=2) fun n =>
  ⟨_,by rw [Real.sq_sqrt (by positivity),mul_comm],hh n⟩
 exact (show 0<2*g^2 by positivity).not_ge bad
end BSD.H2.Raw
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace BSD.Common
local instance:MorphismProperty.RespectsIso (@IsFinite:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:MorphismProperty.RespectsIso (@Flat:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
variable {R S K:Type} [CommRing R] [CommRing S] [Field K]
namespace Sch
variable {X Y:Sch R}
class FiniteFree (X:Sch R):Prop extends Aff X where
 finite (X):Module.Finite R X.Func
 free (X):Module.Free R X.Func
noncomputable instance projection427L37p1:BsdAux.TypeOf (@FiniteFree.finite) := @FiniteFree.finite
noncomputable instance projection427L37p2:BsdAux.TypeOf (@FiniteFree.free) := @FiniteFree.free
def finOrder (X:Sch R):ℕ:=Module.finrank R X.Func
lemma of_coord [Algebra R S] [Module.Finite R S] [Module.Free R S] [X.Aff]
  (e:X.Func ≃ₐ[R] S):X.FiniteFree:=
 ⟨.equiv e.symm.toLinearEquiv, .of_equiv e.symm.toLinearEquiv⟩
lemma Univ.finiteFree [Algebra R S] [Module.Finite R S] [Module.Free R S]
  {x:X.pts S} (h:Univ x):X.FiniteFree:=
 have:=h.aff
 of_coord h.algEquiv
lemma Univ.finOrder [Algebra R S] {x:X.pts S} (h:Univ x):
  X.finOrder=Module.finrank R S:=h.algEquiv.toLinearEquiv.finrank_eq
instance (X:Sch R) [X.FiniteFree] (a:R →+* S):(X.bc a).FiniteFree:=
 letI:=a.toAlgebra
 of_coord (X.tensorFuncBc S).symm
lemma finOrder_bc (X:Sch R) [X.FiniteFree] [Nontrivial S] (a:R →+* S):
  (X.bc a).finOrder=X.finOrder:=
 have:=a.domain_nontrivial
 letI:=a.toAlgebra
 (X.tensorFuncBc S).symm.toLinearEquiv.finrank_eq.trans Module.finrank_baseChange
lemma trivial_univ (R:Type) [CommRing R]:(trivial R).Univ (a:=algebraMap R R) ⟨⟩:=
 univ_iff.mpr fun b => ⟨fun {i j} _ => Subtype.ext (i.property.trans j.property.symm),
  fun _ => ⟨⟨b,rfl⟩,rfl⟩⟩
instance:(trivial R).FiniteFree:=(trivial_univ R).finiteFree
@[simp] lemma finOrder_trivial [Nontrivial R]:(trivial R).finOrder=1:=
 (trivial_univ R).finOrder.trans (Module.finrank_self R)
instance [X.FiniteFree] [Y.FiniteFree]:(X.prod Y).FiniteFree:=
 of_coord (prodFuncEquiv X Y)
lemma finite_scheme_iff (X:Sch R) [X.Aff]:
  IsFinite X.scheme.hom ↔ Module.Finite R X.Func:=
 (prop_func X @IsFinite).trans ((IsFinite.SpecMap_iff _).trans RingHom.finite_algebraMap)
lemma flat_scheme_iff (X:Sch R) [X.Aff]:
  Flat X.scheme.hom ↔ Module.Flat R X.Func:=
 (prop_func X @Flat).trans (Flat.SpecMap_iff.trans RingHom.flat_algebraMap_iff)
lemma Aff.of_finite (h:IsFinite X.scheme.hom):X.Aff:=
 ⟨isAffine_of_isAffineHom X.scheme.hom⟩
lemma FiniteFree.isFinite (X:Sch R) [X.FiniteFree]:IsFinite X.scheme.hom:=
 (finite_scheme_iff X).mpr inferInstance
lemma FiniteFree.flat (X:Sch R) [X.FiniteFree]:Flat X.scheme.hom:=
 (flat_scheme_iff X).mpr inferInstance
lemma of_finite_flat [IsLocalRing R] (h:IsFinite X.scheme.hom) (k:Flat X.scheme.hom):
  X.FiniteFree:=
 have:=Aff.of_finite h
 have:=(finite_scheme_iff X).mp h
 have:=(flat_scheme_iff X).mp k
 ⟨inferInstance,Module.free_of_flat_of_isLocalRing⟩
lemma finiteFree_iff_finite (X:Sch K):X.FiniteFree ↔ IsFinite X.scheme.hom:=
 ⟨fun _ => FiniteFree.isFinite _,fun h =>
  have:=Aff.of_finite h
  ⟨(finite_scheme_iff X).mp h,inferInstance⟩⟩
lemma isClosedImmersion_of_mono [X.FiniteFree] [IsSeparated Y.scheme.hom]
  (f:X ⟶ Y) [h:Mono f]:IsClosedImmersion f.scheme.left:=
 have:IsFinite (f.scheme.left ≫ Y.scheme.hom):=by rw [Over.w]; exact FiniteFree.isFinite X
 (IsClosedImmersion.iff_isFinite_and_mono _).mpr
  ⟨IsFinite.of_comp _ Y.scheme.hom,(mono_scheme_iff f).mpr h⟩
variable [X.FiniteFree]
variable [Y.FiniteFree] [Nontrivial R]
end Sch
namespace GS
open Limits
abbrev FiniteFree (G:GS R):=G.space.FiniteFree
abbrev finOrder (G:GS R):=G.space.finOrder
variable {G H:GS R}
instance:(trivial R).FiniteFree:=inferInstanceAs (Sch.trivial R).FiniteFree
@[simp] lemma finOrder_trivial [Nontrivial R]:(trivial R).finOrder=1:=
 Sch.finOrder_trivial
lemma of_finite_flat [IsLocalRing R] (h:IsFinite G.scheme.hom) (k:Flat G.scheme.hom):
  G.FiniteFree:=
 Sch.of_finite_flat h k
lemma finiteFree_iff_finite (G:GS K):G.FiniteFree ↔ IsFinite G.scheme.hom:=
 Sch.finiteFree_iff_finite _
lemma mono_forget_iff (f:G ⟶ H):Mono f.space ↔ Mono f:=
 (Sch.mono_iff_app f.space).trans (mono_iff_app f).symm
section
variable [G.FiniteFree]
instance (p:R →+* S):(G.bc p).FiniteFree:=
 inferInstanceAs (G.space.bc p).FiniteFree
lemma finOrder_bc (G:GS R) [G.FiniteFree] [Nontrivial S] (p:R →+* S):
  (G.bc p).finOrder=G.finOrder:=
 G.space.finOrder_bc p
lemma finiteFree_separated:G.Separated:=
 have:IsFinite G.scheme.hom:=Sch.FiniteFree.isFinite G.space
 ⟨G.model,inferInstanceAs (IsSeparated G.scheme.hom)⟩
lemma finOrder_pos [Nontrivial R] (G:GS R) [G.FiniteFree]:0<G.finOrder:=
 (Module.finrank_pos_iff_of_free R G.Func).mpr (G.eval (0:G.pts R)).domain_nontrivial
lemma isClosedImmersion_of_mono [H.Separated] (f:G ⟶ H) [Mono f]:
  IsClosedImmersion f.scheme.left:=
 have:=(mono_forget_iff f).mpr inferInstance
 have:IsSeparated H.space.scheme.hom:=inferInstanceAs (IsSeparated H.scheme.hom)
 Sch.isClosedImmersion_of_mono f.space
variable [H.FiniteFree]
instance:(G.prod H).FiniteFree:=
 inferInstanceAs (G.space.prod H.space).FiniteFree
end
lemma isClosedImmersion_kerι [H.Separated] (f:G ⟶ H):
  IsClosedImmersion (kerι f).scheme.left:=by
 have:Mono (0:trivial R ⟶ H):=(isZero_trivial R).mono _
 exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
  (kerSquare f).scheme.flip (isClosedImmersion_of_mono (0:trivial R ⟶ H))
section
variable {G H:GS K} [G.FiniteFree]
lemma finiteFree_ker [H.Separated] (f:G ⟶ H):(ker f).FiniteFree:=by
 have:=isClosedImmersion_kerι f
 have:IsFinite G.scheme.hom:=Sch.FiniteFree.isFinite _
 exact (finiteFree_iff_finite _).mpr
  ((Over.w (kerι f).scheme) ▸
   (inferInstanceAs (IsFinite ((kerι f).scheme.left ≫ G.scheme.hom))))
instance [H.FiniteFree] (f:G ⟶ H):(ker f).FiniteFree:=
 have:=finiteFree_separated (G:=H)
 finiteFree_ker f
end
lemma finiteFree_ker_of_finite_flat [IsLocalRing R] (f:G ⟶ H)
  (h:IsFinite f.scheme.left) (k:Flat f.scheme.left):(ker f).FiniteFree:=by
 have hf:IsFinite (0:ker f ⟶ trivial R).scheme.left:=
  MorphismProperty.of_isPullback (P := @IsFinite) (kerSquare f).scheme h
 have hk:Flat (0:ker f ⟶ trivial R).scheme.left:=
  MorphismProperty.of_isPullback (P := @Flat) (kerSquare f).scheme k
 have:IsFinite (trivial R).scheme.hom:=Sch.FiniteFree.isFinite _
 have:Flat (trivial R).scheme.hom:=Sch.FiniteFree.flat _
 apply of_finite_flat <;> rw [← Over.w (0:ker f ⟶ trivial R).scheme] <;> infer_instance
lemma finiteFree_ker_of_finite {G H:GS K} (f:G ⟶ H)
  (h:IsFinite f.scheme.left):(ker f).FiniteFree:=by
 have hf:IsFinite (0:ker f ⟶ trivial K).scheme.left:=
  MorphismProperty.of_isPullback (P := @IsFinite) (kerSquare f).scheme h
 have:IsFinite (trivial K).scheme.hom:=Sch.FiniteFree.isFinite _
 rw [finiteFree_iff_finite, ← Over.w (0:ker f ⟶ trivial K).scheme]
 infer_instance
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open CategoryTheory BSD.SharedCat
open scoped MonoidalCategory Classical
universe u v
variable {d:Type}
structure Test (d:Type) where
 I:Type
 [finI:Fintype I]
 F:Format (Point d) I
 n:Type
 [finN:Fintype n]
 m:Type
 [finM:Fintype m]
 s:(I×n×m) → ℚ
 t:I → ℚ
noncomputable instance projection1881L36p1:BsdAux.TypeOf (@Test.finI) := @Test.finI
noncomputable instance projection1881L36p2:BsdAux.TypeOf (@Test.finN) := @Test.finN
noncomputable instance projection1881L36p3:BsdAux.TypeOf (@Test.finM) := @Test.finM
namespace Test
abbrev budget (T:Test d) (p:SVal d):=p (T.F.prod (ends T.n T.m)) T.s
abbrev price (T:Test d) (p:SVal d):=p T.F T.t
variable {C:Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]
def Factors (T:Test d) (X:C) {Y Z:C} (g:Y ⟶ Z):Prop:=
 ∃ (a:T.n → (Y ⟶ X)) (b:T.m → (X ⟶ Z)),
  ∀ i,T.t i•g = ∑ z:T.n×T.m,T.s (i,z)•(a z.1 ≫ b z.2)
end Test
section
variable {C:Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C]
def Safe (p:SVal d) (X:C):Prop:=
 ∀ (T:Test d) {Y Z:C} (g:Y ⟶ Z),T.Factors X g →
  T.price p*rk g≤T.budget p*len X
def Gaussian (C:Type u) [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C]:Prop:=
 ∀ (d:Type) [Fintype d] [Nonempty d], ∃ p:SVal d,
  Geometric p∧Geometric (reversed p) ∧ ∀ X:C,Safe p X
end
variable {C:Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
abbrev AVal (d:Type) (C:Type u) [Category.{v} C]:=
 ⦃I:Type⦄ → Format (Point d) I → ⦃Y Z:C⦄ → (I → (Y ⟶ Z)) → ℝ
def Gets {I J:Type} [Fintype I] (F:Format (Point d) I) {Y Z:C} (A:I → (Y ⟶ Z))
  (G:Format (Point d) J) {Y' Z':C} (B:J → (Y' ⟶ Z')):Prop:=
 ∃ (K:J×I → ℚ) (a:J×I → (Y' ⟶ Y)) (b:J×I → (Z ⟶ Z')),
  (G.prod F).Sep K∧(G.prod F).Local e a∧(G.prod F).Local 0 b ∧
  ∀ j,B j = ∑ i,K (j,i)•(a (j,i) ≫ A i ≫ b (j,i))
structure ArrayFun (d:Type) [Fintype d]
  (C:Type u) [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] where
 p:SVal d
 climate:Climate p
 size {Y Z:C}:(Y ⟶ Z) → ℝ
 val:AVal d C
 scalar {I} (F:Format (Point d) I) {Y Z:C} (g:Y ⟶ Z) (a:I → ℚ):
  val F (fun i => a i•g)=p F a*size g
 restrict {I J} [Fintype I] {F:Format (Point d) I} {G:Format (Point d) J}
   {Y Z Y' Z':C} {A:I → (Y ⟶ Z)} {B:J → (Y' ⟶ Z')}:
  Gets F A G B → val G B≤val F A
 add (s:Finset (Point d)) : ∃ k:ℝ,1≤k ∧
  ∀ {I} (F:Format (Point d) I),F.On s →
  ∀ {Y Z:C} (A B:I → (Y ⟶ Z)),
   val F (A+B)≤k*max (val F A) (val F B)
 mul {I J} (F:Format (Point d) I) (G:Format (Point d) J)
   {Y Z Y' Z':C} (A:I → (Y ⟶ Z)) (B:J → (Y' ⟶ Z')):
  val (F.prod G) (fun ij => A ij.1 ⊗ₘ B ij.2)=val F A*val G B
structure TensorFun (d:Type) [Fintype d]
  (C:Type u) [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C]
  [MonoidalCategory C] extends ArrayFun d C where
 geom:Geometric p
 size_eq {Y Z:C} (g:Y ⟶ Z):size g=rk g
namespace Gets
variable {I J:Type} [Fintype I] {F:Format (Point d) I} {G:Format (Point d) J}
variable {Y Z Y' Z':C}
end Gets
namespace ArrayFun
variable [Fintype d] [MonoidalCategory C] (ω:ArrayFun d C)
variable {I J:Type} {F:Format (Point d) I} {G:Format (Point d) J} {Y Z Y' Z':C}
end ArrayFun
end CurveBSD.BSD.P2.Gauss
end
end
