import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Stitch
import Conjectures.Bsd.ClosureDotPort02.C15MetricPlaceFinite
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Transfer
import Conjectures.Bsd.ClosureP03TowerExistence.FirstTower
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Widths
import Conjectures.Bsd.ClosureExportRadcomC06Ext7
import Conjectures.Bsd.ClosureC07KernelTheory.SheetOps

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/EC/Jet, C13/BuildMix, C15/StageProof and C15/Endpoint/Splitting.
   Uses W32 transport and the descent argument from ClosureStage3AxisFoundation. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.DirectC13C15
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.SpineP677.P709
open Conjectures.Bsd.SpineP677.Seeding
open MixStage

variable {a : ℕ} {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a}

theorem pointsAtRows [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    {hd : HorizontalData W T.E} (joint : JointAt Ps gs hd M)
    (supp : Endpoint.W32.Supported gs M) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  obtain ⟨core,_,_,_,cfg,rules,center,test,_⟩ := joint
  let : Laws M := core.toLaws
  let : Action M gs := core.toAction
  let : Fibres M gs (canonical T) := fibresOfCore hd
  exact pointsOfSupport cfg.pos rules center test supp

namespace Axis
open Filter CategoryTheory
open SeedEcTower SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15.Endpoint
open MegaC14C15.Endpoint.W32.L.CenterProof
open MegaC14C15.LitMult
open Curve
open scoped Classical

variable {E : Curve} {k : ℕ}

/-- Match a prescribed jet at one point. When the point differs from the
    origin we prescribe a zero at the origin independently. -/
theorem matchJet (q : E.Proj KB)
    (hk : 1 < k) (s : (E.X KB).Fn) (hs : s ∈ ((4*k) • E.theta KB).sects)
    (bit : Bit (s (R := LR.self KB) 0)) :
    ∃ t ∈ ((2*k) • E.theta KB).sects, Bit (t (R := LR.self KB) 0) ∧
      E.Van q k (s - t) := by
  let _ := cubeLaw
  let _ := jetDivision
  let _ := Curve.thetaPositive
  let _ := unaryRR
  let _ := unary
  have div := Line.HasDiv.nsmul_theta (E := E) (F := KB) (2*k)
  by_cases hq : q = 0
  · subst q
    obtain ⟨t,ht⟩ := div.jetSeq_surjective 0 (n := k) (by omega) (E.jetSeq 0 k s)
    change E.jetSeq 0 k t.val = E.jetSeq 0 k s at ht
    refine ⟨t.val,t.property,?_,Curve.van_iff_seq.mpr (by rw [map_sub,ht,sub_self])⟩
    have top : E.jet 0 0 t.val = E.jet 0 0 s := congrFun ht ⟨0,by omega⟩
    rw [Curve.jet_zero _ t.property, Curve.jet_zero _ hs] at top
    rwa [top]
  let p : Bool → E.Proj KB := fun b => bif b then q else 0
  let r : Bool → ℕ := fun b => bif b then k else 1
  have inj : Function.Injective p := by
    intro i j
    cases i <;> cases j <;> simp [p,hq,Ne.symm hq]
  have len : (↑(∑ i, r i) : ℤ) < ↑(2*k) := by
    rw [Fintype.sum_bool]
    change ((k+1 : ℕ) : ℤ) < ↑(2*k)
    omega
  let value (b : Bool) : Fin (r b) → KB :=
    if b then E.jetSeq (p b) (r b) s else 0
  obtain ⟨t,ht⟩ := div.jetSeqs_surjective p inj r len value
  have atQ : E.jetSeq q k t.val = E.jetSeq q k s := congrFun ht true
  have atZ : E.jetSeq 0 1 t.val = 0 := congrFun ht false
  exact ⟨t.val,t.property,Or.inl ((Curve.van_one_iff_eval 0 t.property).mp
    (Curve.van_iff_seq.mpr atZ)),Curve.van_iff_seq.mpr (by rw [map_sub,atQ,sub_self])⟩

/-- A common divisor for both halves on the specified infinitesimal disk.
    All sections have their prescribed full degrees. -/
theorem diskFactor (q : E.Proj KB) (hk : 1 < k) (s : Bool → (E.X KB).Fn)
    (hs : ∀ i, s i ∈ ((4*k) • E.theta KB).sects)
    (bit : ∀ i, Bit (s i (R := LR.self KB) 0)) :
    ∃ t : Bool → (E.X KB).Fn, (∀ i, t i ∈ ((2*k) • E.theta KB).sects) ∧
      (∀ i, Bit (t i (R := LR.self KB) 0)) ∧
      ∃ V ∈ ((2*k) • E.theta KB).sects, ∀ i, ∀ {R : LR KB} (x : E.X KB R),
        Ec.zAt E q x ^ k = 0 → s i x = t i x * V x := by
  let _ := cubeLaw
  let _ := jetDivision
  let _ := Curve.thetaPositive
  let _ := unaryRR
  let _ := unary
  choose t mem val jet using fun i => matchJet q hk (s i) (hs i) (bit i)
  have div := Line.HasDiv.nsmul_theta (E := E) (F := KB) (2*k)
  obtain ⟨V,hV⟩ := div.jetSeq_surjective q (n := k) (by omega) (E.jetSeq q k 1)
  change E.jetSeq q k V.val = E.jetSeq q k 1 at hV
  have hv : E.Van q k (1 - V.val) :=
    Curve.van_iff_seq.mpr (by rw [map_sub,hV,sub_self])
  refine ⟨t,mem,val,V.val,V.property,?_⟩
  intro i R x hx
  have vanish : E.Van q k (s i - t i * V.val) := by
    rw [show s i - t i * V.val = (s i - t i) + t i * (1 - V.val) by ring]
    exact (jet i).add (hv.mul_left _)
  have prod := Line.mul_mem (mem i) V.property
  rw [← add_nsmul, show 2*k+2*k = 4*k by omega] at prod
  obtain ⟨g,_,eq⟩ := vanish.divide (Submodule.sub_mem _ (hs i) prod)
  have e := congrArg (Fn.eval x) eq
  change (s i - t i * V.val) x = (E.zAt q ^ k * g) x at e
  rw [Fn.sub_apply, Fn.mul_apply, Fn.mul_apply, Fn.pow_apply, Curve.zAt_apply] at e
  exact sub_eq_zero.mp (e.trans ((congrArg (fun y => y * g x) hx).trans (zero_mul _)))

/-- W32 nilpotence translated to the actual weighted sum of the sites. -/
theorem atSum (P : Fin a → E.Point KB) (v : Fin a → ℤ)
    (ha : 0 < a) {D : ℕ} (hD : 0 < D)
    {R : LR KB} {w : Ec.world E R} (hw : Thick z P D w) :
    Ec.zAt E (∑ i, v i • P i).toProj
      (proj0 E (E.lin kbI color color (matrix v) w)) ^ halfIndex a D = 0 := by
  let f := (Curve.Proj.mapAddHom (algebraMap KB R)).comp (E.project KB).toAddMonoidHom
  let q (i : Fin a) : E.Proj R := Ec.projE E (z i) w
  let δ i := v i • (q i - f (P i))
  have eq : ∑ i, δ i = ∑ i, v i • q i - f (∑ i, v i • P i) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    exact smul_sub (v i) (q i) (f (P i))
  have hd (i) : (δ i).z ^ (4 * D^2) = 0 :=
    nilZsmul (P := q i - f (P i)) (hw i) (v i)
  have nil := nilSum hd Finset.univ
  rw [Finset.card_univ, Fintype.card_fin,
    show a * (4 * D^2) = 4 * a * D^2 by ring,
    max_eq_right (by exact Nat.succ_le_of_lt (by positivity)), eq] at nil
  rw [← projE_zero, ← Space.comp_apply, matrixAxis, Hom.sum_apply]
  simp only [Hom.zsmul_apply]
  exact nil

variable [T.Laws] [T.Levels] [T.Bridge]

/-- Interpolation on the translated disk uses the original W32 pencil. -/
theorem atLevel (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (q : T.E.Proj KB) (D : ℕ) (hD : 0 < D) :
    ∃ t : Bool → (Ec.world T.E).Fn,
      (∀ i, t i ∈ (Ec.dLine T.E D (center a)).sects) ∧
      (∀ i, Bit (atO (t i))) ∧
      ∃ V ∈ (Ec.dLine T.E D (center a)).sects, ∀ i, ∀ {R : LR KB} (x : Ec.world T.E R),
        Ec.zAt T.E q (proj0 T.E x) ^ halfIndex a D = 0 →
        rep (canonical T) (center a) (pencil T a i) D x = t i x * V x := by
  have hk : 1 < halfIndex a D := by
    unfold halfIndex
    have : 0 < a * D^2 := by positivity
    rw [mul_assoc]
    omega
  let s (i : Bool) := (embed0 T.E).comap (rep (canonical T) (center a) (pencil T a i) D)
  have eq (i) : (proj0 T.E).comap (s i) = rep (canonical T) (center a) (pencil T a i) D :=
    rep_axis a D T (pen_level a D T hD i)
  have bit (i) : Bit (s i (R := LR.self KB) 0) := by
    have h := repO T a D hD i
    rw [← eq, atO, Hom.comap_apply, proj0, (T.E.axis_additive KB color 0).map_zero] at h
    exact h
  obtain ⟨u,mem,zero,V,v,disk⟩ := diskFactor q hk s (rep_mem a D T) bit
  refine ⟨fun i => (proj0 T.E).comap (u i),?_,?_,(proj0 T.E).comap V,?_,?_⟩
  · intro i
    rw [centerLine]
    exact Line.comap_mem _ _ (mem i)
  · intro i
    change Bit (atO ((proj0 T.E).comap (u i)))
    rw [atO, Hom.comap_apply, proj0, (T.E.axis_additive KB color 0).map_zero]
    exact zero i
  · rw [centerLine]
    exact Line.comap_mem _ _ v
  · intro i R x hx
    rw [← eq]
    exact disk i _ hx

/-- Zero-cost axis patch at every center under the origin arithmetic test. -/
theorem atPoint (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (q : T.E.Proj KB) :
    Nonempty (Patch T (L.origin T.E) (canonical T) (center a)
      (fun D {_} x => Ec.zAt T.E q (proj0 T.E x) ^ halfIndex a D = 0) 0) := by
  choose! t mem bit h using atLevel T ha q
  refine ⟨⟨pencil T a,pen a T,fun i D => t D i,?_,?_⟩⟩
  · intro i
    refine ⟨(HMat.Graded.diagId _).nsmul _,divFilter.eventually_pos.mono
      (fun D hd => mem D hd i),⟨⊥,divFilter.eventually_pos.mono
      (fun D hd => bit_def (bit D hd i))⟩,1,Nat.one_pos,?_⟩
    filter_upwards [divFilter.eventually_pos] with D hd
    exact fun {_} v => bit_size (bit D hd i) (center a) D v
  · exact divFilter.eventually_pos.mono fun D hd => h D hd

/-- For the origin pricing rule the patch can be pulled back even for
    weights which do not give a relation among the chosen sites. -/
theorem zeroCost (ha : 0 < a) (P : Fin a → T.E.Point KB) (w : Fin a → ℤ) :
    Nonempty (Patch T (L.origin T.E) (canonical T) (Endpoint.S w) (Thick z P) 0) := by
  obtain ⟨p⟩ := atPoint T ha (∑ i, w i • P i).toProj
  let _ := cubeLaw
  have hB := matrixInt w
  have hL := (p.good false).allowed
  have mem (i) : p.φ i ∈ T.H (dbl (center a)) :=
    match i with
    | false => p.pen.left
    | true => p.pen.right
  have hrep (i) : rep (canonical T) ((center a).pull (matrix w)) (T.pull (matrix w) (p.φ i))
      =ᶠ[divFilter] LitMult.pull (dbl (center a)) (matrix w)
        (rep (canonical T) (center a) (p.φ i)) := by
    rw [rep, dbl, ← HMat.add_pull]
    exact canonicalPull hB (hL.add hL) (mem i)
  rw [← pullCenter]
  refine ⟨⟨fun i => T.pull (matrix w) (p.φ i), ?_,
    fun i => LitMult.pull (center a) (matrix w) (p.τ i),
    fun i => pullGood w (p.good i) (stable_origin _), ?_⟩⟩
  · rw [dbl, ← HMat.add_pull]
    exact p.pen.pull hB.coeff
  filter_upwards [p.split, HMat.Graded.eventually_doubled_sq hL,
    eventually_all.mpr hrep, divFilter.eventually_pos] with D h hd he hD
  obtain ⟨V,hV,eq⟩ := h
  refine ⟨T.E.widthPull kbI color color (D ^ 2 • center a) (matrix w) V, ?_,
    fun i {R} x hx => ?_⟩
  · rw [Ec.dLine, ← width_nsmul_pull]
    exact T.E.widthPull_mem kbI hd hB hV
  rw [he i, LitMult.pull, LitMult.pull, ← Fn.mul_apply, ← T.E.widthPull_mul kbI hd hd hB]
  rw [show D^2 • center a + D^2 • center a = D^2 • dbl (center a) from (smul_add ..).symm]
  rw [Curve.widthPull, Line.cpull_apply, Line.cpull_apply, Fn.mul_apply,
    eq i _ (atSum P w ha hD hx)]

theorem rigidCost (ha : 0 < a) (P : Fin a → T.E.Point KB) (w : Fin a → ℤ) :
    Nonempty (Patch T (rigidGauge T.E) (canonical T) (Endpoint.S w) (Thick z P) 0) := by
  obtain ⟨p⟩ := zeroCost ha P w
  exact ⟨⟨p.φ,p.pen,p.τ,fun i =>
    ⟨(p.good i).allowed,(p.good i).mem,(p.good i).isOver,(p.good i).bound⟩,p.split⟩⟩

omit [T.Laws] [T.Levels] in
/-- The descent bound imposes a necessary restriction on the costs of
    translated patches for any gauge that supports the selected rows.
    This argument uses no assertion about unselected frames. -/
theorem costlyWeights (ha : 0 < a) (ops : TicketOps gs M)
    (down : DescentAt gs (canonical T) M) (r : Sites gs M) (C : ℝ) (B : ℕ) :
    ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
      IsEmpty (Patch T gs (canonical T) (Endpoint.S w)
        (Thick z (fun i => Curve.map T.E (algebraMap ℚ KB) (r.P i))) C) := by
  by_contra none
  obtain ⟨N, large⟩ := eventually_atTop.1 (r.available.and (eventually_gt_atTop 10))
  have vanish : (fun _ : Fin a => (1 : ℤ)) = 0 := by
    refine PortC15TrackIndependent ℤ a ha r.R r.c r.pos r.big (fun _ => 0)
      C (max N B) ?_ (fun _ => 1) (by simp)
    intro w _ big
    obtain ⟨loN,loB⟩ := max_le_iff.mp big
    obtain ⟨⟨m,lo,hi,cuts⟩,hn⟩ := large (Endpoint.scale w) loN
    have hm (i) := hn.trans_le (lo i)
    obtain ⟨t,ht⟩ := W32.simultaneous ops r hm cuts
    let P := fun i => Curve.map T.E (algebraMap ℚ KB) (r.P i)
    have patch : Nonempty (Patch T gs (canonical T) (Endpoint.S w) (Thick z P) C) :=
      not_isEmpty_iff.mp fun e => none ⟨w,loB,e⟩
    have cover : Nonempty (Pair T gs (canonical T)
        (hmatOnSet ((frame a).mark : Set ℕ) (raysAt m r.c))
        (Endpoint.S w) (dec z) (sh T.E gs z r.x) C) := by
      rw [markRays]
      exact patchPair patch.some (Stage3AxisRectangleL2 T a ha gs m r.x P hm r.site)
    have ceiling := down t cover.some ⟨stepS ha w,widthS w,fitsFour t.ok lo,ht⟩
    exact ⟨m,lo,hi,energyCeiling ceiling⟩
  exact one_ne_zero (show (1 : ℤ) = 0 from congrFun vanish ⟨0,ha⟩)

/-- A property of the very system and the very sites supplied to W32.
    It applies at any gauge, with its actual coordinate tests. -/
theorem pricesAtRows [Coh.Coords W] {hd : HorizontalData W T.E}
    (joint : JointAt Ps gs hd M) (supp : Endpoint.W32.Supported gs M) :
    ∃ r : Sites gs M, ∀ C : ℝ, ∀ B : ℕ, ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
      IsEmpty (Patch T gs (canonical T) (Endpoint.S w)
        (Thick z (fun i => Curve.map T.E (algebraMap ℚ KB) (r.P i))) C) := by
  obtain ⟨core,en,tr,_,cfg,rules,_,test,_⟩ := joint
  let : Laws M := core.toLaws
  let : Action M gs := core.toAction
  let : Fibres M gs (canonical T) := fibresOfCore hd
  have ops := (Stage3AxisTicketsL3 T a W gs).2 M (ofAction gs M) (unitAdm rules) test
  obtain ⟨r⟩ := sites supp
  exact ⟨r,costlyWeights cfg.pos ops (descentFromRules rules) r⟩

/-- Every working gauge must reject some literal admitted for free by
    the origin test, even if given an arbitrary fixed cost allowance. -/
theorem costlyLiteral [Coh.Coords W] {hd : HorizontalData W T.E}
    (joint : JointAt Ps gs hd M) (supp : Endpoint.W32.Supported gs M)
    (C : ℝ) (B : ℕ) :
    ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
      ∃ t, Good (L.origin T.E) (Endpoint.S w) t 0 ∧ ¬ Good gs (Endpoint.S w) t C := by
  obtain ⟨r,price⟩ := pricesAtRows joint supp
  obtain ⟨w,large,empty⟩ := price C B
  obtain ⟨p⟩ := zeroCost joint.2.2.2.2.1.pos
    (fun i => Curve.map T.E (algebraMap ℚ KB) (r.P i)) w
  refine ⟨w,large,?_⟩
  by_contra bad
  have price' (i) : Good gs (Endpoint.S w) (p.τ i) C :=
    Classical.byContradiction fun no => bad ⟨p.τ i,p.good i,no⟩
  exact empty.false ⟨p.φ,p.pen,p.τ,price',p.split⟩

theorem originRows [Coh.Coords W] {hd : HorizontalData W T.E}
    (joint : JointAt Ps (L.origin T.E) hd M) :
    ¬ Endpoint.W32.Supported (L.origin T.E) M := by
  intro supp
  obtain ⟨r,price⟩ := pricesAtRows joint supp
  obtain ⟨w,_,empty⟩ := price 0 1
  exact empty.false (zeroCost joint.2.2.2.2.1.pos _ w).some

theorem rigidRows [Coh.Coords W] {hd : HorizontalData W T.E}
    (joint : JointAt Ps (rigidGauge T.E) hd M) :
    ¬ Endpoint.W32.Supported (rigidGauge T.E) M := by
  intro supp
  obtain ⟨r,price⟩ := pricesAtRows joint supp
  obtain ⟨w,_,empty⟩ := price 0 1
  exact empty.false (rigidCost joint.2.2.2.2.1.pos _ w).some

/-- Even the restricted estimates on the selected system would already
    give the forbidden set of simultaneous sites. -/
theorem rigidEstimates [Coh.Coords W] {hd : HorizontalData W T.E}
    (joint : JointAt Ps (rigidGauge T.E) hd M) (hs : SpectrumLaws S)
    (real : Realizes M S) : ¬ estimates S (rigidGauge T.E) M Ps := by
  intro data
  let : Laws M := joint.1.toLaws
  let : Energy M := joint.2.1
  obtain ⟨R,_,pos,all⟩ := supportsAbove hs real data 0
  exact rigidRows joint ⟨R,pos,all⟩

theorem rigidExtension [Coh.Coords W] (hd : HorizontalData W T.E)
    (hs : SpectrumLaws S) (cfg : C15.Final T W Ps a) : ¬ extendAt S Ps hd := by
  intro ext
  obtain ⟨rules,center,test⟩ := rigidArithmetic T cfg.pos
  have witness := build S hs cfg hd rules center test
    (fun N => JointAt Ps (rigidGauge T.E) hd N → Realizes N S → estimates S (rigidGauge T.E) N Ps)
  obtain ⟨N,joint,real,data⟩ := witness (by
    intro A seed _ _
    obtain ⟨N,core,lanes,marker,tr,cost⟩ := ext A seed
    refine ⟨N,core,lanes,marker,?_,cost⟩
    intro energy
    exact (transfer_iff_marker (hd := hd) cfg.sat rules (wallAdmissible T.E a)).mpr tr)
  exact rigidEstimates joint hs real (data joint real)

theorem noRigidInputs (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (P : GoodSet) (a : ℕ) :
    ¬ rigidInputs T P a := by
  rintro ⟨D,dc,dt,ds,dr,U,hd,hs,cfg,ext⟩
  exact rigidExtension hd hs cfg ext

theorem noRigidWitness (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ) :
    ¬ ∃ P, rigidInputs T P a := by
  rintro ⟨P,inputs⟩
  exact noRigidInputs T P a inputs

end Axis

end Conjectures.Bsd.RankLowerIndependentRational.DirectC13C15
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM EC/Metric/Kappa, Tame, Bound, Gauge, EC/Coord/Galois, Over, OverX,
   LitMult/Defs, C13/BuildMix/Reference and C15/StageProof.
   The underlying spaces, lines, absolute values and width lines are shared
   with the selected C13 and C15 rows. -/

noncomputable section
open Conjectures.Bsd.SeedC03 (RP NF AV Abs Emb)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15 (archLoss kCost)

namespace Conjectures.Bsd.S3VerbatimGauge
open Filter
open SeedEcTower.MetricCarrier
open scoped Conjectures.Bsd.SeedC03.RankCircuits

variable (r : RP) (n m : ℕ)

@[simp] theorem kCost_none : kCost none n = n := rfl

theorem kCost_some (p : Nat.Primes) : kCost (some p) n = ‖(n : ℚ_[p.val])‖⁻¹ := rfl

@[simp] theorem kCost_zero : kCost r 0 = 0 := by cases r <;> simp [kCost]
@[simp] theorem kCost_one : kCost r 1 = 1 := by cases r <;> simp [kCost]

theorem kCost_mul : kCost r (n*m) = kCost r n * kCost r m := by
  cases r <;> simp [kCost, norm_mul, mul_comm]

theorem kCost_pow : kCost r (n^m) = kCost r n ^ m := by
  cases r <;> simp [kCost, norm_pow, inv_pow]

theorem kCost_nonneg : 0 ≤ kCost r n := by cases r <;> unfold kCost <;> positivity
variable {n m}

theorem one_le_kCost (hn : 0 < n) : 1 ≤ kCost r n := by
  cases r with
  | none => rw [kCost_none]; exact_mod_cast hn
  | some p =>
    rw [kCost_some, one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne'))]
    simpa using Padic.norm_int_le_one (p := p.val) n

theorem kCost_pos (hn : 0 < n) : 0 < kCost r n := zero_lt_one.trans_le (one_le_kCost _ hn)

theorem kCost_mono (hm : 0 < m) (h : n ∣ m) : kCost r n ≤ kCost r m := by
  obtain ⟨k,rfl⟩ := h
  rw [kCost_mul]
  exact le_mul_of_one_le_right (kCost_nonneg ..) (one_le_kCost _ (Nat.pos_of_mul_pos_left hm))

theorem kCost_p (p : Nat.Primes) : kCost (some p) p.val = p.val := by
  rw [kCost_some, Padic.norm_p, inv_inv]

theorem lt_kCost (x : ℝ) : ∃ n : ℕ, 0 < n ∧ x < kCost r n := by
  cases r with
  | none =>
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ⟨n+1,by omega, hn.trans (by rw [kCost_none]; exact_mod_cast Nat.lt_succ_self n)⟩
  | some p =>
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt x hp
    exact ⟨p.val^m, pow_pos p.prop.pos _, by rw [kCost_pow, kCost_p]; exact hm⟩

/-- Package a family of finite-support bounds. -/
theorem exists_le_kCost {ι : RP → Sort*} (f : (r : RP) → ι r → ℝ)
    (hb : ∀ r, ∃ x : ℝ, ∀ i, f r i ≤ x)
    (hs : ∀ᶠ p in cofinite, ∀ i, f (some p) i ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ r i, f r i ≤ kCost r n := by
  classical
  have h (r : RP) : ∀ᶠ m : ℕ in atTop, ∀ i, f r i ≤ kCost r m.factorial := by
    obtain ⟨x,hx⟩ := hb r
    obtain ⟨n,hn,hx'⟩ := lt_kCost r x
    filter_upwards [eventually_ge_atTop n] with m hm i
    exact (hx i).trans (hx'.le.trans
      (kCost_mono _ m.factorial_pos (Nat.dvd_factorial hn hm)))
  let S := {p | ¬∀ i, f (some p) i ≤ 1}
  have hS : S.Finite := eventually_cofinite.mp hs
  have h' : ∀ᶠ m : ℕ in atTop, ∀ p ∈ S, ∀ i, f (some p) i ≤ kCost (some p) m.factorial :=
    (eventually_all_finite hS).mpr fun _ _ => h _
  obtain ⟨m,h₁,h₂⟩ := ((h none).and h').exists
  refine ⟨m.factorial, m.factorial_pos, ?_⟩
  rintro (_|p)
  · exact h₁
  · by_cases hp : ∀ i, f (some p) i ≤ 1
    · exact fun i => (hp i).trans (one_le_kCost _ m.factorial_pos)
    · exact h₂ p hp
@[simp] theorem archLoss_none (x : ℝ) : archLoss none x = x := rfl

@[simp] theorem archLoss_some (p : Nat.Primes) (x : ℝ) :
    archLoss (some p) x = 1 := rfl

@[simp] theorem archLoss_one : archLoss r 1 = 1 := by cases r <;> simp
theorem archLoss_le_kCost (hn : 0 < n) : archLoss r n ≤ kCost r n := by
  cases r <;> simp [one_le_kCost _ hn]
end Conjectures.Bsd.S3VerbatimGauge

open Conjectures.Bsd.S3VerbatimGauge
namespace Conjectures.Bsd.SeedC03
open SeedEcTower.MetricCarrier
open scoped Conjectures.Bsd.SeedC03.RankCircuits

variable {r : RP}
namespace AV

variable {p : Nat.Primes} {K : Type*} [Field K]

theorem nonarch (v : AV K (some p)) : IsNonarchimedean v.abs := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  intro x y
  rw [hσ, map_add, hσ, hσ]
  exact PadicComplex.isNonarchimedean ..

theorem add_le (v : AV K r) (x y : K) :
    v.abs (x+y) ≤ archLoss r 2 * max (v.abs x) (v.abs y) := by
  cases r with
  | none =>
    rw [archLoss_none, two_mul]
    exact (v.abs.add_le _ _).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | some p =>
    rw [archLoss_some, one_mul]
    exact v.nonarch x y

theorem sub_le (v : AV K r) (x y : K) :
    v.abs (x-y) ≤ archLoss r 2 * max (v.abs x) (v.abs y) := by
  simpa [sub_eq_add_neg] using v.add_le x (-y)

theorem sum_le (v : AV K r) {ι : Type*} (s : Finset ι) {f : ι → K} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v.abs (f i) ≤ B) :
    v.abs (∑ i ∈ s, f i) ≤ archLoss r s.card * B := by
  cases r with
  | none =>
    obtain ⟨σ,hσ⟩ := v.isEmb
    simp_rw [hσ] at h ⊢
    rw [map_sum, archLoss_none]
    simpa using norm_sum_le_of_le s (n := fun _ => B) h
  | some p =>
    rw [archLoss_some, one_mul]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa
    exact (v.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

section
variable (v : AV K none)

theorem nat_none (n : ℕ) : v.abs n = n := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_natCast]
  change ‖(n : ℂ)‖ = _
  simp
end

variable [NumberField K]

theorem exists_le_kCost (x : K) :
    ∃ n, 0 < n ∧ ∀ r (v : AV K r), v.abs x ≤ kCost r n := by
  apply S3VerbatimGauge.exists_le_kCost
  · intro r
    obtain ⟨v,h⟩ := Finite.exists_max fun v : AV K r => v.abs x
    exact ⟨_,h⟩
  · filter_upwards [cofinite_fin_norm_le_one x] with p hp v
    obtain ⟨σ,rfl⟩ := Emb.av_surjective v
    exact hp σ

end AV

namespace Abs

theorem exists_le_kCost (x : KB) :
    ∃ n, 0 < n ∧ ∀ r (v : Abs r), v.abs x ≤ kCost r n := by
  obtain ⟨F,hx⟩ := NF.exists_mem x
  obtain ⟨n,hn,h⟩ := AV.exists_le_kCost (⟨x,hx⟩ : F)
  exact ⟨n,hn,fun _ v => h _ (v.restr F)⟩
end Abs
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedEcTower.AG
open CategoryTheory Space

variable {X Y : Space KB}

/-- Logarithmic weights for fiber frames. -/
def Gauge (X : Space KB) := (r : RP) → Abs r → X (LR.self KB) → ℝ

namespace Gauge

instance : AddCommGroup (Gauge X) :=
  inferInstanceAs (AddCommGroup ((r : RP) → Abs r → X (LR.self KB) → ℝ))

variable (g h : Gauge X) {r : RP} (v : Abs r) (x : X (LR.self KB))

/-- Multiplicative weight. -/
def weight : ℝ := Real.exp (g _ v x)

theorem pos : 0 < g.weight v x := Real.exp_pos _

theorem ext {g h : Gauge X}
    (hw : ∀ ⦃r⦄ (v : Abs r) x, g.weight v x = h.weight v x) : g = h :=
  funext fun _ => funext fun _ => funext fun _ => Real.exp_injective (hw _ _)

@[simp] theorem weight_zero : (0 : Gauge X).weight v x = 1 := Real.exp_zero

@[simp] theorem weight_add : (g+h).weight v x = g.weight v x * h.weight v x :=
  Real.exp_add ..

@[simp] theorem weight_neg : (-g).weight v x = (g.weight v x)⁻¹ := Real.exp_neg _

@[simp] theorem weight_sub : (g-h).weight v x = g.weight v x / h.weight v x :=
  Real.exp_sub ..

@[simp] theorem weight_nsmul (n : ℕ) : (n • g).weight v x = g.weight v x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, weight_add, ih, pow_succ]

def pull (f : Y ⟶ X) : Gauge Y := fun _ w y => g _ w (f y)

@[simp] theorem weight_pull (f : Y ⟶ X) (y : Y (LR.self KB)) :
    (g.pull f).weight v y = g.weight v (f y) := rfl

/-- Comparison with a generating pencil. -/
structure Pencil (L : Line X) (g : Gauge X) (s t : X.Fn) : Prop where
  left : s ∈ (2 • L).sects
  right : t ∈ (2 • L).sects
  gen : ∀ ⦃R⦄ (x : X R), IsUnit (s x) ∨ IsUnit (t x)
  bound : ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
    max (v.abs (s x)) (v.abs (t x)) * g.weight v x ^ 2 ∈
      Set.Icc (kCost r N)⁻¹ (kCost r N)

/-- Gauges generated additively by those comparable to pencil gauges. -/
inductive Tame : Line X → Gauge X → Prop
  | pencil {L : Line X} {g : Gauge X} {s t : X.Fn} :
      Pencil L g s t → Tame L g
  | add {L M : Line X} {g h : Gauge X} :
      Tame L g → Tame M h → Tame (L+M) (g+h)
  | neg {L : Line X} {g : Gauge X} :
      Tame L g → Tame (-L) (-g)

variable {L : Line X} {g} {s t : X.Fn}

theorem Pencil.pull (hp : Pencil L g s t) (f : Y ⟶ X) :
    Pencil (L.pull f) (g.pull f) (f.comap s) (f.comap t) where
  left := by rw [← Line.pull_nsmul]; exact Line.comap_mem _ f hp.left
  right := by rw [← Line.pull_nsmul]; exact Line.comap_mem _ f hp.right
  gen _ y := hp.gen (f y)
  bound := by
    obtain ⟨N,hN,h⟩ := hp.bound
    exact ⟨N,hN,fun _ _ y => h _ (f y)⟩

theorem Tame.pull (ht : Tame L g) (f : Y ⟶ X) : Tame (L.pull f) (g.pull f) := by
  induction ht with
  | pencil hp => exact .pencil (hp.pull f)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | neg _ ih => exact ih.neg

theorem Tame.zero : Tame (0 : Line X) 0 := by
  apply pencil (s := 1) (t := 1)
  constructor
  · rw [smul_zero]; exact Line.one_mem
  · rw [smul_zero]; exact Line.one_mem
  · simp
  · exact ⟨1, by simp⟩

end Gauge
end Conjectures.Bsd.SeedEcTower.AG

namespace Conjectures.Bsd.SeedEcTower.AG
namespace Gauge
open Filter Space

variable {X : Space KB} {L : Line X} {g : Gauge X}

abbrev F : Filter ℕ := Ultrafilter.of (atTop : Filter ℕ)
abbrev H := Germ F ℝ
abbrev K := Germ F KB
def hg (x : ℕ → ℝ) : H := x
def kg (x : ℕ → KB) : K := x

theorem hg_eq {x y : ℕ → ℝ} (h : ∀ n, x n = y n) : hg x = hg y := congrArg hg (funext h)

structure Places where
  r : ℕ → RP
  v : ∀ n, Abs (r n)

namespace Places

variable (p : Places)

def cost (N : ℕ) : H := hg fun n => kCost (p.r n) N

theorem cost_pos {N : ℕ} (hN : 0 < N) : 0 < p.cost N :=
  Germ.coe_pos.mpr (Eventually.of_forall fun _ => kCost_pos _ hN)

/-- Moderate: bounded above by some fixed finite-support cost. -/
structure Small (x : H) : Prop where
  nonneg : 0 ≤ x
  bd : ∃ N, 0 < N ∧ x ≤ p.cost N

/-- Of unit size in the moderate scale. -/
structure Mid (x : H) : Prop where
  pos : 0 < x
  small : p.Small x
  invSmall : p.Small x⁻¹

variable {p} {x y : H}

theorem Small.mono (hx : p.Small x) (hy : 0 ≤ y) (h : y ≤ x) : p.Small y := by
  obtain ⟨N,hN,hxN⟩ := hx.bd
  exact ⟨hy,N,hN,h.trans hxN⟩

theorem Small.mul (hx : p.Small x) (hy : p.Small y) : p.Small (x*y) := by
  obtain ⟨N,hN,hNx⟩ := hx.bd
  obtain ⟨M,hM,hMy⟩ := hy.bd
  have e : p.cost (N*M) = p.cost N * p.cost M :=
    hg_eq (y := fun n => kCost (p.r n) N * _) (fun _ => kCost_mul ..)
  exact ⟨mul_nonneg hx.nonneg hy.nonneg, N*M, Nat.mul_pos hN hM,
    (mul_le_mul hNx hMy hy.nonneg (p.cost_pos hN).le).trans_eq e.symm⟩

theorem Small.max (hx : p.Small x) (hy : p.Small y) : p.Small (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Small.one : p.Small 1 :=
  ⟨zero_le_one, 1, Nat.zero_lt_one,
    (hg_eq (y := fun _ => 1) (fun n => kCost_one (p.r n))).ge⟩

theorem Small.of_sq (hx : 0 ≤ x) (h : p.Small (x^2)) : p.Small x := by
  rcases le_total x 1 with he|he
  · exact one.mono hx he
  · exact h.mono hx (by rw [sq]; exact le_mul_of_one_le_right hx he)

theorem Small.factorial {z : ℕ → ℝ} (hz : p.Small (hg z)) :
    ∀ᶠ n in F, z n ≤ kCost (p.r n) n.factorial := by
  obtain ⟨N,hN,h⟩ := hz.bd
  have h₁ : ∀ᶠ n in F, z n ≤ kCost (p.r n) N := Germ.coe_le.mp h
  have h₂ : ∀ᶠ n in F, N ≤ n := Ultrafilter.of_le _ (eventually_ge_atTop N)
  exact (h₁.and h₂).mono fun n hn =>
    hn.1.trans (kCost_mono _ n.factorial_pos (Nat.dvd_factorial hN hn.2))

theorem Mid.inv (hx : p.Mid x) : p.Mid x⁻¹ :=
  ⟨inv_pos.mpr hx.pos, hx.invSmall, (inv_inv x).symm ▸ hx.small⟩

theorem Mid.mul (hx : p.Mid x) (hy : p.Mid y) : p.Mid (x*y) :=
  ⟨mul_pos hx.pos hy.pos, hx.small.mul hy.small,
    by rw [mul_inv]; exact hx.invSmall.mul hy.invSmall⟩

theorem Mid.mono (hx : p.Mid x) (hy : p.Small y) (h : x ≤ y) : p.Mid y :=
  ⟨hx.pos.trans_le h, hy, hx.invSmall.mono (inv_nonneg.mpr hy.nonneg)
    (inv_anti₀ hx.pos h)⟩

theorem Mid.of_sq (hx : 0 < x) (h : p.Mid (x^2)) : p.Mid x :=
  ⟨hx, h.small.of_sq hx.le, Small.of_sq (inv_pos.mpr hx).le (by rw [inv_pow]; exact h.invSmall)⟩

theorem Mid.of_bounds {N : ℕ} (hN : 0 < N) (h : (p.cost N)⁻¹ ≤ x) (k : x ≤ p.cost N) :
    p.Mid x := by
  have h₁ := inv_pos.mpr (p.cost_pos hN)
  have hx := h₁.trans_le h
  exact ⟨hx, ⟨hx.le,N,hN,k⟩, ⟨(inv_pos.mpr hx).le,N,hN,
    (inv_anti₀ h₁ h).trans_eq (inv_inv _)⟩⟩

theorem Mid.factorial {z : ℕ → ℝ} (hz : p.Mid (hg z)) :
    ∀ᶠ n in F, (kCost (p.r n) n.factorial)⁻¹ ≤ z n := by
  filter_upwards [Germ.coe_pos.mp hz.pos, hz.invSmall.factorial (z := fun n => (z n)⁻¹)]
    with n h hn
  exact (inv_anti₀ (inv_pos.mpr h) hn).trans_eq (inv_inv _)

variable (p)

/-- The varying absolute value passed to ultrapowers. -/
def abs : K →*₀ H where
  toFun := Germ.map' (fun x n => (p.v n).abs (x n)) fun _ _ h =>
    h.mono fun _ e => congrArg _ e
  map_one' := hg_eq (y := fun _ => 1) (fun n => map_one (p.v n).abs)
  map_zero' := hg_eq (y := fun _ => 0) (fun n => map_zero (p.v n).abs)
  map_mul' x y := by
    refine Germ.inductionOn₂ x y fun a b => ?_
    exact hg_eq (fun n => map_mul (p.v n).abs (a n) (b n))

theorem abs_nonneg (a : K) : 0 ≤ p.abs a :=
  Germ.inductionOn a fun f => Germ.coe_nonneg.mpr (Eventually.of_forall
    fun n => (p.v n).abs.nonneg (f n))

theorem abs_pos {a : K} (ha : IsUnit a) : 0 < p.abs a :=
  lt_of_le_of_ne (p.abs_nonneg _) (ha.map p.abs).ne_zero.symm

theorem abs_neg (a : K) : p.abs (-a) = p.abs a :=
  Germ.inductionOn a fun f => hg_eq fun n => (p.v n).abs.map_neg (f n)

theorem abs_add_le (a b : K) :
    p.abs (a+b) ≤ p.cost 2 * max (p.abs a) (p.abs b) := by
  rw [Germ.max_def]
  refine Germ.inductionOn₂ a b fun x y => ?_
  change hg (fun n => (p.v n).abs (x n + y n)) ≤
    hg (fun n => kCost (p.r n) 2 * max ((p.v n).abs (x n)) ((p.v n).abs (y n)))
  refine Germ.coe_le.mpr (Eventually.of_forall fun n => ?_)
  have h : archLoss (p.r n) 2 ≤ kCost (p.r n) 2 := by
    simpa using archLoss_le_kCost (p.r n) (n := 2) (by decide)
  exact ((p.v n).add_le _ _).trans (mul_le_mul_of_nonneg_right h
    (((p.v n).abs.nonneg _).trans (le_max_left ..)))

def O : ValuationSubring K :=
  { carrier := {x | p.Small (p.abs x)}, add_mem' hx hy := by
      have h : p.Small (p.cost 2) := ⟨(p.cost_pos (by decide)).le,2,by decide,le_rfl⟩
      exact (h.mul (Small.max hx hy)).mono (p.abs_nonneg _) (p.abs_add_le ..)
    zero_mem' := by
      change p.Small _
      rw [map_zero]
      exact Small.one.mono le_rfl zero_le_one
    one_mem' := by
      change p.Small _
      rw [map_one]
      exact Small.one
    neg_mem' hx := by change p.Small _; rwa [abs_neg]
    mul_mem' hx hy := by change p.Small _; rw [map_mul]; exact Small.mul hx hy
    mem_or_inv_mem' x := by
      rcases le_total (p.abs x) 1 with h|h
      · exact .inl (Small.one.mono (p.abs_nonneg _) h)
      · right
        apply Small.one.mono (p.abs_nonneg _)
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h }

end Places

/-- K as a KB-algebra via constants. -/
local instance : Algebra KB K :=
  ((Germ.coeRingHom F).comp (algebraMap KB (ℕ → KB))).toAlgebra

theorem Places.closed (p : Places) (x : KB) : algebraMap KB K x ∈ p.O := by
  obtain ⟨N,hN,h⟩ := Abs.exists_le_kCost x
  exact ⟨p.abs_nonneg _, N, hN, Germ.coe_le.mpr (Eventually.of_forall fun n => h _ (p.v n))⟩

variable (p : Places)

local instance : Algebra KB p.O := ((algebraMap KB K).codRestrict p.O p.closed).toAlgebra

abbrev k := LR.self KB
abbrev S := LR.of KB K
abbrev Places.R := LR.of KB p.O
def grid : Grid (fun _ : ℕ => k) S := ⟨Germ.coeRingHom F, fun _ => rfl⟩
def Places.inc : p.R →ₐ[KB] S := ⟨p.O.subtype, fun _ => rfl⟩

theorem Places.small_inc (a : p.R) : p.Small (p.abs (p.inc a)) := a.property

theorem Places.mid_inc {a : p.R} (h : IsUnit a) : p.Mid (p.abs (p.inc a)) := by
  refine ⟨p.abs_pos (h.map p.inc), p.small_inc _, ?_⟩
  obtain ⟨b,hb⟩ := h.exists_right_inv
  have e : p.abs (p.inc a) * p.abs (p.inc b) = 1 := by rw [← map_mul, ← map_mul, hb, map_one, map_one]
  rw [inv_eq_of_mul_eq_one_right e]
  exact p.small_inc b

namespace Places

variable (x : ℕ → X k) (y : X p.R)

/-- Scale converting coordinates over the valuation ring to the sequence fibers. -/
def factor (L : Line X) : Kˣ :=
  L.act ⟨.one p.inc,fun _ => y⟩ / L.act ⟨grid,x⟩

def amp (L : Line X) (g : Gauge X) : H :=
  p.abs (p.factor x y L) * hg (fun n => g.weight (p.v n) (x n))

theorem factor_add (L M : Line X) :
    p.factor x y (L+M) = p.factor x y L * p.factor x y M := by
  unfold factor
  rw [Line.add_act, Line.add_act]
  exact mul_div_mul_comm ..

theorem factor_neg (L : Line X) :
    p.factor x y (-L) = (p.factor x y L)⁻¹ := by
  unfold factor
  rw [Line.neg_act, Line.neg_act]
  exact (inv_div' ..).symm

theorem amp_pos (L : Line X) (g : Gauge X) : 0 < p.amp x y L g :=
  mul_pos (p.abs_pos (Units.isUnit _)) (Germ.coe_pos.mpr
    (Eventually.of_forall fun n => g.pos (p.v n) (x n)))

theorem amp_add (L M : Line X) (g h : Gauge X) :
    p.amp x y (L+M) (g+h) = p.amp x y L g * p.amp x y M h := by
  unfold amp
  rw [factor_add, Units.val_mul, map_mul, mul_mul_mul_comm _ (hg _)]
  exact congrArg (_ * ·) (hg_eq fun n => weight_add g h (p.v n) (x n))

theorem amp_neg (L : Line X) (g : Gauge X) :
    p.amp x y (-L) (-g) = (p.amp x y L g)⁻¹ := by
  unfold amp
  rw [factor_neg, Units.val_inv_eq_inv_val, map_inv₀, mul_inv]
  exact congrArg (_ * ·) (hg_eq fun n => weight_neg g (p.v n) (x n))

variable (e : X.mapOne p.inc y = X.map grid x) {s t : X.Fn}
include e

theorem eval_eq (hs : s ∈ L.sects) :
    kg (fun n => s (x n)) = p.inc (s y) * (p.factor x y L : K) := by
  have hy : s (X.mapOne p.inc y) =
      (L.act ⟨.one p.inc,fun _ => y⟩ : K) * p.inc (s y) :=
    Line.mem_sects_grid.mp hs _ _
  rw [e, Line.mem_sects_grid.mp hs] at hy
  unfold factor
  rw [Units.val_div_eq_div_val, mul_div_assoc', eq_div_iff
    (Units.ne_zero _), mul_comm, mul_comm (p.inc (s y))]
  exact hy

theorem size_eq (g : Gauge X) (hs : s ∈ L.sects) :
    hg (fun n => (p.v n).abs (s (x n)) * g.weight (p.v n) (x n)) =
      p.abs (p.inc (s y)) * p.amp x y L g := by
  change p.abs (kg (fun n => s (x n))) * hg (fun n => g.weight (p.v n) (x n)) = _
  rw [p.eval_eq x y e hs, map_mul, mul_assoc]
  rfl

theorem amp_sq_eq
    (g : Gauge X) (hs : s ∈ (2 • L).sects) (ht : t ∈ (2 • L).sects) :
    max (p.abs (p.inc (s y))) (p.abs (p.inc (t y))) * p.amp x y L g ^ 2 =
      hg (fun n => max ((p.v n).abs (s (x n))) ((p.v n).abs (t (x n))) *
        g.weight (p.v n) (x n) ^ 2) := by
  have h : p.amp x y L g ^ 2 = p.amp x y (2 • L) (2 • g) := by
    rw [two_smul, two_smul, amp_add, sq]
  rw [h, max_mul_of_nonneg _ _ (p.amp_pos ..).le,
    ← p.size_eq x y e _ hs, ← p.size_eq x y e _ ht, Germ.max_def]
  let f (u : X.Fn) (n : ℕ) := (p.v n).abs (u (x n)) * (2 • g).weight (p.v n) (x n)
  change hg (fun n => max (f s n) (f t n)) = _
  refine hg_eq fun _ => ?_
  unfold f
  rw [weight_nsmul, max_mul_of_nonneg _ _ (sq_nonneg _)]

/-- The frame at the lift to the valuation ring has moderate-unit size
in any tame gauge. -/
theorem mid_amp (h : Tame L g) : p.Mid (p.amp x y L g) := by
  induction h with
  | @pencil L g s t hp =>
    apply Mid.of_sq (p.amp_pos ..)
    let m := max (p.abs (p.inc (s y))) (p.abs (p.inc (t y)))
    have hm : p.Mid m := by
      have hm' : p.Small m := (p.small_inc _).max (p.small_inc _)
      rcases hp.gen y with hs|ht
      · exact (p.mid_inc hs).mono hm' (le_max_left ..)
      · exact (p.mid_inc ht).mono hm' (le_max_right ..)
    have ha : p.Mid (m * p.amp x y L g ^ 2) := by
      unfold m
      rw [p.amp_sq_eq x y e g hp.left hp.right]
      obtain ⟨N,hN,hb⟩ := hp.bound
      exact Mid.of_bounds hN
        (Germ.coe_le.mpr (Eventually.of_forall fun n => (hb (p.v n) (x n)).1))
        (Germ.coe_le.mpr (Eventually.of_forall fun n => (hb (p.v n) (x n)).2))
    have h' := hm.inv.mul ha
    rwa [inv_mul_cancel_left₀ hm.pos.ne'] at h'
  | add _ _ ih₁ ih₂ =>
    rw [amp_add]
    exact ih₁.mul ih₂
  | neg _ ih =>
    rw [amp_neg]
    exact ih.inv

omit e in
theorem exists_lift [X.ValProper] : ∃ y' : X p.R, X.mapOne p.inc y' = X.map grid x :=
  (ValProper.bijective p.O p.inc (fun _ => rfl)).2 _

end Places

variable [X.ValProper]

/-- Uniform finite-support upper bound for any section. -/
theorem Tame.bound {s : X.Fn} (h : Tame L g) (hs : s ∈ L.sects) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
      v.abs (s x) * g.weight v x ≤ kCost r N := by
  by_contra! bad
  choose r v x hx using fun n : ℕ => bad n.factorial n.factorial_pos
  let p : Places := ⟨r,v⟩
  obtain ⟨y,e⟩ := p.exists_lift x
  have hsmall := (p.small_inc (s y)).mul (p.mid_amp x y e h).small
  rw [← p.size_eq x y e g hs] at hsmall
  obtain ⟨n,hn⟩ := hsmall.factorial.exists
  exact (hx n).not_ge hn

/-- The other direction, for any generating family. -/
theorem Tame.lower {ι : Sort*} (h : Tame L g) (s : ι → X.Fn)
    (hs : ∀ i, s i ∈ L.sects) (hgen : ∀ ⦃R⦄ (x : X R), ∃ i, IsUnit (s i x)) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
      ∃ i, (kCost r N)⁻¹ ≤ v.abs (s i x) * g.weight v x := by
  by_contra! bad
  choose r v x hx using fun n : ℕ => bad n.factorial n.factorial_pos
  let p : Places := ⟨r,v⟩
  obtain ⟨y,e⟩ := p.exists_lift x
  obtain ⟨i,hi⟩ := hgen y
  have hm := (p.mid_inc hi).mul (p.mid_amp x y e h)
  rw [← p.size_eq x y e g (hs i)] at hm
  obtain ⟨n,hn⟩ := hm.factorial.exists
  exact (hx n i).not_ge hn
end Gauge
end Conjectures.Bsd.SeedEcTower.AG

namespace Conjectures.Bsd.SeedEcTower.AG
open CategoryTheory Space

variable {X Y : Space KB} [X.Group] [Y.Group]
variable {L M : Line X} {g h : Gauge X} {r : RP} {v : Abs r} {s t : X.Fn}

namespace Gauge

/-- Tame gauge with rigidified doubling isometry on twice the line.
Rigidification means scalar one at the origin over KB. -/
structure IsCanonical (L : Line X) (g : Gauge X) : Prop where
  tame : Tame L g
  double : ∃ d ∈ (8 • L - (2 • L).pull (2 • 𝟙 X)).sects,
    IsUnit d ∧ d (0 : X (LR.self KB)) = 1 ∧
      ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
        v.abs (d x) * g.weight v x ^ 8 = g.weight v (2 • x) ^ 2

namespace IsCanonical

theorem zero : IsCanonical (0 : Line X) 0 where
  tame := .zero
  double := by
    refine ⟨1, ?_, isUnit_one, rfl, by simp⟩
    simpa only [smul_zero, Line.pull_zero, sub_zero] using (Line.one_mem (X := X))

theorem add (hg : IsCanonical L g) (hh : IsCanonical M h) :
    IsCanonical (L+M) (g+h) where
  tame := hg.tame.add hh.tame
  double := by
    obtain ⟨d,hd,ud,ed,wd⟩ := hg.double
    obtain ⟨e,he,ue,ee,we⟩ := hh.double
    refine ⟨d*e, ?_, ud.mul ue, by rw [Fn.mul_apply, ed, ee, one_mul], ?_⟩
    · rw [smul_add, smul_add, Line.pull_add, add_sub_add_comm]
      exact Line.mul_mem hd he
    · intro r v x
      rw [Fn.mul_apply, map_mul, weight_add, weight_add, mul_pow, mul_pow, mul_mul_mul_comm,
        wd, we]

omit [X.Group] in
private theorem recip (e : s*t = 1) (x : X (LR.self KB)) :
    (t x : KB) = (s x : KB)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (congrArg (fun z : X.Fn => z x) e)).symm

theorem neg (hg : IsCanonical L g) : IsCanonical (-L) (-g) where
  tame := hg.tame.neg
  double := by
    obtain ⟨d,hd,ud,ed,wd⟩ := hg.double
    obtain ⟨e,he⟩ := ud.exists_right_inv
    refine ⟨e, ?_, IsUnit.of_mul_eq_one _ ((mul_comm ..).trans he), ?_, ?_⟩
    · rw [smul_neg, smul_neg, Line.pull_neg, neg_sub_neg, ← neg_sub]
      exact Line.inv_mem_of_mul hd he
    · rw [recip he, ed]
      exact inv_one
    · intro r v x
      rw [recip he, map_inv₀, weight_neg, weight_neg, inv_pow, inv_pow, ← mul_inv, wd]

theorem sub (hg : IsCanonical L g) (hh : IsCanonical M h) :
    IsCanonical (L-M) (g-h) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hg.add hh.neg

theorem pull (hg : IsCanonical L g) {f : Y ⟶ X} (hf : f.Additive) :
    IsCanonical (L.pull f) (g.pull f) where
  tame := hg.tame.pull f
  double := by
    obtain ⟨d,hd,ud,ed,wd⟩ := hg.double
    refine ⟨f.comap d, ?_, ud.map f.comap, ?_, ?_⟩
    · have e : ((2 • L).pull f).pull (2 • 𝟙 Y) = ((2 • L).pull (2 • 𝟙 X)).pull f := by
        have he : (2 • 𝟙 Y) ≫ f = f ≫ (2 • 𝟙 X) := Hom.ext _ _ fun _ => hf.map_nsmul _ _
        exact congrArg (2 • L).pull he
      rw [← Line.pull_nsmul, ← Line.pull_nsmul, e, ← Line.pull_sub]
      exact Line.comap_mem _ f hd
    · rw [Hom.comap_apply, hf.map_zero, ed]
    · intro r v y
      rw [Hom.comap_apply, weight_pull, weight_pull, hf.map_nsmul, wd]

theorem origin (hg : IsCanonical L g) (v : Abs r) : g.weight v 0 = 1 := by
  obtain ⟨d,-,-,ed,wd⟩ := hg.double
  have h := wd v 0
  rw [ed, map_one, one_mul, smul_zero] at h
  apply (pow_eq_one_iff_of_nonneg (g.pos v _).le (n := 6) (by decide)).mp
  apply mul_left_cancel₀ (pow_pos (g.pos v 0) 2).ne'
  rw [← pow_add, mul_one]
  exact h

variable [X.ProperConnected]

private theorem agree (hs : s ∈ L.sects) (ht : t ∈ L.sects) (ut : IsUnit t)
    (e : s (0 : X (LR.self KB)) = t 0) (x : X (LR.self KB)) :
    s x = t x := by
  obtain ⟨u,hu⟩ := ut.exists_right_inv
  have h := Line.mul_mem hs (Line.inv_mem_of_mul ht hu)
  rw [add_neg_cancel, Line.mem_zero] at h
  have h' := reg_const h x 0
  rw [Fn.mul_apply, Fn.mul_apply, e, ← Fn.mul_apply t, hu, Fn.one_apply] at h'
  have hu' := congrArg (fun z : X.Fn => z x) hu
  change t x * u x = 1 at hu'
  exact (IsUnit.of_mul_eq_one _ ((mul_comm ..).trans hu')).mul_right_cancel (h'.trans hu'.symm)

private theorem unit_double (hg : IsCanonical L g) (hs : s ∈ L.sects) (u : IsUnit s)
    (e : s (0 : X (LR.self KB)) = 1) (v : Abs r) (x : X (LR.self KB)) :
    (v.abs (s x) * g.weight v x)^4 = v.abs (s (2 • x)) * g.weight v (2 • x) := by
  obtain ⟨d,hd,-,ed,wd⟩ := hg.double
  have hd' := Line.mul_mem hd (Line.comap_mem _ (2 • 𝟙 X) (Line.pow_mem hs 2))
  rw [sub_add_cancel] at hd'
  have ha := agree hd' (Line.pow_mem hs 8) (u.pow _) (by simp [ed,e]) x
  rw [Fn.mul_apply, Hom.comap_apply, Hom.nsmul_apply, Space.id_apply, Fn.pow_apply,
    Fn.pow_apply] at ha
  have h0 (y) := mul_nonneg (v.abs.nonneg (s y)) (g.pos v y).le
  apply (pow_left_inj₀ (pow_nonneg (h0 x) _) (h0 _) (n := 2) (by decide)).mp
  rw [← pow_mul, show 4*2 = 8 from rfl, mul_pow, ← map_pow, ← ha, map_mul, map_pow,
    mul_comm (v.abs (d x)), mul_assoc, wd, ← mul_pow]

private theorem le_one_of_quartic {α : Type} (w : α → ℝ) (d : α → α)
    (hd : ∀ x, (w x)^4 = w (d x)) {B : ℝ} (hb : ∀ x, w x ≤ B) (x : α) :
    w x ≤ 1 := by
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B h
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt n (show 1 < 4 by decide)
  have hpow (i : ℕ) : (w x)^(4^i) = w (d^[i] x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hd, Function.iterate_succ_apply']
  exact (hn.trans (pow_lt_pow_right₀ h hm)).not_ge ((hpow m).trans_le (hb _))

variable [X.ValProper]

private theorem unit_le (hg : IsCanonical L g) (hs : s ∈ L.sects) (u : IsUnit s)
    (e : s (0 : X (LR.self KB)) = 1) (v : Abs r) (x : X (LR.self KB)) :
    v.abs (s x) * g.weight v x ≤ 1 := by
  obtain ⟨N,-,h⟩ := hg.tame.bound hs
  exact le_one_of_quartic (fun y => v.abs (s y) * g.weight v y) (fun y => 2 • y)
    (hg.unit_double hs u e v) (h v) x

/-- Any rigidified unit section has norm identically one. -/
theorem unit (hg : IsCanonical L g) (hs : s ∈ L.sects) (u : IsUnit s)
    (e : s (0 : X (LR.self KB)) = 1) (v : Abs r) (x : X (LR.self KB)) :
    v.abs (s x) * g.weight v x = 1 := by
  refine (hg.unit_le hs u e v x).antisymm ?_
  obtain ⟨t,ht⟩ := u.exists_right_inv
  have h := hg.neg.unit_le (Line.inv_mem_of_mul hs ht)
    (IsUnit.of_mul_eq_one _ ((mul_comm ..).trans ht))
    (by rw [recip ht, e]; exact inv_one) v x
  calc
    _ = (v.abs (s x) * g.weight v x) * (v.abs (t x) * (-g).weight v x) := by
      rw [mul_mul_mul_comm, weight_neg, mul_inv_cancel₀ (g.pos v x).ne', mul_one,
        ← map_mul, ← Fn.mul_apply, ht, Fn.one_apply, map_one]
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (v.abs.nonneg _) (g.pos v x).le) h

theorem unique (hg : IsCanonical L g) (hh : IsCanonical L h) : g = h := by
  refine Gauge.ext fun _ v x => ?_
  have w := hg.sub hh
  rw [sub_self] at w
  have h' := w.unit Line.one_mem isUnit_one rfl v x
  rw [Fn.one_apply, map_one, one_mul, weight_sub] at h'
  exact (div_eq_one_iff_eq (h.pos v x).ne').mp h'

end IsCanonical
end Gauge

namespace Line

/-- Admission of a canonical gauge. This is stable under sums and
negatives, and pullback by group homomorphisms. -/
def Canonical (L : Line X) : Prop := ∃ g, Gauge.IsCanonical L g

theorem Canonical.zero : Canonical (0 : Line X) := ⟨_, .zero⟩

theorem Canonical.add (hL : L.Canonical) (hM : M.Canonical) : (L+M).Canonical :=
  hL.elim fun _ hg => hM.elim fun _ hh => ⟨_, hg.add hh⟩

theorem Canonical.neg (hL : L.Canonical) : (-L).Canonical := hL.elim fun _ hg => ⟨_, hg.neg⟩

theorem Canonical.pull (hL : L.Canonical) {f : Y ⟶ X} (hf : f.Additive) :
    (L.pull f).Canonical := hL.elim fun _ hg => ⟨_, hg.pull hf⟩

private def good : AddSubgroup (Line X) :=
  { carrier := {L | L.Canonical}, add_mem' := Canonical.add
    zero_mem' := Canonical.zero
    neg_mem' := Canonical.neg }

theorem Canonical.sub (hL : L.Canonical) (hM : M.Canonical) : (L-M).Canonical :=
  good.sub_mem hL hM

theorem Canonical.nsmul (hL : L.Canonical) (n : ℕ) : (n • L).Canonical :=
  good.nsmul_mem hL n

theorem Canonical.zsmul (hL : L.Canonical) (n : ℤ) : (n • L).Canonical :=
  good.zsmul_mem hL n

theorem Canonical.sum {ι : Type*} {S : Finset ι} {L : ι → Line X}
    (h : ∀ i ∈ S, (L i).Canonical) : (∑ i ∈ S, L i).Canonical :=
  good.sum_mem h

theorem Canonical.of_rigid (hs : s ∈ L.sects) (u : IsUnit s)
    (e : s (0 : X (LR.self KB)) = 1) : L.Canonical := by
  obtain ⟨t,ht⟩ := u.exists_right_inv
  have ut : IsUnit t := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans ht)
  have et : t (0 : X (LR.self KB)) = 1 := by
    rw [Gauge.IsCanonical.recip ht, e]
    exact inv_one
  let k : Gauge X := fun _ v x => Real.log (v.abs (t x))
  have hk {r} (v : Abs r) x : k.weight v x = v.abs (t x) :=
    Real.exp_log (v.abs.pos ((ut.map (Fn.eval x)).ne_zero))
  have h1 {r} (v : Abs r) x : v.abs (s x) * k.weight v x = 1 := by
    rw [hk, ← map_mul, ← Fn.mul_apply, ht, Fn.one_apply, map_one]
  have u₂ := u.pow 2
  refine ⟨k, ?_, ?_⟩
  · apply Gauge.Tame.pencil
    refine ⟨Line.pow_mem hs 2, Line.pow_mem hs 2, fun _ x => .inl (u₂.map (Fn.eval x)),
      1, by decide, ?_⟩
    intro r v x
    rw [max_self, Fn.pow_apply, map_pow, ← mul_pow, h1]
    simp

  · refine ⟨s^8 * (2 • 𝟙 X).comap (t^2), ?_, (u.pow _).mul ((ut.pow _).map _),
      by simp [e,et], ?_⟩
    · rw [sub_eq_add_neg, ← pull_neg, ← smul_neg]
      exact Line.mul_mem (pow_mem hs _) (comap_mem _ _ (pow_mem (inv_mem_of_mul hs ht) _))
    · intro r v x
      rw [Fn.mul_apply, Fn.pow_apply, Hom.comap_apply, Hom.nsmul_apply, Space.id_apply,
        Fn.pow_apply, map_mul, map_pow, map_pow, mul_right_comm, ← mul_pow, h1, one_pow, one_mul,
        hk]

omit [X.Group] in
private theorem normalize (hs : s ∈ L.sects) (u : IsUnit s) (o : X (LR.self KB)) :
    ∃ t ∈ L.sects, IsUnit t ∧ t o = 1 ∧ (s o : KB) • t = s := by
  have hn : (s o : KB) ≠ 0 := (u.map (Fn.eval o)).ne_zero
  refine ⟨(s o : KB)⁻¹ • s, L.sects.smul_of_tower_mem _ hs, ?_, ?_, smul_inv_smul₀ hn _⟩
  · rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).map _).mul u
  · exact inv_mul_cancel₀ hn

theorem Canonical.of_unit (hs : s ∈ L.sects) (u : IsUnit s) : L.Canonical :=
  let ⟨_, ht, ut, et, _⟩ := normalize hs u 0
  of_rigid ht ut et

/-! Extend additively so the formal size arithmetic doesn't have to
mention side conditions at every step. No estimates on this arbitrary
extension are used. -/

private theorem hasHom (v : Abs r) (x : X (LR.self KB)) :
    ∃ b : Line X →+ ℝ, (x = 0 → ∀ L, b L = 0) ∧
      (X.ProperConnected → X.ValProper →
        ∀ ⦃L g⦄, Gauge.IsCanonical L g → b L = g r v x) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, fun _ _ => rfl, fun _ _ _ _ hg =>
      Real.exp_injective (Real.exp_zero.trans (hg.origin v).symm)⟩
  by_cases hX : X.ProperConnected ∧ X.ValProper
  swap
  · exact ⟨0, fun _ _ => rfl, fun h h' => (hX ⟨h,h'⟩).elim⟩
  obtain ⟨_, _⟩ := hX
  choose k hk using fun L : good (X := X) => (show Canonical L.val from L.property)
  let b : good (X := X) →+ ℝ := AddMonoidHom.mk' (fun L => k L r v x) (by
    intro L M
    rw [(hk (L+M)).unique ((hk L).add (hk M))]; rfl)
  obtain ⟨b', hb'⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    good.subtype Subtype.val_injective b
  refine ⟨b', fun h => (hx h).elim, ?_⟩
  intro _ _ L g hg
  let L' : good := ⟨L, ⟨g,hg⟩⟩
  rw [hg.unique (hk L')]
  exact DFunLike.congr_fun hb' L'

private def hom (v : Abs r) (x : X (LR.self KB)) := (hasHom v x).choose

variable (L M v) (x : X (LR.self KB))

/-- Positive frame weight in the canonical metric, with arbitrary
additive-in-logs extension outside the domain of canonicity. Use
`gauge_eq` to compute. -/
def gauge : ℝ := Real.exp (hom v x L)

theorem gauge_pos : 0 < L.gauge v x := Real.exp_pos _

theorem gauge_nonneg : 0 ≤ L.gauge v x := (L.gauge_pos v x).le

@[simp] theorem gauge_origin : L.gauge v 0 = 1 := by
  unfold gauge hom
  rw [(hasHom v (0 : X (LR.self KB))).choose_spec.1 rfl, Real.exp_zero]

@[simp] theorem gauge_zero : (0 : Line X).gauge v x = 1 := by simp [gauge]

theorem gauge_add : (L+M).gauge v x = L.gauge v x * M.gauge v x := by
  rw [gauge, map_add, Real.exp_add]
  rfl

theorem gauge_neg : (-L).gauge v x = (L.gauge v x)⁻¹ := by
  rw [gauge, map_neg, Real.exp_neg]
  rfl

theorem gauge_sub : (L-M).gauge v x = L.gauge v x / M.gauge v x := by
  rw [gauge, map_sub, Real.exp_sub]
  rfl

theorem gauge_nsmul (n : ℕ) : (n • L).gauge v x = L.gauge v x ^ n := by
  rw [gauge, map_nsmul, nsmul_eq_mul, Real.exp_nat_mul]
  rfl

theorem gauge_zsmul (n : ℤ) : (n • L).gauge v x = L.gauge v x ^ n := by
  cases n with
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) from rfl, natCast_zsmul, zpow_natCast, gauge_nsmul]
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, gauge_neg,
      natCast_zsmul, zpow_neg, zpow_natCast, gauge_nsmul]

theorem gauge_sum {ι : Type*} (S : Finset ι) (L : ι → Line X) :
    (∑ i ∈ S, L i).gauge v x = ∏ i ∈ S, (L i).gauge v x := by
  simp only [gauge, map_sum, Real.exp_sum]

/-- Fiber norm in the gauge. -/
def size (L : Line X) (v : Abs r) (s : X.Fn) (x : X (LR.self KB)) : ℝ :=
  v.abs (s x) * L.gauge v x

@[simp] theorem size_zero : L.size v 0 x = 0 := by simp [size]
@[simp] theorem size_one : L.size v 1 x = L.gauge v x := by simp [size]

variable (s t)

theorem size_nonneg : 0 ≤ L.size v s x :=
  mul_nonneg (v.abs.nonneg _) (L.gauge_nonneg ..)


theorem size_pos_iff : 0 < L.size v s x ↔ s x ≠ 0 := by
  rw [size, mul_pos_iff_of_pos_right (L.gauge_pos ..), (v.abs.nonneg _).lt_iff_ne',
    ne_eq, v.abs.eq_zero]

@[simp] theorem size_origin : L.size v s 0 = v.abs (s (0 : X (LR.self KB))) := by simp [size]

@[simp] theorem size_zero_line : (0 : Line X).size v s x = v.abs (s x) := by simp [size]

@[simp] theorem size_neg : L.size v (-s) x = L.size v s x := by simp [size]

theorem size_smul (c : KB) : L.size v (c • s) x = v.abs c * L.size v s x := by
  rw [size, Fn.smul_apply]
  change v.abs (c * (s x : KB)) * _ = _
  rw [map_mul, mul_assoc]
  rfl

theorem size_mul : (L+M).size v (s*t) x = L.size v s x * M.size v t x := by
  rw [size, Fn.mul_apply, map_mul, gauge_add, mul_mul_mul_comm]
  rfl

theorem size_pow (n : ℕ) : (n • L).size v (s^n) x = L.size v s x ^ n := by
  rw [size, Fn.pow_apply, map_pow, gauge_nsmul, ← mul_pow]
  rfl

theorem size_prod {ι : Type*} (S : Finset ι) (L : ι → Line X) (s : ι → X.Fn) :
    (∑ i ∈ S, L i).size v (∏ i ∈ S, s i) x = ∏ i ∈ S, (L i).size v (s i) x := by
  rw [size, Fn.prod_apply, map_prod, gauge_sum, ← Finset.prod_mul_distrib]
  rfl

theorem size_add_le : L.size v (s+t) x ≤ archLoss r 2 * max (L.size v s x) (L.size v t x) := by
  simp only [size, Fn.add_apply]
  rw [← max_mul_of_nonneg _ _ (L.gauge_nonneg ..), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v.add_le ..) (L.gauge_nonneg ..)

variable {L M s t v x}

theorem size_sum_le {ι : Type*} (S : Finset ι) {s : ι → X.Fn} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ S, L.size v (s i) x ≤ B) :
    L.size v (∑ i ∈ S, s i) x ≤ archLoss r S.card * B := by
  have gp := L.gauge_pos v x
  rw [size, Fn.sum_apply, ← le_div_iff₀ gp, mul_div_assoc]
  exact v.sum_le _ (div_nonneg hB gp.le) (fun i hi => (le_div_iff₀ gp).mpr (h i hi))

variable [X.ProperConnected] [X.ValProper]

theorem gauge_eq (h : Gauge.IsCanonical L g) (v : Abs r) (x : X (LR.self KB)) :
    L.gauge v x = g.weight v x :=
  congrArg Real.exp ((hasHom v x).choose_spec.2 inferInstance inferInstance h)

theorem size_rigid (hs : s ∈ L.sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1)
    (v : Abs r) (x : X (LR.self KB)) :
    L.size v s x = 1 := by
  obtain ⟨_,hg⟩ := Canonical.of_unit hs u
  rw [size, gauge_eq hg]
  exact hg.unit hs u e v x

theorem size_unit (hs : s ∈ L.sects) (u : IsUnit s)
    (v : Abs r) (x : X (LR.self KB)) :
    L.size v s x = v.abs (s (0 : X (LR.self KB))) := by
  obtain ⟨t, ht, ut, et, eq⟩ := normalize hs u 0
  calc
    _ = L.size v ((s (0 : X (LR.self KB)) : KB) • t) x := by rw [eq]
    _ = _ := by rw [size_smul, size_rigid ht ut et, mul_one]

/-- Every rigidified isomorphism is pointwise isometric. -/
theorem gauge_rigid (hs : s ∈ (M-L).sects) (u : IsUnit s)
    (e : s (0 : X (LR.self KB)) = 1) (v : Abs r) (x : X (LR.self KB)) :
    v.abs (s x) * M.gauge v x = L.gauge v x := by
  have h := size_rigid hs u e v x
  rwa [size, gauge_sub, ← mul_div_assoc, div_eq_one_iff_eq (L.gauge_pos ..).ne'] at h

theorem size_rigid_mul (hs : s ∈ (M-L).sects) (u : IsUnit s)
    (e : s (0 : X (LR.self KB)) = 1) (v : Abs r) (t : X.Fn) (x : X (LR.self KB)) :
    M.size v (s*t) x = L.size v t x := by
  rw [← sub_add_cancel M L, size_mul, size_rigid hs u e, one_mul]

theorem Canonical.bound (hL : L.Canonical) (hs : s ∈ L.sects) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) x, L.size v s x ≤ kCost r N := by
  obtain ⟨_,hg⟩ := hL
  simpa only [size, gauge_eq hg] using hg.tame.bound hs

theorem Canonical.lower {ι : Sort*} (hL : L.Canonical) (s : ι → X.Fn)
    (hs : ∀ i, s i ∈ L.sects) (hgen : ∀ ⦃R⦄ (x : X R), ∃ i, IsUnit (s i x)) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) x, ∃ i, (kCost r N)⁻¹ ≤ L.size v (s i) x := by
  obtain ⟨_,hg⟩ := hL
  simpa only [size, gauge_eq hg] using hg.tame.lower s hs hgen

variable [Y.ProperConnected] [Y.ValProper] {f : Y ⟶ X}

theorem Canonical.gauge_pull (hL : L.Canonical) (hf : f.Additive)
    (v : Abs r) (y : Y (LR.self KB)) :
    (L.pull f).gauge v y = L.gauge v (f y) := by
  obtain ⟨_,hg⟩ := hL
  rw [gauge_eq (hg.pull hf), gauge_eq hg, Gauge.weight_pull]

theorem Canonical.size_pull (hL : L.Canonical) (hf : f.Additive)
    (v : Abs r) (s : X.Fn) (y : Y (LR.self KB)) :
    (L.pull f).size v (f.comap s) y = L.size v s (f y) := by
  rw [size, hL.gauge_pull hf]
  rfl

end Line
end Conjectures.Bsd.SeedEcTower.AG

namespace Conjectures.Bsd.SeedEcTower.AG
open Space

section
variable {A : Type} [CommRing A] {X Y Z : Space A}

namespace Space

def castExtend (σ : A →+* A) (e : X.base σ = Y) :
    X.Fn →+* Y.Fn := e ▸ X.extend σ

lemma castExtend_smul (σ : A →+* A) (e : X.base σ = Y)
    (k : A) (s : X.Fn) :
    castExtend σ e (k • s) = σ k • castExtend σ e s := by
  cases e; rfl

lemma castExtend_comp (σ τ : A →+* A) (e : X.base (σ.comp τ) = Z)
    (d : X.base τ = Y) (c : Y.base σ = Z) (s : X.Fn) :
    castExtend (σ.comp τ) e s = castExtend σ c (castExtend τ d s) := by
  cases d; cases c; rfl

end Space
end

variable {X : Space KB}

namespace Space

/-- Base changing the space along any Galois action is strictly the
same space, as is convenient for spaces defined over the integers. -/
class GalStable (X : Space KB) : Prop where
  base_eq (σ : Gal(KB/ℚ)) : X.base σ.toRingHom = X

/-- On explicit curve spaces, this reduces to `extend`. -/
def twist (X : Space KB) [X.GalStable] (σ : Gal(KB/ℚ)) : X.Fn →+* X.Fn :=
  castExtend σ.toRingHom (GalStable.base_eq σ)

variable [X.GalStable] (σ τ : Gal(KB/ℚ)) (s : X.Fn)

lemma twist_smul (k : KB) :
    X.twist σ (k • s) = σ k • X.twist σ s :=
  castExtend_smul σ.toRingHom _ _ _

lemma twist_algebraMap (k : KB) :
    X.twist σ (algebraMap KB X.Fn k) = algebraMap _ _ (σ k) := by
  simpa only [Algebra.smul_def, mul_one, map_one] using
    twist_smul σ (1 : X.Fn) k

@[simp] lemma twist_one : X.twist 1 s = s := rfl

lemma twist_mul :
    X.twist (σ * τ) s = X.twist σ (X.twist τ s) :=
  castExtend_comp σ.toRingHom τ.toRingHom _ _ _ _

@[simp] lemma twist_inv_twist : X.twist σ⁻¹ (X.twist σ s) = s := by
  rw [← twist_mul, inv_mul_cancel, twist_one]

@[simp] lemma twist_twist_inv : X.twist σ (X.twist σ⁻¹ s) = s := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

end Space
variable [X.GalStable]

namespace Space.Fn

/-- A raw function (e.g. a line section) defined over a given number
field, in Galois action sense. -/
def Over (F : NF) (s : X.Fn) : Prop :=
  ∀ σ ∈ F.field.fixingSubgroup, X.twist σ s = s

namespace Over

variable {F F' : NF} {s t : X.Fn}

lemma mono (hs : Over F s) (h : F ≤ F') : Over F' s :=
  fun σ hσ => hs σ (IntermediateField.fixingSubgroup_le h hσ)

lemma zero : Over F (0 : X.Fn) := fun _ _ => map_zero _

lemma one : Over F (1 : X.Fn) := fun _ _ => map_one _

lemma add (hs : Over F s) (ht : Over F t) : Over F (s + t) :=
  fun σ h => by rw [map_add, hs σ h, ht σ h]

lemma neg (hs : Over F s) : Over F (-s) :=
  fun σ h => by rw [map_neg, hs σ h]

lemma sub (hs : Over F s) (ht : Over F t) : Over F (s - t) :=
  fun σ h => by rw [map_sub, hs σ h, ht σ h]

lemma mul (hs : Over F s) (ht : Over F t) : Over F (s * t) :=
  fun σ h => by rw [map_mul, hs σ h, ht σ h]

lemma pow (hs : Over F s) (n : ℕ) : Over F (s ^ n) :=
  fun σ h => by rw [map_pow, hs σ h]

lemma smul (hs : Over F s) {a : KB} (ha : a ∈ F) : Over F (a • s) :=
  fun σ h => by
    have : σ a = a := (F.field.mem_fixingSubgroup_iff σ).mp h a ha
    rw [twist_smul, hs σ h, this]

lemma algebraMap {a : KB} (ha : a ∈ F) : Over F (algebraMap KB X.Fn a) := by
  simpa only [Algebra.smul_def, mul_one] using (one (X := X)).smul ha

variable {ι : Type*} {u : Finset ι} {f : ι → X.Fn}

lemma sum (hf : ∀ i ∈ u, Over F (f i)) : Over F (∑ i ∈ u, f i) :=
  fun σ h => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hf i hi σ h

lemma prod (hf : ∀ i ∈ u, Over F (f i)) : Over F (∏ i ∈ u, f i) :=
  fun σ h => by rw [map_prod]; exact Finset.prod_congr rfl fun i hi => hf i hi σ h

end Over
end Space.Fn

variable {ι : Type} {G : ι → Space KB} [∀ i, (G i).GalStable]
namespace Space
instance : (pi G).GalStable :=
  ⟨fun σ => (congrArg pi (funext fun i =>
    GalStable.base_eq (X := G i) σ) : _)⟩
end Space

variable (E : Curve)
instance : (E.X KB).GalStable :=
  ⟨fun _ => E.base_X _⟩
end Conjectures.Bsd.SeedEcTower.AG

namespace Conjectures.Bsd.SeedEcTower.AG
open Space
variable {X : Space KB} [X.Group] {r : RP} (L : Line X)
namespace Line
def LE (v : Abs r) (s : X.Fn) (B : ℝ) : Prop :=
  ∀ x, L.size v s x ≤ B

def Small (v : Abs r) (s : X.Fn) : Prop :=
  s ∈ L.sects ∧ L.LE v s 1

structure Nice (s : X.Fn) (c : ℝ) : Prop where
  mem : s ∈ L.sects
  le {r : RP} (v : Abs r) : L.LE v s (archLoss r (Real.exp c))
end Line
end Conjectures.Bsd.SeedEcTower.AG

namespace Conjectures.Bsd.S3VerbatimGauge
open Filter CategoryTheory
open SeedEcTower.AG SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open scoped Classical

variable {E : Curve}

/-- Admissibility & cost c. Eventually defined over a fixed number
field and bounded by exp(c D²) archimedean and 1 nonarchimedean,
with a fixed bounded loss in both. -/
structure Good (W : HMat ℕ) (m : LitMult E) (c : ℝ) : Prop where
  allowed : W.Allowed
  mem : ∀ᶠ D in divFilter, m D ∈ (Ec.dLine E D W).sects
  isOver : ∃ F : NF, ∀ᶠ D in divFilter, (m D).Over F
  bound : ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter, ∀ ⦃r⦄ (v : Abs r),
    (Ec.dLine E D W).LE v (m D) (kCost r n * archLoss r (Real.exp (c * D ^ 2)))

/-- The interface ranges over all local rings. This retraction fixes
    every geometric point and introduces no new tests of a bound. -/
def geometric {R : LR KB} (x : Ec.world E R) : Ec.world E (LR.self KB) :=
  if h : R = LR.self KB then h ▸ x else 0

theorem geometric_self (x : Ec.world E (LR.self KB)) : geometric x = x := by
  simp [geometric]

/-- Preserve the deck, normalization, cost and denominator data supplied
    by the caller. Both tests on the literal are fixed by the source. -/
def install (base : GaugeSpec E) : GaugeSpec E :=
  { base with
    isOver := fun F s => s.Over F
    size := fun {_} v L s {_} x => L.size v s (geometric x) }

theorem over_iff (base : GaugeSpec E) (F : NF) (s : (Ec.world E).Fn) :
    (install base).isOver F s ↔
      ∀ σ ∈ F.field.fixingSubgroup, (Ec.world E).twist σ s = s := Iff.rfl

theorem size_eq (base : GaugeSpec E) {r : RP} (v : Abs r) (L : Line (Ec.world E))
    (s : (Ec.world E).Fn) (x : Ec.world E (LR.self KB)) :
    (install base).size v L s x = v.abs (s x) * L.gauge v x := by
  change L.size v s (geometric x) = _
  rw [geometric_self, Line.size]

theorem le_iff (base : GaugeSpec E) {r : RP} (v : Abs r) (L : Line (Ec.world E))
    (s : (Ec.world E).Fn) (B : ℝ) :
    LitMult.LineLE (install base) L v s B ↔ L.LE v s B := by
  refine ⟨fun h x => ?_, fun h {_} x => h (geometric x)⟩
  simpa only [size_eq, Line.size] using h x

theorem good_iff (base : GaugeSpec E) (W : HMat ℕ) (m : LitMult E) (c : ℝ) :
    LitMult.Good (install base) W m c ↔ Good W m c := by
  constructor
  · rintro ⟨ha,hm,hf,n,hn,h⟩
    refine ⟨ha,hm,hf,n,hn,?_⟩
    filter_upwards [h] with D hD
    exact fun {_} v => (le_iff base v _ _ _).mp (hD v)
  · rintro ⟨ha,hm,hf,n,hn,h⟩
    refine ⟨ha,hm,hf,n,hn,?_⟩
    filter_upwards [h] with D hD
    exact fun {_} v => (le_iff base v _ _ _).mpr (hD v)

open Conjectures.Bsd.MegaC14C15.Endpoint
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof
open Conjectures.Bsd.RankLowerIndependentRational.DirectC13C15
open Curve

variable {a : ℕ}

/-- Arbitrarily large weights, including for a single row. -/
theorem largeWeight (ha : 0 < a) (B : ℕ) :
    ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧ w ≠ 0 := by
  let i : Fin a := ⟨0,ha⟩
  let w : Fin a → ℤ := fun _ => ((B + 1 : ℕ) : ℤ)
  have hw : (w i).natAbs = B + 1 := Int.natAbs_natCast _
  have hm : (w i).natAbs ^ 2 ≤ mass w :=
    Finset.single_le_sum (f := fun j => (w j).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  refine ⟨w,?_,fun h => ?_⟩
  · rw [hw] at hm
    have hb : B ≤ (B + 1)^2 := (Nat.le_succ B).trans (Nat.le_self_pow (by decide) _)
    exact (hb.trans hm).trans (Nat.le_mul_of_pos_left _ (by unfold depth; positivity))
  · rw [h] at hw
    simp at hw

/-- Vary just one marked coordinate. -/
private theorem oneMarker (i : Fin a) (y : E.Proj KB) :
    ∃ x : Ec.world E (LR.self KB), Ec.projE E (z i) x = y ∧
      ∀ j : Fin a, j ≠ i → Ec.projE E (z j) x = 0 := by
  let F := fun n => ((color n).curve E).X KB
  have lift (c : Color) (hc : c = color (z i)) (u : (c.curve E).Proj KB) :
      ∃ x : Ec.world E (LR.self KB), E.axisAt KB c color (z i) x = u ∧
        ∀ j : Fin a, j ≠ i → Ec.projE E (z j) x = 0 := by
    subst c
    let x : Ec.world E (LR.self KB) := vary (F := F) 0 (z i) (R := LR.self KB) u
    refine ⟨x,?_,?_⟩
    · rw [Curve.axisAt_self]
      exact vary_same (F := F) 0 (z i) (R := LR.self KB) u
    · intro j hj
      have h : E.axis KB color (z j) x = 0 :=
        vary_ne (F := F) 0 (R := LR.self KB) (RectProof.distinct.ne hj) u
      rw [Ec.projE, Curve.axisAt, Space.comp_apply, h]
      exact (E.colorId_additive ..).map_zero
  exact lift .E (colorZ i).symm y

/-- A nonzero weight reaches every geometric point under the W32 matrix. -/
theorem reaches {w : Fin a → ℤ} (hw : w ≠ 0) (y : E.Proj KB) :
    ∃ x : Ec.world E (LR.self KB),
      proj0 E (E.lin kbI color color (matrix w) x) = y := by
  let _ := cubeLaw
  let _ := jetDivision
  let _ := Curve.thetaPositive
  let _ := unaryRR
  let _ := unary
  let _ := unaryDivide
  let _ := unaryFactor
  let _ := unaryCover
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := not_forall.mp (fun h => hw (funext h))
  obtain ⟨u,hu⟩ := E.zsmul_surjective_algClosed KB hi ((E.project KB).symm y)
  obtain ⟨x,hx,hz⟩ := oneMarker i (E.project KB u)
  refine ⟨x,?_⟩
  rw [← projE_zero, ← Space.comp_apply, matrixAxis, Hom.sum_apply]
  simp only [Hom.zsmul_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by
    rw [hz j hj]
    change w j • (0 : E.Proj KB) = 0
    exact smul_zero (A := E.Proj KB) (w j)), hx, ← map_zsmul]
  exact (congrArg (E.project KB) hu).trans ((E.project KB).apply_symm_apply y)

/-- Use the jet interpolation of the direct stitch at an additional
    point y. Multiplying by the theta section fixes the origin value. -/
private theorem perturbation (q y : E.Proj KB) (hy : y ≠ 0) (hne : y ≠ q)
    {k : ℕ} (hk : 2 < k) :
    ∃ s ∈ ((2*k) • E.theta KB).sects, s (R := LR.self KB) 0 = 0 ∧
      s (R := LR.self KB) y ≠ 0 ∧ ∀ {R : LR KB} (u : E.X KB R),
        Ec.zAt E q u ^ k = 0 → s u = 0 := by
  let _ := cubeLaw
  let _ := jetDivision
  let _ := Curve.thetaPositive
  let _ := unaryRR
  let _ := unary
  let p : Bool → E.Proj KB := fun b => bif b then q else y
  let r : Bool → ℕ := fun b => bif b then k else 1
  have inj : Function.Injective p := by
    intro i j
    cases i <;> cases j <;> simp [p,hne,Ne.symm hne]
  have len : (↑(∑ i, r i) : ℤ) < ↑(2*k-1 : ℕ) := by
    rw [Fintype.sum_bool]
    change ((k+1 : ℕ) : ℤ) < ↑(2*k-1 : ℕ)
    omega
  let value (b : Bool) : Fin (r b) → KB := if b then 0 else 1
  have div := Line.HasDiv.nsmul_theta (E := E) (F := KB) (2*k-1)
  obtain ⟨t,ht⟩ := div.jetSeqs_surjective p inj r len value
  have atQ : E.jetSeq q k t.val = 0 := congrFun ht true
  have atY : E.jetSeq y 1 t.val = 1 := congrFun ht false
  have top : E.jet y 0 t.val = 1 := congrFun atY ⟨0,by decide⟩
  rw [Curve.jet_zero _ t.property] at top
  obtain ⟨g,_,eq⟩ := (Curve.van_iff_seq.mpr atQ).divide t.property
  refine ⟨t.val * E.sz KB, ?_, ?_, ?_, ?_⟩
  · have h := Line.mul_mem t.property (E.sz_mem KB)
    rw [← succ_nsmul, show 2*k-1+1 = 2*k by omega] at h
    exact h
  · rw [Fn.mul_apply, Curve.sz_apply, Proj.z_zero, mul_zero]
  · rw [Fn.mul_apply, top, one_mul, Curve.sz_apply]
    exact (Proj.z_eq_zero _).not.mpr hy
  · intro R u hu
    rw [Fn.mul_apply, eq, Fn.mul_apply, Fn.pow_apply, Curve.zAt_apply]
    change (u - q.map (algebraMap KB R)).z ^ k = 0 at hu
    rw [hu, zero_mul, zero_mul]

/-- A whole section of the actual pulled line, nonzero at x and zero
    on the entire thickened set. No relation on the sites is assumed. -/
theorem freeDirection (ha : 0 < a) (P : Fin a → E.Point KB) {w : Fin a → ℤ}
    (hw : w ≠ 0) :
    ∃ x : Ec.world E (LR.self KB), ∀ᶠ D in divFilter,
      ∃ s ∈ (Ec.dLine E D (Endpoint.S w)).sects,
        atO s = 0 ∧ s x ≠ 0 ∧
        ∀ {R : LR KB} (u : Ec.world E R), Thick z P D u → s u = 0 := by
  let _ := cubeLaw
  let q := (∑ i, w i • P i).toProj
  let _ := E.infinitePointsKB
  let _ : Infinite (E.Proj KB) := Infinite.of_injective _ (E.project KB).injective
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset ({0,q} : Finset (E.Proj KB))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨x,hx⟩ := reaches hw y
  refine ⟨x,?_⟩
  have allowed : (center a).Allowed := (HMat.Graded.diagId _).nsmul _
  filter_upwards [divFilter.eventually_pos, HMat.Graded.eventually_doubled_sq allowed]
    with D hD hd
  have hk : 2 < halfIndex a D := by
    have : 0 < a * D^2 := by positivity
    unfold halfIndex
    rw [mul_assoc]
    omega
  obtain ⟨t,ht,h0,hty,van⟩ := perturbation q y hy.1 hy.2 hk
  let s := (proj0 E).comap t
  have mem : s ∈ (Ec.dLine E D (center a)).sects := by
    rw [centerLine]
    exact Line.comap_mem _ _ ht
  refine ⟨E.widthPull kbI color color (D^2 • center a) (matrix w) s, ?_, ?_, ?_, ?_⟩
  · rw [← pullCenter, Ec.dLine, ← width_nsmul_pull]
    exact E.widthPull_mem kbI hd (matrixInt w) mem
  · rw [pullO, atO]
    change t (proj0 E (R := LR.self KB) 0) = 0
    rw [proj0, (E.axis_additive KB color 0).map_zero]
    exact h0
  · rw [Curve.widthPull, Ne, Line.cpull_apply_zero_iff, show s = (proj0 E).comap t from rfl,
      Hom.comap_apply, hx]
    exact hty
  · intro R u hu
    rw [Curve.widthPull, Line.cpull_apply_zero_iff]
    exact van _ (Axis.atSum P w ha hD hu)

/-- The fixed field criterion of EC/Local/Fix. -/
theorem mem_iff_fix (F : NF) {x : KB} :
    x ∈ F ↔ ∀ g ∈ F.field.fixingSubgroup, g x = x := by
  conv_lhs =>
    rw [← SeedC03.NF.mem_field, ← InfiniteGalois.fixedField_fixingSubgroup F.field]
  exact IntermediateField.mem_fixedField_iff F.field.fixingSubgroup x

/-- Each level has an algebraic scalar, but no fixed number field
    contains the scalars at all sufficiently divisible levels. -/
private theorem rootsEscape (F : NF) {ζ : ℕ → KB}
    (hz : ∀ D, IsPrimitiveRoot (ζ D) (D+1)) :
    ∀ᶠ D in divFilter, ζ D ∉ F := by
  filter_upwards [(eventually_ge_atTop (NumberField.Units.torsionOrder F)).filter_mono divFilter.le_atTop]
      with D hD h
  have hh : IsPrimitiveRoot (⟨ζ D,h⟩ : F) (D+1) := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    exact hz D
  have he := Nat.le_of_dvd (NumberField.Units.torsionOrder_pos F)
    (NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hh)
  exact (Nat.not_succ_le_self D) (he.trans hD)

def fixedField (s : LitMult E) : Prop :=
  ∃ F : NF, ∀ᶠ D in divFilter, (s D).Over F

/-- Nonvanishing at one geometric point lets us cancel a whole section.
    No descent of that point, or of the starting literal, is needed. -/
private theorem scalar_fixed {s : (Ec.world E).Fn} {F : NF} {b : KB}
    (hs : s.Over F) (hb : (b • s).Over F) (x : Ec.world E (LR.self KB))
    (hx : s x ≠ 0) : b ∈ F := by
  apply (mem_iff_fix F).mpr
  intro σ hσ
  have e := hb σ hσ
  rw [Space.twist_smul, hs σ hσ] at e
  apply mul_right_cancel₀ (show (s x : KB) ≠ 0 from hx)
  exact congrArg (fun t : (Ec.world E).Fn => (t x : KB)) e

/-- With three translates of the same literal, the two differences
    cannot both descend to a fixed field. -/
private theorem someEscape (t u : LitMult E) (x : Ec.world E (LR.self KB))
    (hne : ∀ᶠ D in divFilter, u D x ≠ 0) {ζ : ℕ → KB}
    (hz : ∀ D, IsPrimitiveRoot (ζ D) (D+1)) :
    ¬ (fixedField t ∧ fixedField (t + u) ∧ fixedField (fun D => t D + ζ D • u D)) := by
  rintro ⟨⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩⟩
  let F := (A ⊔ B) ⊔ C
  obtain ⟨D,ha,hb,hc,hn,hzD⟩ := (hA.and (hB.and (hC.and (hne.and (rootsEscape F hz))))).exists
  have h₀ : (t D).Over F := ha.mono (le_sup_left.trans le_sup_left)
  have h₁ : (t D + u D).Over F := hb.mono (le_sup_right.trans le_sup_left)
  have h₂ : (t D + ζ D • u D).Over F := hc.mono le_sup_right
  have hu := h₁.sub h₀
  have hv := h₂.sub h₀
  rw [add_sub_cancel_left] at hu hv
  exact hzD (scalar_fixed hu hv x hn)

/-- A single archimedean point refutes every bound with a fixed fee. -/
def grows (W : HMat ℕ) (v : Abs none) (x : Ec.world E (LR.self KB)) (m : LitMult E) : Prop :=
  ∀ᶠ D : ℕ in divFilter, (D : ℝ) * Real.exp ((D : ℝ) * D ^ 2) <
    (Ec.dLine E D W).size v (m D) x

theorem grows_no_bound {W : HMat ℕ} {v : Abs none} {x : Ec.world E (LR.self KB)}
    {m : LitMult E} (h : grows W v x m) (c : ℝ) :
    ¬ ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter, ∀ ⦃r⦄ (v' : Abs r),
      (Ec.dLine E D W).LE v' (m D) (kCost r n * archLoss r (Real.exp (c * D ^ 2))) := by
  rintro ⟨n,_,hb⟩
  obtain ⟨N,hN⟩ := exists_nat_gt c
  have ev := (eventually_ge_atTop (max n N)).filter_mono divFilter.le_atTop
  obtain ⟨D,hm,hd,he⟩ := (h.and (hb.and ev)).exists
  obtain ⟨lo,hi⟩ := max_le_iff.mp he
  have l : (n : ℝ) ≤ D := by exact_mod_cast lo
  have h' : c ≤ (D : ℝ) := hN.le.trans (by exact_mod_cast hi)
  apply hm.not_ge
  apply (hd v x).trans
  rw [kCost_none, archLoss_none]
  exact mul_le_mul l (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h' (sq_nonneg _)))
    (Real.exp_pos _).le (Nat.cast_nonneg _)

/-- Adjust one coefficient separately at each level. Three choices of
    the adjustment all exceed the size allowance. At least one also
    fails descent to any fixed number field. -/
theorem expensiveTranslate (W : HMat ℕ) (v : Abs none) (x : Ec.world E (LR.self KB))
    (t u : LitMult E) (hne : ∀ᶠ D in divFilter, u D x ≠ 0) :
    ∃ (m : LitMult E) (b : ℕ → KB), (∀ D, m D = t D + b D • u D) ∧
      ¬ fixedField m ∧ grows W v x m := by
  choose ζ hz using fun D : ℕ => HasEnoughRootsOfUnity.exists_isPrimitiveRoot KB (D+1)
  let A (D : ℕ) := (D : ℝ) * Real.exp ((D : ℝ) * D ^ 2)
  let G (D : ℕ) := (Ec.dLine E D W).gauge v x
  let δ (D : ℕ) := max (v.abs (u D x)) (v.abs (ζ D * (u D x : KB)))
  choose n hn using fun D => exists_nat_gt (A D / G D + δ D)
  let b (D : ℕ) : KB := ((n D : KB) - (t D x : KB)) / (u D x : KB)
  let s : LitMult E := fun D => t D + b D • u D
  have hit (D : ℕ) (hu : u D x ≠ 0) : (s D x : KB) = (n D : KB) := by
    change (t D x : KB) + ((n D : KB) - (t D x : KB)) / (u D x : KB) * (u D x : KB) = _
    rw [div_mul_cancel₀ _ hu, add_sub_cancel]
  have big (D : ℕ) (hu : u D x ≠ 0) (f : (Ec.world E).Fn)
      (c : KB) (e : (f x : KB) = (s D x : KB) + c) (hc : v.abs c ≤ δ D) :
      A D < (Ec.dLine E D W).size v f x := by
    have tri := v.abs.add_le (f x) (-c)
    have he : (f x : KB) + -c = (n D : KB) := by rw [e, add_neg_cancel_right, hit D hu]
    rw [he, v.nat_none, v.abs.map_neg] at tri
    rw [Line.size, ← div_lt_iff₀ (Line.gauge_pos ..)]
    exact lt_of_add_lt_add_right ((hn D).trans_le (tri.trans (add_le_add le_rfl hc)))
  by_contra bad
  have descent (m : LitMult E) (d : ℕ → KB) (hd : ∀ D, m D = t D + d D • u D)
      (high : grows W v x m) : fixedField m :=
    Classical.byContradiction fun no => bad ⟨m,d,hd,no,high⟩
  apply someEscape s u x hne hz
  refine ⟨descent s b (fun _ => rfl) ?_,
    descent (s + u) (fun D => b D + 1) ?_ ?_,
    descent (fun D => s D + ζ D • u D) (fun D => b D + ζ D) ?_ ?_⟩
  · filter_upwards [hne] with D hu
    exact big D hu (s D) 0 (add_zero _).symm (by
      rw [map_zero]; exact (v.abs.nonneg _).trans (le_max_left ..))
  · intro D
    rw [Pi.add_apply, add_smul, one_smul, ← add_assoc]
  · filter_upwards [hne] with D hu
    exact big D hu (s D + u D) (u D x) rfl (le_max_left ..)
  · intro D
    rw [add_smul, ← add_assoc]
  · filter_upwards [hne] with D hu
    exact big D hu (s D + ζ D • u D) (ζ D * (u D x : KB)) rfl (le_max_right ..)

/-- At zero cost the origin test is invariant under addition of any
    section vanishing at the origin, regardless of its other values. -/
theorem preserveOrigin {W : HMat ℕ} {t m : LitMult E}
    (h : LitMult.Good (L.origin E) W t 0)
    (mem : ∀ᶠ D in divFilter, m D ∈ (Ec.dLine E D W).sects)
    (same : ∀ᶠ D in divFilter, atO (m D) = atO (t D)) :
    LitMult.Good (L.origin E) W m 0 := by
  obtain ⟨F,hF⟩ := h.isOver
  obtain ⟨n,hn,hb⟩ := h.bound
  refine ⟨h.allowed,mem,⟨F,?_⟩,n,hn,?_⟩
  · filter_upwards [same,hF] with D he hd
    change atO (m D) ∈ F
    rw [he]
    exact hd
  · filter_upwards [same,hb] with D he hd
    intro r v R u
    have orig := hd v (R := R) u
    change max (v.abs (atO (m D))) (if m D u = 0 then (0:ℝ) else 1) ≤ _
    rw [he]
    apply max_le
    · exact (le_max_left _ (if t D u = 0 then (0:ℝ) else 1)).trans orig
    · rw [zero_mul,Real.exp_zero,archLoss_one,mul_one]
      exact le_trans (by split <;> simp) (one_le_kCost r hn)

private theorem selectSection {P : ℕ → (Ec.world E).Fn → Prop}
    (h : ∀ᶠ D in divFilter, ∃ s, P D s) :
    ∃ u : LitMult E, ∀ᶠ D in divFilter, P D (u D) :=
  ⟨fun D => Classical.epsilon (P D),h.mono fun _ hD => Classical.epsilon_spec hD⟩

/-- This version of the literal test works for every nonzero weight,
    every choice of sites and any initial free literal. -/
theorem costlyAtWeight (ha : 0 < a) (P : Fin a → E.Point KB)
    {w : Fin a → ℤ} (hw : w ≠ 0) (v : Abs none) {t : LitMult E}
    (ht : LitMult.Good (L.origin E) (Endpoint.S w) t 0) :
    ∃ m : LitMult E, LitMult.Good (L.origin E) (Endpoint.S w) m 0 ∧
      (∀ᶠ D in divFilter, atO (m D) = atO (t D) ∧ ∀ {R : LR KB}
        (y : Ec.world E R), Thick z P D y → m D y = t D y) ∧
      ¬ fixedField m ∧ (∃ x, grows (Endpoint.S w) v x m) ∧
      ∀ (base : GaugeSpec E) (C : ℝ), ¬ LitMult.Good (install base) (Endpoint.S w) m C := by
  obtain ⟨x,hx⟩ := freeDirection ha P hw
  obtain ⟨u,hu⟩ := selectSection hx
  obtain ⟨m,b,eq,bad,high⟩ := expensiveTranslate (Endpoint.S w) v x t u
    (hu.mono fun _ h => h.2.2.1)
  have same : ∀ᶠ D in divFilter, atO (m D) = atO (t D) ∧ ∀ {R : LR KB}
      (y : Ec.world E R), Thick z P D y → m D y = t D y := by
    filter_upwards [hu] with D hD
    rw [eq D]
    constructor
    · have h0 := hD.2.1
      unfold atO at h0 ⊢
      rw [Fn.add_apply, Fn.smul_apply, h0, smul_zero, add_zero]
    · intro R y hy
      rw [Fn.add_apply, Fn.smul_apply, hD.2.2.2 y hy, smul_zero, add_zero]
  refine ⟨m,preserveOrigin ht ?_ (same.mono fun _ h => h.1),same,bad,⟨x,high⟩,?_⟩
  · filter_upwards [hu,ht.mem] with D hD h
    rw [eq D]
    exact Submodule.add_mem _ h (Submodule.smul_of_tower_mem _ _ hD.1)
  · intro base C h
    exact grows_no_bound high C ((good_iff base _ _ _).mp h).bound

/-- The conclusion of DirectC13C15.Axis.costlyLiteral with no joint,
    support, calibration or order assumption. -/
theorem costlyLiteral (base : GaugeSpec E) (ha : 0 < a) (C : ℝ) (B : ℕ) :
    ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
      ∃ t, LitMult.Good (L.origin E) (Endpoint.S w) t 0 ∧
        ¬ LitMult.Good (install base) (Endpoint.S w) t C := by
  obtain ⟨w,large,hw⟩ := largeWeight ha B
  have hzero : LitMult.Good (L.origin E) (Endpoint.S w) 0 0 := by
    have bit : ∀ D, Bit (atO ((0 : LitMult E) D)) := fun _ => Or.inl rfl
    exact ⟨(widthS w).allowed,Eventually.of_forall (fun _ => Submodule.zero_mem _),
      ⟨⊥,Eventually.of_forall (fun D => bit_def (bit D))⟩,
      1,Nat.one_pos,Eventually.of_forall (fun D {_} v => bit_size (bit D) _ _ v)⟩
  obtain ⟨m,hm,_,_,_,bad⟩ := costlyAtWeight ha (fun _ => 0) hw
    (Classical.choice (inferInstance : Nonempty (Abs none))) hzero
  exact ⟨w,large,m,hm,bad base C⟩

/-- Both literals can be changed simultaneously, keeping the original
    pencil and every local factorization. The resulting patch fails both
    arithmetic tests separately. -/
theorem costlyPatch {T : Tower} [T.Bridge] (ha : 0 < a) (P : Fin a → T.E.Point KB)
    {w : Fin a → ℤ} (hw : w ≠ 0) (v : Abs none)
    (p : Patch T (L.origin T.E) (canonical T) (Endpoint.S w) (Thick z P) 0) :
    ∃ p' : Patch T (L.origin T.E) (canonical T) (Endpoint.S w) (Thick z P) 0,
      p'.φ = p.φ ∧ ∀ i, (∀ᶠ D in divFilter, atO (p'.τ i D) = atO (p.τ i D) ∧
        ∀ {R : LR KB} (y : Ec.world T.E R), Thick z P D y → p'.τ i D y = p.τ i D y) ∧
        ¬ fixedField (p'.τ i) ∧ (∃ x, grows (Endpoint.S w) v x (p'.τ i)) ∧
        ∀ (base : GaugeSpec T.E) (C : ℝ),
          ¬ LitMult.Good (install base) (Endpoint.S w) (p'.τ i) C := by
  choose m hm same bad high reject using fun i => costlyAtWeight ha P hw v (p.good i)
  refine ⟨⟨p.φ,p.pen,m,hm,?_⟩,rfl,fun i => ⟨same i,bad i,high i,reject i⟩⟩
  filter_upwards [p.split,eventually_all.mpr same] with D split eq
  obtain ⟨V,hV,h⟩ := split
  refine ⟨V,hV,?_⟩
  intro i R y hy
  rw [(eq i).2 y hy]
  exact h i y hy

/-- Apply the change of representatives to the actual W32 construction. -/
theorem rejectFreePatch {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    (ha : 0 < a) (P : Fin a → T.E.Point KB) {w : Fin a → ℤ} (hw : w ≠ 0) :
    ∃ p : Patch T (L.origin T.E) (canonical T) (Endpoint.S w) (Thick z P) 0,
      ∀ i, ¬ fixedField (p.τ i) ∧ ∀ (base : GaugeSpec T.E) (C : ℝ),
        ¬ LitMult.Good (install base) (Endpoint.S w) (p.τ i) C := by
  obtain ⟨p⟩ := Axis.zeroCost (T := T) ha P w
  obtain ⟨p',_,h⟩ := costlyPatch ha P hw
    (Classical.choice (inferInstance : Nonempty (Abs none))) p
  exact ⟨p',fun i => ⟨(h i).2.1, (h i).2.2.2⟩⟩

end Conjectures.Bsd.S3VerbatimGauge

/- EC/Width/Shift and EC/Width/DeckDefs. -/
namespace Conjectures.Bsd.SeedEcTower.AG.Line
open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : Space A} [X.Group] [Y.Group]

variable (L M : Line X) (t : pt A ⟶ X)

/-- Deck factor for L by identification with M. -/
def shiftFactor : X.Fn :=
  (L-M).canon 0 * (Space.translate t).comap ((M-L).canon 0)

/-- Translation (evaluation at x+t) with correction by deck factor. -/
def shift : X.Fn →ₗ[A] X.Fn where
  toFun s := L.shiftFactor M t * (Space.translate t).comap s
  map_add' _ _ := by rw [map_add,mul_add]
  map_smul' _ _ := by rw [map_smul,mul_smul_comm]; rfl

theorem shift_def (s : X.Fn) :
    L.shift M t s = L.shiftFactor M t * (Space.translate t).comap s := rfl

theorem shift_def' (s : X.Fn) :
    L.shift M t s =
      (L-M).canon 0 * (Space.translate t).comap ((M-L).canon 0 * s) := by
  rw [shift_def, shiftFactor, map_mul, mul_assoc]

@[simp] theorem shiftFactor_isUnit : IsUnit (L.shiftFactor M t) :=
  (canon_isUnit ..).mul ((canon_isUnit ..).map _)

@[simp] theorem shiftFactor_isUnit_apply {R} (x : X R) : IsUnit (L.shiftFactor M t x) :=
  (L.shiftFactor_isUnit ..).map (Fn.eval x)

end Conjectures.Bsd.SeedEcTower.AG.Line

namespace Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]

/-- Deck translation on the unary theta power of degree d. Use
with positive n killing t, where n² divides d. Orientation:
the section value at x+t becomes the value at x (up to unit). -/
def thetaDeck (d : ℕ) (t : pt A ⟶ E.X A) :
    (E.X A).Fn →ₗ[A] (E.X A).Fn :=
  let n := addOrderOf t
  (d • E.theta A).shift
    (((d / n ^ 2) • E.theta A).pull (n • 𝟙 _)) t

variable {ι : Type} (I : OptI A) (c : ι → Color)

/-- Deck translation for width W. Use with positive n killing t
such that W = n²•V for V standard. -/
def deck (W : HMat ι) (t : pt A ⟶ E.powX A c) :
    (E.powX A c).Fn →ₗ[A] (E.powX A c).Fn :=
  let n := addOrderOf t
  (E.width I c W).shift
    ((E.width I c (((n : ℝ)^2)⁻¹ • W)).pull (n • 𝟙 _)) t

end Conjectures.Bsd.SeedEcTower.Curve

namespace Conjectures.Bsd.S3VerbatimGauge
open Filter CategoryTheory
open SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15
open MegaC14C15.LitMult (Coord)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

/- LitMult/Wall, with the merged curve and coordinate types. -/
section
variable (E : Curve)

structure Scale where
  N : ℕ
  c : ℝ
  pos : 0 < N
  nonneg : 0 ≤ c
  coprime (p : Nat.Primes) : CurveGood E p → ¬ p.val ∣ N

instance : Inhabited (Scale E) :=
  ⟨1,0,one_pos,le_rfl, fun p _ h => p.prop.ne_one (Nat.eq_one_of_dvd_one h)⟩

structure Proper (s : Scale E) : Prop where
  theta : (E.theta KB).Nice ((s.N : KB) • E.sz KB) s.c
  num (d : Coord) : (d.deg • E.theta KB).Nice ((s.N : KB)^d.deg • d.num E KB) s.c

def normChoice : Scale E := Classical.epsilon (Proper E)
def normScale : ℕ := (normChoice E).N
def wallCost : ℝ := max (normChoice E).c (normChoice SeedEC.Curve.aux).c


lemma normScale_pos : 0 < normScale E := (normChoice E).pos

lemma normScale_good {p} (hp : CurveGood E p) : ¬ p.val ∣ normScale E :=
  (normChoice E).coprime _ hp

lemma wallCost_nonneg : 0 ≤ wallCost E :=
  (normChoice E).nonneg.trans (le_max_left ..)

open scoped Classical in
def denom : Option KB → ℕ
  | none => 1
  | some x => if x = 0 then 1 else (Abs.exists_le_kCost x).choose

@[simp] lemma denom_none : denom none = 1 := rfl
@[simp] lemma denom_zero : denom (some 0) = 1 := ite_eq_left rfl

lemma denom_pos : ∀ a, 0 < denom a
  | none => one_pos
  | some x => by
    rw [denom]
    split
    · exact one_pos
    · exact (Abs.exists_le_kCost x).choose_spec.1

lemma denom_ne (a) : (denom a : KB) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos a).ne'

lemma abs_le_denom (x : KB) {r} (v : Abs r) :
    v.abs x ≤ kCost r (denom (some x)) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [denom, ite_eq_right hx]
  exact (Abs.exists_le_kCost x).choose_spec.2 _ v

/-- A concrete gauge on the shared world. All other fields are also
    taken from the source, independent of the origin pricing rule. -/
def gauge : GaugeSpec E where
  size v L s := fun {_} x => L.size v s (geometric x)
  isOver F s := s.Over F
  deck := E.deck kbI color
  thetaDeck c n t := (colorCurve c E).thetaDeck n t
  normScale c := normScale (colorCurve c E)
  normScale_pos c := normScale_pos (colorCurve c E)
  wallCost := wallCost E
  wallCost_nonneg := wallCost_nonneg E
  denom := denom
  denom_pos := denom_pos

theorem install_gauge : install (gauge E) = gauge E := rfl

theorem gauge_good_iff (W : HMat ℕ) (m : LitMult E) (c : ℝ) :
    LitMult.Good (gauge E) W m c ↔ Good W m c :=
  good_iff (gauge E) W m c

theorem passes {a : ℕ} (ha : 0 < a) (C : ℝ) (B : ℕ) :
    ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
      ∃ t, LitMult.Good (L.origin E) (Endpoint.S w) t 0 ∧
        ¬ LitMult.Good (gauge E) (Endpoint.S w) t C :=
  costlyLiteral (gauge E) ha C B

end

/- The loss factors and literal arithmetic from Kappa and LitMult/Basic. -/
variable (r : RP)

theorem archLoss_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ archLoss r x := by
  cases r <;> simp [hx]

theorem archLoss_mono : Monotone (archLoss r) := by
  intro x y h
  cases r <;> simp [h]

theorem archLoss_mul (x y : ℝ) :
    archLoss r (x*y) = archLoss r x * archLoss r y := by cases r <;> simp

end Conjectures.Bsd.S3VerbatimGauge

namespace Conjectures.Bsd.SeedEcTower.AG.Line
variable {X : Space KB} [X.Group] {r : RP} {v : Abs r}
variable {s t : X.Fn} {L M : Line X} {a b c : ℝ}

namespace LE

lemma mono (hs : L.LE v s a) (h : a ≤ b) : L.LE v s b :=
  fun x => (hs x).trans h

lemma nonneg (hs : L.LE v s a) : 0 ≤ a :=
  (L.size_nonneg ..).trans (hs 0)

lemma zero (h : 0 ≤ a) : L.LE v 0 a := fun x => by simpa

lemma neg (hs : L.LE v s a) : L.LE v (-s) a :=
  fun x => by rw [size_neg]; exact hs x

lemma add (hs : L.LE v s a) (ht : L.LE v t a) : L.LE v (s+t) (archLoss r 2 * a) :=
  fun x => (L.size_add_le ..).trans <|
    mul_le_mul_of_nonneg_left (max_le (hs x) (ht x)) (archLoss_nonneg _ (by norm_num))

lemma sub (hs : L.LE v s a) (ht : L.LE v t a) : L.LE v (s-t) (archLoss r 2 * a) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

lemma one : (0 : Line X).LE v 1 1 := fun _ => by simp

lemma mul (hs : L.LE v s a) (ht : M.LE v t b) :
    (L+M).LE v (s*t) (a*b) :=
  fun x => by rw [size_mul]; exact mul_le_mul (hs x) (ht x) (M.size_nonneg ..) hs.nonneg

end LE
end Conjectures.Bsd.SeedEcTower.AG.Line

namespace Conjectures.Bsd.S3VerbatimGauge
open Filter
open SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

lemma dLine_zero (E : Curve) (D : ℕ) : Ec.dLine E D 0 = 0 := by
  rw [Ec.dLine, Ec.wLine, smul_zero, Curve.width_zero]

lemma eventually_dLine_add (E : Curve) {A B : HMat ℕ} (h : B.Allowed) :
    ∀ᶠ D in divFilter, Ec.dLine E D (A+B) = Ec.dLine E D A + Ec.dLine E D B := by
  filter_upwards [HMat.Graded.eventually_doubled_sq h] with D hd
  rw [Ec.dLine, Ec.wLine, smul_add, E.width_add kbI hd.standard]

variable {E : Curve} {A B : HMat ℕ} {s t : LitMult E} {a b : ℝ}

/-- Field projection, retaining the spelling used in LitMult/Defs. -/
lemma Good.over (hs : Good A s a) : ∃ F : NF, ∀ᶠ D in divFilter, (s D).Over F :=
  hs.isOver

namespace Good

lemma mono (hs : Good A s a) (h : a ≤ b) : Good A s b := by
  refine ⟨hs.allowed, hs.mem, hs.isOver, ?_⟩
  refine hs.bound.imp fun _ hn => ⟨hn.1, hn.2.mono fun _ hd _ v => (hd v).mono ?_⟩
  exact mul_le_mul_of_nonneg_left (archLoss_mono _
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg _)))) (kCost_nonneg ..)

lemma zero (h : A.Allowed) : Good A (0 : LitMult E) a where
  allowed := h
  mem := .of_forall fun _ => Submodule.zero_mem _
  isOver := ⟨⊥, .of_forall fun _ => .zero⟩
  bound := ⟨1, one_pos, .of_forall fun _ _ _ =>
    .zero (mul_nonneg (kCost_nonneg ..) (archLoss_nonneg _ (Real.exp_pos _).le))⟩


lemma neg (hs : Good A s a) : Good A (-s) a where
  allowed := hs.allowed
  mem := hs.mem.mono fun _ h => Submodule.neg_mem _ h
  isOver := hs.isOver.imp fun _ h => h.mono fun _ h => h.neg
  bound := hs.bound.imp fun _ h => ⟨h.1, h.2.mono fun _ h _ v => (h v).neg⟩

lemma one : Good 0 (1 : LitMult E) 0 where
  allowed := .zero
  mem := .of_forall fun _ => by rw [dLine_zero]; exact Line.one_mem
  isOver := ⟨⊥, .of_forall fun _ => .one⟩
  bound := ⟨1, one_pos, .of_forall fun _ _ _ => by
    rw [dLine_zero, zero_mul, Real.exp_zero, archLoss_one, kCost_one, one_mul]
    exact Line.LE.one⟩

lemma mul (hs : Good A s a) (ht : Good B t b) : Good (A+B) (s*t) (a+b) where
  allowed := hs.allowed.add ht.allowed
  mem := by
    filter_upwards [hs.mem, ht.mem, eventually_dLine_add E (A := A) ht.allowed]
      with D hs ht h
    rw [h]; exact Line.mul_mem hs ht
  isOver := by
    obtain ⟨F,hF⟩ := hs.isOver
    obtain ⟨G,hG⟩ := ht.isOver
    exact ⟨F⊔G, (hF.and hG).mono fun _ h => (h.1.mono le_sup_left).mul (h.2.mono le_sup_right)⟩

  bound := by
    obtain ⟨n,hn,h⟩ := hs.bound
    obtain ⟨m,hm,j⟩ := ht.bound
    refine ⟨n*m, mul_pos hn hm, ?_⟩
    filter_upwards [h, j, eventually_dLine_add E (A := A) ht.allowed] with D h j l
    intro r v
    rw [l, kCost_mul, add_mul, Real.exp_add, archLoss_mul, mul_mul_mul_comm]
    exact (h v).mul (j v)

lemma add (hs : Good A s a) (ht : Good A t a) : Good A (s+t) a where
  allowed := hs.allowed
  mem := (hs.mem.and ht.mem).mono fun _ h => Submodule.add_mem _ h.1 h.2
  isOver := by
    obtain ⟨F,hF⟩ := hs.isOver
    obtain ⟨G,hG⟩ := ht.isOver
    exact ⟨F⊔G, (hF.and hG).mono fun _ h => (h.1.mono le_sup_left).add (h.2.mono le_sup_right)⟩
  bound := by
    obtain ⟨n,hn,h⟩ := hs.bound
    obtain ⟨m,hm,j⟩ := ht.bound
    have p := mul_pos hn hm
    refine ⟨2*(n*m), mul_pos (by decide) p, ?_⟩
    filter_upwards [h,j] with D h j
    intro r v
    let f := archLoss r (Real.exp (a * D ^ 2))
    have hf : 0 ≤ f := archLoss_nonneg _ (Real.exp_pos _).le

    have h := (h v).mono <|
      mul_le_mul_of_nonneg_right (kCost_mono _ p (dvd_mul_right ..)) hf
    have j := (j v).mono <|
      mul_le_mul_of_nonneg_right (kCost_mono _ p (dvd_mul_left ..)) hf
    rw [kCost_mul, mul_assoc]
    have h2 : archLoss r 2 ≤ kCost r 2 := by
      simpa using archLoss_le_kCost r (by decide : 0 < 2)
    exact (h.add j).mono (mul_le_mul_of_nonneg_right h2 (mul_nonneg (kCost_nonneg ..) hf))

lemma sub (hs : Good A s a) (ht : Good A t a) : Good A (s-t) a := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

end Good

/-- Of the three W32 arithmetic rules only the one about tower
    representatives needs additional input. -/
theorem rulesOfBase (T : Tower) [T.Bridge]
    (hb : ∀ {A : HMat ℕ} {s : T.A}, A.Allowed → s ∈ T.H A →
      ∃ c, Good A ((canonical T).baseMult A s) c) :
    AdmissibleRules (gauge T.E) (canonical T) where
  base h hs := by
    obtain ⟨c,hc⟩ := hb h hs
    exact ⟨c,(gauge_good_iff T.E _ _ _).mpr hc⟩
  product := by
    rintro A B s t ⟨a,ha⟩ ⟨b,hb'⟩
    exact ⟨a+b,(gauge_good_iff T.E _ _ _).mpr
      (((gauge_good_iff T.E _ _ _).mp ha).mul ((gauge_good_iff T.E _ _ _).mp hb'))⟩
  difference := by
    rintro A s t ⟨a,ha⟩ ⟨b,hb'⟩
    have hs := ((gauge_good_iff T.E _ _ _).mp ha).mono (le_max_left a b)
    have ht := ((gauge_good_iff T.E _ _ _).mp hb').mono (le_max_right a b)
    exact ⟨max a b,(gauge_good_iff T.E _ _ _).mpr (hs.sub ht)⟩

/- Translate the remaining W32 inputs without coupling the choices
   of denominator or field of definition for the two halves. -/
open Conjectures.Bsd.MegaC14C15.Endpoint
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.CenterProof
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.SpineP677
open Conjectures.Bsd.SpineP677.Seeding
open Conjectures.Bsd.SpineP677.P709 (JointAt)
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.RankLowerIndependentRational
open Conjectures.Bsd.LowerDirectFasttrack
open MixStage

section
variable {T : Tower} {W : Coh} {a : ℕ} {Ps : GoodSet}
  {S : Spectrum T W a} {M : Mix T W a}

theorem rules_iff (T : Tower) [T.Bridge] :
    AdmissibleRules (gauge T.E) (canonical T) ↔
      ∀ {A : HMat ℕ} {s : T.A}, A.Allowed → s ∈ T.H A →
        ∃ c, Good A ((canonical T).baseMult A s) c := by
  refine ⟨?_,rulesOfBase T⟩
  intro h A s ha hs
  obtain ⟨c,hc⟩ := h.base ha hs
  exact ⟨c,(gauge_good_iff T.E _ _ _).mp hc⟩

theorem center_iff (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ) :
    CenterBounds T a (gauge T.E) ↔
    (∃ C : ℝ, ∀ i : Bool, Good (center a) (halves T a (gauge T.E) i) C) ∧
      ∀ i, Stable (gauge T.E) a (halves T a (gauge T.E) i) := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := h.cost
    refine ⟨⟨C,fun i => (gauge_good_iff T.E _ _ _).mp ?_⟩,h.stable⟩
    exact ⟨(HMat.Graded.diagId _).nsmul _,
      Eventually.of_forall (fun D => half_mem a D T (gauge T.E) i),
      h.definedOver i,hC i⟩
  · rintro ⟨⟨C,hC⟩,stable⟩
    have h (i : Bool) := (gauge_good_iff T.E _ _ _).mpr (hC i)
    exact ⟨fun i => (h i).isOver,⟨C,fun i => (h i).bound⟩,stable⟩

theorem test_iff (E : Curve) (a : ℕ) :
    TestAdmissible a (gauge E) ↔
      ∀ (i : Fin a) (d : LitMult.Coord) (x : Option KB), LitMult.RationalLabel x →
        ∃ c, Good (d.width (z i) 2) (d.ell E (gauge E) (z i) x 2) c := by
  constructor
  · intro h i d x hx
    obtain ⟨c,hc⟩ := h i d x hx
    exact ⟨c,(gauge_good_iff E _ _ _).mp hc⟩
  · intro h i d x hx
    obtain ⟨c,hc⟩ := h i d x hx
    exact ⟨c,(gauge_good_iff E _ _ _).mpr hc⟩

/-- The C13 extension keeps the chosen mix through the four local
    C15 estimates. The extension is required on the full seed domain. -/
def extendAt [T.Bridge] [Coh.Coords W] (S : Spectrum T W a) (P : GoodSet)
    (hd : HorizontalData W T.E) : Prop :=
  ∀ A : Lane a → Pen T W.C, SeedV A →
    ∃ N : Mix T W a, Core N (gauge T.E) hd (canonical T) ∧
      (∀ l, N.pen ⟨∅,{l}⟩ = A l) ∧ MarkerEnergy N ∧
      (Energy N → Transfer N (gauge T.E)) ∧
      (JointAt P (gauge T.E) hd N → Realizes N S →
        DirectC13C15.estimates S (gauge T.E) N P)

/-- C13/BuildMix/Reference via the pinned full-width seed, energy,
    transfer and copies proof, followed by restoration at this gauge. -/
theorem fromSpectrum [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    (S : Spectrum T W a) (hs : SpectrumLaws S) (cfg : C15.Final T W Ps a)
    (hd : HorizontalData W T.E)
    (hb : ∀ {A : HMat ℕ} {s : T.A}, A.Allowed → s ∈ T.H A →
      ∃ c, Good A ((canonical T).baseMult A s) c)
    (centerData : CenterBounds T a (gauge T.E))
    (test : TestAdmissible a (gauge T.E)) (ext : extendAt S Ps hd) :
    ∃ N : Mix T W a, JointAt Ps (gauge T.E) hd N ∧ Realizes N S ∧
      DirectC13C15.estimates S (gauge T.E) N Ps := by
  obtain ⟨N,joint,real,data⟩ := DirectC13C15.build S hs cfg hd (rulesOfBase T hb) centerData test
    (fun N => JointAt Ps (gauge T.E) hd N → Realizes N S →
      DirectC13C15.estimates S (gauge T.E) N Ps)
    (fun A seed _ _ => ext A seed)
  exact ⟨N,joint,real,data joint real⟩

/-- The five rows and large scale simultaneous return of C15/StageProof
    supply support at the same gauge and on the same mixed system. -/
theorem supportAtRows [T.Bridge] [Coh.Coords W]
    {hd : HorizontalData W T.E}
    (joint : JointAt Ps (gauge T.E) hd M) (hs : SpectrumLaws S) (real : Realizes M S)
    (data : DirectC13C15.estimates S (gauge T.E) M Ps) :
    Endpoint.W32.Supported (gauge T.E) M := by
  let : Laws M := joint.1.toLaws
  let : Energy M := joint.2.1
  obtain ⟨R,_,pos,all⟩ := DirectC13C15.supportsAbove hs real data 0
  exact ⟨R,pos,all⟩

/-- Direct entry for a selected supported system. -/
theorem pointsAtRows [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    {hd : HorizontalData W T.E}
    (joint : JointAt Ps (gauge T.E) hd M) (supp : Endpoint.W32.Supported (gauge T.E) M) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 :=
  DirectC13C15.pointsAtRows joint supp

/-- Once the rows are supported we get the strictly stronger statement
    about all patches at the selected sites, for arbitrarily large weights. -/
theorem pricesAtRows [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    {hd : HorizontalData W T.E}
    (joint : JointAt Ps (gauge T.E) hd M) (hs : SpectrumLaws S) (real : Realizes M S)
    (data : DirectC13C15.estimates S (gauge T.E) M Ps) :
    ∃ r : Sites (gauge T.E) M, ∀ C : ℝ, ∀ B : ℕ,
      ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
        IsEmpty (Patch T (gauge T.E) (canonical T) (Endpoint.S w)
          (Thick z (fun i => Curve.map T.E (algebraMap ℚ KB) (r.P i))) C) :=
  DirectC13C15.Axis.pricesAtRows joint (supportAtRows joint hs real data)

theorem pointsOfSpectrum [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    (S : Spectrum T W a) (hs : SpectrumLaws S) (cfg : C15.Final T W Ps a)
    (hd : HorizontalData W T.E)
    (hb : ∀ {A : HMat ℕ} {s : T.A}, A.Allowed → s ∈ T.H A →
      ∃ c, Good A ((canonical T).baseMult A s) c)
    (centerData : CenterBounds T a (gauge T.E))
    (test : TestAdmissible a (gauge T.E)) (ext : extendAt S Ps hd) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  obtain ⟨N,joint,real,data⟩ := fromSpectrum S hs cfg hd hb centerData test ext
  exact pointsAtRows joint (supportAtRows joint hs real data)

/-- Inputs before mixing, with no freely chosen gauge or multiplication. -/
def inputs (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled) (_ : Coh.RRegular D P)
    (S : Spectrum T D a) (hd : HorizontalData D T.E),
    SpectrumLaws S ∧ C15.Final T D P a ∧
    (∀ {A : HMat ℕ} {s : T.A}, A.Allowed → s ∈ T.H A →
      ∃ c, Good A ((canonical T).baseMult A s) c) ∧
    CenterBounds T a (gauge T.E) ∧ TestAdmissible a (gauge T.E) ∧ extendAt S P hd

theorem realization [T.Laws] [T.Levels] [T.Bridge] (input : inputs T Ps a) :
    DirectC13C15.realization T Ps a := by
  obtain ⟨D,dc,dt,ds,dr,U,h,hs,cfg,hb,ch,test,ext⟩ := input
  obtain ⟨N,joint,real,data⟩ := fromSpectrum U hs cfg h hb ch test ext
  exact ⟨D,dc,dt,ds,dr,U,gauge T.E,h,N,hs,joint,real,data⟩

theorem rankOfOrder
    (produce : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
      0 < a → BridgeLowerMega.HasOrder T.E.a T.E.b a → ∃ P, inputs T P a) :
    RankLowerIndependentRationalProp := by
  apply DirectC13C15.rankOfOrder
  intro T laws levels bridge n hn ord
  obtain ⟨P,h⟩ := produce T n hn ord
  exact ⟨P,realization h⟩

/-- At supported sites the rejection applies to every representative,
    including the witness returned by zeroCost without any changes. -/
theorem zeroCostAtRows [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    {hd : HorizontalData W T.E} (joint : JointAt Ps (gauge T.E) hd M)
    (supp : Endpoint.W32.Supported (gauge T.E) M) :
    ∃ r : Sites (gauge T.E) M, ∀ C : ℝ, ∀ B : ℕ,
      ∃ w : Fin a → ℤ, B ≤ Endpoint.scale w ∧
        let A := Patch T (L.origin T.E) (canonical T) (Endpoint.S w)
          (Thick z (fun i => Curve.map T.E (algebraMap ℚ KB) (r.P i))) 0
        Nonempty A ∧ ∀ p : A, ∃ i, ¬ Good (Endpoint.S w) (p.τ i) C := by
  obtain ⟨r,price⟩ := DirectC13C15.Axis.pricesAtRows joint supp
  refine ⟨r,fun C B => ?_⟩
  obtain ⟨w,large,empty⟩ := price C B
  refine ⟨w,large,DirectC13C15.Axis.zeroCost joint.2.2.2.2.1.pos _ w,?_⟩
  intro p
  by_contra bad
  have h (i) : LitMult.Good (gauge T.E) (Endpoint.S w) (p.τ i) C :=
    (gauge_good_iff T.E _ _ _).mpr (Classical.byContradiction fun no => bad ⟨i,no⟩)
  exact empty.false ⟨p.φ,p.pen,p.τ,h,p.split⟩

/-- A producer already returning supported rows needs no second choice
    of spectrum or mixed system to obtain independence modulo torsion. -/
theorem rankOfRows
    (produce : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
      0 < a → BridgeLowerMega.HasOrder T.E.a T.E.b a →
      ∃ (P : GoodSet) (D : Coh) (_ : Coh.Coords D) (hd : HorizontalData D T.E) (N : Mix T D a),
        JointAt P (gauge T.E) hd N ∧ Endpoint.W32.Supported (gauge T.E) N) :
    RankLowerIndependentRationalProp := by
  apply independentOfSeed
  intro A B h k hk ord
  obtain ⟨T,eq,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A,B,h⟩
  have hT : BridgeLowerMega.HasOrder T.E.a T.E.b k := by rw [eq]; exact ord
  obtain ⟨P,D,dc,hd,N,joint,supp⟩ := produce T k hk hT
  have family := pointsAtRows joint supp
  rw [eq] at family
  exact family

end

end Conjectures.Bsd.S3VerbatimGauge
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Cat/Diagram/Rack, Tensor, C04/Exact/Action.
   Use the full table including edges in the object lift. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct

open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open scoped Classical

section
variable {C : Sheet} {N : Net} [C.Tensor]
theorem homRight {X Y : C.Table N} {f : N.V → C.Arr} (hf : X.IsHom Y f)
    (hx : X.Valid) (hy : Y.Valid) (g : C.Arr) :
    (X.right g.src).IsHom (Y.right g.tgt) (fun i => f i * g) where
  on i := ⟨by rw [Tensor.src_mul, (hf.on i).src]; rfl,
    by rw [Tensor.tgt_mul, (hf.on i).tgt]; rfl⟩
  comm e := by
    rw [Table.arr_right, Table.arr_right, ← Tensor.comp_mul_comp
      ((hx e).tgt.trans (hf.on _).src.symm) rfl, ← Tensor.comp_mul_comp
      ((hf.on _).tgt.trans (hy e).src.symm) rfl, hf.comm, arr_comp_id_right, arr_comp_id_left]

theorem right_right (X : C.Table N) (A B : C.Ob) :
    (X.right A).right B = X.right (A * B) := by
  apply Table.ext
  · funext i
    exact mul_assoc _ _ _
  · funext e
    rw [Table.arr_right, Table.arr_right, Table.arr_right, Tensor.id_mul, mul_assoc]

theorem right_one (X : C.Table N) : X.right 1 = X := by
  apply Table.ext
  · funext i
    exact mul_one _
  · funext e
    rw [Table.arr_right, Tensor.id_one, mul_one]
end

namespace CohExt
variable (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]
open RadcomMegaC07C08.CohExt (rVertexStrict)

namespace RAction
def liftOb (T : W.C.RF) : (R W P).Ob :=
  if h : T.IsRF P then (((rack W P).range T).mpr h).choose else 0

theorem table_liftOb {T : W.C.RF} (h : T.IsRF P) : rf W (liftOb W P T) = T := by
  rw [liftOb, dite_eq_left h]
  exact (((rack W P).range T).mpr h).choose_spec

def raw (f : (R W P).Arr) (i : SlotV) : W.C.Arr := ((rack W P).pt i).arr f

theorem isHom_raw (f : (R W P).Arr) :
    (rf W f.src).IsHom (rf W f.tgt) (raw W P f) where
  on i := ⟨((rack W P).pt i).src_arr f, ((rack W P).pt i).tgt_arr f⟩
  comm e := ((rack W P).edge e).natural' f
    (((rack W P).total _).all _) (((rack W P).total _).all _)

theorem exists_arr {X Y : (R W P).Ob} {f : SlotV → W.C.Arr}
    (h : (rf W X).IsHom (rf W Y) f) :
    ∃ g, Arr.On g X Y ∧ raw W P g = f :=
  ((rack W P).full h).imp fun _ ⟨h₁,h₂⟩ => ⟨h₁, funext h₂⟩

def liftArr (X Y : (R W P).Ob) (f : SlotV → W.C.Arr) : (R W P).Arr :=
  if h : (rf W X).IsHom (rf W Y) f then (exists_arr W P h).choose else X.zero Y

theorem on_liftArr (X Y : (R W P).Ob) (f : SlotV → W.C.Arr) :
    Arr.On (liftArr W P X Y f) X Y := by
  unfold liftArr
  split
  · rename_i h
    exact (exists_arr W P h).choose_spec.left
  · exact ⟨rfl, rfl⟩

theorem arr_liftArr {X Y : (R W P).Ob} {f : SlotV → W.C.Arr}
    (h : (rf W X).IsHom (rf W Y) f) (i : SlotV) :
    (rVertexStrict W P i).arr (liftArr W P X Y f) = f i := by
  rw [liftArr, dite_eq_left h]
  exact congrFun (exists_arr W P h).choose_spec.right i

def ob (X : (R W P).Ob) (Y : (cohN W).Ob) : (R W P).Ob :=
  liftOb W P ((rf W X).right Y.1)

theorem table_ob (X : (R W P).Ob) (Y : (cohN W).Ob) :
    rf W (ob W P X Y) = (rf W X).right Y.1 :=
  table_liftOb W P (RRegular.right (isRF W P X) Y.2)

theorem vertex_ob (i) (X : (R W P).Ob) (Y : (cohN W).Ob) :
    (rVertexStrict W P i).ob (ob W P X Y) = (rVertexStrict W P i).ob X * Y.1 :=
  congrArg (fun T => T.obj i) (table_ob W P X Y)

def arr (f : (R W P).Arr) (g : (cohN W).Arr) : (R W P).Arr :=
  liftArr W P (ob W P f.src g.src) (ob W P f.tgt g.tgt)
    fun i => raw W P f i * Narrow.widenArr g

theorem vertex_arr (i) (f : (R W P).Arr) (g : (cohN W).Arr) :
    (rVertexStrict W P i).arr (arr W P f g) =
      (rVertexStrict W P i).arr f * Narrow.widenArr g := by
  unfold arr
  refine arr_liftArr W P ?_ i
  rw [table_ob, table_ob]
  exact homRight (isHom_raw W P f) (fun e => ((rack W P).edge e).on _)
    (fun e => ((rack W P).edge e).on _) (Narrow.widenArr g)

end RAction

open RAction

def ract : Action (R W P) (cohN W) where
  forget := neutralV W P 1
  total := Target.instTotalNarrowTarget (rVertexStrict W P (.tape 1))
    (P := W.Neutral) (fun X => (isRF W P X).tape.neutral 1)
  pp := Target.instPPNarrowTarget (rVertexStrict W P (.tape 1))
    (P := W.Neutral) (fun X => (isRF W P X).tape.neutral 1)
  reflects := by
    let _ : (rVertexStrict W P (.tape 1)).Reflects := reflects_tape_one W P
    exact Target.instReflectsNarrowTarget (rVertexStrict W P (.tape 1))
      (P := W.Neutral) (fun X => (isRF W P X).tape.neutral 1)
  add := by
    let _ : (rVertexStrict W P (.tape 1)).StrictAdd := (rack W P).add _
    exact Target.instStrictAddNarrowTarget (rVertexStrict W P (.tape 1))
      (P := W.Neutral) (fun X => (isRF W P X).tape.neutral 1)
  sub := by
    let _ : (rVertexStrict W P (.tape 1)).StrictSub := (rack W P).sub _
    exact Target.instStrictSubNarrowTarget (rVertexStrict W P (.tape 1))
      (P := W.Neutral) (fun X => (isRF W P X).tape.neutral 1)
  quot := by
    let _ : (rVertexStrict W P (.tape 1)).StrictQuot := (rack W P).quot _
    exact Target.instStrictQuotNarrowTarget (rVertexStrict W P (.tape 1))
      (P := W.Neutral) (fun X => (isRF W P X).tape.neutral 1)
  ob := ob W P
  arr := arr W P
  src' _ _ := (on_liftArr W P _ _ _).src
  tgt' _ _ := (on_liftArr W P _ _ _).tgt
  forget_ob' X Y := Narrow.widenOb_inj (vertex_ob W P (.tape 1) X Y)
  forget_arr' f g := Narrow.widenArr_inj (vertex_arr W P (.tape 1) f g)
  assoc' X Y Z := by
    apply (rack W P).bij
    change rf W (ob W P (ob W P X Y) Z) = rf W (ob W P X (Y * Z))
    rw [table_ob, table_ob, table_ob, right_right]
    rfl
  unit' X := by
    apply (rack W P).bij
    change rf W (ob W P X 1) = rf W X
    rw [table_ob]
    exact right_one _

theorem ob_vertex_star (i) (X : (R W P).Ob) (Y : (cohN W).Ob) :
    (rVertexStrict W P i).ob ((ract W P).ob X Y) =
      (rVertexStrict W P i).ob X * (cohNIncl W).ob Y :=
  vertex_ob W P i X Y

theorem arr_vertex_star (i) (f : (R W P).Arr) (g : (cohN W).Arr) :
    (rVertexStrict W P i).arr ((ract W P).arr f g) =
      (rVertexStrict W P i).arr f * (cohNIncl W).arr g :=
  vertex_arr W P i f g

end CohExt

variable {T : SeedEcTower.Tower} [T.CoreBridge] {h : SeedEcTower.Color}
  {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
  (v : VMark T h W P) (z : Finset ℕ)

def joint : TowerUnified.Pen T (R W P) :=
  prodAct v.V (RadcomMegaC07C08.CohExt.nmarker W T z) (CohExt.ract W P)

abbrev vertex (i : SlotV) : TowerUnified.Pen T W.C :=
  (joint v z).push (RadcomMegaC07C08.CohExt.rVertexStrict W P i)

abbrev slot (B : Box) (w : ℝ) : TowerUnified.Pen T W.C :=
  vertex v z (.slot B w)

theorem joint_supp : (joint v z).supp = v.y ∪ z := rfl
theorem vertex_supp (i) : (vertex v z i).supp = v.y ∪ z := rfl
theorem slot_supp (B w) : (slot v z B w).supp = v.y ∪ z := rfl

end Conjectures.Bsd.S3V5C07ProdAct
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/ProdDefs, Knit and HomBox.
   The arrow group is the given additive subgroup of the sheet. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 (Sheet KB)
open SeedC03.Sheet
open SeedEcTower (Tower HMat QMat)
open TowerUnified (Pen)
open RadcomMegaC07C08
open scoped Classical

variable {T : Tower} {C : Sheet} {S U : Finset ℕ}
  {D E : Set (HMat ℕ)} {X Y : HMat ℕ → Pen T C}
  {u u' v v' : HMat ℕ} {s t : T.A}

theorem split_unique (hu : u.On S) (hv : v.On U) (hu' : u'.On S) (hv' : v'.On U)
    (hd : Disjoint S U) (e : u + v = u' + v') : u = u' ∧ v = v' := by
  have eq : u = u' := by
    apply HMat.ext
    apply QMat.ext
    intro i j
    by_cases hi : i ∈ S
    · have h : i ∉ U := Finset.disjoint_left.mp hd hi
      have ex := congrArg (fun A : HMat ℕ => A.mat i j) e
      simp only [HMat.mat_add, QMat.add_apply, show v.mat i j = 0 from
        Classical.byContradiction fun hn => h (hv.1 hn), show v'.mat i j = 0 from
        Classical.byContradiction fun hn => h (hv'.1 hn), add_zero] at ex
      exact ex
    · exact (Classical.byContradiction fun hn => hi (hu.1 hn) : u.mat i j = 0).trans
        (Classical.byContradiction fun hn => hi (hu'.1 hn) : u'.mat i j = 0).symm
  exact ⟨eq, add_left_cancel (eq ▸ e : u' + v = u' + v')⟩

structure Match (S U : Finset ℕ) (D E : Set (HMat ℕ)) (X Y : HMat ℕ → Pen T C) : Prop where
  disjoint : Disjoint S U
  supp_left {v : HMat ℕ} : v ∈ E → (X v).supp = S
  supp_right {u : HMat ℕ} : u ∈ D → (Y u).supp = U
  dom_left {v : HMat ℕ} : v ∈ E → (X v).dom = D
  dom_right {u : HMat ℕ} : u ∈ D → (Y u).dom = E
  obj {u v : HMat ℕ} : u ∈ D → v ∈ E → (X v).obj u = (Y u).obj v
  square {u u' v v' : HMat ℕ} {s t : T.A} : u ∈ D → u' ∈ D → v ∈ E → v' ∈ E →
    s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
    Arr.comp ((Y u').map v v' t) ((X v).map u u' s) =
      Arr.comp ((X v').map u u' s) ((Y u).map v v' t)

structure Knits (S U : Finset ℕ) (D E : Set (HMat ℕ)) (X Y : HMat ℕ → Pen T C) : Prop
    extends Match S U D E X Y where
  left {v : HMat ℕ} : v ∈ E → (X v).Act
  right {u : HMat ℕ} : u ∈ D → (Y u).Act
  scalar {u v : HMat ℕ} : u ∈ D → v ∈ E → ∀ a : KB,
    (X v).map u u (algebraMap KB T.A a) = (Y u).map v v (algebraMap KB T.A a)

theorem Match.mem_left (h : Match S U D E X Y) (hu : u ∈ D) (hv : v ∈ E) :
    u ∈ (X v).dom := by rwa [h.dom_left hv]

theorem Match.mem_right (h : Match S U D E X Y) (hu : u ∈ D) (hv : v ∈ E) :
    v ∈ (Y u).dom := by rwa [h.dom_right hu]

theorem run_add {f g : C.Arr} (hp : f.Par g) : (f + g).run = f.run + g.run :=
  AddMonoidHom.ext (Arr.add_apply hp)

theorem pen_par (F : Pen T C) (u v s t) : (F.map u v s).Par (F.map u v t) :=
  (F.map_on u v s).par (F.map_on u v t)

namespace Knits
variable (h : Knits S U D E X Y)
include h

theorem widths_left (hv : v ∈ E) : Pen.Widths S D := by
  rw [← h.supp_left hv, ← h.dom_left hv]
  exact (h.left hv).toWidths

theorem widths_right (hu : u ∈ D) : Pen.Widths U E := by
  rw [← h.supp_right hu, ← h.dom_right hu]
  exact (h.right hu).toWidths

theorem widths : Pen.Widths (S ∪ U) (PenExt.boxDom D E) := by
  constructor
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact (((h.widths_left hv).width hu).mono Finset.subset_union_left).add
    (((h.widths_right hu).width hv).mono Finset.subset_union_right)

variable [T.Laws]

theorem arrow {A B : C.Ob} (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E)
    (ha : A = (X v).obj u) (hb : B = (X v').obj u') :
    ∃ g : T.A →+ C.arrows A B,
      ∀ s ∈ T.H (u'-u), ∀ t ∈ T.H (v'-v),
        (g (s*t)).val = (Arr.comp ((Y u').map v v' t) ((X v).map u u' s)).run := by
  have wu := h.widths_left hv
  have wv := h.widths_right hu
  let f (s t : T.A) : C.arrows A B :=
    ⟨(Arr.comp ((Y u').map v v' t) ((X v).map u u' s)).run, by
      have hh := (Arr.comp ((Y u').map v v' t) ((X v).map u u' s)).good
      rw [Arr.src_comp, Arr.tgt_comp, Pen.src_map, Pen.tgt_map, ← h.obj hu' hv', ← ha, ← hb] at hh
      exact hh⟩
  refine (T.kunneth_lift ((wu.width hu').sub (wu.width hu))
    ((wv.width hv').sub (wv.width hv)) h.disjoint f ?_ ?_ ?_).imp
      (fun _ hg s hs t ht => congrArg Subtype.val (hg s hs t ht))
  · intro s hs s' hs' t _
    apply Subtype.ext
    change (Arr.comp ((Y u').map v v' t) ((X v).map u u' (s+s'))).run = (f s t).val + (f s' t).val
    rw [(h.left hv).map_add (h.mem_left hu hv) (h.mem_left hu' hv) hs hs',
      Arr.comp_add _ (pen_par ..), run_add]
    exact ⟨(pen_par (X v) u u' s s').src, rfl⟩
  · intro s _ t ht t' ht'
    apply Subtype.ext
    change (Arr.comp ((Y u').map v v' (t+t')) ((X v).map u u' s)).run = (f s t).val + (f s t').val
    rw [(h.right hu').map_add (h.mem_right hu' hv) (h.mem_right hu' hv') ht ht',
      Arr.add_comp (pen_par ..) _, run_add]
    exact ⟨rfl, (pen_par (Y u') v v' t t').tgt⟩
  · intro a s hs t ht
    apply Subtype.ext
    dsimp only [f]
    rw [Algebra.smul_def a s, Algebra.smul_def a t, ← (h.left hv).map_comp (h.mem_left hu hv) (h.mem_left hu' hv)
        (h.mem_left hu' hv) hs (T.scalar_at u' a),
      h.scalar hu' hv a, ← Arr.comp_assoc,
      (h.right hu').map_comp (h.mem_right hu' hv) (h.mem_right hu' hv)
        (h.mem_right hu' hv') (T.scalar_at v a) ht, mul_comm]

end Knits
end Conjectures.Bsd.S3V5C07ProdAct
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C07/B/Joint/Theory and Cat/Action/Strict.
   Check both slice actions through all vertex maps of the restriction category. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08.CohExt (rVertexStrict marker nmarker)
open CohExt (ract ob_vertex_star arr_vertex_star)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT mul_add_arr)

variable {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]

theorem action_comp {f g : (R W P).Arr} {h k : (cohN W).Arr}
    (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    Arr.comp ((ract W P).arr f h) ((ract W P).arr g k) =
      (ract W P).arr (Arr.comp f g) (Arr.comp h k) := by
  apply (rack W P).faithful
  · rw [Arr.src_comp, (ract W P).src', (ract W P).src', Arr.src_comp, Arr.src_comp]
  · rw [Arr.tgt_comp, (ract W P).tgt', (ract W P).tgt', Arr.tgt_comp, Arr.tgt_comp]
  intro i
  let L := rVertexStrict W P i
  let M := cohNIncl W
  change L.arr (Arr.comp _ _) = L.arr _
  rw [arr_compT L (by rw [(ract W P).src', (ract W P).tgt', e, e']),
    arr_vertex_star, arr_vertex_star, arr_vertex_star, arr_compT L e, arr_compT M e',
    Tensor.comp_mul_comp (by rw [L.tgt_arr, L.src_arr, e])
      (by rw [M.tgt_arr, M.src_arr, e'])]

theorem action_id (A : (R W P).Ob) (B : (cohN W).Ob) :
    (ract W P).arr A.id B.id = ((ract W P).ob A B).id := by
  apply (rack W P).faithful
  · exact (ract W P).src' ..
  · exact (ract W P).tgt' ..
  intro i
  let L := rVertexStrict W P i
  change L.arr _ = L.arr _
  rw [arr_vertex_star, arr_idT L, arr_idT (cohNIncl W), arr_idT L, ob_vertex_star, Tensor.id_mul]

theorem action_add_left {f g : (R W P).Arr} (hp : f.Par g) (k : (cohN W).Arr) :
    (ract W P).arr (f+g) k = (ract W P).arr f k + (ract W P).arr g k := by
  let a := ract W P
  have p : (a.arr f k).Par (a.arr g k) :=
    ⟨by rw [a.src', a.src', hp.src], by rw [a.tgt', a.tgt', hp.tgt]⟩
  apply (rack W P).faithful
  · rw [Arr.src_add, a.src', a.src', Arr.src_add]
  · rw [Arr.tgt_add, a.tgt', a.tgt', Arr.tgt_add]
  intro i
  let L := rVertexStrict W P i
  change L.arr _ = L.arr _
  rw [arr_addT L p, arr_vertex_star, arr_vertex_star, arr_vertex_star, arr_addT L hp,
    Tensor.addMul (by constructor <;> simp only [L.src_arr,L.tgt_arr,hp.src,hp.tgt])]

theorem action_add_right (f : (R W P).Arr) {h k : (cohN W).Arr} (hp : h.Par k) :
    (ract W P).arr f (h+k) = (ract W P).arr f h + (ract W P).arr f k := by
  let a := ract W P
  have p : (a.arr f h).Par (a.arr f k) :=
    ⟨by rw [a.src', a.src', hp.src], by rw [a.tgt', a.tgt', hp.tgt]⟩
  apply (rack W P).faithful
  · rw [Arr.src_add, a.src', a.src', Arr.src_add]
  · rw [Arr.tgt_add, a.tgt', a.tgt', Arr.tgt_add]
  intro i
  let L := rVertexStrict W P i
  let M := cohNIncl W
  change L.arr _ = L.arr _
  rw [arr_addT L p, arr_vertex_star, arr_vertex_star, arr_vertex_star, arr_addT M hp,
    mul_add_arr _ (by constructor <;> simp only [M.src_arr,M.tgt_arr,hp.src,hp.tgt])]

variable {T : Tower} {F : Pen T (R W P)} {G : Pen T (cohN W)}

theorem leftAct (h : F.Act) (Y : (cohN W).Ob) : (actR F (ract W P) Y).Act where
  width := h.width
  map_one {u} hu := by
    change (ract W P).arr (F.map u u 1) Y.id = _
    rw [h.map_one hu, action_id]
    rfl
  map_add {u v s t} hu hv hs ht := by
    change (ract W P).arr (F.map u v (s+t)) Y.id = _
    rw [h.map_add hu hv hs ht, action_add_left (pen_par ..)]
    rfl
  map_comp {u v w s t} hu hv hw hs ht := by
    change Arr.comp ((ract W P).arr (F.map v w t) Y.id) ((ract W P).arr (F.map u v s) Y.id) = _
    rw [action_comp (by rw [Pen.tgt_map, Pen.src_map]) rfl,
      h.map_comp hu hv hw hs ht, Arr.comp_id (Ob.src_id Y)]
    rfl

theorem rightAct (h : G.Act) (X : (R W P).Ob) : (actL G (ract W P) X).Act where
  width := h.width
  map_one {u} hu := by
    change (ract W P).arr X.id (G.map u u 1) = _
    rw [h.map_one hu, action_id]
    rfl
  map_add {u v s t} hu hv hs ht := by
    change (ract W P).arr X.id (G.map u v (s+t)) = _
    rw [h.map_add hu hv hs ht, action_add_right _ (pen_par ..)]
    rfl
  map_comp {u v w s t} hu hv hw hs ht := by
    change Arr.comp ((ract W P).arr X.id (G.map v w t)) ((ract W P).arr X.id (G.map u v s)) = _
    rw [action_comp rfl (by rw [Pen.tgt_map, Pen.src_map]),
      h.map_comp hu hv hw hs ht, Arr.comp_id (Ob.src_id X)]
    rfl

theorem right_after_left (u u' v v' s t) :
    Arr.comp ((actL G (ract W P) (F.obj u')).map v v' t)
      ((actR F (ract W P) (G.obj v)).map u u' s) =
      (ract W P).arr (F.map u u' s) (G.map v v' t) := by
  simp only [actL, actR]
  rw [action_comp (F.tgt_map ..) (G.src_map ..).symm,
    Arr.id_comp (F.tgt_map ..), Arr.comp_id (G.src_map ..)]

theorem left_after_right (u u' v v' s t) :
    Arr.comp ((actR F (ract W P) (G.obj v')).map u u' s)
      ((actL G (ract W P) (F.obj u)).map v v' t) =
      (ract W P).arr (F.map u u' s) (G.map v v' t) := by
  simp only [actL, actR]
  rw [action_comp (F.src_map ..).symm (G.tgt_map ..),
    Arr.comp_id (F.src_map ..), Arr.id_comp (G.tgt_map ..)]

theorem matching (hd : Disjoint F.supp G.supp) :
    Match F.supp G.supp F.dom G.dom
      (fun v => actR F (ract W P) (G.obj v)) (fun u => actL G (ract W P) (F.obj u)) where
  disjoint := hd
  supp_left _ := rfl
  supp_right _ := rfl
  dom_left _ := rfl
  dom_right _ := rfl
  obj _ _ := rfl
  square _ _ _ _ _ _ := (right_after_left ..).trans (left_after_right ..).symm


theorem tensor_scalar {C : Sheet} [C.Tensor] [C.Linear SeedC03.KB] [C.Compatible SeedC03.KB]
    (X Y : C.Ob) (a : SeedC03.KB) : X.sca a * Y.id = X.id * Y.sca a := by
  let b := Tensor.braid X Y
  have hx : (X.sca a).On X X := (Sheet.Linear.scalar (C := C) a).on X
  have hy : (Y.sca a).On Y Y := (Sheet.Linear.scalar (C := C) a).on Y
  have h2 := (Sheet.Linear.scalar a).natural b
  rw [(Tensor.braid_on X Y).src, (Tensor.braid_on X Y).tgt] at h2
  change b.comp ((X * Y).sca a) = ((Y * X).sca a).comp b at h2
  rw [Compatible.tensor, Compatible.tensor] at h2
  have h3 := Tensor.braid_nat X.id (Y.sca a)
  rw [hy.src, hy.tgt, Ob.src_id, Ob.tgt_id] at h3
  have he : Arr.comp (Tensor.braid X Y) (X.sca a * Y.id) =
      Arr.comp (Tensor.braid X Y) (X.id * Y.sca a) := h2.trans h3.symm
  have e := congrArg (fun f => Arr.comp (Tensor.braid Y X) f) he
  rw [← Arr.comp_assoc, Tensor.braid_braid, ← Arr.comp_assoc, Tensor.braid_braid,
    Arr.id_comp (f := X.sca a * Y.id) (by rw [Tensor.tgt_mul, hx.tgt, Ob.tgt_id]),
    Arr.id_comp (f := X.id * Y.sca a) (by rw [Tensor.tgt_mul, Ob.tgt_id, hy.tgt])] at e
  exact e
end Conjectures.Bsd.S3V5C07ProdAct
end
end
