import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Rotation
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Gauge
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.C07JointV5
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Stitch
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Evaluation

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Mix/{Defs,Core,Action,Lift,Construction,EnergySpec},
   C03/Coh/Integral, C13/BuildMix/Reference, C15/{Align,StageProof}, Hub/Spine.
   Includes arrow cancellation via ClosureC07KernelTheory.SheetOps.
   Uses the p709 calibration and S3MixV5Bridge ports. -/

noncomputable section
namespace Conjectures.Bsd.S3RowGauge

open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat)
open TowerUnified (Pen)
open MegaC14C15
open MegaC14C15.Mix (Frame Lane)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open SpineP677
open SpineP677.P709 (JointAt jointAt MarkerTransfer WallAdmissible transfer_iff_marker)
open S3VerbatimGauge (gauge)
open S3MixV5Bridge
open RankLowerIndependentRational
open LowerDirectFasttrack

variable {T : Tower} {W : Coh} {a : ℕ} {P : GoodSet}
  {b c : Frame a} {A B Q d : HMat ℕ}

section
open Seeding

/-- Extract the original all-width seed. No positive-definiteness
    condition is imposed on an auxiliary width. -/
def lanes (M : Mix T W a) (l : Lane a) : Pen T W.C := M.pen ⟨∅,{l}⟩

theorem laneSeed [W.Strict] [W.C.Linear SeedC03.KB]
    (M : Mix T W a) [Mix.Laws M] [Mix.Linear M] : SeedV (lanes M) where
  supp l := MixAux.supp_aux M rfl
  dom l := MixAux.dom_aux M rfl
  ex l := Mix.Laws.ex (M := M) (MixAux.valid_aux rfl)
  linear l := Mix.Linear.linear (M := M) (MixAux.valid_aux rfl)
  bundle l := fun _ hu => (MixAux.family M (b := ⟨∅,{l}⟩) rfl).bun hu
  colors l := by
    intro u hu
    let f : Frame a := ⟨∅,{l}⟩
    have h := Mix.Laws.colors (M := M)
      (MixAux.ok_of_mem M (b := f) (MixAux.valid_aux rfl) hu)
    rw [Frame.colors,MixAux.axes_aux (b := f) rfl] at h
    exact h

theorem laneCopies {M : Mix T W a} (h : Copies M) : LaneCopies (lanes M) :=
  fun {_ _} e {_} hf => h e hf

/-- Recover all auxiliary ranks and slopes in their original domains. -/
theorem auxEnergy (M : Mix T W a) [Mix.Energy M] : Mix.AuxEnergy M where
  rank {b Q} hb hm := by
    rw [Mix.Energy.rank (M := M) hb,hm]
    exact C13Verbatim.EnergyPort.ExactFrame.emptyDet Q
  semi {b Q} hb hm := by
    have e := Mix.Energy.semi (M := M) hb
    rw [Frame.energy,hm,C13Verbatim.EnergyPort.ExactFrame.emptyElim] at e
    exact e

theorem markerEnergy (M : Mix T W a) [Mix.Energy M] : Mix.MarkerEnergy M where
  rank hb _ := Mix.Energy.rank (M := M) hb
  neutral {b Q} hb he := by
    have energy : b.energy Q = 0 := by
      simp [Frame.energy,Frame.gram,Frame.incidence,he,hmatInner]
    have h := Mix.Energy.semi (M := M) hb
    rw [energy] at h
    exact h

theorem seedsFromRoom [T.Bridge] (h : encoded T P a) :
    ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
      (_ : Coh.RRegular D P) (M : Mix T D a),
      C15.Final T D P a ∧ Mix.Laws M ∧ Mix.Linear M ∧ SeedV (lanes M) ∧
      LaneCopies (lanes M) ∧ Mix.AuxEnergy M ∧ MixV5.Copies (MixV5.pull M) := by
  obtain ⟨D,co,tc,sc,rc,_,_,M,j,copies⟩ := h
  let := j.1.toLaws
  let := j.1.toLinear
  let := j.2.1
  exact ⟨D,co,tc,sc,rc,M,j.2.2.2.2.1,j.1.toLaws,j.1.toLinear,laneSeed M,
    laneCopies j.2.2.2.1,auxEnergy M,copies⟩

end

/-- A positive diagonal recovers the entire marker set when no lane
    occurs. In particular the horizontal choice below is unambiguous. -/
theorem markerSet (hq : b.OK Q) (he : b.slots = ∅) (i : ℕ) :
    i ∈ b.mark ↔ 0 < Q.diagonal i := by
  refine ⟨hq.pd.diagonal_pos, fun h => ?_⟩
  have nz : Q.mat i i ≠ 0 := by
    intro z
    change 0 < (Q.mat i i).re at h
    rw [z] at h
    exact lt_irrefl _ h
  have hi := hq.on.1 nz
  simpa [Frame.axes,Frame.aux,he,Mix.muSupp] using hi

theorem markerUnique (hb : b.OK Q) (eb : b.slots = ∅) (hc : c.OK Q) (ec : c.slots = ∅) :
    b = c := by
  apply C13Verbatim.EnergyPort.Frame.ext _ (eb.trans ec.symm)
  exact Finset.ext fun i => (markerSet hb eb i).trans (markerSet hc ec i).symm

def markerAt (a : ℕ) (A B : HMat ℕ) : Prop :=
  ∃ f : Frame a, f.Fits B (B-A) ∧ f.slots = ∅

section
open scoped Classical
variable [T.Bridge] [Coh.Coords W] {M N : Mix T W a}
  {h : HorizontalData W T.E}

def markerPens (M : Mix T W a) (h : HorizontalData W T.E) : Prop :=
  ∀ {b : Frame a}, b.Valid → b.slots = ∅ → M.pen b = h.marker T (canonical T).baseMult b.mark

def onBase (N : Mix T W a) : Prop :=
  ∀ {b : Frame a} {Q d : HMat ℕ} {x : T.A}, b.Fits Q d → x ∈ T.H d →
    N.mult b Q d ((canonical T).baseMult d x) = W.η.arr ((N.pen b).map (Q-d) Q x)

variable (k : markerPens M h) (N : Mix T W a) (pens : N.pen = M.pen)

def send (h : HorizontalData W T.E) (A B : HMat ℕ) (m : LitMult T.E) : W.G.Arr :=
  if t : markerAt a A B then N.act t.choose A B m else h.act A B m

include k pens in
theorem sendOn (A B : HMat ℕ) (m : LitMult T.E) :
    SeedC03.Sheet.Arr.On (send N h A B m) (W.η.ob (h.horiz A)) (W.η.ob (h.horiz B)) := by
  unfold send
  split
  · rename_i t
    have z := N.act_typed t.choose A B m
    rw [pens,k t.choose_spec.1.ok.valid t.choose_spec.2] at z
    exact z
  exact h.hsend_on ..

/-- Reconstruct a full horizontal package from the new multiplier
    action, before invoking any transfer or support estimates. -/
def horizontal : HorizontalData W T.E :=
  { h with
    hsend := fun A B f => send N h A B (fun D => f D 1)
    hsend_on := fun A B f => sendOn k N pens A B (fun D => f D 1) }

theorem horizontal_act (A B : HMat ℕ) (m : LitMult T.E) :
    (horizontal k N pens).act A B m = send N h A B m := by
  change send N h A B (fun D => LinearMap.mulLeft SeedEcTower.KB (m D) 1) = _
  exact congrArg (send N h A B) (funext fun D => mul_one (m D))

theorem onMarker (hf : b.Fits Q d) (he : b.slots = ∅) (m : LitMult T.E) :
    (horizontal k N pens).act (Q-d) Q m = N.mult b Q d m := by
  have t : markerAt a (Q-d) Q := ⟨b,by rwa [sub_sub_cancel],he⟩
  rw [horizontal_act,send,dite_eq_left t,
    markerUnique t.choose_spec.1.ok t.choose_spec.2 hf.ok he]
  rfl

/-- The new pencil records the correct arrow on out-of-domain inputs too.
    All maps on actual tower sections are preserved, for all frames. -/
def pencilAt (b : Frame a) : Pen T W.C :=
  { N.pen b with
    map := if b.Valid ∧ b.slots = ∅ then
      ((horizontal k N pens).marker T (canonical T).baseMult b.mark).map else (N.pen b).map
    map_on := by
      intro A B x
      split
      · rename_i hb
        rw [pens,k hb.1 hb.2]
        exact ((horizontal k N pens).marker T (canonical T).baseMult b.mark).map_on A B x
      exact (N.pen b).map_on .. }

theorem pure (hb : b.Valid) (he : b.slots = ∅) :
    pencilAt k N pens b = (horizontal k N pens).marker T (canonical T).baseMult b.mark := by
  simp only [pencilAt,ite_eq_left (And.intro hb he),pens,k hb he]
  rfl

theorem onLanes (he : b.slots ≠ ∅) : pencilAt k N pens b = N.pen b := by
  simp only [pencilAt,ite_eq_right (show ¬ (b.Valid ∧ b.slots = ∅) from fun u => he u.2)]

open ClosureC07LocalTheoryAux

omit [T.Bridge] [Coh.Coords W] in
theorem recover {U V : W.C.Ob} {f : W.C.Arr} (hu : W.Bundle U) (hv : W.Bundle V)
    (ty : SeedC03.Sheet.Arr.On f U V) : W.lift U V (W.η.arr f) = f := by
  have i : W.Integral U V (W.η.arr f) := ⟨hu,hv,W.η.arr_on ty,f,ty,rfl⟩
  exact bundle_ext hv (lift_on _ _ _) ty (integral_eta_lift i)

variable (onTower : onBase N)

include onTower in
theorem map_eq (laws : Mix.Laws N) {x : T.A} (hx : x ∈ T.H (B-A)) :
    (pencilAt k N pens b).map A B x = (N.pen b).map A B x := by
  by_cases hb : b.Valid ∧ b.slots = ∅
  · rw [pure k N pens hb.1 hb.2,pens,k hb.1 hb.2]
    change W.lift _ _ ((horizontal k N pens).act A B ((canonical T).baseMult (B-A) x)) =
      W.lift _ _ (h.act A B ((canonical T).baseMult (B-A) x))
    rw [horizontal_act,send]
    split
    · rename_i t
      have fit := t.choose_spec.1
      have e := onTower fit hx
      rw [Mix.mult,sub_sub_cancel] at e
      rw [e]
      have u := fit.sub
      rw [sub_sub_cancel] at u
      have back := recover (laws.bundle u) (laws.bundle fit.ok)
        ((N.pen t.choose).map_on A B x)
      change W.lift ((N.pen t.choose).obj A) ((N.pen t.choose).obj B) _ = _ at back
      rw [pens,k fit.ok.valid t.choose_spec.2] at back
      rw [pens,k fit.ok.valid t.choose_spec.2]
      exact back
    rfl
  simp only [pencilAt,ite_eq_right hb]

variable [T.Laws]

include onTower in
theorem exactPencil (laws : Mix.Laws N) (hb : b.Valid) : PenExt.Ex (pencilAt k N pens b) := by
  have f : PenExt.Ex (N.pen b) := laws.ex hb
  have e {u v} {x : T.A} (hx : x ∈ T.H (v-u)) :=
    map_eq k N pens onTower laws (b := b) hx
  have jump {u D} {s : T.A} (hs : s ∈ T.H D) :
      (pencilAt k N pens b).map u (u+D) s = (N.pen b).map u (u+D) s :=
    e (by rwa [add_sub_cancel_left])
  have col {u D} {s t : T.A} (p : T.Pencil D s t) :
      (pencilAt k N pens b).col u D s t = (N.pen b).col u D s t := by
    rw [Pen.col,Pen.col,jump p.left,jump p.right]
  have row {u D} {s t : T.A} (p : T.Pencil D s t) :
      (pencilAt k N pens b).row u D s t = (N.pen b).row u D s t := by
    rw [Pen.row,Pen.row,jump p.right,jump p.left]
  refine { toDomain := f.toDomain, map_one := ?_, map_add := ?_, map_comp := ?_, lexAt := ?_, epi := ?_ }
  · intro u hu
    rw [e (u := u) (v := u) (x := 1) (by rw [sub_self]; exact T.one_mem)]
    exact f.map_one hu
  · intro u v s t hu hv hs ht
    rw [e (Submodule.add_mem _ hs ht),e hs,e ht]
    exact f.map_add hu hv hs ht
  · intro u v w s t hu hv hw hs ht
    have mem : t*s ∈ T.H (w-u) := by
      simpa only [sub_add_sub_cancel] using T.mul_mem ht hs
    rw [e hs,e ht,e mem]
    exact f.map_comp hu hv hw hs ht
  · intro u D s t hu ho hd p
    have j := f.lexAt hu ho hd p
    constructor
    · rw [col p]
      exact j.mono
    rw [col p,row p]
    exact j.exact
  intro u D s t hu ho hd p
  rw [row p]
  exact f.epi hu ho hd p

def install : Mix T W a where
  pen := pencilAt k N pens
  act := N.act
  act_typed := N.act_typed

include onTower in
theorem core (laws : Mix.Laws N) (lin : Mix.Linear N)
    (act : Mix.Action N (gauge T.E)) :
    Mix.Core (install k N pens) (gauge T.E) (horizontal k N pens) (canonical T) where
  supp hb := laws.supp hb
  dom hb := laws.dom hb
  ex := exactPencil k N pens onTower laws
  bundle hb := laws.bundle hb
  colors hb := laws.colors hb
  unit := laws.unit
  obj_add f hb hc := laws.obj_add f hb hc
  map_mul {b c Q Q' R R' s t} f hb hb' hc hc' hs ht := by
    have st : s*t ∈ T.H (Q'+R'-(Q+R)) := by
      rw [add_sub_add_comm]
      exact T.mul_mem hs ht
    simp only [install,map_eq k N pens onTower laws st,map_eq k N pens onTower laws hs,
      map_eq k N pens onTower laws ht]
    exact laws.map_mul f hb hb' hc hc' hs ht
  linear {b} hb := by
    constructor
    intro u hu x
    have hx : algebraMap SeedEcTower.KB T.A x ∈ T.H (u-u) := by
      rw [sub_self]; exact T.scalar_mem _
    simp only [install,map_eq k N pens onTower laws hx]
    exact (lin.linear hb).map_sca hu x
  integral := act.integral
  mult_congr := act.mult_congr
  mult_one := act.mult_one
  mult_zero := act.mult_zero
  mult_mul := act.mult_mul
  mult_add := act.mult_add
  mult_tensor := act.mult_tensor
  mult_natural {b Q R d m s} f j v hs := by
    have hs' : s ∈ T.H (R-d-(Q-d)) := by rwa [sub_sub_sub_cancel_right]
    simp only [install,map_eq k N pens onTower laws hs,map_eq k N pens onTower laws hs']
    exact act.mult_natural f j v hs
  pen_marker := pure k N pens
  mult_marker f e _ := (onMarker k N pens f e _).symm
  mult_baseMult {b Q d x} f hx := by
    have hx' : x ∈ T.H (Q-(Q-d)) := by rwa [sub_sub_cancel]
    change N.mult b Q d _ = W.η.arr ((pencilAt k N pens b).map _ _ _)
    rw [map_eq k N pens onTower laws hx',onTower f hx]

omit [T.Laws] in
theorem installedCopies (cp : Copies N) : Copies (install k N pens) := by
  intro l m eq f hf
  have e (i : Lane a) : (install k N pens).pen ⟨∅,{i}⟩ = N.pen ⟨∅,{i}⟩ :=
    onLanes k N pens (Finset.singleton_ne_empty _)
  rw [e,e]
  exact cp eq hf

omit [T.Laws] in
theorem installedMarker (tr : MarkerTransfer N (gauge T.E)) :
    MarkerTransfer (install k N pens) (gauge T.E) := by
  intro b Q hq he
  have s := tr hq he
  exact ⟨s.im_le,s.wall_mono,s.im_le_at,s.wall_red_mono⟩

end

section
variable [T.Bridge] [Coh.Coords W] {M : Mix T W a}
  {h : HorizontalData W T.E}

/-- Route the joint witness through the direct branch. The previous action has no price obligations. -/
theorem atRows [T.Laws] [W.TorComplete] [W.Scaled] [Coh.RRegular W P]
    (j : JointAt P (gauge T.E) h M) (s : Endpoint.W32.Supported (gauge T.E) M) :
    aligned T P a ∧ chosen T P a := by
  have copies := MixV5.pull_copies M j.2.2.2.1
  exact ⟨⟨W,inferInstance,inferInstance,inferInstance,inferInstance,gauge T.E,h,M,j,copies,
      Or.inl ⟨Or.inl (agreement_self T.E),(onEncodedRows M).mp s⟩⟩,
    ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,gauge T.E,h,M,j,copies,(labelled_iff j).mpr s⟩⟩

end

section
open Filter
open SeedEcTower (KB)
open SeedC03.HeckeWeil.AR (len)
open MegaC14C15.Sheet (Back obPerp obOrth arrBack)
open MegaC14C15.LitMult (Coord RationalLabel)
open MegaC14C15.Endpoint (z)

/-- A cheap nonzero quotient, stated entirely in the primal category. -/
def quotientAt (W : Coh) (X : W.C.Ob) (r : ℝ) (V : W.G.Cut) : Prop :=
  W.Bundle X ∧ V < (W.η.ob X).full ∧ W.Reg X V ∧
    W.d X - W.deg X V ≤ r * (W.r X - len V)

variable {X : W.C.Ob} {V : W.G.Cut} {U : (Back W.G).Cut} {r : ℝ}

theorem quotientAt.dual (q : quotientAt W X r V) :
    let U := obPerp (W.η.ob X) V
    Coh.Regular W X U ∧ U ≠ ⊥ ∧ Coh.cost W X U ≤ r * len U := by
  have L := WavebC14BackRules.mirror_laws W.G
  have a := L.toLaws.orth_perp_eq q.2.1.le
  have w := L.len_perp q.2.1.le
  refine ⟨⟨⟨q.1,L.perp_le ..⟩,?_⟩,?_,?_⟩
  · simpa only [obOrth,obPerp,a] using q.2.2.1
  · intro e
    exact q.2.1.ne (a.symm.trans ((congrArg _ e).trans (L.toLaws.orth_bot _)))
  · change W.d X - W.deg X (obOrth _ (obPerp _ V)) ≤ r * len (obPerp _ V)
    rw [show obOrth (W.η.ob X) (obPerp (W.η.ob X) V) = V from a,
      show len (obPerp (W.η.ob X) V) = W.r X - len V from w]
    exact q.2.2.2

theorem primalOfDual (h : Coh.Regular W X U) (ne : U ≠ ⊥)
    (cheap : Coh.cost W X U ≤ r * len U) :
    quotientAt W X r (obOrth (W.η.ob X) U) := by
  have L := WavebC14BackRules.mirror_laws W.G
  have e := L.toLaws.perp_orth_eq h.le
  refine ⟨h.bundle,lt_of_le_of_ne (L.orth_le ..) ?_,h.reg,?_⟩
  · intro eq
    apply ne
    exact e.symm.trans ((congrArg _ eq).trans (L.toLaws.perp_full _))
  · rw [MixStage.Support.orth_length h,sub_sub_cancel]
    exact cheap

/-- The support condition is a two-image containment test in one
    proper primal cut. This needs no choice of a dual basis. -/
theorem imageCriterion {ι : Type} (f : ι → W.G.Arr)
    (tgt : ∀ i, (f i).tgt = W.η.ob X) :
    (∃ U : (Back W.G).Cut, Coh.Regular W X U ∧ U ≠ ⊥ ∧
      Coh.cost W X U ≤ r * len U ∧ ∀ i, U ≤ (arrBack (f i)).ker) ↔
    (∃ V : W.G.Cut, quotientAt W X r V ∧ ∀ i, (f i).im ≤ V) := by
  have L := WavebC14BackRules.mirror_laws W.G
  constructor
  · rintro ⟨U,reg,ne,cheap,ann⟩
    refine ⟨_,primalOfDual reg ne cheap,fun i => ?_⟩
    have le := L.orth_anti (W.η.ob X) (ann i)
    rw [← tgt i] at le ⊢
    exact (L.toLaws.orth_ker (f i)).symm.trans_le le
  rintro ⟨V,q,inc⟩
  obtain ⟨reg,ne,cheap⟩ := q.dual
  refine ⟨_,reg,ne,cheap,fun i => ?_⟩
  rw [← tgt i]
  exact (L.perp_anti _ (inc i)).trans_eq (L.toLaws.perp_im (f i))

abbrev rowWidth (i : Fin a) (c : ℚ) (m : ℕ) := (m : ℚ) • (post 0 i).ray c

abbrev coordMap (M : Mix T W a) (i : Fin a) (c : ℚ) (m : ℕ) (d : Coord)
    (x : Option KB) :=
  M.mult (post 0 i).fr (rowWidth i c m) (d.width (z i) 2)
    (d.ell T.E (gauge T.E) (z i) x 2)

def primalRow (M : Mix T W a) (i : Fin a) (R : ℝ) (c : ℚ) : Prop :=
  ∃ x : Coord → Option KB, (∀ d, RationalLabel (x d)) ∧
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ 2*n ∧
      ∃ V : W.G.Cut, quotientAt W (M.obj (post 0 i).fr (rowWidth i c m)) (R*m) V ∧
        ∀ d, (coordMap M i c m d (x d)).im ≤ V

theorem primalRow_iff (M : Mix T W a) (i : Fin a) (R : ℝ) (c : ℚ) :
    primalRow M i R c ↔ M.SupportedAt (gauge T.E) (post 0 i) R c := by
  unfold primalRow Mix.SupportedAt
  refine exists_congr fun x => and_congr_right fun _ => ?_
  refine Eq.to_iff (congrArg (fun p : ℕ → Prop => ∀ᶠ n in atTop, p n)
    (funext fun n => propext (exists_congr fun m =>
      and_congr_right fun _ => and_congr_right fun _ => ?_)))
  simp only [Mix.test,Mix.short,marker]
  exact (imageCriterion (X := M.obj (post 0 i).fr (rowWidth i c m)) (r := R*m)
    (fun d => coordMap M i c m d (x d)) (fun _ => (M.act_typed ..).tgt)).symm

def primalRows (M : Mix T W a) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ,
    200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧ primalRow M i R c

theorem primalRows_iff (M : Mix T W a) :
    primalRows M ↔ Endpoint.W32.Supported (gauge T.E) M := by
  simp only [primalRows,Endpoint.W32.Supported,primalRow_iff]

open SeedEcTower (QMat QRow)
open C13Verbatim.EnergyPort.ExactFrame

/-- A single marked row is a pivot for the whole rank-one width. -/
theorem eliminate {s : Finset ℕ} (A : HMat ℕ) (pd : A.PosDefOn s)
    (Z : QMat s ℕ)
    (factor : A.mat * (QMat.select (Subtype.val : s → ℕ)).adj * Z = A.mat) :
    hmatElimOn A s = 0 := by
  let P := QMat.select (Subtype.val : s → ℕ)
  let J := (hmatInv (A.restr s)).mat
  have inv : J * (P * A.mat * P.adj) = 1 :=
    Ring.inverse_mul_cancel _ (pdUnit (markedPD pd (Finset.Subset.refl _)))
  have step : J * (P * A.mat) = Z := by
    calc
      _ = J * (P * (A.mat * P.adj * Z)) := by rw [show A.mat * P.adj * Z = _ from factor]
      _ = J * (P * A.mat * P.adj) * Z := by simp only [QMat.mul_assoc]
      _ = _ := by rw [inv,QMat.one_mul]
  apply HMat.ext
  simp only [hmatElimOn,hmatSchur,HMat.mat_sub,HMat.mat_pull,QMat.adj_mul,A.adj_mat,
    HMat.mat_zero]
  change A.mat - A.mat * P.adj * J * (P * A.mat) = 0
  rw [QMat.mul_assoc _ J,step,factor,sub_self]

theorem rowBlock (p : Mix.Post a) (hv : p.fr.Valid) (q : ℚ) (t : ℝ)
    (pd : (t • p.ray q).PosDefOn p.fr.mark) :
    hmatElimOn (t • p.ray q) p.fr.mark = 0 ∧
    hmatDet ((t • p.ray q).restr p.fr.mark) = |t| := by
  classical
  let s : Finset ℕ := {p.z}
  let P := QMat.select (Subtype.val : s → ℕ)
  let u : QRow ℕ := QMat.unitRow p.z - q • QMat.unitRow p.u
  let v := u * P.adj
  have hzu : p.z ≠ p.u := by
    have hu : p.u ∈ p.fr.aux :=
      Finset.mem_biUnion.mpr ⟨p.lane,Finset.mem_singleton_self _,
        Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
    exact fun e => Finset.disjoint_left.mp hv.disj (Finset.mem_singleton_self p.z) (e ▸ hu)
  have e (j : s) : v () j = 1 := by
    have ej : j.val = p.z := Finset.mem_singleton.mp j.2
    rw [show v = u * P.adj from rfl,show P = QMat.select (Subtype.val : s → ℕ) from rfl,
      QMat.mul_adj_select_apply]
    simp [u,ej,QMat.unitRow,QMat.single_apply,QMat.rat_smul_apply,hzu]
  have one : v * v.adj = 1 := by
    apply QMat.ext
    intro i j
    cases i
    cases j
    simp [QMat.one_apply,QMat.mul_apply_fintype,QMat.adj_apply,e,s]
  have one' : v.adj * v = 1 := by
    apply QMat.ext
    intro i j
    have eij : i = j := Subtype.ext ((Finset.mem_singleton.mp i.2).trans
      (Finset.mem_singleton.mp j.2).symm)
    subst j
    simp [QMat.one_apply,QMat.mul_apply_fintype,QMat.adj_apply,e]
  have mat : (t • p.ray q).mat = t • (u.adj * u) := by
    rw [HMat.mat_smul,Mix.Post.ray,HMat.mat_sq]
  constructor
  · refine eliminate (s := s) _ pd (v.adj * u) ?_
    change (t • p.ray q).mat * P.adj * (v.adj * u) = _
    rw [mat,QMat.smul_mul,QMat.smul_mul,QMat.mul_assoc u.adj]
    change t • (u.adj * v * (v.adj * u)) = _
    rw [← QMat.mul_assoc, QMat.mul_assoc u.adj v v.adj, one, QMat.mul_one]
  · have block : (t • p.ray q).restr s = t • (1 : HMat s) := by
      apply HMat.ext
      change P * (t • p.ray q).mat * P.adj = _
      rw [mat,QMat.mul_smul,QMat.smul_mul,HMat.mat_smul]
      have vv : P * (u.adj * u) * P.adj = v.adj * v := by
        simp only [v,QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc]
      rw [vv,one']
      rfl
    change ((t • p.ray q).restr s).det = _
    rw [block,HMat.det_smul,HMat.det_one]
    simp [s,Nat.card_eq_fintype_card]

abbrev host (M : Mix T W a) (i : Fin a) (c : ℚ) (m : ℕ) :=
  M.obj (post 0 i).fr (rowWidth i c m)

theorem hostData (M : Mix T W a) [Mix.Energy M] (i : Fin a) (c : ℚ)
    {m : ℕ} (hm : 10 < m) :
    W.r (host M i c m) = m ∧ W.d (host M i c m) = 0 := by
  have f := (TicketProof.axisFits i c m hm .X).ok
  have b := Mix.Energy.rank (M := M) f
  have d := (Mix.Energy.semi (M := M) f).eq
  have block : hmatElimOn (rowWidth i c m) (post 0 i).fr.mark = 0 ∧
      hmatDet ((rowWidth i c m).restr (post 0 i).fr.mark) = (m : ℝ) := by
    have pd := f.pd
    rw [← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_natCast] at pd
    simpa only [rowWidth,← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_natCast,
      abs_of_nonneg (show 0 ≤ (m : ℝ) from Nat.cast_nonneg m)] using rowBlock _ f.valid c m pd
  refine ⟨b.trans block.2,?_⟩
  have energy : (post 0 i).fr.energy (rowWidth i c m) = 0 := by
    rw [Frame.energy,block.1]
    simp [hmatInner]
  exact d.trans (by change (post 0 i).fr.energy (rowWidth i c m) * _ = _; rw [energy,zero_mul])

/-- On a genuine ray the rank and degree terms in a primal certificate
    are exactly m and zero. The strict inclusion cannot be dropped. -/
theorem rowQuotient [W.Strict] (M : Mix T W a) [Mix.Laws M] [Mix.Energy M]
    (i : Fin a) (c : ℚ) {m : ℕ} (hm : 10 < m) (R : ℝ) (V : W.G.Cut) :
    quotientAt W (host M i c m) (R*m) V ↔
      V < (W.η.ob (host M i c m)).full ∧ W.Reg (host M i c m) V ∧
        -W.deg (host M i c m) V ≤ R * m * (m - len V) := by
  obtain ⟨rank,deg⟩ := hostData M i c hm
  have bun : W.Bundle (host M i c m) :=
    Mix.Laws.bundle (M := M) (TicketProof.axisFits i c m hm .X).ok
  simp only [quotientAt,bun,true_and,rank,deg,zero_sub]

def imageRows (M : Mix T W a) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ,
    200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧
    ∃ x : Coord → Option KB, (∀ d, RationalLabel (x d)) ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ 2*n ∧
        ∃ V : W.G.Cut, V < (W.η.ob (host M i c m)).full ∧ W.Reg (host M i c m) V ∧
          -W.deg (host M i c m) V ≤ R * m * (m - len V) ∧
          ∀ d, (coordMap M i c m d (x d)).im ≤ V

theorem imageRows_iff [W.Strict] (M : Mix T W a) [Mix.Laws M] [Mix.Energy M] :
    imageRows M ↔ Endpoint.W32.Supported (gauge T.E) M := by
  rw [← primalRows_iff]
  constructor
  · rintro ⟨R,pos,rows⟩
    refine ⟨R,pos,fun i => ?_⟩
    obtain ⟨c,big,x,rat,ev⟩ := rows i
    refine ⟨c,big,x,rat,?_⟩
    filter_upwards [ev,eventually_gt_atTop 10] with n existsV hn
    obtain ⟨m,lo,hi,V,lt,reg,deg,im⟩ := existsV
    exact ⟨m,lo,hi,V,(rowQuotient M i c (hn.trans_le lo) R V).mpr ⟨lt,reg,deg⟩,im⟩
  rintro ⟨R,pos,rows⟩
  refine ⟨R,pos,fun i => ?_⟩
  obtain ⟨c,big,x,rat,ev⟩ := rows i
  refine ⟨c,big,x,rat,?_⟩
  filter_upwards [ev,eventually_gt_atTop 10] with n existsV hn
  obtain ⟨m,lo,hi,V,pr,im⟩ := existsV
  obtain ⟨lt,reg,deg⟩ := (rowQuotient M i c (hn.trans_le lo) R V).mp pr
  exact ⟨m,lo,hi,V,lt,reg,deg,im⟩

end

section
open Filter
open SeedEcTower (divFilter)
open scoped Classical
variable [T.Bridge]

/-- Choose once per class, for the entire family of frames and widths. -/
def representative {E : SeedEcTower.Curve} (m : LitMult E) : LitMult E :=
  Classical.epsilon (fun n => m =ᶠ[divFilter] n)

theorem representative_eq {E : SeedEcTower.Curve} (m : LitMult E) :
    m =ᶠ[divFilter] representative m :=
  Classical.epsilon_spec (show ∃ n, m =ᶠ[divFilter] n from ⟨m,EventuallyEq.rfl⟩)

theorem representative_congr {E : SeedEcTower.Curve} {m n : LitMult E}
    (e : m =ᶠ[divFilter] n) : representative m = representative n := by
  have eq : (fun t => m =ᶠ[divFilter] t) = (fun t => n =ᶠ[divFilter] t) :=
    funext fun _ => propext ⟨e.symm.trans,e.trans⟩
  unfold representative
  rw [eq]

/-- The proposal is consulted only on classes with no tower representative. -/
abbrev Proposal (M : Mix T W a) :=
  ∀ (b : Frame a) (A B : HMat ℕ), LitMult T.E →
    {f : W.G.Arr // SeedC03.Sheet.Arr.On f (W.η.ob (M.obj b A)) (W.η.ob (M.obj b B))}

def stationary (T : Tower) [T.Bridge] (d : HMat ℕ) (m : LitMult T.E) : Prop :=
  ∃ x : T.A, x ∈ T.H d ∧ (canonical T).baseMult d x =ᶠ[divFilter] m

variable (M : Mix T W a) (F : Proposal M)

def extendArrow (b : Frame a) (A B : HMat ℕ) (m : LitMult T.E) : W.G.Arr :=
  if e : stationary T (B-A) m then W.η.arr ((M.pen b).map A B e.choose)
  else (F b A B m).val

def extend : Mix T W a where
  pen := M.pen
  act b A B m := extendArrow M F b A B (representative m)
  act_typed b A B m := by
    unfold extendArrow
    split
    · rename_i t
      exact W.η.arr_on ((M.pen b).map_on A B t.choose)
    exact (F b A B _).property

theorem extend_congr {m n : LitMult T.E} (eq : m =ᶠ[divFilter] n) :
    (extend M F).mult b Q d m = (extend M F).mult b Q d n := by
  simp only [Mix.mult,extend,representative_congr eq]

variable {M} [Coh.Coords W] {h : HorizontalData W T.E}

open SeedC03.Sheet (Arr)

/-- Residual checks after extension. Zero arrows are integral at any price.
    Genuine sections are integral at every nonnegative cost. The
    horizontal naturality squares already follow by composition. -/
def checks (N : Mix T W a) : Prop :=
  (∀ {b Q d m c}, Frame.Fits b Q d → LitMult.Good (gauge T.E) d m c →
    ¬ (m =ᶠ[divFilter] 0) → (stationary T d m → c < 0) →
    W.Integral (N.obj b (Q - d)) ((W.place none).shift c (N.obj b Q)) (N.mult b Q d m)) ∧
  (∀ {b Q d e m n}, Frame.Fits b Q d → b.Fits (Q - d) e →
    LitMult.Adm (gauge T.E) d m → LitMult.Adm (gauge T.E) e n →
    ¬ (stationary T d m ∧ stationary T e n) →
    N.mult b Q (d + e) (m * n) = Arr.comp (N.mult b Q d m) (N.mult b (Q - d) e n)) ∧
  (∀ {b Q d m n}, Frame.Fits b Q d → LitMult.Adm (gauge T.E) d m →
    LitMult.Adm (gauge T.E) d n →
    ¬ (stationary T d m ∧ stationary T d n) →
    N.mult b Q d (m + n) = N.mult b Q d m + N.mult b Q d n) ∧
  (∀ {b Q R d m s}, Frame.Fits b Q d → b.Fits R d → LitMult.Adm (gauge T.E) d m →
    s ∈ T.H (R - Q) → ¬ stationary T d m → ¬ (R-Q).On b.mark →
    Arr.comp (W.η.arr ((N.pen b).map Q R s)) (N.mult b Q d m) =
      Arr.comp (N.mult b R d m) (W.η.arr ((N.pen b).map (Q-d) (R-d) s))) ∧
  (∀ {b c Q R d e m n}, Frame.Apart b c → b.Fits Q d → c.Fits R e →
    LitMult.Adm (gauge T.E) d m → LitMult.Adm (gauge T.E) e n →
    ¬ (stationary T d m ∧ stationary T e n) →
    N.mult (b ⊔ c) (Q + R) (d + e) (m * n) = N.mult b Q d m * N.mult c R e n)

variable [T.Laws] [T.Levels]

def prices (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  baseGood T ∧ CenterBounds T a (gauge T.E) ∧ TestAdmissible a (gauge T.E) ∧
    WallAdmissible (gauge T.E) a

omit [Coh.Coords W] [T.Laws] in
theorem sections_inj {u v : T.A} (hu : u ∈ T.H d) (hv : v ∈ T.H d)
    (e : (canonical T).baseMult d u =ᶠ[divFilter] (canonical T).baseMult d v) :
    u = v := by
  obtain ⟨D,⟨h,k⟩,eq⟩ := (((T.eventually_level hu).and (T.eventually_level hv)).and e).exists
  exact T.levelSection_inj h k eq

omit [Coh.Coords W] [T.Laws] in
theorem genuine {x : T.A} (hx : x ∈ T.H d) :
    (extend M F).mult b Q d ((canonical T).baseMult d x) =
      W.η.arr ((M.pen b).map (Q-d) Q x) := by
  let m := (canonical T).baseMult d x
  have t : stationary T (Q-(Q-d)) (representative m) := by
    rw [sub_sub_cancel]
    exact ⟨x,hx,representative_eq m⟩
  have descend {u : HMat ℕ} {y : T.A} (hu : u = d)
      (p : y ∈ T.H u ∧ (canonical T).baseMult u y =ᶠ[divFilter] representative m) :
      y ∈ T.H d ∧ (canonical T).baseMult d y =ᶠ[divFilter] representative m := hu ▸ p
  have e := descend (sub_sub_cancel Q d) t.choose_spec
  have eq : t.choose = x := sections_inj e.1 hx (e.2.trans (representative_eq m).symm)
  change extendArrow M F b (Q-d) Q (representative m) = _
  rw [extendArrow,dite_eq_left t,eq]

open ClosureC07LocalTheoryAux
open SeedC03.Sheet (Ob)

omit [Coh.Coords W] [T.Laws] [T.Levels] [T.Bridge] in
theorem zeroArrow {C : SeedC03.Sheet} {u v : C.Ob} {f : C.Arr}
    (ty : Arr.On f u v) (eq : f + f = f) : f = u.zero v := by
  refine Arr.ext ty.1 ty.2 fun x => ?_
  have e := congrArg (fun z : C.Arr => z.run x) eq
  rw [Arr.add_apply (f := f) (g := f) ⟨rfl,rfl⟩ x] at e
  have sub := congrArg (fun z => z - f.run x) e
  rw [add_sub_cancel_left,sub_self] at sub
  rw [Ob.zero_apply,sub]

omit [T.Laws] in
theorem genuine_zero (laws : Mix.Laws M) (hf : b.Fits Q d) :
    (extend M F).mult b Q d 0 =
      (W.η.ob (M.obj b (Q-d))).zero (W.η.ob (M.obj b Q)) := by
  have z : (canonical T).baseMult d 0 = 0 :=
    funext fun D => map_zero (T.levelSection D d)
  have h := genuine F (Q := Q) (b := b) (Submodule.zero_mem (T.H d))
  rw [z] at h
  have e := laws.ex hf.ok.valid
  have x := e.map_add (Seeding.MixAux.mem_of_ok M hf.sub) (Seeding.MixAux.mem_of_ok M hf.ok)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [zero_add] at x
  rw [h,zeroArrow ((M.pen b).map_on (Q-d) Q 0) x.symm,arr_zeroT W.η]

theorem genuine_one (laws : Mix.Laws M) (hq : b.OK Q) :
    (extend M F).mult b Q 0 1 = (W.η.ob (M.obj b Q)).id := by
  have u : 1 =ᶠ[divFilter] (canonical T).baseMult 0 1 :=
    divFilter.eventually_pos.mono fun _ hD => (T.levelSection_one hD).symm
  rw [extend_congr M F u,genuine F T.one_mem,sub_zero,
    (laws.ex hq.valid).map_one (Seeding.MixAux.mem_of_ok M hq),arr_idT W.η]

open Seeding.MixAux (mem_of_ok)

omit [Coh.Coords W] [T.Laws] in
theorem atSection {m : LitMult T.E} {x : T.A} (hx : x ∈ T.H d)
    (eq : (canonical T).baseMult d x =ᶠ[divFilter] m) :
    (extend M F).mult b Q d m = W.η.arr ((M.pen b).map (Q-d) Q x) :=
  (extend_congr M F eq.symm).trans (genuine F hx)

omit [Coh.Coords W] [T.Laws] in
theorem product {e : HMat ℕ} {m n : LitMult T.E} {x y : T.A}
    (hx : x ∈ T.H d) (hy : y ∈ T.H e)
    (ex : (canonical T).baseMult d x =ᶠ[divFilter] m)
    (ey : (canonical T).baseMult e y =ᶠ[divFilter] n) :
    (canonical T).baseMult (d+e) (x*y) =ᶠ[divFilter] m*n := by
  filter_upwards [T.eventually_level hx,T.eventually_level hy,ex,ey] with D u v p q
  exact (T.levelSection_mul u v).trans (congrArg₂ (· * ·) p q)

omit [T.Laws] [T.Levels] [T.Bridge] in
theorem integralOfNonneg {U V : W.C.Ob} {f : W.C.Arr}
    (hu : W.Bundle U) (hv : W.Bundle V) (ty : Arr.On f U V) {t : ℝ} (ht : 0 ≤ t) :
    W.Integral U ((W.place none).shift t V) (W.η.arr f) := by
  let w := W.place none
  have low : W.Below 1 (w.line t) := by rw [← w.zero]; exact w.mono ht
  let q := W.incl 1 (w.line t) * f
  have typed : Arr.On q U (w.shift t V) := by
    unfold q SeedC03.Coh.Place.shift
    constructor
    · rw [src_mul,(incl_on _ _).src,ty.src,one_mul]
    rw [tgt_mul,(incl_on _ _).tgt,ty.tgt]
  have eq : W.η.arr q = W.η.arr f := by
    rw [show q = W.incl 1 (w.line t) * f from rfl,arr_mulT W.η,below_eta_incl low,
      ob_oneT W.η,id_one,one_mul]
  exact ⟨hu,W.over.mul (line_bundle w _) hv,eq ▸ W.η.arr_on typed,q,typed,eq⟩

omit [T.Laws] [T.Levels] [T.Bridge] in
theorem integralZero {U V : W.C.Ob} (hu : W.Bundle U) (hv : W.Bundle V) (t : ℝ) :
    W.Integral U ((W.place none).shift t V) ((W.η.ob U).zero (W.η.ob V)) := by
  let B := (W.place none).shift t V
  have typed : Arr.On (U.zero B) U B := ⟨rfl,rfl⟩
  have eq : W.η.arr (U.zero B) = (W.η.ob U).zero (W.η.ob V) := by
    unfold B SeedC03.Coh.Place.shift
    rw [arr_zeroT W.η,ob_mulT W.η,line_eta,one_mul]
  exact ⟨hu,W.over.mul (line_bundle _ _) hv,eq ▸ W.η.arr_on typed,U.zero B,typed,eq⟩

theorem multiply (laws : Mix.Laws M) (ok : checks (extend M F))
    {e : HMat ℕ} {m n : LitMult T.E} (f : b.Fits Q d) (g : b.Fits (Q-d) e)
    (am : LitMult.Adm (gauge T.E) d m) (an : LitMult.Adm (gauge T.E) e n) :
    (extend M F).mult b Q (d+e) (m*n) =
      Arr.comp ((extend M F).mult b Q d m) ((extend M F).mult b (Q-d) e n) := by
  by_cases h : stationary T d m ∧ stationary T e n
  · obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := h
    rw [atSection F (T.mul_mem hx hy) (product hx hy ex ey),atSection F hx ex,atSection F hy ey,
      ← sub_sub,← (laws.ex f.ok.valid).map_comp (mem_of_ok M g.sub) (mem_of_ok M f.sub)
        (mem_of_ok M f.ok) (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel]),arr_compT W.η]
    simp [Pen.src_map,Pen.tgt_map]
  exact ok.2.1 f g am an h

theorem freshAction (laws : Mix.Laws M) (pr : baseGood T) (ok : checks (extend M F)) :
    Mix.Action (extend M F) (gauge T.E) where
  integral {b Q d m c} hf good := by
    by_cases z : m =ᶠ[divFilter] 0
    · rw [extend_congr M F z,genuine_zero F laws hf]
      exact integralZero (laws.bundle hf.sub) (laws.bundle hf.ok) c
    by_cases e : stationary T d m ∧ 0 ≤ c
    · obtain ⟨⟨x,hx,ex⟩,hc⟩ := e
      rw [atSection F hx ex]
      exact integralOfNonneg (laws.bundle hf.sub) (laws.bundle hf.ok) ((M.pen b).map_on ..) hc
    exact ok.1 hf good z fun st => lt_of_not_ge (fun p => e ⟨st,p⟩)
  mult_congr _ _ e := extend_congr M F e
  mult_one := genuine_one F laws
  mult_zero := genuine_zero F laws
  mult_add {b Q d m n} f am an := by
    by_cases h : stationary T d m ∧ stationary T d n
    · obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := h
      have sum : (canonical T).baseMult d (x+y) =ᶠ[divFilter] m+n := by
        filter_upwards [ex,ey] with D p q
        exact (map_add (T.levelSection D d) x y).trans (congrArg₂ (· + ·) p q)
      rw [atSection F (Submodule.add_mem _ hx hy) sum,atSection F hx ex,atSection F hy ey,
        (laws.ex f.ok.valid).map_add (mem_of_ok M f.sub) (mem_of_ok M f.ok)
          (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel]),arr_addT W.η]
      exact ((M.pen b).map_on _ _ x).par ((M.pen b).map_on _ _ y)
    exact ok.2.2.1 f am an h
  mult_mul := multiply F laws ok
  mult_natural {b Q R d m s} f g am hs := by
    by_cases h : stationary T d m
    · obtain ⟨x,hx,ex⟩ := h
      have hs' : s ∈ T.H (R-d-(Q-d)) := by rwa [sub_sub_sub_cancel_right]
      change Arr.comp (W.η.arr ((M.pen b).map Q R s)) _ =
        Arr.comp _ (W.η.arr ((M.pen b).map (Q-d) (R-d) s))
      rw [atSection F hx ex,atSection F hx ex,← arr_compT W.η,← arr_compT W.η,
        (laws.ex f.ok.valid).map_comp (mem_of_ok M f.sub) (mem_of_ok M f.ok) (mem_of_ok M g.ok) (by rwa [sub_sub_cancel]) hs,
        (laws.ex f.ok.valid).map_comp (mem_of_ok M f.sub) (mem_of_ok M g.sub) (mem_of_ok M g.ok) hs' (by rwa [sub_sub_cancel]),
        mul_comm s x]
      all_goals simp [Pen.src_map,Pen.tgt_map]
    by_cases he : (R-Q).On b.mark
    · have fg : b.Fits R (R-Q) := ⟨g.ok,by rw [sub_sub_cancel]; exact f.ok,he⟩
      have fe : b.Fits (R-d) (R-Q) := ⟨g.sub,by rw [sub_sub_sub_cancel_left]; exact f.sub,he⟩
      have adm := (S3VerbatimGauge.rulesOfBase T pr).base (g.ok.allowed.sub f.ok.allowed) hs
      have ff : b.Fits (R-(R-Q)) d := by rwa [sub_sub_cancel]
      have l := multiply F laws ok fg ff adm am
      have r := multiply F laws ok g fe am adm
      rw [genuine F hs,sub_sub_cancel,add_comm (R-Q),mul_comm] at l
      rw [genuine F hs,sub_sub_sub_cancel_left] at r
      exact l.symm.trans r
    exact ok.2.2.2.1 f g am hs h he
  mult_tensor {b c Q R d e m n} ap f g am an := by
    by_cases h : stationary T d m ∧ stationary T e n
    · obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := h
      rw [atSection F (T.mul_mem hx hy) (product hx hy ex ey),atSection F hx ex,atSection F hy ey,
        ← sub_add_sub_comm,laws.map_mul ap f.sub f.ok g.sub g.ok
          (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel]),arr_mulT W.η]
    exact ok.2.2.2.2 ap f g am an h

open Seeding

/-- The given pencils need no earlier action laws or earlier gauge.
    Energy is reconstructed from the two pure kinds of frames. -/
theorem buildAt (cfg : C15.Final T W P a) (pr : prices T a) (k : markerPens M h)
    (laws : Mix.Laws M) (lin : Mix.Linear M) (me : Mix.MarkerEnergy M)
    (aux : Mix.AuxEnergy M) (cp : LaneCopies (lanes M))
    (ok : checks (extend M F)) (mark : MarkerTransfer (extend M F) (gauge T.E)) :
    JointAt P (gauge T.E) (horizontal k (extend M F) rfl) (install k (extend M F) rfl) := by
  let N := extend M F
  let L : Mix.Laws N :=
    ⟨laws.supp,laws.dom,laws.ex,laws.bundle,laws.colors,laws.unit,laws.obj_add,laws.map_mul⟩
  have base : onBase N := fun _ hx => genuine F hx
  have nd : Mix.Linear N := ⟨lin.linear⟩
  let K := core k N rfl base L nd (freshAction F laws pr.1 ok)
  let E := C13Verbatim.energyService.build M me aux
  let installed : Mix.Energy (install k N rfl) := ⟨E.rank,E.semi⟩
  have copies : Copies N := copies_of_lanes cp fun _ => rfl
  have rules := S3VerbatimGauge.rulesOfBase T pr.1
  have tr := (transfer_iff_marker (M := install k N rfl) (hd := horizontal k N rfl)
    cfg.sat rules pr.2.2.2).mpr (installedMarker k N rfl mark)
  exact jointAt K installed tr (installedCopies k N rfl copies) cfg rules pr.2.1 pr.2.2.1

theorem buildRows (cfg : C15.Final T W P a) (pr : prices T a) (k : markerPens M h)
    (laws : Mix.Laws M) (lin : Mix.Linear M) (me : Mix.MarkerEnergy M)
    (aux : Mix.AuxEnergy M) (cp : LaneCopies (lanes M))
    (ok : checks (extend M F)) (mark : MarkerTransfer (extend M F) (gauge T.E))
    (rows : imageRows (extend M F)) :
    JointAt P (gauge T.E) (horizontal k (extend M F) rfl) (install k (extend M F) rfl) ∧
    Endpoint.W32.Supported (gauge T.E) (install k (extend M F) rfl) := by
  have j := buildAt F cfg pr k laws lin me aux cp ok mark
  let := j.1.toLaws
  let := j.2.1
  exact ⟨j,(imageRows_iff (install k (extend M F) rfl)).mp rows⟩

end

section
open P709 (ForRooms)
open Seeding

def geometry [T.Bridge] [Coh.Coords W] (h : HorizontalData W T.E) (M : Mix T W a) : Prop :=
  Coh.IsoSat W W.place ∧ Book2Keep.Bookable2 W ∧ Nonempty (W.Linear ℂ) ∧
  markerPens M h ∧ Mix.Laws M ∧ Mix.Linear M ∧ Mix.MarkerEnergy M ∧ Mix.AuxEnergy M ∧
  LaneCopies (lanes M)

def available (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (M : Mix T D a), geometry h M

theorem availableOfEncoded [T.Bridge] (src : encoded T P a) : available T P a := by
  obtain ⟨D,co,tc,sc,rc,_,h,M,j,_⟩ := src
  let := j.2.1
  have cfg := j.2.2.2.2.1
  exact ⟨D,co,tc,sc,rc,h,M,cfg.sat,cfg.book,cfg.scalars,j.1.pen_marker,j.1.toLaws,
    j.1.toLinear,markerEnergy M,auxEnergy M,laneCopies j.2.2.2.1⟩

/-- The room may select new pencils, horizontal data, and arrows.
    No gauge or calibration witness is an input to the selection. -/
def select (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  prices T a ∧ ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (M : Mix T D a) (F : Proposal M),
    geometry h M ∧ checks (extend M F) ∧ MarkerTransfer (extend M F) (gauge T.E) ∧
    imageRows (extend M F)

def atTarget (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (M : Mix T D a),
    JointAt P (gauge T.E) h M ∧ Endpoint.W32.Supported (gauge T.E) M

theorem inRooms (pick : ForRooms select) : ForRooms atTarget := by
  intro ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨pr,D,co,tc,sc,rc,h,M,L,⟨sat,bk,lin,k,ml,ll,me,aux,cp⟩,ok,mark,rows⟩ :=
    @pick ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  have cfg := P709.finalOfInput input hn sat bk lin
  exact ⟨D,co,tc,sc,rc,_,_,buildRows L cfg pr k ml ll me aux cp ok mark rows⟩

theorem calibrate (build : ForRooms atTarget) : CalibrationTask := by
  apply P709.calibration_iff_joint.mpr
  intro ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨D,co,tc,sc,rc,h,M,j,_⟩ :=
    @build ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  exact ⟨D,co,tc,sc,rc,gauge U.E,h,M,j⟩

theorem align (build : ForRooms atTarget) : AlignedStep := by
  intro ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good _
  obtain ⟨D,co,tc,sc,rc,h,M,j,s⟩ :=
    @build ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  exact (atRows j s).1

theorem steps (pick : ForRooms select) : CalibrationTask ∧ AlignedStep ∧ RowStep :=
  let h : ForRooms atTarget := inRooms pick
  ⟨calibrate h,align h,AlignedStep.toRows (align h)⟩

theorem rankFromRooms (front : FrontTask) (rooms : RoomTask) (trace : TraceTask)
    (pick : ForRooms select) : RankLowerIndependentRationalProp ∧ RankLowerRationalProp :=
  rankOfAligned front rooms (steps pick).1 trace (steps pick).2.1

theorem rankFromRows (front : FrontTask) (rooms : RoomTask) (trace : TraceTask)
    (pick : ForRooms select) : RankLowerIndependentRationalProp ∧ RankLowerRationalProp :=
  rankOfChosen front rooms (steps pick).1 trace (steps pick).2.2

/-- If the original calibration is supplied, it suffices to make the
    selection only in rooms with the unpriced pencil data. -/
def onAvailable (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  available T P a → select T P a

theorem alignedOnAvailable (pick : ForRooms onAvailable) : AlignedStep := by
  intro ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good src
  obtain ⟨pr,D,co,tc,sc,rc,h,M,L,⟨sat,bk,lin,k,ml,ll,me,aux,cp⟩,ok,mark,rows⟩ :=
    @pick ev up U laws levels bridge n hn W dc dense trim monster tor scale Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good (availableOfEncoded src)
  have cfg := P709.finalOfInput input hn sat bk lin
  obtain ⟨j,s⟩ := buildRows L cfg pr k ml ll me aux cp ok mark rows
  exact (atRows j s).1

theorem rowsOnAvailable (pick : ForRooms onAvailable) : RowStep :=
  AlignedStep.toRows (alignedOnAvailable pick)

theorem rankOnAvailable (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (pick : ForRooms onAvailable) :
    RankLowerIndependentRationalProp ∧ RankLowerRationalProp :=
  rankOfChosen front rooms calibration trace (rowsOnAvailable pick)

end

end Conjectures.Bsd.S3RowGauge
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C15/StageProof, Mix/Defs, Join/Part24, Hub/Spine and
   C15/Endpoint/Combine. Ticket assembly and energy estimates adapted
   from ClosureStage3AxisFoundation.Core and PortC15TrackIndependent. -/

noncomputable section
namespace Conjectures.Bsd.S3RowGauge

open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat)
open MegaC14C15 SpineP677 S3MixV5Bridge
open S3VerbatimGauge (gauge)
open SpineP677.P709 (JointAt ForRooms)
variable {T : Tower} {W : Coh} {a : ℕ} {P : GoodSet}

theorem target_iff [T.Bridge] [T.Laws] [T.Levels] :
    atTarget T P a ↔ aligned T P a := by
  constructor
  · rintro ⟨D,dc,dt,ds,dr,h,N,j,s⟩
    exact (atRows j s).1
  · intro out
    obtain ⟨D,dc,dt,ds,dr,h,N,j,_,s⟩ := alignedRows out
    exact ⟨D,dc,dt,ds,dr,h,N,j,s⟩


open Filter
open SeedEcTower (KB Curve)
open MegaC14C15.Endpoint
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open MegaC14C15.LitMult (Coord RationalLabel)
open RankLowerIndependentRational LowerDirectFasttrack

section

/-- The square of a dilation fits in a prescribed window, provided that
    the original scale fits. The loss is strictly less than four. -/
theorem enlarge {G : Type} [AddCommGroup G] (points : Fin a → G)
    (v : Fin a → ℤ) (nz : v ≠ 0) (rel : (∑ i, v i • points i) = 0)
    {n : ℕ} (small : scale v ≤ n) :
    ∃ w : Fin a → ℤ, (∑ i, w i • points i) = 0 ∧ scale w ≤ n ∧ n < 4 * scale w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have pos : 0 < scale v := by
    have e : 0 < (v i).natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hi) _
    have p : 0 < mass v := e.trans_le (Finset.single_le_sum
      (f := fun k => (v k).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) i.pos)) p
  let k := Nat.sqrt (n / scale v)
  have one : 1 ≤ k := by
    have h := (Nat.le_div_iff_mul_le pos).mpr (show 1 * scale v ≤ n by simpa)
    exact Nat.sqrt_le_sqrt h
  refine ⟨fun j => (k : ℤ) * v j,?_,?_⟩
  · simp only [mul_smul, ← Finset.smul_sum,rel,smul_zero]
  have sq : scale (fun j => (k : ℤ) * v j) = k^2 * scale v := by
    simp only [Endpoint.scale,mass,Int.natAbs_mul,Int.natAbs_natCast,mul_pow,← Finset.mul_sum]
    ring
  rw [sq]
  refine ⟨(Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le' _),?_⟩
  have up : n < (k+1)^2 * scale v := by
    rw [← Nat.div_lt_iff_lt_mul pos]
    exact Nat.lt_succ_sqrt' _
  have h : (k+1)^2 ≤ 4*k^2 := by nlinarith
  exact up.trans_le (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h)

/-- Test the actual Schur energy against the relation direction. -/
theorem energyFloor (R : ℝ) (c : Fin a → ℚ)
    (large : ∀ i, 200 * (a : ℝ) * R ≤ (c i : ℝ)^2)
    {w : Fin a → ℤ} {m : Fin a → ℕ} (lo : ∀ i, scale w ≤ m i)
    {h : ℝ} (pay : TestBound m c w h) :
    10 * (a : ℝ) * R * (scale w : ℝ) ≤ h := by
  have projection (y : Fin a → ℝ) :
      8 * (a : ℝ) * (∑ i, (w i : ℝ) * y i)^2 ≤ ∑ i, (m i : ℝ) * (y i)^2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (w i : ℝ)) y
    refine (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 8 * (a : ℝ))).trans ?_
    rw [← mul_assoc,Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have bound : (scale w : ℝ) ≤ (m i : ℝ) := by exact_mod_cast lo i
    simp only [Endpoint.scale,depth,mass,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow,
      Nat.cast_natAbs,Int.cast_abs,sq_abs] at bound
    have positive : 0 ≤ (a : ℝ) * ∑ j, (w j : ℝ)^2 := by positivity
    linarith only [positive,bound]
  refine le_trans ?_ (pay (fun i => (w i : ℝ)*(c i : ℝ)) ?_)
  · simp only [Endpoint.scale,depth,mass,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow,
      Nat.cast_natAbs,Int.cast_abs,sq_abs,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (large i)
      (show 0 ≤ 4 * (a : ℝ) * (w i : ℝ)^2 by positivity)]
  intro u y
  have b := projection fun i => u i - (c i : ℝ) * y i
  have e : (∑ i, (w i : ℝ) * (u i - (c i : ℝ)*y i)) =
      (∑ i, (w i : ℝ)*u i) - ∑ i, (w i : ℝ)*(c i : ℝ)*y i := by
    simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc]
  rw [e] at b
  linarith only [b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
    (sq_nonneg (2*(∑ i, (w i : ℝ)*u i) - ∑ i, (w i : ℝ)*(c i : ℝ)*y i))]

end

section
variable {gs : GaugeSpec T.E} {M : Mix T W a} {R : ℝ} {c : Fin a → ℚ}
  {x : Fin a → Coord → Option KB} {m : Fin a → ℕ}

/-- Form the tensor quotient at a single width in each row. No hypothesis
    on any other width, scale or label enters this construction. -/
theorem combineAt (ops : TicketOps gs M) (rat : ∀ i d, RationalLabel (x i d))
    (hm : ∀ i, 10 < m i) (cuts : ∀ i, CutAt gs M i R (c i) (x i) (m i)) :
    ∃ t : Ticket M (frame a) (raysAt m c) (∑ i, R * m i),
      ∀ p, t.Support gs (dec z p) (sh T.E gs z x p) := by
  choose single supported using fun i => ops.axis i R (c i) (x i) (m i)
    (rat i) (hm i) (cuts i)
  have many (s : Finset (Fin a)) :
      ∃ t : Ticket M (portion s) (∑ i ∈ s, (m i : ℚ) • (post 0 i).ray (c i))
        (∑ i ∈ s, R * m i), ∀ i ∈ s, ∀ d : Coord,
        t.Support gs (d.width (z i) 2) (d.ell T.E gs (z i) (x i d) 2) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [portion, Finset.sup_empty, Finset.sum_empty, Finset.sum_empty]
      exact ⟨ops.unit.some, by simp⟩
    | @insert i s hi ih =>
      rw [portion, Finset.sup_insert, Finset.sum_insert hi, Finset.sum_insert hi]
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, left, right⟩ := ops.tensor (single i) t (portionApart i s hi)
      refine ⟨u, fun j hj d => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact left _ _ (supported _ d)
      · exact right _ _ (ht _ h d)
  obtain ⟨t, ht⟩ := many Finset.univ
  exact ⟨t, fun p => ht p.1 (Finset.mem_univ _) p.2⟩

variable [T.Bridge]

def splitting (T : Tower) [T.Bridge] (a : ℕ) (gs : GaugeSpec T.E) (C : ℝ) : Prop :=
  ∀ (w : Fin a → ℤ) (m : Fin a → ℕ) (x : Fin a → Coord → Option KB)
    (Q : Fin a → T.E.Point KB),
    (∀ i, 10 < m i) → (∀ i, Site (x i) (Q i)) → (∑ i, w i • Q i) = 0 →
    Nonempty (Pair T gs (canonical T) (diagonal z m) (S w) (dec z) (sh T.E gs z x) C)

theorem payAt (ha : 0 < a) (ops : TicketOps gs M)
    (down : DescentAt gs (canonical T) M) {C : ℝ} (split : splitting T a gs C)
    (large : ∀ i, 200 * (a : ℝ) * R ≤ (c i : ℝ)^2)
    (rat : ∀ i d, RationalLabel (x i d)) (hm : ∀ i, 10 < m i)
    (cuts : ∀ i, CutAt gs M i R (c i) (x i) (m i))
    (Q : Fin a → T.E.Point ℚ)
    (site : ∀ i, Site (x i) (Curve.map T.E (algebraMap ℚ KB) (Q i)))
    (w : Fin a → ℤ) (rel : (∑ i, w i • Q i) = 0) (lo : ∀ i, scale w ≤ m i) :
    10 * (a : ℝ) * R * (scale w : ℝ) ≤ (∑ i, R * (m i : ℝ)) + C := by
  obtain ⟨t,ht⟩ := combineAt ops rat hm cuts
  let f := Curve.map T.E (algebraMap ℚ KB)
  have he : (∑ i, w i • f (Q i)) = 0 := by
    simpa only [map_sum,map_zsmul,map_zero] using congrArg f rel
  have cover : Nonempty (Pair T gs (canonical T)
      (hmatOnSet ((frame a).mark : Set ℕ) (raysAt m c)) (S w) (dec z) (sh T.E gs z x) C) := by
    rw [markRays]
    exact split w m x _ hm site he
  have ceiling := down t cover.some ⟨stepS ha w,widthS w,fitsFour t.ok lo,ht⟩
  exact energyFloor R c large lo (energyCeiling ceiling)

def freeTo {G : Type} [AddCommGroup G] (Q : Fin a → G) (n : ℕ) : Prop :=
  ∀ v : Fin a → ℤ, (∑ i, v i • Q i) = 0 → scale v ≤ n → v = 0

theorem separate (ha : 0 < a) (ops : TicketOps gs M)
    (down : DescentAt gs (canonical T) M) {C : ℝ} (split : splitting T a gs C)
    (pos : 0 < R) (large : ∀ i, 200 * (a : ℝ) * R ≤ (c i : ℝ)^2)
    (rat : ∀ i d, RationalLabel (x i d)) {n : ℕ} (hn : 10 < n)
    (budget : 2 * C ≤ a * R * n)
    (lo : ∀ i, n ≤ m i) (hi : ∀ i, m i ≤ 2*n)
    (cuts : ∀ i, CutAt gs M i R (c i) (x i) (m i))
    (Q : Fin a → T.E.Point ℚ)
    (site : ∀ i, Site (x i) (Curve.map T.E (algebraMap ℚ KB) (Q i))) :
    freeTo Q n := by
  intro v rel small
  by_contra nz
  obtain ⟨w,zero,hlo,hhi⟩ := enlarge Q v nz rel small
  have pay := payAt ha ops down split large rat (fun i => hn.trans_le (lo i)) cuts Q site w
    zero (fun i => hlo.trans (lo i))
  have h : (n : ℝ) < 4 * scale w := by exact_mod_cast hhi
  have u := mul_lt_mul_of_pos_left h (show 0 < (a : ℝ) * R by positivity)
  have top : (∑ i, R * (m i : ℝ)) ≤ ∑ _ : Fin a, R * (2 * n) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ pos.le
    exact_mod_cast hi i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at top
  linarith only [budget,pay,u,top]

end

/-- Only the selected tests at the prescribed gauge and the same chosen
    system enter the finite estimates. -/
def window (M : Mix T W a) (R : ℝ) (c : Fin a → ℚ)
    (x : Fin a → Coord → Option KB) (n : ℕ) : Prop :=
  ∀ i, ∃ m, n ≤ m ∧ m ≤ 2*n ∧ CutAt (gauge T.E) M i R (c i) (x i) m

def pricesAt (R : ℝ) (c : Fin a → ℚ) (x : Fin a → Coord → Option KB) : Prop :=
  0 < R ∧ (∀ i, 200 * (a : ℝ) * R ≤ (c i : ℝ)^2) ∧ ∀ i d, RationalLabel (x i d)

section
open MixStage
variable [T.Laws] [T.Levels] [T.Bridge]

/-- A single constant suffices under arbitrary reselection of systems
    and horizontal data at the literal gauge. -/
theorem uniform (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ) :
    ∃ C : ℝ, ∀ {W : Coh} [Coh.Coords W] {P : GoodSet}
        {h : HorizontalData W T.E} {M : Mix T W a},
      JointAt P (gauge T.E) h M →
      ∀ {R : ℝ} {c : Fin a → ℚ} {x : Fin a → Coord → Option KB} {n : ℕ},
        pricesAt R c x → 10 < n → 2 * C ≤ a * R * n → window M R c x n →
        ∀ Q : Fin a → T.E.Point ℚ,
          (∀ i, Site (x i) (Curve.map T.E (algebraMap ℚ KB) (Q i))) → freeTo Q n := by
  by_cases e : 0 < a ∧ CenterBounds T a (gauge T.E)
  · obtain ⟨ha,bounds⟩ := e
    have axis := (Stage3AxisCenterL1 T a ha).2.2.2 (gauge T.E) bounds
    obtain ⟨C,rate⟩ := splitFromAxis ha axis (Stage3AxisRectangleL2 T a ha (gauge T.E))
    refine ⟨C,?_⟩
    intro W co P h M joint R c x n pr hn budget data Q site
    obtain ⟨core,_,_,_,_,rules,_,tests,_⟩ := joint
    let : Mix.Laws M := core.toLaws
    let : Mix.Action M (gauge T.E) := core.toAction
    let : Fibres M (gauge T.E) (canonical T) := fibresOfCore h
    have ops := (Stage3AxisTicketsL3 T a W (gauge T.E)).2 M
      (ofAction (gauge T.E) M) (unitAdm rules) tests
    choose m lo hi cuts using data
    exact separate ha ops (descentFromRules rules) rate pr.1 pr.2.1 pr.2.2 hn budget
      lo hi cuts Q site
  refine ⟨0,?_⟩
  intro W co P h M joint
  exact (e ⟨joint.2.2.2.2.1.pos,joint.2.2.2.2.2.2.1⟩).elim

end

section
variable {E : Curve} {x : Fin a → Coord → Option KB} {Q : Fin a → E.Point ℚ}

/-- Eliminate the implication in Site. Even a missing affine label
    forces a short relation since every point would fit that implication. -/
theorem actualLabels {n : ℕ} (size : 80 * a ≤ n)
    (h : ∀ U : Fin a → E.Point ℚ,
      (∀ i, Site (x i) (Curve.map E (algebraMap ℚ KB) (U i))) → freeTo U n)
    (site : ∀ i, Site (x i) (Curve.map E (algebraMap ℚ KB) (Q i))) :
    ∀ i, Q i ≠ 0 ∧ ∀ d : Coord, d.label (Curve.map E (algebraMap ℚ KB) (Q i)) = x i d := by
  intro i
  have nz (U : Fin a → E.Point ℚ) (ok : ∀ j, Site (x j)
      (Curve.map E (algebraMap ℚ KB) (U j))) : U i ≠ 0 := by
    intro zero
    let v : Fin a → ℤ := fun j => if j = i then 1 else 0
    have hz : (∑ j, v j • U j) = 0 := by simp [v,ite_smul,zero]
    have small : scale v ≤ n := by
      have eq : mass v = 1 := by
        unfold mass
        rw [Finset.sum_eq_single i]
        · simp [v]
        · intro j _ hj
          simp [v,hj]
        · simp
      rw [Endpoint.scale,eq,mul_one,depth,← Nat.mul_assoc]
      exact size
    have z := congrFun (h U ok v hz small) i
    simp [v] at z
  refine ⟨nz Q site,?_⟩
  by_cases existsLabel : ∃ p : E.Point KB, ∀ d : Coord, d.label p = x i d
  · obtain ⟨p,hp⟩ := existsLabel
    rw [← site i p hp]
    exact hp
  have ok : ∀ j, Site (x j) (Curve.map E (algebraMap ℚ KB) (Function.update Q i 0 j)) := by
    intro j
    by_cases eq : j = i
    · subst j
      exact fun p hp => (existsLabel ⟨p,hp⟩).elim
    rw [Function.update_of_ne eq]
    exact site j
  exact (nz _ ok (Function.update_self ..)).elim

end

/-- Check the dependence on the actual room on a nonsingular cubic. -/
def cubic : Curve := ⟨0,-432,by decide⟩

theorem affineCubic {x y : ℚ} (h : Curve.On cubic x y) :
    x = 12 ∧ (y = 36 ∨ y = -36) := by
  have eq : y^2 = x^3 - 432 := by
    norm_num [Curve.On,cubic] at h
    linarith only [h]
  have hx : x ≠ 0 := by
    intro e
    rw [e] at eq
    linarith only [eq,sq_nonneg y]
  have sum : (36+y)^3 + (36-y)^3 = (6*x)^3 := by
    linear_combination 216 * eq
  have hy : y = 36 ∨ y = -36 := by
    by_contra! bad
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
      (36+y) (36-y) (6*x) (fun e => bad.2 (by linarith)) (fun e => bad.1 (by linarith))
      (mul_ne_zero (by norm_num) hx) sum
  refine ⟨?_,hy⟩
  have zero : (x-12)*((x+6)^2+108) = 0 := by
    rcases hy with rfl|rfl <;> linarith only [eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (ne_of_gt (by positivity)))

open scoped Classical in
theorem cubicList (q : cubic.Point ℚ) :
    q ∈ ({0,Curve.affine cubic (12:ℚ) 36 (by norm_num [Curve.On,cubic]),
      Curve.affine cubic (12:ℚ) (-36) (by norm_num [Curve.On,cubic])} :
        Finset (cubic.Point ℚ)) := by
  refine Curve.cases cubic (motive := fun t : cubic.Point ℚ =>
    t ∈ ({0,Curve.affine cubic (12:ℚ) 36 (by norm_num [Curve.On,cubic]),
      Curve.affine cubic (12:ℚ) (-36) (by norm_num [Curve.On,cubic])} :
        Finset (cubic.Point ℚ))) (by simp) ?_ q
  intro x y h
  obtain ⟨rfl,rfl|rfl⟩ := affineCubic h <;> simp


/-- Four multiples suffice to test an arbitrary proposed family on cubic. -/
theorem cubicTest (ha : 0 < a) {n : ℕ} (size : 720 * a ≤ n) (Q : Fin a → cubic.Point ℚ) :
    ¬ freeTo Q n := by
  classical
  intro h
  let i : Fin a := ⟨0,ha⟩
  let f (k : Fin 4) := (k.val : ℤ) • Q i
  have inj : Function.Injective f := by
    intro k l e
    let w := (k.val : ℤ) - l.val
    let v : Fin a → ℤ := fun j => if j = i then w else 0
    have hz : w • Q i = 0 := by
      unfold w
      rw [sub_smul]
      exact sub_eq_zero.mpr e
    have hr : (∑ j, v j • Q j) = 0 := by simp [v,ite_smul,hz]
    have eq : mass v = w.natAbs^2 := by
      unfold mass
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hj
        simp [v,hj]
      · simp
    have hw : w.natAbs^2 ≤ 9 := by
      have : w.natAbs ≤ 3 := by
        unfold w
        omega
      exact Nat.pow_le_pow_left this 2
    have small : scale v ≤ n := by
      rw [Endpoint.scale,eq,depth]
      exact (Nat.mul_le_mul_left _ hw).trans (by linarith)
    have he := congrFun (h v hr small) i
    simp [v,w] at he
    omega
  let H : Finset (cubic.Point ℚ) :=
    {0,Curve.affine cubic (12:ℚ) 36 (by norm_num [Curve.On,cubic]),
      Curve.affine cubic (12:ℚ) (-36) (by norm_num [Curve.On,cubic])}
  have hsub : Finset.univ.image f ⊆ H := by
    intro q _
    exact cubicList q
  have card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
  have maxcard : H.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (card.trans maxcard)

section
variable [T.Laws] [T.Levels] [T.Bridge]

/-- The test is uniform in the coefficient category, horizontal data,
    pencils, action, labels and costs. -/
theorem cubicWindow (e : T.E = cubic) (ha : 0 < a) :
    ∃ B : ℕ, ∀ {W : Coh} [Coh.Coords W] {P : GoodSet}
      {h : HorizontalData W T.E} {M : Mix T W a},
      JointAt P (gauge T.E) h M →
      ∀ {R : ℝ} {c : Fin a → ℚ} {x : Fin a → Coord → Option KB} {n : ℕ},
        pricesAt R c x → B ≤ n → (B : ℝ) ≤ a * R * n → ¬ window M R c x n := by
  obtain ⟨C,sep⟩ := uniform T a
  obtain ⟨b,big⟩ := exists_nat_gt (2 * C)
  refine ⟨max b (720*a+11),?_⟩
  intro W co P h M j R c x n pr low high cuts
  have bn := (max_le_iff.mp low).2
  have pay : 2 * C ≤ a * R * n :=
    big.le.trans ((Nat.cast_le.mpr (le_max_left ..)).trans high)
  choose points sites using fun i => rationalSite (E := T.E) (pr.2.2 i)
  have test := sep j pr (show 10 < n by omega) pay cuts points sites
  have fam : ∃ Q : Fin a → T.E.Point ℚ, freeTo Q n := ⟨points,test⟩
  rw [e] at fam
  exact cubicTest ha (by omega : 720*a ≤ n) fam.choose fam.choose_spec

theorem cubicChosen (e : T.E = cubic) : ¬ chosen T P a := by
  rintro ⟨W,co,_,_,_,_,_,_,j,_,s⟩
  have ha : 0 < a := j.2.2.2.2.1.pos
  have fam := pointsAtLabels j s
  rw [e] at fam
  obtain ⟨Q,hQ⟩ := fam
  exact cubicTest ha (le_refl (720*a)) Q fun v h _ => hQ v h

theorem cubicAligned (e : T.E = cubic) : ¬ aligned T P a := by
  intro out
  obtain ⟨W,co,tc,sc,rc,h,M,j,s⟩ := (target_iff.mpr out)
  exact cubicChosen e (atRows j s).2

theorem cubicTower :
    ∃ T : Tower, T.E = cubic ∧ ∃ (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge),
      ∀ (P : GoodSet) (a : ℕ), ¬ chosen T P a ∧ ¬ aligned T P a ∧ ¬ atTarget T P a := by
  obtain ⟨U,e,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower cubic
  exact ⟨U,e,laws,levels,bridge,fun _ _ =>
    ⟨cubicChosen e,cubicAligned e,fun h => cubicAligned e (target_iff.mp h)⟩⟩

end

/-- The witnesses may all change with the requested lower bound.
    Only the curve, the index set of rows and their labels are fixed. -/
def hit (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ)
    (x : Fin a → Coord → Option KB) (B : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (M : Mix T D a)
    (R : ℝ) (c : Fin a → ℚ) (n : ℕ), JointAt P (gauge T.E) h M ∧
    pricesAt R c x ∧ B ≤ n ∧ (B : ℝ) ≤ a * R * n ∧ window M R c x n

def sparse (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ X : Finset (Fin a → Coord → Option KB), ∃ᶠ B : ℕ in atTop, ∃ x ∈ X, hit T P a x B

theorem windowsOfSupport {M : Mix T W a} (s : Endpoint.W32.Supported (gauge T.E) M) :
    ∃ R c x, pricesAt R c x ∧ ∀ᶠ n : ℕ in atTop, window M R c x n := by
  obtain ⟨R,pos,rows⟩ := s
  choose c big hs using rows
  unfold Mix.SupportedAt at hs
  choose x rat ev using hs
  exact ⟨R,c,x,⟨pos,big,rat⟩,eventually_all.mpr ev⟩

section
variable [T.Laws] [T.Levels] [T.Bridge]

omit [T.Laws] [T.Levels] in
theorem sparseOfTarget (data : atTarget T P a) : sparse T P a := by
  classical
  obtain ⟨D,dc,dt,ds,dr,h,M,j,s⟩ := data
  obtain ⟨R,c,x,pr,ev⟩ := windowsOfSupport s
  have hp : 0 < (a : ℝ) * R := mul_pos (by exact_mod_cast j.2.2.2.2.1.pos) pr.1
  refine ⟨{x},Frequently.of_forall fun B => ⟨x,Finset.mem_singleton_self _,?_⟩⟩
  obtain ⟨k,large⟩ := exists_nat_gt ((B : ℝ) / (a * R))
  obtain ⟨n,cuts,hn⟩ := (ev.and (eventually_ge_atTop (max B k))).exists
  refine ⟨D,dc,dt,ds,dr,h,M,R,c,n,j,pr,(max_le_iff.mp hn).1,?_,cuts⟩
  exact (div_le_iff₀' hp).mp (large.le.trans (Nat.cast_le.mpr (max_le_iff.mp hn).2))

theorem sparsePoints (s : sparse T P a) :
    ∃ Q : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • Q i) = 0 → v = 0 := by
  obtain ⟨X,hX⟩ := s
  obtain ⟨x,_,freq⟩ := (frequently_exists_finset X).mp hX
  obtain ⟨_,D,co,tc,sc,rc,h,M,R,c,n,j,pr,_⟩ := freq.exists
  choose Q site using fun i => rationalSite (E := T.E) (pr.2.2 i)
  obtain ⟨C,sep⟩ := uniform T a
  obtain ⟨b,hb⟩ := exists_nat_gt (2 * C)
  refine ⟨Q,fun v rel => ?_⟩
  obtain ⟨B,lo,Z,zc,zt,zs,zr,k,N,L,d,m,jt,pt,hn,hB,cuts⟩ :=
    freq.forall_exists_of_atTop (max b (max 11 (scale v)))
  exact sep jt pt (by omega) (hb.le.trans ((Nat.cast_le.mpr (by omega : b ≤ B)).trans hB))
    cuts Q site v rel (by omega)

theorem noSparse (e : T.E = cubic) : ¬ sparse T P a := by
  rintro ⟨X,hX⟩
  obtain ⟨_,x,hx,_,_,_,_,_,_,_,_,_,_,j,_⟩ := hX.exists
  obtain ⟨B,test⟩ := cubicWindow e j.2.2.2.2.1.pos
  obtain ⟨k,hk,y,hy,_,_,_,_,_,_,_,_,_,_,jt,pr,lo,big,cuts⟩ :=
    hX.forall_exists_of_atTop B
  exact test jt pr (hk.trans lo) ((Nat.cast_le.mpr hk).trans big) cuts

theorem roomTest (e : T.E = cubic) (ha : 0 < a)
    (room : ∃ (_ : SeedC04.EvalTheory) (_ : SeedC03.Sheet.UPTheory), RoomInput T a) :
    ¬ (CalibrationTask ∧ RowStep) := by
  obtain ⟨ev,up,room⟩ := room
  rintro ⟨cal,step⟩
  obtain ⟨D,dc,dense,trim,monster,tor,sc,Ps,reg,Y,K,G,R,F,r,
    book,sep,input,full,haar,trc,ready,unit,fixed,tapes,same,good⟩ := room
  have build : ForRooms P709.Joint := P709.calibration_iff_joint.mp cal
  obtain ⟨Z,zc,zt,zs,zr,g,h,M,j⟩ :=
    @build ev up T _ _ _ a ha D dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  have src : encoded T Ps a := ⟨Z,zc,zt,zs,zr,g,h,M,j,MixV5.pull_copies M j.2.2.2.1⟩
  exact cubicChosen e (@step ev up T _ _ _ a ha D dc dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good src)

end

theorem beforeRoom (front : FrontTask) :
    ∃ (_ : SeedC04.EvalTheory) (_ : SeedC03.Sheet.UPTheory) (T : Tower)
      (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge), T.E = cubic ∧ Prepared T ∧
      ∀ (P : GoodSet) (a : ℕ), ¬ chosen T P a ∧ ¬ aligned T P a ∧ ¬ atTarget T P a := by
  obtain ⟨ev,up,supply,stage,_,_,_⟩ := front
  obtain ⟨U,e,laws,levels,bridge,none⟩ := cubicTower
  exact ⟨ev,up,U,laws,levels,bridge,e,prepare supply U,none⟩

/-- No calibration task or preselected gauge is used. -/
theorem rankSparse (front : FrontTask) (rooms : RoomTask) (trace : TraceTask)
    (pick : ForRooms sparse) : RankLowerIndependentRationalProp ∧ RankLowerRationalProp := by
  suffices independent : RankLowerIndependentRationalProp from
    ⟨independent,lowerOfIndependent independent⟩
  apply independentOfSeed
  intro A B h k hk ord
  obtain ⟨U,eq,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A,B,h⟩
  have hU : BridgeLowerMega.HasOrder U.E.a U.E.b k := by rw [eq]; exact ord
  obtain ⟨ev,up,supply,stage,law,pp,price⟩ := front
  have data := realizeRoom law rooms hk (rampOfOrder trace (E := U.E) hU) (prepare supply U)
  obtain ⟨D,dc,dense,trim,monster,tor,sc,Ps,reg,Y,K,G,R,F,r,
    book,sep,input,full,haar,trc,ready,unit,fixed,tapes,same,good⟩ := data
  have fam := sparsePoints (@pick ev up U laws levels bridge k hk D dc dense trim monster
    tor sc Ps reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good)
  rw [eq] at fam
  exact fam

section
open SeedEcTower (divFilter)
open SeedC03.Sheet (Arr)
open MegaC14C15.Mix (Frame)
open SpineP677.P709 (MarkerTransfer)
open scoped Classical
variable [T.Bridge] {M : Mix T W a}

/-- A finite set of frame and width pairs. Only the indicated outputs
    initiate tests. Inputs and intermediate frames remain unrestricted. -/
abbrev Blocks (a : ℕ) := Finset (Frame a × HMat ℕ)

def patches [Coh.Coords W] (S : Blocks a) (N : Mix T W a) : Prop :=
  (∀ {b Q d m c}, (b,Q) ∈ S → Frame.Fits b Q d → LitMult.Good (gauge T.E) d m c →
    ¬ (m =ᶠ[divFilter] 0) → (stationary T d m → c < 0) →
    W.Integral (N.obj b (Q - d)) ((W.place none).shift c (N.obj b Q)) (N.mult b Q d m)) ∧
  (∀ {b Q d e m n}, (b,Q) ∈ S → Frame.Fits b Q d → b.Fits (Q - d) e →
    LitMult.Adm (gauge T.E) d m → LitMult.Adm (gauge T.E) e n →
    ¬ (stationary T d m ∧ stationary T e n) →
    N.mult b Q (d + e) (m * n) = Arr.comp (N.mult b Q d m) (N.mult b (Q - d) e n)) ∧
  (∀ {b Q d m n}, (b,Q) ∈ S → Frame.Fits b Q d → LitMult.Adm (gauge T.E) d m →
    LitMult.Adm (gauge T.E) d n →
    ¬ (stationary T d m ∧ stationary T d n) →
    N.mult b Q d (m + n) = N.mult b Q d m + N.mult b Q d n) ∧
  (∀ {b Q R d m s}, (b,Q) ∈ S → Frame.Fits b Q d → b.Fits R d →
    LitMult.Adm (gauge T.E) d m → s ∈ T.H (R - Q) → ¬ stationary T d m → ¬ (R-Q).On b.mark →
    Arr.comp (W.η.arr ((N.pen b).map Q R s)) (N.mult b Q d m) =
      Arr.comp (N.mult b R d m) (W.η.arr ((N.pen b).map (Q-d) (R-d) s))) ∧
  (∀ {b c Q R d e m n}, (b,Q) ∈ S → Frame.Apart b c → b.Fits Q d → c.Fits R e →
    LitMult.Adm (gauge T.E) d m → LitMult.Adm (gauge T.E) e n →
    ¬ (stationary T d m ∧ stationary T e n) →
    N.mult (b ⊔ c) (Q + R) (d + e) (m * n) = N.mult b Q d m * N.mult c R e n) ∧
  (∀ {b Q}, (b,Q) ∈ S → Mix.Frame.OK b Q → b.slots = ∅ →
    Transport.TransferAt N (gauge T.E) b Q)

theorem stabilize {ι : Type*} (U : Ultrafilter ι) {Y : Type*} (f : ι → Y)
    (small : (Set.range f).Finite) : ∃ y, ∀ᶠ i in U, f i = y := by
  have h : ∃ᶠ i in U, ∃ y ∈ Set.range f, f i = y :=
    Frequently.of_forall fun i => ⟨f i,⟨i,rfl⟩,rfl⟩
  obtain ⟨y,_,ok⟩ := (frequently_exists_finite small).mp h
  exact ⟨y,ok.eventually⟩

variable {ι : Type*} {U : Ultrafilter ι} {F : ι → Proposal M} {G : Proposal M}

def settles (U : Ultrafilter ι) (F : ι → Proposal M) (G : Proposal M) : Prop :=
  ∀ b Q d m, ∀ᶠ i in U, (extend M (F i)).mult b Q d m = (extend M G).mult b Q d m

theorem settle (U : Ultrafilter ι) (F : ι → Proposal M)
    (small : ∀ b A B m, (Set.range fun i => F i b A B m).Finite) :
    ∃ G : Proposal M, settles U F G := by
  choose G ok using fun b A B m => stabilize U (fun i => F i b A B m) (small b A B m)
  refine ⟨G,fun b Q d m => ?_⟩
  filter_upwards [ok b (Q-d) Q (representative m)] with i eq
  simp only [Mix.mult,extend,extendArrow,eq]

theorem takeWindow (st : settles U F G) {R : ℝ} {c : Fin a → ℚ}
    {x : Fin a → Coord → Option KB} {n : ℕ}
    (ok : ∀ᶠ j in U, window (extend M (F j)) R c x n) : window (extend M G) R c x n := by
  intro i
  have occ : ∃ᶠ j in U, ∃ m ∈ Finset.Icc n (2*n),
      CutAt (gauge T.E) (extend M (F j)) i R (c i) (x i) m := by
    apply Eventually.frequently
    filter_upwards [ok] with j hj
    obtain ⟨m,lo,hi,cut⟩ := hj i
    exact ⟨m,Finset.mem_Icc.mpr ⟨lo,hi⟩,cut⟩
  obtain ⟨m,hm,good⟩ := (frequently_exists_finset _).mp occ
  let p := post 0 i
  let Q := (m : ℚ) • p.ray (c i)
  let : Fintype Coord := ⟨{.X,.Y},fun d => by cases d <;> simp⟩
  have fixed := eventually_all.mpr (fun d : Coord =>
    st p.fr Q (d.width p.z 2) (d.ell T.E (gauge T.E) p.z (x i d) 2))
  obtain ⟨j,⟨V,reg,nz,cost,ker⟩,eq⟩ := (good.eventually.and fixed).exists
  exact ⟨m,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,V,reg,nz,cost,fun d => by
    unfold Mix.test Mix.short
    rw [← eq d]
    exact ker d⟩

variable [Coh.Coords W]

def covers (U : Ultrafilter ι) (F : ι → Proposal M) : Prop :=
  ∀ b Q, ∀ᶠ j in U, ∃ S, (b,Q) ∈ S ∧ patches S (extend M (F j))

theorem takeChecks (st : settles U F G) (ok : covers U F) : checks (extend M G) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b Q d m c hf good nz neg
    obtain ⟨j,⟨S,mem,p⟩,e⟩ := ((ok b Q).and (st b Q d m)).exists
    rw [← e]
    exact p.1 mem hf good nz neg
  · intro b Q d e m n hf hg am an gen
    obtain ⟨j,⟨S,mem,p⟩,x,y,z⟩ := ((ok b Q).and ((st b Q (d+e) (m*n)).and
      ((st b Q d m).and (st b (Q-d) e n)))).exists
    rw [← x,← y,← z]
    exact p.2.1 mem hf hg am an gen
  · intro b Q d m n hf am an gen
    obtain ⟨j,⟨S,mem,p⟩,x,y,z⟩ := ((ok b Q).and ((st b Q d (m+n)).and
      ((st b Q d m).and (st b Q d n)))).exists
    rw [← x,← y,← z]
    exact p.2.2.1 mem hf am an gen
  · intro b Q R d m s hf hg am hs gen out
    obtain ⟨j,⟨S,mem,p⟩,x,y⟩ := ((ok b Q).and ((st b Q d m).and (st b R d m))).exists
    rw [← x,← y]
    exact p.2.2.2.1 mem hf hg am hs gen out
  · intro b c Q R d e m n ap hf hg am an gen
    obtain ⟨j,⟨S,mem,p⟩,x,y,z⟩ := ((ok b Q).and ((st (b ⊔ c) (Q+R) (d+e) (m*n)).and
      ((st b Q d m).and (st c R e n)))).exists
    rw [← x,← y,← z]
    exact p.2.2.2.2.1 mem ap hf hg am an gen

theorem takeMarker (st : settles U F G) (ok : covers U F) :
    MarkerTransfer (extend M G) (gauge T.E) := by
  intro b Q hq he
  have tr : ∀ᶠ j in U, Transport.TransferAt (extend M (F j)) (gauge T.E) b Q := by
    filter_upwards [ok b Q] with j hj
    obtain ⟨S,mem,p⟩ := hj
    exact p.2.2.2.2.2 mem hq he
  constructor
  · intro α fi d m e t hf am hg atest cmp
    have fixed := eventually_all.mpr fun i => st b Q (e i) (t i)
    obtain ⟨j,p,x,y⟩ := (tr.and ((st b Q d m).and fixed)).exists
    have h := p.im_le hf am hg atest cmp
    simp only [x,y] at h
    exact h
  · intro v r u hv hr hf
    obtain ⟨j,p,x⟩ := (tr.and (st b Q (r • v.sq)
      (LitMult.wall T.E (gauge T.E) .E v u.val r))).exists
    rw [Mix.wallMult,← x]
    exact p.wall_mono u hv hr hf
  · intro p h S α fi d m e t hp hh hf am hg atest cmp
    have fixed := eventually_all.mpr fun i => st b Q (e i) (t i)
    obtain ⟨j,u,x,y⟩ := (tr.and ((st b Q d m).and fixed)).exists
    have le := u.im_le_at hp hh hf am hg atest cmp
    simp only [Mix.redMult,x,y] at le
    exact le
  · intro p h v r u hp hh hv hr hf
    obtain ⟨j,tran,x⟩ := (tr.and (st b Q (r • v.sq)
      (LitMult.wall T.E (gauge T.E) .E v u.val r))).exists
    rw [Mix.redMult,← x]
    exact tran.wall_red_mono u hp hh hv hr hf

/-- No joint object or infinite sequence of cuts on a single action
    is required. The palette can vary with the arrow being requested. -/
def plans (M : Mix T W a) : Prop :=
  ∃ (B : ℕ) (X : Finset (ℝ × (Fin a → ℚ) × (Fin a → Coord → Option KB)))
    (F : Blocks a × ℕ → Proposal M),
    (∀ b A C m, (Set.range fun j => F j b A C m).Finite) ∧
    ∀ j, patches j.1 (extend M (F j)) ∧
      ∃ y ∈ X, pricesAt y.1 y.2.1 y.2.2 ∧
        ∀ n, B ≤ n → n ≤ j.2 → window (extend M (F j)) y.1 y.2.1 y.2.2 n

theorem paste (p : plans M) :
    ∃ G : Proposal M, checks (extend M G) ∧ MarkerTransfer (extend M G) (gauge T.E) ∧
      Endpoint.W32.Supported (gauge T.E) (extend M G) := by
  obtain ⟨B,X,F,small,test⟩ := p
  obtain ⟨V,lim⟩ := Ultrafilter.exists_le (atTop : Filter (Blocks a × ℕ))
  obtain ⟨L,st⟩ := settle V F small
  have cv : covers V F := by
    intro b Q
    filter_upwards [(eventually_ge_atTop (({(b,Q)} : Blocks a),0)).filter_mono lim] with j hj
    exact ⟨j.1,hj.1 (Finset.mem_singleton_self _),(test j).1⟩
  refine ⟨L,takeChecks st cv,takeMarker st cv,?_⟩
  have freq := Frequently.of_forall (f := (V : Filter (Blocks a × ℕ))) (fun j => (test j).2)
  obtain ⟨⟨R,c,x⟩,_,often⟩ := (frequently_exists_finset X).mp freq
  obtain ⟨_,⟨pos,big,rat⟩,_⟩ := often.exists
  refine ⟨R,pos,fun i => ⟨c i,big i,x i,rat i,?_⟩⟩
  filter_upwards [eventually_ge_atTop B] with n hn
  have ev : ∀ᶠ j in V, window (extend M (F j)) R c x n := by
    filter_upwards [often.eventually,
      (eventually_ge_atTop ((∅ : Blocks a),n)).filter_mono lim] with j row hj
    exact row.2 n hn hj.2
  exact takeWindow st ev i

end

def localData (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  prices T a ∧ ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (M : Mix T D a),
    geometry h M ∧ plans M

theorem realizeLocal (job : ForRooms localData) : ForRooms atTarget := by
  intro ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨pr,D,co,tc,scaled,rc,h,M,⟨sat,bk,lin,k,ml,ll,me,aux,cp⟩,plan⟩ :=
    @job ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  have cfg := P709.finalOfInput input hn sat bk lin
  obtain ⟨L,ok,mark,s⟩ := paste plan
  have j := buildAt L cfg pr k ml ll me aux cp ok mark
  exact ⟨D,co,tc,scaled,rc,_,_,j,s⟩

theorem localSteps (job : ForRooms localData) : CalibrationTask ∧ AlignedStep ∧ RowStep :=
  let hitAll : ForRooms atTarget := realizeLocal job
  ⟨calibrate hitAll,align hitAll,AlignedStep.toRows (align hitAll)⟩

theorem rankLocal (front : FrontTask) (rooms : RoomTask) (trace : TraceTask)
    (job : ForRooms localData) : RankLowerIndependentRationalProp ∧ RankLowerRationalProp :=
  rankOfChosen front rooms (localSteps job).1 trace (localSteps job).2.2

section
open SeedEcTower (divFilter)
open SeedC03.Sheet (Arr Ob Cut)
open SeedC03.HeckeWeil.AR (len)
open S3MixV5Bridge.Costs (scalarGood emptyFits)
open scoped Classical

def codeAt (s : Set ℕ) (D : ℕ) : ℕ :=
  (Fintype.equivFin (Fin D → Bool) (fun i => decide (i.val ∈ s))).val


theorem bitBound (s : Set ℕ) (D : ℕ) : codeAt s D < 2 ^ D := by
  unfold codeAt
  exact lt_of_lt_of_eq (Fin.isLt _) (by simp)

theorem apartCodes {s t : Set ℕ} (ne : s ≠ t) :
    ∀ᶠ D in divFilter, (codeAt s D : KB) - codeAt t D ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := not_forall.mp (fun h => ne (Set.ext h))
  filter_upwards [(eventually_gt_atTop i).filter_mono divFilter.le_atTop] with D hD
  intro e
  have eq : codeAt s D = codeAt t D := by exact_mod_cast sub_eq_zero.mp e
  unfold codeAt at eq
  have q := congrFun ((Fintype.equivFin (Fin D → Bool)).injective (Fin.ext eq)) ⟨i,hD⟩
  exact hi (by simpa using q)

open S3MixV5Bridge.Costs (Control bounded boundOfAdm refineGauge)
variable [T.Bridge] {q : ℕ} {gs : GaugeSpec T.E} {p : KB → ℝ}

def pickBit (p : KB → ℝ) (n d : ℕ) : ℕ :=
  if p ((n : KB) * (↑(2*d) : KB)) ≤ p ((n : KB) * (↑(2*d+1) : KB)) then 2*d+1 else 2*d

theorem bit_near (n d : ℕ) : 2*d ≤ pickBit p n d ∧ pickBit p n d ≤ 2*d+1 := by
  unfold pickBit
  split <;> omega

/-- Reserve one bit for a large observation and the others for separation. -/
theorem bitPrice (ctl : Control T q gs p) (n d : ℕ) :
    p (n : KB) ≤ 16 * p ((n : KB) * (pickBit p n d : KB)) := by
  have v := (ctl.ops ((n : KB) * (↑(2*d+1) : KB)) ((n : KB) * (↑(2*d) : KB))).2
  have e : (n : KB) * (↑(2*d+1) : KB) - n * (↑(2*d) : KB) = (n : KB) := by
    push_cast
    ring
  rw [e] at v
  unfold pickBit
  split
  · rename_i h
    rwa [max_eq_left h] at v
  · rename_i h
    rwa [max_eq_right (le_of_not_ge h)] at v

theorem seqFamily (ctl : Control T q gs p) :
    ∃ f : Set ℕ → LitMult T.E,
      (∀ s, f s 0 = 0 ∧ LitMult.Good (gauge T.E) 0 (f s) (64 * Real.log 2) ∧
        ∀ᶠ D : ℕ in divFilter, (D : ℝ)^4 ≤ 16 * p (atO (f s D))) ∧
      ∀ s t, s ≠ t → ∀ᶠ D in divFilter, f s D ≠ f t D := by
  let n := fun D : ℕ => if h : 0 < D then (ctl.large h).choose else 0
  let k := fun s D => pickBit p (n D) (codeAt s D)
  let sc := fun (v : ℕ → ℕ) => (fun D => (v D : KB) • (1 : (Ec.world T.E).Fn))
  let f := fun s => sc n * sc (k s)
  have high (D : ℕ) (hd : 0 < D) : (D : ℝ)^4 ≤ p (n D) := by
    simpa only [n,dite_eq_left hd] using (ctl.large hd).choose_spec.2
  have val (s D) : atO (f s D) = (n D : KB) * (k s D : KB) := by
    change ((n D : KB) * 1) * ((k s D : KB) * 1) = _
    simp
  refine ⟨f,fun s => ⟨by simp [f,sc,n],?_,?_⟩,?_⟩
  · have left : S3VerbatimGauge.Good 0 (sc n) (32 * Real.log 2) := by
      apply scalarGood
      intro D hd
      simpa only [n,dite_eq_left hd] using (ctl.large hd).choose_spec.1
    have right : S3VerbatimGauge.Good 0 (sc (k s)) (32 * Real.log 2) := by
      apply scalarGood
      intro D hd
      have b : k s D ≤ 2^(D+1) := by
        have := (bit_near (p := p) (n D) (codeAt s D)).2
        have := bitBound s D
        unfold k
        rw [pow_succ]
        omega
      exact b.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
    apply (S3VerbatimGauge.gauge_good_iff ..).mpr
    have pair := left.mul right
    rw [zero_add,show 32 * Real.log 2 + 32 * Real.log 2 = 64 * Real.log 2 by ring] at pair
    exact pair
  · filter_upwards [divFilter.eventually_pos] with D hd
    rw [val]
    exact (high D hd).trans (bitPrice ctl _ _)
  intro s t ne
  obtain ⟨B,big⟩ := exists_nat_gt (p 0)
  filter_upwards [apartCodes ne,divFilter.eventually_pos,
    (eventually_gt_atTop B).filter_mono divFilter.le_atTop] with D apart hd hB
  have nz : (n D : KB) ≠ 0 := by
    intro eq
    have h := high D hd
    rw [eq] at h
    have l : (B:ℝ) ≤ (D:ℝ)^4 := by exact_mod_cast hB.le.trans (Nat.le_self_pow (by decide : 4 ≠ 0) D)
    exact big.not_ge (l.trans h)
  intro same
  have he := congrArg atO same
  rw [val,val] at he
  have eq : k s D = k t D := by exact_mod_cast mul_left_cancel₀ nz he
  have hs := bit_near (p := p) (n D) (codeAt s D)
  have ht := bit_near (p := p) (n D) (codeAt t D)
  unfold k at eq
  exact apart (sub_eq_zero.mpr (congrArg Nat.cast (by omega : codeAt s D = codeAt t D)))

variable [T.Laws] [T.Levels] [Coh.Coords W] {h : HorizontalData W T.E} {M : Mix T W a}

/-- Every zero width section at positive level is a scalar. -/
theorem atZero (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {D : ℕ} (hd : 0 < D)
    {x : (Ec.world T.E).Fn} (hx : x ∈ (Ec.dLine T.E D 0).sects) :
    ∃ z : KB, x = z • (1 : (Ec.world T.E).Fn) := by
  have h0 : (D^2 • (0 : HMat ℕ)).Standard True SeedEcTower.color := by
    rw [smul_zero]
    exact .zero
  obtain ⟨c,hc⟩ := T.mem_H_zero.mp (T.level_le D 0 (T.ofLevel_mem hd h0 x))
  have e := T.levelSection_ofLevel hd h0 hx
  rw [← hc,Algebra.algebraMap_eq_smul_one,map_smul,T.levelSection_one hd] at e
  exact ⟨c,e.symm⟩


theorem separateUnit {m n : LitMult T.E} (u : M.obj ⊥ 0 = 1)
    (one : M.mult ⊥ 0 0 1 = (W.η.ob (M.obj ⊥ 0)).id)
    (add : M.mult ⊥ 0 0 ((m-n)+n) = M.mult ⊥ 0 0 (m-n) + M.mult ⊥ 0 0 n)
    (tr : Transport.TransferAt M (gauge T.E) ⊥ 0)
    (diff : LitMult.Adm (gauge T.E) 0 (m-n))
    (ne : ∀ᶠ D in divFilter, m D ≠ n D) : M.mult ⊥ 0 0 m ≠ M.mult ⊥ 0 0 n := by
  intro eq
  have fit := emptyFits a
  have single : LitMult.Adm (gauge T.E) 0 1 :=
    ⟨0,(S3VerbatimGauge.gauge_good_iff ..).mpr S3VerbatimGauge.Good.one⟩
  have zero : M.mult ⊥ 0 0 (m-n) = (W.η.ob (M.obj ⊥ (0-0))).zero (W.η.ob (M.obj ⊥ 0)) := by
    rw [sub_add_cancel,eq] at add
    have ty := M.act_typed ⊥ (0-0) 0 (m-n)
    refine Arr.ext ty.1 ty.2 fun x => ?_
    have ev := congrArg (fun z : W.G.Arr => z.run x) add
    unfold Mix.mult at ev
    rw [Arr.add_apply (ty.par (M.act_typed ⊥ (0-0) 0 n)) x] at ev
    rw [Ob.zero_apply]
    exact (add_right_cancel (ev.symm.trans (zero_add _).symm))
  have img (A : HMat ℕ) : LitMult.ImgLE A 0 (1 : LitMult T.E)
      (fun _ : Unit => 0) (fun _ => m-n) := by
    obtain ⟨_,good⟩ := diff
    filter_upwards [ne,divFilter.eventually_pos,good.mem] with D nz hd mem
    obtain ⟨r,eqr⟩ := atZero T hd mem
    have hr : r ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at eqr
      exact nz (sub_eq_zero.mp eqr)
    intro f hf
    refine ⟨fun _ => r⁻¹ • f,fun _ => (Ec.dLine T.E D (A-0)).sects.smul_of_tower_mem _ hf,?_⟩
    simp only [Finset.univ_unique,Finset.sum_singleton,Pi.one_apply,eqr,
      smul_mul_assoc,one_mul,smul_inv_smul₀ hr]
  have inc := tr.im_le fit single (fun _ : Unit => fit) (fun _ => diff) (img _)
  have le := inc.trans (Finset.sup_le (fun _ _ => le_refl (M.mult ⊥ 0 0 (m-n)).im))
  rw [one,zero,Ob.im_id,Ob.im_zero,u] at le
  have unit : W.η.ob 1 = 1 := by
    simpa only [(W.place none).zero] using ((W.place none).isLine 0).eta
  have rank : (W.η.ob 1).rk = 0 := by
    change len (W.η.ob 1).full = 0
    rw [le_bot_iff.mp le,Cut.len_bot]
  rw [unit,Ob.rk_one] at rank
  exact one_ne_zero rank


theorem apartActions (j : JointAt P (gauge T.E) h M) {m n : LitMult T.E}
    (sm : LitMult.Adm (gauge T.E) 0 m) (sn : LitMult.Adm (gauge T.E) 0 n)
    (ne : ∀ᶠ D in divFilter, m D ≠ n D) : h.act 0 0 m ≠ h.act 0 0 n := by
  have fit := emptyFits a
  have diff := j.2.2.2.2.2.1.difference sm sn
  have tr := j.2.2.1
  have atUnit : Transport.TransferAt M (gauge T.E) ⊥ 0 :=
    ⟨tr.im_le,tr.wall_mono,tr.im_le_at,tr.wall_red_mono⟩
  have sep := separateUnit j.1.unit (j.1.mult_one fit.ok)
    (j.1.mult_add fit diff sn) atUnit diff ne
  rwa [j.1.mult_marker fit rfl sm,j.1.mult_marker fit rfl sn,sub_zero] at sep

/-- Inspection of the first block alone, before either jointness or
    support. The fresh arrows must come from the proposal itself. -/
theorem firstBlock (laws : Mix.Laws M) (F : Proposal M) {S : Blocks a}
    (mem : (⊥,0) ∈ S) (pa : patches S (extend M F)) {m n : LitMult T.E}
    (sm : LitMult.Good (gauge T.E) 0 m (64 * Real.log 2))
    (sn : LitMult.Good (gauge T.E) 0 n (64 * Real.log 2))
    (nm : ¬ stationary T 0 m) (nn : ¬ stationary T 0 n)
    (ne : ∀ᶠ D in divFilter, m D ≠ n D) :
    (F ⊥ 0 0 (representative m)).val ≠ (F ⊥ 0 0 (representative n)).val := by
  have fit := emptyFits a
  have diff : LitMult.Adm (gauge T.E) 0 (m-n) := ⟨_,(S3VerbatimGauge.gauge_good_iff ..).mpr
    (((S3VerbatimGauge.gauge_good_iff ..).mp sm).sub ((S3VerbatimGauge.gauge_good_iff ..).mp sn))⟩
  have add := pa.2.2.1 mem fit diff ⟨_,sn⟩ (fun h => nn h.2)
  have tr := pa.2.2.2.2.2 mem fit.ok rfl
  have sep := separateUnit (M := extend M F) laws.unit (genuine_one F laws fit.ok) add tr diff ne
  have act (t : LitMult T.E) (nt : ¬ stationary T 0 t) :
      (extend M F).mult ⊥ 0 0 t = (F ⊥ 0 0 (representative t)).val := by
    have ns : ¬ stationary T 0 (representative t) := by
      rintro ⟨v,hv,e⟩
      exact nt ⟨v,hv,e.trans (representative_eq t).symm⟩
    simp only [Mix.mult,extend,extendArrow,sub_zero,dite_eq_right ns]
  rwa [act m nm,act n nn] at sep

omit [Coh.Coords W] [T.Laws] [T.Levels] [T.Bridge] in
theorem tooLarge {m n : LitMult T.E}
    (high : ∀ᶠ D : ℕ in divFilter, (D : ℝ)^4 ≤ 16 * p (atO (m D))) (low : bounded p n) :
    ∀ᶠ D in divFilter, m D ≠ n D := by
  obtain ⟨C,ev⟩ := low
  obtain ⟨B,hB⟩ := exists_nat_gt (16 * C)
  filter_upwards [high,ev,(eventually_gt_atTop B).filter_mono divFilter.le_atTop] with D h l b
  intro same
  rw [same] at h
  have pos : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt b
  have lt : 16 * C < (D : ℝ)^2 := hB.trans_le (by exact_mod_cast
    (b.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) D)))
  have big := mul_lt_mul_of_pos_right lt (sq_pos_of_pos pos)
  rw [← pow_add] at big
  exact big.not_ge (h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left l (by norm_num)))

/-- One fixed fibre of the calibrated horizontal map forces new arrows
    on every system at the prescribed gauge. The coefficient category,
    good primes and even the number of rows can change. -/
def freshFamily (T : Tower) [T.Bridge] {D : Coh} [Coh.Coords D] (g : GaugeSpec T.E)
    (hd : HorizontalData D T.E) : Prop :=
  ∃ f : Set ℕ → LitMult T.E,
    (∀ s, LitMult.Good (gauge T.E) 0 (f s) (64 * Real.log 2) ∧
      ¬ LitMult.Adm g 0 (f s) ∧ ¬ stationary T 0 (f s) ∧ hd.act 0 0 (f s) = hd.act 0 0 0) ∧
    (∀ {V : Coh} [Coh.Coords V] {b : ℕ} {N : Mix T V b}, Mix.Laws N → ∀ F : Proposal N,
      ∀ S, (⊥,0) ∈ S → patches S (extend N F) →
      Function.Injective (fun s => (F ⊥ 0 0 (representative (f s))).val)) ∧
    ∀ {V : Coh} [Coh.Coords V] {b : ℕ} {Ps : GoodSet} {k : HorizontalData V T.E} {N : Mix T V b},
      JointAt Ps (gauge T.E) k N →
      Function.Injective (fun s => k.act 0 0 (f s)) ∧
      ∀ s n, LitMult.Adm g 0 n → LitMult.Adm (gauge T.E) 0 n → k.act 0 0 (f s) ≠ k.act 0 0 n

theorem fresh (ctl : Control T q gs p) (hd : HorizontalData W T.E) :
    freshFamily T (refineGauge gs p) (Costs.horizontal p hd) := by
  obtain ⟨f,hf,ne⟩ := seqFamily ctl
  have ns (s) : ¬ stationary T 0 (f s) := by
    rintro ⟨u,hu,e⟩
    obtain ⟨_,v⟩ := (tooLarge (hf s).2.2 (Costs.bounded_same (Costs.bounded_base hu) e)).exists
    exact v rfl
  refine ⟨f,fun s => ?_,?_,?_⟩
  · obtain ⟨zero,good,high⟩ := hf s
    have out : ¬ bounded p (f s) := fun low => (tooLarge high low).exists.elim fun _ e => e rfl
    refine ⟨good,fun ad => out (boundOfAdm ad),ns s,?_⟩
    rw [Costs.horizontal_act,ite_eq_right out,zero,Costs.horizontal_act]
    split <;> rfl
  · intro V cv b N laws F S mem pa s t e
    by_contra diff
    exact firstBlock laws F mem pa (hf s).2.1 (hf t).2.1 (ns s) (ns t) (ne s t diff) e
  intro V cv b Ps k N j
  have ok (s) : LitMult.Adm (gauge T.E) 0 (f s) := ⟨_,(hf s).2.1⟩
  refine ⟨fun s t e => Classical.byContradiction fun u => apartActions j (ok s) (ok t) (ne s t u) e,?_⟩
  intro s n old cur
  exact apartActions j (ok s) cur (tooLarge (hf s).2.2 (boundOfAdm old))

end

section
open S3MixV5Bridge.Costs (control initial_joint adapted)

/-- Even an arbitrary countable list depending on the old arrow misses
    a required value. Reuse of every common zero width input is allowed. -/
theorem outside [T.Bridge] [Coh.Coords W] {g : GaugeSpec T.E}
    {hd : HorizontalData W T.E} (fam : freshFamily T g hd)
    {V : Coh} [Coh.Coords V] {k : HorizontalData V T.E} {N : Mix T V a}
    (j : JointAt P (gauge T.E) k N) (choices : W.G.Arr → Set V.G.Arr)
    (size : (choices (hd.act 0 0 0)).Countable) :
    ∃ m, LitMult.Good (gauge T.E) 0 m (64 * Real.log 2) ∧
      ¬ LitMult.Adm g 0 m ∧ ¬ stationary T 0 m ∧
      k.act 0 0 m ∉ choices (hd.act 0 0 m) ∧
      ∀ n, LitMult.Adm g 0 n → LitMult.Adm (gauge T.E) 0 n → k.act 0 0 m ≠ k.act 0 0 n := by
  obtain ⟨f,adm,_,law⟩ := fam
  obtain ⟨inj,no⟩ := law j
  let A := choices (hd.act 0 0 0)
  have miss : ∃ s, k.act 0 0 (f s) ∉ A := by
    by_contra! all
    let u : Set ℕ → A := fun s => ⟨_,all s⟩
    obtain ⟨v,hv⟩ := size
    exact Function.cantor_injective (v ∘ u) (hv.comp (fun _ _ e => inj (congrArg Subtype.val e)))
  obtain ⟨s,hs⟩ := miss
  obtain ⟨good,ng,nst,old⟩ := adm s
  exact ⟨f s,good,ng,nst,by rw [old]; exact hs,no s⟩

def expanded (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (g : GaugeSpec T.E) (h : HorizontalData D T.E) (M : Mix T D a),
    JointAt P g h M ∧ MixV5.Copies (MixV5.pull M) ∧ freshFamily T g h

theorem expand [T.Laws] [T.Levels] [T.Bridge] (src : P709.Joint T P a) :
    expanded T P a := by
  obtain ⟨D,co,dt,ds,dr,g,h,M,j⟩ := src
  obtain ⟨p,ctl⟩ := control T a g
  have out := initial_joint (adapted j.1 p ctl j)
  exact ⟨D,co,dt,ds,dr,_,_,_,out,MixV5.pull_copies _ out.2.2.2.1,fresh ctl h⟩

theorem calibration_iff_expanded : CalibrationTask ↔ ForRooms expanded := by
  rw [P709.calibration_iff_joint]
  constructor
  · intro cal ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
    exact expand (@cal ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good)
  intro cal ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨Z,zc,zt,zs,zr,g,h,N,j,_⟩ :=
    @cal ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  exact ⟨Z,zc,zt,zs,zr,g,h,N,j⟩

/-- Exact cost of dispensing with the calibration input altogether. -/
theorem exactTarget : ForRooms atTarget ↔ CalibrationTask ∧ AlignedStep := by
  refine ⟨fun pick => ⟨calibrate pick,align pick⟩,?_⟩
  rintro ⟨cal,step⟩ ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  have pick : ForRooms expanded := calibration_iff_expanded.mp cal
  obtain ⟨Z,zc,zt,zs,zr,g,h,N,j,cp,_⟩ :=
    @pick ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
  exact target_iff.mpr (@step ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps
    reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good
      ⟨Z,zc,zt,zs,zr,g,h,N,j,cp⟩)

end

/-- A necessary condition on any first block, without a calibration,
    a horizontal system, row support, or even other blocks. -/
theorem unitRange [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W] {M : Mix T W a}
    (laws : Mix.Laws M) (F : Proposal M) {S : Blocks a}
    (mem : (⊥,0) ∈ S) (pa : patches S (extend M F)) {A : Set W.G.Arr} (ca : A.Countable) :
    ∃ m, LitMult.Good (gauge T.E) 0 m (64 * Real.log 2) ∧ ¬ stationary T 0 m ∧
      (F ⊥ 0 0 (representative m)).val ∉ A := by
  obtain ⟨p,ctl⟩ := Costs.control T a (gauge T.E)
  obtain ⟨f,hf,ne⟩ := seqFamily ctl
  have ns (s) : ¬ stationary T 0 (f s) := by
    rintro ⟨u,hu,e⟩
    obtain ⟨_,v⟩ := (tooLarge (hf s).2.2 (Costs.bounded_same (Costs.bounded_base hu) e)).exists
    exact v rfl
  by_contra! all
  let z : Set ℕ → A := fun s => ⟨_,all _ (hf s).2.1 (ns s)⟩
  obtain ⟨v,hv⟩ := ca
  apply Function.cantor_injective (v ∘ z)
  intro s t e
  by_contra diff
  exact firstBlock laws F mem pa (hf s).2.1 (hf t).2.1 (ns s) (ns t) (ne s t diff)
    (congrArg (fun y : A => y.val) (hv e))

/-- Retain the weaker input of the original step. Only existence of
    unpriced geometry is extracted from the supplied encoding. -/
def localWhenAvailable (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  available T P a → localData T P a

theorem stepsWhenAvailable (job : ForRooms localWhenAvailable) : AlignedStep ∧ RowStep := by
  suffices yes : AlignedStep from ⟨yes,AlignedStep.toRows yes⟩
  intro ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good src
  obtain ⟨pr,D,co,tc,scaled,rc,h,M,⟨sat,bk,lin,k,ml,ll,me,aux,cp⟩,plan⟩ :=
    @job ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good (availableOfEncoded src)
  have cfg := P709.finalOfInput input hn sat bk lin
  obtain ⟨L,ok,mark,s⟩ := paste plan
  have j := buildAt L cfg pr k ml ll me aux cp ok mark
  exact (atRows j s).1

theorem rankLocalAligned (front : FrontTask) (rooms : RoomTask) (trace : TraceTask)
    (job : ForRooms localData) : RankLowerIndependentRationalProp ∧ RankLowerRationalProp :=
  rankOfAligned front rooms (localSteps job).1 trace (localSteps job).2.1

end Conjectures.Bsd.S3RowGauge
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/Knit and ProdDefs.
   Choose the split at a grid point and use uniqueness to recover both inputs. -/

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

def uncurryBox {α : Sort*} (D E : Set (HMat ℕ)) (a : HMat ℕ → HMat ℕ → α) (w : HMat ℕ) : α :=
  let h := Classical.epsilon (fun p : HMat ℕ × HMat ℕ => p.1 ∈ D ∧ p.2 ∈ E ∧ p.1+p.2 = w)
  a h.1 h.2

namespace Knits
variable (h : Knits S U D E X Y)
include h

theorem uncurry_obj (hu : u ∈ D) (hv : v ∈ E) :
    uncurryBox D E (fun a b => (X b).obj a) (u+v) = (X v).obj u := by
  let p := fun q : HMat ℕ × HMat ℕ => q.1 ∈ D ∧ q.2 ∈ E ∧ q.1+q.2 = u+v
  let q := Classical.epsilon p
  have hq : p q := Classical.epsilon_spec (show ∃ q, p q from ⟨(u,v),hu,hv,rfl⟩)
  have k := split_unique ((h.widths_left hv).width hq.1).on
    ((h.widths_right hu).width hq.2.1).on ((h.widths_left hv).width hu).on
    ((h.widths_right hu).width hv).on h.disjoint hq.2.2
  change (X q.2).obj q.1 = _
  rw [k.1, k.2]

variable [T.Laws]

set_option maxHeartbeats 1200000 in
theorem model :
    ∃ K : Pen T C, K.supp = S ∪ U ∧ K.dom = PenExt.boxDom D E ∧ K.Act ∧ Slices K D E X Y := by
  let Z := uncurryBox D E (fun a b => (X b).obj a)
  have harrow (w w' : HMat ℕ) :
      ∃ g : T.A →+ C.arrows (Z w) (Z w'),
        ∀ u u' v v', u ∈ D → u' ∈ D → v ∈ E → v' ∈ E → w = u+v → w' = u'+v' →
          ∀ s ∈ T.H (u'-u), ∀ t ∈ T.H (v'-v),
            (g (s*t)).val = (Arr.comp ((Y u').map v v' t) ((X v).map u u' s)).run := by
    by_cases hw : w ∈ PenExt.boxDom D E ∧ w' ∈ PenExt.boxDom D E
    · obtain ⟨⟨a,ha,b,hb,rfl⟩,⟨a',ha',b',hb',rfl⟩⟩ := hw
      obtain ⟨g,hg⟩ := h.arrow ha ha' hb hb' (h.uncurry_obj ha hb) (h.uncurry_obj ha' hb')
      refine ⟨g, ?_⟩
      intro u u' v v' hu hu' hv hv' e e'
      have wu := h.widths_left hb
      have wv := h.widths_right ha
      obtain ⟨rfl,rfl⟩ := split_unique (wu.width ha).on (wv.width hb).on
        (wu.width hu).on (wv.width hv).on h.disjoint e
      obtain ⟨rfl,rfl⟩ := split_unique (wu.width ha').on (wv.width hb').on
        (wu.width hu').on (wv.width hv').on h.disjoint e'
      exact hg
    · exact ⟨0, by
        rintro u u' v v' hu hu' hv hv' rfl rfl
        exact False.elim (hw ⟨⟨_,hu,_,hv,rfl⟩,⟨_,hu',_,hv',rfl⟩⟩)⟩
  choose g hg using harrow
  let K : Pen T C :=
    { supp := S ∪ U
      dom := PenExt.boxDom D E
      obj := Z
      map := fun w w' s => ⟨Z w, Z w', (g w w' s).val, (g w w' s).property⟩
      map_on := fun _ _ _ => ⟨rfl,rfl⟩ }
  have obj {u v} (hu : u ∈ D) (hv : v ∈ E) : K.obj (u+v) = (X v).obj u :=
    h.uncurry_obj hu hv
  have mul {u u' v v'} (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E)
      {s t} (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
      K.map (u+v) (u'+v') (s*t) = Arr.comp ((Y u').map v v' t) ((X v).map u u' s) := by
    refine Arr.ext ?_ ?_ (fun x => DFunLike.congr_fun (hg _ _ _ _ _ _ hu hu' hv hv'
      rfl rfl _ hs _ ht) x)
    · rw [Pen.src_map, Arr.src_comp, Pen.src_map, obj hu hv]
    · rw [Pen.tgt_map, Arr.tgt_comp, Pen.tgt_map, obj hu' hv', h.obj hu' hv']
  have add (w w') (x y) :
      K.map w w' (x+y) = K.map w w' x + K.map w w' y := by
    refine Arr.ext rfl rfl fun a => ?_
    rw [Arr.add_apply (pen_par ..)]
    exact DFunLike.congr_fun (congrArg Subtype.val (map_add (g w w') x y)) a
  have sl : Slices K D E X Y := by
    refine ⟨fun hu hv => ⟨_,hu,_,hv,rfl⟩, obj,
      fun hu hv => (obj hu hv).trans (h.obj hu hv), ?_, ?_⟩
    · intro u u' v s hu hu' hv hs
      conv => lhs; rw [← mul_one s]
      rw [mul hu hu' hv hv hs (T.one_at v), (h.right hu').map_one (h.mem_right hu' hv),
        ← h.obj hu' hv, Arr.id_comp (Pen.tgt_map ..)]
    · intro u v v' t hu hv hv' ht
      conv => lhs; rw [← one_mul t]
      rw [mul hu hu hv hv' (T.one_at u) ht, (h.left hv).map_one (h.mem_left hu hv),
        h.obj hu hv, Arr.comp_id (Pen.src_map ..)]
  refine ⟨K, rfl, rfl, ⟨h.widths, ?_, fun _ _ _ _ => add .., ?_⟩, sl⟩
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    rw [sl.map_left hu hu hv (T.one_at u),
      (h.left hv).map_one (h.mem_left hu hv), obj hu hv]
  · rintro _ _ _ x y ⟨u,hu,v,hv,rfl⟩ ⟨u',hu',v',hv',rfl⟩ ⟨u'',hu'',v'',hv'',rfl⟩ hx hy
    have wu := h.widths_left hv
    have wv := h.widths_right hu
    rw [add_sub_add_comm] at hx hy
    induction x, hx using T.kunneth_induction
      ((wu.width hu').sub (wu.width hu)) ((wv.width hv').sub (wv.width hv)) h.disjoint with
    | add x y _ _ ih ih' => rw [add, Arr.comp_add _ (pen_par ..), ih, ih', mul_add, add]
    | mul s t hs ht =>
      induction y, hy using T.kunneth_induction
        ((wu.width hu'').sub (wu.width hu')) ((wv.width hv'').sub (wv.width hv')) h.disjoint with
      | add x y _ _ ih ih' => rw [add, Arr.add_comp (pen_par ..) _, ih, ih', add_mul, add]
      | mul s' t' hs' ht' =>
        rw [mul hu hu' hv hv' hs ht, mul hu' hu'' hv' hv'' hs' ht',
          mul_mul_mul_comm s' t' s t,
          mul hu hu'' hv hv'' (T.comp_mem hs' hs) (T.comp_mem ht' ht),
          Arr.comp_assoc, ← Arr.comp_assoc ((X v').map ..),
          ← h.square hu' hu'' hv hv' hs' ht,
          Arr.comp_assoc ((Y u'').map v v' t),
          (h.left hv).map_comp (h.mem_left hu hv)
            (h.mem_left hu' hv) (h.mem_left hu'' hv) hs hs',
          ← Arr.comp_assoc,
          (h.right hu'').map_comp (h.mem_right hu'' hv)
            (h.mem_right hu'' hv') (h.mem_right hu'' hv'') ht ht']

theorem spec : (knit S U D E X Y).Act ∧ Slices (knit S U D E X Y) D E X Y :=
  knit_spec S U D E X Y h.model

end Knits
end Conjectures.Bsd.S3V5C07ProdAct
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C07/B/Joint/Theory and C06/Marker.
   Recover each map by widening on the neutral domain. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08.CohExt (rVertexStrict marker nmarker)
open CohExt (ract ob_vertex_star arr_vertex_star)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT mul_add_arr)


variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {h : SeedEcTower.Color} {v : VMark T h W P}
  {y z : Finset ℕ}

theorem widen_map
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u))
    {u u'} (hu : u ∈ (marker W T z).dom) (hu' : u' ∈ (marker W T z).dom) (s) :
    (cohNIncl W).arr ((nmarker W T z).map u u' s) = (marker W T z).map u u' s := by
  simp only [nmarker, dite_eq_left (And.intro (hn hu) (hn hu'))]
  exact Arr.ext ((marker W T z).src_map ..).symm ((marker W T z).tgt_map ..).symm (fun _ => rfl)

theorem widen_obj
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u))
    {u} (hu : u ∈ (marker W T z).dom) :
    (cohNIncl W).ob ((nmarker W T z).obj u) = (marker W T z).obj u := by
  have e := congrArg Arr.src (widen_map hn hu hu 1)
  rw [(cohNIncl W).src_arr, Pen.src_map, Pen.src_map] at e
  exact e

theorem nmarker_act (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) :
    (nmarker W T z).Act where
  width := hm.width
  map_one {u} hu := by
    apply Narrow.widenArr_inj
    change (cohNIncl W).arr _ = (cohNIncl W).arr _
    rw [widen_map hn hu hu, hm.map_one hu, arr_idT, widen_obj hn hu]
  map_add {u v s t} hu hv hs ht := by
    apply Narrow.widenArr_inj
    change (cohNIncl W).arr _ = (cohNIncl W).arr _
    rw [arr_addT _ (pen_par ..), widen_map hn hu hv, widen_map hn hu hv, widen_map hn hu hv,
      hm.map_add hu hv hs ht]
  map_comp {u v w s t} hu hv hw hs ht := by
    apply Narrow.widenArr_inj
    change (cohNIncl W).arr _ = (cohNIncl W).arr _
    rw [arr_compT _ (by rw [Pen.tgt_map, Pen.src_map]), widen_map hn hu hv,
      widen_map hn hv hw, widen_map hn hu hw, hm.map_comp hu hv hw hs ht]

theorem marker_knits (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) :
    Knits v.V.supp (nmarker W T z).supp v.V.dom (nmarker W T z).dom
      (fun r => actR v.V (ract W P) ((nmarker W T z).obj r))
      (fun u => actL (nmarker W T z) (ract W P) (v.V.obj u)) where
  toMatch := matching (by change Disjoint v.V.supp z; rwa [hv.pd_supp])
  left _ := leftAct hf _
  right _ := rightAct (nmarker_act hm hn) _
  scalar {u r} hu hr a := by
    apply (rack W P).faithful
    · rw [Pen.src_map, Pen.src_map]; rfl
    · rw [Pen.tgt_map, Pen.tgt_map]; rfl
    intro i
    let L := rVertexStrict W P i
    change L.arr _ = L.arr _
    simp only [actR, actL]
    rw [arr_vertex_star, arr_vertex_star, arr_idT L, arr_idT (cohNIncl W),
      (hv.pd_linear hu a).2 i, widen_map hn hr hr, hm.map_sca hr a, widen_obj hn hr]
    exact tensor_scalar _ _ _

end Conjectures.Bsd.S3V5C07ProdAct
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/Action/Product and C07/B/Joint/Theory.
   Only members of the two domains enter the slice equalities. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08.CohExt (rVertexStrict marker nmarker)
open CohExt (ract ob_vertex_star arr_vertex_star)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT mul_add_arr)


section
variable {T : Tower} [T.Laws] {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]
  {F : Pen T (R W P)} {G : Pen T (cohN W)}

theorem product_of_knits
    (hk : Knits F.supp G.supp F.dom G.dom
      (fun r => actR F (ract W P) (G.obj r)) (fun u => actL G (ract W P) (F.obj u))) :
    ProductAct (prodAct F G (ract W P)) F G (ract W P) := by
  let K := boxAct F G (ract W P)
  have act : K.Act := hk.spec.1
  have sl : Slices K F.dom G.dom
      (fun r => actR F (ract W P) (G.obj r)) (fun u => actL G (ract W P) (F.obj u)) :=
    hk.spec.2
  refine ⟨⟨rfl,hk.disjoint, ?_, ?_, ?_⟩,rfl⟩
  · intro u v hu hv
    exact ⟨act.width (sl.mem hu hv),_,sl.mem hu hv,le_rfl⟩
  · intro u v hu hv
    exact ((up_eqOn K).obj (sl.mem hu hv)).trans (sl.obj_left hu hv)
  · intro u u' v v' s t hu hu' hv hv' hs ht
    have hst : s*t ∈ T.H (u'+v'-(u+v)) := by rw [add_sub_add_comm]; exact T.mul_mem hs ht
    refine ((up_eqOn K).map (sl.mem hu hv) (sl.mem hu' hv') hst).trans ?_
    rw [mul_comm, ← act.map_comp (sl.mem hu hv) (sl.mem hu' hv) (sl.mem hu' hv')
      (s := s) (t := t) (by simpa using hs) (by simpa using ht),
      sl.map_left hu hu' hv hs, sl.map_right hu' hv hv' ht]
    exact right_after_left ..
end

variable {T : Tower} [T.CoreBridge] [T.Laws] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {h : SeedEcTower.Color} {v : VMark T h W P}
  {y z : Finset ℕ}

theorem joint_product (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) :
    ProductAct (joint v z) v.V (nmarker W T z) (ract W P) :=
  product_of_knits (marker_knits hv hf hd hm hn)

theorem vertex_product (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) (i : SlotV) :
    PenExt.Product (vertex v z i) (v.V.push (rVertexStrict W P i)) (marker W T z) := by
  have j := (joint_product hv hf hd hm hn).push (rVertexStrict W P i) (cohNIncl W)
    (ob_vertex_star W P i) (arr_vertex_star W P i)
  refine ⟨⟨j.supp, j.disjoint, fun hu hr => j.mem hu hr, ?_, ?_⟩,j.dom⟩
  · intro u r hu hr
    exact (j.obj hu hr).trans (congrArg (_ * ·) (widen_obj hn hr))
  · intro u u' r r' s t hu hu' hr hr' hs ht
    exact (j.map hu hu' hr hr' hs ht).trans (congrArg (_ * ·) (widen_map hn hr hr' t))

theorem slot_product (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) (B w) :
    PenExt.Product (slot v z B w) (v.vertical B w) (marker W T z) :=
  vertex_product hv hf hd hm hn (.slot B w)

end Conjectures.Bsd.S3V5C07ProdAct
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/B/VMark/Calibration, C07JointV5 and SpineFixed_07_Interfaces. -/

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/ProdDefs 122-162 and C06/Euler/Defs 92-97.
   The split grid carries the action and both slices before completion. -/
noncomputable section
namespace Conjectures.Bsd.S3CleanProduct
open SeedC03 (Sheet)
open SeedC03.Sheet RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open S3V5C07ProdAct (knit up)
open PenExt (tensR boxDom)
variable {T : Tower} {C : Sheet} {F G : Pen T C} [C.Tensor]

def tensL (F : Pen T C) (X : C.Ob) : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := X * F.obj u
  map u v s := X.id * F.map u v s
  map_on u v s := ⟨by rw [Tensor.src_mul, F.src_map]; rfl,
    by rw [Tensor.tgt_mul, F.tgt_map]; rfl⟩

def box (F G : Pen T C) : Pen T C :=
  knit F.supp G.supp F.dom G.dom (fun v => tensR F (G.obj v)) (fun u => tensL G (F.obj u))

def prod (F G : Pen T C) : Pen T C := up (box F G)

theorem prod_supp : (prod F G).supp = F.supp ∪ G.supp := rfl
theorem prod_dom : (prod F G).dom = Pen.hull (F.supp ∪ G.supp) (boxDom F.dom G.dom) := rfl

def extSys (F : Pen T C) (Y : Tests T C) (ν : C.Ob → ℝ) : Eul.PSys :=
  fun S => PenExt.ep (prod F (Y S)) ν

def gram (F : Pen T C) (Y : Tests T C) (ν : C.Ob → ℝ) (W : HMat ℕ) : HMat ℕ :=
  Eul.gram F.supp (extSys F Y ν) W

end Conjectures.Bsd.S3CleanProduct
end

noncomputable section
namespace Conjectures.Bsd.TowerUnified.Pen
open SeedC03 (Sheet)
open SeedEcTower (HMat Tower)
variable {T : Tower} {C : Sheet}

/- Pencil/Core 95-99. Shared by the extension proof and both stage interfaces. -/
open scoped Classical in
def extend (F G : Pen T C) (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) :
    HMat ℕ → C.Arr :=
  if h : ∃ b, F.Hom G b ∧ Set.EqOn b a D then h.choose else a

theorem extend_eqOn (F G : Pen T C) (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) :
    Set.EqOn (F.extend G a D) a D := by
  unfold extend
  split
  · rename_i h
    exact h.choose_spec.2
  · exact fun _ _ => rfl

end Conjectures.Bsd.TowerUnified.Pen

namespace Conjectures.Bsd.S3V6MaskExtend
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677 SpineP677.ProdActV5

open MeasureTheory SeedC08
open scoped Quaternion
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

open PenExt (dpDom)
open RadcomMegaC07C08.CohExt (horiz)

/- Defs 85-86. The restriction category spells out the scalar law at every vertex. -/
structure Actions (a : VMark T SeedEcTower.Color.E W P) (y : Finset ℕ) : Prop
    extends a.Actions y where
  act : a.V.Act

abbrev gen (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ) :=
  (slotV5 v.toVMark z B w).push W.η

/- VMark/Mask 22-30. Only the initial values use the diagonal pieces. -/
def mask (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ) (m : Set (Z G)) :
    HMat ℕ → W.G.Arr :=
  let F := gen v z B w
  let a := splitDP v.y z fun A C =>
    v.proj A B w m * (W.η.ob (horiz W T.E C)).id
  F.extend F a (dpDom (v.y ∪ z))

def maskKer (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Set (Z G)) (D : HMat ℕ) : W.G.Cut :=
  (mask v z B w m D).ker

theorem mask_dp : Set.EqOn (mask v z B w m) (v.mask z B w m) (dpDom (v.y ∪ z)) :=
  Pen.extend_eqOn (gen v z B w) _ (v.mask z B w m) _

theorem maskKer_dp : Set.EqOn (maskKer v z B w m) (v.maskKer z B w m) (dpDom (v.y ∪ z)) :=
  fun _ h => congrArg Arr.ker (mask_dp h)

def maskedCut (v : PhaseV T W P G) (j : ℕ) (B : Box) (w : ℝ) (m : Set (Z G))
    (D : HMat ℕ) : W.G.Cut :=
  maskKer v {j} B w m D

abbrev calQ (v : PhaseV T W P G) (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G)) :
    Pen T W.G :=
  eventQOnV5 v.toVMark {j} B w (Cones.Pairing.one i j) (Cones.Event.coneConst {i} e l)
    (maskedCut v j B w m)

abbrev maskedGram (v : PhaseV T W P G) (Y : Tests T (cohN W)) (B : Box) (w : ℝ)
    (i j : ℕ) (e l : ℝ) (m : Set (Z G)) (A : HMat ℕ) : HMat ℕ :=
  S3CleanProduct.gram (calQ v B w i j e l m) (fun S => (Y S).push (cohNuEta W)) Ob.rk A

structure Calibration (v : PhaseV T W P G) (Y : Tests T (cohN W))
    (ys : Finset ℕ) (c : ℝ) : Prop where
  cross {B i j e l A m} (p : PhaseV.CalPair ys B i j e l A) (hm : MeasurableSet m) (w : ℝ) :
    maskedGram v Y B w i j e l m A i j =
      (c * ∏ k ∈ ys.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo,
          Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂v.intensity.μ

theorem maskedCut_dp {j : ℕ} :
    Set.EqOn (maskedCut v j B w m) (v.maskKer {j} B w m) (PenExt.dpDom (v.y ∪ {j})) :=
  maskKer_dp

theorem quotient_dp {i j : ℕ} {e l : ℝ} :
    Set.EqOn (calQ v B w i j e l m).obj (calQV5 v B w i j e l m).obj
      (PenExt.dpDom (v.y ∪ {j})) := by
  intro D hd
  unfold calQ calQV5 eventQOnV5 PenExt.quot
  dsimp only
  rw [maskedCut_dp hd]

end Conjectures.Bsd.S3V6MaskExtend
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM,
   and the local proofs S3_12B_Front, S3_12D_10 and S3V5C07ProdAct. -/

noncomputable section
namespace Conjectures.Bsd.P709Front

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular CurveGood R rf rack rpack)
open RadcomC08Spine (PhasePriceTheory)
open RadcomMegaC07C08
open SpineP677
open SpineP677.ProdActV5 (CalibrationV5)


open SeedC03 SeedC04 SeedC07 RadcomC06Faithful
open SeedEcTower (Curve)
open SeedC03.HeckeWeil.AR

section
variable {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {s : Finset ℕ} {K L : ℝ} {E : Curve} {q : PacketRF W P E}

theorem grid_positive (b : PacketBasicFixed q s 1)
    {g : GridTest E} (ok : g.Valid s) (i : ℕ) (hi : i ∈ g.I) :
    0 < gridAFixed g s i :=
  ((b.packet_ok ok.valid ok.pd (ok.row i hi)).fan g.B 0).pos

theorem price_mono (b : PacketBasicFixed q s 1) {r : PRTest E}
    (ok : PRValidFixed r s) (le : K ≤ L) :
    priceTargetFixed r s K ≤ priceTargetFixed r s L := by
  cases r with
  | db d => exact le_rfl
  | grid g =>
    change g.Valid s at ok
    simp only [priceTargetFixed, RadcomMegaC07C08.PacketGrid.bound]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fixed_nonneg _ _) g.B.mass_nonneg)
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le g.B.band.nuLo_pos.le) (Nat.cast_nonneg _)
    · refine add_nonneg (div_nonneg g.B.h_nonneg g.B.band.ell_pos.le)
        (Finset.sum_nonneg fun i hi => ?_)
      exact div_nonneg (grid_positive b ok i hi).le (sq_nonneg _)

theorem larger_packet (h : PacketRFFullFixed q s 1 K) (le : K ≤ L) :
    PacketRFFullFixed q s 1 L where
  toPacketBasicFixed := h.toPacketBasicFixed
  K_nonneg := h.K_nonneg.trans le
  priceBound _ ok := (h.priceBound ok).trans
    (mul_le_mul_of_nonneg_left (price_mono h.toPacketBasicFixed ok le) zero_le_one)

variable {T : Tower} {Y : TowerUnified.Tests T (cohN W)}

theorem larger_input (h : C07InputFixed P Y K) (le : K ≤ L) : C07InputFixed P Y L := by
  refine ⟨h.primes,h.good,h.tagged,h.nonneg.trans le,?_⟩
  intro s ne color
  obtain ⟨q,m,hq,hm⟩ := h.supply s ne color
  exact ⟨q,m,larger_packet hq le,hm⟩

variable [EvalTheory] [T.CoreBridge] {G : QGroup} {R : Rotation (W.evalBase P) G}

theorem larger_seeds (h : SeedFamily Y K R) (le : K ≤ L) : SeedFamily Y L R := by
  intro ys hy
  obtain ⟨v,hv,hm,hc,hs⟩ := h hy
  exact ⟨v,⟨hv.toActions,larger_packet hv.full le⟩,hm,hc,hs⟩

theorem larger_primed (h : FixedAllDet Y K R) (le : K ≤ L) : FixedAllDet Y L R := by
  obtain ⟨g,r,s⟩ := all_iff.mp h
  exact all_of_seeds g r (larger_seeds s le)

end

/-- Uniform boundedness only concerns the grid price. Each support may use its own
    packet and its own real constant. Both colours still use the same world. -/
def LowerSupply : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge],
    ∃ (W : Coh) (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed) (_ : Monster W)
      (_ : W.TorComplete) (_ : W.Scaled) (P : GoodSet) (_ : RRegular W P),
      Book2Keep.Bookable2 W ∧ (∃ d, SeedC04.Sep.CatSep d (cohN W)) ∧
      (∀ h : SeedEcTower.Color, ∀ p ∈ P, CurveGood (h.curve T.E) p) ∧
      (∃ Y : TowerUnified.Tests T (cohN W), TestsExt.Good Y ∧ TestsExt.Tagged Y) ∧
      ∃ N : ℕ, ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, SeedEcTower.color i = .E) →
        ∃ (q : PacketRF W P T.E) (m : TowerUnified.MarkMap T (R W P)) (K : ℝ),
          PacketRFFullFixed q s 1 K ∧ PacketRFExt.Marked q s m ∧ K ≤ N

theorem supply_iff : PhaseSupply ↔ LowerSupply := by
  constructor
  · intro h T _ _ _
    obtain ⟨W,c,d,t,m,o,l,P,r,Y,K,book,sep,inp⟩ := h T
    obtain ⟨N,hN⟩ := exists_nat_gt K
    refine ⟨W,c,d,t,m,o,l,P,r,book,sep,inp.primes,⟨Y,inp.good,inp.tagged⟩,N,?_⟩
    intro s ne col
    obtain ⟨q,u,full,mark⟩ := inp.supply s ne col
    exact ⟨q,u,K,full,mark,hN.le⟩
  · intro h T _ _ _
    obtain ⟨W,c,d,t,m,o,l,P,r,book,sep,primes,⟨Y,good,tag⟩,N,packets⟩ := h T
    refine ⟨W,c,d,t,m,o,l,P,r,Y,N,book,sep,primes,good,tag,Nat.cast_nonneg N,?_⟩
    intro s ne col
    obtain ⟨q,u,K,full,mark,le⟩ := packets s ne col
    exact ⟨q,u,larger_packet full le,mark⟩

end Conjectures.Bsd.P709Front
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM,
   and the local proofs S3_12B_Front, S3_12D_10 and S3V5C07ProdAct. -/

noncomputable section
namespace Conjectures.Bsd.P709Front

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular CurveGood R rf rack rpack)
open RadcomC08Spine (PhasePriceTheory)
open RadcomMegaC07C08
open SpineP677
open SpineP677.ProdActV5 (CalibrationV5)


open SeedC03 SeedC04 RadcomC06Faithful
open SeedEcTower (Curve Color)
open Filter

theorem large_prime (E : Curve) {p : Nat.Primes} (h : 5 ≤ p.val)
    (hd : (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs < p.val) : CurveGood E p := by
  refine ⟨h,fun dv => ?_⟩
  have m : p.val ∣ (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr dv)
  exact (not_le.mpr hd) (Nat.le_of_dvd (Int.natAbs_pos.mpr E.disc) m)

theorem two_colours (E : Curve) (p : Nat.Primes) :
    (∀ c : SeedEcTower.Color, CurveGood (c.curve E) p) ↔ CurveGood E p := by
  refine ⟨fun h => h .E,fun h c => ?_⟩
  cases c with
  | E => exact h
  | M =>
    apply large_prime _ h.1
    exact lt_of_lt_of_le (show (4 * Curve.aux.a ^ 3 + 27 * Curve.aux.b ^ 2).natAbs < 5 by
      decide) h.1

def goodPrimes (E : Curve) : GoodSet where
  carrier := {p | CurveGood E p}
  cofinite := by
    have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
      Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
    change ∀ᶠ p : Nat.Primes in cofinite, CurveGood E p
    filter_upwards [ht.eventually (eventually_ge_atTop 5),
      ht.eventually (eventually_gt_atTop (4 * E.a ^ 3 + 27 * E.b ^ 2).natAbs)]
      with p hp hq using large_prime E hp hq

theorem common_primes (E : Curve) (P : GoodSet) :
    (∀ c : SeedEcTower.Color, ∀ p ∈ P, CurveGood (c.curve E) p) ↔ P ≤ goodPrimes E := by
  constructor
  · intro h p hp
    exact h .E p hp
  · intro h c p hp
    exact (two_colours E p).mpr (h hp) c

theorem simultaneous_primes (s : Finset Curve) :
    ∃ P : GoodSet, ∀ E ∈ s, ∀ c : SeedEcTower.Color, ∀ p ∈ P, CurveGood (c.curve E) p := by
  have co : ∀ᶠ p : Nat.Primes in cofinite, ∀ E ∈ s, p ∈ goodPrimes E :=
    (eventually_all_finite s.finite_toSet).mpr fun E _ => (goodPrimes E).eventually_mem
  refine ⟨⟨{p | ∀ E ∈ s, p ∈ goodPrimes E},co⟩,fun E hE => (common_primes E _).mpr ?_⟩
  intro p hp
  exact hp E hE

/-- The C04 and C06 inputs are simultaneous on one world. No colour or
    support dependent change of the good set is allowed. -/
def CommonSupply : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge],
    ∃ (W : Coh) (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed) (_ : Monster W)
      (_ : W.TorComplete) (_ : W.Scaled) (P : GoodSet) (_ : RRegular W P),
      P ≤ goodPrimes T.E ∧ Book2Keep.Bookable2 W ∧ (∃ d, SeedC04.Sep.CatSep d (cohN W)) ∧
      (∃ Y : TowerUnified.Tests T (cohN W), TestsExt.Good Y ∧ TestsExt.Tagged Y) ∧
      ∃ N : ℕ, ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, SeedEcTower.color i = .E) →
        ∃ (q : PacketRF W P T.E) (m : TowerUnified.MarkMap T (R W P)) (K : ℝ),
          PacketRFFullFixed q s 1 K ∧ PacketRFExt.Marked q s m ∧ K ≤ N

theorem common_iff : LowerSupply ↔ CommonSupply := by
  constructor
  · intro h T _ _ _
    obtain ⟨W,c,d,t,m,o,l,P,r,b,sep,hp,test,packet⟩ := h T
    exact ⟨W,c,d,t,m,o,l,P,r,(common_primes _ _).mp hp,b,sep,test,packet⟩
  · intro h T _ _ _
    obtain ⟨W,c,d,t,m,o,l,P,r,hp,b,sep,test,packet⟩ := h T
    exact ⟨W,c,d,t,m,o,l,P,r,b,sep,(common_primes _ _).mpr hp,test,packet⟩

end Conjectures.Bsd.P709Front
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM,
   and the local proofs S3_12B_Front, S3_12D_10 and S3V5C07ProdAct. -/

noncomputable section
namespace Conjectures.Bsd.P709Front

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular CurveGood R rf rack rpack)
open RadcomC08Spine (PhasePriceTheory)
open RadcomMegaC07C08
open SpineP677
open SpineP677.ProdActV5 (CalibrationV5)



theorem evaluation : EvalTheory := DegreeRigidity.evaluation

theorem prices : PriceTheory := by
  letI : AlgebraTheory := ClosureC08AlgebraTheory
  letI : CoreTheory := ClosureC08CoreTheory
  letI : SectionTheory := ClosureC08SectionTheory
  letI : TensorPressureTheory := ClosureTensorPressureTheory
  letI : RadcomC08Spine.OptimizerTheory := ClosureC08OptimizerTheory
  letI : RectangleTheory := ClosureC08RectangleTheory
  letI : StarTheory := ClosureC08StarTheory
  exact ClosureC08PriceTheory

theorem rotors [EvalTheory] : RotorLaws :=
  fun {_ _ _ _ _} r => ClosureC08PersistenceAux.rotor_law r

theorem providers : ∃ (_ : EvalTheory) (_ : UPTheory),
    (∀ [EvalTheory], RotorLaws) ∧ (∀ [EvalTheory], PhasePriceTheory) ∧ PriceTheory :=
  ⟨evaluation, SeedC03.Sheet.upTheory, @rotors, @phasePrices, prices⟩

theorem of_stage (s : PhaseSupply) (h : @C07StageFixed evaluation) : FrontTask :=
  ⟨evaluation, SeedC03.Sheet.upTheory, s, h, @rotors evaluation, @phasePrices evaluation, prices⟩

theorem front_iff : FrontTask ↔ LowerSupply ∧ @SeedRotations evaluation ∧ @SeedLift evaluation := by
  constructor
  · rintro ⟨ev,_,s,h,_⟩
    have e : ev = evaluation := Subsingleton.elim _ _
    subst ev
    exact ⟨supply_iff.mp s, (@stage_iff evaluation).mp h⟩
  · rintro ⟨s,h⟩
    exact of_stage (supply_iff.mpr s) ((@stage_iff evaluation).mpr h)

end Conjectures.Bsd.P709Front
end
end
