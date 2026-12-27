import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Comparison
import Conjectures.Bsd.ClosureP03TowerExistence.Widths
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureBook2TransportTheory
import Conjectures.Bsd.ClosureExportRadcomC10C13
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Energy
import Conjectures.Bsd.ClosureC08Persistence
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Construction
import Conjectures.Bsd.W28P709RoomTask.Optimizer.M04_CatExtra
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Transfer
import Conjectures.Bsd.ClosureExportRadcomC06Ext11

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/TransferSplit, Mix/TransferProof and C13/BuildMix/Reference. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.P709

open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower Curve HMat)
open TowerUnified (Pen)
open MegaC14C15 (GaugeSpec HorizontalData Mix LitMult hmatPD CurveGood Zone)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open Seeding Transport

def WallAdmissible {E : Curve} (gs : GaugeSpec E) (a : ℕ) : Prop :=
  ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic E), b.Row v →
    0 ≤ r → LitMult.Adm gs (r • v.sq) (LitMult.wall E gs .E v P.val r)

variable {T : Tower} {W : Coh} {Ps : GoodSet} {a : ℕ}

/-- Restrict the four transfer tests to the horizontal part of the mixed system. -/
def MarkerTransfer [MegaC14C15.Coh.Zonal W] (M : Mix T W a) (gs : GaugeSpec T.E) : Prop :=
  ∀ {b Q}, Mix.Frame.OK b Q → b.slots = ∅ → TransferAt M gs b Q

section
variable [T.Laws] [T.Bridge] [MegaC14C15.Coh.Coords W]
    {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {M : Mix T W a}

/-- The comparison of cuts and the tensor reduction together eliminate all frames
    with auxiliary slots. The marker tests are also necessary. -/
theorem transfer_iff_marker [Mix.Core M gs hd (canonical T)] [Mix.Energy M]
    (sat : MegaC14C15.Coh.IsoSat W W.place)
    (rules : AdmissibleRules gs (canonical T)) (wall : WallAdmissible gs a) :
    Mix.Transfer M gs ↔ MarkerTransfer M gs := by
  constructor
  · intro tr b Q hq _
    exact ⟨tr.im_le, tr.wall_mono, tr.im_le_at, tr.wall_red_mono⟩
  · intro mark
    apply transfer_of_split_and_saturation sat wall
    intro b Q hq hs
    refine transferAt_split (unitAdm rules) wall mark ?_ hq hs
    intro p h k R d m _ hh hf _ hm
    exact spec_mult hh hf hm

/-- Extension on singletons, with energy and transfer checked only at the markers.
    This retains the all-width seed domain and specifies the actual horizontal data. -/
def MarkerExtension (T : Tower) [T.Bridge] {W : Coh} [MegaC14C15.Coh.Coords W]
    (a : ℕ) (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) : Prop :=
  ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
    ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧
      (∀ l, M.pen ⟨∅, {l}⟩ = A l) ∧ Mix.MarkerEnergy M ∧ MarkerTransfer M gs

/-- Keep the prescribed coefficient system, gauge, horizontal data and spectrum.
    The same selected M realizes the spectrum on every pure auxiliary frame. -/
theorem jointOfSpectrum (S : Spectrum T W a) (hS : SpectrumLaws S)
    (cfg : MegaC14C15.C15.Final T W Ps a)
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs) (wall : WallAdmissible gs a)
    (extend : MarkerExtension T a gs hd) :
    ∃ M : Mix T W a, JointAt Ps gs hd M ∧ Realizes M S := by
  letI : SeedService := seedService
  obtain ⟨A, seed, copies, shows⟩ := SeedService.exists_seed S hS
  obtain ⟨N, core, lanes, marker, transfer⟩ := extend A seed
  letI : Mix.Core N gs hd (canonical T) := core
  have real : Realizes N S := realizes_of_lanes hS fun l => (lanes l).symm ▸ shows l
  letI : Mix.EnergyService := RankLowerIndependentRational.C13Verbatim.energyService
  letI en : Mix.Energy N := Mix.EnergyService.build N marker (real.auxEnergy hS)
  have tr : Mix.Transfer N gs :=
    (transfer_iff_marker (hd := hd) cfg.sat rules wall).mpr transfer
  exact ⟨N, jointAt core en tr (copies_of_lanes copies lanes) cfg rules center test, real⟩

end

end Conjectures.Bsd.SpineP677.P709
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C13/BuildMix/Reference, Mix/TransferSplit and Hub/Spine.
   All estimates refer to the horizontal data of the chosen extension. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.P709

open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat)
open TowerUnified (Pen)
open MegaC14C15 (GaugeSpec HorizontalData Mix LitMult hmatPD CurveGood Zone)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame
open Seeding Transport

variable {T : Tower} {W : Coh} {Ps : GoodSet} {a : ℕ}

/-- Verify the extension hypothesis from pointwise horizontal estimates.
    Transfer on the marker frame uses no auxiliary or mixed rank estimate. -/
theorem markerExtension_of_horizontal [T.Laws] [T.Bridge] [MegaC14C15.Coh.Coords W]
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (rules : AdmissibleRules gs (canonical T))
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (extend : ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
      ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → MegaC14C15.LitMult.Adm gs (r • v.sq)
        (MegaC14C15.LitMult.wall T.E gs .E v P.val r))
    (image : ∀ {ι : Type} [Fintype ι] {s} {A d : HMat ℕ} {e : ι → HMat ℕ}
      {m : LitMult T.E} {t : ι → LitMult T.E},
      hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) → LitMult.ImgLE A d m e t →
      (hd.act (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.act (A-e i) A (t i)).im)
    (imageAt : ∀ {ι : Type} [Fintype ι] {p : Nat.Primes} {h} {Z : Zone (some p)}
      {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult T.E} {t : ι → LitMult T.E},
      CurveGood T.E p → 0 ≤ h → hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) →
      (∀ v ∈ Z, LitMult.ImgLEAt gs v h A d m e t) →
      MegaC14C15.Coh.part W Z ((W.place (some p)).red h (hd.horiz A))
        (hd.actAt p h (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.actAt p h (A-e i) A (t i)).im)
    (mono : ∀ {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.act A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono)
    (monoAt : ∀ {p : Nat.Primes} {h} {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      CurveGood T.E p → 0 ≤ h → hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.actAt p h A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono) :
    MarkerExtension T a gs hd := by
  intro A seed
  obtain ⟨M, core, lanes⟩ := extend A seed
  letI : Mix.Core M gs hd (canonical T) := core
  refine ⟨M, core, lanes, markerEnergyAt (gs := gs) (hd := hd) (bm := canonical T)
    hneut hrank M, ?_⟩
  intro b Q hq empty
  have onMark : Q.On b.mark := by
    simpa [Mix.Frame.axes, Mix.Frame.aux, Mix.muSupp, empty] using hq.width.on
  have sp : Split b Q := by
    rw [Split, clip_eq onMark, clip_disj onMark hq.valid.disj, add_zero]
  exact split_of_horizontal gs hd wall image imageAt mono monoAt hq sp rules

/-- At the origin, the base, product, difference, centre and test clauses are
    theorems of the tower. No place conclusion is needed as a premise. -/
theorem jointAtOrigin [T.Laws] [T.Levels] [T.Bridge] [MegaC14C15.Coh.Coords W]
    (hd : HorizontalData W T.E) (S : Spectrum T W a) (hS : SpectrumLaws S)
    (cfg : MegaC14C15.C15.Final T W Ps a)
    (wall : WallAdmissible (origin T.E) a)
    (extend : MarkerExtension T a (origin T.E) hd) :
    ∃ M : Mix T W a, JointAt Ps (origin T.E) hd M ∧ Realizes M S := by
  obtain ⟨rules, center, test⟩ := Gauge.arithmetic T cfg.pos
  exact jointOfSpectrum S hS cfg rules center test wall extend

/-- The remaining geometric inputs, before applying seeding, energy, comparison
    and restoration. The final coefficient system is allowed to differ from the
    initial room, while the set of primes remains fixed. -/
def OriginSpectrum (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : MegaC14C15.Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : MegaC14C15.Coh.RRegular D Ps) (S : Spectrum T D a) (hd : HorizontalData D T.E),
    SpectrumLaws S ∧ MegaC14C15.Coh.IsoSat D D.place ∧ Book2Keep.Bookable2 D ∧
    Nonempty (D.Linear ℂ) ∧ WallAdmissible (origin T.E) a ∧
    MarkerExtension T a (origin T.E) hd

theorem joint_of_origin_spectrum [T.Laws] [T.Levels] [T.Bridge]
    [RadcomMegaC07C08.Coords W] [RadcomC06Faithful.RRegular W Ps]
    {Y : TowerUnified.Tests T (RadcomMegaC07C08.cohN W)} {K : ℝ}
    (input : C07InputFixed Ps Y K) (ha : 0 < a) (source : OriginSpectrum T Ps a) :
    Joint T Ps a := by
  obtain ⟨D, dc, dt, ds, dr, S, hd, hS, sat, book, scalars, wall, extend⟩ := source
  obtain ⟨M, joint, _⟩ := jointAtOrigin hd S hS
    (finalOfInput input ha sat book scalars) wall extend
  exact ⟨D, dc, dt, ds, dr, origin T.E, hd, M, joint⟩

theorem jointForRooms_of_origin (source : ForRooms OriginSpectrum) : ForRooms Joint := by
  intro ev up T laws levels bridge a ha W coords dense trimmed monster tor scaled Ps reg
    Y K book sep input G R F full haar trace ready unit fixed tapes r same good
  exact joint_of_origin_spectrum input ha (@source ev up T laws levels bridge a ha W coords
    dense trimmed monster tor scaled Ps reg Y K book sep input G R F full haar trace ready
    unit fixed tapes r same good)

theorem calibration_of_origin (source : ForRooms OriginSpectrum) : CalibrationTask :=
  calibration_iff_joint.mpr (jointForRooms_of_origin source)

end Conjectures.Bsd.SpineP677.P709
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Uses openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/EC/Width, LitMult/Wall and LitMult/API.
   We choose the rigidified pullback at zero for the unary translations.
   At degrees killing the translation the divisor class is unchanged. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.P709

open Filter CategoryTheory
open SeedEcTower SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15 (GaugeSpec LitMult Mix)
open MegaC14C15.LitMult
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open MegaC14C15.Endpoint.W32.L.CenterProof
open Curve

variable {E : Curve} {r : ℚ}

/-- Rigidify the translated section back into the original theta power.
    The size, field of definition and all axis normalizations stay fixed. -/
def rigidGauge (E : Curve) : GaugeSpec E :=
  { L.origin E with
    thetaDeck := fun c n t =>
      let L := n • (MegaC14C15.colorCurve c E).theta KB
      L.cpull (Space.translate t) L 0 }

theorem admRigid {d : HMat ℕ} {s : LitMult E} :
    Adm (rigidGauge E) d s ↔ Adm (L.origin E) d s := by
  constructor <;> rintro ⟨c, h⟩ <;> exact ⟨c, h.allowed, h.mem, h.isOver, h.bound⟩

theorem rigidArithmetic (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {a : ℕ} (ha : 0 < a) :
    AdmissibleRules (rigidGauge T.E) (canonical T) ∧ CenterBounds T a (rigidGauge T.E) ∧
    TestAdmissible a (rigidGauge T.E) := by
  obtain ⟨rules, center, test⟩ := Gauge.arithmetic T ha
  refine ⟨⟨?_, ?_, ?_⟩,
    ⟨center.definedOver, center.cost, fun i =>
      ⟨(center.stable i).fieldOfDef, (center.stable i).size⟩⟩, ?_⟩
  · exact fun h h' => admRigid.mpr (rules.base h h')
  · exact fun h h' => admRigid.mpr (rules.product (admRigid.mp h) (admRigid.mp h'))
  · exact fun h h' => admRigid.mpr (rules.difference (admRigid.mp h) (admRigid.mp h'))
  · exact fun i d x h => admRigid.mpr (test i d x h)

/-- The floor is exact on a cofinal set, with the prescribed common multiple. -/
theorem wallDegrees (hr : 0 ≤ r) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ D in divFilter, (k r D : ℚ) = (D : ℚ)^2 * r ∧ n ∣ k r D := by
  filter_upwards [divFilter.eventually_dvd (show 0 < 8 * n * r.den by positivity)]
    with D hd
  obtain ⟨b, hb⟩ := hd
  let m := r.num.toNat * b * D
  have hnum : (r.num.toNat : ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  have eq : (D : ℚ)^2 * r = ((8 * (n*m) : ℕ) : ℚ) := by
    dsimp [m]
    push_cast
    rw [hnum]
    conv_lhs => rhs; rw [← Rat.num_div_den r]
    have de : (D : ℚ) = 8 * n * r.den * b := by exact_mod_cast hb
    rw [de]
    have hden : (r.den : ℚ) ≠ 0 := by positivity
    field_simp
  have val : k r D = 8 * (n*m) := by
    have he : (r : ℝ) * (D : ℝ)^2 / 8 = ((n*m : ℕ) : ℝ) := by
      have h : (D : ℝ)^2 * (r : ℝ) = ((8 * (n*m) : ℕ) : ℝ) := by exact_mod_cast eq
      rw [mul_comm, h, Nat.cast_mul, Nat.cast_ofNat]
      ring
    unfold k RadcomC14C15A.usize
    rw [he, Nat.floor_natCast]
  rw [val]
  exact ⟨eq.symm, dvd_mul_of_dvd_right (dvd_mul_right n m) 8⟩

theorem thetaReady (P : E.Point KB) {n : ℕ} (kill : n • P = 0) :
    (n • E.theta KB - (n • E.theta KB).pull
      (Space.translate (-(E.points KB P)))).Ready 0 := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  rw [Line.ready_sub, Line.pull_nsmul]
  constructor
  · rw [Line.pull_nsmul, Line.pull_nsmul, ← Line.pull_comp, Curve.theta_pt, Curve.theta_pt]
  · have d := (Line.HasDiv.translate_theta_neg P).nsmul n
    rw [kill, mul_one] at d
    exact d.pic_eq (Line.HasDiv.nsmul_theta n)

theorem unaryWallMem (P : E.Point KB) {n : ℕ} (kill : n • P = 0) :
    wallSection E (rigidGauge E) .E P n ∈ (n • E.theta KB).sects := by
  refine (thetaReady P kill).cpull_mem ?_
  change (((1 : ℕ) : KB) • E.sz KB) ^ n ∈ (n • E.theta KB).sects
  rw [Nat.cast_one, one_smul]
  exact Line.pow_mem (E.sz_mem KB) n

private theorem zBit (P : E.Point KB) :
    Bit (E.sz KB (E.points KB P (R := LR.self KB) ())) := by
  let Q := E.points KB P (R := LR.self KB) ()
  change Q.z = 0 ∨ Q.z = 1
  exact or_iff_not_imp_left.mpr fun h => Q.z_eq_one (isUnit_iff_ne_zero.mpr h)

theorem unaryWallBit (P : E.Point KB) (n : ℕ) :
    Bit (wallSection E (rigidGauge E) .E P n (R := LR.self KB) 0) := by
  let L := n • E.theta KB
  let t := -(E.points KB P)
  change Bit (L.cpull (Space.translate t) L 0
    ((((1 : ℕ) : KB) • E.sz KB) ^ n) (R := LR.self KB) 0)
  have co (A : Line (E.X KB)) : A.canon 0 (R := LR.self KB) 0 = 1 :=
    A.canon_basepoint (0 : pt KB ⟶ E.X KB) (R := LR.self KB) ()
  rw [Line.cpull_apply, co, one_mul, Space.translate_apply, zero_add, Nat.cast_one, one_smul,
    Fn.pow_apply]
  apply bit_pow
  unfold t
  rw [← map_neg]
  exact zBit (-P)

theorem wallAdmissible (E : Curve) (a : ℕ) : WallAdmissible (rigidGauge E) a := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  intro b v r P hv hr
  have vi : v.Integral kbI.isSome (fun _ => Color.E) color :=
    ⟨hv.integral.color, fun i j => hv.integral.mem i j⟩
  have allowed : (r • v.sq).Allowed := vi.sq.coeff.rat_smul r
  apply admRigid.mpr
  apply bit_adm allowed
  · obtain ⟨j, hj⟩ := P.property
    change (2 ^ j : ℕ) • P.val = 0 at hj
    filter_upwards [wallDegrees hr (2 ^ j) (by positivity)] with D hD
    have kill : k r D • P.val = 0 := by
      obtain ⟨d, hd⟩ := hD.2
      rw [hd, Nat.mul_comm, mul_smul, hj, smul_zero]
    have even : Even (k r D) := by
      unfold k RadcomC14C15A.usize
      exact (show Even (8 : ℕ) by decide).mul_right _
    have eq : (D ^ 2 : ℕ) • (r • v.sq) = k r D • v.sq := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, ← hD.1,
        Nat.cast_smul_eq_nsmul]
    rw [MegaC14C15.Ec.dLine, eq]
    exact (E.ready_row kbI (a := .E) vi even).cpull_mem (unaryWallMem P.val kill)
  · refine Eventually.of_forall fun D => ?_
    change Bit (rowPull E .E v (k r D) (wallSection E (rigidGauge E) .E P.val (k r D))
      (R := LR.self KB) 0)
    erw [rowPull, Line.cpull_apply, canonO, one_mul,
      (E.row_additive kbI .E color v).map_zero]
    exact unaryWallBit P.val _

end Conjectures.Bsd.SpineP677.P709
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Hub/Spine, C03/SpecArrow/Defs, IsoSat/Defs and C03/Strong/Scaled.
   The graph of the specialized arrow is shared by the two exported interfaces. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.P709

open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR
open Filter

variable {W V : Coh}

/-- Both choices are made from exactly the same predicate, including the
    graph equality. This also controls the case of a missing specialization. -/
theorem shadowEquals (v : W.Place) (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) :
    MegaC14C15.Coh.Place.shadow v h A B f = v.shadow h A B f := by
  classical
  let pick (p : W.C.Arr → Prop) : W.C.Arr :=
    if s : ∃ g, p g then s.choose else (v.red h A).zero (v.red h B)
  have eq : MegaC14C15.Coh.Place.Specializes v h A B f = v.Specializes h A B f := by
    funext g
    apply propext
    constructor <;> intro e <;> exact ⟨e.nonneg, e.left, e.right, e.on, e.on', e.graph⟩
  exact congrArg pick eq

/-- Transport the full saturation output, including shadow naturality and
    integral lifts. No new choice of the resulting generic arrows is made. -/
theorem isoSatOfRadcom {α : Type} {vs : α → W.Place}
    (sat : RadcomIsoSat.Coh.IsoSat W vs) : MegaC14C15.Coh.IsoSat W vs := by
  constructor
  intro p I A B R approx
  let q : RadcomIsoSat.Coh.IsoSatParams W :=
    { ga := p.ga, ca := p.ca, gc := p.gc
      ga_small := p.ga_small, ca_small := p.ca_small, gc_small := p.gc_small }
  obtain ⟨e, spec⟩ := sat.realize q A B R fun i =>
    ⟨(approx i).left, (approx i).right, (approx i).rk, (approx i).host,
      (approx i).length, (approx i).fst, (approx i).snd,
      (approx i).red_fst, (approx i).red_snd⟩
  refine ⟨e, ?_, spec.natural, ?_, spec.map, spec.integral⟩
  · intro i
    have t := spec.specIso i
    refine ⟨t.left, t.right, t.on, t.iso, ?_, ?_⟩
    · intro j h hh
      obtain ⟨g, ok⟩ := t.specializable j hh
      exact ⟨g, ok.nonneg, ok.left, ok.right, ok.on, ok.on', ok.graph⟩
    · intro j h hh
      rw [shadowEquals]
      exact t.shadow_iso j hh
  · intro i j k h f g hh mf mg hf hg eventual
    rw [shadowEquals, shadowEquals]
    exact spec.shadow_natural i j k hh mf mg hf hg eventual

theorem saturationOfLimit [UPTheory] [V.Here] {ι : Type 1} {U : Ultrafilter ι}
    {C : ι → Coh} [∀ i, (C i).Core] {up : RadcomIsoSat.UPBundle U (fun i => (C i).G)}
    (L : RadcomIsoSat.Coh.Limit U C V up)
    (good : RadcomIsoSat.IsGoodUl U)
    (places : ∀ k, ∃ v, L.toUltra.Specializes v (V.place k))
    (service : RadcomIsoSat.Coh.IsoSatService.{1}) :
    MegaC14C15.Coh.IsoSat V V.place :=
  isoSatOfRadcom (service.sat up L good V.place places)

section
variable [W.Core] [V.Core] (F : W.Strong V)

include F in
theorem bookAlong (book : Book2Keep.Bookable2 W) : Book2Keep.Bookable2 V :=
  ClosureBook2TransportTheory.keep.strong F book

omit [W.Core] in
private theorem pressureZero {A : W.C.Ob} (p : Pens (Fin 0) W.G.Cut) :
    (W.D A).P p 0 = sSup (W.deg A '' {Y | W.Reg A Y}) := by
  have eq : ((W.D A).penalize p).score (-0) = W.deg A := by
    funext Y
    change W.deg A Y - p.loss Y - -0 * len Y = W.deg A Y
    simp [Pens.loss]
  change sSup (((W.D A).penalize p).score (-0) '' {Y | W.Reg A Y}) = _
  rw [eq]

theorem neutralAlong {A : W.C.Ob} (ha : W.Neutral A) : V.Neutral (F.c.ob A) := by
  refine ⟨F.toMap.bundle ha.bundle, by rw [F.toMap.d, ha.eq, zero_mul], ?_⟩
  intro Y hy
  let p : Pens (Fin 0) W.G.Cut := ⟨Fin.elim0, Fin.elim0⟩
  have eq := F.P_fin ha.bundle p 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [pressureZero, pressureZero] at eq
  have base : W.Reg A ⊥ :=
    ⟨⟨ha.bundle, bot_le⟩, ⊥, bot_le, Sheet.Map.PP.bot (F := W.η)⟩
  obtain ⟨c, hc⟩ := Coh.Metric.bdd (F.toMap.bundle ha.bundle)
  have bd : BddAbove (V.deg (F.c.ob A) '' {X | V.Reg (F.c.ob A) X}) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨X, hx, rfl⟩
    exact hc hx
  rw [zero_mul]
  refine (le_csSup bd (Set.mem_image_of_mem _ hy)).trans ?_
  rw [eq]
  refine csSup_le ?_ ?_
  · exact ⟨_, ⊥, base, rfl⟩
  rintro _ ⟨X, hx, rfl⟩
  exact ha.le hx

include F in
theorem scaledAlong [W.Scaled] : V.Scaled where
  exists_scale t ht := by
    obtain ⟨A, B, f, a, b, r, on, iso⟩ := Coh.Scaled.exists_scale (W := W) t ht
    refine ⟨_, _, F.c.arr f, neutralAlong F a, neutralAlong F b, ?_, ?_,
      F.c.iso_arr iso (Sheet.Map.Total.all (F := F.c) _)⟩
    · exact ((congrArg Ob.rk (F.toMap.eta_ob A)).trans (F.toMap.rk _)).trans r
    · rw [← ClosureC07LocalTheoryAux.ob_mulT F.c, ← ClosureC07LocalTheoryAux.ob_oneT F.c]
      exact F.c.arr_on on

end

end Conjectures.Bsd.SpineP677.P709
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Mix/Frame, C13/Coordinates, C13/BuildMix, C14 and C15/StageProof. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.DirectC13C15

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
open Conjectures.Bsd.SeedC10C13.Mix (μ μsupp μ_inj mem_μsupp)
open Conjectures.Bsd.SeedC10C13.C13 (Marks)
open Conjectures.Bsd.SpineP677
open Translation

variable {a d : ℕ}

/- Separated coordinates -/
section
/-- A relabelling on a finite set of lanes. It fixes every other axis. -/
def address (s : Finset (Lane a)) (n : ℕ) : ℕ :=
  if n ∈ μsupp s then
    Function.extend (Function.uncurry (μ (a := a))) (Function.uncurry (mu (a := a))) id n
  else n

theorem address_mu {s : Finset (Lane a)} {l : Lane a} (hl : l ∈ s) (j : Fin 4) :
    address s (μ l j) = mu l j := by
  have inj : Function.Injective (Function.uncurry (μ (a := a))) := by
    rintro ⟨i,r⟩ ⟨k,t⟩ h
    exact Prod.ext (μ_inj.mp h).1 (μ_inj.mp h).2
  rw [address, ite_eq_left (mem_μsupp.mpr ⟨l,hl,j,rfl⟩)]
  exact inj.extend_apply _ _ (l,j)

theorem address_fixed {s : Finset (Lane a)} {n : ℕ} (h : n % 8 ≠ 2) :
    address s n = n := by
  apply ite_eq_right
  intro mem
  obtain ⟨l,_,k,rfl⟩ := mem_μsupp.mp mem
  unfold μ at h
  omega

theorem address_aux (s : Finset (Lane a)) :
    Set.BijOn (address s) (μsupp s : Set ℕ) (muSupp s : Set ℕ) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨l,hl,j,rfl⟩ := mem_μsupp.mp hn
    rw [address_mu hl]
    exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  · intro n hn m hm eq
    obtain ⟨l,hl,j,rfl⟩ := mem_μsupp.mp hn
    obtain ⟨k,hk,t,rfl⟩ := mem_μsupp.mp hm
    rw [address_mu hl, address_mu hk] at eq
    exact μ_inj.mpr (PlaceLeaves.mu_injective eq)
  · intro n hn
    obtain ⟨l,hl,mem⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨μ l j,mem_μsupp.mpr ⟨l,hl,j,rfl⟩,address_mu hl j⟩

/-- The original frame has the same markers and lanes. Its axes use μ. -/
def original (b : Frame a) : SeedC10C13.Mix.Frame a := ⟨b.mark,b.slots⟩

theorem original_valid (p : Fin d → Post a) : (original (frames p)).Valid := by
  constructor
  · intro n hn
    change n ∈ (frames p).mark at hn
    rw [PlaceLeaves.frames_mark] at hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact SeedC10C13.Mix.color_ξ _
  · apply Finset.disjoint_left.mpr
    intro n hn hu
    change n ∈ (frames p).mark at hn
    rw [PlaceLeaves.frames_mark] at hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact SeedC10C13.Mix.Frame.ξ_notMem_aux _ _ hu

theorem address_axes {p : Fin d → Post a} (v : (frames p).Valid) :
    Set.BijOn (address (frames p).slots) ((original (frames p)).axes : Set ℕ)
      ((frames p).axes : Set ℕ) := by
  have fix {n} (hn : n ∈ (frames p).mark) : address (frames p).slots n = n := by
    rw [PlaceLeaves.frames_mark] at hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    apply address_fixed
    unfold Post.z xi
    omega
  have bij := address_aux (frames p).slots
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · rw [fix h]
      exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (bij.1 h)
  · intro n hn m hm e
    rcases Finset.mem_union.mp hn with h | h <;> rcases Finset.mem_union.mp hm with g | g
    · rwa [fix h,fix g] at e
    · rw [fix h] at e
      exact (Finset.disjoint_left.mp v.disj h (e.symm ▸ bij.1 g)).elim
    · rw [fix g] at e
      exact (Finset.disjoint_left.mp v.disj g (e ▸ bij.1 h)).elim
    · exact bij.2.1 h g e
  · intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · exact ⟨n,Finset.mem_union_left _ h,fix h⟩
    · obtain ⟨k,hk,e⟩ := bij.2.2 h
      exact ⟨k,Finset.mem_union_right _ hk,e⟩

/-- Both validities are required on the old side of a tensor split. -/
theorem original_apart {p q : Post a} (h : p.Apart q) :
    (original p.fr).Apart (original q.fr) := by
  apply SeedC10C13.Mix.Frame.apart_unary.mpr
  constructor
  · intro e
    apply Finset.disjoint_left.mp h.disj
      (Finset.mem_union_left _ (Finset.mem_singleton_self (xi p.idx)))
    exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (congrArg xi e))
  · intro e
    have mem (r : Post a) : mu r.lane 0 ∈ r.fr.axes :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_,Finset.mem_singleton_self _,Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩)
    apply Finset.disjoint_left.mp h.disj (mem p)
    rw [e]
    exact mem q

theorem row_valid (i : Fin a) (n : Fin 5) : (post n i).fr.Valid := by
  apply (PlaceLeaves.post_valid_iff _).mpr
  simp only [post, Nat.mul_add]
  omega

theorem rows_ok (i : Fin a) : PostsOK (fun n : Fin 5 => post n i) i :=
  ⟨fun _ _ h => apart (Or.inl h), fun _ => rfl⟩

theorem rows_valid (i : Fin a) : (frames (fun n : Fin 5 => post n i)).Valid :=
  (PlaceLeaves.frames_valid_iff (rows_ok i).spread).mpr (row_valid i)

theorem rows_marks (i : Fin a) :
    (Marks.mk y (fun n : Fin 5 => (post n i).z) va (fun n => μ (post n i).lane)).Valid ∧
    (Marks.mk y (fun n : Fin 5 => (post n i).z) va (fun n => mu (post n i).lane)).Valid := by
  refine ⟨PlaceLeaves.marks_valid (rows_ok i).spread,
    (PlaceLeaves.pinned_valid_iff (rows_ok i).spread).mpr ⟨rows_valid i,?_⟩⟩
  intro n
  have h := i.pos
  simp only [post, Nat.mul_add]
  omega

theorem rows_apart (i : Fin a) {m n : Fin 5} (ne : m ≠ n) :
    (original (post m i).fr).Apart (original (post n i).fr) ∧
    (post m i).fr.Valid ∧ (post n i).fr.Valid ∧ (post m i).Twin (post n i) :=
  ⟨original_apart (twin ne i).apart,row_valid i m,row_valid i n,twin ne i⟩

end

/- Full-width families and energy -/
section
open scoped Quaternion
open Conjectures.Bsd.PatchC09C13Faithful (qb)
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.SpineP677.Seeding
open Conjectures.Bsd.SpineP677.P709 (JointAt jointAt)

variable {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a}

/-- The C13 quaternionic row on the original encoded lanes. -/
def encodedRow (a : ℕ) : ℕ → Fin a → ℍ :=
  Function.extend (Function.uncurry (μ (a := a)))
    (fun p : Lane a × Fin 4 => Pi.single p.1.1 (qb p.2)) (fun _ => 0)

theorem encodedRow_mu (l : Lane a) (j : Fin 4) :
    encodedRow a (μ l j) = Pi.single l.1 (qb j) := by
  have inj : Function.Injective (Function.uncurry (μ (a := a))) := by
    rintro ⟨i,r⟩ ⟨k,t⟩ h
    exact Prod.ext (μ_inj.mp h).1 (μ_inj.mp h).2
  exact inj.extend_apply _ _ (l,j)

theorem row_agrees (s : Finset (Lane a)) :
    Set.EqOn (row a ∘ address s) (encodedRow a) (μsupp s) := by
  intro n hn
  obtain ⟨l,hl,j,rfl⟩ := mem_μsupp.mp hn
  rw [Function.comp_apply,address_mu hl,row_mu,encodedRow_mu]

/-- Relabel the entire auxiliary pencil, including its maps on sections. -/
def encodedPen (M : Mix T W a) (s : Finset (Lane a)) : Pen T W.C :=
  renamed (M.pen ⟨∅,s⟩) (μsupp s) (address s)

theorem encoded_shows [W.Strict] [W.C.Linear SeedC03.KB] [Laws M]
    (laws : SpectrumLaws S) (real : Realizes M S) (s : Finset (Lane a)) :
    S.Shows (encodedPen M s) (encodedRow a) := by
  have color (n : ℕ) (hn : n ∈ μsupp s) : SeedEcTower.color n = .E := by
    obtain ⟨l,_,j,rfl⟩ := mem_μsupp.mp hn
    have e : μ l j % 2 = 0 := by unfold μ; omega
    simp [SeedEcTower.color,e]
  have mem (n : ℕ) (hn : n ∈ μsupp s) : address s n ∈ (M.pen ⟨∅,s⟩).supp := by
    rw [MixAux.supp_aux M rfl]
    exact (address_aux s).1 hn
  exact laws.congr (laws.ren (real (b := ⟨∅,s⟩) rfl) color mem) (fun _ hn => row_agrees s hn)

theorem encoded_family [W.Strict] [W.C.Linear SeedC03.KB] [Laws M]
    (laws : SpectrumLaws S) (real : Realizes M S) (s : Finset (Lane a)) :
    PenFamilyV (encodedPen M s) ∧ (encodedPen M s).dom = Pen.all (μsupp s) ∧
    ∀ ⦃u⦄, u ∈ Pen.all (μsupp s) → W.r ((encodedPen M s).obj u) = 1 := by
  have showS := encoded_shows laws real s
  have fam := laws.family showS
  exact ⟨fam,fam.dom,fun {_} hu => laws.rank showS (fam.dom.symm ▸ hu)⟩

/-- Build at the canonical multiplication. The selected extension carries its
    own further property X. Nothing needs to hold for other mixed systems. -/
theorem build [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    (S : Spectrum T W a) (hs : SpectrumLaws S)
    (cfg : C15.Final T W Ps a) (hd : HorizontalData W T.E)
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs) (X : Mix T W a → Prop)
    (extend : ∀ A : Lane a → Pen T W.C, SeedV A → LaneCopies A →
      (∀ l, S.Shows (A l) (row a)) →
      ∃ N : Mix T W a, Core N gs hd (canonical T) ∧ (∀ l, N.pen ⟨∅,{l}⟩ = A l) ∧
        MarkerEnergy N ∧ (Energy N → Transfer N gs) ∧ X N) :
    ∃ N : Mix T W a, JointAt Ps gs hd N ∧ Realizes N S ∧ X N := by
  let : SeedService := seedService
  obtain ⟨A,seed,copies,shows⟩ := SeedService.exists_seed S hs
  obtain ⟨N,core,lanes,marker,transfer,extra⟩ := extend A seed copies shows
  let : Core N gs hd (canonical T) := core
  have real : Realizes N S := realizes_of_lanes hs fun l => (lanes l).symm ▸ shows l
  let : EnergyService := C13Verbatim.energyService
  have en := EnergyService.build N marker (real.auxEnergy hs)
  exact ⟨N,jointAt core en (transfer en) (copies_of_lanes copies lanes) cfg rules center test,
    real,extra⟩

end

/- Local selection -/
section
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open MixStage MixStage.Market

/- S3V_69Found. The comparison target at width 2*N starts the infimum
   argument directly. Positivity follows from energy on the same frame. -/
namespace Selection
variable {T : Tower} {W : Coh} {gs : GaugeSpec T.E} {M : Mix T W a}
variable (S : Market gs M)
variable {N : ℕ}

set_option maxRecDepth 4096 in
/-- Common price inequality used below. -/
private lemma gain {e : ℚ} (he : 1 ≤ e) :
    (e:ℝ)/5 ≤ (1-(δ:ℝ))*e - 2*S.η := by
  have hr : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have ep : S.η ≤ returnPrecision * e :=
    mul_le_mul_of_nonneg_left ((min_le_left ..).trans hr) precision_pos.le
  have n : 1/5 ≤ 1-(δ:ℝ)-2*returnPrecision := by
    rw [returnPrecision, show 300 = 100+100+100 from rfl, pow_add, pow_add]
    norm_num [δ]
  have : 0 ≤ (e:ℝ) := by linarith
  linear_combination 2*ep + (e:ℝ)*n

variable {p q : Post a}

private def budgetMove (tw : p.Twin q) {e d w z : ℚ}
    (he : 0 < e) (hd : 2*e < d) (hw : d < w) (hz : d < z) : S.Move where
  p := p
  q := q
  twins := tw
  e := e
  w := w
  z := z
  w' := w-d
  z' := z-d
  pos := he
  posW' := sub_pos.mpr hw
  posZ' := sub_pos.mpr hz
  decW := by linarith
  decZ := by linarith
  room := by
    rw [sub_sub_cancel, sub_sub_cancel, ← add_div, ← two_mul]
    exact (div_lt_one (by linarith)).mpr hd

variable [Coh.Zonal W] [Energy M]
  (H : Post a → ℚ → ℝ → (Back W.G).Cut) (Y : Post a → ℕ → (Back W.G).Cut)

/-- Cut estimates are needed on the other valid copies of the return axis. -/
def cutBounds : Prop :=
  ∀ {p : Post a}, p.fr.Valid → p.Twin S.r → ∀ {w : ℚ}, 0 < w → ∀ s : ℝ,
    Coh.Regular W (S.aob p w) (H p w s) ∧
    Coh.cost W (S.aob p w) (H p w s) ≤ S.R*s*len (H p w s) ∧
    (s ≤ 0 → H p w s = ⊥)

/-- Retain the two sided gap of the merged admissibility test. -/
def inside : Prop :=
  ∀ {q : Post a}, q.fr.Valid → q.Twin S.r → ∀ {n : ℕ}, S.base ≤ n →
    M.Admissible gs S.v S.R S.c q n (Y q n) ∧
    Y q n ≤ H q n ((n:ℝ)/1000000)

/-- Actual market moves with valid endpoints. -/
def paid : Prop :=
  ∀ m : S.Move, m.p.fr.Valid → m.q.fr.Valid → m.p.Twin S.r → m.q.Twin S.r →
    ∀ {s t u v : ℝ}, m.Pays s t u v →
    H m.p m.w' u = ⊥ → H m.q m.z' v = ⊥ →
    M.Stripe gs S.c m.p m.q m.w m.z (H m.p m.w s) (H m.q m.z t) m.e

variable (bounds : cutBounds S H) (targets : inside S H Y) (align : paid S H)

private def Best (p : Post a) (N : ℕ) (z : ℕ × ℝ) : Prop :=
  M.Cheap S.R S.c p N z.1 (H p z.1 z.2) ∧
  ∀ {e : ℚ} {d : ℕ}, 1 ≤ e → d < z.1 → d ≤ 4*e →
    H p (↑z.1 - d) (z.2 - e/10) = ⊥

private def pick (p : Post a) (N) :=
  Classical.epsilon (Best S H p N)

private def cut (p : Post a) (N) :=
  H p (pick S H p N).1 (pick S H p N).2

set_option maxRecDepth 4096 in
omit [Coh.Zonal W] in
include bounds targets in
private lemma best (vp : p.fr.Valid) (tw : p.Twin S.r) (h : S.base ≤ N) : Best S H p N (pick S H p N) := by
  apply Classical.epsilon_spec
  let L := 2*N
  have large : S.base ≤ L := h.trans (by dsimp [L]; omega)
  let prices : Set ℝ := {y | ∃ (m : ℕ) (s : ℝ), 0 < m ∧ m ≤ L ∧
    H p m s ≠ ⊥ ∧ y = s - m/100}
  have start : (L:ℝ)/1000000 - L/100 ∈ prices := by
    have l := S.pos_width large
    refine ⟨L,(L:ℝ)/1000000,by exact_mod_cast l,le_rfl,?_,rfl⟩
    obtain ⟨adm,sub⟩ := targets vp tw large
    have rank := adm.rank
    rw [SupplyPrices.rank_host vp S.c l] at rank
    intro e
    rw [e] at sub
    rw [bot_unique sub,Cut.len_bot] at rank
    have hpos : (0:ℝ) < (L:ℚ) := by exact_mod_cast l
    exact (not_lt_of_ge rank) (by positivity)
  have pos {m : ℕ} {s : ℝ} (l : 0 < m) (ne : H p m s ≠ ⊥) : 0 < s :=
    lt_of_not_ge (fun h => ne ((bounds vp tw (by positivity : 0 < (m:ℚ)) s).2.2 h))
  have bdd : BddBelow prices := by
    refine ⟨-L/100, ?_⟩
    rintro _ ⟨m,s,l,u,ne,rfl⟩
    have : (m:ℝ) ≤ L := by exact_mod_cast u
    linarith [pos l ne]
  obtain ⟨_,⟨m,s,l,u,ne,rfl⟩,low⟩ := exists_lt_of_csInf_lt
    (show prices.Nonempty from ⟨_,start⟩)
    (lt_add_of_pos_right _ (show (0:ℝ) < 1/100 by norm_num))
  have bound : s - m/100 ≤ -(N:ℝ)/100 := by
    have big : (100000:ℝ) ≤ N := by exact_mod_cast S.large h
    refine low.le.trans ((add_le_add_left (csInf_le bdd start) _).trans ?_)
    dsimp [L]
    push_cast
    linarith
  have pm : 0 < (m:ℚ) := by positivity
  have nm : (N:ℝ) ≤ m := by linarith [pos l ne]
  refine ⟨(m,s), ⟨(bounds vp tw pm s).1, l, by exact_mod_cast nm, u, ne, ?_⟩, ?_⟩
  · exact ((bounds vp tw pm s).2.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show s ≤ m by linarith) S.pos.le) (Cut.len_nonneg _))
  · intro e d he lt dep
    change d < m at lt
    by_contra bad
    have new : (s - e/10) - (m-d:ℕ)/100 ∈ prices := by
      refine ⟨m-d, _, by omega, by omega, ?_, rfl⟩
      rw [Nat.cast_sub lt.le]
      exact bad
    have up := csInf_le bdd new
    rw [Nat.cast_sub lt.le] at up
    have a : (1:ℝ) ≤ e := by exact_mod_cast he
    have b : (d:ℝ) ≤ 4*e := by exact_mod_cast dep
    linarith

set_option maxRecDepth 4096 in
omit [Coh.Zonal W] in
include bounds targets align in
private lemma pair (vp : p.fr.Valid) (vq : q.fr.Valid)
    (tp : p.Twin S.r) (tq : q.Twin S.r) (tw : p.Twin q)
    {N N' : ℕ} (h : S.base ≤ N) (h' : S.base ≤ N') :
    M.Stripe gs S.c p q (pick S H p N).1 (pick S H q N').1 (cut S H p N) (cut S H q N') 1 := by
  have a := best S H Y bounds targets vp tp h
  have b := best S H Y bounds targets vq tq h'
  have l : 3 < (pick S H p N).1 := by have := a.1.lower; have := S.large h; omega
  have l' : 3 < (pick S H q N').1 := by have := b.1.lower; have := S.large h'; omega
  let m := budgetMove S tw (e := 1) (d := ↑(3:ℕ))
    (w := (pick S H p N).1) (z := (pick S H q N').1)
    zero_lt_one (by norm_num) (by exact_mod_cast l) (by exact_mod_cast l')
  refine align m vp vq tp tq ?_ (a.2 le_rfl l (by norm_num)) (b.2 le_rfl l' (by norm_num))
  unfold Move.Pays
  rw [show m.e = 1 from rfl]
  linarith [gain S le_rfl]

omit [Coh.Zonal W] [Energy M] in
private lemma restrict {m n e : ℚ} {X Y Z : (Back W.G).Cut}
    (al : M.Stripe gs S.c p q m n X Y e) (sub : Z ≤ Y) :
    M.Stripe gs S.c p q m n X Z e := by
  refine ⟨al.apart,al.le,sub.trans al.right,le_trans ?_ al.kill⟩
  apply sup_eq_right.mp
  rw [← SeedC03.Sheet.Rectangle.mul_sup, sup_eq_right.mpr sub]


set_option maxRecDepth 4096 in
omit [Coh.Zonal W] in
include bounds targets align in
private lemma compare (vp : p.fr.Valid) (vq : q.fr.Valid)
    (tp : p.Twin S.r) (tq : q.Twin S.r) (tw : p.Twin q) {n N : ℕ}
    (h : S.base ≤ n) (le : n ≤ N) :
    M.Stripe gs S.c p q (pick S H p N).1 n (cut S H p N) (Y q n) (n/100000) := by
  refine restrict (S := S) ?_ ((targets vq tq h).2)
  have a := best S H Y bounds targets vp tp (h.trans le)
  let e : ℚ := n/100000
  let d := ⌈3*e⌉₊
  have he : 1 ≤ e := by
    have : (100000:ℚ) ≤ n := by exact_mod_cast S.large h
    dsimp [e]; linarith
  have dep : (d:ℚ) ≤ 4*e :=
    (Nat.ceil_lt_add_one (show 0 ≤ 3*e by linarith)).le.trans (by linarith)
  have hd : 2*e < d := lt_of_lt_of_le (by linarith) (Nat.le_ceil (3*e))
  have lt : (d:ℚ) < n := dep.trans_lt (by dsimp [e] at *; linarith)
  have l : d < (pick S H p N).1 :=
    (show d < n by exact_mod_cast lt).trans_le (le.trans a.1.lower)
  let m := budgetMove S tw (show 0 < e by linarith) hd
    (w := (pick S H p N).1) (by exact_mod_cast l) lt
  refine align m vp vq tp tq (s := (pick S H p N).2) (t := (n:ℝ)/1000000) (u := (pick S H p N).2 - e/10)
    (v := 0) ?_ (a.2 he l dep) ((bounds vq tq m.posZ' 0).2.2 le_rfl)
  unfold Move.Pays
  rw [show m.e = e from rfl]
  have g := gain S he
  dsimp [e] at *
  push_cast at *
  linarith

set_option maxRecDepth 4096 in
include bounds targets align in
theorem found {f k l h : Post a} (vf : f.fr.Valid) (vk : k.fr.Valid)
    (vl : l.fr.Valid) (vh : h.fr.Valid) (t : List.Pairwise Post.Twin [S.r,f,k,l,h]) :
    M.Propagated gs S.v S.R S.c f k l h := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at t
  obtain ⟨⟨rf,rk,rl,rh⟩,⟨fk,fl,fh⟩,⟨kl,kh⟩,_⟩ := t
  exact ⟨{
    n₀ := S.base
    low := Y l
    high := Y h
    final := cut S H f
    key := cut S H k
    mF N := (pick S H f N).1
    mK N := (pick S H k N).1
    pos := S.large le_rfl
    lo_adm n := (targets vl (twin_symm rl) n).1
    hi_adm n := (targets vh (twin_symm rh) n).1
    final_cheap n := (best S H Y bounds targets vf (twin_symm rf) n).1
    key_cheap n := (best S H Y bounds targets vk (twin_symm rk) n).1
    key_final := pair S H Y bounds targets align vk vf (twin_symm rk) (twin_symm rf) (twin_symm fk)
    key_low := compare S H Y bounds targets align vk vl (twin_symm rk) (twin_symm rl) kl
    key_high := compare S H Y bounds targets align vk vh (twin_symm rk) (twin_symm rh) kh
    final_low := compare S H Y bounds targets align vf vl (twin_symm rf) (twin_symm rl) fl
    final_high := compare S H Y bounds targets align vf vh (twin_symm rf) (twin_symm rh) fh
    }⟩

end Selection

end

/- Simultaneous detection and comparison -/
section
open Conjectures.Bsd.SeedC03 (KB)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.SpineP677.Seeding
open MixStage

variable {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a} {p : Nat.Primes} {C : ℝ}

/-- A family simultaneously represented in the two coordinate systems. -/
def paired (S : Spectrum T W a) (M : Mix T W a) (i : Fin a) (k : Fin d → Post a) : Prop :=
  PostsOK k i ∧ (frames k).Valid ∧ (original (frames k)).Valid ∧
  (Marks.mk y (fun j => (k j).z) va (fun j => μ (k j).lane)).Valid ∧
  (Marks.mk y (fun j => (k j).z) va (fun j => mu (k j).lane)).Valid ∧
  Set.BijOn (mate k) (Y d) (frames k).mark ∧
  Set.BijOn (address (frames k).slots) ((original (frames k)).axes : Set ℕ)
    ((frames k).axes : Set ℕ) ∧
  S.Shows (encodedPen M (frames k).slots) (encodedRow a)

section
variable [W.Strict] [W.C.Linear KB] [Laws M]
  (hs : SpectrumLaws S) (real : Realizes M S)

include hs real in
theorem certify {i : Fin a} {k : Fin d → Post a} (ok : PostsOK k i)
    (marks : (Marks.mk y (fun j => (k j).z) va (fun j => mu (k j).lane)).Valid) :
    paired S M i k := by
  have v := ((PlaceLeaves.pinned_valid_iff ok.spread).mp marks).1
  exact ⟨ok,v,original_valid k,PlaceLeaves.marks_valid ok.spread,marks,
    PlaceLeaves.mate_bij ok.spread,address_axes v,encoded_shows hs real _⟩

include hs real in
theorem fresh (last : Post a) (d : ℕ) :
    ∃ k : Fin d → Post a, paired S M last.lane.1 k ∧
      (∀ j, last.Apart (k j)) ∧ (∀ j, (original last.fr).Apart (original (k j).fr)) := by
  obtain ⟨k,ok,_,away,_,_,marks⟩ := PlaceLeaves.exists_valid_marks last.lane.1 last.fr.axes d
  have disj (j) : last.Apart (k j) := by
    refine ⟨Finset.disjoint_left.mpr ?_⟩
    intro n hn h
    apply Finset.disjoint_left.mp away
      (Finset.mem_union_left _ (Finset.mem_union_left _ hn))
    have le : (k j).fr ≤ frames k :=
      Finset.le_sup (f := fun t => (k t).fr) (Finset.mem_univ j)
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (le.1 h)
    · obtain ⟨l,hl,hk⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,le.2 hl,hk⟩)
  exact ⟨k,certify hs real ok marks,disj,fun j => original_apart (disj j)⟩

include hs real in
theorem unit_row (i : Fin a) (n : Fin 5) : paired S M i (fun _ : Fin 1 => post n i) := by
  have ok : PostsOK (fun _ : Fin 1 => post n i) i :=
    ⟨fun j k h => (h (Subsingleton.elim j k)).elim,fun _ => rfl⟩
  apply certify hs real ok
  refine (PlaceLeaves.pinned_valid_iff ok.spread).mpr
    ⟨(PlaceLeaves.frames_valid_iff ok.spread).mpr (fun _ => row_valid i n),?_⟩
  intro j
  have := i.pos
  simp only [post,Nat.mul_add]
  omega

end

variable [Coh.Zonal W]

/-- A single bank is chosen before the family. Both of its actual joint cost
    statements and its complete vertical data are retained. -/
def banks (S : Spectrum T W a) (gs : GaugeSpec T.E) (M : Mix T W a)
    (Ps : GoodSet) (C : ℝ) : Prop :=
  ∀ (i : Fin a) {d : ℕ}, 0 < d → ∀ {w : ℚ}, 0 < w → ∀ t : Fin d → ℚ,
    ∃ b : Bank W T.E, b.Vertical Ps d w ∧
      ∀ {k : Fin d → Post a}, paired S M i k → ∀ {A : ℚ}, 0 < A →
        Translation.Joint gs M Ps C (b.loom gs M k t A) k w A

open MixStage.Detect

/-- Signed echo estimate on the selected system. The time and dimension
    precede the choice of last post, crew, and digits as in C14. -/
def echoes (S : Spectrum T W a) (gs : GaugeSpec T.E) (M : Mix T W a)
    (Ps : GoodSet) (C : ℝ) (v : W.Place) : Prop :=
  ∃ (ω : ℚ) (m : ℤ), 0 < ω ∧ 0 < m ∧
    ∀ D : ℝ, ∃ time > D, ∃ d : ℕ, 0 < d ∧
      ∀ (last : Post a), last.fr.Valid → ∀ (k : Fin d → Post a), paired S M last.lane.1 k →
        (∀ j, last.Apart (k j)) → (∀ j, (original last.fr).Apart (original (k j).fr)) →
        (∀ {w : ℚ}, 0 < w → ∀ t : Fin d → ℚ, ∃ b : Bank W T.E, b.Vertical Ps d w ∧
          ∀ {A : ℚ}, 0 < A → Translation.Joint gs M Ps C (b.loom gs M k t A) k w A) →
        dummyCost gs M ω last < (returnPrecision/2) * time →
        ∀ t : Fin d → ℚ, ∃ e, Edge e ∧ Output gs M v time ω last (tune m e t)

set_option maxRecDepth 4096 in
theorem simultaneous [W.C.Linear KB] [Laws M] {v : W.Place}
    (hs : SpectrumLaws S) (real : Realizes M S) (bank : banks S gs M Ps C)
    (supply : echoes S gs M Ps C v) (B : ℝ)
    (posts : Fin a → Post a) (valid : ∀ i, (posts i).fr.Valid) :
    ∃ R > B, ∃ c : Fin a → ℤ, ∀ i,
      B * R < (c i : ℝ)^2 ∧ M.Returns gs v R (c i) (posts i) := by
  obtain ⟨ω,m,hω,hm,supply⟩ := supply
  have ep : 0 < returnPrecision / 2 := by unfold returnPrecision; positivity
  have larges : ∀ᶠ t : ℝ in atTop, ∀ i,
      dummyCost gs M ω (posts i) < (returnPrecision / 2) * t :=
    eventually_all.mpr fun i =>
      (eventually_gt_atTop (dummyCost gs M ω (posts i) / (returnPrecision / 2))).mono
        (fun _ h => (div_lt_iff₀' ep).mp h)
  obtain ⟨D,hD⟩ := eventually_atTop.1 larges
  obtain ⟨time,ht,d,hd,get⟩ := supply (max D (B * ω))
  obtain ⟨dle,high⟩ := max_lt_iff.mp ht
  refine ⟨time / ω, (lt_div_iff₀ (by positivity : 0 < (ω:ℝ))).mpr high, ?_⟩
  obtain ⟨t,growth⟩ := far m hm d (B * (time / ω))
  have per (i : Fin a) : ∃ z : ℤ,
      B * (time / ω) < (z : ℝ)^2 ∧ M.Returns gs v (time / ω) z (posts i) := by
    obtain ⟨k,ok,sep,orig⟩ := fresh hs real (posts i) d
    obtain ⟨e,edge,out⟩ := get (posts i) (valid i) k ok sep orig (by
      intro w hw t
      obtain ⟨b,vert,joint⟩ := bank (posts i).lane.1 hd hw t
      exact ⟨b,vert,joint ok⟩) (hD time dle.le i) t
    obtain ⟨z,eq,big⟩ := growth e edge
    rw [eq] at out
    exact ⟨z,big,read_return hω out⟩
  exact ⟨fun i => (per i).choose,fun i => (per i).choose_spec⟩

/-- Prime estimates require just one common bank for the three sides.
    The five rows provide the third post without a fresh invalid twin. -/
def atPrimes (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet)
    (C : ℝ) (p : Nat.Primes) : Prop :=
  ∀ R : ℝ, 1 ≤ C → 10^80 * C ≤ 1/10^13 * R →
  ∀ p' : Nat.Primes, p ∈ Ps → p' ∈ Ps → p ≠ p' →
  ∀ (c : ℚ) (i : Fin a),
  (post 3 i).Twin (post 4 i) → (post 3 i).Twin (post 2 i) → (post 4 i).Twin (post 2 i) →
  (frames (fun n : Fin 5 => post n i)).Valid →
  ∀ b : Bank W T.E, b.Vertical Ps 1 1 →
    (∀ n : Fin 5, ∀ {A : ℚ}, 0 < A →
      let k := fun _ : Fin 1 => post n i
      Translation.Joint gs M Ps C (b.loom gs M k (fun _ => c) A) k 1 A) →
    ∀ n : ℕ, 0 < n → ∃ H : ℝ, 0 < H ∧
    let ρ := min (0.1 * (n : ℝ) * H) 0.0001
    ∀ᶠ q : Nat.Primes in cofinite, q ∈ Ps → ∀ X Y : (Back W.G).Cut,
      M.Admissible gs (W.place (some p)) R c (post 3 i) n X →
      M.Admissible gs (W.place (some p)) R c (post 4 i) ((q.val : ℚ) * (n : ℚ)) Y →
      ∀ d, Compare.AtPrime gs M c (post 3 i) (post 4 i) n q (ρ * logPrime q) X Y d

theorem comparison [W.C.Linear KB] [Laws M] (hs : SpectrumLaws S) (real : Realizes M S)
    (bank : banks S gs M Ps C) (one : 1 ≤ C) (hp : p ∈ Ps)
    (beam : atPrimes gs M Ps C p) {R : ℝ} (hR : 10^93 * C ≤ R) (c : ℚ) (i : Fin a) :
    M.Comparable gs (W.place (some p)) R c (post 3 i) (post 4 i) := by
  have big : 10^80 * C ≤ 1/10^13 * R := by
    linear_combination (1/10^13) * hR
  obtain ⟨b,vert,joint⟩ := bank i (d := 1) (w := 1) zero_lt_one zero_lt_one (fun _ => c)
  obtain ⟨p',hp',ne⟩ := Ps.exists_mem_ne p
  intro n hn
  obtain ⟨H,hH,ev⟩ := beam R one big p' hp hp' ne.symm c i
    (twin (by decide) _) (twin (by decide) _) (twin (by decide) _)
    (rows_valid i) b vert (fun r => joint (unit_row hs real i r)) n hn
  let ρ := min (0.1 * (n : ℝ) * H) 0.0001
  refine ⟨ρ,lt_min (by positivity) (by norm_num), (min_le_right ..).trans (by norm_num),?_⟩
  filter_upwards [ev, Ps.eventually_mem] with q w hq X Y ax ay d
  exact Compare.hit (w hq X Y ax ay d)

end

/- Support and independent points -/
section
open Conjectures.Bsd.SeedC03 (KB)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.SpineP677.Seeding
open MixStage

variable {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a} {p : Nat.Primes} {C : ℝ}

open Conjectures.Bsd.SpineP677.P709 (JointAt)
open Conjectures.Bsd.LowerDirectFasttrack
open Conjectures.Bsd.BridgeLowerMega (HasOrder)

section
variable [Coh.Zonal W]

/-- All four estimates refer to the very same tower, system, gauge and
    chosen prime. The return row is specified before quantifying markets. -/
def estimates (S : Spectrum T W a) (gs : GaugeSpec T.E) (M : Mix T W a)
    (Ps : GoodSet) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ banks S gs M Ps C ∧ ∃ p ∈ Ps,
    echoes S gs M Ps C (W.place (some p)) ∧ atPrimes gs M Ps C p ∧
    (∀ (i : Fin a) (L : Market gs M), L.r = post 1 i → L.v = W.place (some p) →
      ∃ H Y, Selection.cutBounds L H ∧ Selection.inside L H Y ∧ Selection.paid L H) ∧
    (∀ (i : Fin a) {R : ℝ} {c : ℚ}, 0 < R →
      ∀ b : M.Found gs (W.place (some p)) R c (post 0 i) (post 2 i) (post 3 i) (post 4 i),
        Support.Tests b)

set_option maxRecDepth 4096 in
theorem propagate [Energy M] {R : ℝ} {c : ℚ} (i : Fin a)
    (supply : ∀ L : Market gs M, L.r = post 1 i → L.v = W.place (some p) →
      ∃ H Y, Selection.cutBounds L H ∧ Selection.inside L H Y ∧ Selection.paid L H)
    (hR : max 1 (gs.wallCost / Market.δ) ≤ R)
    (ret : M.Returns gs (W.place (some p)) R c (post 1 i)) :
    M.Propagated gs (W.place (some p)) R c (post 0 i) (post 2 i) (post 3 i) (post 4 i) := by
  obtain ⟨b,X,entry⟩ := ret
  obtain ⟨rp,cost⟩ := max_le_iff.mp hR
  have bound := (div_le_iff₀ (by exact_mod_cast Market.δ_pos)).mp cost
  let L : Market gs M :=
    ⟨W.place (some p),W.place_weight _,W.extended _,R,zero_lt_one.trans_le rp,
      bound,c,post 1 i,b,X,entry⟩
  obtain ⟨H,Y,cut,target,paid⟩ := supply L rfl rfl
  exact Selection.found L H Y cut target paid (row_valid i 0) (row_valid i 2)
    (row_valid i 3) (row_valid i 4) (five i)

/- C15/StageProof on the separated W32 rows. The single scale works
    simultaneously in every direction, above an arbitrary lower bound. -/
set_option maxRecDepth 4096 in
theorem supportsAbove [W.C.Linear KB] [Laws M] [Energy M]
    (hs : SpectrumLaws S) (real : Realizes M S) (data : estimates S gs M Ps) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ < R ∧ 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ,
      200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧ M.SupportedAt gs (post 0 i) R c := by
  obtain ⟨C,one,bank,p,hp,supply,beam,prices,tests⟩ := data
  let D := max (max R₀ (200 * (a : ℝ))) (max (max 1 (gs.wallCost / Market.δ)) (10^93*C))
  obtain ⟨R,hR,c,ret⟩ := simultaneous hs real bank supply D (post 1) (fun i => row_valid i 1)
  obtain ⟨small,large⟩ := max_lt_iff.mp hR
  have ca : 200 * (a : ℝ) ≤ D := (le_max_right ..).trans (le_max_left ..)
  have pos : 0 < R := lt_of_le_of_lt ((by positivity : 0 ≤ 200 * (a : ℝ)).trans ca) hR
  refine ⟨R,(max_lt_iff.mp small).1,pos,?_⟩
  intro i
  have cmp := comparison hs real bank one hp beam (le_max_right .. |>.trans large.le) (c i) i
  obtain ⟨b⟩ := propagate i (prices i) ((le_max_left ..).trans large.le) (ret i).2
  refine ⟨c i,?_,Support.finish b (tests i pos b) pos (twin (by decide) i).apart cmp⟩
  rw [Rat.cast_intCast]
  exact (mul_le_mul_of_nonneg_right ca pos.le).trans (ret i).1.le

end

/-- Enter the checked W32 independence proof at sites. -/
theorem pointsOfSupport [T.Laws] [T.Levels] [T.Bridge] [W.Here]
    [Laws M] [Action M gs] [Fibres M gs (canonical T)] (ha : 0 < a)
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs) (support : Endpoint.W32.Supported gs M) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  have axis := (Stage3AxisCenterL1 T a ha).2.2.2 gs center
  have rect := Stage3AxisRectangleL2 T a ha gs
  have ops := (Stage3AxisTicketsL3 T a W gs).2 M (ofAction gs M) (unitAdm rules) test
  obtain ⟨r⟩ := sites support
  exact ⟨r.P,independent ha ops (splitFromAxis ha axis rect) (descentFromRules rules) r⟩

theorem pointsOfJoint [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    {hd : HorizontalData W T.E} (joint : JointAt Ps gs hd M)
    (hs : SpectrumLaws S) (real : Realizes M S) (data : estimates S gs M Ps) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  obtain ⟨core,en,tr,_,cfg,rules,center,test,_⟩ := joint
  let : Laws M := core.toLaws
  let : Action M gs := core.toAction
  let : Fibres M gs (canonical T) := fibresOfCore hd
  obtain ⟨R,_,pos,all⟩ := supportsAbove hs real data 0
  exact pointsOfSupport cfg.pos rules center test (M := M) ⟨R,pos,all⟩

end

/- Order, trace and room -/
section
open Conjectures.Bsd.SeedC03 (KB)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.SpineP677.Seeding
open MixStage

variable {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a} {p : Nat.Primes} {C : ℝ}

open Conjectures.Bsd.SpineP677.P709 (JointAt)
open Conjectures.Bsd.LowerDirectFasttrack
open Conjectures.Bsd.RadcomMegaC07C08 (curveTr cohN)
open Conjectures.Bsd.RadcomC08Spine (rotor HasTapes)
open Conjectures.Bsd.SeedC07 (QGroup Rotation PhaseRF)

/-- Keep one set of primes and one realization all the way to the sites. -/
def realization (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled) (_ : Coh.RRegular D P)
    (S : Spectrum T D a) (gs : GaugeSpec T.E) (hd : HorizontalData D T.E) (N : Mix T D a),
    SpectrumLaws S ∧ JointAt P gs hd N ∧ Realizes N S ∧ estimates S gs N P

theorem points [T.Laws] [T.Levels] [T.Bridge] (data : realization T Ps a) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  obtain ⟨D,dc,dt,ds,dr,U,g,h,N,law,joint,real,est⟩ := data
  exact pointsOfJoint joint law real est

/-- The direct route enters W32 below the global propagation field. -/
theorem seedOfOrder
    (produce : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
      0 < a → BridgeLowerMega.HasOrder T.E.a T.E.b a → ∃ P, realization T P a) : SeedPoints := by
  intro A B h k hk ord
  obtain ⟨T,eq,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A,B,h⟩
  have hT : BridgeLowerMega.HasOrder T.E.a T.E.b k := by rw [eq]; exact ord
  obtain ⟨P,r⟩ := produce T k hk hT
  have family := points r
  rw [eq] at family
  exact family

theorem rankOfOrder
    (produce : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
      0 < a → BridgeLowerMega.HasOrder T.E.a T.E.b a → ∃ P, realization T P a) :
    RankLowerIndependentRationalProp :=
  independentOfSeed (seedOfOrder produce)

theorem rankOfTrace (trace : TraceTask)
    (produce : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
      0 < a → SpineP677.RampLaw (curveTr T.E) a → ∃ P, realization T P a) :
    RankLowerIndependentRationalProp :=
  rankOfOrder fun T _ _ _ a ha ord => produce T a ha (rampOfOrder trace (E := T.E) ord)

section
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.RadcomC08Spine

/-- Use just the trace and the C09 to C10 packet service on an actual ready phase. -/
theorem room [SeedC04.EvalTheory] [SeedC03.Sheet.UPTheory] [PhasePriceTheory] [PriceTheory]
    [W.Here] [W.Dense] [W.Trimmed] [RadcomC06Faithful.Monster W] [W.Scaled] [W.TorComplete]
    {G : QGroup} {R : Rotation (W.evalBase Ps) G} {F : PhaseRF W Ps G}
    {t : Nat.Primes → ℤ} (rooms : RoomTask) (ha : 0 < a) (ramp : SpineP677.RampLaw t a)
    (full : G.Full) (trc : R.Trace t) (ready : F.Ready R) :
    HasTapes (rotor R) ∧ ∃ r : SpineP677.C10.Room W G a, r.Φ = (rotor R).action ∧ r.Good := by
  have law : RotorLaws := by
    intro V _ P G R h
    exact ClosureC08PersistenceAux.rotor_law h
  obtain ⟨coll,energy,liftRoom⟩ := @rooms inferInstance inferInstance
  obtain ⟨tapes,packet⟩ := packetOfPhase law energy ramp full trc ready
  let : (rotor R).Law := law ready.rotation_haar
  exact ⟨tapes,liftRoom full (rotor R) ha packet⟩

/-- The phase and the room construction are selected without a rank
    or order oracle. The room, the spectrum and all place data must
    have the same prime set. -/
def fromPhases [SeedC04.EvalTheory] [SeedC03.Sheet.UPTheory]
    (target : ∀ (T : Tower) [T.Bridge], GoodSet → ℕ → Prop) : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (W : Coh) [RadcomMegaC07C08.Coords W]
    [W.Dense] [W.Trimmed] [RadcomC06Faithful.Monster W] [W.TorComplete] [W.Scaled]
    (P : GoodSet) [RadcomC06Faithful.RRegular W P]
    (Y : TowerUnified.Tests T (cohN W)) (K : ℝ),
    Book2Keep.Bookable2 W → (∃ d, SeedC04.Sep.CatSep d (cohN W)) → C07InputFixed P Y K →
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      G.Full ∧ R.Haar ∧ R.Trace (curveTr T.E) ∧ F.Ready R ∧ F.fam.ρ = 1 ∧
      (HasTapes (rotor R) → ∀ a : ℕ, 0 < a → ∀ r : SpineP677.C10.Room W G a,
        r.Φ = (rotor R).action → r.Good → target T P a)

theorem rankOfRooms [SeedC04.EvalTheory] [SeedC03.Sheet.UPTheory] [PhasePriceTheory]
    [PriceTheory] (trace : TraceTask) (rooms : RoomTask) (supply : PhaseSupply)
    {target : ∀ (T : Tower) [T.Bridge], GoodSet → ℕ → Prop}
    (prepare : fromPhases target)
    (finish : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (P : GoodSet) (a : ℕ),
      target T P a → realization T P a) : RankLowerIndependentRationalProp := by
  apply rankOfTrace trace
  intro T laws levels bridge a ha ramp
  obtain ⟨W,co,dense,trim,mon,tor,scale,P,reg,Y,K,book,sep,input⟩ := supply T
  obtain ⟨G,R,F,full,_,trc,ready,_,next⟩ := prepare T W P Y K book sep input
  obtain ⟨tapes,r,eq,good⟩ := room rooms ha ramp full trc ready
  exact ⟨P,finish T P a (next tapes a ha r eq good)⟩

end

end

/- Rigid walls and actual packets -/
section
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.SpineP677.Seeding
open MixStage

variable {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a} {p : Nat.Primes} {C : ℝ}

open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.SpineP677.P709
open Conjectures.Bsd.LowerDirectFasttrack

/- The zero section multiplication and wall split are the positive
   steps from SupplyPrices, using the original P709 rigid gauge. -/
namespace Rigid
open CategoryTheory
open SeedC03.HeckeWeil.AR
open SeedEcTower SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15.LitMult
open MegaC14C15.Endpoint.W32.L.CenterProof
open Curve

section

theorem section_mul (E : Curve) (i j : ℕ) :
    wallSection E (rigidGauge E) .E 0 (i+j) =
    wallSection E (rigidGauge E) .E 0 i * wallSection E (rigidGauge E) .E 0 j := by
  let t := - E.points KB 0
  let f := theta E (rigidGauge E) .E KB
  let L := E.theta KB
  change ((i+j) • L).cpull (Space.translate t) ((i+j) • L) 0 (f ^ (i+j)) =
    (i • L).cpull (Space.translate t) (i • L) 0 (f ^ i) *
    (j • L).cpull (Space.translate t) (j • L) 0 (f ^ j)
  rw [add_smul, pow_add]
  exact (thetaReady (E := E) 0 (n := i) (smul_zero _)).cpull_mul
    (thetaReady (E := E) 0 (n := j) (smul_zero _)) _ _

theorem even_k (s : ℚ) (D : ℕ) : Even (k s D) := by
  unfold k RadcomC14C15A.usize
  exact (show Even (8 : ℕ) by decide).mul_right _

theorem wall_mul (E : Curve) {v : QRow ℕ} (vi : v.Integral kbI.isSome (fun _ => Color.E) color)
    {i j : ℕ} (hi : Even i) (hj : Even j) :
    rowPull E .E v (i+j) (wallSection E (rigidGauge E) .E 0 (i+j)) =
    rowPull E .E v i (wallSection E (rigidGauge E) .E 0 i) *
    rowPull E .E v j (wallSection E (rigidGauge E) .E 0 j) := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  have hstandard : (j • v.sq).Standard kbI.isSome color := by
    obtain ⟨n, hn⟩ := hj
    rw [hn, ← mul_two, mul_smul]
    exact vi.sq.doubled.standard.nsmul _
  unfold rowPull
  rw [section_mul, add_smul, add_smul, MegaC14C15.Ec.wLine, E.width_add kbI hstandard]
  exact (E.ready_row kbI vi hi).cpull_mul (E.ready_row kbI vi hj) _ _

open MegaC14C15.Mix
open SeedC03 (Coh)
open MixStage
variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} {p : Post a}

theorem marker_row (ok : p.fr.Valid) : p.fr.Row (QMat.unitRow p.z) := by
  have mem : p.z ∈ p.fr.mark := Finset.mem_singleton_self _
  refine ⟨?_, ?_, ?_⟩
  · have u := QMat.Graded.unitRow (K := Color.intCoeff True) (c := color) p.z
    rw [ok.color_mark _ mem] at u
    exact ⟨u.color, fun i j => u.mem i j⟩
  · intro i j nz
    by_contra out
    have ne : j ≠ p.z := fun eq => out (eq.symm ▸ mem)
    exact nz (by simp [QMat.unitRow, QMat.single_apply, ne])
  · intro eq
    have h := congrArg (fun f : QRow ℕ => f () p.z) eq
    simp [QMat.unitRow, QMat.single_apply] at h

theorem split_zero (E : Curve) (ok : p.fr.Valid) {t s : ℚ} (ht : 0 ≤ t) (hl : t ≤ s) :
    wall E (rigidGauge E) .E (QMat.unitRow p.z) 0 s =ᶠ[divFilter]
      wall E (rigidGauge E) .E (QMat.unitRow p.z) 0 t *
      wall E (rigidGauge E) .E (QMat.unitRow p.z) 0 (s-t) := by
  have row := marker_row ok
  have vi : (QMat.unitRow p.z).Integral kbI.isSome (fun _ => Color.E) color :=
    ⟨row.integral.color, fun i j => row.integral.mem i j⟩
  filter_upwards [wallDegrees (ht.trans hl) 1 (by decide), wallDegrees ht 1 (by decide),
    wallDegrees (sub_nonneg.mpr hl) 1 (by decide)] with D hs h1 h2
  have eq : k s D = k t D + k (s-t) D := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_add, hs.1, h1.1, h2.1]
    ring
  rw [Pi.mul_apply]
  unfold wall
  rw [eq]
  exact wall_mul E vi (even_k _ _) (even_k _ _)
end

section
variable [Coh.Zonal W] [Laws M] [Action M (rigidGauge T.E)] [Energy M]

omit [Energy M] in
theorem regular {q : Post a} (ok : q.fr.Valid) (c : ℚ) {w s : ℚ} (hw : 0 < w)
    (hs : 0 ≤ s) (lt : s < w) :
    Coh.Regular W (M.host c q w) (M.origin (rigidGauge T.E) c q w s) := by
  refine SupplyPrices.regular_origin ok c hw hs lt ?_ (fun _ ht hl => split_zero T.E ok ht hl)
  exact fun _ ht _ => wallAdmissible T.E a 0 (marker_row ok) ht

set_option maxRecDepth 4096 in
theorem packets {q : Post a} (ok : q.fr.Valid) (c : ℚ) {w : ℚ} (hw : 0 < w) :
    ∀ᶠ R : ℝ in atTop, ∀ v : W.Place,
      M.Return (rigidGauge T.E) v R c q w
        (M.origin (rigidGauge T.E) c q w (returnPrecision*w)) ∧
      M.Admissible (rigidGauge T.E) v R c q w
        (M.origin (rigidGauge T.E) c q w (1/10^8*w)) := by
  have reg (n : ℕ) (hn : 0 < n) :
      Coh.Regular W (M.host c q w) (M.origin (rigidGauge T.E) c q w (1/10^n*w)) := by
    have h : (1:ℚ) < 10^n := one_lt_pow₀ (by norm_num) hn.ne'
    have r := regular (M := M) ok c hw (by positivity : 0 ≤ (1:ℚ)/10^n*w)
      (mul_lt_of_lt_one_left hw ((div_lt_one (by positivity)).mpr h))
    push_cast at r
    exact r
  filter_upwards [SupplyPrices.return_at_origin ok hw (reg 300 (by decide)),
    SupplyPrices.admissible_at_origin ok hw (reg 8 (by decide))] with R ret adm
  exact fun v => ⟨ret v,adm v⟩

/-- For the actual origin candidate, rank, regularity and the symmetric
    gap are automatic at every required width. Only the uniform cost
    bound and inclusion in the proposed cut remain. -/
theorem inside_origin_iff (L : Market (rigidGauge T.E) M)
    (H : Post a → ℚ → ℝ → (Back W.G).Cut) :
    let Y := fun (q : Post a) (n : ℕ) =>
      M.origin (rigidGauge T.E) L.c q n (1/10^8*(n:ℝ))
    Selection.inside L H Y ↔
      ∀ {q : Post a}, q.fr.Valid → q.Twin L.r → ∀ {n : ℕ}, L.base ≤ n →
        Coh.cost W (M.host L.c q n) (Y q n) ≤ 1/10^40 * (L.R * (n:ℝ)) * len (Y q n) ∧
        Y q n ≤ H q n ((n:ℝ)/1000000) := by
  intro Y
  constructor
  · intro h q v tw n hn
    have paid := (h v tw hn).1.cost
    rw [Rat.cast_natCast] at paid
    exact ⟨paid,(h v tw hn).2⟩
  intro h q v tw n hn
  have hw := L.pos_width hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast hw
  have reg := regular (M := M) v L.c hw (by positivity : 0 ≤ (1:ℚ)/10^8*n)
    (mul_lt_of_lt_one_left hw (by norm_num))
  push_cast at reg
  refine ⟨⟨reg,hw,?_,?_,?_⟩,(h v tw hn).2⟩
  · rw [SupplyPrices.rank_host v L.c hw]
    refine le_trans (le_min ?_ ?_) (SupplyPrices.depth_bounds v L.c hw _).1
    · rw [Rat.cast_natCast]
      exact mul_le_mul_of_nonneg_right (by norm_num) pos.le
    · exact mul_le_of_le_one_left (by positivity) (by norm_num)
  · rw [Rat.cast_natCast]
    exact (h v tw hn).1
  · dsimp only [Y]
    rw [Rat.cast_natCast,SupplyPrices.self_breach]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) L.pos.le) pos.le)
      (SeedC03.Sheet.Cut.len_nonneg _))

/-- A single threshold for all five rows and directions at fixed centers.
    This does not put a growth condition on the centers. -/
def fivePackets (M : Mix T W a) : Prop :=
  ∀ (c w : Fin a → Fin 5 → ℚ), (∀ i n, 0 < w i n) →
    ∀ᶠ R : ℝ in atTop, ∀ i n, ∀ v : W.Place,
      M.Returns (rigidGauge T.E) v R (c i n) (post n i) ∧
      M.Admissible (rigidGauge T.E) v R (c i n) (post n i) (w i n)
        (M.origin (rigidGauge T.E) (c i n) (post n i) (w i n) (1/10^8*w i n))

theorem five_packets : fivePackets M := by
  intro c w hw
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro n
  filter_upwards [packets (M := M) (row_valid i n) (c i n) (hw i n)] with R h
  exact fun v => ⟨⟨_,_,(h v).1⟩,(h v).2⟩

end
end Rigid

/-- All the C13 assumptions here are the actual PC2 interfaces. Neither
    estimates nor a place service is needed for this finite family. -/
theorem rowsOfExtension [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    (S : Spectrum T W a) (hs : SpectrumLaws S) (hd : HorizontalData W T.E)
    (cfg : C15.Final T W Ps a) (ext : MarkerExtension T a (rigidGauge T.E) hd) :
    ∃ N : Mix T W a, JointAt Ps (rigidGauge T.E) hd N ∧ Realizes N S ∧
      (∀ i, paired S N i (fun n : Fin 5 => post n i)) ∧ Rigid.fivePackets N := by
  obtain ⟨rules,center,test⟩ := rigidArithmetic T cfg.pos
  obtain ⟨N,joint,real⟩ := jointOfSpectrum S hs cfg rules center test (wallAdmissible T.E a) ext
  let : Core N (rigidGauge T.E) hd (canonical T) := joint.1
  let : Energy N := joint.2.1
  exact ⟨N,joint,real,fun i => certify hs real (rows_ok i) (rows_marks i).2,Rigid.five_packets⟩

/-- The complete marker extension, augmented on the chosen extension
    by the local estimates. The family of seeds keeps its all-width domain. -/
def extendAt [T.Bridge] [Coh.Coords W] (S : Spectrum T W a) (P : GoodSet)
    (hd : HorizontalData W T.E) : Prop :=
  ∀ A : Lane a → Pen T W.C, SeedV A →
    ∃ N : Mix T W a, Core N (rigidGauge T.E) hd (canonical T) ∧
      (∀ l, N.pen ⟨∅,{l}⟩ = A l) ∧ MarkerEnergy N ∧ MarkerTransfer N (rigidGauge T.E) ∧
      (JointAt P (rigidGauge T.E) hd N → Realizes N S → estimates S (rigidGauge T.E) N P)

theorem markerExtension [T.Bridge] [Coh.Coords W] {hd : HorizontalData W T.E}
    (e : extendAt S Ps hd) : MarkerExtension T a (rigidGauge T.E) hd := by
  intro A seed
  obtain ⟨N,core,lanes,en,tr,_⟩ := e A seed
  exact ⟨N,core,lanes,en,tr⟩

theorem realizeRigid [T.Laws] [T.Levels] [T.Bridge] [dc : Coh.Coords W] [dt : W.TorComplete]
    [ds : W.Scaled] [dr : Coh.RRegular W Ps] (S : Spectrum T W a) (hs : SpectrumLaws S)
    (hd : HorizontalData W T.E) (cfg : C15.Final T W Ps a) (ext : extendAt S Ps hd) :
    realization T Ps a := by
  obtain ⟨rules,center,test⟩ := rigidArithmetic T cfg.pos
  have witness := build S hs cfg hd rules center test
    (fun N => JointAt Ps (rigidGauge T.E) hd N → Realizes N S → estimates S (rigidGauge T.E) N Ps)
  obtain ⟨N,joint,real,data⟩ := witness (by
    intro A seed _ _
    obtain ⟨N,core,lanes,marker,tr,cost⟩ := ext A seed
    refine ⟨N,core,lanes,marker,?_,cost⟩
    intro energy
    exact (transfer_iff_marker (hd := hd) cfg.sat rules (wallAdmissible T.E a)).mpr tr)
  exact ⟨W,dc,dt,ds,dr,S,rigidGauge T.E,hd,N,hs,joint,real,data joint real⟩

end

/- Transport and conclusion -/
section
open Conjectures.Bsd.SeedC03 (KB)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.SpineP677.Seeding
open MixStage

variable {T : Tower} {W : Coh} {Ps : GoodSet} {gs : GaugeSpec T.E}
  {M : Mix T W a} {S : Spectrum T W a} {p : Nat.Primes} {C : ℝ}

open Conjectures.Bsd.SeedEcTower (QMat HMat)
open Conjectures.Bsd.SpineP677.P709
open Conjectures.Bsd.LowerDirectFasttrack

theorem lane_mem (k : Fin d → Post a) (j : Fin d) : (k j).lane ∈ (frames k).slots := by
  rw [PlaceLeaves.frames_slots]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem gram_address (k : Fin d → Post a) (i j : Fin d) (r t : Fin 4) :
    let f := address (frames k).slots
    (frames k).gram.mat (f (μ (k i).lane r)) (f (μ (k j).lane t)) =
      if (k i).lane.1 = (k j).lane.1 ∧ r = t then 1 else 0 := by
  dsimp only
  rw [address_mu (lane_mem k i),address_mu (lane_mem k j)]
  exact Inc.gram_mu _ (lane_mem k i) (lane_mem k j) r t

/-- On the entire crew the original centered width renames to the
    actual matrix used in the host, for every rational center. -/
theorem ray_address (k : Fin d → Post a) (i : Fin d) (c : ℚ) :
    (QMat.unitRow (k i).z - c • QMat.unitRow (μ (k i).lane 0)).sq.ren
      (address (frames k).slots) = (k i).ray c := by
  let u := QMat.unitRow (k i).z - c • QMat.unitRow (μ (k i).lane 0)
  let f := address (frames k).slots
  have fix : f (k i).z = (k i).z := by
    apply address_fixed
    unfold Post.z xi
    omega
  have eq : u.renR f = QMat.unitRow (k i).z - c • QMat.unitRow (k i).u := by
    unfold u
    rw [QMat.renR_sub,QMat.renR_rat_smul,QMat.renR_unitRow,QMat.renR_unitRow,fix]
    rw [show f (μ (k i).lane 0) = (k i).u from address_mu (lane_mem k i) 0]
  apply HMat.ext
  change (u.adj * u).ren f f = _
  rw [QMat.ren_mul,← QMat.adj_renR,eq]
  rfl

theorem host_address [Energy M] {i : Fin a} {k : Fin d → Post a}
    (pk : paired S M i k) (j : Fin d) (c : ℚ) {w : ℚ} (hw : 0 < w) :
    let b := (QMat.unitRow (k j).z - c • QMat.unitRow (μ (k j).lane 0)).sq
    let A := w • b.ren (address (frames k).slots)
    (k j).fr.OK A ∧ W.r (M.obj (k j).fr A) = (w : ℝ) := by
  have v := (PlaceLeaves.frames_valid_iff pk.1.spread).mp pk.2.1 j
  dsimp only
  rw [ray_address]
  exact ⟨SupplyPrices.ok_ray v c hw,SupplyPrices.rank_host v c hw⟩

/-- Fixed gauge data before seeding, transfer, selection and descent. -/
def rigidInputs (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled) (_ : Coh.RRegular D P)
    (S : Spectrum T D a) (hd : HorizontalData D T.E),
    SpectrumLaws S ∧ C15.Final T D P a ∧ extendAt S P hd

theorem ofRigidInputs [T.Laws] [T.Levels] [T.Bridge] (data : rigidInputs T Ps a) :
    realization T Ps a := by
  obtain ⟨D,dc,dt,ds,dr,U,hd,hs,cfg,ext⟩ := data
  exact realizeRigid U hs hd cfg ext

/-- Actual limit and specialization witnesses of P709Calibration.Install.
    Regularity, saturation service and complex scalars are explicit. -/
theorem inputsOfLimit [T.Bridge] [SeedC03.Sheet.UPTheory] [RadcomMegaC07C08.Coords W]
    [W.Scaled] [RadcomC06Faithful.RRegular W Ps] {D V : Coh} [dc : Coh.Coords D]
    [V.Core] [V.C.Linear KB] (i : W.Strong V) (j : V.Strong D)
    {ι : Type 1} {U : Ultrafilter ι} {up : RadcomIsoSat.UPBundle U (fun _ => V.G)}
    (L : RadcomIsoSat.Coh.Limit U (fun _ => V) D up)
    (good : RadcomIsoSat.IsGoodUl U) (places : ∀ k, ∃ v, L.toUltra.Specializes v (D.place k))
    (service : RadcomIsoSat.Coh.IsoSatService.{1}) (reg : Coh.RRegular D Ps)
    (scalars : Nonempty (D.Linear ℂ)) (book : Book2Keep.Bookable2 W)
    {Y : TowerUnified.Tests T (RadcomMegaC07C08.cohN W)} {K : ℝ}
    (input : C07InputFixed Ps Y K) (ha : 0 < a) (S : Spectrum T D a)
    (hs : SpectrumLaws S) (hd : HorizontalData D T.E) (ext : extendAt S Ps hd) :
    rigidInputs T Ps a := by
  let : V.Scaled := scaledAlong i
  have sat := saturationOfLimit L good places service
  exact ⟨D,dc,L.torComplete,scaledAlong j,reg,S,hd,hs,
    finalOfInput input ha sat (bookAlong j (bookAlong i book)) scalars,ext⟩

theorem rankOfRigid [SeedC04.EvalTheory] [SeedC03.Sheet.UPTheory]
    [RadcomC08Spine.PhasePriceTheory] [RadcomMegaC07C08.PriceTheory]
    (trace : TraceTask) (rooms : RoomTask) (supply : PhaseSupply)
    (prepare : fromPhases rigidInputs) : RankLowerIndependentRationalProp :=
  rankOfRooms trace rooms supply prepare (fun _ _ _ _ _ _ h => ofRigidInputs h)

theorem rankOfC13C15
    (source : ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
      0 < a → BridgeLowerMega.HasOrder T.E.a T.E.b a → ∃ P, rigidInputs T P a) :
    RankLowerIndependentRationalProp := by
  apply rankOfOrder
  intro T laws levels bridge n hn ord
  obtain ⟨P,h⟩ := source T n hn ord
  exact ⟨P,ofRigidInputs h⟩

end


end Conjectures.Bsd.RankLowerIndependentRational.DirectC13C15
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the merged P01 sheet proof by its contributors.
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Reuse the existing builder and the compatible charge API. -/

noncomputable section

section P01BuilderCharge

namespace Conjectures.Bsd.SeedC03.BuilderUp

open Sheet Ob Arr

namespace Wires
variable {C : Sheet}

theorem nullity (w : Wires C) (e : C.Ob → C.Cut → ℝ)
    (wire : ∀ f, w.Has f → ∀ U, U ≤ f.src.full →
      e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)
    (f : C.Arr) (U : C.Cut) (hu : U ≤ f.src.full) :
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  let L := V ⊓ a.comap U
  have le : L ≤ a.src.full := inf_le_left.trans h.full
  have A : a.map L = U := by
    rw [show L = _ from rfl, map_inf_comap, h.surj, inf_eq_right.mpr hu]
  have B : b.map L = f.map U := (h.map hu).symm
  have K : a.map (L ⊓ b.ker) = U ⊓ f.ker := by
    dsimp only [L]
    rw [inf_right_comm, map_inf_comap, inf_comm U, Arr.ker, ← h.comap]; rfl
  have Z : L ⊓ b.ker ⊓ a.ker = L ⊓ a.ker := by
    rw [inf_right_comm]
    exact inf_eq_left.mpr ((inf_le_inf inf_le_left le_rfl).trans h.ker)
  rw [← K, ← B, ← h.src, ← h.tgt, ← A]
  apply add_right_cancel (b := e a.src (L ⊓ a.ker))
  rw [wire a wa L le, add_assoc, ← Z, wire a wa _ (inf_le_left.trans le),
    h.mid, wire b wb L (h.mid ▸ le)]

end Wires

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)

structure Value (s : Seed P Cut) where
  val {A} : Cut A → ℝ
  modular {A} (x y : Cut A) : val (x ⊓ y) + val (x ⊔ y) = val x + val y
  nullity {A B} (f : Hom A B) (x : Cut A) :
    val (s.map f x) + val (x ⊓ s.comap f ⊥) = val x

namespace Display.Simulation
variable {F} (h : F.Simulation) (v : s.Value)

include h

theorem exists_charge : ∃ q : C.Charge, ∀ A (x : Cut A), q (F.cut x) = v.val x := by
  let e (X : C.Ob) (U : C.Cut) := v.val (h.back (h.label X) U)
  have cut {A} (x : Cut A) : e (F.obj A) (F.cut x) = v.val x := by
    unfold e; rw [label_obj, ExactCopy.back_cut]
  refine ⟨Charge.ofFiber e ?_ ?_, fun _ x =>
    (Charge.ofFiber_eval (F.cut_full x)).trans (cut x)⟩
  · intro X U V hu hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, ← F.cut_sup, cut, cut, cut, cut, v.modular]
  · apply h.wires.nullity
    rintro _ ⟨A,B,f,rfl⟩ U hu
    rw [F.src_arr] at hu
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [F.src_arr, F.tgt_arr, ← F.cut_map, F.ker_arr,
      ← F.cut_inf, cut, cut, cut, v.nullity]

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem exists_length (strict : ∀ A, StrictMono (v.val (A := A))) :
    ∃ _ : C.Length, C.Ranked ∧ ∀ A (x : Cut A), len (F.cut x) = v.val x := by
  obtain ⟨q,hq⟩ := h.exists_charge v
  have sq : StrictMono q := by
    apply q.strict_of_fiber
    intro X U V lt hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj (lt.le.trans hv)
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [lt_iff_le_not_ge, h.cut_le, h.cut_le, ← lt_iff_le_not_ge] at lt
    rw [hq,hq]
    exact strict A lt
  let l : C.Length := { toCharge := q, mono := sq.monotone }
  exact ⟨l, ⟨sq⟩, hq⟩

end Display.Simulation
end Seed

end Conjectures.Bsd.SeedC03.BuilderUp

end P01BuilderCharge

section P01UPBasic

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

section Fits

theorem Fits.of_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

theorem Fits.congr (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : Fits U Y :=
  hx.of_le (h.mono fun _ he => le_of_eq (congrArg _ he.symm))

theorem Fits.of_tendsto {r : ℝ} (h : Tendsto (fun i => (X i).rk) U (𝓝 r)) :
    Fits U X := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨b, h.eventually (ge_mem_nhds hb)⟩

theorem FitsArr.of_on (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (X i) (Y i))) :
    FitsArr U f :=
  ⟨hx.congr (h.mono fun _ hf => hf.src.symm), hy.congr (h.mono fun _ hf => hf.tgt.symm)⟩

theorem FitsArr.of_par (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    FitsArr U g := .of_on hf.src hf.tgt h

theorem FitsArr.congr (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    FitsArr U g := hf.of_par (h.mono fun _ he => he ▸ .refl _)

theorem FitsCut.congr (ha : FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

theorem fits_zero : Fits U (C := C) (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by rw [Ob.rk, Ob.full_zero, Cut.len_bot]⟩

theorem Fits.id (hx : Fits U X) : FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩

theorem Fits.zero (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩

theorem Fits.full (hx : Fits U X) : FitsCut U (fun i => (X i).full) :=
  .full hx

theorem Fits.cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    FitsCut U A := hx.full.mono h

theorem FitsArr.comp (hg : FitsArr U g) (hf : FitsArr U f) :
    FitsArr U (fun i => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g i) (f i))) := ⟨hf.src, hg.tgt⟩

theorem FitsArr.neg (hf : FitsArr U f) : FitsArr U (fun i => -f i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.add (hf : FitsArr U f) : FitsArr U (fun i => f i + g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.sub (hf : FitsArr U f) : FitsArr U (fun i => f i - g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsCut.bot : FitsCut U (C := C) (fun _ => ⊥) :=
  fits_zero.cut (.of_forall fun _ => bot_le)

theorem FitsCut.inf_left (hb : FitsCut U B) : FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (.of_forall fun _ => inf_le_right)

theorem FitsCut.inf_right (ha : FitsCut U A) : FitsCut U (fun i => A i ⊓ B i) :=
  ha.mono (.of_forall fun _ => inf_le_left)

theorem FitsArr.map (hf : FitsArr U f) : FitsCut U (fun i => (f i).map (A i)) :=
  hf.tgt.cut (.of_forall fun _ => Arr.map_le_full ..)

theorem FitsArr.comap (hf : FitsArr U f) : FitsCut U (fun i => (f i).comap (A i)) :=
  hf.src.cut (.of_forall fun _ => Arr.comap_le_full ..)

theorem FitsArr.ker (hf : FitsArr U f) : FitsCut U (fun i => (f i).ker) :=
  hf.comap (A := fun _ => ⊥)

theorem FitsArr.im (hf : FitsArr U f) : FitsCut U (fun i => (f i).im) :=
  hf.map (A := fun i => (f i).src.full)

end Fits
end Conjectures.Bsd.SeedC03.Sheet.UP

end P01UPBasic

section P01UPAlgebra

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

theorem Fits.of_mono (ht : Fits U (fun i => (f i).tgt))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    Fits U (fun i => (f i).src) :=
  ht.of_le (h.mono fun _ => Arr.Mono.rk_le)

theorem Fits.of_epi (hs : Fits U (fun i => (f i).src))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    Fits U (fun i => (f i).tgt) :=
  hs.of_le (h.mono fun _ => Arr.Epi.rk_le)

theorem Fits.plus (hx : Fits U X) (hy : Fits U Y) :
    Fits U (fun i => (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (X i) (Y i))) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x+y, (hx.and hy).mono fun i h => ?_⟩
  exact (Ob.rk_plus (X i) (Y i)).trans_le (add_le_add h.1 h.2)

theorem Fits.fst (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).fst (Y i)) :=
  ⟨hx.plus hy, hx⟩

theorem Fits.snd (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).snd (Y i)) :=
  ⟨hx.plus hy, hy⟩

theorem Fits.inl (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inl (Y i)) :=
  ⟨hx, hx.plus hy⟩

theorem Fits.inr (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inr (Y i)) :=
  ⟨hy, hx.plus hy⟩

theorem FitsArr.plus (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (f i) (g i))) :=
  ⟨hf.src.plus hg.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.pair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).pair (g i)) :=
  ⟨hf.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.copair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).copair (g i)) :=
  ⟨hf.src.plus hg.src, hf.tgt⟩

theorem FitsArr.graph (hf : FitsArr U f) :
    FitsCut U (fun i => (f i).graph) :=
  (hf.src.id.pair hf).im

theorem Fits.box (hx : Fits U X) (hy : Fits U Y) :
    FitsCut U (fun i => (X i).box (Y i) (A i) (B i)) :=
  ((hx.inl hy).map (A := A)).sup ((hx.inr hy).map (A := B))

theorem FitsArr.inv (hf : FitsArr U f) :
    FitsArr U (fun i => (f i).inv) :=
  .of_on hf.tgt hf.src (.of_forall fun _ => ⟨Arr.src_inv _, Arr.tgt_inv _⟩)

theorem Fits.incl [∀ i, (C i).Reg] (hx : Fits U X) :
    FitsArr U (fun i => (X i).incl (A i)) := by
  have ht : Fits U (fun i => ((X i).incl (A i)).tgt) := by simpa only [Ob.tgt_incl]
  exact ⟨ht.of_mono (.of_forall fun _ => Ob.mono_incl ..), ht⟩

theorem Fits.sub [∀ i, (C i).Reg] (hx : Fits U X) :
    Fits U (fun i => (X i).sub (A i)) :=
  (hx.incl (A := A)).src

theorem Fits.proj [∀ i, (C i).Coker] (hx : Fits U X) :
    FitsArr U (fun i => (X i).proj (A i)) := by
  have hs : Fits U (fun i => ((X i).proj (A i)).src) := by simpa only [Ob.src_proj]
  exact ⟨hs, hs.of_epi (.of_forall fun _ => Ob.epi_proj ..)⟩

theorem Fits.quot [∀ i, (C i).Coker] (hx : Fits U X) :
    Fits U (fun i => (X i).quot (A i)) :=
  (hx.proj (A := A)).tgt

end Conjectures.Bsd.SeedC03.Sheet.UP

end P01UPAlgebra

section P01UPFitsCut

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

open Classical in
theorem FitsCut.cover (ha : FitsCut U A) :
    ∃ S : Finset (∀ i, (C i).Ob), (∀ X ∈ S, Fits U X) ∧
      ∀ᶠ i in (U : Filter ι), ∀ x ∈ (A i).support, ∃ X ∈ S, X i = x := by
  induction ha with
  | @full X hx =>
    refine ⟨{X}, by simpa using hx, .of_forall fun i x h => ⟨X, by simp, ?_⟩⟩
    exact (Finset.mem_singleton.mp (Cut.support_singleton le_rfl h)).symm
  | sup _ _ ih ik =>
    obtain ⟨S,s,c⟩ := ih
    obtain ⟨T,t,d⟩ := ik
    refine ⟨S ∪ T, fun X h => (Finset.mem_union.mp h).elim (s _) (t _), ?_⟩
    filter_upwards [c,d] with i c d x h
    rw [Cut.support_sup, Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨X,hx,rfl⟩ := c x h
      exact ⟨X, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨X,hx,rfl⟩ := d x h
      exact ⟨X, Finset.mem_union_right _ hx, rfl⟩
  | mono _ h ih =>
    obtain ⟨S,s,c⟩ := ih
    refine ⟨S,s,?_⟩
    filter_upwards [c,h] with i c h x hx
    exact c x (Cut.support_mono h hx)

theorem FitsCut.induction_sup
    {p : ∀ A : ∀ i, (C i).Cut, FitsCut U A → Prop}
    (single : ∀ (X : ∀ i, (C i).Ob) (A : ∀ i, (C i).Cut) (hx : Fits U X)
        (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full),
      p A (hx.cut h))
    (sup : ∀ A B (ha : FitsCut U A) (hb : FitsCut U B),
      p A ha → p B hb → p _ (ha.sup hb)) (ha : FitsCut U A) :
    p A ha := by
  classical
  obtain ⟨S,s,c⟩ := ha.cover
  let part (T : Finset (∀ i, (C i).Ob)) i := T.sup fun X => A i ⊓ (X i).full
  have aux (T) (ht : T ⊆ S) : ∃ h, p (part T) h := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [part, Finset.sup_empty]
      exact ⟨.bot, single _ _ fits_zero (.of_forall fun _ => bot_le)⟩
    | @insert X T _ ih =>
      rw [Finset.insert_subset_iff] at ht
      obtain ⟨h,pT⟩ := ih ht.2
      simp only [part, Finset.sup_insert]
      have hX := s _ ht.1
      have hi := (hX.full.inf_left (A := A))
      exact ⟨hi.sup h, sup _ _ hi h (single _ _ hX (.of_forall fun _ => inf_le_right)) pT⟩
  obtain ⟨h,pS⟩ := aux S le_rfl
  let err (i : ι) := if part S i = A i then ⊥ else A i
  have eq : (fun i => part S i ⊔ err i) = A := by
    funext i
    unfold err
    split
    · simp [*]
    · exact sup_eq_right.mpr (Finset.sup_le fun _ _ => inf_le_left)
  have e : ∀ᶠ i in (U : Filter ι), err i ≤ (0 : (C i).Ob).full := by
    filter_upwards [c] with i c
    have h' : (A i).support ⊆ S.image (fun X => X i) := fun x hx =>
      Finset.mem_image.mpr (c x hx)
    have hi : part S i = A i := by
      simpa only [part, Finset.sup_image, Function.comp_def] using
        Cut.sup_inf_full_of_subset h'
    simp [err, hi]
  have z : ∃ h, p (fun i => part S i ⊔ err i) h :=
    ⟨h.sup (fits_zero.cut e), sup _ _ h (fits_zero.cut e) pS (single _ _ fits_zero e)⟩
  rw [eq] at z
  exact z.choose_spec

end Conjectures.Bsd.SeedC03.Sheet.UP

end P01UPFitsCut

section P01UPSeed

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP.Build

open BuilderUp

section
variable {ι : Type*} (U : Ultrafilter ι) {α : ι → Type*}

def aeSetoid : Setoid (∀ i, α i) where
  r x y := ∀ᶠ i in (U : Filter ι), x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ p => p.1.trans p.2
  }

def normAE (x : ∀ i, α i) : ∀ i, α i :=
  (Quotient.mk (aeSetoid U) x).out

theorem normAE_eq (x : ∀ i, α i) :
    ∀ᶠ i in (U : Filter ι), normAE U x i = x i :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (aeSetoid U) x))

theorem normAE_congr {x y : ∀ i, α i} (h : ∀ᶠ i in (U : Filter ι), x i = y i) :
    normAE U x = normAE U y :=
  congrArg Quotient.out (Quotient.sound h)

theorem normAE_twice (x : ∀ i, α i) : normAE U (normAE U x) = normAE U x :=
  normAE_congr U (normAE_eq U x)

end

variable {ι : Type 1} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

variable (U C) in
structure Obj where
  rep : ∀ i, (C i).Ob
  fits : Fits U rep
  norm : normAE U rep = rep

variable {x y : Obj U C}

theorem Obj.ext (h : ∀ᶠ i in (U : Filter ι), x.rep i = y.rep i) : x = y := by
  have e := x.norm.symm.trans ((normAE_congr U h).trans y.norm)
  cases x; cases y; cases e; rfl

def obj (hx : Fits U X) : Obj U C :=
  ⟨normAE U X, hx.congr ((normAE_eq U X).mono fun _ => Eq.symm), normAE_twice ..⟩

theorem rep_obj (hx : Fits U X) : ∀ᶠ i in (U : Filter ι), (obj hx).rep i = X i :=
  normAE_eq ..

instance : Zero (Obj U C) := ⟨obj fits_zero⟩

def plus (x y : Obj U C) : Obj U C := obj (x.fits.plus y.fits)

theorem rep_plus (x y : Obj U C) :
    ∀ᶠ i in (U : Filter ι), (plus x y).rep i = (Conjectures.Bsd.SeedC03.Sheet.HasPlus.plus (x.rep i) (y.rep i)) :=
  rep_obj ..

structure Wire (x y : Obj U C) where
  rep : ∀ i, (C i).Arr
  host : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (rep i) (x.rep i) (y.rep i))
  norm : normAE U rep = rep

theorem Wire.ext {u v : Wire x y} (h : ∀ᶠ i in (U : Filter ι), u.rep i = v.rep i) :
    u = v := by
  have e := u.norm.symm.trans ((normAE_congr U h).trans v.norm)
  cases u; cases v; cases e; rfl

def wire (h : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (x.rep i) (y.rep i))) : Wire x y where
  rep := normAE U f
  host := by filter_upwards [h,normAE_eq U f] with i hi e; rwa [e]
  norm := normAE_twice ..

theorem rep_wire (h : ∀ᶠ i in (U : Filter ι), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (x.rep i) (y.rep i))) :
    ∀ᶠ i in (U : Filter ι), (wire h).rep i = f i :=
  normAE_eq ..

instance : Zero (Wire x y) :=
  ⟨wire (f := fun i => (x.rep i).zero (y.rep i)) (.of_forall fun _ => ⟨rfl,rfl⟩)⟩

instance : Add (Wire x y) :=
  ⟨fun u v => wire (f := fun i => u.rep i + v.rep i)
    (u.host.mono fun _ p => ⟨p.src, p.tgt⟩)⟩

instance : Neg (Wire x y) :=
  ⟨fun u => wire (f := fun i => -u.rep i) (u.host.mono fun _ p => ⟨p.src, p.tgt⟩)⟩

theorem rep_zero (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (0 : Wire x y).rep i = (x.rep i).zero (y.rep i) :=
  rep_wire _

theorem rep_add (u v : Wire x y) :
    ∀ᶠ i in (U : Filter _), (u + v).rep i = u.rep i + v.rep i :=
  rep_wire _

theorem rep_neg (u : Wire x y) :
    ∀ᶠ i in (U : Filter _), (-u).rep i = -u.rep i :=
  rep_wire _

open Arr Ob

instance : AddCommGroup (Wire x y) := by
  refine { add_assoc := ?_, add_comm := ?_, add_zero := ?_, zero_add := ?_,
           neg_add_cancel := ?_, nsmul := nsmulRec, zsmul := zsmulRec }
  · intro u v w
    exact Wire.ext (by
      filter_upwards [rep_add (u+v) w, rep_add u (v+w), rep_add u v, rep_add v w,
        u.host,v.host,w.host] with i p q r s a b c
      rw [p,q,r,s,add_assoc_of] <;> simp_all [on_iff, par_iff])
  · intro u
    exact Wire.ext (by
      filter_upwards [rep_add 0 u,rep_zero x y,u.host] with i p q a
      rw [p,q,add_comm_of,add_zero_arr] <;> simp_all [on_iff, par_iff])
  · intro u
    exact Wire.ext (by
      filter_upwards [rep_add u 0,rep_zero x y] with i p q
      rw [p,q,add_zero_arr])
  · intro u
    exact Wire.ext (by
      filter_upwards [rep_add (-u) u,rep_neg u,rep_zero x y,u.host] with i p q r a
      rw [p,q,r,add_comm_of,add_neg_arr,a.src,a.tgt] <;> simp_all [on_iff, par_iff])
  · intro u v
    exact Wire.ext (by
      filter_upwards [rep_add u v,rep_add v u,u.host,v.host] with i p q a b
      rw [p,q,add_comm_of] <;> simp_all [on_iff, par_iff])

theorem rep_sub (u v : Wire x y) :
    ∀ᶠ i in (U : Filter _), (u - v).rep i = u.rep i - v.rep i := by
  filter_upwards [rep_add u (-v),rep_neg v] with i p q
  rw [sub_eq_add_neg,p,q]; rfl

def ident (x : Obj U C) : Wire x x :=
  wire (f := fun i => (x.rep i).id) (.of_forall fun _ => ⟨rfl,rfl⟩)

def comp {z} (v : Wire y z) (u : Wire x y) : Wire x z :=
  wire (f := fun i => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (v.rep i) (u.rep i)))
    ((v.host.and u.host).mono fun _ h => h.1.comp h.2)

theorem rep_ident (x : Obj U C) :
    ∀ᶠ i in (U : Filter _), (ident x).rep i = (x.rep i).id :=
  rep_wire _

theorem rep_comp {z} (v : Wire y z) (u : Wire x y) :
    ∀ᶠ i in (U : Filter _), (comp v u).rep i = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (v.rep i) (u.rep i)) :=
  rep_wire _

def inl (x y : Obj U C) : Wire x (plus x y) :=
  wire (f := fun i => (x.rep i).inl (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_inl (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (inl x y).rep i = (x.rep i).inl (y.rep i) :=
  rep_wire _

def inr (x y : Obj U C) : Wire y (plus x y) :=
  wire (f := fun i => (x.rep i).inr (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_inr (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (inr x y).rep i = (x.rep i).inr (y.rep i) :=
  rep_wire _

def fst (x y : Obj U C) : Wire (plus x y) x :=
  wire (f := fun i => (x.rep i).fst (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_fst (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (fst x y).rep i = (x.rep i).fst (y.rep i) :=
  rep_wire _

def snd (x y : Obj U C) : Wire (plus x y) y :=
  wire (f := fun i => (x.rep i).snd (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; exact ⟨rfl,rfl⟩)

theorem rep_snd (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (snd x y).rep i = (x.rep i).snd (y.rep i) :=
  rep_wire _

variable (U C) in
def preadd : Preadd (Obj U C) Wire where
  id := ident
  comp := comp
  plus := plus
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp {_ y} u := Wire.ext (by
    filter_upwards [rep_comp (ident y) u, rep_ident y, u.host] with i p q a
    rw [p,q,id_comp] <;> simp_all [on_iff, par_iff])
  comp_id {x _} u := Wire.ext (by
    filter_upwards [rep_comp u (ident x), rep_ident x, u.host] with i p q a
    rw [p,q,comp_id] <;> simp_all [on_iff, par_iff])
  comp_assoc w v u := Wire.ext (by
    filter_upwards [rep_comp (comp w v) u,rep_comp w (comp v u),rep_comp w v,
      rep_comp v u] with i p q r s
    rw [p,q,r,s,comp_assoc])
  comp_add w u v := Wire.ext (by
    filter_upwards [rep_comp w (u+v),rep_add (comp w u) (comp w v),rep_add u v,rep_comp w u,
      rep_comp w v,u.host,v.host] with i p q r s t a b
    rw [p,q,r,s,t,comp_add] <;> simp_all [on_iff, par_iff])
  distributeAfter u v w := Wire.ext (by
    filter_upwards [rep_comp (u+v) w,rep_add (comp u w) (comp v w),rep_add u v,rep_comp u w,
      rep_comp v w,u.host,v.host] with i p q r s t a b
    rw [p,q,r,s,t,add_comp] <;> simp_all [on_iff, par_iff])
  fst_inl x y := Wire.ext (by
    filter_upwards [rep_comp (fst x y) (inl x y),rep_fst x y,rep_inl x y,
      rep_ident x] with i p q r s
    rw [p,q,r,s,fst_inl])
  fst_inr x y := Wire.ext (by
    filter_upwards [rep_comp (fst x y) (inr x y),rep_fst x y,rep_inr x y,
      rep_zero y x] with i p q r s
    rw [p,q,r,s,fst_inr])
  snd_inl x y := Wire.ext (by
    filter_upwards [rep_comp (snd x y) (inl x y),rep_snd x y,rep_inl x y,
      rep_zero x y] with i p q r s
    rw [p,q,r,s,snd_inl])
  snd_inr x y := Wire.ext (by
    filter_upwards [rep_comp (snd x y) (inr x y),rep_snd x y,rep_inr x y,
      rep_ident y] with i p q r s
    rw [p,q,r,s,snd_inr])
  biprod x y := Wire.ext (by
    filter_upwards [rep_add (comp (inl x y) (fst x y)) (comp (inr x y) (snd x y)),
      rep_comp (inl x y) (fst x y),rep_comp (inr x y) (snd x y),rep_inl x y,rep_inr x y,
      rep_fst x y,rep_snd x y,rep_ident (plus x y),rep_plus x y] with i a b c d e p q r s
    rw [a,b,c,d,e,p,q,r,s,inl_fst_add_inr_snd])

abbrev CutFam (C : ι → Sheet) := ∀ i, (C i).Cut

variable (x)

theorem exists_length (A : (CutFam C)) :
    ∃ l, Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U (𝓝 l) := by
  obtain ⟨b,h⟩ := x.fits
  obtain ⟨l,-,t⟩ := (isCompact_Icc (a := 0) (b := b)).ultrafilter_le_nhds
    (U.map fun i => len (A i ⊓ (x.rep i).full))
    (le_principal_iff.mpr (h.mono fun _ hi => ⟨Cut.len_nonneg _,(len_mono inf_le_right).trans hi⟩))
  exact ⟨l,t⟩

def v : Val (CutFam C) where
  eval A := (exists_length x A).choose
  mono A B h := le_of_tendsto_of_tendsto' (exists_length x A).choose_spec
    (exists_length x B).choose_spec (fun i => len_mono (inf_le_inf (h i) le_rfl))
  add A B :=
    tendsto_nhds_unique
      ((exists_length x (A ⊓ B)).choose_spec.add (exists_length x (A ⊔ B)).choose_spec)
      (((exists_length x A).choose_spec.add (exists_length x B).choose_spec).congr
        (fun i => by rw [← len_val,Pi.inf_apply,Pi.sup_apply,Cut.sup_inf_full_distrib,
          inf_inf_inf_comm,inf_idem]))

theorem tendsto_v (A : (CutFam C)) :
    Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U (𝓝 (v x A)) :=
  (exists_length x A).choose_spec

theorem tendsto_gap (A B : (CutFam C)) :
    Tendsto (fun i => gap (A i ⊓ (x.rep i).full) (B i ⊓ (x.rep i).full))
      U (𝓝 ((v x).gap A B)) :=
  ((tendsto_v x A).sub (tendsto_v x (A ⊓ B))).congr fun _ => by
    rw [gap_eq,inf_inf_inf_comm,inf_idem,Pi.inf_apply]

def Cell : Type 1 :=
  Set.range (fun A : (CutFam C) => {B | (v x).gap B A = 0})

instance : PartialOrder (Cell x) := by unfold Cell; infer_instance

def piece (A : (CutFam C)) : Cell x := ⟨_,A,rfl⟩

theorem piece_le : piece x A ≤ piece x B ↔ (v x).gap A B = 0 := by
  change (∀ ⦃D⦄, (v x).gap D A = 0 → (v x).gap D B = 0) ↔ _
  refine ⟨fun h => h ((v x).gap_self A), fun h D k =>
    le_antisymm (((v x).gap_triangle D A B).trans ?_) ((v x).gap_nonneg ..)⟩
  simp [k,h]

theorem piece_surj : Function.Surjective (piece x) :=
  fun ⟨_,A,e⟩ => ⟨A,Subtype.ext e⟩

theorem piece_mono : Monotone (piece x) :=
  fun _ _ h => (piece_le x).mpr ((v x).gap_of_le h)

theorem piece_lub (A B : (CutFam C)) :
    IsLUB {piece x A, piece x B} (piece x (A ⊔ B)) := by
  constructor
  · rintro _ (rfl|rfl)
    · exact piece_mono x le_sup_left
    · exact piece_mono x le_sup_right
  · intro d h
    obtain ⟨D,rfl⟩ := piece_surj x d
    have t := (v x).gap_sup_le A B D D
    rw [sup_idem, (piece_le x).mp (h (.inl rfl)),
      (piece_le x).mp (h (.inr rfl)), add_zero] at t
    exact (piece_le x).mpr (le_antisymm t ((v x).gap_nonneg ..))

theorem piece_glb (A B : (CutFam C)) :
    IsGLB {piece x A, piece x B} (piece x (A ⊓ B)) := by
  constructor
  · rintro _ (rfl|rfl)
    · exact piece_mono x inf_le_left
    · exact piece_mono x inf_le_right
  · intro d h
    obtain ⟨D,rfl⟩ := piece_surj x d
    have t := (v x).gap_inf_le D D A B
    rw [inf_idem, (piece_le x).mp (h (.inl rfl)),
      (piece_le x).mp (h (.inr rfl)), add_zero] at t
    exact (piece_le x).mpr (le_antisymm t ((v x).gap_nonneg ..))

variable {x} in
def out (a : Cell x) : (CutFam C) := (piece_surj x a).choose

@[simp] theorem piece_out (a : Cell x) : piece x (out a) = a := (piece_surj x a).choose_spec

instance : Lattice (Cell x) :=
  Lattice.ofIsLUBofIsGLB
    (fun a b => piece x (out a ⊔ out b))
    (fun a b => piece x (out a ⊓ out b))
    (fun a b => by simpa only [piece_out] using piece_lub x (out a) (out b))
    (fun a b => by simpa only [piece_out] using piece_glb x (out a) (out b))

theorem piece_inf (A B : (CutFam C)) : piece x (A ⊓ B) = piece x A ⊓ piece x B :=
  (piece_glb x A B).unique isGLB_pair

theorem piece_sup (A B : (CutFam C)) : piece x (A ⊔ B) = piece x A ⊔ piece x B :=
  (piece_lub x A B).unique isLUB_pair

theorem piece_mono' (h : ∀ᶠ i in (U : Filter _), A i ⊓ (x.rep i).full ≤ B i) :
    piece x A ≤ piece x B :=
  (piece_le x).mpr (tendsto_nhds_unique (tendsto_gap x A B)
    (tendsto_const_nhds.congr' (h.mono fun _ p => (gap_of_le (le_inf p inf_le_right)).symm)))

instance : BoundedOrder (Cell x) where
  bot := piece x ⊥
  top := piece x (fun i => (x.rep i).full)
  bot_le a := (piece_mono x bot_le).trans_eq (piece_out x a)
  le_top a := (piece_out x a).symm.trans_le (piece_mono' x (.of_forall fun _ => inf_le_right))

theorem piece_congr (h : ∀ᶠ i in (U : Filter _), A i = B i) :
    piece x A = piece x B :=
  le_antisymm
    (piece_mono' x (h.mono fun _ e => inf_le_left.trans_eq e))
    (piece_mono' x (h.mono fun _ e => inf_le_left.trans_eq e.symm))

theorem piece_clip (A : (CutFam C)) :
    piece x (fun i => A i ⊓ (x.rep i).full) = piece x A :=
  le_antisymm (piece_mono x (fun _ => inf_le_left))
    (piece_mono' x (.of_forall fun _ => le_rfl))

theorem piece_on (a : Cell x) :
    ∃ A : (CutFam C), (∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) ∧ piece x A = a :=
  ⟨_,.of_forall fun _ => inf_le_right,(piece_clip x _).trans (piece_out x a)⟩

theorem v_mono (h : piece x A ≤ piece x B) : v x A ≤ v x B :=
  sub_nonpos.mp (((v x).sub_le_gap A B).trans_eq ((piece_le x).mp h))

variable {x} in
def value (a : Cell x) : ℝ := v x (out a)

theorem value_piece (A : (CutFam C)) : value (piece x A) = v x A :=
  le_antisymm (v_mono x (piece_out x _).le) (v_mono x (piece_out x _).ge)

theorem value_tendsto (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    Tendsto (fun i => len (A i)) U (𝓝 (value (piece x A))) := by
  rw [value_piece]
  exact (tendsto_v x A).congr' (h.mono fun _ p => congrArg len (inf_eq_left.mpr p))

theorem value_strict : StrictMono (value (x := x)) := by
  intro a b h
  obtain ⟨A,rfl⟩ := piece_surj x a
  obtain ⟨B,rfl⟩ := piece_surj x b
  rw [value_piece,value_piece]
  refine lt_of_le_of_ne (v_mono x h.le) (fun e => h.not_ge ((piece_le x).mpr ?_))
  have t := (v x).gap_sub_rev B A
  rwa [(piece_le x).mp h.le, e, sub_self, sub_zero] at t

variable {x}

theorem piece_gc (u : Wire x y) (A B : (CutFam C)) :
    piece y (fun i => (u.rep i).map (A i)) ≤ piece y B ↔
      piece x A ≤ piece x (fun i => (u.rep i).comap (B i)) := by
  rw [piece_le,piece_le]
  refine eq_iff_eq_cancel_right.mpr ?_
  apply tendsto_nhds_unique (tendsto_gap ..)
  refine (tendsto_gap ..).congr' (u.host.mono fun i h => ?_)
  dsimp only
  rw [← h.src,← h.tgt,inf_eq_left.mpr (comap_le_full ..),inf_eq_left.mpr (map_le_full ..),
    ← map_inf_src,gap_map _ inf_le_right,comap_inf_tgt]

def push (u : Wire x y) (a : Cell x) : Cell y :=
  piece y (fun i => (u.rep i).map (out a i))

def pull (u : Wire x y) (b : Cell y) : Cell x :=
  piece x (fun i => (u.rep i).comap (out b i))

theorem push_piece (u : Wire x y) (A : (CutFam C)) :
    push u (piece x A) = piece y (fun i => (u.rep i).map (A i)) := by
  apply eq_of_forall_ge_iff
  intro b
  obtain ⟨B,rfl⟩ := piece_surj y b
  rw [push,piece_gc,piece_gc,piece_out]

theorem pull_piece (u : Wire x y) (B : (CutFam C)) :
    pull u (piece y B) = piece x (fun i => (u.rep i).comap (B i)) := by
  apply eq_of_forall_le_iff
  intro a
  obtain ⟨A,rfl⟩ := piece_surj x a
  rw [pull,← piece_gc,← piece_gc,piece_out]

variable (U C) in
def seed : Seed (preadd U C) Cell where
  map := push
  comap := pull
  gc u a b := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    obtain ⟨B,rfl⟩ := piece_surj _ b
    rw [push_piece,pull_piece,piece_gc]
  map_id {x} a := by
    obtain ⟨A,h,rfl⟩ := piece_on x a
    rw [show (preadd U C).id x = ident x from rfl,push_piece]
    apply piece_congr
    filter_upwards [rep_ident x,h] with i p q
    rw [p,Ob.map_id,inf_eq_left.mpr q]
  map_comp v u a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [show (preadd U C).comp v u = comp v u from rfl,push_piece,push_piece,push_piece]
    exact piece_congr _ ((rep_comp v u).mono fun _ e => by rw [e,Arr.map_comp])
  map_zero x y a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [push_piece]
    exact piece_congr y (B := ⊥) ((rep_zero x y).mono fun _ e => by rw [e,map_zero_arr]; rfl)
  map_sub u v a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [push_piece,push_piece,push_piece,← piece_sup]
    apply piece_mono'
    filter_upwards [rep_sub u v] with i e
    rw [e]
    exact inf_le_left.trans (map_sub_le ..)

theorem modular (a b : Cell x) :
    value (a ⊓ b) + value (a ⊔ b) = value a + value b := by
  obtain ⟨A,rfl⟩ := piece_surj x a
  obtain ⟨B,rfl⟩ := piece_surj x b
  rw [← piece_inf,← piece_sup,value_piece,value_piece,value_piece,value_piece]
  exact (v x).add A B

theorem nullity (u : Wire x y) (a : Cell x) :
    value (push u a) + value (a ⊓ pull u ⊥) = value a := by
  obtain ⟨A,h,rfl⟩ := piece_on x a
  have hm : ∀ᶠ i in (U : Filter _), (u.rep i).map (A i) ≤ (y.rep i).full :=
    u.host.mono fun _ p => by rw [← p.tgt]; exact map_le_full ..
  rw [push_piece,show ⊥ = piece y ⊥ from rfl,pull_piece u ⊥,← piece_inf]
  apply tendsto_nhds_unique
    ((value_tendsto y hm).add (value_tendsto x (h.mono fun _ hi => inf_le_left.trans hi)))
  refine (value_tendsto x h).congr' ?_
  filter_upwards [h,u.host] with i hi p
  exact ((u.rep i).len_map_add (p.src.symm ▸ hi)).symm

theorem rep_zero_obj :
    ∀ᶠ i in (U : Filter _), (0 : Obj U C).rep i = 0 := rep_obj _

theorem top_zero : (⊤ : Cell (0 : Obj U C)) = ⊥ :=
  piece_congr _ (rep_zero_obj.mono fun _ e => by rw [e,Ob.full_zero]; rfl)

end Conjectures.Bsd.SeedC03.Sheet.UP.Build

end P01UPSeed

section P01UPExistence

open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Conjectures.Bsd.SeedC03.Sheet.UP.Build

variable {ι : Type 1} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable {x y : Obj U C}
variable {D : Sheet} {F : (seed U C).Display D} (s : F.Simulation)

open BuilderUp Classical

def Presents (F : (seed U C).Display D) (A : CutFam C) (a : D.Cut) : Prop :=
  ∀ x, a ⊓ (F.obj x).full = F.cut (piece x A)

include s in
theorem unique {a b} (h : Presents F A a) (k : Presents F A b) : a = b :=
  Cut.eq_of_inf_full_eq fun z => by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    rw [h x,k x]

theorem ae_ne (e : x ≠ y) : ∀ᶠ i in (U : Filter _), x.rep i ≠ y.rep i :=
  U.eventually_not.mpr (fun t => e (Obj.ext t))

include s in
theorem presents_one (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    Presents F A (F.cut (piece x A)) := by
  intro y
  by_cases e : x = y
  · subst y
    exact inf_eq_left.mpr (F.cut_full _)
  have z : piece y A = ⊥ := by
    rw [← piece_clip]
    exact piece_congr y (B := ⊥)
      ((h.and (ae_ne e)).mono fun _ t => Cut.inf_full_ne t.1 t.2)
  rw [z,F.cut_bot]
  exact Cut.inf_full_ne (F.cut_full _) (s.obj_bij.1.ne e)

theorem Presents.sup {a b} (h : Presents F A a) (k : Presents F B b) :
    Presents F (A ⊔ B) (a ⊔ b) := by
  intro x
  rw [Cut.sup_inf_full_distrib,h x,k x,piece_sup,F.cut_sup]

include s

theorem exists_pres (ha : FitsCut U A) : ∃ a, Presents F A a := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    refine ⟨_,presents_one s (x := obj hx) ?_⟩
    filter_upwards [rep_obj hx,h] with i e p
    rwa [e]
  | sup _ _ _ _ p q =>
    obtain ⟨_,h⟩ := p
    obtain ⟨_,k⟩ := q
    exact ⟨_,h.sup k⟩

def image (A : CutFam C) : D.Cut :=
  if ha : FitsCut U A then (exists_pres s ha).choose else ⊥

theorem presents (ha : FitsCut U A) : Presents F A (image s A) := by
  rw [image,dite_eq_left ha]; exact (exists_pres s ha).choose_spec

theorem image_congr (h : ∀ᶠ i in (U : Filter _), A i = B i) : image s A = image s B := by
  by_cases ha : FitsCut U A
  · refine unique s (presents s ha) (fun x => ?_)
    rw [presents s (ha.congr h) x,piece_congr x h]
  · have hb : ¬FitsCut U B := fun k => ha (k.congr (h.mono fun _ => Eq.symm))
    rw [image,image,dite_eq_right ha,dite_eq_right hb]

theorem image_one (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    image s A = F.cut (piece x A) :=
  unique s (presents s (x.fits.cut h)) (presents_one s h)

theorem image_sup (ha : FitsCut U A) (hb : FitsCut U B) :
    image s (A ⊔ B) = image s A ⊔ image s B :=
  unique s (presents s (ha.sup hb)) ((presents s ha).sup (presents s hb))

theorem image_ind (a : D.Cut) : ∃ A, FitsCut U A ∧ image s A = a := by
  induction a using Cut.induction_sup with
  | single z a ha =>
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    obtain ⟨b,rfl⟩ := s.cut_surj ha
    obtain ⟨A,h,rfl⟩ := piece_on x b
    exact ⟨A,x.fits.cut h,image_one s h⟩
  | sup _ _ p q =>
    obtain ⟨A,h,rfl⟩ := p
    obtain ⟨B,k,rfl⟩ := q
    exact ⟨_,h.sup k,image_sup s h k⟩

theorem spans (ha : FitsCut U A) :
    ∃ S : Finset (Obj U C),
      (∀ᶠ i in (U : Filter _), (A i).support ⊆ S.image (fun x => x.rep i)) ∧
      (image s A).support ⊆ S.image F.obj := by
  induction ha using FitsCut.induction_sup with
  | single X A hx h =>
    have h' : ∀ᶠ i in (U : Filter _), A i ≤ ((obj hx).rep i).full := by
      filter_upwards [rep_obj hx,h] with i e p
      rwa [e]
    refine ⟨{obj hx}, ?_, ?_⟩
    · filter_upwards [h'] with i p
      rw [Finset.image_singleton]
      exact Cut.support_singleton p
    · rw [Finset.image_singleton,image_one s h']
      exact Cut.support_singleton (F.cut_full _)
  | sup A B h k p q =>
    obtain ⟨S,a,c⟩ := p
    obtain ⟨T,b,d⟩ := q
    refine ⟨S ∪ T,?_,?_⟩
    · filter_upwards [a,b] with i u v
      rw [Cut.support_sup,Finset.image_union]
      exact Finset.union_subset_union u v
    · change (image s (A ⊔ B)).support ⊆ _
      rw [image_sup s h k,Cut.support_sup,Finset.image_union]
      exact Finset.union_subset_union c d

omit s in
theorem len_sum {E : Sheet} [E.Length] {α : Type*} {S : Finset α} {p : α → E.Ob}
    {a : E.Cut} (h : a.support ⊆ S.image p) (k : Set.InjOn p S) :
    len a = ∑ x ∈ S, len (a ⊓ (p x).full) :=
  ((Length.charge E).eq_sum_subset h).trans (Finset.sum_image k)

theorem image_len [D.Length] (h : ∀ x (a : Cell x), len (F.cut a) = value a)
    (ha : FitsCut U A) :
    Tendsto (fun i => len (A i)) U (𝓝 (len (image s A))) := by
  obtain ⟨S,g,e⟩ := spans s ha
  have t : ∀ᶠ i in (U : Filter _), ∀ x ∈ S, ∀ y ∈ S, x.rep i = y.rep i → x = y := by
    rw [eventually_all_finset]
    intro x _
    rw [eventually_all_finset]
    intro y _
    by_cases e : x = y
    · exact .of_forall fun _ _ => e
    exact (ae_ne e).mono fun _ ne eq => (ne eq).elim
  rw [len_sum e s.obj_bij.1.injOn]
  have k (x : Obj U C) :
      Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U
        (𝓝 (len (image s A ⊓ (F.obj x).full))) := by
    rw [presents s ha x,h,value_piece]
    exact tendsto_v x A
  refine (tendsto_finsetSum S (fun x _ => k x)).congr' ?_
  filter_upwards [g,t] with i a b
  exact (len_sum a (fun x hx y hy => b x hx y hy)).symm

omit s

def label (U : Ultrafilter ι) (X : ∀ i, (C i).Ob) : Obj U C :=
  if hx : Fits U X then obj hx else 0

theorem rep_label (hx : Fits U X) :
    ∀ᶠ i in (U : Filter _), (label U X).rep i = X i := by
  rw [label,dite_eq_left hx]
  exact rep_obj hx

theorem label_eq (h : ∀ᶠ i in (U : Filter _), X i = x.rep i) : label U X = x :=
  Obj.ext ((rep_label (x.fits.congr (h.mono fun _ => Eq.symm))).and h |>.mono
    fun _ p => p.1.trans p.2)

theorem label_congr (h : ∀ᶠ i in (U : Filter _), X i = Y i) : label U X = label U Y := by
  by_cases hy : Fits U Y
  · exact label_eq ((h.and (rep_label hy)).mono fun _ p => p.1.trans p.2.symm)
  · have hx : ¬Fits U X := fun k => hy (k.congr h)
    rw [label,label,dite_eq_right hx,dite_eq_right hy]

theorem lab_host (hf : FitsArr U f) :
    ∀ᶠ i in (U : Filter _),
      (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) ((label U (fun j => (f j).src)).rep i) ((label U (fun j => (f j).tgt)).rep i)) := by
  filter_upwards [rep_label hf.src,rep_label hf.tgt] with i a b using ⟨a.symm,b.symm⟩

variable (F)

def send (f : ∀ i, (C i).Arr) : D.Arr :=
  if hf : FitsArr U f then F.arr (wire (lab_host hf)) else
    (F.obj (label U (fun i => (f i).src))).zero (F.obj (label U (fun i => (f i).tgt)))

theorem send_on (f : ∀ i, (C i).Arr) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (send F f) (F.obj (label U (fun i => (f i).src))) (F.obj (label U (fun i => (f i).tgt)))) := by
  unfold send
  split
  · exact F.arr_on _
  · exact ⟨rfl,rfl⟩

theorem wire_lift (hf : FitsArr U f) :
    ∃ (x y : Obj U C) (u : Wire x y),
      ∀ᶠ i in (U : Filter _), f i = u.rep i :=
  ⟨_,_,_,(rep_wire (lab_host hf)).mono fun _ => Eq.symm⟩

theorem send_eq (u : Wire x y)
    (e : ∀ᶠ i in (U : Filter _), f i = u.rep i) :
    send F f = F.arr u := by
  have h : ∀ᶠ i in (U : Filter _), (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f i) (x.rep i) (y.rep i)) :=
    (u.host.and e).mono fun _ p => p.2.symm ▸ p.1
  have hf := FitsArr.of_on x.fits y.fits h
  have a := label_eq (h.mono fun _ hi => hi.src)
  have b := label_eq (h.mono fun _ hi => hi.tgt)
  subst x y
  rw [send,dite_eq_left hf]
  exact congrArg F.arr (Wire.ext (((rep_wire h).and e).mono fun _ p => p.1.trans p.2))

theorem send_congr (e : ∀ᶠ i in (U : Filter _), f i = g i) :
    send F f = send F g := by
  by_cases hg : FitsArr U g
  · obtain ⟨_,_,u,h⟩ := wire_lift hg
    rw [send_eq F u h,send_eq F u ((e.and h).mono fun _ p => p.1.trans p.2)]
  · have hf : ¬FitsArr U f := fun k => hg (k.congr e)
    rw [send,send,dite_eq_right hg,dite_eq_right hf,label_congr (e.mono fun _ => congrArg Arr.src),
      label_congr (e.mono fun _ => congrArg Arr.tgt)]

variable {F}
open Sheet.Arr

include s

theorem send_comp (hg : FitsArr U g) (hf : FitsArr U f) :
    send F (fun i => (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (g i) (f i))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (send F g) (send F f)) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  obtain ⟨z,w,v,q⟩ := wire_lift hg
  rw [send_eq F v q,send_eq F u p]
  by_cases e : z = y
  · subst z
    rw [← F.arr_comp]
    exact send_eq F (comp v u) (by
      filter_upwards [q,p,rep_comp v u] with i a b c
      rw [a,b,c])
  · rw [comp_of_ne (by rw [F.src_arr,F.tgt_arr]; exact s.obj_bij.1.ne e),
      F.src_arr,F.tgt_arr, ← F.arr_zero]
    apply send_eq
    filter_upwards [q,p,rep_zero x w,v.host,u.host,ae_ne e] with i a b c d h ne
    rw [a,b,c,comp_of_ne (by rwa [d.src,h.tgt]),h.src,d.tgt]

omit s in
theorem add_bad {E : Sheet} {x y z w : E.Ob} {a b : E.Arr}
    (ha : (Conjectures.Bsd.SeedC03.Sheet.Arr.On a x y)) (hb : (Conjectures.Bsd.SeedC03.Sheet.Arr.On b z w)) (h : z ≠ x ∨ y ≠ w) :
    a + b = a := by
  refine Arr.ext rfl rfl fun v => ?_
  change a v + a.tgt.id (b (a.src.id v)) = _
  cases h with
  | inl e => rw [b.apply_eq_zero_of_ne (by rwa [hb.src,ha.src]) (Ob.id_mem ..),map_zero,add_zero]
  | inr e => rw [Ob.id_apply_of_ne (by rwa [ha.tgt,hb.tgt]) (b.apply_mem _),add_zero]

theorem send_add (hf : FitsArr U f) (hg : FitsArr U g) :
    send F (fun i => f i + g i) = send F f + send F g := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  obtain ⟨z,w,v,q⟩ := wire_lift hg
  rw [send_eq F u p,send_eq F v q]
  by_cases e : z ≠ x ∨ y ≠ w
  · rw [add_bad (F.arr_on u) (F.arr_on v) (e.imp (s.obj_bij.1.ne) (s.obj_bij.1.ne))]
    have ne : ∀ᶠ i in (U : Filter _), z.rep i ≠ x.rep i ∨ y.rep i ≠ w.rep i :=
      e.elim (fun a => (ae_ne a).mono fun _ => Or.inl)
        (fun b => (ae_ne b).mono fun _ => Or.inr)
    apply send_eq
    filter_upwards [p,q,u.host,v.host,ne] with i a b c d k
    rw [a,b,add_bad c d k]
  · push Not at e
    obtain ⟨rfl,rfl⟩ := e
    rw [← F.arr_add]
    apply send_eq
    filter_upwards [p,q,rep_add u v] with i a b c
    rw [a,b,c]

theorem image_map (hf : FitsArr U f) (ha : FitsCut U A) :
    image s (fun i => (f i).map (A i)) = (send F f).map (image s A) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  rw [send_eq F u p,image_congr s (p.mono fun i => congrArg (fun t => Arr.map t (A i)))]
  have h : ∀ᶠ i in (U : Filter _), (u.rep i).map (A i) ≤ (y.rep i).full :=
    u.host.mono fun _ k => by rw [← k.tgt]; exact map_le_full ..
  rw [image_one s h,← push_piece,← map_inf_src,F.src_arr,presents s ha x]
  exact F.cut_map ..

theorem image_comap (hf : FitsArr U f) (ha : FitsCut U A) :
    image s (fun i => (f i).comap (A i)) = (send F f).comap (image s A) := by
  obtain ⟨x,y,u,p⟩ := wire_lift hf
  rw [send_eq F u p,image_congr s (p.mono fun i => congrArg (fun t => Arr.comap t (A i)))]
  have h : ∀ᶠ i in (U : Filter _), (u.rep i).comap (A i) ≤ (x.rep i).full :=
    u.host.mono fun _ k => by rw [← k.src]; exact comap_le_full ..
  rw [image_one s h,← pull_piece,← comap_inf_tgt,F.tgt_arr,presents s ha y]
  exact F.cut_comap ..

def spec [D.Length] (hz : F.obj 0 = 0) (h : ∀ x (a : Cell x), len (F.cut a) = value a) :
    Data U C D where
  ob X := F.obj (label U X)
  arr := send F
  cut := image s
  ob_congr e := congrArg F.obj (label_congr e)
  arr_congr := send_congr F
  cut_congr := image_congr s
  ob_reflect hx hy e := by
    filter_upwards [rep_label hx,rep_label hy] with i a b
    rw [← a,← b,s.obj_bij.1 e]
  ob_lift z := by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    exact ⟨_,x.fits,congrArg F.obj (label_eq (.of_forall fun _ => rfl))⟩
  cut_lift := image_ind s
  cut_len := image_len s h
  cut_bot := (image_one s (x := 0) (.of_forall fun _ => bot_le)).trans (F.cut_bot 0)
  cut_inf {A B} ha hb := by
    refine unique s (presents s hb.inf_left) (fun x => ?_)
    change _ = F.cut (piece x (A ⊓ B))
    rw [piece_inf,F.cut_inf,← presents s ha x, ← presents s hb x,
      inf_inf_inf_comm (image s _),inf_idem]
  cut_sup := image_sup s
  cut_full {X} hx := by
    rw [image_one s (x := label U X)
      ((rep_label hx).mono fun _ e => by rw [e]),
      piece_congr (label U X) ((rep_label hx).mono fun _ e => congrArg Ob.full e.symm)]
    exact F.cut_top _
  src_arr f := (send_on F f).src
  tgt_arr f := (send_on F f).tgt
  ob_zero := by rwa [label_eq (x := 0) (rep_zero_obj.mono fun _ => Eq.symm)]
  arr_id {X} hx := by
    refine (send_eq F (ident _) ?_).trans (F.arr_id (label U X))
    filter_upwards [rep_label hx, rep_ident (label U X)] with i a b
    rw [b,a]
  arr_fst {X Y} hx hy := by
    refine (send_eq F (Build.fst _ _) ?_).trans (s.arr_fst (label U X) (label U Y))
    filter_upwards [rep_label hx,rep_label hy,rep_fst (label U X) (label U Y)] with i a b c
    rw [c,a,b]
  arr_snd {X Y} hx hy := by
    refine (send_eq F (Build.snd _ _) ?_).trans (s.arr_snd (label U X) (label U Y))
    filter_upwards [rep_label hx,rep_label hy,rep_snd (label U X) (label U Y)] with i a b c
    rw [c,a,b]
  arr_comp := send_comp s
  arr_add := send_add s
  cut_map := image_map s
  cut_comap := image_comap s

theorem honest (t : F.Intersection) : D.HonestMeets where
  le_intersection z S b hb d hd h := by
    obtain ⟨x,rfl⟩ := s.obj_bij.2 z
    obtain ⟨a,e⟩ := s.cut_surj b.property
    rw [← e]
    let i (c : Cell x) : Set.Iic (F.obj x).full := ⟨F.cut c,F.cut_full _⟩
    refine t a (i ⁻¹' S) (fun c hc => ?_) d hd (fun c hc => h (i c) hc)
    rw [← s.cut_le,e]
    change i c ≤ b
    apply hb.2
    rintro ⟨z,hz⟩ hzS
    obtain ⟨k,rfl⟩ := s.cut_surj hz
    exact F.cut_mono (hc k hzS)

end Conjectures.Bsd.SeedC03.Sheet.UP.Build

namespace Conjectures.Bsd.SeedC03.Sheet
open UP.Build

theorem upTheory : UPTheory where
  exists_model U C _ := by
    let q : (seed U C).Value := { val := value, modular := modular, nullity := nullity }
    have pb := (seed U C).weakPB_of_rank q.val value_strict q.nullity
    obtain ⟨D,F,s,hz,t⟩ := pb.exists_simulation 0 top_zero
    obtain ⟨l,r,h⟩ := s.exists_length q value_strict
    exact ⟨{ D, length := l, ranked := r, honestMeets := honest s t,
             data := spec s hz h }⟩

end Conjectures.Bsd.SeedC03.Sheet

end P01UPExistence

end
end

section
/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C03/Slope/NarrowTarget, C04/Exact/Generic and Action. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct

open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 RadcomMegaC07C08 RadcomC06Faithful
namespace Target

variable {C D : Sheet} [D.Ab] (F : C.Map D) {P : D.Ob → Prop} [RadcomMegaC07C08.Wide P] (h : ∀ X, P (F.ob X))

def narrowTarget : C.Map (narrowSheet D P) where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := Narrow.narrowOb (F.ob X) (h X)
  arr f := Narrow.narrowArr (F.arr f) (by rw [F.src_arr]; exact h _) (by rw [F.tgt_arr]; exact h _)
  src_arr f := Narrow.widenOb_inj (F.src_arr f)
  tgt_arr f := Narrow.widenOb_inj (F.tgt_arr f)
  arr_id' X d := Narrow.widenArr_inj (F.arr_id' X d)
  arr_add' f g p d e := Narrow.widenArr_inj (F.arr_add' f g p d e)
  arr_comp' f g t d e k := Narrow.widenArr_inj (F.arr_comp' f g t d e k)

instance [F.StrictAdd] : (narrowTarget F h).StrictAdd where
  zero := Narrow.widenOb_inj (Map.StrictAdd.zero (F := F))
  fst X Y d e := Narrow.widenArr_inj (Map.StrictAdd.fst (F := F) X Y d e)
  snd X Y d e := Narrow.widenArr_inj (Map.StrictAdd.snd (F := F) X Y d e)

variable [F.Total]

instance : (narrowTarget F h).Total := ⟨fun X => Map.Total.all (F := F) X⟩

variable [C.Reg] [F.PP]

include h in
theorem narrow_cut (U : C.Cut) : CutNarrow P (F.cut U) := by
  induction U using Cut.induction_sup with
  | sup U V hu hv =>
    rw [Map.cut, pp_cut_sup]
    exact hu.sup hv
  | single X U u =>
    have him : F.cut U = (F.arr (X.incl U)).im :=
      (congrArg F.cut (Ob.im_incl u).symm).trans (pp_cut_im F _)
    rw [him]
    exact CutNarrow.im _ (by rw [F.src_arr]; exact h _) (by rw [F.tgt_arr]; exact h _)

instance : (narrowTarget F h).PP where
  cut U := Narrow.narrowCut (F.cut U) (narrow_cut F h U)
  bot := Narrow.widenCut_inj (pp_cut_bot F)
  sup U V := Narrow.widenCut_inj (pp_cut_sup F U V)
  full X d := Narrow.widenCut_inj (pp_cut_full F X)
  inf _ _ _ d u v := Narrow.widenCut_inj (pp_cut_inf F u v)
  map f U d e u := Narrow.widenCut_inj (Map.PP.map (F := F) f U d e u)
  comap f U d e u := Narrow.widenCut_inj (Map.PP.comap (F := F) f U d e u)

instance [F.StrictSub] : (narrowTarget F h).StrictSub where
  incl X U d e u := Narrow.widenArr_inj (Map.StrictSub.incl (F := F) X U d e u)

instance [C.Coker] [F.StrictQuot] : (narrowTarget F h).StrictQuot where
  proj X U d e u := Narrow.widenArr_inj (Map.StrictQuot.proj (F := F) X U d e u)

instance [F.Reflects] : (narrowTarget F h).Reflects where
  le_of d _ _ u v e := Map.Reflects.le_of (F := F) d u v e

end Target

theorem reflects_of_rk {C D : Sheet} [C.Reg] [C.Length] [C.Ranked] [D.Length]
    (L : C.Map D) [L.Total] [L.PP] (hr : ∀ X, (L.ob X).rk = X.rk) : L.Reflects where
  le_of {X} _ {U V} hu hv he := by
    have hx {Z : C.Cut} (hz : Z ≤ X.full) : len (L.cut Z) = len Z := by
      have hi := X.mono_incl Z
      have hL : (L.arr (X.incl Z)).Mono := by
        change (L.arr (X.incl Z)).ker = ⊥
        rw [← pp_cut_ker L, show (X.incl Z).ker = ⊥ from hi, pp_cut_bot L]
      calc
        len (L.cut Z) = len (L.arr (X.incl Z)).im := by
          exact congrArg len ((congrArg L.cut (Ob.im_incl hz).symm).trans (pp_cut_im L _))
        _ = (L.arr (X.incl Z)).src.rk := hL.len_map le_rfl
        _ = len Z := by rw [L.src_arr, hr, Ob.src_incl, Ob.rk_sub _ _ hz]
    have hlen := hx (Z := U ⊓ V) (inf_le_left.trans hu)
    have hint : L.cut (U ⊓ V) = L.cut U := (pp_cut_inf L hu hv).trans (inf_of_le_left he)
    rw [hint, hx hu] at hlen
    apply inf_eq_left.mp
    by_contra hne
    exact (Ranked.strict (C := C) (lt_of_le_of_ne inf_le_left hne)).ne hlen.symm

namespace CohExt
variable (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]

theorem isRF (X : (R W P).Ob) : (rf W X).IsRF P := ((rack W P).range _).mp ⟨X, rfl⟩

abbrev neutralV (w : ℝ) : (R W P).Map (cohN W) :=
  Target.narrowTarget (RadcomMegaC07C08.CohExt.rVertexStrict W P (.tape w))
    (P := W.Neutral) (fun X => (isRF W P X).tape.neutral w)

theorem reflects_tape_one :
    (RadcomMegaC07C08.CohExt.rVertexStrict W P (.tape 1)).Reflects := by
  letI : (R W P).Length := (rpack W P).length
  letI : (R W P).Ranked := (rpack W P).ranked
  let V := RadcomMegaC07C08.CohExt.rVertexStrict W P (.tape 1)
  have h : (mapComp W.η V).Reflects :=
    reflects_of_rk (mapComp W.η V) (fun X => ((rpack W P).rho X).symm)
  exact ⟨fun d _ _ u v e =>
    h.le_of (Map.Total.all _) u v (pp_cut_mono W.η e)⟩

end CohExt
end Conjectures.Bsd.S3V5C07ProdAct
end
end
