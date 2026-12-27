import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM04
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF04StatesAndPrice
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowFull
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Internal
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErGeoSound.GeoSoundAverage
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12EngineLift.Xtr
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12SamOracleShard.ModelOps
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R12HxSysGlobal
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R15Objects
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags
import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I02FlagsAndMeter
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I05TapeAndOps
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W3_W1Leaves
import Conjectures.Bsd.ShaAvImpossibleV2Tensorization.Geometry
/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2025 OpenAI and 2026 Contributors.
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness/Flags/Pod and Initial/Meter/Listen.
   The caller supplies the meter theorem specialized to its certified flag field.
   The overlap uses the canonical residue mean of the actual flag cuts. -/

noncomputable section
namespace Conjectures.Bsd.R12SamOracleShard.Listen
open ShaAvArenaV2 ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaInitialV2 ShaInitialV2.Fixed RcPortalVerbatim.HXGlobal
open ShaAvArenaV2.NSA
open W1 (Scale)
open W2 (Testable)
open W2.HX (Sig)
open W3.XTR (Temp Lane lanes hpermApply)
open PriceFixed.Fsq
open scoped Classical 
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
variable {d : W3.Pod}

abbrev FieldAt (d : W3.Pod) (V : C.Obj) :=
  Temp d.p.I → Lane d.p.I lanes → R12EngineLift.Flag V

def sub (d : W3.Pod) (F : FieldAt d V) (a : d.Letter) : V.Sub :=
  (F (ifst a) (ifst (isnd a))).cut (isnd (isnd a))

def Move (d : W3.Pod) (g : Gate) (a b : d.Input) : Prop :=
  ∀ i : d.Index, ieval b (hpermApply (d.gate g) i) = ieval a i

theorem reverse {g : Gate} {a b : d.Input} (h : Move d g a b) : Move d g⁻¹ b a := by
  intro i
  rw [← h]
  have e : hpermApply (d.gate g) (hpermApply (d.gate g⁻¹) i) = i := by
    unfold W3.Pod.gate
    rw [← d.hall.move_mul, mul_inv_cancel, d.hall.move_one]
  rw [e]

variable {D : Script} [TapeTheoryFull] {S : SquareFull D}

theorem equivariant [FlagTheory.{1}] (T : FoldedSqFull D) (f : d.Input → T.states)
    (forward : ∀ g a b, Move d g a b → T.motion g (f a) ≤ f b)
    (g : Gate) (a b : d.Input) (h : Move d g a b) : T.motion g (f a) = f b := by
  apply le_antisymm (forward g a b h)
  have k := (T.motion g).toOrderIso.monotone (forward g⁻¹ b a (reverse h))
  rwa [map_inv, RIso.apply_inv_apply] at k

def leaf (h : W6.ShowUpstreamFull S) (x : S.tape.Cut)
    (frugal : S.Frugal S.tape x) (inv : S.tape.Sp x) : (fold h).states :=
  ⟨x, nice_mem_states' _ ⟨fold_fine h frugal, inv⟩⟩

variable [FlagTheory.{1}]

def overlap (d : W3.Pod) [Testable d.Index] (F : FieldAt d V) (a b : d.Input) : ℝ :=
  NSA.sts ((NSA.ravg fun i : d.Index =>
    (sub d F (ieval a i) ⊓ sub d F (ieval b i)).dim) / V.dim)

/-- Specialization of the pod implication at the given field, action and cheap lattice. -/
def Listens (d : W3.Pod) [Testable d.Index] (F : FieldAt d V) (T : FoldedSqFull D) : Prop :=
  0 < V.dim → R12EngineLift.Flag.LegalField F →
  ∀ f : d.Input → T.states, (∀ a, f a ∈ cheapLattice' T) →
    (∀ a b, len (f a ⊓ f b) = total T.states * overlap d F a b) →
    (∀ g a b, Move d g a b → T.motion g (f a) = f b) →
    ∃ m : Meter T.State, m.action = T.motion ∧
      ∀ z t, cut (m.eval z) t ∈ cheapLattice' T

theorem dial_of_channel (d : W3.Pod) [Testable d.Index] (F : FieldAt d V)
    (legal : R12EngineLift.Flag.LegalField F) (dim : V.dim = 1)
    (h : W6.ShowUpstreamFull S) (listen : Listens d F (fold h))
    (x : d.Input → S.tape.Cut) (frugal : ∀ a, S.Frugal S.tape (x a))
    (inv : ∀ a, S.tape.Sp (x a)) (cheap : ∀ a, S.tape.Cheap (x a))
    (length : ∀ a b, len (x a ⊓ x b) = overlap d F a b)
    (act : ∀ g a b, Move d g a b → (S.tape.act (Op.gate g)).map (x a) ≤ x b) :
    HasDial (fold h) := by
  let f := fun a => leaf h (x a) (frugal a) (inv a)
  have eqv : ∀ g a b, Move d g a b → (fold h).motion g (f a) = f b := by
    apply equivariant
    intro g a b m
    change ((fold h).motion g (f a)).val ≤ (f b).val
    rw [coe_motion']
    exact act g a b m
  have size : ∀ a b, len (f a ⊓ f b) = total (fold h).states * overlap d F a b := by
    intro a b
    rw [FoldedSqFull.total_cut, one_mul]
    exact length a b
  obtain ⟨m, action, cost⟩ := listen (dim.symm ▸ zero_lt_one) legal f
    (fun a => (mem_cheapLattice' _).mpr (cheap a)) size eqv
  refine ⟨m, action, fun a t => ?_⟩
  rw [← ShaOpsV2MainAux.meter_eval_one]
  exact (mem_cheapLattice' _).mp (cost _ _)

/-- The same channel must realize the lengths and the gate comparisons on this square. -/
def Receives (h : W6.ShowUpstreamFull S) : Prop :=
  ∃ (G : Scale) (κ : Sig G) (C : HXSysGlobal G κ) (V : C.Obj)
    (d : W3.Pod) (_ : Testable d.Index) (F : FieldAt d V),
    R12EngineLift.Flag.LegalField F ∧ V.dim = 1 ∧ Listens d F (fold h) ∧
    ∃ x : d.Input → S.tape.Cut,
      (∀ a, S.tape.Cheap (x a)) ∧
      (∀ a s, len (S.scene (S.tape.sat (x a)) s) ≤ s.val.width * len (x a)) ∧
      (∀ a, S.tape.Sp (x a)) ∧
      (∀ a b, len (x a ⊓ x b) = overlap d F a b) ∧
      ∀ g a b, Move d g a b → (S.tape.act (Op.gate g)).map (x a) ≤ x b

theorem has_dial {h : W6.ShowUpstreamFull S} (ch : Receives h) : HasDial (fold h) := by
  obtain ⟨G, κ, C, V, d, inst, F, legal, dim, listen, x, cheap, scene, inv, length, act⟩ := ch
  exact dial_of_channel d F legal dim h listen x (fun a => ⟨(cheap a).1, scene a⟩)
    inv cheap length act

end Conjectures.Bsd.R12SamOracleShard.Listen
end
