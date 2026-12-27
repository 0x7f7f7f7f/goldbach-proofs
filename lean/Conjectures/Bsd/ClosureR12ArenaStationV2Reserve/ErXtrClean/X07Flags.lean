import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)

namespace Conjectures.Bsd.ErXtrClean
open HXSysFixed.Obj

variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysFixed G κ} {E : HXSysFixed H μ}
  {V : C.Obj} {W : E.Obj}

structure Grained (f : Hy ℝ → V.Sub) (s : W3.Grain G) : Prop where
  le {t u : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → t ≤ x → u ≤ x) : f t ≤ f u
  full {t : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → t ≤ x) : f t = ⊤
  empty {t : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → x < t) : f t = ⊥

structure Flag (V : C.Obj) where
  cut : Hy ℝ → V.Sub
  legal : Legal (fun t : fixed ℝ => cut t)
  support : ∃ s, Grained cut s

namespace Flag

def zeroCut (V : C.Obj) (t : Hy ℝ) : V.Sub := if t ≤ 0 then ⊤ else ⊥

def IsZero (X : Flag V) := ∀ t, X.cut t = zeroCut V t

/-- Plot presentation of the flag space. Both the grain and the cuts must
    have simultaneous representatives for every internal pair of probes. -/
def LegalField {I J : Obj.{0}} (f : I → J → Flag V) : Prop :=
  ∀ (Q : Probe) (v : Q → I) (l : Q → J),
    IsInternal (A := Q.obj) v → IsInternal (A := Q.obj) l →
    Plot (I := Q) (fun q => fun t : fixed ℝ => (f (v q) (l q)).cut t) ∧
    ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
      (fun q => (s q).points) ∧ ∀ q, Grained (f (v q) (l q)).cut (s q)

end Flag

end Conjectures.Bsd.ErXtrClean
end
