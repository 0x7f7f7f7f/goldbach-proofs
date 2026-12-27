import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Arrows
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut2Residue
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   RankCircuits/NSA/{REval,RAvg} and EllipticRank/SAM/{Clock,Port,Spec}. -/

noncomputable section
open scoped Classical

namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2 (Testable iconst iconst_apply)

variable {I : Obj.{0}} {j : Stage} {α : Sample → Type}

/-- Uniform expectation on the finite representative. -/
def uniformMean {A : Type} (v : A → ℝ) : ℝ := (∑ᶠ i, v i) / Nat.card A

private def decodeMean (A : Type) (f : D.{0}) : ℝ :=
  if h : f.type = (A → ℝ) then uniformMean (cast h f.val) else 0

/-- Take the mean of the same internal arrow at every sample. -/
def uniformHAvg (v : Arr I HReal) : Hy ℝ :=
  (germEquiv ℝ).symm (G.map₂ decodeMean I.token (payload v))

variable {G : Scale}

/-- Residue expectation of the uniform distribution, evaluated on an internal
approximation as in REval. The default is used only off that domain. -/
def ravg [Testable I] [Nonempty I] (f : I → G.R) : G.R :=
  if h : ∃ v : Arr I HReal, ∀ i, G.EqMod (ieval v i) (f i).val then
    G.res (uniformHAvg h.choose)
  else 0

end Conjectures.Bsd.ShaAvArenaV2.NSA

