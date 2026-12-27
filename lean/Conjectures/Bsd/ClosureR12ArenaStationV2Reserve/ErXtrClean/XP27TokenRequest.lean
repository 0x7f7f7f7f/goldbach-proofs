import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X12Prepared
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP24TokenBounds
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP25WritePairs
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP26TransferLadder
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XW01WritesAndCarries
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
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
namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open HXSysFixed.Obj ScaleExt
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {I J A : Obj.{0}} {r : Hy ℤ}

open W3.XTR (Bit)
open Lab
open scoped Classical
variable {Ω R : Obj.{0}}

/- Play/Tower. Use the same pairing throughout a single transfer. -/
def cellPair (I J : Obj.{0}) : Codec.PairingData I J := Classical.choice (Codec.pairing I J)
def zip (i : I) (j : J) : ProdObj I J := (cellPair I J).pair i j
def left (x : ProdObj I J) : I := ieval (cellPair I J).left x
def right (x : ProdObj I J) : J := ieval (cellPair I J).right x

theorem left_zip (i : I) (j : J) : left (zip i j) = i := (cellPair I J).fst i j
theorem right_zip (i : I) (j : J) : right (zip i j) = j := (cellPair I J).snd i j
theorem in_left : IsInternal (@left I J) := internal_eval _
theorem in_right : IsInternal (@right I J) := internal_eval _
theorem in_zip {f : A → I} {g : A → J} (hf : IsInternal f) (hg : IsInternal g) :
    IsInternal (A := A) (B := ProdObj I J) (fun i => zip (f i) (g i)) := by
  obtain ⟨u,rfl⟩ := hf
  obtain ⟨v,rfl⟩ := hg
  exact (cellPair I J).joint u v

abbrev Ask (Ω : Obj.{0}) := ProdObj Questions Ω
def plus : Bit := std false
def minus : Bit := std true
theorem signs_ne : minus ≠ plus := by
  change std true ≠ std false
  rw [← germ_const Stage.first true,← germ_const Stage.first false]
  intro h
  obtain ⟨_,e⟩ := ((germ_eq ..).mp h).exists
  exact Bool.noConfusion e

def addressOf (s : Bit) (t u : Tok) (w : Ω) : Ask Ω :=
  zip (zip s (zip t u)) w

theorem in_address {s : A → Bit} {t u : A → Tok} {w : A → Ω}
    (hs : IsInternal s) (ht : IsInternal t) (hu : IsInternal u) (hw : IsInternal w) :
    IsInternal (A := A) (fun i => addressOf (s i) (t i) (u i) (w i)) :=
  in_zip (in_zip hs (in_zip ht hu)) hw

theorem ask_test [f : Testable Ω] : Testable (Ask Ω) :=
  Codec.testProd code_questions.test f

theorem ask_nonempty [f : Nonempty Ω]
    (token : Tok) : Nonempty (Ask Ω) :=
  ⟨addressOf plus token token (Classical.choice f)⟩

theorem has_token : Nonempty Tok := by
  have pop (n : Hy ℕ) : Nonempty (HFin (n+1)) := by
    obtain ⟨j,x,rfl⟩ := hy_single_germ n
    have e : germ j x + 1 = germ j (fun k => x k + 1) := by
      rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
      exact hyMap₂_germ (· + ·) _ _ _
    exact ⟨pack (fin_token e) fun _ => ⟨0,Nat.zero_lt_succ _⟩⟩
  let z : Cell := Classical.choice (pop (cap+cap+1))
  let row : Row := zip plus (zip (iconst Bank z) (Classical.choice (pop bankSize)))
  exact ⟨zip (zip plus (zip (emptySet Pairing) row)) plus⟩

/- Launch/Stock. The block is the first coordinate of the original tape. -/

/- Play/Page and Play/Build. Signed reads and running sums are
    addressed by the same internal token in the simultaneous request. -/

/- XTR/Stack. A relation on representatives gives an isomorphism on the
    two quotients if both projections are onto and both kernels agree. -/

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
