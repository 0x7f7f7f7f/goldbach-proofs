import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X04Focus
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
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
open HXSysFixed.Obj XTR
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {P : Recipient E} {I : Obj.{0}}

namespace XTR.Player

variable {A J : Obj.{0}} {r : Hy ℤ}

theorem truth_at {j : Stage} {u : Sample → Prop} :
    Truth (germ j u) ↔ ∀ᶠ k in base j, u k := by
  unfold Truth germ
  rw [Equiv.apply_symm_apply]
  change (↑(u ∘ trim j) : Germ full Prop) = ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, u (trim j w) = True) ↔ ∀ᶠ w in full, u (trim j w)
  simp only [eq_iff_iff,iff_true]

/-- Comparisons of levels give genuine internal predicates on each probe. -/
theorem internal_le {f g : A → fixed ℝ} (hf : IsInternal f) (hg : IsInternal g) :
    ∃ u : IPred A, ∀ i, Truth (ieval u i) ↔ (f i : Hy ℝ) ≤ g i := by
  obtain ⟨u,rfl⟩ := hf
  obtain ⟨v,rfl⟩ := hg
  obtain ⟨j,B,h⟩ := obj_single_tok A
  obtain ⟨s,x,hx⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨t,y,hy⟩ := exists_pay ((tok_payload v).trans
    (arrTok (atStage h s) (fixedTok ℝ s.stage)))
  have hi := atStage (atStage h s) t
  let z := fun k i => x (t k) i ≤ y k i
  let w := pack (arrTok hi (fixedTok Prop t.stage)) z
  have hw : payload w = pay t.stage z := payPack _ _
  refine ⟨w,fun i => ?_⟩
  obtain ⟨q,a,e⟩ := exists_pay ((tok_payload i).trans hi)
  have l := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt (x := u) hx.symm t) q) e.symm)
  have m := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (x := v) hy.symm q) e.symm)
  have n := fixedPay (evalPay (fixedTok Prop q.stage) (payAt hw q) e.symm)
  change Truth (ieval w i) ↔ _
  rw [n,l,m,truth_at]
  exact (hyPred₂_iff (· ≤ ·)).symm

end XTR.Player
end Conjectures.Bsd.ErXtrClean
end
