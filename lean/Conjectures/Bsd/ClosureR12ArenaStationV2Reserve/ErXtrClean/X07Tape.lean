import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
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

namespace Conjectures.Bsd.ErXtrClean

variable {I : Obj.{0}} {j : Stage} {α : Sample → Type}
theorem fixedTok (A : Type) (j : Stage) :
    (fixed A).token = g j (fun _ => A) := by
  change gc Type A = _
  rw [← germEquiv_std, ← germ_const j A]
  exact (germEquiv Type).apply_symm_apply _

theorem fixedPay {A : Type} {x : fixed A} {xs : Sample → A}
    (h : payload x = pay j xs) : (x : Hy A) = germ j xs := by
  apply (germEquiv A).injective
  rw [show germEquiv A (germ j xs) = g j xs from (germEquiv A).apply_symm_apply _]
  apply (payCEquiv A).injective
  apply Subtype.ext
  exact h

theorem payFixed {A : Type} (x : fixed A) {xs : Sample → A}
    (h : (x : Hy A) = germ j xs) : payload x = pay j xs := by
  change (payCEquiv A (germEquiv A x)).1 = _
  rw [h, show germEquiv A (germ j xs) = g j xs from (germEquiv A).apply_symm_apply _]
  rfl

theorem permTok (h : I.token = g j α) :
    (HPerm I).token = g j (fun k => Equiv.Perm (α k)) := by
  change (obj₂ Equiv I I).token = _
  rw [obj₂, Obj.token_ofToken, h]
  rfl

theorem finsetTok (h : I.token = g j α) :
    (HFinset I).token = g j (fun k => Finset (α k)) := by
  rw [HFinset, obj₁, Obj.token_ofToken, h]
  rfl

namespace XTR

/-- Bit permutations act contravariantly on the argument of a packet. -/
def sew (p : HPerm I) : HPerm (Packet I) := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h))
  let r := t.choose
  let q := t.choose_spec.choose
  exact pack (permTok (arrTok (atStage h r) (fixedTok Bool r.stage)))
    (fun k => Equiv.arrowCongr (q k) (Equiv.refl _))

def align {R : Obj.{0}} (p : HPerm (Packet I)) : HPerm (Tape I R) := by
  let a := obj_pair_tok (Packet I) R
  have h := a.choose_spec.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h.1))
  let r := t.choose
  let q := t.choose_spec.choose
  exact pack (permTok (arrTok (atStage h.2 r) (atStage h.1 r)))
    (fun k => Equiv.arrowCongr (Equiv.refl _) (q k))

def relay {n : Hy ℕ} (p : HPerm (Packet I)) : HPerm (Lane I n) := by
  let a := obj_pair_tok (Packet I) (HFin n)
  have h := a.choose_spec.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h.1))
  let r := t.choose
  let q := t.choose_spec.choose
  exact pack (permTok (arrTok (atStage h.2 r)
    (prodTok (atStage h.1 r) (fixedTok Bool r.stage))))
    (fun k => Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr (q k) (Equiv.refl _)))

def himage (p : HPerm I) (s : HFinset I) : HFinset I := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h))
  let r := t.choose
  let q := t.choose_spec.choose
  let u := exists_pay ((tok_payload s).trans (finsetTok (atStage h r)))
  let v := u.choose
  let xs := u.choose_spec.choose
  exact pack (finsetTok (atStage (atStage h r) v))
    (fun k => (xs k).map (q (v k)).toEmbedding)

private def complement {A : Type} (s : Finset A) : Finset A := by
  classical
  exact if h : Finite A then
    (letI := h; ((s : Set A)ᶜ).toFinite.toFinset) else ∅

def oppSet [HFinite I] (s : HFinset I) : HFinset I := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload s).trans (finsetTok h))
  let r := t.choose
  let xs := t.choose_spec.choose
  exact pack (finsetTok (atStage h r)) (fun k => complement (xs k))

def tempZero (I : Obj.{0}) : Temp I := iconst I (B := fixed ℝ) (std (0 : ℝ))

def indicator (s : HFinset I) (c : Hy ℝ := 1) : Temp I := by
  classical
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload s).trans (finsetTok h))
  let r := t.choose
  let xs := t.choose_spec.choose
  let u := exists_pay ((tok_payload (I := fixed ℝ) c).trans (fixedTok ℝ r.stage))
  let v := u.choose
  let cs := u.choose_spec.choose
  exact pack (arrTok (atStage (atStage h r) v) (fixedTok ℝ v.stage))
    (fun k i => if i ∈ xs (v k) then cs k else 0)

def spin (p : HPerm I) (x : Temp I) : Temp I := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload p).trans (permTok h))
  let r := t.choose
  let q := t.choose_spec.choose
  let u := exists_pay ((tok_payload x).trans (arrTok (atStage h r) (fixedTok ℝ r.stage)))
  let v := u.choose
  let xs := u.choose_spec.choose
  exact pack (arrTok (atStage (atStage h r) v) (fixedTok ℝ v.stage))
    (fun k i => xs k ((q (v k)).symm i))

/-- Standard deviation of the displacement. Both vectors use a common
    stage before taking the squared Euclidean norm. -/
def sigma (x y : Temp I) : Hy ℝ := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  have hx := arrTok h (fixedTok ℝ a.choose)
  let t := exists_pay ((tok_payload x).trans hx)
  let r := t.choose
  let xs := t.choose_spec.choose
  let u := exists_pay ((tok_payload y).trans (atStage hx r))
  let v := u.choose
  let ys := u.choose_spec.choose
  exact germ v.stage (fun k => Real.sqrt (Real.log 2 * ∑' i, (xs (v k) i - ys k i)^2))

end XTR
end Conjectures.Bsd.ErXtrClean
end
