import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02DagAndEmpiricalClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X06Iteration
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08MeanLinear
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Sampling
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

namespace Conjectures.Bsd.ErXtrClean.XTR.Player

open ScaleExt
variable {I L Ω Z : Obj.{0}} {H : Scale}

/-- Uniform projection along a finite nonempty factor. -/
theorem average_fst {A B K : Type} [Finite B] [Finite K] [Nonempty K]
    (e : A ≃ B × K) (f : B → ℝ) :
    (∑' i, f (e i).1) / Nat.card A = (∑' i, f i) / Nat.card B := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite K
  have eq := e.tsum_eq (fun z => f z.1)
  rw [eq,tsum_fintype,tsum_fintype,Fintype.sum_prod_type,Nat.card_congr e,
    Nat.card_prod,Nat.cast_mul]
  have kn : (Nat.card K : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := K)).ne'
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← Finset.mul_sum]
  rw [mul_comm (Nat.card B : ℝ),mul_div_mul_left _ _ kn]

theorem LegalResidue.approx [Testable Ω] {f : Ω → H.R} (h : LegalResidue f) :
    ∃ u, Approx f u := by
  obtain ⟨r,⟨u,hu⟩,e⟩ := h ⟨Ω,inferInstance⟩ (iid Ω)
  refine ⟨u,?_⟩
  intro i
  have eq : f (ieval (iid Ω) i) = res H (r i) := (e i).2
  rw [idEval] at eq
  rw [eq,show ieval u i = r i from (congrFun hu i).symm]
  exact res_approx (e i).1

/-- A chart for the original equivalence with leftover random bits.
    The chart carries no scalar measurements or mean-preservation laws. -/
structure ProductChart (L Ω Z : Obj.{0}) where
  j : Stage
  A : Sample → Type
  B : Sample → Type
  K : Sample → Type
  ha : L.token = g j A
  hb : Ω.token = g j B
  hk : Z.token = g j K
  finiteB : ∀ i, Finite (B i)
  finiteK : ∀ i, Finite (K i)
  start : ∀ i, B i × K i
  equiv : ∀ i, A i ≃ B i × K i

namespace ProductChart
variable (d : ProductChart L Ω Z)

def projection : Arr L Ω :=
  pack (arrTok d.ha d.hb) (fun k i => (d.equiv k i).1)

include d in
theorem finite : HFinite L := by
  refine ⟨(finiteAt d.ha).mpr (Eventually.of_forall ?_)⟩
  intro k
  let _ := d.finiteB k
  let _ := d.finiteK k
  exact Finite.of_equiv _ (d.equiv k).symm

include d in
theorem nonempty : Nonempty L :=
  ⟨pack d.ha fun k => (d.equiv k).symm (d.start k)⟩

theorem pull (u : Arr Ω (fixed ℝ)) :
    ∃ v : Arr L (fixed ℝ), (∀ i, ieval v i = ieval u (ieval d.projection i)) ∧
      meanInternal v = meanInternal u := by
  obtain ⟨r,us,e⟩ := exists_pay ((tok_payload u).trans (arrTok d.hb (fixedTok ℝ d.j)))
  let vs := fun k i => us k (d.equiv (r k) i).1
  have h := arrTok (atStage d.ha r) (fixedTok ℝ r.stage)
  let v := pack h vs
  have hv : payload v = pay r.stage vs := payPack h vs
  have hp : payload d.projection = pay d.j (fun k i => (d.equiv k i).1) := payPack _ _
  refine ⟨v,?_,?_⟩
  · intro i
    obtain ⟨q,x,hx⟩ := exists_pay ((tok_payload i).trans (atStage d.ha r))
    apply payload_inj
    have hf := fixedTok ℝ q.stage
    have he := evalPay (atStage (atStage d.hb r) q) (payAt (payAt hp r) q) hx.symm
    exact (evalPay hf (payAt hv q) hx.symm).trans
      (evalPay hf (payAt (x := u) e.symm q) he).symm
  · rw [meanAt (atStage d.ha r) hv,meanAt (atStage d.hb r) e.symm]
    apply congrArg (germ r.stage)
    funext k
    let _ := d.finiteB (r k)
    let _ := d.finiteK (r k)
    let _ : Nonempty (d.K (r k)) := ⟨(d.start (r k)).2⟩
    exact average_fst (d.equiv (r k)) (us k)

theorem mean [HFinite Ω] [Nonempty Ω] [Testable Ω] (f : Ω → H.R) (l : LegalResidue f) :
    ravg (I := L) (fun i => f (ieval d.projection i)) = ravg f := by
  let _ := d.finite
  let _ := d.nonempty
  obtain ⟨u,h⟩ := l.approx
  obtain ⟨v,e,k⟩ := d.pull u
  have b : Approx (I := L) (fun i => f (ieval d.projection i)) v := by
    intro i
    rw [e i]
    exact h _
  rw [b.ravg_eq,h.ravg_eq,k]

end ProductChart

def sampler [HFinite Ω] [Nonempty Ω] [Testable Ω] {act : HPerm (Packet I) → HPerm Ω}
    (d : ProductChart (Lane I lanes) Ω Z)
    (rule : ∀ (p : HPerm (Packet I)) (x : Lane I lanes),
      ieval d.projection (hpermApply (relay p) x) = hpermApply (act p) (ieval d.projection x)) :
    Sampling act where
  roll := ieval d.projection
  legal := legalMap_of_internal ⟨_,rfl⟩
  mean f l := d.mean f l
  follows := rule

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
