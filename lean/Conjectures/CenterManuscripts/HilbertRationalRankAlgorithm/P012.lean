import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Mist_Lift
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Rectangle_Local_Coat
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P010
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P011
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Basic.Real.Basic
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
lemma OAI.NumberTheory.RankCircuits.EC.Theta.x_surj (T:OAI.NumberTheory.RankCircuits.EC.Theta) (x) :
    ∃ P,P≠0∧T.x P=x:=by
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (x^3+T.A*x+T.B) (by decide:0<2)
  obtain ⟨P,h,hx,-⟩:=T.xy_surj hy
  exact ⟨P,h,hx⟩
namespace OAI.NumberTheory.RankCircuits.EC.Model
variable (E:Model) (w:World)
open Classical in
def rho:World→Pt→ℝ
  | .inf g,P => ‖E.auto g P‖
  | w@(.fin _),P =>
    if P=0 then 0 else (Real.sqrt (max 1 (w.v (E.T.x P))))⁻¹
lemma rho_inf (g) (P):E.rho (.inf g) P = ‖E.auto g P‖ := rfl
@[simp] lemma rho_zero:E.rho w 0=0:=by cases w <;> simp [rho]
@[simp] lemma rho_neg (P):E.rho w (-P)=E.rho w P:=by
  cases w <;> simp [rho]
  split <;> rename_i h <;> rw [neg_eq_zero] at h <;> simp [h]
lemma rho_sub_swap (P Q):E.rho w (P-Q)=E.rho w (Q-P):=by rw [←rho_neg,neg_sub]
lemma rho_basic (P) :
    0≤E.rho w P∧E.rho w P≤1∧(E.rho w P=0↔P=0):=by
  cases w with
  | inf g=>exact ⟨norm_nonneg _,(Pt.norm_le _).trans (by norm_num),by simp [rho]⟩
  | fin =>
    rw [rho]
    split
    · simp_all
    · rename_i h;focus (rename_i _ri0 _ri1;open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1↦let _d0:=Tropic.Basis.mk 31 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) fun h↦Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h↦Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) fun h↦Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h↦Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.fork Mist.kit 6 (fun h↦Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.fork Mist.kit 7 (fun h↦Tropic.Step.zero Mist.kit) fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))))));have _d1:=Tropic.spot_intro Mist.kit _d0;have _d2:=_d1 8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 31);have _d3:=Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit)));have _d4:=Tropic.Lin.rzPlus Mist.kit _d0;have _d5:=Tropic.Lin.rzNeg Mist.kit _d0;have _d6:=Tropic.Lin.radd Mist.kit _d0;have _d7:=_d1 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 31);have _d8:=_d1 1 (Real.log (Tropic.Step.one Mist.kit)) 31 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 31);have _d9:=_d1 2 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 31 (Eq.refl (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Eq.refl 31);have _d10:=_d1 3 (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) 31 (Eq.refl (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2))) (Eq.refl 31);have _d11:=_d1 4 (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 31 (Eq.refl (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Eq.refl 31);have _d12:=_d1 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))))) (Eq.refl 31);have _d13:=Tropic.Lin.rzTimes Mist.kit _d0;have _d14:=_d1 6 (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) 31 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))))) (Eq.refl 31);have _d15:=_d1 7 (Tropic.Step.zero Mist.kit) 31 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 31);have _d16:=Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit)));have _d17:=Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit)));have _d18:=_d17 false;have _d19:=Tropic.Op.maxX Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P));have _d20:=Tropic.Step.inv_good Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Eq.refl (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))));(fun h h_2 h_3 h_4 h_5↦Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 31 8)) _d2 (((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))).plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2)).plus (((Tropic.Pack.spot (Nat.pow 31 1)).times 3).plus ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))).plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2)) (_d3 (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 0)) _d7 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 2)) _d9 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))))) (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap) (Tropic.Lin.rscale Mist.kit _d0 (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 1 2 (Mist.Rule.log_pow (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)))) ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2))) (_d4 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 2)) _d9 (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))))) (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2) (_d13 (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 6)) _d14 (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 (Mist.Rule.log_inv √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))))) 2) ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2) (_d13 (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 8)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 6)) _d14 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))))) 2))))) ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2) (_d16 (Tropic.Pack.spot (Nat.pow 31 7)).swap (_d17 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 h) 2)) (((Tropic.Pack.spot (Nat.pow 31 1)).times 3).plus ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5)))) (_d3 ((Tropic.Pack.spot (Nat.pow 31 1)).times 3) (_d16 (Tropic.Pack.spot (Nat.pow 31 1)) (_d18 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 h_2) 3) ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5))) (_d3 (Tropic.Pack.spot (Nat.pow 31 0)) (_d18 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 0)) _d7 h_3) (Tropic.Pack.spot (Nat.pow 31 5)) (_d18 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 h_4)))) 1 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))).plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2)).plus (((Tropic.Pack.spot (Nat.pow 31 1)).times 3).plus ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5))))).plus ((Tropic.Pack.spot (Nat.pow 31 8)).swap.times 2).swap) 31 (Eq.refl 31) (Eq.refl true)) h_5) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_l (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Tropic.Step.one Mist.kit) false _d19 (Tropic.Step.pos_one Mist.kit)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) false (Mist.Rule.bridge_eq (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Mist.Rule.sqrt_sq (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Mist.Rule.bridge_nn (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) ((World.fin _ri1).v (E.T.x P)) false (Tropic.Op.maxY Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Mist.Abs.basic (World.fin _ri1).v (E.T.x P)).left)))) (Mist.Rule.bridge_s (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Step.one Mist.kit) false ((fun h h_2↦h ((Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Step.one Mist.kit)).mpr h_2)) ((fun h h_2 h_3↦h_2 (And.intro h_3 h)) (Tropic.Op.iffNeg ((√(max 1 ((World.fin _ri1).v (E.T.x P))))⁻¹=0) (P=0) ((fun h h_2↦h ((_d20 false false).mp h_2)) ((fun h h_2↦h ((Mist.Rule.sqrtz (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))).mp h_2)) (Mist.Rule.bridge_np (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Tropic.Step.one Mist.kit) false _d19 (Tropic.Step.pos_one Mist.kit)))) ((Iff.refl ¬P=0).mp h)) ((fun h h_2 h_3↦h_2 (And.intro h h_3)) ((_d20 true false).mpr (Mist.Rule.sqrtn (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) h_1))) (Tropic.Step.pos_one Mist.kit))))
lemma rho_nonneg (P):0≤E.rho w P:=(E.rho_basic w P).1
lemma rho_le_one (P):E.rho w P≤1:=(E.rho_basic w P).2.1
lemma rho_pos {P} (hp:P≠0):0<E.rho w P:=by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h↦h ((Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (E.rho w P)).mpr ((fun h h_1 h_2↦h_1 (Tropic.Step.sign_zero Mist.kit (E.rho w P) h h_2)) (rho_basic E w P).left ((fun h h_1 h_2↦h_1 (h.mp h_2)) (rho_basic E w P).right.right ((Iff.refl ¬P=0).mp hp)))))
section
variable [Mist.Ultra w.v]
lemma rho_x {P} (hp:P≠0) :
    E.rho w P^2*max 1 (w.v (E.T.x P))=1:=by
  cases w with
  | inf g=>exact (World.not_ultra g inferInstance).elim
  | fin=>rw [rho,ite_eq_right hp];grind
private lemma na_nat {v:AbsoluteValue ℂ ℝ} [Mist.Ultra v] (n:ℕ):v n≤1:=by
  induction n with
  | zero=>simp
  | succ m ih=>rw [Nat.cast_succ];exact (Mist.Ultra.na _ _).trans (max_le ih (by simp))
private lemma na_int {v:AbsoluteValue ℂ ℝ} [Mist.Ultra v] (n:ℤ):v n≤1:=by
  rcases Int.natAbs_eq n with h | h
  · rw [h];simpa using na_nat (v:=v) n.natAbs
  · rw [h,Int.cast_neg,v.map_neg];simpa using na_nat (v:=v) n.natAbs
private lemma na_sub {v:AbsoluteValue ℂ ℝ} [Mist.Ultra v] (x y:ℂ):v (x - y) ≤ max (v x) (v y):=by
  rw [sub_eq_add_neg];exact (Mist.Ultra.na _ _).trans (by rw [v.map_neg])
private lemma na_add_eq_left {v:AbsoluteValue ℂ ℝ} [Mist.Ultra v] {x y:ℂ} (h:v y<v x) :
    v (x+y)=v x:=by
  apply le_antisymm ((Mist.Ultra.na x y).trans (max_le le_rfl h.le))
  have h1:=na_sub (v:=v) (x+y) y
  rw [add_sub_cancel_right] at h1
  exact (le_max_iff.mp h1).resolve_right h.not_ge
lemma rho_y {P} (hp:P≠0) :
    E.rho w P^3*max 1 (w.v (E.T.y P))=1:=by
  have hx:=E.rho_x w hp
  have hon:=congrArg w.v (show E.T.y P^2=E.T.x P^3+E.a*E.T.x P+E.b from E.on hp)
  rw [map_pow] at hon
  have hkey:max 1 (w.v (E.T.y P))^2=max 1 (w.v (E.T.x P))^3:=by
    by_cases hle:w.v (E.T.x P)≤1
    · have hy2:w.v (E.T.y P)^2≤1:=by
        rw [hon]
        refine (Mist.Ultra.na _ _).trans (max_le ((Mist.Ultra.na _ _).trans (max_le ?_ ?_)) (na_int E.b))
        · rw [map_pow];exact pow_le_one₀ (w.v.nonneg _) hle
        · rw [map_mul];exact (mul_le_of_le_one_left (w.v.nonneg _) (na_int E.a)).trans hle
      have hy:w.v (E.T.y P)≤1:=by nlinarith [w.v.nonneg (E.T.y P)]
      rw [max_eq_left hle,max_eq_left hy];norm_num
    · have hgt:1<w.v (E.T.x P):=lt_of_not_ge hle
      have hrest:w.v ((E.a:ℂ)*E.T.x P+E.b)<w.v (E.T.x P^3):=by
        rw [map_pow]
        have h1:w.v ((E.a:ℂ)*E.T.x P+E.b)≤w.v (E.T.x P):=by
          refine (Mist.Ultra.na _ _).trans (max_le ?_ ((na_int E.b).trans hgt.le))
          rw [map_mul];exact mul_le_of_le_one_left (w.v.nonneg _) (na_int E.a)
        have h2:w.v (E.T.x P)<w.v (E.T.x P)^3 :=
          calc w.v (E.T.x P)=w.v (E.T.x P)*1:=(mul_one _).symm
            _<w.v (E.T.x P)*w.v (E.T.x P)^2:=mul_lt_mul_of_pos_left (one_lt_pow₀ hgt (by decide)) (zero_lt_one.trans hgt)
            _=w.v (E.T.x P)^3:=by ring
        exact h1.trans_lt h2
      have heq:w.v (E.T.y P)^2=w.v (E.T.x P)^3:=by
        rw [hon,add_assoc,na_add_eq_left hrest,map_pow]
      have hgt3:1<w.v (E.T.x P)^3:=one_lt_pow₀ hgt (by decide)
      have hy1:1<w.v (E.T.y P):=by nlinarith [w.v.nonneg (E.T.y P),heq,hgt3]
      rw [max_eq_right hgt.le,max_eq_right hy1.le,heq]
  have hsq:(E.rho w P^3*max 1 (w.v (E.T.y P)))^2=1:=by
    calc (E.rho w P^3*max 1 (w.v (E.T.y P)))^2
        = (E.rho w P^2)^3*max 1 (w.v (E.T.y P))^2:=by ring
      _=(E.rho w P^2*max 1 (w.v (E.T.x P)))^3:=by rw [hkey];ring
      _=1:=by rw [hx,one_pow]
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (pow_nonneg (E.rho_nonneg w P) _) (le_trans zero_le_one (le_max_left _ _))) (by decide)).mp hsq
lemma rho_eq_one (P):E.rho w P=1↔P≠0∧w.v (E.T.x P)≤1:=by
  by_cases h:P=0
  · simp [h]
  · have hx:=E.rho_x w h
    constructor
    · intro h1;rw [h1,one_pow,one_mul] at hx;exact ⟨h,(le_max_right _ _).trans_eq hx⟩
    · rintro ⟨_,hle⟩;rw [max_eq_left hle,mul_one] at hx
      exact (pow_eq_one_iff_of_nonneg (E.rho_nonneg w P) (by decide)).mp hx
omit [Mist.Ultra w.v] in
private lemma chord_rule (v:AbsoluteValue ℂ ℝ) [Mist.Ultra v] (A B:ℤ) (a b c m t:ℂ)
    (e1:c=m^2 - a - b)
    (e2:a*b+b*c+c*a=A - 2*m*t)
    (e3:a*b*c=t^2-B) :
    min (v a) (v b) ≤ max 1 (v c):=by
  by_contra hlt
  have hgt:max 1 (v c) < min (v a) (v b):=lt_of_not_ge hlt
  set M:=min (v a) (v b)
  have hM1:1<M:=(le_max_left _ _).trans_lt hgt
  have hcM:v c<M:=(le_max_right _ _).trans_lt hgt
  have hMa:M≤v a:=min_le_left _ _
  have hMb:M≤v b:=min_le_right _ _
  have hMab:M*max (v a) (v b)=v a*v b:=min_mul_max (v a) (v b)
  have hm2:v m^2 ≤ max (v a) (v b):=by
    have h1:m^2=c+a+b:=by linear_combination -e1
    rw [← map_pow,h1]
    exact (Mist.Ultra.na _ _).trans (max_le ((Mist.Ultra.na _ _).trans (max_le (hcM.le.trans (hMa.trans (le_max_left _ _))) (le_max_left _ _))) (le_max_right _ _))
  have ht2:v t^2 ≤ max (v a*v b*v c) 1:=by
    have h1:t^2=a*b*c+B:=by linear_combination -e3
    rw [← map_pow,h1]
    exact (Mist.Ultra.na (a*b*c) (B:ℂ)).trans (max_le_max (by rw [map_mul,map_mul]) (na_int B))
  have hmt:v (2*m*t)<v a*v b:=by
    have hle2:v (2*m*t)^2≤v m^2*v t^2:=by
      rw [map_mul,map_mul]
      have h2:v (2:ℂ)≤1:=by simpa using na_nat (v:=v) 2
      have h0:v (2:ℂ)*v m*v t≤v m*v t:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (v.nonneg _) h2) (v.nonneg _)
      calc (v (2:ℂ)*v m*v t)^2≤(v m*v t)^2 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (v.nonneg _) (v.nonneg _)) (v.nonneg _)) h0 2
        _=v m^2*v t^2:=by ring
    have hmaxpos:0 < max (v a) (v b):=(zero_lt_one.trans hM1).trans_le (hMa.trans (le_max_left _ _))
    have habpos:0<v a*v b:=mul_pos ((zero_lt_one.trans hM1).trans_le hMa) ((zero_lt_one.trans hM1).trans_le hMb)
    have hprod:max (v a) (v b)*max (v a*v b*v c) 1<(v a*v b)^2:=by
      rw [mul_max_of_nonneg _ _ hmaxpos.le,max_lt_iff]
      constructor
      · calc max (v a) (v b)*(v a*v b*v c) < max (v a) (v b)*(v a*v b*M) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcM habpos) hmaxpos
          _=(M*max (v a) (v b))*(v a*v b):=by ring
          _=(v a*v b)^2:=by rw [hMab,sq]
      · rw [mul_one]
        have h1:max (v a) (v b)<v a*v b:=by nlinarith
        have h2:1<v a*v b:=by nlinarith
        nlinarith
    have hsq:v (2*m*t)^2<(v a*v b)^2 :=
      hle2.trans_lt ((mul_le_mul hm2 ht2 (sq_nonneg _) hmaxpos.le).trans_lt hprod)
    nlinarith [v.nonneg (2*m*t)]
  have hab_eq:a*b=((A:ℂ) - 2*m*t) - c*(a+b):=by linear_combination e2
  have hc_ab:v (c*(a+b))<v a*v b:=by
    rw [map_mul]
    have hmaxpos:0 < max (v a) (v b):=(zero_lt_one.trans hM1).trans_le (hMa.trans (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_left (Mist.Ultra.na a b) (v.nonneg c)).trans_lt
      ((mul_lt_mul_of_pos_right hcM hmaxpos).trans_eq hMab)
  have hA:v (A:ℂ)<v a*v b:=(na_int A).trans_lt (by nlinarith)
  have hcontra:v (a*b)<v a*v b:=by
    rw [hab_eq]
    exact (na_sub _ _).trans_lt (max_lt ((na_sub _ _).trans_lt (max_lt hA hmt)) hc_ab)
  rw [map_mul] at hcontra;exact lt_irrefl _ hcontra
lemma rho_ultra (P Q):E.rho w (P+Q) ≤ max (E.rho w P) (E.rho w Q):=by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  rcases eq_or_ne (P+Q) 0 with e|ne
  · open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h↦(fun h h_1 h_2↦h_1 (Mist.Rule.bridge_nn (Tropic.Op.sup Mist.kit (E.rho w P) (E.rho w Q)) (E.rho w P) false h_2 h)) (rho_basic E w P).left ((fun h h_1 h_2↦Mist.Rule.bridge_pn (E.rho w (P+Q)) (Tropic.Op.sup Mist.kit (E.rho w P) (E.rho w Q)) false h h_2 h_1) ((fun h h_1↦h ((Tropic.Op.leSub Mist.kit (E.rho w (P+Q)) (Tropic.Op.sup Mist.kit (E.rho w P) (E.rho w Q))).mpr h_1)) h) (Tropic.Step.of_zero Mist.kit (E.rho w (P+Q)) true ((rho_basic E w (P+Q)).right.right.mpr e))) (Tropic.Op.maxX Mist.kit (E.rho w P) (E.rho w Q)))
  have c:=E.chord hp hq ne
  have b:=chord_rule w.v _ _ _ _ _ _ _ c.sum c.pair (c.prod (E.on hp))
  have hpx:=E.rho_x w hp
  have hqx:=E.rho_x w hq
  have hnx:=E.rho_x w ne
  rcases le_total (w.v (E.T.x P)) (w.v (E.T.x Q)) with hle | hle
  · refine le_max_of_le_left ?_
    have ha:max 1 (w.v (E.T.x P)) ≤ max 1 (w.v (E.T.x (P+Q))) :=
      max_le (le_max_left _ _) (by rw [← min_eq_left hle];exact b)
    have h1:E.rho w (P+Q)^2*max 1 (w.v (E.T.x P))≤1 :=
      (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq hnx
    have hsq:E.rho w (P+Q)^2≤E.rho w P^2 :=
      le_of_mul_le_mul_right (h1.trans_eq hpx.symm) (zero_lt_one.trans_le (le_max_left _ _))
    exact le_of_pow_le_pow_left₀ (by decide:2≠0) (E.rho_nonneg w P) hsq
  · refine le_max_of_le_right ?_
    have hb:max 1 (w.v (E.T.x Q)) ≤ max 1 (w.v (E.T.x (P+Q))) :=
      max_le (le_max_left _ _) (by rw [← min_eq_right hle];exact b)
    have h1:E.rho w (P+Q)^2*max 1 (w.v (E.T.x Q))≤1 :=
      (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq hnx
    have hsq:E.rho w (P+Q)^2≤E.rho w Q^2 :=
      le_of_mul_le_mul_right (h1.trans_eq hqx.symm) (zero_lt_one.trans_le (le_max_left _ _))
    exact le_of_pow_le_pow_left₀ (by decide:2≠0) (E.rho_nonneg w Q) hsq
lemma rho_nsmul_le (n:ℕ) (P):E.rho w (n•P)≤E.rho w P:=by
  induction n with
  | zero=>simpa using E.rho_nonneg w P
  | succ n ih=>rw [succ_nsmul];exact (E.rho_ultra ..).trans (max_le ih le_rfl)
end
lemma rho_triangle (P Q):E.rho w (P+Q)≤E.rho w P+E.rho w Q:=by
  cases w with
  | inf=>simp only [rho_inf,map_add];exact norm_add_le ..
  | fin e=>focus (rename_i _ri0;open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h↦let _d0:=Tropic.Basis.mk 17 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h↦E.rho (World.fin e) P) fun h↦E.rho (World.fin e) Q) (Tropic.fork Mist.kit 2 (fun h↦Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) fun h↦Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h↦E.rho (World.fin e) (P+Q)) fun h↦Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) (Tropic.fork Mist.kit 6 (fun h↦Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.fork Mist.kit 7 (fun h↦Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) fun h↦Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)))));have _d1:=Tropic.spot_intro Mist.kit _d0;have _d2:=_d1 3 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))) (Eq.refl 17);have _d3:=Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) true (Tropic.Pack.spot (Nat.pow 17 3)) _d2;have _d4:=Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)));have _d5:=Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)));have _d6:=Tropic.Lin.rzPlus Mist.kit _d0;have _d7:=Tropic.Lin.rzNeg Mist.kit _d0;have _d8:=Tropic.Lin.radd Mist.kit _d0;have _d9:=_d1 0 (E.rho (World.fin e) P) 17 (Eq.refl (E.rho (World.fin e) P)) (Eq.refl 17);have _d10:=_d1 1 (E.rho (World.fin e) Q) 17 (Eq.refl (E.rho (World.fin e) Q)) (Eq.refl 17);have _d11:=Eq.refl (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q));have _d12:=_d1 2 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) 17 _d11 (Eq.refl 17);have _d13:=_d1 4 (E.rho (World.fin e) (P+Q)) 17 (Eq.refl (E.rho (World.fin e) (P+Q))) (Eq.refl 17);have _d14:=Tropic.Op.subRow Mist.kit (E.rho (World.fin e) (P+Q));have _d15:=_d6 ((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap) (_d8 (E.rho (World.fin e) P) (Tropic.Pack.spot (Nat.pow 17 0)) _d9 (E.rho (World.fin e) Q) (Tropic.Pack.spot (Nat.pow 17 1)) _d10 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 2)) _d12 _d11)) (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) (_d8 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 3)) _d2 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 2)) _d12 (E.rho (World.fin e) (P+Q)) (Tropic.Pack.spot (Nat.pow 17 4)) _d13 (_d14 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))))));have _d16:=_d1 5 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P))) (Eq.refl 17);have _d17:=_d1 6 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) 17 (Eq.refl (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Eq.refl 17);have _d18:=Tropic.Op.subRow Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q));have _d19:=_d1 7 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))) (Eq.refl 17);have _d20:=_d8 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 7)) _d19 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 6)) _d17 (E.rho (World.fin e) (P+Q)) (Tropic.Pack.spot (Nat.pow 17 4)) _d13 (_d14 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)));have _d21:=Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)));have _d22:=_d21 false;have _d23:=_d21 true;have _d24:=Tropic.checked Mist.kit _d0;have _d25:=_d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q))) (Eq.refl 17);have _d26:=Tropic.Op.leSub Mist.kit (E.rho (World.fin e) (P+Q));have _d27:=(_d26 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))).mp (rho_ultra E (World.fin e) P Q);have _d28:=(fun h h_1↦h ((_d26 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))).mpr h_1)) h;(fun h h_1 h_2 h_3↦_d3 (((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus ((Tropic.Pack.spot (Nat.pow 17 5)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)) (_d4 ((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 1))) (_d4 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d5 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d15 ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d8 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) (Tropic.Pack.spot (Nat.pow 17 5)) _d16 (E.rho (World.fin e) P) (Tropic.Pack.spot (Nat.pow 17 0)) _d9 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 6)) _d17 (_d18 (E.rho (World.fin e) P))) (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) _d20))) (Tropic.Pack.spot (Nat.pow 17 1)) (_d22 (E.rho (World.fin e) Q) (Tropic.Pack.spot (Nat.pow 17 1)) _d10 h)) ((Tropic.Pack.spot (Nat.pow 17 5)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap) (_d4 (Tropic.Pack.spot (Nat.pow 17 5)).swap (_d23 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) (Tropic.Pack.spot (Nat.pow 17 5)) _d16 h_1) (Tropic.Pack.spot (Nat.pow 17 7)).swap (_d23 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 7)) _d19 h_2))) 0 (_d24 ((((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus ((Tropic.Pack.spot (Nat.pow 17 5)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)).plus ((Tropic.Pack.spot (Nat.pow 17 3)).swap.times 1).swap) 17 (Eq.refl 17) (Eq.refl true)) h_3) (rho_basic E (World.fin e) Q).left (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) true ((fun h↦Classical.byContradiction fun h_1↦h (Tropic.Op.maxComp Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q) h_1)) ((fun h h_1↦h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) true h_1)) fun h↦(fun h↦(fun h h_1 h_2 h_3↦_d3 (((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus ((Tropic.Pack.spot (Nat.pow 17 8)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)) (_d4 ((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 0))) (_d4 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d5 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d15 ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d8 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 8)) _d25 (E.rho (World.fin e) Q) (Tropic.Pack.spot (Nat.pow 17 1)) _d10 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 6)) _d17 (_d18 (E.rho (World.fin e) Q))) (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) _d20))) (Tropic.Pack.spot (Nat.pow 17 0)) (_d22 (E.rho (World.fin e) P) (Tropic.Pack.spot (Nat.pow 17 0)) _d9 h)) ((Tropic.Pack.spot (Nat.pow 17 8)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap) (_d4 (Tropic.Pack.spot (Nat.pow 17 8)).swap (_d23 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 8)) _d25 h_1) (Tropic.Pack.spot (Nat.pow 17 7)).swap (_d23 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P+Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 7)) _d19 h_2))) 0 (_d24 ((((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus ((Tropic.Pack.spot (Nat.pow 17 8)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)).plus ((Tropic.Pack.spot (Nat.pow 17 3)).swap.times 1).swap) 17 (Eq.refl 17) (Eq.refl true)) h_3) (rho_basic E (World.fin e) P).left h _d27 _d28) h))) _d27 _d28))
lemma rho_add (P Q):E.rho w (P+Q)≤w.loss 2*max (E.rho w P) (E.rho w Q):=by
  cases w with
  | inf g=>rw [World.loss_inf];grind [E.rho_triangle (.inf g) P Q]
  | fin=>rw [World.loss_fin,one_mul];exact E.rho_ultra ..
lemma rho_nsmul (n:ℕ) (P) :
    E.rho w (n•P)≤w.loss n*E.rho w P:=by
  cases w with
  | inf=>simp only [World.loss_inf,rho_inf,map_nsmul];exact norm_nsmul_le ..
  | fin=>rw [World.loss_fin,one_mul];exact E.rho_nsmul_le ..
lemma rho_add_rules (P Q) :
    E.rho w (P+Q)≤w.loss 2*max (E.rho w P) (E.rho w Q) ∧
    E.rho w P≤w.loss 2*max (E.rho w (P+Q)) (E.rho w Q) ∧
    E.rho w Q≤w.loss 2*max (E.rho w P) (E.rho w (P+Q)) :=
  ⟨E.rho_add .., by simpa using E.rho_add w (P+Q) (-Q),by simpa using E.rho_add w (-P) (P+Q)⟩
lemma rho_sub_rules (P Q) :
    E.rho w (P-Q)≤w.loss 2*max (E.rho w P) (E.rho w Q) ∧
    E.rho w P≤w.loss 2*max (E.rho w (P-Q)) (E.rho w Q) ∧
    E.rho w Q≤w.loss 2*max (E.rho w P) (E.rho w (P-Q)):=by
  simpa only [sub_eq_add_neg,rho_neg] using E.rho_add_rules w P (-Q)
variable [Mist.Ultra w.v]
lemma xy_int {P} (hp:E.rho w P=1) :
    w.v (E.T.x P)≤1∧w.v (E.T.y P)≤1:=by
  obtain ⟨ne,hx⟩:=(E.rho_eq_one ..).mp hp
  focus (rename_i _ri0;open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h↦let _d0:=Tropic.Basis.mk 31 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h↦Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) fun h↦Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h↦Real.log (w.v (E.T.y P))) (Tropic.fork Mist.kit 3 (fun h↦Real.log (E.rho w P)) fun h↦Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h↦Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) fun h↦Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.fork Mist.kit 7 (fun h↦Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.fork Mist.kit 8 (fun h↦Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) fun h↦Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))))));have _d1:=Tropic.spot_intro Mist.kit _d0;have _d2:=_d1 0 (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 31);have _d3:=Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit)));have _d4:=Tropic.Lin.rzPlus Mist.kit _d0;have _d5:=Tropic.Lin.rzNeg Mist.kit _d0;have _d6:=Tropic.Lin.radd Mist.kit _d0;have _d7:=_d1 1 (Real.log (Tropic.Step.one Mist.kit)) 31 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 31);have _d8:=_d1 2 (Real.log (w.v (E.T.y P))) 31 (Eq.refl (Real.log (w.v (E.T.y P)))) (Eq.refl 31);have _d9:=Tropic.Lin.req Mist.kit _d0;have _d10:=_d1 3 (Real.log (E.rho w P)) 31 (Eq.refl (Real.log (E.rho w P))) (Eq.refl 31);have _d11:=_d1 4 (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) 31 (Eq.refl (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3))) (Eq.refl 31);have _d12:=_d1 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P))))) (Eq.refl 31);have _d13:=_d1 6 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) 31 (Eq.refl (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Eq.refl 31);have _d14:=Eq.refl (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))));have _d15:=_d1 7 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) 31 _d14 (Eq.refl 31);have _d16:=_d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))))) (Eq.refl 31);have _d17:=_d1 9 (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) 31 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) (Eq.refl 31);have _d18:=Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit)));have _d19:=_d18 false;have _d20:=Tropic.Op.maxY Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P));have _d21:=(fun h h_1↦h ((Tropic.Op.leSub Mist.kit (w.v (E.T.y P)) (Tropic.Step.one Mist.kit)).mpr h_1)) ((fun h h_1 h_2↦h_1 (And.intro h h_2)) hx h);have _d22:=Mist.Rule.eq_sign (E.rho w P) (Tropic.Step.one Mist.kit);have _d23:=Mist.Rule.bridge_pn (w.v (E.T.y P)) (Tropic.Step.one Mist.kit) false _d21 ((_d22 false hp).mp (rho_basic E w P).left);have _d24:=Eq.refl (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))));(fun h h_1 h_2 h_3↦Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 31 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 1)).times 3)).plus ((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap)) (_d3 ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 1)).times 3)) (_d3 (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Real.log (w.v (E.T.y P))) (Tropic.Pack.spot (Nat.pow 31 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3) (Tropic.Lin.rzTimes Mist.kit _d0 ((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap) (_d9 (Real.log (E.rho w P)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Mist.Rule.eq_log (E.rho w P) (Tropic.Step.one Mist.kit) hp)) 3) (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap) (Tropic.Lin.rscale Mist.kit _d0 (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 (Real.log (E.rho w P)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 1 3 (Mist.Rule.log_pow (E.rho w P) 3)))) (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap)) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 (Real.log (w.v (E.T.y P))) (Tropic.Pack.spot (Nat.pow 31 2)) _d8 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 6)) _d13 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))))) (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap) (_d6 (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 6)) _d13 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 _d14))) ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) (Tropic.Pack.spot (Nat.pow 31 8)) _d16 (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 9)) _d17 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))))) ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap) (_d9 (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 9)) _d17 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Mist.Rule.eq_log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.Step.one Mist.kit) (rho_y E w ne)))))))) ((Tropic.Pack.spot (Nat.pow 31 1)).times 3) (Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 1)) (_d19 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 h) 3)) ((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap) (_d3 (Tropic.Pack.spot (Nat.pow 31 5)) (_d19 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 h_1) (Tropic.Pack.spot (Nat.pow 31 8)).swap (_d18 true (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) (Tropic.Pack.spot (Nat.pow 31 8)) _d16 h_2))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 1)).times 3)).plus ((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap)).plus ((Tropic.Pack.spot (Nat.pow 31 0)).swap.times 1).swap) 31 (Eq.refl 31) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_l (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (w.v (E.T.y P)) false _d20 _d23) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) true (Mist.Rule.log_mul (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) _d24 (Tropic.Step.prod_nz Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) _d24 ((fun h h_1↦h (Tropic.Step.of_zero Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) true h_1)) ((fun h h_1↦h ((Tropic.Step.pow_odd Mist.kit (E.rho w P) (Tropic.Op.pow Mist.kit (E.rho w P) 3) 1 (Eq.refl (Tropic.Op.pow Mist.kit (E.rho w P) 3)) true).mp h_1)) ((fun h h_1↦h ((_d22 true hp).mp h_1)) (Tropic.Step.pos_one Mist.kit)))) ((fun h h_1↦h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) true h_1)) (Mist.Rule.bridge_np (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (w.v (E.T.y P)) false _d20 _d23))))) (Mist.Rule.bridge_s (w.v (E.T.y P)) (Tropic.Step.one Mist.kit) false _d21 (Tropic.Step.pos_one Mist.kit))))
lemma slope_exact {P Q} (hp:E.rho w P=1) (hq:E.rho w Q=1) (hn:P+Q≠0) :
    max 1 (w.v (E.T.slope P Q))*E.rho w (P+Q)=1:=by
  obtain ⟨np,xp⟩:=(E.rho_eq_one ..).mp hp
  obtain ⟨nq,xq⟩:=(E.rho_eq_one ..).mp hq
  have hsum:=congrArg w.v (E.chord np nq hn).sum
  have hkey:max 1 (w.v (E.T.x (P+Q)))=max 1 (w.v (E.T.slope P Q))^2:=by
    by_cases hm:w.v (E.T.slope P Q)≤1
    · have hxle:w.v (E.T.x (P+Q))≤1:=by
        rw [hsum]
        exact (na_sub _ _).trans (max_le ((na_sub _ _).trans (max_le (by rw [map_pow];exact pow_le_one₀ (w.v.nonneg _) hm) xp)) xq)
      rw [max_eq_left hxle,max_eq_left hm,one_pow]
    · have hgt:1<w.v (E.T.slope P Q):=lt_of_not_ge hm
      have hrew:E.T.slope P Q^2 - E.T.x P - E.T.x Q=E.T.slope P Q^2+(-(E.T.x P+E.T.x Q)):=by ring
      have hlt:w.v (-(E.T.x P+E.T.x Q))<w.v (E.T.slope P Q^2):=by
        rw [w.v.map_neg,map_pow]
        exact ((Mist.Ultra.na _ _).trans (max_le xp xq)).trans_lt (by nlinarith)
      have heq:w.v (E.T.x (P+Q))=w.v (E.T.slope P Q)^2:=by
        rw [hsum,hrew,na_add_eq_left hlt,map_pow]
      rw [heq,max_eq_right (by nlinarith),max_eq_right hgt.le]
  have hsq:(max 1 (w.v (E.T.slope P Q))*E.rho w (P+Q))^2=1:=by
    calc (max 1 (w.v (E.T.slope P Q))*E.rho w (P+Q))^2
        = E.rho w (P+Q)^2*max 1 (w.v (E.T.x (P+Q))):=by rw [hkey];ring
      _=1:=E.rho_x w hn
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (E.rho_nonneg w _)) (by decide)).mp hsq
lemma jac {P} (hp:E.rho w P=1) :
    w.v (discriminant E.a E.b) ≤
      max (w.v (3*E.T.x P^2+E.a)) (w.v (2*E.T.y P))^2:=by
  have np:P≠0:=((E.rho_eq_one w P).mp hp).1
  obtain ⟨hx,hy⟩:=E.xy_int w hp
  rw [(E.on np).discriminant_expansion]
  have h3x:w.v (3*E.T.x P)≤1:=by
    rw [map_mul];exact (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v:=w.v) 3)).trans hx
  have hd:w.v (3*E.T.x P^2+E.a)≤1:=by
    refine (Mist.Ultra.na _ _).trans (max_le ?_ (na_int E.a))
    rw [map_mul,map_pow];exact (mul_le_of_le_one_left (pow_nonneg (w.v.nonneg _) _) (by simpa using na_nat (v:=w.v) 3)).trans (pow_le_one₀ (w.v.nonneg _) hx)
  have hc1:w.v (16*((3*E.T.x P)^2 - 4*(3*E.T.x P^2+E.a)))≤1:=by
    rw [map_mul]
    refine (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v:=w.v) 16)).trans ((na_sub _ _).trans (max_le ?_ ?_))
    · rw [map_pow];exact pow_le_one₀ (w.v.nonneg _) h3x
    · rw [map_mul];exact (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v:=w.v) 4)).trans hd
  have hc2:w.v (4*(-4*(3*E.T.x P)^3 - 27*E.T.y P^2+18*(3*E.T.x P)*(3*E.T.x P^2+E.a)))≤1:=by
    rw [map_mul]
    refine (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v:=w.v) 4)).trans ((Mist.Ultra.na _ _).trans (max_le ((na_sub _ _).trans (max_le ?_ ?_)) ?_))
    · rw [map_mul,w.v.map_neg,map_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (w.v.nonneg _) _) (by simpa using na_nat (v:=w.v) 4)).trans (pow_le_one₀ (w.v.nonneg _) h3x)
    · rw [map_mul,map_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (w.v.nonneg _) _) (by simpa using na_nat (v:=w.v) 27)).trans (pow_le_one₀ (w.v.nonneg _) hy)
    · rw [map_mul,map_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (w.v.nonneg _) (w.v.nonneg _)) hd).trans ((mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v:=w.v) 18)).trans h3x)
  refine (Mist.Ultra.na _ _).trans (max_le ?_ ?_)
  · rw [map_mul,map_pow];exact (mul_le_of_le_one_right (sq_nonneg _) hc1).trans (pow_le_pow_left₀ (w.v.nonneg _) (le_max_left _ _) 2)
  · rw [map_mul,map_pow];exact (mul_le_of_le_one_right (sq_nonneg _) hc2).trans (pow_le_pow_left₀ (w.v.nonneg _) (le_max_right _ _) 2)
omit [Mist.Ultra w.v] in
private lemma xy_lower_aux (v:AbsoluteValue ℂ ℝ) [Mist.Ultra v] {a:ℤ}
    {x y X Y m} (c:Slope a x y X (-Y) m)
    (hx:v x≤1) (hX:v X≤1) :
    max (v (3*x^2+a)) (v (2*y)) ≤ max 1 (v m)*max (v (x-X)) (v (y-Y)):=by
  have i1:3*x^2+a=m*(y-Y)+(2*x+X)*(x-X):=by linear_combination -c.dual
  have i2:2*y=m*(x-X)+(y-Y):=by linear_combination -c.slope
  have h2x:v (2*x+X)≤1:=by
    refine (Mist.Ultra.na _ _).trans (max_le ?_ hX)
    rw [map_mul];exact (mul_le_of_le_one_left (v.nonneg _) (by simpa using na_nat (v:=v) 2)).trans hx
  have hM:1 ≤ max 1 (v m):=le_max_left _ _
  have hm:v m ≤ max 1 (v m):=le_max_right _ _
  rw [i1,i2]
  refine max_le ((Mist.Ultra.na _ _).trans (max_le ?_ ?_)) ((Mist.Ultra.na _ _).trans (max_le ?_ ?_))
  · rw [map_mul];exact mul_le_mul hm (le_max_right _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · rw [map_mul];exact mul_le_mul (h2x.trans hM) (le_max_left _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · rw [map_mul];exact mul_le_mul hm (le_max_left _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_right (v.nonneg _)) hM)
lemma xy_lower {P Q} (hp:E.rho w P=1) (hq:E.rho w Q=1) :
    Real.sqrt (w.v (discriminant E.a E.b))*E.rho w (P-Q) ≤
      max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)):=by
  rw [sub_eq_add_neg P]
  rcases eq_or_ne (P + -Q) 0 with h|h
  · rw [h,rho_zero,mul_zero];exact le_max_of_le_left (w.v.nonneg _)
  have hq':E.rho w (-Q)=1:=by simpa
  have c:=E.chord ((E.rho_eq_one ..).mp hp).1 ((E.rho_eq_one ..).mp hq').1 h
  rw [Theta.x_neg,Theta.y_neg] at c
  have low:=xy_lower_aux w.v c.toSlope (E.xy_int w hp).1 (E.xy_int w hq).1
  have hse:=E.slope_exact w hp hq' h
  have hrt:Real.sqrt (w.v (discriminant E.a E.b)) ≤ max (w.v (3*E.T.x P^2+E.a)) (w.v (2*E.T.y P)) :=
    (Real.sqrt_le_sqrt (E.jac w hp)).trans_eq (Real.sqrt_sq (le_max_of_le_left (w.v.nonneg _)))
  calc Real.sqrt (w.v (discriminant E.a E.b))*E.rho w (P + -Q)
      ≤ (max 1 (w.v (E.T.slope P (-Q)))*max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)))*E.rho w (P + -Q) :=
        mul_le_mul_of_nonneg_right (hrt.trans low) (E.rho_nonneg w _)
    _=(max 1 (w.v (E.T.slope P (-Q)))*E.rho w (P + -Q))*max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)):=by ring
    _=max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)):=by rw [hse,one_mul]
end OAI.NumberTheory.RankCircuits.EC.Model
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField DeskTheory Sharp
namespace Sale
variable {K L:Type} [Field K] [NumberField K]
  {S:Scene} {P:Setup K S}
def read (kt:Kit K) (p:Nat.Primes) (m:ℕ) (z:Gal(K/ℚ)→L→𝓞 K)
    (σ:Gal(K/ℚ)) (i:L×Arch K):ZMod (p.val^m) :=
  kt.coord L (z σ) i
variable [Fintype L]
def Masked (s:Band) (n:ℕ) (A:Gal(K/ℚ)→Matrix L L K)
    {α:Type} (d:Desk P α) (z:α→Gal(K/ℚ)→L→𝓞 K):Prop :=
  ∃ x y:α→L→𝓞 K, ∀ σ i,PowerTag σ.toAlgHom.toRingHom s n d
    (fun a=>z a σ i+y a i - Track.act (A σ) (x a) i)
def Discount (P:Setup K S) (kt:Kit K) (s:Band) (n:ℕ) (p:Nat.Primes)
    (A:Gal(K/ℚ)→Matrix L L K) (h:ℝ) (m:ℕ) (saving:ℝ):Prop :=
  ∃ r:FinEmb K p→ℝ,saving ≤ ∑ v,wt K*r v ∧
    ∀ v {α:Type} (d:Desk P α) (z:α→Gal(K/ℚ)→L→𝓞 K),
      Masked s n A d z → ∀ t,
      d.ctx.Q (some ⟨p,v⟩) 0 (t+Flow.Test.exact h (read kt p m ∘ z)) ≤
        d.ctx.Q (some ⟨p,v⟩) 0 t +
          (h*(m*Real.log p.val *
            ((Module.finrank ℚ K:ℝ)^2*Fintype.card L)) - r v)
end Sale
end OAI.NumberTheory.RankCircuits.Square
end
section
section
namespace OAI.NumberTheory.RankCircuits.Tropic.X
lemma clearEq (k:Kit) (x y z:k.K) (h:x⁻¹=y)
    (n:¬ Good k false false x):Good k false false ((x*y-1)*z) :=
  show (x*y-1)*z=0 from by rw [← h,mul_inv_cancel₀ n,sub_self,zero_mul]
end X
end Tropic
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
private lemma param_key {a b:ℤ} {x y u v X Y m t:ℂ}
    (h:Chord a x y u v X Y m) (hxy:On a b x y) (ht:t=y-m*x) :
    -(x*v*Y+u*y*Y - X*y*v)=2*a*m*t - 3*b*m^2:=by
  have dy:y=m*x+t:=by rw [ht];ring
  have dv:v=m*u+t:=by linear_combination h.slope - ht
  have dY:Y = -(m*X+t):=by linear_combination h.last+ht
  have prod:=h.prod hxy
  have pair:=h.pair
  rw [←ht] at prod pair
  rw [dy,dv,dY]
  linear_combination 3*m^2*prod+2*m*t*pair+t^2*h.sum
private lemma small_power {r:ℝ} (hr0:0≤r) (hr:r<1) (k:ℕ) :
    r^(k+1)<1:=by
  calc
    _=r*r^k:=by rw [pow_succ,mul_comm]
    _≤r*1:=mul_le_mul_of_nonneg_left
      (by simpa only [one_pow] using pow_le_pow_left₀ hr0 hr.le k) hr0
    _<1:=by simpa only [mul_one] using hr
private lemma close_norm_eq (V:AbsoluteValue ℂ ℝ) [Mist.Ultra V]
    {a b:ℂ} (hd:V (a-b)<V a):V a=V b:=by
  rcases (Mist.Ultra.sub V a b).2.1 with hb|he
  · have h:V (a-b+b) ≤ max (V (a-b)) (V b):=Mist.Ultra.na _ _
    rw [sub_add_cancel,max_eq_left hb] at h
    exact ((not_lt_of_ge h) hd).elim
  · exact he
private lemma param_bound {a b:ℤ} {x y u v X Y m:ℂ}
    (h:Chord a x y u v X Y m) (hxy:On a b x y)
    (V:AbsoluteValue ℂ ℝ) [Mist.Ultra V] (r:ℝ) (hr0:0≤r) (hr:r<1)
    (hx:1≤r^2*V x) (hu:1≤r^2*V u) (hX:1≤r^2*V X)
    (hy:V y ^2=V x^3) (hv:V v ^2=V u^3) (hY:V Y ^2=V X^3) :
    V (x/y+u/v - X/Y)≤r^5:=by
  have r2lt:r^2<1:=small_power hr0 hr 1
  have large {z:ℂ} (hz:1≤r^2*V z):1<V z:=by
    by_contra! h
    have hle:=mul_le_mul_of_nonneg_left h (sq_nonneg r)
    rw [mul_one] at hle
    exact (not_lt_of_ge (hz.trans hle)) r2lt
  have nonzero_y {z t:ℂ} (hz:1≤r^2*V z)
      (ht:V t^2=V z^3):t≠0:=by
    intro he
    have ht':(0:ℝ)=V z^3:=by simpa [he] using ht
    exact (ne_of_gt (pow_pos (zero_lt_one.trans (large hz)) 3)) ht'.symm
  obtain ⟨ny,nv,nY⟩:y≠0∧v≠0∧Y≠0 :=
    ⟨nonzero_y hx hy,nonzero_y hu hv,nonzero_y hX hY⟩
  obtain ⟨t,ht⟩:∃ t,t=y-m*x:=⟨_,rfl⟩
  rw [show x/y+u/v - X/Y = -(2*a*m*t - 3*b*m^2)/(y*v*Y) by
    rw [←param_key h hxy ht]
    field_simp]
  have prod:=h.prod hxy
  rw [←ht] at prod
  have largeProd:1<V (x*u*X):=by
    rw [map_mul,map_mul]
    calc
      1<V x:=large hx
      _=V x*1:=by rw [mul_one]
      _≤V x*V u:=mul_le_mul_of_nonneg_left (large hu).le (V.nonneg _)
      _=V x*V u*1:=by rw [mul_one]
      _≤_:=mul_le_mul_of_nonneg_left (large hX).le (mul_nonneg (V.nonneg _) (V.nonneg _))
  have tt:t^2=x*u*X+(b:ℂ):=by linear_combination -prod
  have q0:=(Mist.Ultra.add V (x*u*X) (b:ℂ)).2.2.resolve_left
    (not_le_of_gt ((Mist.Ultra.int V b).trans_lt largeProd))
  rw [←tt,map_pow,map_mul,map_mul] at q0
  have q:V t^2=V x*V u*V X:=q0
  have p:V (y*v*Y)=V t^3:=by
    apply (pow_left_inj₀ (V.nonneg _) (pow_nonneg (V.nonneg _) 3) (by decide:2≠0)).mp
    calc
      _=V y^2*V v^2*V Y^2:=by rw [map_mul,map_mul];ring
      _=(V x*V u*V X)^3:=by rw [hy,hv,hY];ring
      _=_:=by rw [←q];ring
  have pairBound {z z':ℂ} (hz:1≤r^2*V z) (hz':1≤r^2*V z') :
      1≤r^4*V z*V z':=by
    calc
      _≤(r^2*V z)*(r^2*V z'):=by
        simpa only [one_mul] using mul_le_mul hz hz' zero_le_one (zero_le_one.trans hz)
      _=_:=by ring
  have bx:V x≤(r^2*V t)^2:=by
    calc
      V x=V x*1:=by rw [mul_one]
      _≤V x*(r^4*V u*V X):=mul_le_mul_of_nonneg_left (pairBound hu hX) (V.nonneg _)
      _=_:=by rw [mul_pow,q];ring
  have bu:V u≤(r^2*V t)^2:=by
    calc
      V u=V u*1:=by rw [mul_one]
      _≤V u*(r^4*V x*V X):=mul_le_mul_of_nonneg_left (pairBound hx hX) (V.nonneg _)
      _=_:=by rw [mul_pow,q];ring
  have bX:V X≤(r^2*V t)^2:=by
    calc
      V X=V X*1:=by rw [mul_one]
      _≤V X*(r^4*V x*V u):=mul_le_mul_of_nonneg_left (pairBound hx hu) (V.nonneg _)
      _=_:=by rw [mul_pow,q];ring
  have sm:m^2=X+x+u:=by linear_combination -h.sum
  have hm:V m^2 ≤ max (max (V X) (V x)) (V u):=by
    rw [←map_pow,sm]
    have hinner:V (X+x) ≤ max (V X) (V x):=Mist.Ultra.na _ _
    have hout:V (X+x+u) ≤ max (V (X+x)) (V u):=Mist.Ultra.na _ _
    exact hout.trans (max_le_max hinner le_rfl)
  have b1:V m≤r^2*V t :=
    le_of_pow_le_pow_left₀ (by decide:2≠0)
      (mul_nonneg (sq_nonneg r) (V.nonneg t)) (hm.trans (max_le (max_le bX bx) bu))
  have triple:1≤(r^2*V x)*(r^2*V u)*(r^2*V X):=by
    have hxu:1≤(r^2*V x)*(r^2*V u):=by
      simpa only [one_mul] using mul_le_mul hx hu zero_le_one (zero_le_one.trans hx)
    simpa only [one_mul] using mul_le_mul hxu hX zero_le_one (zero_le_one.trans hxu)
  have hs:(1:ℝ)^2≤(r^3*V t)^2:=by
    rw [one_pow,mul_pow,q]
    convert triple using 1
    ring
  have b2:1≤r^3*V t:=le_of_pow_le_pow_left₀ (by decide:2≠0)
    (mul_nonneg (pow_nonneg hr0 3) (V.nonneg t)) hs
  have tpos:0<V t:=by
    apply lt_of_le_of_ne (V.nonneg _)
    intro he
    rw [←he,mul_zero] at b2
    norm_num at b2
  have hAc:V ((2:ℂ)*a)≤1:=by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 2) (Mist.Ultra.int V a) (V.nonneg _) zero_le_one
  have hBc:V ((3:ℂ)*b)≤1:=by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 3) (Mist.Ultra.int V b) (V.nonneg _) zero_le_one
  have hmT:V m≤V t:=b1.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right r2lt.le (V.nonneg t))
  have hm1:V m*V t≤r^2*(V t)^2:=by
    calc
      _≤(r^2*V t)*V t:=mul_le_mul_of_nonneg_right b1 (V.nonneg _)
      _=_:=by ring
  have hm2:V m^2≤r^2*(V t)^2:=by
    calc
      _=V m*V m:=sq _
      _≤V m*V t:=mul_le_mul_of_nonneg_left hmT (V.nonneg _)
      _≤_:=hm1
  have hA:V (2*a*m*t)≤r^2*(V t)^2:=by
    rw [map_mul,map_mul]
    calc
      _≤(1*V m)*V t:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAc (V.nonneg m)) (V.nonneg t)
      _≤_:=by simpa only [one_mul] using hm1
  have hB:V (3*b*m^2)≤r^2*(V t)^2:=by
    rw [map_mul,map_pow]
    calc
      _≤1*V m^2:=mul_le_mul_of_nonneg_right hBc (sq_nonneg _)
      _≤_:=by simpa only [one_mul] using hm2
  have hnum:V (2*a*m*t - 3*b*m^2) ≤ max (V (2*a*m*t)) (V (3*b*m^2)):=by
    simpa only [sub_eq_add_neg,V.map_neg] using
      (show V (2*a*m*t + -(3*b*m^2)) ≤
        max (V (2*a*m*t)) (V (-(3*b*m^2))) from Mist.Ultra.na _ _)
  rw [map_div₀,V.map_neg,p]
  apply (div_le_iff₀ (pow_pos tpos 3)).mpr
  calc
    _≤_:=hnum
    _≤r^2*(V t)^2:=max_le hA hB
    _=r^2*(V t)^2*1:=by rw [mul_one]
    _≤r^2*(V t)^2*(r^3*V t) :=
      mul_le_mul_of_nonneg_left b2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _=_:=by ring
variable (E:Model) (w:World)
def param (P):=E.T.x P/E.T.y P
@[simp] lemma param_zero:E.param 0=0:=by simp [param]
@[simp] lemma param_neg (P):E.param (-P) = -E.param P:=by simp [param,div_neg]
section
variable [Mist.Ultra w.v]
private lemma small_coords {P:Pt} (ne:P≠0) (hp:E.rho w P<1) :
    E.rho w P^2*w.v (E.T.x P)=1∧E.rho w P^3*w.v (E.T.y P)=1:=by
  have hx:=E.rho_x w ne
  have hy:=E.rho_y w ne
  have h2:E.rho w P^2<1:=small_power (E.rho_nonneg w P) hp 1
  have h3:E.rho w P^3<1:=small_power (E.rho_nonneg w P) hp 2
  have xgt:1<w.v (E.T.x P):=by
    by_contra! h
    rw [max_eq_left h,mul_one] at hx
    exact h2.ne hx
  have ygt:1<w.v (E.T.y P):=by
    by_contra! h
    rw [max_eq_left h,mul_one] at hy
    exact h3.ne hy
  exact ⟨by simpa only [max_eq_right xgt.le] using hx,
    by simpa only [max_eq_right ygt.le] using hy⟩
lemma v_param {P} (hp:E.rho w P<1):w.v (E.param P)=E.rho w P:=by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  obtain ⟨hx,hy⟩:=small_coords E w ne hp
  have hy0:w.v (E.T.y P)≠0:=by
    intro h
    rw [h,mul_zero] at hy
    norm_num at hy
  rw [param,map_div₀]
  apply (div_eq_iff hy0).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 (E.rho_pos w ne).ne')
  calc
    _=1:=hx
    _=_:=by rw [←hy];ring
lemma param_add {P Q} {r:ℝ} (hp:E.rho w P≤r) (hq:E.rho w Q≤r) (hr:r<1) :
    w.v (E.param P+E.param Q - E.param (P+Q))≤r^5:=by
  have hr0:=(E.rho_nonneg w P).trans hp
  rcases eq_or_ne P 0 with rfl|np
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne Q 0 with rfl|nq
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [e,eq_neg_of_add_eq_zero_left e]
    simpa using pow_nonneg hr0 5
  have bounds {S} (h:E.rho w S≤r) (n:S≠0) :
      1≤r^2*w.v (E.T.x S)∧w.v (E.T.y S)^2=w.v (E.T.x S)^3:=by
    obtain ⟨hx,hy⟩:=small_coords E w n (h.trans_lt hr)
    have hs:=pow_le_pow_left₀ (E.rho_nonneg w S) h 2
    refine ⟨hx.symm.trans_le (mul_le_mul_of_nonneg_right hs (w.v.nonneg _)),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 6 (E.rho_pos w n).ne')
    calc
      _=(E.rho w S^3*w.v (E.T.y S))^2:=by ring
      _=1:=by rw [hy,one_pow]
      _=(E.rho w S^2*w.v (E.T.x S))^3:=by rw [hx,one_pow]
      _=_:=by ring
  obtain ⟨x,y⟩:=bounds hp np
  obtain ⟨u,v⟩:=bounds hq nq
  obtain ⟨X,Y⟩:=bounds ((E.rho_ultra w P Q).trans (max_le hp hq)) ne
  exact param_bound (E.chord np nq ne) (E.on np) _ _ hr0 hr x u X y v Y
lemma param_nsmul {P} (hp:E.rho w P<1) (n:ℕ) :
    w.v (n*E.param P - E.param (n•P))≤E.rho w P^5:=by
  induction n with
  | zero=>simpa using pow_nonneg (E.rho_nonneg w P) 5
  | succ n ih =>
    have b:=E.param_add w (E.rho_nsmul_le w n P) le_rfl hp
    rw [Nat.cast_succ,succ_nsmul]
    rw [show (n+1)*E.param P - E.param (n•P+P) =
      (n*E.param P - E.param (n•P)) +
        (E.param (n•P)+E.param P - E.param (n•P+P)) by ring]
    exact (Mist.Ultra.na _ _).trans (max_le ih b)
lemma rho_exact {P} (n:ℕ) (h:E.rho w P^4<w.v (n:ℂ)) :
    E.rho w (n•P)=w.v (n:ℂ)*E.rho w P:=by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have hp:E.rho w P<1:=by
    by_contra! hp
    have h4:1≤E.rho w P^4:=by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hp 4
    exact (not_lt_of_ge ((Mist.Ultra.nat w.v n).trans h4)) h
  have herr:=E.param_nsmul w hp n
  have hv:E.rho w P^5<w.v ((n:ℂ)*E.param P):=by
    rw [map_mul,E.v_param w hp]
    calc
      _=E.rho w P^4*E.rho w P:=by ring
      _<_:=mul_lt_mul_of_pos_right h (E.rho_pos w ne)
  have he:=close_norm_eq w.v (herr.trans_lt hv)
  rw [map_mul,E.v_param w hp,E.v_param w ((E.rho_nsmul_le w n P).trans_lt hp)] at he
  exact he.symm
lemma rho_unit {P} (hp:E.rho w P<1) {n:ℕ} (hn:w.v (n:ℂ)=1) :
    E.rho w (n•P)=E.rho w P:=by
  have h4:E.rho w P^4<w.v (n:ℂ):=by
    rw [hn]
    exact small_power (E.rho_nonneg w P) hp 3
  rw [E.rho_exact w n h4,hn,one_mul]
lemma rho_grid_unit {P} {n:ℕ} (hn:w.v (n:ℂ)=1) (h:P∈grid n) (ne:P≠0) :
    E.rho w P=1:=by
  by_contra b
  have hp:=(E.rho_le_one w P).lt_of_ne b
  have he:=E.rho_unit w hp hn
  rw [mem_grid.mp h,rho_zero] at he
  exact (E.rho_pos w ne).ne' he.symm
end
lemma rho_grid {P} {n:ℕ} (hn:0<n) (h:P∈grid n) (ne:P≠0) :
    1≤n*E.rho w P:=by
  cases w with
  | inf g =>
    have:NeZero n:=⟨hn.ne'⟩
    rw [rho_inf]
    exact norm_grid (mem_grid.mpr (by rw [← map_nsmul,mem_grid.mp h,map_zero])) (by simpa)
  | fin e =>
    by_contra b
    have unit:=(World.fin e).v_nat_both n hn.ne'
    have npos:0<(n:ℝ):=by exact_mod_cast hn
    have hr:E.rho (.fin e) P<(n:ℝ)⁻¹:=by
      rw [←one_div]
      apply (lt_div_iff₀ npos).mpr
      simpa only [mul_comm] using lt_of_not_ge b
    have hpow:E.rho (.fin e) P^4≤E.rho (.fin e) P:=by
      have h3:E.rho (.fin e) P^3≤1:=by
        simpa only [one_pow] using
          pow_le_pow_left₀ (E.rho_nonneg (.fin e) P) (E.rho_le_one (.fin e) P) 3
      calc
        _=E.rho (.fin e) P*E.rho (.fin e) P^3:=by ring
        _≤E.rho (.fin e) P*1:=mul_le_mul_of_nonneg_left h3 (E.rho_nonneg (.fin e) P)
        _=_:=mul_one _
    have hstrict:=hpow.trans_lt (hr.trans_le unit.2.1)
    have he:=E.rho_exact (.fin e) n hstrict
    rw [mem_grid.mp h,rho_zero] at he
    have hvpos:=(inv_pos.mpr npos).trans_le unit.2.1
    exact (mul_ne_zero hvpos.ne' (E.rho_pos (.fin e) ne).ne') he.symm
variable {p:Nat.Primes} (e:ℂ ≃+* Cp p)
end OAI.NumberTheory.RankCircuits.EC.Model
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
variable {G:Type*} [AddCommGroup G]
def Quadratic (f:G→ℝ):Prop :=
  ∀ x y,f (x+y)+f (x-y)=2*(f x+f y)
namespace Quadratic
variable {f:G→ℝ}
lemma zero (h:Quadratic f):f 0=0:=by
  have:=h 0 0
  simp only [add_zero,sub_zero] at this
  linarith
lemma dbl (h:Quadratic f) (x):f (x+x)=4*f x:=by
  have:=h x x;rw [sub_self,h.zero] at this;linarith
lemma neg (h:Quadratic f) (x):f (-x)=f x:=by
  have:=h 0 x;rw [zero_add,zero_sub,h.zero] at this;linarith
lemma nsmul (h:Quadratic f) (n:ℕ) (x):f (n•x)=n^2*f x:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [h.zero]
  | one=>simp
  | more n ih ih' =>
    have:=h ((n+1)•x) x
    rw [ih',show (n+1)•x - x=n•x by simp [add_smul],ih,←succ_nsmul] at this
    push_cast at *
    linarith
lemma zsmul (h:Quadratic f) (n:ℤ) (x):f (n•x)=n^2*f x:=by
  cases n with
  | ofNat=>simpa using h.nsmul _ x
  | negSucc=>simp [negSucc_zsmul,h.neg,h.nsmul];left;ring
lemma tors (h:Quadratic f) {x} (hx:IsOfFinAddOrder x):f x=0:=by
  have eq:=h.nsmul (addOrderOf x) x
  rw [addOrderOf_nsmul_eq_zero,h.zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hx.addOrderOf_pos.ne'))
lemma triple (h:Quadratic f) (x y z) :
    f (x+y+z)=f (x+y)+f (y+z)+f (x+z) - f x - f y - f z:=by
  have a:=h (x+y) z
  have b:=h (y+z) x
  have c:=h y (x-z)
  rw [show y+z+x=x+y+z by abel] at b
  rw [show y+(x-z)=x+y-z by abel,show y-(x-z)=y+z-x by abel] at c
  linarith [h x z]
def diff (h:Quadratic f) (x:G):G →+ ℝ where
  toFun y:=f (x+y) - f x - f y
  map_zero':=by simp [h.zero]
  map_add' y z:=by rw [← add_assoc,h.triple];ring
lemma diff_apply (h:Quadratic f) (x y):h.diff x y=f (x+y) - f x - f y:=rfl
lemma symm (h:Quadratic f) (x y):h.diff x y=h.diff y x:=by
  rw [diff_apply,diff_apply,add_comm];ring
lemma add_tors (h:Quadratic f) (x) {y} (hy:IsOfFinAddOrder y):f (x+y)=f x:=by
  have eq:h.diff x y=0:=by
    have e:addOrderOf y•h.diff x y=0:=by rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
    exact (smul_eq_zero.mp e).resolve_left hy.addOrderOf_pos.ne'
  rw [diff_apply,h.tors hy,sub_zero] at eq
  exact sub_eq_zero.mp eq
open Filter Topology
lemma exists_of_upper (fz:f 0=0)
    (upper:∀ x y,f (x+y)+f (x-y)≤2*(f x+f y))
    (safe:G→Prop) (stable:∀ x,safe x→safe (x+x))
    (sharp:∀ x,safe x→f (x+x)=4*f x)
    (B:ℝ) (lower:∀ x,4*f x - B≤f (x+x)) :
    ∃ q,Quadratic q∧(∀ x,f x - B≤q x∧q x≤f x) ∧
        ∀ x,safe x→q x=f x:=by
  have b:0≤B:=by have:=lower 0;rw [add_zero,fz] at this;linarith
  let s (x) (n:ℕ):=f ((2^n:ℕ)•x)/4^n
  have z (x):s x 0=f x:=by simp [s]
  have step (x) (n):s x (n+1)=s (x+x) n/4:=by
    simp [s,pow_succ,mul_smul,two_smul];ring
  have mono (x):Antitone (s x):=by
    apply antitone_nat_of_succ_le
    intro n
    induction n generalizing x with
    | zero =>
      rw [step,z,z]
      have:=upper x x;rw [sub_self,fz] at this;linarith
    | succ n ih =>
      rw [step x _,step x n]
      gcongr;exact ih _
  have low (x n):f x - B ≤ s x n:=by
    induction n generalizing x with
    | zero=>rw [z];linarith
    | succ n ih=>rw [step];linarith [lower x,ih (x+x)]
  let q x := ⨅ n,s x n
  have lim (x):Tendsto (s x) atTop (𝓝 (q x)) :=
    tendsto_atTop_ciInf (mono x) ⟨_,by rintro _ ⟨n,rfl⟩;exact low x n⟩
  refine ⟨q,?_,?_,?_⟩
  · have dbl (x):q x=q (x+x)/4:=by
      exact tendsto_nhds_unique_of_eventuallyEq ((lim x).comp (tendsto_add_atTop_nat 1))
        ((lim (x+x)).div_const 4) (.of_forall (step x))
    have upper' (x y):q (x+y)+q (x-y)≤2*(q x+q y):=by
      apply le_of_tendsto_of_tendsto' ((lim _).add (lim _)) (((lim x).add (lim y)).const_mul 2)
      intro n
      simp only [s,smul_add,smul_sub,←add_div,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (upper ..) (by positivity)
    intro x y
    have:=upper' (x+y) (x-y)
    rw [show x+y+(x-y)=x+x by abel,show x+y-(x-y)=y+y by abel] at this
    linarith [upper' x y,dbl x,dbl y]
  · intro x
    exact ⟨ge_of_tendsto' (lim x) (low x),le_of_tendsto' (lim x)
      (fun n↦(mono x (Nat.zero_le n)).trans (z x).le)⟩
  · intro x hx
    refine tendsto_nhds_unique_of_eventuallyEq (lim x) tendsto_const_nhds (.of_forall ?_)
    intro n
    change s x n=f x
    induction n generalizing x with
    | zero=>exact z x
    | succ n ih=>rw [step,ih _ (stable _ hx),sharp x hx];ring
end Quadratic
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
lemma World.v_eps (w:World) {l} (hl:pr l=0):w.v (eps l)=1 :=
  w.v_of_pow (by decide) (eps_sq hl)
namespace Model
variable (E:Model) (w:World)
lemma v_sigma_congr {z z'} (h:pr z=pr z'):w.v (E.T.sigma z)=w.v (E.T.sigma z'):=by
  have h':pr (z-z')=0:=by rw [map_sub,h,sub_self]
  nth_rw 1 [←sub_add_cancel z z']
  rw [E.T.sigma_period h',map_mul,mult,map_mul,w.v_eps h',w.v_phase,one_mul,one_mul]
def ExactAt:World→Pt→Prop
  | .inf _,_=>False
  | @World.fin p e,P=>E.Good p∨E.rho (.fin e) P<1
structure MetricAt (C:ℝ) (q d:Pt→ℝ):Prop where
  scale:1≤C
  quadratic:Quadratic q
  metric:∀ z,w.v (E.T.sigma z)=d (pr z)*Real.exp (q (pr z))
  lower:∀ P,E.rho w P≤C*d P
  upper:∀ P,d P≤C*E.rho w P
  x:∀ P,P≠0→d P^2*max 1 (w.v (E.T.x P))∈Set.Icc (1/C) C
  exact:∀ P,E.ExactAt w P→d P=E.rho w P
lemma MetricAt.mono {E:Model} {w} {C C'} {q d}
    (m:E.MetricAt w C q d) (h:C≤C') :
    E.MetricAt w C' q d:=by
  have dn (P:Pt):0≤d P:=by
    obtain ⟨z,rfl⟩:=pr_surjective P
    have v:=w.v.nonneg (E.T.sigma z)
    rw [m.metric z] at v
    by_contra! hn
    exact (not_lt_of_ge v) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
  refine { m with scale:=m.scale.trans h,lower := ?_,upper := ?_,x := ?_ }
  · intro P
    exact (m.lower P).trans (mul_le_mul_of_nonneg_right h (dn P))
  · intro P
    exact (m.upper P).trans (mul_le_mul_of_nonneg_right h (E.rho_nonneg w P))
  · intro P n
    obtain ⟨l,u⟩:=m.x P n
    exact ⟨(one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one m.scale) h).trans l,u.trans h⟩
end Model
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Geo
variable (E:Geo) (w:World)
lemma quad:Quadratic (E.logN w):=E.quadratic w
@[simp] lemma logN_zero:E.logN w 0=0:=(E.quad w).zero
@[simp] lemma logN_neg (P):E.logN w (-P)=E.logN w P:=(E.quad w).neg P
lemma logN_nsmul (n:ℕ) (P):E.logN w (n•P)=n^2*E.logN w P:=(E.quad w).nsmul ..
lemma logN_tors {P} (hp:IsOfFinAddOrder P):E.logN w P=0:=(E.quad w).tors hp
lemma logN_add_tors (P) {Q} (hq:IsOfFinAddOrder Q):E.logN w (P+Q)=E.logN w P :=
  (E.quad w).add_tors P hq
lemma delta_nonneg (P):0≤E.delta w P:=by
  obtain ⟨z,rfl⟩:=pr_surjective P
  have h:=w.v.nonneg (E.T.sigma z)
  rw [E.metric w z] at h
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
@[simp] lemma delta_eq_zero (P):E.delta w P=0↔P=0:=by
  obtain ⟨z,rfl⟩:=pr_surjective P
  have h:w.v (E.T.sigma z)=0↔pr z=0 :=
    w.v.eq_zero.trans (E.T.sigma_eq_zero z)
  rw [E.metric w z,mul_eq_zero] at h
  simpa only [Real.exp_ne_zero,or_false] using h
lemma delta_pos {P} (hp:P≠0):0<E.delta w P :=
  lt_of_le_of_ne (E.delta_nonneg ..) (Ne.symm ((E.delta_eq_zero ..).not.mpr hp))
@[simp] lemma delta_zero:E.delta w 0=0:=(E.delta_eq_zero ..).mpr rfl
@[simp] lemma delta_neg (P):E.delta w (-P)=E.delta w P:=by
  obtain ⟨z,rfl⟩:=pr_surjective P
  have a:=E.metric w (-z)
  rw [map_neg,logN_neg,Theta.sigma_neg,w.v.map_neg,E.metric w z] at a
  exact (mul_right_cancel₀ (Real.exp_ne_zero _) a).symm
def StandardAt:World→Prop
  | .inf _=>False
  | @World.fin p _=>E.Good p
open Classical in
def slack:ℝ :=
  if E.StandardAt w then 1 else max 2 (E.Cgeo:ℝ)
open Classical in
lemma slack_fin {p:Nat.Primes} (e:ℂ ≃+* Cp p) :
    E.slack (.fin e)=if E.Good p then 1 else max 2 (E.Cgeo:ℝ):=rfl
lemma slack_good {p:Nat.Primes} (e:ℂ ≃+* Cp p) (h:E.Good p) :
    E.slack (.fin e)=1:=ite_eq_left h
@[simp] lemma slack_inf (g):E.slack (.inf g)=max 2 (E.Cgeo:ℝ) :=
  ite_eq_right (fun h↦h)
lemma slack_basic :
    1≤E.slack w∧w.loss 2≤E.slack w:=by
  cases w with
  | inf g =>
    rw [slack_inf,World.loss_inf]
    exact ⟨(by norm_num:(1:ℝ)≤2).trans (le_max_left _ _),le_max_left _ _⟩
  | fin e =>
    rw [World.loss_fin,slack_fin]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · have h:(1:ℝ) ≤ max 2 (E.Cgeo:ℝ) :=
        (by norm_num:(1:ℝ)≤2).trans (le_max_left _ _)
      exact ⟨h,h⟩
lemma one_le_slack:1≤E.slack w:=(E.slack_basic w).1
lemma slack_max:E.slack w ≤ max 2 (E.Cgeo:ℝ):=by
  unfold slack
  split
  · exact (by norm_num:(1:ℝ)≤2).trans (le_max_left _ _)
  · exact le_rfl
lemma Cgeo_ge:(1:ℝ)≤E.Cgeo:=by exact_mod_cast E.Cgeo_pos
lemma delta_x {P} (hp:P≠0) :
    let z:=E.delta w P^2*max 1 (w.v (E.T.x P))
    z≤E.slack w∧1≤E.slack w*z:=by
  dsimp only
  by_cases h:E.StandardAt w
  · cases w with
    | inf=>exact h.elim
    | fin e =>
      rw [World.v_fin,E.x_exact e P hp (.inl h),E.slack_good e h]
      norm_num
  · obtain ⟨l,r⟩:=E.x_metric w P hp
    rw [slack,ite_eq_right h]
    have c0:(0:ℝ)<E.Cgeo:=zero_lt_one.trans_le E.Cgeo_ge
    have z0:0≤E.delta w P^2*max 1 (w.v (E.T.x P)) :=
      mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have h1:1≤(E.Cgeo:ℝ)*(E.delta w P^2*max 1 (w.v (E.T.x P))):=by
      simpa only [mul_comm] using (div_le_iff₀ c0).mp l
    exact ⟨r.trans (le_max_right _ _),h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) z0)⟩
private lemma metric_compare_squares {d r s X:ℝ}
    (hd:0≤d) (hr:0≤r) (hs:1 ≤ s) (hX:0<X)
    (hu:d^2*X ≤ s) (hl:1 ≤ s*(d^2*X)) (he:r^2*X=1) :
    d ≤ s*r∧r ≤ s*d:=by
  have s0:0 ≤ s:=zero_le_one.trans hs
  have s2:s ≤ s^2:=by
    nlinarith only [mul_nonneg s0 (sub_nonneg.mpr hs)]
  have h1:d^2*X≤(s*r)^2*X:=calc
    _ ≤ s:=hu
    _ ≤ s^2:=s2
    _=_:=by rw [mul_pow,mul_assoc,he,mul_one]
  have h2:r^2*X≤(s*d)^2*X:=calc
    _=1:=he
    _ ≤ s*(d^2*X):=hl
    _ ≤ s^2*(d^2*X) :=
      mul_le_mul_of_nonneg_right s2 (mul_nonneg (sq_nonneg _) hX.le)
    _=_:=by ring
  exact ⟨le_of_pow_le_pow_left₀ (by decide:2≠0) (mul_nonneg s0 hr)
      (le_of_mul_le_mul_right h1 hX),
    le_of_pow_le_pow_left₀ (by decide:2≠0) (mul_nonneg s0 hd)
      (le_of_mul_le_mul_right h2 hX)⟩
lemma delta_compare (P) :
    E.delta w P≤E.slack w*E.rho w P ∧
    E.rho w P≤E.slack w*E.delta w P:=by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  cases w with
  | fin e =>
    exact metric_compare_squares (E.delta_nonneg (.fin e) P) (E.rho_nonneg (.fin e) P)
      (E.one_le_slack (.fin e)) (zero_lt_one.trans_le (le_max_left _ _))
      (E.delta_x (.fin e) hp).1 (E.delta_x (.fin e) hp).2 (E.rho_x (.fin e) hp)
  | inf g =>
    rw [Model.rho_inf,slack_inf]
    exact ⟨(E.arch_upper g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      (E.arch_lower g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (E.delta_nonneg (.inf g) P))⟩
lemma delta_le (P):E.delta w P≤E.slack w:=by
  exact (E.delta_compare w P).1.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (E.rho_le_one w P) (zero_le_one.trans (E.one_le_slack w)))
lemma delta_good {p:Nat.Primes} (e:ℂ ≃+* Cp p) (h:E.Good p) (P) :
    E.delta (.fin e) P=E.rho (.fin e) P:=by
  have a:=E.delta_compare (.fin e) P
  simp only [E.slack_good e h,one_mul] at a
  exact le_antisymm a.1 a.2
lemma delta_small [Mist.Ultra w.v] {P} (h:E.rho w P<1) :
    E.delta w P=E.rho w P:=by
  cases w with
  | inf g=>exact (World.not_ultra g inferInstance).elim
  | fin e =>
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have x:=E.rho_x (.fin e) hp
    have lt:1<(World.fin e).v (E.T.x P):=by
      by_contra! hh
      rw [max_eq_left hh,mul_one] at x
      have rr:=E.rho_nonneg (.fin e) P
      nlinarith only [x,h,mul_nonneg rr (sub_nonneg.mpr h.le)]
    have y:=E.x_exact e P hp (.inr (by simpa only [World.v_fin] using lt))
    rw [←World.v_fin] at y
    have mpos:0 < max 1 ((World.fin e).v (E.T.x P)) :=
      zero_lt_one.trans_le (le_max_left _ _)
    have sq:=mul_right_cancel₀ mpos.ne' (y.trans x.symm)
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide:2≠0) (E.rho_nonneg (.fin e) P) sq.le)
      (le_of_pow_le_pow_left₀ (by decide:2≠0) (E.delta_nonneg (.fin e) P) sq.symm.le)
end OAI.NumberTheory.RankCircuits.EC.Geo
namespace OAI.NumberTheory.RankCircuits.EC.Geo
variable (E:Geo) (w:World)
lemma chordal {P Q} (hp:P≠0) (hq:Q≠0) :
    E.delta w P^2*E.delta w Q^2*w.v (E.T.x P - E.T.x Q) =
    E.delta w (P+Q)*E.delta w (P-Q):=by
  obtain ⟨z,rfl⟩:=pr_surjective P
  obtain ⟨u,rfl⟩:=pr_surjective Q
  have e:=congrArg w.v (E.T.add_sigma' hp hq)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,metric,metric,metric,metric,map_add,map_sub,
    ←neg_sub (E.T.x (pr z)),w.v.map_neg] at e
  have he:Real.exp (E.logN w (pr z+pr u))*Real.exp (E.logN w (pr z-pr u)) =
      Real.exp (E.logN w (pr z))^2*Real.exp (E.logN w (pr u))^2:=by
    rw [←Real.exp_add,E.quadratic w (pr z) (pr u),two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.logN w (pr z))^2 *
      Real.exp (E.logN w (pr u))^2≠0 by positivity)
  calc
    _=(E.delta w (pr z)*Real.exp (E.logN w (pr z)))^2 *
        (E.delta w (pr u)*Real.exp (E.logN w (pr u)))^2 *
        w.v (E.T.x (pr z) - E.T.x (pr u)):=by ring
    _=(E.delta w (pr z+pr u)*Real.exp (E.logN w (pr z+pr u))) *
        (E.delta w (pr z-pr u)*Real.exp (E.logN w (pr z-pr u))):=e.symm
    _=E.delta w (pr z+pr u)*E.delta w (pr z-pr u) *
        (Real.exp (E.logN w (pr z+pr u))*Real.exp (E.logN w (pr z-pr u))):=by ring
    _=_:=by rw [he]
lemma v_psi (z u):w.v (E.T.psi z u) =
    E.delta w (pr u+pr z)*Real.exp (E.logN w (pr u+pr z)):=by
  rw [Theta.psi,map_mul,World.v_phase,mul_one,metric,map_add]
lemma v_coeff :
    w.v (E.a:ℂ)≤E.slack w∧w.v (E.b:ℂ)≤E.slack w:=by
  cases w with
  | fin e =>
    simp only [World.v_int_fin]
    exact ⟨(IsUltrametricDist.norm_intCast_le_one _ E.a).trans (E.one_le_slack (.fin e)),
      (IsUltrametricDist.norm_intCast_le_one _ E.b).trans (E.one_le_slack (.fin e))⟩
  | inf g =>
    rw [slack_inf,World.inf_int,World.inf_int]
    have h : |(E.a:ℝ)|+|(E.b:ℝ)| ≤ E.Cgeo:=by
      simpa using Nat.cast_le (α:=ℝ) |>.mpr E.coeff
    exact ⟨(show |(E.a:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.b:ℝ)]).trans
      (le_max_right _ _),
      (show |(E.b:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.a:ℝ)]).trans
      (le_max_right _ _)⟩
private lemma v_add_three (x y z:ℂ) :
    w.v (x+y+z)≤E.slack w^2*max (max (w.v x) (w.v y)) (w.v z):=by
  let s:=E.slack w
  let M:=max (max (w.v x) (w.v y)) (w.v z)
  have hs:1 ≤ s:=E.one_le_slack w
  have hs0:0 ≤ s:=zero_le_one.trans hs
  have m0:0≤M :=
    (w.v.nonneg x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hl:w.loss 2 ≤ s:=(E.slack_basic w).2
  have hab:w.v (x+y) ≤ s*M :=
    (w.v_add x y).trans (mul_le_mul hl (le_max_left _ _)
      ((w.v.nonneg x).trans (le_max_left _ _)) hs0)
  have hc:w.v z ≤ s*M :=
    (show w.v z≤M from le_max_right _ _).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) m0])
  calc
    _≤w.loss 2*max (w.v (x+y)) (w.v z):=w.v_add (x+y) z
    _ ≤ s*(s*M):=mul_le_mul hl (max_le hab hc)
      ((w.v.nonneg (x+y)).trans (le_max_left _ _)) hs0
    _=_:=by dsimp [s,M];ring
lemma delta_xy (P) :
    E.delta w P^2*w.v (E.T.x P)≤E.slack w ∧
    E.delta w P^3*w.v (E.T.y P)≤E.slack w^5:=by
  rcases eq_or_ne P 0 with rfl|hp
  · simp only [E.delta_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_mul]
    exact ⟨zero_le_one.trans (E.one_le_slack w),pow_nonneg (zero_le_one.trans (E.one_le_slack w)) _⟩
  let d:=E.delta w P
  let s:=E.slack w
  let x:=w.v (E.T.x P)
  let y:=w.v (E.T.y P)
  let a:=w.v (E.a:ℂ)
  let b:=w.v (E.b:ℂ)
  have hd0:0≤d:=E.delta_nonneg w P
  have hdpos:0<d:=E.delta_pos w hp
  have hs:1 ≤ s:=E.one_le_slack w
  have hs0:0 ≤ s:=zero_le_one.trans hs
  have hx0:0≤x:=w.v.nonneg _
  have hy0:0≤y:=w.v.nonneg _
  have ha0:0≤a:=w.v.nonneg _
  have hd:d ≤ s:=E.delta_le w P
  have hdx:d^2*x ≤ s :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 x) (sq_nonneg d)).trans (E.delta_x w hp).1
  have hva:a ≤ s:=(E.v_coeff w).1
  have hvb:b ≤ s:=(E.v_coeff w).2
  let M:=max (max (x^3) (a*x)) b
  have he:y^2=w.v (E.T.x P^3+(E.a:ℂ)*E.T.x P+(E.b:ℂ)):=by
    change w.v (E.T.y P)^2=_
    rw [←map_pow]
    exact congrArg w.v (show _=_ from E.on hp)
  have hy:y^2 ≤ s^2*M:=he.le.trans (by
    have h3:=v_add_three E w (E.T.x P^3) ((E.a:ℂ)*E.T.x P) (E.b:ℂ)
    rw [map_pow,map_mul] at h3
    exact h3)
  have hM:d^6*M ≤ s^7:=by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hdpos 6)).mp
    refine max_le (max_le ?_ ?_) ?_
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        x^3*d^6=(d^2*x)^3:=by ring
        _ ≤ s^3:=pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx0) hdx _
        _ ≤ s^7:=pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      have h1:d^4*a ≤ s^4*s :=
        mul_le_mul (pow_le_pow_left₀ hd0 hd _) hva ha0 (pow_nonneg hs0 _)
      calc
        (a*x)*d^6=(d^4*a)*(d^2*x):=by ring
        _≤(s^4*s)*s:=mul_le_mul h1 hdx
          (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (pow_nonneg hs0 _) hs0)
        _=s^6:=by ring
        _ ≤ s^7:=pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        b*d^6 ≤ s*s^6 :=
          mul_le_mul hvb (pow_le_pow_left₀ hd0 hd _) (pow_nonneg hd0 _) hs0
        _=s^7:=by ring
  have hsq:(d^3*y)^2≤(s^5)^2:=calc
    _=d^6*y^2:=by ring
    _≤d^6*(s^2*M):=mul_le_mul_of_nonneg_left hy (pow_nonneg hd0 _)
    _=s^2*(d^6*M):=by ring
    _ ≤ s^2*s^7:=mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _=s^9:=by ring
    _ ≤ s^10:=pow_le_pow_right₀ hs (by decide)
    _=_:=by ring
  exact ⟨hdx,le_of_pow_le_pow_left₀ (by decide:2≠0) (pow_nonneg hs0 5) hsq⟩
lemma X_bounds (z) :
    let H:=Real.exp (2*E.logN w (pr z))
    let F:=max (w.v (E.T.sigma z)^2) (w.v (E.T.X z))
    H≤E.slack w*F∧F≤E.slack w*H:=by
  dsimp only
  rw [metric]
  rcases eq_or_ne (pr z) 0 with h|h
  · simp [E.T.X_period h,h,E.one_le_slack w]
  rw [E.T.X_of_ne h,map_mul,map_pow,metric]
  let d:=E.delta w (pr z)
  let x:=w.v (E.T.x (pr z))
  let q:=E.logN w (pr z)
  let H:=Real.exp (2*q)
  have he:max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) =
      (d^2*max 1 x)*H:=by
    dsimp only [H]
    rcases le_total x 1 with hx|hx
    · have hh:(d*Real.exp q)^2*x≤(d*Real.exp q)^2:=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d*Real.exp q))
      rw [max_eq_left hh,max_eq_left hx,two_mul,Real.exp_add]
      ring
    · have hh:(d*Real.exp q)^2≤(d*Real.exp q)^2*x:=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d*Real.exp q))
      rw [max_eq_right hh,max_eq_right hx,two_mul,Real.exp_add]
      ring
  change H≤E.slack w*max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) ∧
    max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x)≤E.slack w*H
  rw [he]
  have hH:0≤H:=(Real.exp_pos _).le
  have hx:=E.delta_x w h
  exact ⟨by
    calc
      H=1*H:=by ring
      _≤(E.slack w*(d^2*max 1 x))*H:=mul_le_mul_of_nonneg_right hx.2 hH
      _=_:=by ring,
    mul_le_mul_of_nonneg_right hx.1 hH⟩
lemma Y_bound (z):w.v (E.T.Y z)≤E.slack w^5*Real.exp (3*E.logN w (pr z)):=by
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.Y_period h,w.v.map_neg,w.v_eps h,h,logN_zero,mul_zero,Real.exp_zero,mul_one]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (E.one_le_slack w) 5
  rw [E.T.Y_of_ne h,map_mul,map_pow,metric]
  have he:Real.exp (3*E.logN w (pr z))=Real.exp (E.logN w (pr z))^3:=by
    rw [show 3*E.logN w (pr z) =
      E.logN w (pr z)+E.logN w (pr z)+E.logN w (pr z) by ring,Real.exp_add,Real.exp_add]
    ring
  calc
    _=(E.delta w (pr z)^3*w.v (E.T.y (pr z)))*
        Real.exp (3*E.logN w (pr z)):=by rw [he];ring
    _≤_:=mul_le_mul_of_nonneg_right (E.delta_xy w (pr z)).2 (Real.exp_pos _).le
end OAI.NumberTheory.RankCircuits.EC.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory
def owe (σ a:ℝ) := ∫ x,max (σ*x+a) 0 ∂gaussianReal 0 1
def tail (σ a:ℝ):=Real.sqrt (∫ x,(max (σ*x+a) 0)^2 ∂gaussianReal 0 1)
variable (σ a τ b:ℝ)
lemma owe_nonneg:0≤owe σ a:=integral_nonneg fun _=>le_max_right ..
lemma tail_nonneg:0≤tail σ a:=Real.sqrt_nonneg _
lemma tail_sq:tail σ a^2 = ∫ x,(max (σ*x+a) 0)^2 ∂(gaussianReal 0 1) :=
  Real.sq_sqrt <| integral_nonneg fun _=>sq_nonneg _
lemma owe_zero:owe 0 a=max a 0:=by simp [owe]
lemma tail_zero:tail 0 a=max a 0:=by
  simp [tail,Real.sqrt_sq (le_max_right a 0)]
private lemma x_mem:MemLp (fun x=>x) 2 (gaussianReal 0 1):=by
  change MemLp id 2 (gaussianReal 0 1)
  simpa [id] using memLp_id_gaussianReal (μ:=0) (v:=1) 2
lemma hinge_mem:MemLp (fun x=>max (σ*x+a) 0) 2 (gaussianReal 0 1) :=
  ((x_mem.const_mul σ).add (memLp_const a)).sup (memLp_const 0)
private lemma hinge_add (x:ℝ) :
    max ((σ+τ)*x+(a+b)) 0 ≤ max (σ*x+a) 0+max (τ*x+b) 0:=by
  refine max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
  rw [add_mul,add_add_add_comm]
  exact add_le_add (le_max_left ..) (le_max_left ..)
private lemma cs :
    ∫ x,max (σ*x+a) 0*max (τ*x+b) 0 ∂(gaussianReal 0 1)≤tail σ a*tail τ b:=by
  have lp (s c:ℝ):MemLp (fun x=>max (s*x+c) 0) (ENNReal.ofReal 2) (gaussianReal 0 1):=by
    simpa using hinge_mem s c
  simpa [tail,Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _=>le_max_right ..)
      (Filter.Eventually.of_forall fun _=>le_max_right ..) (lp σ a) (lp τ b)
lemma owe_le_tail:owe σ a≤tail σ a:=by simpa [owe,tail_zero] using cs σ a 0 1
lemma hinge_integrable:Integrable (fun x=>max (σ*x+a) 0) (gaussianReal 0 1) :=
  (hinge_mem σ a).integrable (by norm_num)
lemma owe_add:owe (σ+τ) (a+b)≤owe σ a+owe τ b:=by
  unfold owe
  rw [← integral_add (hinge_integrable ..) (hinge_integrable ..)]
  exact integral_mono (hinge_integrable ..)
    ((hinge_integrable ..).add (hinge_integrable ..)) (hinge_add σ a τ b)
lemma tail_add:tail (σ+τ) (a+b)≤tail σ a+tail τ b:=by
  let z x:=max ((σ+τ)*x+(a+b)) 0
  rcases (tail_nonneg (σ+τ) (a+b)).eq_or_lt with e | p
  · rw [← e];exact add_nonneg (tail_nonneg ..) (tail_nonneg ..)
  apply le_of_mul_le_mul_left _ p
  rw [← sq,tail_sq,mul_add]
  apply le_trans _ (add_le_add (cs ..) (cs ..))
  have i (s c:ℝ):Integrable (fun x=>z x*max (s*x+c) 0) (gaussianReal 0 1) :=
    (hinge_mem ..).integrable_mul (hinge_mem ..)
  rw [← integral_add (i ..) (i ..)]
  refine integral_mono (hinge_mem ..).integrable_sq ((i ..).add (i ..)) ?_
  intro x
  dsimp [z]
  rw [sq, ← mul_add]
  gcongr
  exact hinge_add ..
lemma tail_le:tail σ a ≤ |σ| + |a| := by
  have e:tail σ 0 ≤ |σ| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [tail_sq,sq_abs]
    have m : ∫ x,x^2 ∂(gaussianReal 0 1)=1:=by
      have h:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
      rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at h
      simpa using h
    conv_rhs=>rw [← mul_one (σ^2), ← m, ← integral_const_mul]
    refine integral_mono (hinge_mem ..).integrable_sq (x_mem.integrable_sq.const_mul _) ?_
    intro x
    dsimp
    rw [add_zero, ← mul_pow]
    cases max_choice (σ*x) 0 <;> simp [*,sq_nonneg]
  apply le_trans _ (add_le_add e (max_le (le_abs_self _) (abs_nonneg _)))
  rw [← tail_zero]
  simpa using tail_add σ 0 0 a
lemma owe_le:owe σ a ≤ |σ| + |a| := (owe_le_tail ..).trans (tail_le ..)
lemma tail_lip : |tail σ a - tail τ b| ≤ |σ-τ| + |a-b| := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (by simpa using tail_add (σ-τ) (a-b) τ b)).trans (tail_le ..)
  · rw [abs_sub_comm σ,abs_sub_comm a]
    exact (sub_le_iff_le_add.mpr (by simpa using tail_add (τ-σ) (b-a) σ a)).trans (tail_le ..)
lemma tail_mono {a b:ℝ} (h:a≤b):tail σ a≤tail σ b:=by
  simpa [tail_zero,h] using tail_add 0 (a-b) σ b
lemma owe_lip : |owe σ a - owe τ b| ≤ |σ-τ| + |a-b| := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (by simpa using owe_add (σ-τ) (a-b) τ b)).trans (owe_le ..)
  · rw [abs_sub_comm σ,abs_sub_comm a]
    exact (sub_le_iff_le_add.mpr (by simpa using owe_add (τ-σ) (b-a) σ a)).trans (owe_le ..)
lemma owe_mono {a b:ℝ} (h:a≤b):owe σ a≤owe σ b:=by
  simpa [owe_zero,h] using owe_add 0 (a-b) σ b
private lemma scale {t:ℝ} (p:0≤t) (x:ℝ) :
    max (t*σ*x+t*a) 0=t*max (σ*x+a) 0:=by
  rw [mul_max_of_nonneg _ _ p,mul_zero,mul_add,mul_assoc]
lemma owe_scale {t:ℝ} (p:0≤t):owe (t*σ) (t*a)=t*owe σ a:=by
  simp_rw [owe,scale _ _ p]
  exact integral_const_mul _ _
lemma tail_scale {t:ℝ} (p:0≤t):tail (t*σ) (t*a)=t*tail σ a:=by
  apply (sq_eq_sq₀ (tail_nonneg ..) (mul_nonneg p (tail_nonneg ..))).mp
  rw [tail_sq,mul_pow,tail_sq]
  simp_rw [scale _ _ p,mul_pow]
  exact integral_const_mul _ _
lemma tail_exp:tail σ a≤Real.exp (a+σ^2):=by
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  rw [tail_sq]
  calc
    _ ≤ ∫ x,Real.exp (2*a)*Real.exp (2*σ*x) ∂(gaussianReal 0 1):=by
      apply integral_mono (hinge_mem ..).integrable_sq
        ((integrable_exp_mul_gaussianReal _).const_mul _)
      intro x
      dsimp
      rw [← Real.exp_add,show 2*a+2*σ*x=2*(σ*x+a) by ring,  two_mul (σ*x+a),Real.exp_add, ← sq]
      gcongr
      exact max_le (by linarith [Real.add_one_le_exp (σ*x+a)]) (Real.exp_nonneg _)
    _=Real.exp (a+σ^2)^2:=by
      rw [integral_const_mul]
      change Real.exp _*mgf id (gaussianReal 0 1) _=_
      rw [mgf_id_gaussianReal, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast;ring
end OAI.NumberTheory.RankCircuits.Normal
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth Scale Filter NSA.ShelfModel NSA.Lift
variable {g:Scale}
private lemma norm_rep {j:Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep j x a) :
    Rep j |x| (fun i => |a i|):=by
  simpa only [abs_eq_max_neg] using pmax h (pn h)
private lemma res_order {x y:Hy ℝ} (hx:g.Mod x) (hy:g.Mod y) (h:x≤y) :
    g.res x≤g.res y:=(res_le_iff hx hy).mpr (AlmostLE.of_le h)
def howe (σ a:Hy ℝ):Hy ℝ:=Lift.map₂ owe σ a
section
variable (σ a τ b:Hy ℝ)
lemma howe_bounds :
    0≤howe σ a∧howe σ a ≤ |σ| + |a| := by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  have e:=rep_map₂ owe u v
  exact ⟨(ple (pz j) e).mpr (Eventually.of_forall fun _=>owe_nonneg ..),
    (ple e (pa (norm_rep u) (norm_rep v))).mpr (Eventually.of_forall fun _=>owe_le ..)⟩
lemma howe_lip :
    |howe σ a - howe τ b| ≤ |σ-τ| + |a-b| := by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  obtain ⟨r,c,hc⟩:=(rep_std j ℝ).exists_rep τ
  obtain ⟨s,d,hd⟩:=(rep_std r.stage ℝ).exists_rep b
  have f:=(u.reidx r).reidx s
  have t:=(v.reidx r).reidx s
  have z:=hc.reidx s
  exact (ple (norm_rep (ps (rep_map₂ owe f t) (rep_map₂ owe z hd)))
    (pa (norm_rep (ps f z)) (norm_rep (ps t hd)))).mpr
    (Eventually.of_forall fun _=>owe_lip ..)
lemma howe_scale {t:Hy ℝ} (p:0≤t) :
    howe (t*σ) (t*a)=t*howe σ a:=by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  obtain ⟨r,c,hc⟩:=(rep_std j ℝ).exists_rep t
  have f:=u.reidx r
  have w:=v.reidx r
  exact ((rep_map₂ owe (pm hc f) (pm hc w)).eq_iff (pm hc (rep_map₂ owe f w))).mpr
    (((ple (pz _) hc).mp p).mono fun _ hi=>owe_scale _ _ hi)
lemma howe_zero:howe 0 a=max a 0:=by
  obtain ⟨j,x,u⟩:=exists_rep_hy a
  exact ((rep_map₂ owe (pz j) u).eq_iff (pmax u (pz j))).mpr (Eventually.of_forall fun _=>owe_zero _)
end
def rowe (σ a:g.R):g.R:=g.res (howe σ.val a.val)
section
variable (σ a τ b:g.R)
private lemma howe_mod {x y:Hy ℝ} (s:g.Mod x) (m:g.Mod y) :
    g.Mod (howe x y) :=
  Mod.of_between (s.abs.add m.abs) (howe_bounds x y).1 (howe_bounds x y).2
lemma val_rowe :
    g.Tiny ((rowe σ a).val - howe σ.val a.val) :=
  (res_approx (howe_mod σ.mod a.mod)).symm
lemma res_owe {σ a:Hy ℝ} (s:g.Mod σ) (m:g.Mod a) :
    g.res (howe σ a)=rowe (g.res σ) (g.res a):=by
  apply (res_eq_iff (howe_mod s m) (howe_mod (g.res σ).mod (g.res a).mod)).mpr
  have h:g.Tiny (σ - (g.res σ).val):=res_approx s
  have k:g.Tiny (a - (g.res a).val):=res_approx m
  apply Grow.trans_much _ (h.abs.add k.abs)
  exact Grow.of_abs_le ((howe_lip ..).trans (le_abs_self _))
lemma legal_rowe:Legal (rowe (g:=g)) :=
  legal_binary howe (legal_map₂ owe) fun _ _ s m=>⟨howe_mod s m,res_owe s m⟩
lemma rowe_nonneg:0≤rowe σ a:=by
  unfold rowe
  have h:=res_order g.mod_zero (howe_mod σ.mod a.mod) (howe_bounds ..).1
  rwa [res_zero] at h
lemma rowe_le:rowe σ a ≤ |σ| + |a| := by
  have h:=res_order (howe_mod σ.mod a.mod) (σ.mod.abs.add a.mod.abs) (howe_bounds ..).2
  rwa [res_add σ.mod.abs a.mod.abs,res_abs σ.mod,res_abs a.mod,res_val,res_val] at h
lemma rowe_lip : |rowe σ a - rowe τ b| ≤ |σ-τ| + |a-b| := by
  have e:=howe_mod σ.mod a.mod
  have f:=howe_mod τ.mod b.mod
  have j:=σ.mod.sub τ.mod
  have k:=a.mod.sub b.mod
  have h:=res_order (e.sub f).abs (j.abs.add k.abs) (howe_lip ..)
  rwa [res_abs (e.sub f),res_sub e f,res_add j.abs k.abs,res_abs j,res_abs k,
    res_sub σ.mod τ.mod,res_sub a.mod b.mod,res_val,res_val,res_val,res_val] at h
lemma rowe_scale {t:g.R} (p:0≤t) :
    rowe (t*σ) (t*a)=t*rowe σ a:=by
  unfold rowe
  rw [Scale.R.val_mul,Scale.R.val_mul,howe_scale _ _ (t:=t.val) p,
    res_mul t.mod (howe_mod σ.mod a.mod),res_val]
lemma rowe_zero:rowe 0 a=max a 0:=by
  unfold rowe
  rw [Scale.R.val_zero,howe_zero,res_max a.mod g.mod_zero,res_val,res_zero]
end
def htail (σ a:Hy ℝ):Hy ℝ:=Lift.map₂ tail σ a
section
variable (σ a τ b:Hy ℝ)
lemma htail_bounds :
    0≤htail σ a∧htail σ a ≤ |σ| + |a| := by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  have e:=rep_map₂ tail u v
  exact ⟨(ple (pz j) e).mpr (Eventually.of_forall fun _=>tail_nonneg ..),
    (ple e (pa (norm_rep u) (norm_rep v))).mpr (Eventually.of_forall fun _=>tail_le ..)⟩
lemma htail_lip :
    |htail σ a - htail τ b| ≤ |σ-τ| + |a-b| := by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  obtain ⟨r,c,hc⟩:=(rep_std j ℝ).exists_rep τ
  obtain ⟨s,d,hd⟩:=(rep_std r.stage ℝ).exists_rep b
  have f:=(u.reidx r).reidx s
  have t:=(v.reidx r).reidx s
  have z:=hc.reidx s
  exact (ple (norm_rep (ps (rep_map₂ tail f t) (rep_map₂ tail z hd)))
    (pa (norm_rep (ps f z)) (norm_rep (ps t hd)))).mpr
    (Eventually.of_forall fun _=>tail_lip ..)
lemma htail_scale {t:Hy ℝ} (p:0≤t) :
    htail (t*σ) (t*a)=t*htail σ a:=by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  obtain ⟨r,c,hc⟩:=(rep_std j ℝ).exists_rep t
  have f:=u.reidx r
  have w:=v.reidx r
  exact ((rep_map₂ tail (pm hc f) (pm hc w)).eq_iff (pm hc (rep_map₂ tail f w))).mpr
    (((ple (pz _) hc).mp p).mono fun _ hi=>tail_scale _ _ hi)
lemma htail_zero:htail 0 a=max a 0:=by
  obtain ⟨j,x,u⟩:=exists_rep_hy a
  exact ((rep_map₂ tail (pz j) u).eq_iff (pmax u (pz j))).mpr (Eventually.of_forall fun _=>tail_zero _)
end
def rtail (σ a:g.R):g.R:=g.res (htail σ.val a.val)
section
variable (σ a τ b:g.R)
private lemma htail_mod {x y:Hy ℝ} (s:g.Mod x) (m:g.Mod y) :
    g.Mod (htail x y) :=
  Mod.of_between (s.abs.add m.abs) (htail_bounds x y).1 (htail_bounds x y).2
lemma val_rtail :
    g.Tiny ((rtail σ a).val - htail σ.val a.val) :=
  (res_approx (htail_mod σ.mod a.mod)).symm
lemma res_tail {σ a:Hy ℝ} (s:g.Mod σ) (m:g.Mod a) :
    g.res (htail σ a)=rtail (g.res σ) (g.res a):=by
  apply (res_eq_iff (htail_mod s m) (htail_mod (g.res σ).mod (g.res a).mod)).mpr
  have h:g.Tiny (σ - (g.res σ).val):=res_approx s
  have k:g.Tiny (a - (g.res a).val):=res_approx m
  apply Grow.trans_much _ (h.abs.add k.abs)
  exact Grow.of_abs_le ((htail_lip ..).trans (le_abs_self _))
lemma legal_rtail:Legal (rtail (g:=g)) :=
  legal_binary htail (legal_map₂ tail) fun _ _ s m=>⟨htail_mod s m,res_tail s m⟩
lemma rtail_nonneg:0≤rtail σ a:=by
  unfold rtail
  have h:=res_order g.mod_zero (htail_mod σ.mod a.mod) (htail_bounds ..).1
  rwa [res_zero] at h
lemma rtail_le:rtail σ a ≤ |σ| + |a| := by
  have h:=res_order (htail_mod σ.mod a.mod) (σ.mod.abs.add a.mod.abs) (htail_bounds ..).2
  rwa [res_add σ.mod.abs a.mod.abs,res_abs σ.mod,res_abs a.mod,res_val,res_val] at h
lemma rtail_lip : |rtail σ a - rtail τ b| ≤ |σ-τ| + |a-b| := by
  have e:=htail_mod σ.mod a.mod
  have f:=htail_mod τ.mod b.mod
  have j:=σ.mod.sub τ.mod
  have k:=a.mod.sub b.mod
  have h:=res_order (e.sub f).abs (j.abs.add k.abs) (htail_lip ..)
  rwa [res_abs (e.sub f),res_sub e f,res_add j.abs k.abs,res_abs j,res_abs k,
    res_sub σ.mod τ.mod,res_sub a.mod b.mod,res_val,res_val,res_val,res_val] at h
lemma rtail_scale {t:g.R} (p:0≤t) :
    rtail (t*σ) (t*a)=t*rtail σ a:=by
  unfold rtail
  rw [Scale.R.val_mul,Scale.R.val_mul,htail_scale _ _ (t:=t.val) p,
    res_mul t.mod (htail_mod σ.mod a.mod),res_val]
lemma rtail_zero:rtail 0 a=max a 0:=by
  unfold rtail
  rw [Scale.R.val_zero,htail_zero,res_max a.mod g.mod_zero,res_val,res_zero]
end
lemma howe_le_tail (σ a:Hy ℝ):howe σ a≤htail σ a:=by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  exact (ple (rep_map₂ owe u v) (rep_map₂ tail u v)).mpr (Eventually.of_forall fun _=>owe_le_tail ..)
lemma rowe_le_tail (σ a:g.R):rowe σ a≤rtail σ a :=
  res_order (howe_mod σ.mod a.mod) (htail_mod σ.mod a.mod) (howe_le_tail ..)
lemma htail_exp (σ a:Hy ℝ):htail σ a≤hexp (a+σ^2):=by
  obtain ⟨j,x,y,u,v⟩:=pair_rep_hy σ a
  exact (ple (rep_map₂ tail u v) (rep_map Real.exp (pa v (pnp 2 u)))).mpr
    (Eventually.of_forall fun _=>tail_exp ..)
private lemma hg_le {x y:Hy ℝ} (a:0≤x) (h:x≤y):Grow 2 x y :=
  Grow.of_abs_le (by rw [abs_of_nonneg a,abs_of_nonneg (a.trans h)];exact h)
private lemma exp_bound (x:Hy ℝ):0<hexp x∧hexp x*(-x+1)≤1:=by
  obtain ⟨j,a,u⟩:=exists_rep_hy x
  have v:=rep_map Real.exp u
  refine ⟨(plt (pz j) v).mpr (Eventually.of_forall fun _=>Real.exp_pos _), ?_⟩
  apply (ple (pm v (pa (pn u) (po j))) (po j)).mpr
  apply Eventually.of_forall
  intro i
  calc
    _≤Real.exp (a i)*Real.exp (-a i) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
    _=1:=by rw [← Real.exp_add];simp
lemma htail_ui {b σ a:Hy ℝ} (p:0<b) (q:Grow 2 σ b) (pa:0≤a) (qa:Much 2 b a) :
    Much 2 (htail σ (-a)) b:=by
  have s:=htail_scale (σ/b) (-a/b) p.le
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at s
  let x := -a/b+(σ/b)^2
  have r:Grow 2 (σ/b) 1:=by
    have h:=q.mul (Grow.refl b⁻¹)
    rwa [mul_inv_cancel₀ p.ne',← div_eq_mul_inv] at h
  have a0:=div_nonneg pa p.le
  have rr:=r.pow 2
  rw [one_pow] at rr
  intro h
  rw [s] at h
  have m:=(Grow.refl b⁻¹).mul h
  rw [inv_mul_cancel₀ p.ne',inv_mul_cancel_left₀ p.ne'] at m
  have z:Grow 2 1 (hexp x) :=
    m.trans (hg_le (htail_bounds ..).1 (htail_exp ..))
  have t:Grow 2 (a/b) 1:=by
    by_cases hx:0 ≤ -x+1
    · have k:=z.mul (Grow.refl (-x+1))
      rw [one_mul] at k
      have l:=k.trans (hg_le (mul_nonneg (exp_bound x).1.le hx) (exp_bound x).2)
      refine (hg_le a0 ?_).trans (l.add rr)
      unfold x;rw [neg_div];linarith
    · refine (hg_le a0 ?_).trans rr
      unfold x at hx;rw [neg_div] at hx;linarith
  have u:=t.mul (Grow.refl b)
  rw [div_mul_cancel₀ _ p.ne',one_mul] at u
  exact qa u
lemma rtail_ui {b:Hy ℝ} {σ a:g.R}
    (p:0<b) (q:Grow 2 σ.val b) (pa:0≤a) (qa:Much 2 b a.val) :
    Much 2 (rtail σ (-a)).val b:=by
  have h:Much 2 (htail σ.val (-a).val) b:=htail_ui p q pa qa
  have e:0≤(rtail σ (-a)).val:=rtail_nonneg ..
  rcases e.eq_or_lt with j | j
  · rw [← j]
    exact Grow.trans_much (Grow.zero _) h
  have t:=val_rtail σ (-a)
  have w:g.Mod ((rtail σ (-a)).val)⁻¹:=((rtail σ (-a))⁻¹).mod
  have d:=t.mul_mod w
  have b2:g.Mod 2:=Grow.weaken (grow_std (2:ℝ))
  have m:=Much.abs_lt (d.mul_mod b2)
  apply Grow.trans_much _ h
  refine ⟨1,?_⟩
  rw [pow_one,abs_of_pos j,abs_of_nonneg (htail_bounds ..).1,abs_of_pos zero_lt_two,max_self]
  have u:=(le_abs_self _).trans_lt m
  rw [abs_one,mul_comm _ (2:Hy ℝ),← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ j] at u
  linarith
end OAI.NumberTheory.RankCircuits.Normal
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v
open Filter ShelfModel Transfer Transfer.Prog HMeasure
variable {g:Scale} {I:Obj.{u}} [HFinite I] [Nonempty I]
abbrev ravg (f:I → g.R):g.R:=rexpect (HDist.unif I) f
private lemma plot_avg_unif {W:Probe} {A:W→Obj.{u}}
    [∀ i,HFinite (A i)] [∀ i,Nonempty (A i)] (ha:Plot A) :
    Plot (fun i=>HDist.unif (A i)) :=
  plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty W) ha) (Scale.plot_univ ha)))
lemma legal_ravg :
    Legal (fun (I:Obj.{u}) [Testable I] => @ravg g I):=by
  refine legal_fun fun W A h =>
    plot_fun fun T r t _=>plot_fun fun Q q d _ =>
    plot_fun fun Z z n _=>plot_fun fun L l f hf => ?_
  let K:=fun i=>A (r (q (z (l i))))
  have hK:Plot K:=(((h.reindex r).reindex q).reindex z).reindex l
  have:∀ i,Testable (K i):=fun i=>t (q (z (l i)))
  have:∀ i,HFinite (K i):=fun i=>d (z (l i))
  have:∀ i,Nonempty (K i):=fun i=>n (l i)
  have:∀ i,SlimSupport (HDist.measure (HDist.unif (K i))):=fun _=>inferInstance
  exact plot_reval hK (plot_measure hK (plot_avg_unif hK)) hf
variable [Testable I] {f h:I → g.R}
@[simp] theorem ravg_const (a:g.R):ravg (fun _:I=>a)=a :=
  rexpect_const ..
lemma ravg_add (lf:Legal f) (lh:Legal h) :
    ravg (fun i=>f i+h i)=ravg f+ravg h :=
  reval_add _ lf lh
lemma ravg_sub (lf:Legal f) (lh:Legal h) :
    ravg (fun i=>f i - h i)=ravg f - ravg h :=
  reval_sub _ lf lh
lemma ravg_mul (a:g.R) (lf:Legal f) :
    ravg (fun i=>a*f i)=a*ravg f :=
  reval_mul _ _ lf
lemma ravg_mono (lf:Legal f) (lh:Legal h) (p:∀ i,f i≤h i) :
    ravg f≤ravg h :=
  reval_mono _ lf lh p
lemma ravg_lt [g.Small I] (lf:Legal f) (lh:Legal h) (p:∀ i,f i≤h i)
    (e:∃ i,f i<h i) :
    ravg f<ravg h:=by
  rw [ravg,ravg,rexpect_unif lf,rexpect_unif lh]
  exact div_lt_div_of_pos_right (Scale.sum_lt lf lh p e) (g.small_card_pos I)
variable {J:Obj.{v}} [HFinite J] [Nonempty J] [Testable J]
private lemma sameProb {ι:Type*} {p q:FProb ι} (h:∀ f,p.eval f=q.eval f):p=q:=by
  cases p;cases q;congr;exact FMeasure.ext (funext h)
private def avgProb (A:Type u) [Finite A] [Nonempty A]:FProb A :=
  letI:=Fintype.ofFinite A
  FProb.uniform Finset.univ Finset.univ_nonempty
private lemma unif_rep {j:Stage} {A:Sample→Type u}
    (hi:Rep j I A) (fi:∀ i,Finite (A i)) (ne:∀ i,Nonempty (A i)) :
    Rep j (HDist.unif I) (fun i => @avgProb (A i) (fi i) (ne i)):=by
  have e:=HFinset.rep_allS hi (inferInstance:HFinite I).out fi
  exact HDist.rep_uniform hi e ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
    (fun i=>by
      letI:=fi i
      letI:=ne i
      letI:=Fintype.ofFinite (A i)
      exact Finset.univ_nonempty)
private lemma avg_finite {j:Stage} {A:Sample→Type u} {B:Sample→Type v}
    (hi:Rep j I A) (hj:Rep j J B) :
    ∀ᶠ i in base j,(Finite (A i)∧Nonempty (A i))∧(Finite (B i)∧Nonempty (B i)) :=
  (((rep_finite hi).mp (inferInstance:HFinite I).out).and
    ((tr_nonempty I _ hi).mp inferInstance)).and
    (((rep_finite hj).mp (inferInstance:HFinite J).out).and
      ((tr_nonempty J _ hj).mp inferInstance))
private lemma avg_bij {j:Stage} {A:Sample→Type u} {B:Sample→Type v}
    {k:Arr I J} {K:∀ i,A i→B i} (hi:Rep j I A) (hj:Rep j J B)
    (hk:Rep j k K) (bij:Function.Bijective (fun i=>k i)) :
    ∀ᶠ i in base j,Function.Bijective (K i):=by
  have a:=(tr_all I _ (fun x=>∀ y,k x=k y→x=y)
      (fun i x=>∀ y,K i x=K i y→x=y) hi (by
    intro x r X hx
    refine tr_all I _ _ _ (hi.reidx r) ?_
    intro y s Y hy
    exact tr_arrow _ _ _ _ (((rep_ieval (hi.reidx r) (hj.reidx r) (hk.reidx r) hx).reidx s).eq_iff
      (rep_ieval ((hi.reidx r).reidx s) ((hj.reidx r).reidx s) ((hk.reidx r).reidx s) hy))
      ((hx.reidx s).eq_iff hy))).mp (fun _ _ h=>bij.1 h)
  have b:=(tr_all J _ (fun y=>∃ x,k x=y) (fun i y=>∃ x,K i x=y) hj (by
    intro y r Y hy
    refine tr_ex I _ _ _ (hi.reidx r) ?_
    intro x s X hx
    exact (rep_ieval ((hi.reidx r).reidx s) ((hj.reidx r).reidx s) ((hk.reidx r).reidx s) hx).eq_iff
      (hy.reidx s))).mp bij.2
  exact (a.and b).mono fun _ e=>⟨fun _ _=>e.1 _ _,e.2⟩
private lemma avg_map (A:Type u) (B:Type v) [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (k:A→B) (bij:Function.Bijective k):(avgProb A).map k=avgProb B:=by
  letI:=Fintype.ofFinite A
  letI:=Fintype.ofFinite B
  let e:=Equiv.ofBijective k bij
  refine sameProb fun f => ?_
  simp only [avgProb,FProb.map,FMeasure.eval_map,FProb.eval_uniform,Finset.card_univ]
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f
lemma ravg_reindex (k:I→J) (lk:Legal k) (bij:Function.Bijective k)
    {f:J → g.R} (lf:Legal f) :
    ravg (fun i=>f (k i))=ravg f:=by
  unfold ravg
  rw [← rexpect_map _ lk lf]
  congr 1
  obtain ⟨k,rfl⟩:=lk.internal
  rw [HDist.map,opack_arr]
  obtain ⟨j,A,B,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r,K,hk⟩:=(rep_arr hi hj).exists_rep k
  have hi:=hi.reidx r
  have hj:=hj.reidx r
  obtain ⟨s,_,z⟩:=reindex_of_eventually (avg_finite hi hj)
  have u:=unif_rep (hi.reidx s) (fun i=>(z i).1.1) (fun i=>(z i).1.2)
  have v:=unif_rep (hj.reidx s) (fun i=>(z i).2.1) (fun i=>(z i).2.2)
  apply ((HDist.rep_mapArr (hi.reidx s) (hj.reidx s) u (hk.reidx s)).eq_iff v).mpr
  filter_upwards [avg_bij (hi.reidx s) (hj.reidx s) (hk.reidx s) bij] with i h
  exact @avg_map _ _ (z i).1.1 (z i).2.1 (z i).1.2 (z i).2.2 _ h
private lemma avg_pair (I:Type u) (J:Type v) [Finite I] [Finite J] [Nonempty I] [Nonempty J] :
    avgProb (I×J)=(avgProb I).prod (avgProb J):=by
  letI:=Fintype.ofFinite I
  letI:=Fintype.ofFinite J
  refine sameProb fun f => ?_
  simp only [avgProb,FProb.prod,FMeasure.eval_prod,FProb.eval_uniform]
  have p:Fintype.ofFinite (I×J)=(inferInstance:Fintype (I×J)):=Subsingleton.elim _ _
  rw [p]
  simp [Fintype.sum_prod_type,div_eq_mul_inv, ← Finset.sum_mul]
  ring
lemma ravg_prod [Nonempty ((ProdObj I J))] [Testable ((ProdObj I J))]
    {f:((ProdObj I J)) → g.R} (lf:Legal f) :
    ravg f=ravg fun i=>ravg fun j=>f (ipair i j):=by
  unfold ravg
  rw [← rexpect_prod _ _ lf]
  congr 1
  obtain ⟨j,A,B,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨s,_,z⟩:=reindex_of_eventually (avg_finite hi hj)
  have hi:=hi.reidx s
  have hj:=hj.reidx s
  have u:=unif_rep hi (fun i=>(z i).1.1) (fun i=>(z i).1.2)
  have v:=unif_rep hj (fun i=>(z i).2.1) (fun i=>(z i).2.2)
  have fi:∀ i,Finite (A (s i)×B (s i)):=fun i=>by
    have:=(z i).1.1;have:=(z i).2.1;infer_instance
  have ne:∀ i,Nonempty (A (s i)×B (s i)):=fun i=>by
    have:=(z i).1.2;have:=(z i).2.2;infer_instance
  apply ((unif_rep (rep_prod hi hj) fi ne).eq_iff (HDist.rep_distProd hi hj u v)).mpr
  exact Eventually.of_forall fun i =>
    @avg_pair _ _ (z i).1.1 (z i).2.1 (z i).1.2 (z i).2.2
end OAI.NumberTheory.RankCircuits.NSA
end
