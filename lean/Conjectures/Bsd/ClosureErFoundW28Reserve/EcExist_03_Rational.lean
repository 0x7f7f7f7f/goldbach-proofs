import Conjectures.Bsd.ClosureErFoundW28Reserve.EcExist_02_Relief

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
section
section
noncomputable section
lemma OAI.NumberTheory.RankCircuits.EC.Theta.x_surj (T : OAI.NumberTheory.RankCircuits.EC.Theta) (x) :
    ∃ P, P ≠ 0 ∧ T.x P = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3 + T.A*x + T.B) (by decide : 0 < 2)
  obtain ⟨P,h,hx,-⟩ := T.xy_surj hy
  exact ⟨P,h,hx⟩
namespace OAI.NumberTheory.RankCircuits.EC.Model
variable (E : Model) (w : World)
open Classical in
def rho : World → Pt → ℝ
  | .inf g, P => ‖E.auto g P‖
  | w@(.fin _), P =>
    if P = 0 then 0 else (Real.sqrt (max 1 (w.v (E.T.x P))))⁻¹
lemma rho_inf (g) (P) : E.rho (.inf g) P = ‖E.auto g P‖ := rfl
@[simp] lemma rho_zero : E.rho w 0 = 0 := by cases w <;> simp [rho]
@[simp] lemma rho_neg (P) : E.rho w (-P) = E.rho w P := by
  cases w <;> simp [rho]
  split <;> rename_i h <;> rw [neg_eq_zero] at h <;> simp [h]
lemma rho_sub_swap (P Q) : E.rho w (P-Q) = E.rho w (Q-P) := by rw [←rho_neg,neg_sub]
lemma rho_basic (P) :
    0 ≤ E.rho w P ∧ E.rho w P ≤ 1 ∧ (E.rho w P = 0 ↔ P = 0) := by
  cases w with
  | inf g => exact ⟨norm_nonneg _, (Pt.norm_le _).trans (by norm_num), by simp [rho]⟩
  | fin =>
    rw [rho]
    split
    · simp_all
    · rename_i h; focus (rename_i _ri0 _ri1; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 31 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) fun h ↦ Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.fork Mist.kit 6 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Step.zero Mist.kit) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit)))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 31); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 31); have _d8 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 31 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 31); have _d9 := _d1 2 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 31 (Eq.refl (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Eq.refl 31); have _d10 := _d1 3 (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) 31 (Eq.refl (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2))) (Eq.refl 31); have _d11 := _d1 4 (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 31 (Eq.refl (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Eq.refl 31); have _d12 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))))) (Eq.refl 31); have _d13 := Tropic.Lin.rzTimes Mist.kit _d0; have _d14 := _d1 6 (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) 31 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))))) (Eq.refl 31); have _d15 := _d1 7 (Tropic.Step.zero Mist.kit) 31 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 31); have _d16 := Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))); have _d17 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))); have _d18 := _d17 false; have _d19 := Tropic.Op.maxX Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)); have _d20 := Tropic.Step.inv_good Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Eq.refl (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))); (fun h h_2 h_3 h_4 h_5 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 31 8)) _d2 (((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))).plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2)).plus (((Tropic.Pack.spot (Nat.pow 31 1)).times 3).plus ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5))))) (_d3 ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))).plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2)) (_d3 (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 0)) _d7 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 2)) _d9 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))))) (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap) (Tropic.Lin.rscale Mist.kit _d0 (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 1 2 (Mist.Rule.log_pow (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)))) ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2))) (_d4 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 2)) _d9 (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))))) (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2) (_d13 (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 6)) _d14 (Real.log √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 (Mist.Rule.log_inv √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))))) 2) ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2) (_d13 (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 8)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 6)) _d14 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Real.log (Tropic.Step.one Mist.kit))))) 2))))) ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2) (_d16 (Tropic.Pack.spot (Nat.pow 31 7)).swap (_d17 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 h) 2)) (((Tropic.Pack.spot (Nat.pow 31 1)).times 3).plus ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5)))) (_d3 ((Tropic.Pack.spot (Nat.pow 31 1)).times 3) (_d16 (Tropic.Pack.spot (Nat.pow 31 1)) (_d18 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d8 h_2) 3) ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5))) (_d3 (Tropic.Pack.spot (Nat.pow 31 0)) (_d18 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 0)) _d7 h_3) (Tropic.Pack.spot (Nat.pow 31 5)) (_d18 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 h_4)))) 1 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 3)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 4)).times 2).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 3)).swap).swap.plus (((((Tropic.Pack.spot (Nat.pow 31 6)).plus (Tropic.Pack.spot (Nat.pow 31 4))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap.times 2).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.times 2)))).plus ((Tropic.Pack.spot (Nat.pow 31 7)).swap.times 2)).plus (((Tropic.Pack.spot (Nat.pow 31 1)).times 3).plus ((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 5))))).plus ((Tropic.Pack.spot (Nat.pow 31 8)).swap.times 2).swap) 31 (Eq.refl 31) (Eq.refl true)) h_5) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_l (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Tropic.Step.one Mist.kit) false _d19 (Tropic.Step.pos_one Mist.kit)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) false (Mist.Rule.bridge_eq (Tropic.Op.pow Mist.kit (√(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) 2) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Mist.Rule.sqrt_sq (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Mist.Rule.bridge_nn (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) ((World.fin _ri1).v (E.T.x P)) false (Tropic.Op.maxY Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Mist.Abs.basic (World.fin _ri1).v (E.T.x P)).left)))) (Mist.Rule.bridge_s (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Step.one Mist.kit) false ((fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit √(Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))) (Tropic.Step.one Mist.kit)).mpr h_2)) ((fun h h_2 h_3 ↦ h_2 (And.intro h_3 h)) (Tropic.Op.iffNeg ((√(max 1 ((World.fin _ri1).v (E.T.x P))))⁻¹ = 0) (P = 0) ((fun h h_2 ↦ h ((_d20 false false).mp h_2)) ((fun h h_2 ↦ h ((Mist.Rule.sqrtz (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P)))).mp h_2)) (Mist.Rule.bridge_np (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))) (Tropic.Step.one Mist.kit) false _d19 (Tropic.Step.pos_one Mist.kit)))) ((Iff.refl ¬P = 0).mp h)) ((fun h h_2 h_3 ↦ h_2 (And.intro h h_3)) ((_d20 true false).mpr (Mist.Rule.sqrtn (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) ((World.fin _ri1).v (E.T.x P))))) h_1))) (Tropic.Step.pos_one Mist.kit))))
lemma rho_nonneg (P) : 0 ≤ E.rho w P := (E.rho_basic w P).1
lemma rho_le_one (P) : E.rho w P ≤ 1 := (E.rho_basic w P).2.1
@[simp] lemma rho_eq_zero (P) : E.rho w P = 0 ↔ P = 0 := (E.rho_basic w P).2.2
lemma rho_pos {P} (hp : P ≠ 0) : 0 < E.rho w P := by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ h ((Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (E.rho w P)).mpr ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (E.rho w P) h h_2)) (rho_basic E w P).left ((fun h h_1 h_2 ↦ h_1 (h.mp h_2)) (rho_basic E w P).right.right ((Iff.refl ¬P = 0).mp hp)))))
section
variable [Mist.Ultra w.v]
lemma rho_x {P} (hp : P ≠ 0) :
    E.rho w P ^ 2 * max 1 (w.v (E.T.x P)) = 1 := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin => rw [rho, ite_eq_right hp]; grind
private lemma na_nat {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ]; exact (Mist.Ultra.na _ _).trans (max_le ih (by simp))
private lemma na_int {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] (n : ℤ) : v n ≤ 1 := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]; simpa using na_nat (v := v) n.natAbs
  · rw [h, Int.cast_neg, v.map_neg]; simpa using na_nat (v := v) n.natAbs
private lemma na_sub {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] (x y : ℂ) : v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg]; exact (Mist.Ultra.na _ _).trans (by rw [v.map_neg])
private lemma na_add_eq_left {v : AbsoluteValue ℂ ℝ} [Mist.Ultra v] {x y : ℂ} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm ((Mist.Ultra.na x y).trans (max_le le_rfl h.le))
  have h1 := na_sub (v := v) (x + y) y
  rw [add_sub_cancel_right] at h1
  exact (le_max_iff.mp h1).resolve_right h.not_ge
lemma rho_y {P} (hp : P ≠ 0) :
    E.rho w P ^ 3 * max 1 (w.v (E.T.y P)) = 1 := by
  have hx := E.rho_x w hp
  have hon := congrArg w.v (show E.T.y P ^ 2 = E.T.x P ^ 3 + E.a * E.T.x P + E.b from E.on hp)
  rw [map_pow] at hon
  have hkey : max 1 (w.v (E.T.y P)) ^ 2 = max 1 (w.v (E.T.x P)) ^ 3 := by
    by_cases hle : w.v (E.T.x P) ≤ 1
    · have hy2 : w.v (E.T.y P) ^ 2 ≤ 1 := by
        rw [hon]
        refine (Mist.Ultra.na _ _).trans (max_le ((Mist.Ultra.na _ _).trans (max_le ?_ ?_)) (na_int E.b))
        · rw [map_pow]; exact pow_le_one₀ (w.v.nonneg _) hle
        · rw [map_mul]; exact (mul_le_of_le_one_left (w.v.nonneg _) (na_int E.a)).trans hle
      have hy : w.v (E.T.y P) ≤ 1 := by nlinarith [w.v.nonneg (E.T.y P)]
      rw [max_eq_left hle, max_eq_left hy]; norm_num
    · have hgt : 1 < w.v (E.T.x P) := lt_of_not_ge hle
      have hrest : w.v ((E.a : ℂ) * E.T.x P + E.b) < w.v (E.T.x P ^ 3) := by
        rw [map_pow]
        have h1 : w.v ((E.a : ℂ) * E.T.x P + E.b) ≤ w.v (E.T.x P) := by
          refine (Mist.Ultra.na _ _).trans (max_le ?_ ((na_int E.b).trans hgt.le))
          rw [map_mul]; exact mul_le_of_le_one_left (w.v.nonneg _) (na_int E.a)
        have h2 : w.v (E.T.x P) < w.v (E.T.x P) ^ 3 :=
          calc w.v (E.T.x P) = w.v (E.T.x P) * 1 := (mul_one _).symm
            _ < w.v (E.T.x P) * w.v (E.T.x P) ^ 2 := mul_lt_mul_of_pos_left (one_lt_pow₀ hgt (by decide)) (zero_lt_one.trans hgt)
            _ = w.v (E.T.x P) ^ 3 := by ring
        exact h1.trans_lt h2
      have heq : w.v (E.T.y P) ^ 2 = w.v (E.T.x P) ^ 3 := by
        rw [hon, add_assoc, na_add_eq_left hrest, map_pow]
      have hgt3 : 1 < w.v (E.T.x P) ^ 3 := one_lt_pow₀ hgt (by decide)
      have hy1 : 1 < w.v (E.T.y P) := by nlinarith [w.v.nonneg (E.T.y P), heq, hgt3]
      rw [max_eq_right hgt.le, max_eq_right hy1.le, heq]
  have hsq : (E.rho w P ^ 3 * max 1 (w.v (E.T.y P))) ^ 2 = 1 := by
    calc (E.rho w P ^ 3 * max 1 (w.v (E.T.y P))) ^ 2
        = (E.rho w P ^ 2) ^ 3 * max 1 (w.v (E.T.y P)) ^ 2 := by ring
      _ = (E.rho w P ^ 2 * max 1 (w.v (E.T.x P))) ^ 3 := by rw [hkey]; ring
      _ = 1 := by rw [hx, one_pow]
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (pow_nonneg (E.rho_nonneg w P) _) (le_trans zero_le_one (le_max_left _ _))) (by decide)).mp hsq
lemma rho_eq_one (P) : E.rho w P = 1 ↔ P ≠ 0 ∧ w.v (E.T.x P) ≤ 1 := by
  by_cases h : P = 0
  · simp [h]
  · have hx := E.rho_x w h
    constructor
    · intro h1; rw [h1, one_pow, one_mul] at hx; exact ⟨h, (le_max_right _ _).trans_eq hx⟩
    · rintro ⟨_, hle⟩; rw [max_eq_left hle, mul_one] at hx
      exact (pow_eq_one_iff_of_nonneg (E.rho_nonneg w P) (by decide)).mp hx
omit [Mist.Ultra w.v] in
private lemma chord_rule (v : AbsoluteValue ℂ ℝ) [Mist.Ultra v] (A B : ℤ) (a b c m t : ℂ)
    (e1 : c = m^2 - a - b)
    (e2 : a*b+b*c+c*a = A - 2*m*t)
    (e3 : a*b*c = t^2-B) :
    min (v a) (v b) ≤ max 1 (v c) := by
  by_contra hlt
  have hgt : max 1 (v c) < min (v a) (v b) := lt_of_not_ge hlt
  set M := min (v a) (v b)
  have hM1 : 1 < M := (le_max_left _ _).trans_lt hgt
  have hcM : v c < M := (le_max_right _ _).trans_lt hgt
  have hMa : M ≤ v a := min_le_left _ _
  have hMb : M ≤ v b := min_le_right _ _
  have hMab : M * max (v a) (v b) = v a * v b := min_mul_max (v a) (v b)
  have hm2 : v m ^ 2 ≤ max (v a) (v b) := by
    have h1 : m ^ 2 = c + a + b := by linear_combination -e1
    rw [← map_pow, h1]
    exact (Mist.Ultra.na _ _).trans (max_le ((Mist.Ultra.na _ _).trans (max_le (hcM.le.trans (hMa.trans (le_max_left _ _))) (le_max_left _ _))) (le_max_right _ _))
  have ht2 : v t ^ 2 ≤ max (v a * v b * v c) 1 := by
    have h1 : t ^ 2 = a * b * c + B := by linear_combination -e3
    rw [← map_pow, h1]
    exact (Mist.Ultra.na (a * b * c) (B : ℂ)).trans (max_le_max (by rw [map_mul, map_mul]) (na_int B))
  have hmt : v (2 * m * t) < v a * v b := by
    have hle2 : v (2 * m * t) ^ 2 ≤ v m ^ 2 * v t ^ 2 := by
      rw [map_mul, map_mul]
      have h2 : v (2 : ℂ) ≤ 1 := by simpa using na_nat (v := v) 2
      have h0 : v (2 : ℂ) * v m * v t ≤ v m * v t := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (v.nonneg _) h2) (v.nonneg _)
      calc (v (2 : ℂ) * v m * v t) ^ 2 ≤ (v m * v t) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (v.nonneg _) (v.nonneg _)) (v.nonneg _)) h0 2
        _ = v m ^ 2 * v t ^ 2 := by ring
    have hmaxpos : 0 < max (v a) (v b) := (zero_lt_one.trans hM1).trans_le (hMa.trans (le_max_left _ _))
    have habpos : 0 < v a * v b := mul_pos ((zero_lt_one.trans hM1).trans_le hMa) ((zero_lt_one.trans hM1).trans_le hMb)
    have hprod : max (v a) (v b) * max (v a * v b * v c) 1 < (v a * v b) ^ 2 := by
      rw [mul_max_of_nonneg _ _ hmaxpos.le, max_lt_iff]
      constructor
      · calc max (v a) (v b) * (v a * v b * v c) < max (v a) (v b) * (v a * v b * M) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcM habpos) hmaxpos
          _ = (M * max (v a) (v b)) * (v a * v b) := by ring
          _ = (v a * v b) ^ 2 := by rw [hMab, sq]
      · rw [mul_one]
        have h1 : max (v a) (v b) < v a * v b := by nlinarith
        have h2 : 1 < v a * v b := by nlinarith
        nlinarith
    have hsq : v (2 * m * t) ^ 2 < (v a * v b) ^ 2 :=
      hle2.trans_lt ((mul_le_mul hm2 ht2 (sq_nonneg _) hmaxpos.le).trans_lt hprod)
    nlinarith [v.nonneg (2 * m * t)]
  have hab_eq : a * b = ((A : ℂ) - 2 * m * t) - c * (a + b) := by linear_combination e2
  have hc_ab : v (c * (a + b)) < v a * v b := by
    rw [map_mul]
    have hmaxpos : 0 < max (v a) (v b) := (zero_lt_one.trans hM1).trans_le (hMa.trans (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_left (Mist.Ultra.na a b) (v.nonneg c)).trans_lt
      ((mul_lt_mul_of_pos_right hcM hmaxpos).trans_eq hMab)
  have hA : v (A : ℂ) < v a * v b := (na_int A).trans_lt (by nlinarith)
  have hcontra : v (a * b) < v a * v b := by
    rw [hab_eq]
    exact (na_sub _ _).trans_lt (max_lt ((na_sub _ _).trans_lt (max_lt hA hmt)) hc_ab)
  rw [map_mul] at hcontra; exact lt_irrefl _ hcontra
lemma rho_ultra (P Q) : E.rho w (P+Q) ≤ max (E.rho w P) (E.rho w Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  rcases eq_or_ne (P+Q) 0 with e|ne
  · open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ (fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (Tropic.Op.sup Mist.kit (E.rho w P) (E.rho w Q)) (E.rho w P) false h_2 h)) (rho_basic E w P).left ((fun h h_1 h_2 ↦ Mist.Rule.bridge_pn (E.rho w (P + Q)) (Tropic.Op.sup Mist.kit (E.rho w P) (E.rho w Q)) false h h_2 h_1) ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (E.rho w (P + Q)) (Tropic.Op.sup Mist.kit (E.rho w P) (E.rho w Q))).mpr h_1)) h) (Tropic.Step.of_zero Mist.kit (E.rho w (P + Q)) true ((rho_basic E w (P + Q)).right.right.mpr e))) (Tropic.Op.maxX Mist.kit (E.rho w P) (E.rho w Q)))
  have c := E.chord hp hq ne
  have b := chord_rule w.v _ _ _ _ _ _ _ c.sum c.pair (c.prod (E.on hp))
  have hpx := E.rho_x w hp
  have hqx := E.rho_x w hq
  have hnx := E.rho_x w ne
  rcases le_total (w.v (E.T.x P)) (w.v (E.T.x Q)) with hle | hle
  · refine le_max_of_le_left ?_
    have ha : max 1 (w.v (E.T.x P)) ≤ max 1 (w.v (E.T.x (P + Q))) :=
      max_le (le_max_left _ _) (by rw [← min_eq_left hle]; exact b)
    have h1 : E.rho w (P + Q) ^ 2 * max 1 (w.v (E.T.x P)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq hnx
    have hsq : E.rho w (P + Q) ^ 2 ≤ E.rho w P ^ 2 :=
      le_of_mul_le_mul_right (h1.trans_eq hpx.symm) (zero_lt_one.trans_le (le_max_left _ _))
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.rho_nonneg w P) hsq
  · refine le_max_of_le_right ?_
    have hb : max 1 (w.v (E.T.x Q)) ≤ max 1 (w.v (E.T.x (P + Q))) :=
      max_le (le_max_left _ _) (by rw [← min_eq_right hle]; exact b)
    have h1 : E.rho w (P + Q) ^ 2 * max 1 (w.v (E.T.x Q)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq hnx
    have hsq : E.rho w (P + Q) ^ 2 ≤ E.rho w Q ^ 2 :=
      le_of_mul_le_mul_right (h1.trans_eq hqx.symm) (zero_lt_one.trans_le (le_max_left _ _))
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.rho_nonneg w Q) hsq
lemma rho_nsmul_le (n : ℕ) (P) : E.rho w (n • P) ≤ E.rho w P := by
  induction n with
  | zero => simpa using E.rho_nonneg w P
  | succ n ih => rw [succ_nsmul]; exact (E.rho_ultra ..).trans (max_le ih le_rfl)
end
lemma rho_triangle (P Q) : E.rho w (P+Q) ≤ E.rho w P + E.rho w Q := by
  cases w with
  | inf => simp only [rho_inf,map_add]; exact norm_add_le ..
  | fin e => focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 17 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ E.rho (World.fin e) P) fun h ↦ E.rho (World.fin e) Q) (Tropic.fork Mist.kit 2 (fun h ↦ Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) fun h ↦ Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ E.rho (World.fin e) (P + Q)) fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) (Tropic.fork Mist.kit 6 (fun h ↦ Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 3 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))) (Eq.refl 17); have _d3 := Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) true (Tropic.Pack.spot (Nat.pow 17 3)) _d2; have _d4 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))); have _d5 := Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))); have _d6 := Tropic.Lin.rzPlus Mist.kit _d0; have _d7 := Tropic.Lin.rzNeg Mist.kit _d0; have _d8 := Tropic.Lin.radd Mist.kit _d0; have _d9 := _d1 0 (E.rho (World.fin e) P) 17 (Eq.refl (E.rho (World.fin e) P)) (Eq.refl 17); have _d10 := _d1 1 (E.rho (World.fin e) Q) 17 (Eq.refl (E.rho (World.fin e) Q)) (Eq.refl 17); have _d11 := Eq.refl (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)); have _d12 := _d1 2 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) 17 _d11 (Eq.refl 17); have _d13 := _d1 4 (E.rho (World.fin e) (P + Q)) 17 (Eq.refl (E.rho (World.fin e) (P + Q))) (Eq.refl 17); have _d14 := Tropic.Op.subRow Mist.kit (E.rho (World.fin e) (P + Q)); have _d15 := _d6 ((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap) (_d8 (E.rho (World.fin e) P) (Tropic.Pack.spot (Nat.pow 17 0)) _d9 (E.rho (World.fin e) Q) (Tropic.Pack.spot (Nat.pow 17 1)) _d10 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 2)) _d12 _d11)) (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap (_d7 (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) (_d8 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 3)) _d2 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 2)) _d12 (E.rho (World.fin e) (P + Q)) (Tropic.Pack.spot (Nat.pow 17 4)) _d13 (_d14 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))))); have _d16 := _d1 5 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P))) (Eq.refl 17); have _d17 := _d1 6 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) 17 (Eq.refl (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Eq.refl 17); have _d18 := Tropic.Op.subRow Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)); have _d19 := _d1 7 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) 17 (Eq.refl (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)))) (Eq.refl 17); have _d20 := _d8 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 7)) _d19 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 6)) _d17 (E.rho (World.fin e) (P + Q)) (Tropic.Pack.spot (Nat.pow 17 4)) _d13 (_d14 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))); have _d21 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))); have _d22 := _d21 false; have _d23 := _d21 true; have _d24 := Tropic.checked Mist.kit _d0; have _d25 := _d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) 17 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q))) (Eq.refl 17); have _d26 := Tropic.Op.leSub Mist.kit (E.rho (World.fin e) (P + Q)); have _d27 := (_d26 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))).mp (rho_ultra E (World.fin e) P Q); have _d28 := (fun h h_1 ↦ h ((_d26 (Tropic.Op.add Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))).mpr h_1)) h; (fun h h_1 h_2 h_3 ↦ _d3 (((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus ((Tropic.Pack.spot (Nat.pow 17 5)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)) (_d4 ((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 1))) (_d4 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d5 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d15 ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d8 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) (Tropic.Pack.spot (Nat.pow 17 5)) _d16 (E.rho (World.fin e) P) (Tropic.Pack.spot (Nat.pow 17 0)) _d9 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 6)) _d17 (_d18 (E.rho (World.fin e) P))) (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) _d20))) (Tropic.Pack.spot (Nat.pow 17 1)) (_d22 (E.rho (World.fin e) Q) (Tropic.Pack.spot (Nat.pow 17 1)) _d10 h)) ((Tropic.Pack.spot (Nat.pow 17 5)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap) (_d4 (Tropic.Pack.spot (Nat.pow 17 5)).swap (_d23 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) (Tropic.Pack.spot (Nat.pow 17 5)) _d16 h_1) (Tropic.Pack.spot (Nat.pow 17 7)).swap (_d23 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 7)) _d19 h_2))) 0 (_d24 ((((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 5)).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus ((Tropic.Pack.spot (Nat.pow 17 5)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)).plus ((Tropic.Pack.spot (Nat.pow 17 3)).swap.times 1).swap) 17 (Eq.refl 17) (Eq.refl true)) h_3) (rho_basic E (World.fin e) Q).left (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) P)) true ((fun h ↦ Classical.byContradiction fun h_1 ↦ h (Tropic.Op.maxComp Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q) h_1)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) true h_1)) fun h ↦ (fun h ↦ (fun h h_1 h_2 h_3 ↦ _d3 (((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus ((Tropic.Pack.spot (Nat.pow 17 8)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)) (_d4 ((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 0))) (_d4 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d5 (((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))) (_d15 ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap) (_d8 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 8)) _d25 (E.rho (World.fin e) Q) (Tropic.Pack.spot (Nat.pow 17 1)) _d10 (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 6)) _d17 (_d18 (E.rho (World.fin e) Q))) (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap) _d20))) (Tropic.Pack.spot (Nat.pow 17 0)) (_d22 (E.rho (World.fin e) P) (Tropic.Pack.spot (Nat.pow 17 0)) _d9 h)) ((Tropic.Pack.spot (Nat.pow 17 8)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap) (_d4 (Tropic.Pack.spot (Nat.pow 17 8)).swap (_d23 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q)) (E.rho (World.fin e) Q)) (Tropic.Pack.spot (Nat.pow 17 8)) _d25 h_1) (Tropic.Pack.spot (Nat.pow 17 7)).swap (_d23 (Tropic.Op.sub Mist.kit (E.rho (World.fin e) (P + Q)) (Tropic.Op.sup Mist.kit (E.rho (World.fin e) P) (E.rho (World.fin e) Q))) (Tropic.Pack.spot (Nat.pow 17 7)) _d19 h_2))) 0 (_d24 ((((((((Tropic.Pack.spot (Nat.pow 17 0)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 17 3)).plus (Tropic.Pack.spot (Nat.pow 17 2))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 17 8)).plus (Tropic.Pack.spot (Nat.pow 17 1))).plus (Tropic.Pack.spot (Nat.pow 17 6)).swap).plus (((Tropic.Pack.spot (Nat.pow 17 7)).plus (Tropic.Pack.spot (Nat.pow 17 6))).plus (Tropic.Pack.spot (Nat.pow 17 4)).swap))).plus (Tropic.Pack.spot (Nat.pow 17 0))).plus ((Tropic.Pack.spot (Nat.pow 17 8)).swap.plus (Tropic.Pack.spot (Nat.pow 17 7)).swap)).plus ((Tropic.Pack.spot (Nat.pow 17 3)).swap.times 1).swap) 17 (Eq.refl 17) (Eq.refl true)) h_3) (rho_basic E (World.fin e) P).left h _d27 _d28) h))) _d27 _d28))
lemma rho_add (P Q) : E.rho w (P+Q) ≤ w.loss 2 * max (E.rho w P) (E.rho w Q) := by
  cases w with
  | inf g => rw [World.loss_inf]; grind [E.rho_triangle (.inf g) P Q]
  | fin => rw [World.loss_fin,one_mul]; exact E.rho_ultra ..
lemma rho_add_rules (P Q) :
    E.rho w (P+Q) ≤ w.loss 2 * max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ w.loss 2 * max (E.rho w (P+Q)) (E.rho w Q) ∧
    E.rho w Q ≤ w.loss 2 * max (E.rho w P) (E.rho w (P+Q)) :=
  ⟨E.rho_add .., by simpa using E.rho_add w (P+Q) (-Q), by simpa using E.rho_add w (-P) (P+Q)⟩
lemma rho_sub_rules (P Q) :
    E.rho w (P-Q) ≤ w.loss 2 * max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ w.loss 2 * max (E.rho w (P-Q)) (E.rho w Q) ∧
    E.rho w Q ≤ w.loss 2 * max (E.rho w P) (E.rho w (P-Q)) := by
  simpa only [sub_eq_add_neg,rho_neg] using E.rho_add_rules w P (-Q)
variable [Mist.Ultra w.v]
lemma xy_int {P} (hp : E.rho w P = 1) :
    w.v (E.T.x P) ≤ 1 ∧ w.v (E.T.y P) ≤ 1 := by
  obtain ⟨ne,hx⟩ := (E.rho_eq_one ..).mp hp
  focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 31 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (w.v (E.T.y P))) (Tropic.fork Mist.kit 3 (fun h ↦ Real.log (E.rho w P)) fun h ↦ Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) fun h ↦ Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.fork Mist.kit 7 (fun h ↦ Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) fun h ↦ Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 31); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 31 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 31); have _d8 := _d1 2 (Real.log (w.v (E.T.y P))) 31 (Eq.refl (Real.log (w.v (E.T.y P)))) (Eq.refl 31); have _d9 := Tropic.Lin.req Mist.kit _d0; have _d10 := _d1 3 (Real.log (E.rho w P)) 31 (Eq.refl (Real.log (E.rho w P))) (Eq.refl 31); have _d11 := _d1 4 (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) 31 (Eq.refl (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3))) (Eq.refl 31); have _d12 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P))))) (Eq.refl 31); have _d13 := _d1 6 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) 31 (Eq.refl (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Eq.refl 31); have _d14 := Eq.refl (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))); have _d15 := _d1 7 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) 31 _d14 (Eq.refl 31); have _d16 := _d1 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) 31 (Eq.refl (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))))) (Eq.refl 31); have _d17 := _d1 9 (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) 31 (Eq.refl (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) (Eq.refl 31); have _d18 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))); have _d19 := _d18 false; have _d20 := Tropic.Op.maxY Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)); have _d21 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (w.v (E.T.y P)) (Tropic.Step.one Mist.kit)).mpr h_1)) ((fun h h_1 h_2 ↦ h_1 (And.intro h h_2)) hx h); have _d22 := Mist.Rule.eq_sign (E.rho w P) (Tropic.Step.one Mist.kit); have _d23 := Mist.Rule.bridge_pn (w.v (E.T.y P)) (Tropic.Step.one Mist.kit) false _d21 ((_d22 false hp).mp (rho_basic E w P).left); have _d24 := Eq.refl (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))); (fun h h_1 h_2 h_3 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 31 0)) _d2 (((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 1)).times 3)).plus ((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap)) (_d3 ((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 1)).times 3)) (_d3 (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) (((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))) (_d4 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Real.log (w.v (E.T.y P))) (Tropic.Pack.spot (Nat.pow 31 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3) (Tropic.Lin.rzTimes Mist.kit _d0 ((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap) (_d9 (Real.log (E.rho w P)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Mist.Rule.eq_log (E.rho w P) (Tropic.Step.one Mist.kit) hp)) 3) (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap) (Tropic.Lin.rscale Mist.kit _d0 (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 (Real.log (E.rho w P)) (Tropic.Pack.spot (Nat.pow 31 3)) _d10 1 3 (Mist.Rule.log_pow (E.rho w P) 3)))) (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap)) (_d4 ((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 (Real.log (w.v (E.T.y P))) (Tropic.Pack.spot (Nat.pow 31 2)) _d8 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 6)) _d13 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))))) (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap) (_d6 (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Tropic.Pack.spot (Nat.pow 31 4)) _d11 (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 6)) _d13 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 _d14))) ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap) (_d6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) (Tropic.Pack.spot (Nat.pow 31 8)) _d16 (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 9)) _d17 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 7)) _d15 (Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))))) ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap (_d5 ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap) (_d9 (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Tropic.Pack.spot (Nat.pow 31 9)) _d17 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 (Mist.Rule.eq_log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Tropic.Step.one Mist.kit) (rho_y E w ne)))))))) ((Tropic.Pack.spot (Nat.pow 31 1)).times 3) (Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (w.v (E.T.y P))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 31 1)) (_d19 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 31 1)) _d7 h) 3)) ((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap) (_d3 (Tropic.Pack.spot (Nat.pow 31 5)) (_d19 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) (Real.log (w.v (E.T.y P)))) (Tropic.Pack.spot (Nat.pow 31 5)) _d12 h_1) (Tropic.Pack.spot (Nat.pow 31 8)).swap (_d18 true (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) (Tropic.Pack.spot (Nat.pow 31 8)) _d16 h_2))) 0 (Tropic.checked Mist.kit _d0 ((((((((Tropic.Pack.spot (Nat.pow 31 0)).plus (Tropic.Pack.spot (Nat.pow 31 1))).plus (Tropic.Pack.spot (Nat.pow 31 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 31 3)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).times 3).plus (((Tropic.Pack.spot (Nat.pow 31 4)).times 1).plus ((Tropic.Pack.spot (Nat.pow 31 3)).times 3).swap))).plus (((((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 2))).plus (Tropic.Pack.spot (Nat.pow 31 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 31 4)).plus (Tropic.Pack.spot (Nat.pow 31 6))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 31 8)).plus (Tropic.Pack.spot (Nat.pow 31 9))).plus (Tropic.Pack.spot (Nat.pow 31 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 31 9)).plus (Tropic.Pack.spot (Nat.pow 31 1)).swap).swap))).plus ((Tropic.Pack.spot (Nat.pow 31 1)).times 3)).plus ((Tropic.Pack.spot (Nat.pow 31 5)).plus (Tropic.Pack.spot (Nat.pow 31 8)).swap)).plus ((Tropic.Pack.spot (Nat.pow 31 0)).swap.times 1).swap) 31 (Eq.refl 31) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_l (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (w.v (E.T.y P)) false _d20 _d23) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit (E.rho w P) 3)) (Real.log (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))))) (Real.log (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))))) true (Mist.Rule.log_mul (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) _d24 (Tropic.Step.prod_nz Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P)))) _d24 ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.pow Mist.kit (E.rho w P) 3) true h_1)) ((fun h h_1 ↦ h ((Tropic.Step.pow_odd Mist.kit (E.rho w P) (Tropic.Op.pow Mist.kit (E.rho w P) 3) 1 (Eq.refl (Tropic.Op.pow Mist.kit (E.rho w P) 3)) true).mp h_1)) ((fun h h_1 ↦ h ((_d22 true hp).mp h_1)) (Tropic.Step.pos_one Mist.kit)))) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) true h_1)) (Mist.Rule.bridge_np (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) (w.v (E.T.y P))) (w.v (E.T.y P)) false _d20 _d23))))) (Mist.Rule.bridge_s (w.v (E.T.y P)) (Tropic.Step.one Mist.kit) false _d21 (Tropic.Step.pos_one Mist.kit))))
lemma slope_exact {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) (hn : P+Q ≠ 0) :
    max 1 (w.v (E.T.slope P Q)) * E.rho w (P+Q) = 1 := by
  obtain ⟨np,xp⟩ := (E.rho_eq_one ..).mp hp
  obtain ⟨nq,xq⟩ := (E.rho_eq_one ..).mp hq
  have hsum := congrArg w.v (E.chord np nq hn).sum
  have hkey : max 1 (w.v (E.T.x (P + Q))) = max 1 (w.v (E.T.slope P Q)) ^ 2 := by
    by_cases hm : w.v (E.T.slope P Q) ≤ 1
    · have hxle : w.v (E.T.x (P + Q)) ≤ 1 := by
        rw [hsum]
        exact (na_sub _ _).trans (max_le ((na_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ (w.v.nonneg _) hm) xp)) xq)
      rw [max_eq_left hxle, max_eq_left hm, one_pow]
    · have hgt : 1 < w.v (E.T.slope P Q) := lt_of_not_ge hm
      have hrew : E.T.slope P Q ^ 2 - E.T.x P - E.T.x Q = E.T.slope P Q ^ 2 + (-(E.T.x P + E.T.x Q)) := by ring
      have hlt : w.v (-(E.T.x P + E.T.x Q)) < w.v (E.T.slope P Q ^ 2) := by
        rw [w.v.map_neg, map_pow]
        exact ((Mist.Ultra.na _ _).trans (max_le xp xq)).trans_lt (by nlinarith)
      have heq : w.v (E.T.x (P + Q)) = w.v (E.T.slope P Q) ^ 2 := by
        rw [hsum, hrew, na_add_eq_left hlt, map_pow]
      rw [heq, max_eq_right (by nlinarith), max_eq_right hgt.le]
  have hsq : (max 1 (w.v (E.T.slope P Q)) * E.rho w (P + Q)) ^ 2 = 1 := by
    calc (max 1 (w.v (E.T.slope P Q)) * E.rho w (P + Q)) ^ 2
        = E.rho w (P + Q) ^ 2 * max 1 (w.v (E.T.x (P + Q))) := by rw [hkey]; ring
      _ = 1 := E.rho_x w hn
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (E.rho_nonneg w _)) (by decide)).mp hsq
lemma jac {P} (hp : E.rho w P = 1) :
    w.v (discriminant E.a E.b) ≤
      max (w.v (3*E.T.x P^2 + E.a)) (w.v (2*E.T.y P)) ^ 2 := by
  have np : P ≠ 0 := ((E.rho_eq_one w P).mp hp).1
  obtain ⟨hx, hy⟩ := E.xy_int w hp
  rw [(E.on np).discriminant_expansion]
  have h3x : w.v (3 * E.T.x P) ≤ 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v := w.v) 3)).trans hx
  have hd : w.v (3 * E.T.x P ^ 2 + E.a) ≤ 1 := by
    refine (Mist.Ultra.na _ _).trans (max_le ?_ (na_int E.a))
    rw [map_mul, map_pow]; exact (mul_le_of_le_one_left (pow_nonneg (w.v.nonneg _) _) (by simpa using na_nat (v := w.v) 3)).trans (pow_le_one₀ (w.v.nonneg _) hx)
  have hc1 : w.v (16 * ((3 * E.T.x P) ^ 2 - 4 * (3 * E.T.x P ^ 2 + E.a))) ≤ 1 := by
    rw [map_mul]
    refine (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v := w.v) 16)).trans ((na_sub _ _).trans (max_le ?_ ?_))
    · rw [map_pow]; exact pow_le_one₀ (w.v.nonneg _) h3x
    · rw [map_mul]; exact (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v := w.v) 4)).trans hd
  have hc2 : w.v (4 * (-4 * (3 * E.T.x P) ^ 3 - 27 * E.T.y P ^ 2 + 18 * (3 * E.T.x P) * (3 * E.T.x P ^ 2 + E.a))) ≤ 1 := by
    rw [map_mul]
    refine (mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v := w.v) 4)).trans ((Mist.Ultra.na _ _).trans (max_le ((na_sub _ _).trans (max_le ?_ ?_)) ?_))
    · rw [map_mul, w.v.map_neg, map_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (w.v.nonneg _) _) (by simpa using na_nat (v := w.v) 4)).trans (pow_le_one₀ (w.v.nonneg _) h3x)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (w.v.nonneg _) _) (by simpa using na_nat (v := w.v) 27)).trans (pow_le_one₀ (w.v.nonneg _) hy)
    · rw [map_mul, map_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (w.v.nonneg _) (w.v.nonneg _)) hd).trans ((mul_le_of_le_one_left (w.v.nonneg _) (by simpa using na_nat (v := w.v) 18)).trans h3x)
  refine (Mist.Ultra.na _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (sq_nonneg _) hc1).trans (pow_le_pow_left₀ (w.v.nonneg _) (le_max_left _ _) 2)
  · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (sq_nonneg _) hc2).trans (pow_le_pow_left₀ (w.v.nonneg _) (le_max_right _ _) 2)
omit [Mist.Ultra w.v] in
private lemma xy_lower_aux (v : AbsoluteValue ℂ ℝ) [Mist.Ultra v] {a : ℤ}
    {x y X Y m} (c : Slope a x y X (-Y) m)
    (hx : v x ≤ 1) (hX : v X ≤ 1) :
    max (v (3*x^2 + a)) (v (2*y)) ≤ max 1 (v m) * max (v (x-X)) (v (y-Y)) := by
  have i1 : 3*x^2 + a = m * (y-Y) + (2*x+X)*(x-X) := by linear_combination -c.dual
  have i2 : 2*y = m*(x-X)+(y-Y) := by linear_combination -c.slope
  have h2x : v (2 * x + X) ≤ 1 := by
    refine (Mist.Ultra.na _ _).trans (max_le ?_ hX)
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (by simpa using na_nat (v := v) 2)).trans hx
  have hM : 1 ≤ max 1 (v m) := le_max_left _ _
  have hm : v m ≤ max 1 (v m) := le_max_right _ _
  rw [i1, i2]
  refine max_le ((Mist.Ultra.na _ _).trans (max_le ?_ ?_)) ((Mist.Ultra.na _ _).trans (max_le ?_ ?_))
  · rw [map_mul]; exact mul_le_mul hm (le_max_right _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · rw [map_mul]; exact mul_le_mul (h2x.trans hM) (le_max_left _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · rw [map_mul]; exact mul_le_mul hm (le_max_left _ _) (v.nonneg _) (le_trans zero_le_one hM)
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_right (v.nonneg _)) hM)
lemma xy_lower {P Q} (hp : E.rho w P = 1) (hq : E.rho w Q = 1) :
    Real.sqrt (w.v (discriminant E.a E.b)) * E.rho w (P-Q) ≤
      max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)) := by
  rw [sub_eq_add_neg P]
  rcases eq_or_ne (P + -Q) 0 with h|h
  · rw [h, rho_zero, mul_zero]; exact le_max_of_le_left (w.v.nonneg _)
  have hq' : E.rho w (-Q) = 1 := by simpa
  have c := E.chord ((E.rho_eq_one ..).mp hp).1 ((E.rho_eq_one ..).mp hq').1 h
  rw [Theta.x_neg,Theta.y_neg] at c
  have low := xy_lower_aux w.v c.toSlope (E.xy_int w hp).1 (E.xy_int w hq).1
  have hse := E.slope_exact w hp hq' h
  have hrt : Real.sqrt (w.v (discriminant E.a E.b)) ≤ max (w.v (3 * E.T.x P ^ 2 + E.a)) (w.v (2 * E.T.y P)) :=
    (Real.sqrt_le_sqrt (E.jac w hp)).trans_eq (Real.sqrt_sq (le_max_of_le_left (w.v.nonneg _)))
  calc Real.sqrt (w.v (discriminant E.a E.b)) * E.rho w (P + -Q)
      ≤ (max 1 (w.v (E.T.slope P (-Q))) * max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q))) * E.rho w (P + -Q) :=
        mul_le_mul_of_nonneg_right (hrt.trans low) (E.rho_nonneg w _)
    _ = (max 1 (w.v (E.T.slope P (-Q))) * E.rho w (P + -Q)) * max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)) := by ring
    _ = max (w.v (E.T.x P - E.T.x Q)) (w.v (E.T.y P - E.T.y Q)) := by rw [hse, one_mul]
end OAI.NumberTheory.RankCircuits.EC.Model
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
variable {p : Nat.Primes} {e : ℂ ≃+* Cp p}
namespace Model
def Fiber (E : Model) (p) := Points E.a E.b (RF p)
open Classical in
instance (E : Model) : AddCommGroup (E.Fiber p) :=
  inferInstanceAs (AddCommGroup (Points E.a E.b (RF p)))
namespace Good
variable {E : Model} (h : E.Good p) (e : ℂ ≃+* Cp p)
open Classical in
def fiber : Curve E.a E.b (RF p) (E.Fiber p) := standard.curve (h.smooth _)
end Good
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
def RF.modMap (p : Nat.Primes) : ZMod p.val →+* RF p :=
  ZMod.castHom dvd_rfl _
variable {p : Nat.Primes}
lemma RF.pow_fixed {x : RF p} :
    x ^ p.val = x ↔ ∃ c, modMap p c = x := by
  constructor
  · exact fun h ↦ (bot_le : ⊥ ≤ (modMap p).fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr h)
  · rintro ⟨c,rfl⟩
    rw [←map_pow,ZMod.pow_card]
namespace Model
abbrev Small (E : Model) (p : Nat.Primes) :=
  Points E.a E.b (ZMod p.val)
def count (E : Model) (p : Nat.Primes) := Nat.card (E.Small p)
lemma tr_count (E : Model) (p) : E.tr p = p.val + 1 - E.count p := rfl
namespace Good
variable {E : Model} (h : E.Good p)
def frob : E.Fiber p →+ E.Fiber p :=
  h.fiber.map h.fiber (frobenius _ p.val)
lemma frob_x (P) : h.fiber.x (h.frob P) = h.fiber.x P ^ p.val :=
  h.fiber.x_map ..
lemma frob_y (P) : h.fiber.y (h.frob P) = h.fiber.y P ^ p.val :=
  h.fiber.y_map ..
lemma frob_zero (P) : h.frob P = 0 ↔ P = 0 := h.fiber.map_zero_iff ..
lemma frob_fixed (P) : h.frob P = P ↔
    h.fiber.x P ^ p.val = h.fiber.x P ∧ h.fiber.y P ^ p.val = h.fiber.y P := by
  rw [←frob_x, ←frob_y]
  exact ⟨fun e ↦ by simp [e], fun ⟨x,y⟩ ↦ h.fiber.ext (h.frob_zero P) x y⟩
def small : Curve E.a E.b (ZMod p.val) (E.Small p) :=
  standard.curve (h.smooth _)
def smallMap : E.Small p →+ E.Fiber p :=
  h.small.map h.fiber (RF.modMap p)
lemma smallMap_injective : Function.Injective h.smallMap :=
  h.small.map_injective ..
lemma smallMap_range (P) : (∃ Q, h.smallMap Q = P) ↔ h.frob P = P := by
  rw [frob_fixed, RF.pow_fixed, RF.pow_fixed]
  exact h.small.mem_range ..
end Good
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
variable {p : Nat.Primes}
lemma rational_fixed {z : ℂ} (hz : ∀ g : Aut.G, g z = z) :
    ∃ q : ℚ, (q : ℂ) = z :=
  exists_of_fixed (algebraMap ℚ ℂ) (fun g _ => hz g)
lemma v_den (e : ℂ ≃+* Cp p) (q : ℚ) :
    (World.fin e).v q.den * max 1 ((World.fin e).v q) = 1 := by
  obtain ⟨a,b,h⟩ := q.isCoprime_num_den
  have k : (a:ℂ) * q.num + b * q.den = 1 := by exact_mod_cast h
  have k' : (q:ℂ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  let v := (World.fin e).v
  change v (q.den:ℂ) * max 1 (v (q:ℂ)) = 1
  have vi (z : ℤ) : v (z:ℂ) ≤ 1 := by
    change (World.fin e).v (z:ℂ) ≤ 1
    rw [World.v_int_fin]
    exact IsUltrametricDist.norm_intCast_le_one _ z
  have hn := vi q.num
  have hd : v (q.den:ℂ) ≤ 1 := by
    change (World.fin e).v (q.den:ℂ) ≤ 1
    rw [World.v_nat_fin]
    exact IsUltrametricDist.norm_natCast_le_one _ q.den
  have hm : v (q:ℂ) * v (q.den:ℂ) = v (q.num:ℂ) := by
    have h := congrArg v k'
    rw [map_mul] at h
    exact h
  have hmax : max (v (q.num:ℂ)) (v (q.den:ℂ)) = 1 := by
    apply le_antisymm (max_le hn hd)
    calc
      1 = v ((a:ℂ)*q.num + b*q.den) := by rw [k,map_one]
      _ ≤ max (v ((a:ℂ)*q.num)) (v ((b:ℂ)*q.den)) := by
        simpa only [World.loss_fin,one_mul] using
          (World.fin e).v_add ((a:ℂ)*q.num) ((b:ℂ)*q.den)
      _ = max (v (a:ℂ)*v (q.num:ℂ)) (v (b:ℂ)*v (q.den:ℂ)) := by rw [map_mul,map_mul]
      _ ≤ _ := max_le_max
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (vi a) (v.nonneg (q.num:ℂ)))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (vi b) (v.nonneg (q.den:ℂ)))
  rcases le_total (v (q:ℂ)) 1 with hq|hq
  · rw [max_eq_left hq,mul_one]
    have hND : v (q.num:ℂ) ≤ v (q.den:ℂ) := by
      rw [←hm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (v.nonneg (q.den:ℂ))
    simpa only [max_eq_right hND] using hmax
  · rw [max_eq_right hq,mul_comm,hm]
    have hDN : v (q.den:ℂ) ≤ v (q.num:ℂ) := by
      rw [←hm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (v.nonneg (q.den:ℂ))
    simpa only [max_eq_left hDN] using hmax
def boundedRats (C : ℝ) : Set ℂ :=
  {z | (∀ g : Aut.G, g z = z) ∧
    (∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p, (World.fin e).v z ≤ 1) ∧
    (World.inf 1).v z ≤ C}
lemma nonempty_ringEquiv_Cp (p : Nat.Primes) : Nonempty (ℂ ≃+* Cp p) := inferInstance
lemma finite_boundedRats (C) : (boundedRats C).Finite := by
  obtain ⟨n,hn⟩ := exists_int_gt C
  refine ((Set.finite_Icc (-n) n).image Int.cast).subset ?_
  rintro z ⟨fixed,pad,arch⟩
  obtain ⟨q,rfl⟩ := rational_fixed fixed
  have d : q.den = 1 := by
    by_contra ne
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨e⟩ := nonempty_ringEquiv_Cp ⟨p,hp⟩
    have h := v_den e q
    erw [max_eq_left (pad _ e),mul_one,World.v_nat_unit] at h
    exact h dvd
  have m : (q.num : ℂ) = q := by exact_mod_cast (q.den_eq_one_iff.mp d)
  refine ⟨q.num, ?_, m⟩
  rw [← m,World.inf_int] at arch
  exact abs_le.mp (by exact_mod_cast arch.trans hn.le)
namespace Model
def Rational (E : Model) (P : Pt) : Prop :=
  ∀ g, E.auto g P = P
namespace Rational
variable {E : Model} {P : Pt}
lemma nsmul (h : E.Rational P) (n : ℕ) : E.Rational (n • P) :=
  fun g => by rw [map_nsmul,h]
lemma coords (h : E.Rational P) :
    ∃ x y : ℚ, (x:ℂ) = E.T.x P ∧ (y:ℂ) = E.T.y P := by
  obtain ⟨x,hx⟩ := rational_fixed (z:=E.T.x P) (fun _ => by rw [← E.auto_x,h])
  obtain ⟨y,hy⟩ := rational_fixed (z:=E.T.y P) (fun _ => by rw [← E.auto_y,h])
  exact ⟨x,y,hx,hy⟩
lemma denominator (h : E.Rational P) (ne : P ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ (∀ g : Aut.G, g d = d) ∧
      ∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p, (World.fin e).v d = E.rho (.fin e) P := by
  obtain ⟨x,y,hx,hy⟩ := h.coords
  refine ⟨(y.den : ℂ) / x.den, by simp, by simp, ?_⟩
  intro p e
  have a := v_den e x
  have b := v_den e y
  rw [hx] at a
  rw [hy] at b
  have hxpos : 0 < max 1 ((World.fin e).v (E.T.x P)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hypos : 0 < max 1 ((World.fin e).v (E.T.y P)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have ha := mul_right_cancel₀ hxpos.ne' (a.trans (E.rho_x (.fin e) ne).symm)
  have hb := mul_right_cancel₀ hypos.ne' (b.trans (E.rho_y (.fin e) ne).symm)
  rw [map_div₀,hb,ha]
  have rpos := E.rho_pos (.fin e) ne
  field_simp [rpos.ne'] <;> ring
lemma rho_lt (h : E.Rational P) {e : ℂ ≃+* Cp p}
    (he : E.rho (.fin e) P < 1) (f : ℂ ≃+* Cp p) : E.rho (.fin f) P < 1 := by
  obtain ⟨x,_,hx,_⟩ := h.coords
  refine (E.rho_le_one ..).lt_of_ne ?_
  have hh := he.ne
  rw [Ne, rho_eq_one, ← hx, World.v_rat_fin] at hh ⊢
  exact hh
lemma disk (h : E.Rational P) (p : Nat.Primes) :
    ∃ n : ℕ, 0 < n ∧ ∀ e : ℂ ≃+* Cp p, E.rho (.fin e) (n • P) < 1 := by
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  let Q (n : ℕ) := (n+1) • P
  by_cases H : ∃ n, E.rho (.fin e) (Q n) < 1
  · obtain ⟨n,hn⟩ := H
    exact ⟨n+1,n.succ_pos,(h.nsmul _).rho_lt hn⟩
  have unit (n) : E.rho (.fin e) (Q n) = 1 :=
    (E.rho_le_one ..).antisymm (not_lt.mp fun lt => H ⟨_,lt⟩)
  have rat (n) : E.Rational (Q n) := h.nsmul _
  choose x y hx hy using fun n => (rat n).coords
  let z n : ℚ_[p.val] × ℚ_[p.val] := (x n, y n)
  have bd (n) : z n ∈ Metric.closedBall 0 1 := by
    have k := E.xy_int _ (unit n)
    rw [← hx,← hy,World.v_rat_fin,World.v_rat_fin] at k
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le k.1 k.2
  have pos : 0 < Real.sqrt ((World.fin e).v (discriminant E.a E.b)) :=
    Real.sqrt_pos.mpr ((World.fin e).v.pos (by exact_mod_cast E.disc_ne))
  obtain ⟨_,_,f,hf,hz⟩ := (isCompact_closedBall ..).tendsto_subseq bd
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq _ pos
  obtain ⟨m,n,mn,d⟩ : ∃ m n, m < n ∧ dist (z n) (z m) <
      Real.sqrt ((World.fin e).v (discriminant E.a E.b)) :=
    ⟨_,_,hf (Nat.lt_succ_self k),hk _ (Nat.le_succ _) _ le_rfl⟩
  have lo := E.xy_lower _ (unit n) (unit m)
  rw [← hx,← hx,← hy,← hy,← Rat.cast_sub,← Rat.cast_sub,
    World.v_rat_fin,World.v_rat_fin,Rat.cast_sub,Rat.cast_sub] at lo
  rw [dist_eq_norm,Prod.norm_def] at d
  have lt := lo.trans_lt d
  refine ⟨(n+1)-(m+1), by omega, (h.nsmul _).rho_lt (e:=e) ?_⟩
  rw [sub_nsmul _ (by omega), ← sub_eq_add_neg]
  exact (mul_lt_iff_lt_one_right pos).mp lt
end Rational
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
