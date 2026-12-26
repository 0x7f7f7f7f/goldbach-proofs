import Conjectures.Bsd.ClosureDotPort02.EcKeelsonHChamberCore
import Conjectures.Bsd.ClosureDotPort02.AssemblyParam
import Conjectures.Goldbach.BsdClosureExportArithEnv

/- SPDX-License-Identifier: Apache-2.0
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RankCircuits/SPD/Charge, Assembly/HParam, MW/Wheel/Ring,
   MW/Wheel/Spin and MW/Breeze/Coupons. Only ordinary quantities here.
   The price identities hold for every finite marker type with the specified
   cardinality and in particular for Fin e.r. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Real (exp)

namespace Panel
variable {n : Type*} [Fintype n] [DecidableEq n]

def charge (p : Panel n) : ℝ := exp p.a * p.c.mat.trace

omit [DecidableEq n] in
theorem charge_mk (a b : ℝ) (c : SPD n) :
    (mk a b c).charge = exp a * c.mat.trace := rfl

theorem charge_sum (p : Panel n) :
    p.charge = ∑ i, p.swap.price (Pi.single i 1) := by
  simp [charge, swap, price, Matrix.trace, Finset.mul_sum]

theorem charge_nonneg (p : Panel n) : 0 ≤ p.charge := by
  rw [charge_sum]
  exact Finset.sum_nonneg fun _ _ => price_nonneg ..

theorem charge_pos [Nonempty n] (p : Panel n) : 0 < p.charge := by
  rw [charge_sum]
  exact Finset.sum_pos (fun _ _ => price_pos _ (by simp)) Finset.univ_nonempty

@[simp] theorem charge_zero : (0 : Panel n).charge = Fintype.card n := by simp [charge]

theorem charge_diag (a b : ℝ) (x : n → ℝ) : (diag a b x).charge = exp a * ∑ i, exp (x i) := by
  simp [charge, SPD.mat_diagE]

theorem charge_const (a b c : ℝ) :
    (diag a b (fun _ : n => c)).charge = Fintype.card n * exp (a+c) := by
  simp [charge_diag, Real.exp_add, mul_left_comm]
end Panel

namespace Assembly.Param
variable (n : Type*) [Fintype n] [DecidableEq n]

def panel (p : Param) : Panel n := ⟨p.h,p.v,SPD.diagE (fun _ => p.c)⟩

omit [Fintype n] in
lemma panel_shear (p : Param) (k : ℝ) : (p.shear k).panel n = p.panel n := rfl

lemma dsq_chamber (p q : Param) :
    ((p.panel n).chamber p.θ).dsq ((q.panel n).chamber q.θ) =
    dsq (Fintype.card n) p q := by
  simp [Panel.chamber,panel,Chamber.dsq,dsq,row,SPD.dsq_diagE]
  ring

end Assembly.Param

namespace MW.Palette
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def scalar (a b c : ℝ) : Panel ι := Panel.diag a b (fun _ => c)

def spin (a b c t : ℝ) : Panel ι := scalar a (b+t*Fintype.card ι) (c+2*t)

end MW.Palette
end OAI.NumberTheory.RankCircuits

namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV

open OAI.NumberTheory.RankCircuits Assembly Assembly.Param
open Real (exp)
variable (ι : Type) [Fintype ι] [DecidableEq ι] {r : ℝ}

omit [Fintype ι] in
theorem panel_diagonal (p : Param) : (p.panel ι).Diagonal := ⟨_, rfl⟩

theorem full_L_card (card : (Fintype.card ι : ℝ) = r) (p : Param) :
    L r p = p.θ^2 * (p.panel ι).swap.charge := by
  change _ = _ * (Panel.diag (n := ι) p.v p.h (fun _ => p.c)).charge
  rw [Panel.charge_const, card, L]
  ring

theorem spin_card (card : (Fintype.card ι : ℝ) = r) (hr : 0 < r) (p : Param) (t : ℝ) :
    MW.Palette.spin p.h p.v p.c (t/r) = (step r p t).panel ι := by
  rw [MW.Palette.spin, card, div_mul_cancel₀ _ hr.ne', ← mul_div_assoc]
  rfl

/-- Simultaneous conversion of the two coefficients in MW.Wheel.Spin.ray. -/
theorem ray_prices (hr : 0 < r) (p : Param) (t : ℝ) (ht : 0 < t) :
    p.θ^2 * exp (p.v+p.c) / (2*(t/r)) = L r p / (2*t) ∧
    p.θ^2 * exp (p.v+p.c) * r * (1+(r+2)*(t/r)/2) =
      L r p * (1 + b r*t/2) := by
  unfold L b
  constructor <;> field_simp <;> ring

theorem breeze_prices (e : SeedEc.Env) (p : Param) (t : ℝ) (ht : 0 < t) :
    let r := (e.r : ℝ)
    (p.panel (Fin e.r)).Diagonal ∧
    L r p = p.θ^2 * (p.panel (Fin e.r)).swap.charge ∧
    MW.Palette.spin p.h p.v p.c (t/r) = (step r p t).panel (Fin e.r) ∧
    p.θ^2 * exp (p.v+p.c) / (2*(t/r)) = L r p / (2*t) ∧
    p.θ^2 * exp (p.v+p.c) * r * (1+(r+2)*(t/r)/2) =
      L r p * (1 + b r*t/2) := by
  have pos : 0 < (e.r : ℝ) := by exact_mod_cast e.r_pos
  have card : (Fintype.card (Fin e.r) : ℝ) = e.r := by rw [Fintype.card_fin]
  exact ⟨panel_diagonal _ _, full_L_card _ card _, spin_card _ card pos _ _, ray_prices pos p t ht⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
