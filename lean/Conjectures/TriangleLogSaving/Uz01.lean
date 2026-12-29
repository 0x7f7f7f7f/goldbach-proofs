import Mathlib
import Conjectures.TriangleLogSaving.Uz01.Bridge
import Conjectures.TriangleLogSaving.Uz01.Raw
import Conjectures.TriangleLogSaving.Uz01.Select
import Conjectures.TriangleLogSaving.Uz01.Stability
import Conjectures.TriangleLogSaving.Uz01.Reconstruct


theorem Conjectures.TriangleLogSaving.Uz01 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
let mom := fun j (f : ℝ → ℝ) => ∫ x : ℝ, x^(2*(j:ℕ))*f x
let away := fun (M : Finset ℕ) (f : ℝ → ℝ) =>
 ∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = 0
∀ r : ℕ, ∃ C : ℝ, 1 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
∃ M : Finset ℕ, M.card = r+1 ∧
 (∀ n ∈ M, 1 ≤ n ∧ (N:ℝ)/(C*Real.log N) ≤ n ∧ (n:ℝ) ≤ C*N*Real.log N) ∧
 (∀ a : ℕ → ℝ, ∃ h, ker h ∧ away M h ∧ ∀ n ∈ M, h (node n) = a n) ∧
 (∀ h, ker h → away M h →
  Real.sqrt (∑ n ∈ M, (h (node n))^2) ≤
  C*N*(Real.log N)^r*Real.sqrt (∑ i ∈ Finset.range (r+1), (mom i h)^2))) := by
  classical
  intro zero J vanish sym reg ker node mom away r
  obtain ⟨D,K,hD,hK,he⟩ := UzMain.dual_bound r
  let C := D + ((r:ℝ)+1)^2 * K
  have hl : D ≤ C := le_add_of_nonneg_right (by positivity)
  have hr : ((r:ℝ)+1)^2 * K ≤ C := le_add_of_nonneg_left (by linarith)
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.1 (he.and UzMain.big_log)
  refine ⟨C,hD.trans_le hl,max 3 N₀,le_max_left _ _,?_⟩
  intro N hN
  obtain ⟨hL,hR⟩ := max_le_iff.mp hN
  obtain ⟨h,hlg⟩ := hN₀ N hR
  have hp : 1 ≤ N := by omega
  have hp' : 0 < (N:ℝ) := by exact_mod_cast hp
  have hlog : 0 < Real.log N := by linarith
  have hd : 0 < D := by linarith
  have H := UzPick.pick r (UzMain.window D N) (UzMain.targets r)
    (K*N*(Real.log N)^r) (by positivity) h
  obtain ⟨M,hs,hc,hw⟩ := H
  have mem (n : ℕ) (hn : n ∈ M) := (UzMain.inside D hD N hp n).mp (hs hn)
  refine ⟨M,hc,?_,?_⟩
  · intro n hn
    obtain ⟨h₁,h₂,h₃⟩ := mem n hn
    refine ⟨h₁,le_trans ?_ h₂,le_trans h₃ ?_⟩
    · exact div_le_div_of_nonneg_left hp'.le (by positivity)
        (mul_le_mul_of_nonneg_right hl hlog.le)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp'.le) hlog.le
  · apply UzTestEnd.recover r M (fun n hn => (mem n hn).1) (C*N*(Real.log N)^r)
    intro y
    refine (hw y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [←mul_assoc, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hp'.le) (by positivity)
