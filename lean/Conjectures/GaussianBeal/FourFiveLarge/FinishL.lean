import Conjectures.GaussianBeal.FourFiveLarge.RL0
import Conjectures.GaussianBeal.FourFiveLarge.RL1
import Conjectures.GaussianBeal.FourFiveLarge.RL2
import Conjectures.GaussianBeal.FourFiveLarge.RL3
import Conjectures.GaussianBeal.FourFiveLarge.RL4
import Conjectures.GaussianBeal.FourFiveLarge.RL5
import Conjectures.GaussianBeal.FourFiveLarge.RL6

namespace G45Large.Box

def cap (r : Nat) : Nat :=
  match r with
  | 11 => 658
  | 13 => 242
  | 17 => 66
  | 19 => 42
  | 23 => 22
  | 29 => 11
  | 31 => 10
  | 37 => 6
  | 41 => 5
  | 43 => 5
  | 47 => 4
  | 53 => 3
  | 59 => 3
  | 61 => 3
  | 67 => 2
  | 71 => 2
  | 73 => 2
  | 79 => 2
  | 83 => 2
  | 89 => 2
  | 97 => 2
  | 101 => 2
  | _ => 2

def allL : List (Nat × Nat × Nat) := rowsL0 ++ (rowsL1 ++ (rowsL2 ++ (rowsL3 ++ (rowsL4 ++ (rowsL5 ++ (rowsL6 ++ ([])))))))

theorem allRows : ∀ t ∈ allL, RowGood t :=
  combineRows rowsOKL0 (combineRows rowsOKL1 (combineRows rowsOKL2 (combineRows rowsOKL3 (combineRows rowsOKL4 (combineRows rowsOKL5 (combineRows rowsOKL6 (combineRows0)))))))

def check (r : Nat) : Bool :=
  if 11 ≤ r ∧ Nat.Prime r then
    decide (2^103 ≤ (cap r + 1)^r) &&
    G33.spanB (fun x => if ((x:ℤ)-163)^2 ≤ (cap r:ℤ) then
      allL.contains (r,cap r,x) else true) 0 327
  else true

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem coverage : G33.spanB check 0 103 = true := by decide +kernel

end G45Large.Box

open G45Large.Box in
theorem G45Large.reject {r : ℕ} {a b c : GaussianInt} (hr : 11 ≤ r) (pr : r.Prime)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (capB : b.norm.natAbs ^ 5 < 2^103) (capC : c.norm.natAbs ^ r < 2^103) :
    a ^ 4 + b ^ 5 ≠ c ^ r := by
  have bsmall : b.norm.natAbs ≤ 1825676 := by
    by_contra bad
    exact (not_lt.mpr ((by decide : (2:ℕ)^103 ≤ 1825677^5).trans
      (Nat.pow_le_pow_left (by omega) 5))) capB
  have rsmall : r < 103 := by
    by_contra bad
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 103 ≤ r by omega)).trans
      (Nat.pow_le_pow_left hc r))) capC
  have h := G33.readSpan coverage (Nat.zero_le r) (by omega)
  rw [check, if_pos ⟨hr,pr⟩, Bool.and_eq_true, decide_eq_true_eq] at h
  have csmall : c.norm.natAbs ≤ cap r := by
    by_contra bad
    exact (not_lt.mpr (h.1.trans (Nat.pow_le_pow_left (by omega) r))) capC
  have cm : (cap r : ℤ) ≤ 26880 := by unfold cap; split <;> norm_num
  have hnorm : c.re ^ 2 + c.im ^ 2 ≤ (cap r:ℤ) := by
    have hn : c.norm = c.re^2 + c.im^2 := by rw [Zsqrtd.norm_def]; ring
    omega
  have hbnd : -163 ≤ c.re ∧ c.re ≤ 163 ∧ -163 ≤ c.im ∧ c.im ≤ 163 := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg c.re,sq_nonneg c.im]
  let x := (c.re+163).toNat
  let y := (c.im+163).toNat
  have hx : c.re = (x:ℤ)-163 := by unfold x; omega
  have hy : c.im = (y:ℤ)-163 := by unfold y; omega
  have hx2 : ((x:ℤ)-163)^2 ≤ (cap r:ℤ) := by rw [← hx]; nlinarith [sq_nonneg c.im]
  have hrow := G33.readSpan h.2 (Nat.zero_le x) (by unfold x; omega)
  rw [if_pos hx2] at hrow
  have H := allRows _ (List.mem_of_elem_eq_true hrow)
  change ∀ y : Nat, G45Large.Box.size x y ≤ (cap r:ℤ) → Good r x y at H
  exact H y (by unfold G45Large.Box.size; rw [← hx,← hy]; exact hnorm) a b c hx hy hc bc bsmall
