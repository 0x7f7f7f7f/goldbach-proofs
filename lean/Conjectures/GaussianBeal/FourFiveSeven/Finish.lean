import Conjectures.GaussianBeal.FourFiveSeven.RS0
import Conjectures.GaussianBeal.FourFiveSeven.RS1
import Conjectures.GaussianBeal.FourFiveSeven.RS2
import Conjectures.GaussianBeal.FourFiveSeven.RS3
import Conjectures.GaussianBeal.FourFiveSeven.RS4
import Conjectures.GaussianBeal.FourFiveSeven.RS5
import Conjectures.GaussianBeal.FourFiveSeven.RS6
import Conjectures.GaussianBeal.FourFiveSeven.RS7
import Conjectures.GaussianBeal.FourFiveSeven.RS8
import Conjectures.GaussianBeal.FourFiveSeven.RS9
import Conjectures.GaussianBeal.FourFiveSeven.RS10
import Conjectures.GaussianBeal.FourFiveSeven.RS11
import Conjectures.GaussianBeal.FourFiveSeven.RS12
import Conjectures.GaussianBeal.FourFiveSeven.RS13
import Conjectures.GaussianBeal.FourFiveSeven.RS14
import Conjectures.GaussianBeal.FourFiveSeven.RS15
import Conjectures.GaussianBeal.FourFiveSeven.RS16
import Conjectures.GaussianBeal.FourFiveSeven.RS17
import Conjectures.GaussianBeal.FourFiveSeven.RS18
import Conjectures.GaussianBeal.FourFiveSeven.RS19
import Conjectures.GaussianBeal.FourFiveSeven.RS20
import Conjectures.GaussianBeal.FourFiveSeven.RS21
import Conjectures.GaussianBeal.FourFiveSeven.RS22
import Conjectures.GaussianBeal.FourFiveSeven.RS23
import Conjectures.GaussianBeal.FourFiveSeven.RS24
import Conjectures.GaussianBeal.FourFiveSeven.RS25
import Conjectures.GaussianBeal.FourFiveSeven.RS26
import Conjectures.GaussianBeal.FourFiveSeven.RS27
import Conjectures.GaussianBeal.FourFiveSeven.RS28
import Conjectures.GaussianBeal.FourFiveSeven.RS29
import Conjectures.GaussianBeal.FourFiveSeven.RS30
import Conjectures.GaussianBeal.FourFiveSeven.RS31
import Conjectures.GaussianBeal.FourFiveSeven.RS32
import Conjectures.GaussianBeal.FourFiveSeven.RS33
import Conjectures.GaussianBeal.FourFiveSeven.RS34

namespace G45.Box

def cap (r : Nat) : Nat :=
  match r with
  | 7 => 26880
  | _ => 2

def allL : List (Nat × Nat × Nat) := rowsS0 ++ (rowsS1 ++ (rowsS2 ++ (rowsS3 ++ (rowsS4 ++ (rowsS5 ++ (rowsS6 ++ (rowsS7 ++ (rowsS8 ++ (rowsS9 ++ (rowsS10 ++ (rowsS11 ++ (rowsS12 ++ (rowsS13 ++ (rowsS14 ++ (rowsS15 ++ (rowsS16 ++ (rowsS17 ++ (rowsS18 ++ (rowsS19 ++ (rowsS20 ++ (rowsS21 ++ (rowsS22 ++ (rowsS23 ++ (rowsS24 ++ (rowsS25 ++ (rowsS26 ++ (rowsS27 ++ (rowsS28 ++ (rowsS29 ++ (rowsS30 ++ (rowsS31 ++ (rowsS32 ++ (rowsS33 ++ (rowsS34 ++ ([])))))))))))))))))))))))))))))))))))

theorem allRows : ∀ t ∈ allL, RowGood t :=
  combineRows rowsOKS0 (combineRows rowsOKS1 (combineRows rowsOKS2 (combineRows rowsOKS3 (combineRows rowsOKS4 (combineRows rowsOKS5 (combineRows rowsOKS6 (combineRows rowsOKS7 (combineRows rowsOKS8 (combineRows rowsOKS9 (combineRows rowsOKS10 (combineRows rowsOKS11 (combineRows rowsOKS12 (combineRows rowsOKS13 (combineRows rowsOKS14 (combineRows rowsOKS15 (combineRows rowsOKS16 (combineRows rowsOKS17 (combineRows rowsOKS18 (combineRows rowsOKS19 (combineRows rowsOKS20 (combineRows rowsOKS21 (combineRows rowsOKS22 (combineRows rowsOKS23 (combineRows rowsOKS24 (combineRows rowsOKS25 (combineRows rowsOKS26 (combineRows rowsOKS27 (combineRows rowsOKS28 (combineRows rowsOKS29 (combineRows rowsOKS30 (combineRows rowsOKS31 (combineRows rowsOKS32 (combineRows rowsOKS33 (combineRows rowsOKS34 (combineRows0)))))))))))))))))))))))))))))))))))

def check (r : Nat) : Bool :=
  if r = 7 ∧ Nat.Prime r then
    decide (2^103 ≤ (cap r + 1)^r) &&
    G33.spanB (fun x => if ((x:ℤ)-163)^2 ≤ (cap r:ℤ) then
      allL.contains (r,cap r,x) else true) 0 327
  else true

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem coverage : G33.spanB check 0 103 = true := by decide +kernel

end G45.Box

open G45.Box in
theorem G45.reject {r : ℕ} {a b c : GaussianInt} (hr : r = 7) (pr : r.Prime)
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
  change ∀ y : Nat, G45.Box.size x y ≤ (cap r:ℤ) → Good r x y at H
  exact H y (by unfold G45.Box.size; rw [← hx,← hy]; exact hnorm) a b c hx hy hc bc bsmall
