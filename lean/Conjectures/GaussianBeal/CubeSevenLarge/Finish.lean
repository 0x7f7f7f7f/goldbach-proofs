import Conjectures.GaussianBeal.CubeSevenLarge.Height
import Conjectures.GaussianBeal.CubeSevenLarge.R0
import Conjectures.GaussianBeal.CubeSevenLarge.R1
import Conjectures.GaussianBeal.CubeSevenLarge.R2
import Conjectures.GaussianBeal.CubeSevenLarge.R3
import Conjectures.GaussianBeal.CubeSevenLarge.R4
import Conjectures.GaussianBeal.CubeSevenLarge.R5
import Conjectures.GaussianBeal.CubeSevenLarge.R6
import Conjectures.GaussianBeal.CubeSevenLarge.R7
import Conjectures.GaussianBeal.CubeSevenLarge.R8
import Conjectures.GaussianBeal.CubeSevenLarge.R9
import Conjectures.GaussianBeal.CubeSevenLarge.R10
import Conjectures.GaussianBeal.CubeSevenLarge.R11
import Conjectures.GaussianBeal.CubeSevenLarge.R12
import Conjectures.GaussianBeal.CubeSevenLarge.R13
import Conjectures.GaussianBeal.CubeSevenLarge.R14
import Conjectures.GaussianBeal.CubeSevenLarge.R15
import Conjectures.GaussianBeal.CubeSevenLarge.R16
import Conjectures.GaussianBeal.CubeSevenLarge.R17
import Conjectures.GaussianBeal.CubeSevenLarge.R18
import Conjectures.GaussianBeal.CubeSevenLarge.R19
import Conjectures.GaussianBeal.CubeSevenLarge.R20
import Conjectures.GaussianBeal.CubeSevenLarge.R21
import Conjectures.GaussianBeal.CubeSevenLarge.R22
import Conjectures.GaussianBeal.CubeSevenLarge.R23
import Conjectures.GaussianBeal.CubeSevenLarge.R24
import Conjectures.GaussianBeal.CubeSevenLarge.R25
import Conjectures.GaussianBeal.CubeSevenLarge.R26
import Conjectures.GaussianBeal.CubeSevenLarge.R27

namespace GCL

def rowList : List (Nat × Nat) :=
  rowList0 ++ (rowList1 ++ (rowList2 ++ (rowList3 ++ (rowList4 ++ (rowList5 ++ (rowList6 ++ (rowList7 ++ (rowList8 ++ (rowList9 ++ (rowList10 ++ (rowList11 ++ (rowList12 ++ (rowList13 ++ (rowList14 ++ (rowList15 ++ (rowList16 ++ (rowList17 ++ (rowList18 ++ (rowList19 ++ (rowList20 ++ (rowList21 ++ (rowList22 ++ (rowList23 ++ (rowList24 ++ (rowList25 ++ (rowList26 ++ (rowList27 ++ ([]))))))))))))))))))))))))))))

theorem allRows : ∀ t ∈ rowList, RowGood t :=
  GCL.fa rowsOK0 (GCL.fa rowsOK1 (GCL.fa rowsOK2 (GCL.fa rowsOK3 (GCL.fa rowsOK4 (GCL.fa rowsOK5 (GCL.fa rowsOK6 (GCL.fa rowsOK7 (GCL.fa rowsOK8 (GCL.fa rowsOK9 (GCL.fa rowsOK10 (GCL.fa rowsOK11 (GCL.fa rowsOK12 (GCL.fa rowsOK13 (GCL.fa rowsOK14 (GCL.fa rowsOK15 (GCL.fa rowsOK16 (GCL.fa rowsOK17 (GCL.fa rowsOK18 (GCL.fa rowsOK19 (GCL.fa rowsOK20 (GCL.fa rowsOK21 (GCL.fa rowsOK22 (GCL.fa rowsOK23 (GCL.fa rowsOK24 (GCL.fa rowsOK25 (GCL.fa rowsOK26 (GCL.fa rowsOK27 (GCL.fa0))))))))))))))))))))))))))))


def complete (r : Nat) : Bool :=
  !Dual.eligible r || (decide (2^137 ≤ (cap r + 1)^r) &&
    decide (cap r < (rad r + 1) * (rad r + 1)) &&
    Dual.spanB (fun x => rowList.contains (r, x)) 1 (rad r))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem verified : Dual.spanB complete 0 137 = true := by decide +kernel

open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem reject {a b c : G} {r : Nat} (hr : 11 ≤ r) (pr : r.Prime)
    (s : Solution a b c 3 7 r) (hsec : 0 ≤ c.im ∧ c.im ≤ c.re) : False := by
  obtain ⟨hc,hb⟩ := GCLHeight.bound hr pr (Dual.swapPair s)
  have tr := Dual.exponent_lt s.hc hc
  have hn := Dual.readSpan verified (Nat.zero_le r) tr
  simp only [complete,Dual.isEligible pr hr,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at hn
  obtain ⟨⟨hk,ht⟩,hs⟩ := hn
  have capC : N c ≤ cap r := by
    by_contra! bad
    exact (Nat.not_le_of_lt hc) (hk.trans (Nat.pow_le_pow_left bad r))
  have capB : N b ≤ 1825676 := by
    by_contra! bad
    exact (Nat.not_le_of_lt hb) ((by decide : 2^137 ≤ (1825677:Nat)^7).trans
      (Nat.pow_le_pow_left bad 7))
  have clo := s.hc
  have hre : 0 ≤ c.re := hsec.1.trans hsec.2
  obtain ⟨x,hx⟩ := Int.eq_ofNat_of_zero_le hre
  obtain ⟨y,hy⟩ := Int.eq_ofNat_of_zero_le hsec.1
  have hxy : y ≤ x := by omega
  have nc : N c = x*x + y*y := by
    unfold N
    rw [GaussianInt.natAbs_norm_eq, hx, hy]
    simp
  rw [nc] at capC clo
  have hx1 : 1 ≤ x := by
    by_contra! bad
    have he : x = 0 := by omega
    have hf : y = 0 := by omega
    rw [he,hf] at clo
    norm_num at clo
  have hx2 : x < 1 + rad r := by
    by_contra! bad
    have hge : rad r + 1 ≤ x := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  have mem := Dual.readSpan hs hx1 hx2
  exact allRows (r,x) (List.mem_of_elem_eq_true mem) y hxy clo capC
    a b c hx hy s.hc s.bc capB s.eqn
end GCL
