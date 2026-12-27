import Conjectures.GaussianBeal.CubeSevenSeven.Height
import Conjectures.GaussianBeal.CubeSevenSeven.R0
import Conjectures.GaussianBeal.CubeSevenSeven.R1
import Conjectures.GaussianBeal.CubeSevenSeven.R2
import Conjectures.GaussianBeal.CubeSevenSeven.R3
import Conjectures.GaussianBeal.CubeSevenSeven.R4
import Conjectures.GaussianBeal.CubeSevenSeven.R5
import Conjectures.GaussianBeal.CubeSevenSeven.R6
import Conjectures.GaussianBeal.CubeSevenSeven.R7
import Conjectures.GaussianBeal.CubeSevenSeven.R8
import Conjectures.GaussianBeal.CubeSevenSeven.R9
import Conjectures.GaussianBeal.CubeSevenSeven.R10
import Conjectures.GaussianBeal.CubeSevenSeven.R11
import Conjectures.GaussianBeal.CubeSevenSeven.R12
import Conjectures.GaussianBeal.CubeSevenSeven.R13
import Conjectures.GaussianBeal.CubeSevenSeven.R14
import Conjectures.GaussianBeal.CubeSevenSeven.R15
import Conjectures.GaussianBeal.CubeSevenSeven.R16
import Conjectures.GaussianBeal.CubeSevenSeven.R17
import Conjectures.GaussianBeal.CubeSevenSeven.R18
import Conjectures.GaussianBeal.CubeSevenSeven.R19
import Conjectures.GaussianBeal.CubeSevenSeven.R20
import Conjectures.GaussianBeal.CubeSevenSeven.R21
import Conjectures.GaussianBeal.CubeSevenSeven.R22
import Conjectures.GaussianBeal.CubeSevenSeven.R23
import Conjectures.GaussianBeal.CubeSevenSeven.R24
import Conjectures.GaussianBeal.CubeSevenSeven.R25
import Conjectures.GaussianBeal.CubeSevenSeven.R26
import Conjectures.GaussianBeal.CubeSevenSeven.R27
import Conjectures.GaussianBeal.CubeSevenSeven.R28
import Conjectures.GaussianBeal.CubeSevenSeven.R29
import Conjectures.GaussianBeal.CubeSevenSeven.R30
import Conjectures.GaussianBeal.CubeSevenSeven.R31
import Conjectures.GaussianBeal.CubeSevenSeven.R32
import Conjectures.GaussianBeal.CubeSevenSeven.R33
import Conjectures.GaussianBeal.CubeSevenSeven.R34
import Conjectures.GaussianBeal.CubeSevenSeven.R35
import Conjectures.GaussianBeal.CubeSevenSeven.R36
import Conjectures.GaussianBeal.CubeSevenSeven.R37
import Conjectures.GaussianBeal.CubeSevenSeven.R38
import Conjectures.GaussianBeal.CubeSevenSeven.R39
import Conjectures.GaussianBeal.CubeSevenSeven.R40
import Conjectures.GaussianBeal.CubeSevenSeven.R41
import Conjectures.GaussianBeal.CubeSevenSeven.R42
import Conjectures.GaussianBeal.CubeSevenSeven.R43
import Conjectures.GaussianBeal.CubeSevenSeven.R44
import Conjectures.GaussianBeal.CubeSevenSeven.R45
import Conjectures.GaussianBeal.CubeSevenSeven.R46
import Conjectures.GaussianBeal.CubeSevenSeven.R47
import Conjectures.GaussianBeal.CubeSevenSeven.R48
import Conjectures.GaussianBeal.CubeSevenSeven.R49
import Conjectures.GaussianBeal.CubeSevenSeven.R50
import Conjectures.GaussianBeal.CubeSevenSeven.R51
import Conjectures.GaussianBeal.CubeSevenSeven.R52
import Conjectures.GaussianBeal.CubeSevenSeven.R53
import Conjectures.GaussianBeal.CubeSevenSeven.R54
import Conjectures.GaussianBeal.CubeSevenSeven.R55

namespace G377

def rowList : List Nat :=
  rowList0 ++ (rowList1 ++ (rowList2 ++ (rowList3 ++ (rowList4 ++ (rowList5 ++ (rowList6 ++ (rowList7 ++ (rowList8 ++ (rowList9 ++ (rowList10 ++ (rowList11 ++ (rowList12 ++ (rowList13 ++ (rowList14 ++ (rowList15 ++ (rowList16 ++ (rowList17 ++ (rowList18 ++ (rowList19 ++ (rowList20 ++ (rowList21 ++ (rowList22 ++ (rowList23 ++ (rowList24 ++ (rowList25 ++ (rowList26 ++ (rowList27 ++ (rowList28 ++ (rowList29 ++ (rowList30 ++ (rowList31 ++ (rowList32 ++ (rowList33 ++ (rowList34 ++ (rowList35 ++ (rowList36 ++ (rowList37 ++ (rowList38 ++ (rowList39 ++ (rowList40 ++ (rowList41 ++ (rowList42 ++ (rowList43 ++ (rowList44 ++ (rowList45 ++ (rowList46 ++ (rowList47 ++ (rowList48 ++ (rowList49 ++ (rowList50 ++ (rowList51 ++ (rowList52 ++ (rowList53 ++ (rowList54 ++ (rowList55)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem allRows : ∀ t ∈ rowList, RowGood t :=
  QSI.fa rowsOK0 (QSI.fa rowsOK1 (QSI.fa rowsOK2 (QSI.fa rowsOK3 (QSI.fa rowsOK4 (QSI.fa rowsOK5 (QSI.fa rowsOK6 (QSI.fa rowsOK7 (QSI.fa rowsOK8 (QSI.fa rowsOK9 (QSI.fa rowsOK10 (QSI.fa rowsOK11 (QSI.fa rowsOK12 (QSI.fa rowsOK13 (QSI.fa rowsOK14 (QSI.fa rowsOK15 (QSI.fa rowsOK16 (QSI.fa rowsOK17 (QSI.fa rowsOK18 (QSI.fa rowsOK19 (QSI.fa rowsOK20 (QSI.fa rowsOK21 (QSI.fa rowsOK22 (QSI.fa rowsOK23 (QSI.fa rowsOK24 (QSI.fa rowsOK25 (QSI.fa rowsOK26 (QSI.fa rowsOK27 (QSI.fa rowsOK28 (QSI.fa rowsOK29 (QSI.fa rowsOK30 (QSI.fa rowsOK31 (QSI.fa rowsOK32 (QSI.fa rowsOK33 (QSI.fa rowsOK34 (QSI.fa rowsOK35 (QSI.fa rowsOK36 (QSI.fa rowsOK37 (QSI.fa rowsOK38 (QSI.fa rowsOK39 (QSI.fa rowsOK40 (QSI.fa rowsOK41 (QSI.fa rowsOK42 (QSI.fa rowsOK43 (QSI.fa rowsOK44 (QSI.fa rowsOK45 (QSI.fa rowsOK46 (QSI.fa rowsOK47 (QSI.fa rowsOK48 (QSI.fa rowsOK49 (QSI.fa rowsOK50 (QSI.fa rowsOK51 (QSI.fa rowsOK52 (QSI.fa rowsOK53 (QSI.fa rowsOK54 (rowsOK55)))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem verified : Dual.spanB (fun x => rowList.contains x) 1 127 = true := by decide +kernel

open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem reject {a b c : G} (s : Solution a b c 3 7 7) (le : N c ^ 7 ≤ N b ^ 7)
    (hsec : 0 ≤ c.im ∧ c.im ≤ c.re) : False := by
  obtain ⟨hc,hb⟩ := bound (Dual.swapPair s) le
  have capC : N c ≤ 16383 := by
    by_contra! bad
    exact (Nat.not_le_of_lt hc) ((by decide : 2^98 ≤ (16384:Nat)^7).trans
      (Nat.pow_le_pow_left bad 7))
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
  have hx2 : x < 1 + 127 := by
    by_contra! bad
    have hge : 128 ≤ x := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  have mem := Dual.readSpan verified hx1 hx2
  exact allRows x (List.mem_of_elem_eq_true mem) y hxy clo capC
    a b c hx hy s.hc s.bc capB s.eqn

theorem ordered {a b c : G} (s : Solution a b c 3 7 7) (le : N c ^ 7 ≤ N b ^ 7) : False := by
  obtain ⟨a', b', c', s', le', sector⟩ := Dual.sectorPair (by decide) s le
  exact reject s' le' sector

theorem solve {a b c : G} (s : Solution a b c 3 7 7) : False := by
  rcases le_total (N c ^ 7) (N b ^ 7) with h|h
  · exact ordered s h
  · exact ordered (Dual.swapPair s) h

end G377
