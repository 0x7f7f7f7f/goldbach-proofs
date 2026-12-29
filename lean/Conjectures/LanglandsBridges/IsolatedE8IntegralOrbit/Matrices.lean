import Conjectures.LanglandsBridges.IsolatedE8IntegralOrbit.Algebra

/- Rows -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 800000 in
def q21211000 : R := ![2,1,2,1,1,0,0,0]
set_option maxHeartbeats 800000 in
def q21211100 : R := ![2,1,2,1,1,1,0,0]
set_option maxHeartbeats 800000 in
def q21211110 : R := ![2,1,2,1,1,1,1,0]
set_option maxHeartbeats 800000 in
def q21212100 : R := ![2,1,2,1,2,1,0,0]
set_option maxHeartbeats 800000 in
def q21211111 : R := ![2,1,2,1,1,1,1,1]
set_option maxHeartbeats 800000 in
def q21212110 : R := ![2,1,2,1,2,1,1,0]
set_option maxHeartbeats 800000 in
def q31212100 : R := ![3,1,2,1,2,1,0,0]
set_option maxHeartbeats 800000 in
def q21212111 : R := ![2,1,2,1,2,1,1,1]
set_option maxHeartbeats 800000 in
def q21212210 : R := ![2,1,2,1,2,2,1,0]
set_option maxHeartbeats 800000 in
def q31212110 : R := ![3,1,2,1,2,1,1,0]
set_option maxHeartbeats 800000 in
def q32212100 : R := ![3,2,2,1,2,1,0,0]
set_option maxHeartbeats 800000 in
def q21212211 : R := ![2,1,2,1,2,2,1,1]
set_option maxHeartbeats 800000 in
def q31212111 : R := ![3,1,2,1,2,1,1,1]
set_option maxHeartbeats 800000 in
def q31212210 : R := ![3,1,2,1,2,2,1,0]
set_option maxHeartbeats 800000 in
def q32212110 : R := ![3,2,2,1,2,1,1,0]
set_option maxHeartbeats 800000 in
def q21212221 : R := ![2,1,2,1,2,2,2,1]
set_option maxHeartbeats 800000 in
def q31212211 : R := ![3,1,2,1,2,2,1,1]
set_option maxHeartbeats 800000 in
def q31213210 : R := ![3,1,2,1,3,2,1,0]
set_option maxHeartbeats 800000 in
def q32212111 : R := ![3,2,2,1,2,1,1,1]
set_option maxHeartbeats 800000 in
def q32212210 : R := ![3,2,2,1,2,2,1,0]
set_option maxHeartbeats 800000 in
def q31212221 : R := ![3,1,2,1,2,2,2,1]
set_option maxHeartbeats 800000 in
def q31213211 : R := ![3,1,2,1,3,2,1,1]
set_option maxHeartbeats 800000 in
def q32212211 : R := ![3,2,2,1,2,2,1,1]
set_option maxHeartbeats 800000 in
def q32213210 : R := ![3,2,2,1,3,2,1,0]
set_option maxHeartbeats 800000 in
def q31213221 : R := ![3,1,2,1,3,2,2,1]
set_option maxHeartbeats 800000 in
def q32212221 : R := ![3,2,2,1,2,2,2,1]
set_option maxHeartbeats 800000 in
def q32213211 : R := ![3,2,2,1,3,2,1,1]
set_option maxHeartbeats 800000 in
def q42213210 : R := ![4,2,2,1,3,2,1,0]
set_option maxHeartbeats 800000 in
def q31213321 : R := ![3,1,2,1,3,3,2,1]
set_option maxHeartbeats 800000 in
def q32213221 : R := ![3,2,2,1,3,2,2,1]
set_option maxHeartbeats 800000 in
def q42213211 : R := ![4,2,2,1,3,2,1,1]
set_option maxHeartbeats 800000 in
def q42313210 : R := ![4,2,3,1,3,2,1,0]
set_option maxHeartbeats 800000 in
def q32213321 : R := ![3,2,2,1,3,3,2,1]
set_option maxHeartbeats 800000 in
def q42213221 : R := ![4,2,2,1,3,2,2,1]
set_option maxHeartbeats 800000 in
def q42313211 : R := ![4,2,3,1,3,2,1,1]
set_option maxHeartbeats 800000 in
def q42323210 : R := ![4,2,3,2,3,2,1,0]
set_option maxHeartbeats 800000 in
def q42213321 : R := ![4,2,2,1,3,3,2,1]
set_option maxHeartbeats 800000 in
def q42313221 : R := ![4,2,3,1,3,2,2,1]
set_option maxHeartbeats 800000 in
def q42323211 : R := ![4,2,3,2,3,2,1,1]
set_option maxHeartbeats 800000 in
def q42214321 : R := ![4,2,2,1,4,3,2,1]
set_option maxHeartbeats 800000 in
def q42313321 : R := ![4,2,3,1,3,3,2,1]
set_option maxHeartbeats 800000 in
def q42323221 : R := ![4,2,3,2,3,2,2,1]
set_option maxHeartbeats 800000 in
def q42314321 : R := ![4,2,3,1,4,3,2,1]
set_option maxHeartbeats 800000 in
def q42323321 : R := ![4,2,3,2,3,3,2,1]
set_option maxHeartbeats 800000 in
def q42324321 : R := ![4,2,3,2,4,3,2,1]
set_option maxHeartbeats 800000 in
def q52314321 : R := ![5,2,3,1,4,3,2,1]
set_option maxHeartbeats 800000 in
def q52324321 : R := ![5,2,3,2,4,3,2,1]
set_option maxHeartbeats 800000 in
def q53314321 : R := ![5,3,3,1,4,3,2,1]
set_option maxHeartbeats 800000 in
def q52424321 : R := ![5,2,4,2,4,3,2,1]
set_option maxHeartbeats 800000 in
def q53324321 : R := ![5,3,3,2,4,3,2,1]
set_option maxHeartbeats 800000 in
def q53424321 : R := ![5,3,4,2,4,3,2,1]
set_option maxHeartbeats 800000 in
def q63424321 : R := ![6,3,4,2,4,3,2,1]
set_option maxHeartbeats 800000 in
def q63425321 : R := ![6,3,4,2,5,3,2,1]
set_option maxHeartbeats 800000 in
def q63425421 : R := ![6,3,4,2,5,4,2,1]
set_option maxHeartbeats 800000 in
def q63425431 : R := ![6,3,4,2,5,4,3,1]
set_option maxHeartbeats 800000 in
def q63425432 : R := ![6,3,4,2,5,4,3,2]
set_option maxHeartbeats 800000 in
def high1 : List R := [q21211000,q21211100,q21211110,q21212100,q21211111,q21212110,q31212100,q21212111,q21212210,q31212110,q32212100,q21212211,q31212111,q31212210,q32212110,q21212221,q31212211,q31213210,q32212111,q32212210,q31212221,q31213211,q32212211,q32213210,q31213221,q32212221,q32213211,q42213210,q31213321,q32213221,q42213211,q42313210,q32213321,q42213221,q42313211,q42323210,q42213321,q42313221,q42323211,q42214321,q42313321,q42323221,q42314321,q42323321,q42324321,q52314321,q52324321,q53314321,q52424321,q53324321,q53424321,q63424321,q63425321,q63425421,q63425431,q63425432]
set_option maxHeartbeats 800000 in
theorem high1_mem (a : R) (ha : D a a = 1) (h : 1 < a 2) : a ∈ high1 := by
  have eq : roots.filter (fun b => decide (1 < b 2)) = high1 := by decide +kernel
  rw [← eq]
  exact List.mem_filter.mpr ⟨mem_roots a ha,decide_eq_true h⟩
set_option maxHeartbeats 800000 in
def high2 : List R := [q42313210,q42313211,q42323210,q42313221,q42323211,q42313321,q42323221,q42314321,q42323321,q42324321,q52314321,q52324321,q53314321,q52424321,q53324321,q53424321,q63424321,q63425321,q63425421,q63425431,q63425432]
set_option maxHeartbeats 800000 in
theorem high2_mem (a : R) (ha : D a a = 1) (h : 2 < a 2) : a ∈ high2 := by
  have eq : roots.filter (fun b => decide (2 < b 2)) = high2 := by decide +kernel
  rw [← eq]
  exact List.mem_filter.mpr ⟨mem_roots a ha,decide_eq_true h⟩
set_option maxHeartbeats 800000 in
def high3 : List R := [q52424321,q53424321,q63424321,q63425321,q63425421,q63425431,q63425432]
set_option maxHeartbeats 800000 in
theorem high3_mem (a : R) (ha : D a a = 1) (h : 3 < a 2) : a ∈ high3 := by
  have eq : roots.filter (fun b => decide (3 < b 2)) = high3 := by decide +kernel
  rw [← eq]
  exact List.mem_filter.mpr ⟨mem_roots a ha,decide_eq_true h⟩
set_option maxHeartbeats 800000 in
theorem row21211000 (s : k) (x : R → k) : Z11 s x q21211000 = x q21211100 := by
  have u5 : q21211000 + e 5 = q21211100 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u5]
set_option maxHeartbeats 800000 in
theorem row21211100 (s : k) (x : R → k) : Z11 s x q21211100 = x q21212100 + x q21211110 := by
  have u4 : q21211100 + e 4 = q21212100 := by decide
  have u6 : q21211100 + e 6 = q21211110 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4,u6]
set_option maxHeartbeats 800000 in
theorem row21211110 (s : k) (x : R → k) : Z11 s x q21211110 = x q21212110 + x q21211111 := by
  have u4 : q21211110 + e 4 = q21212110 := by decide
  have u7 : q21211110 + e 7 = q21211111 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4,u7]
set_option maxHeartbeats 800000 in
theorem row21212100 (s : k) (x : R → k) : Z11 s x q21212100 = -x q31212100 + x q21212110 := by
  have u0 : q21212100 + e 0 = q31212100 := by decide
  have u6 : q21212100 + e 6 = q21212110 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u6]
set_option maxHeartbeats 800000 in
theorem row21211111 (s : k) (x : R → k) : Z11 s x q21211111 = x q21212111 := by
  have u4 : q21211111 + e 4 = q21212111 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4]
set_option maxHeartbeats 800000 in
theorem row21212110 (s : k) (x : R → k) : Z11 s x q21212110 = -x q31212110 + x q21212210 + x q21212111 := by
  have u0 : q21212110 + e 0 = q31212110 := by decide
  have u5 : q21212110 + e 5 = q21212210 := by decide
  have u7 : q21212110 + e 7 = q21212111 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u5,u7]
set_option maxHeartbeats 800000 in
theorem row31212100 (s : k) (x : R → k) : Z11 s x q31212100 = -x q32212100 + x q31212110 := by
  have u1 : q31212100 + e 1 = q32212100 := by decide
  have u6 : q31212100 + e 6 = q31212110 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u6]
set_option maxHeartbeats 800000 in
theorem row21212111 (s : k) (x : R → k) : Z11 s x q21212111 = -x q31212111 + x q21212211 := by
  have u0 : q21212111 + e 0 = q31212111 := by decide
  have u5 : q21212111 + e 5 = q21212211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u5]
set_option maxHeartbeats 800000 in
theorem row21212210 (s : k) (x : R → k) : Z11 s x q21212210 = -x q31212210 + x q21212211 := by
  have u0 : q21212210 + e 0 = q31212210 := by decide
  have u7 : q21212210 + e 7 = q21212211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u7]
set_option maxHeartbeats 800000 in
theorem row31212110 (s : k) (x : R → k) : Z11 s x q31212110 = -x q32212110 + x q31212210 + x q31212111 := by
  have u1 : q31212110 + e 1 = q32212110 := by decide
  have u5 : q31212110 + e 5 = q31212210 := by decide
  have u7 : q31212110 + e 7 = q31212111 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u5,u7]
set_option maxHeartbeats 800000 in
theorem row32212100 (s : k) (x : R → k) : Z11 s x q32212100 = s + x q32212110 := by
  have u6 : q32212100 + e 6 = q32212110 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u6]
set_option maxHeartbeats 800000 in
theorem row21212211 (s : k) (x : R → k) : Z11 s x q21212211 = -x q31212211 + x q21212221 := by
  have u0 : q21212211 + e 0 = q31212211 := by decide
  have u6 : q21212211 + e 6 = q21212221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u6]
set_option maxHeartbeats 800000 in
theorem row31212111 (s : k) (x : R → k) : Z11 s x q31212111 = -x q32212111 + x q31212211 := by
  have u1 : q31212111 + e 1 = q32212111 := by decide
  have u5 : q31212111 + e 5 = q31212211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u5]
set_option maxHeartbeats 800000 in
theorem row31212210 (s : k) (x : R → k) : Z11 s x q31212210 = -x q32212210 + x q31213210 + x q31212211 := by
  have u1 : q31212210 + e 1 = q32212210 := by decide
  have u4 : q31212210 + e 4 = q31213210 := by decide
  have u7 : q31212210 + e 7 = q31212211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u4,u7]
set_option maxHeartbeats 800000 in
theorem row32212110 (s : k) (x : R → k) : Z11 s x q32212110 = x q32212210 + x q32212111 := by
  have u5 : q32212110 + e 5 = q32212210 := by decide
  have u7 : q32212110 + e 7 = q32212111 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u5,u7]
set_option maxHeartbeats 800000 in
theorem row21212221 (s : k) (x : R → k) : Z11 s x q21212221 = -x q31212221 := by
  have u0 : q21212221 + e 0 = q31212221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0]
set_option maxHeartbeats 800000 in
theorem row31212211 (s : k) (x : R → k) : Z11 s x q31212211 = -x q32212211 + x q31213211 + x q31212221 := by
  have u1 : q31212211 + e 1 = q32212211 := by decide
  have u4 : q31212211 + e 4 = q31213211 := by decide
  have u6 : q31212211 + e 6 = q31212221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u4,u6]
set_option maxHeartbeats 800000 in
theorem row31213210 (s : k) (x : R → k) : Z11 s x q31213210 = -x q32213210 + x q31213211 := by
  have u1 : q31213210 + e 1 = q32213210 := by decide
  have u7 : q31213210 + e 7 = q31213211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u7]
set_option maxHeartbeats 800000 in
theorem row32212111 (s : k) (x : R → k) : Z11 s x q32212111 = x q32212211 := by
  have u5 : q32212111 + e 5 = q32212211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u5]
set_option maxHeartbeats 800000 in
theorem row32212210 (s : k) (x : R → k) : Z11 s x q32212210 = x q32213210 + x q32212211 := by
  have u4 : q32212210 + e 4 = q32213210 := by decide
  have u7 : q32212210 + e 7 = q32212211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4,u7]
set_option maxHeartbeats 800000 in
theorem row31212221 (s : k) (x : R → k) : Z11 s x q31212221 = -x q32212221 + x q31213221 := by
  have u1 : q31212221 + e 1 = q32212221 := by decide
  have u4 : q31212221 + e 4 = q31213221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u4]
set_option maxHeartbeats 800000 in
theorem row31213211 (s : k) (x : R → k) : Z11 s x q31213211 = -x q32213211 + x q31213221 := by
  have u1 : q31213211 + e 1 = q32213211 := by decide
  have u6 : q31213211 + e 6 = q31213221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u6]
set_option maxHeartbeats 800000 in
theorem row32212211 (s : k) (x : R → k) : Z11 s x q32212211 = x q32213211 + x q32212221 := by
  have u4 : q32212211 + e 4 = q32213211 := by decide
  have u6 : q32212211 + e 6 = q32212221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4,u6]
set_option maxHeartbeats 800000 in
theorem row32213210 (s : k) (x : R → k) : Z11 s x q32213210 = x q42213210 + x q32213211 := by
  have u0 : q32213210 + e 0 = q42213210 := by decide
  have u7 : q32213210 + e 7 = q32213211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u7]
set_option maxHeartbeats 800000 in
theorem row31213221 (s : k) (x : R → k) : Z11 s x q31213221 = -x q32213221 + x q31213321 := by
  have u1 : q31213221 + e 1 = q32213221 := by decide
  have u5 : q31213221 + e 5 = q31213321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u5]
set_option maxHeartbeats 800000 in
theorem row32212221 (s : k) (x : R → k) : Z11 s x q32212221 = x q32213221 := by
  have u4 : q32212221 + e 4 = q32213221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4]
set_option maxHeartbeats 800000 in
theorem row32213211 (s : k) (x : R → k) : Z11 s x q32213211 = x q42213211 + x q32213221 := by
  have u0 : q32213211 + e 0 = q42213211 := by decide
  have u6 : q32213211 + e 6 = q32213221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u6]
set_option maxHeartbeats 800000 in
theorem row42213210 (s : k) (x : R → k) : Z11 s x q42213210 = -x q42313210 + x q42213211 := by
  have u2 : q42213210 + e 2 = q42313210 := by decide
  have u7 : q42213210 + e 7 = q42213211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2,u7]
set_option maxHeartbeats 800000 in
theorem row31213321 (s : k) (x : R → k) : Z11 s x q31213321 = -x q32213321 := by
  have u1 : q31213321 + e 1 = q32213321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1]
set_option maxHeartbeats 800000 in
theorem row32213221 (s : k) (x : R → k) : Z11 s x q32213221 = x q42213221 + x q32213321 := by
  have u0 : q32213221 + e 0 = q42213221 := by decide
  have u5 : q32213221 + e 5 = q32213321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u5]
set_option maxHeartbeats 800000 in
theorem row42213211 (s : k) (x : R → k) : Z11 s x q42213211 = -x q42313211 + x q42213221 := by
  have u2 : q42213211 + e 2 = q42313211 := by decide
  have u6 : q42213211 + e 6 = q42213221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2,u6]
set_option maxHeartbeats 800000 in
theorem row42313210 (s : k) (x : R → k) : Z11 s x q42313210 = -x q42323210 + x q42313211 := by
  have u3 : q42313210 + e 3 = q42323210 := by decide
  have u7 : q42313210 + e 7 = q42313211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u3,u7]
set_option maxHeartbeats 800000 in
theorem row32213321 (s : k) (x : R → k) : Z11 s x q32213321 = x q42213321 := by
  have u0 : q32213321 + e 0 = q42213321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0]
set_option maxHeartbeats 800000 in
theorem row42213221 (s : k) (x : R → k) : Z11 s x q42213221 = -x q42313221 + x q42213321 := by
  have u2 : q42213221 + e 2 = q42313221 := by decide
  have u5 : q42213221 + e 5 = q42213321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2,u5]
set_option maxHeartbeats 800000 in
theorem row42313211 (s : k) (x : R → k) : Z11 s x q42313211 = -x q42323211 + x q42313221 := by
  have u3 : q42313211 + e 3 = q42323211 := by decide
  have u6 : q42313211 + e 6 = q42313221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u3,u6]
set_option maxHeartbeats 800000 in
theorem row42323210 (s : k) (x : R → k) : Z11 s x q42323210 = x q42323211 := by
  have u7 : q42323210 + e 7 = q42323211 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u7]
set_option maxHeartbeats 800000 in
theorem row42213321 (s : k) (x : R → k) : Z11 s x q42213321 = -x q42313321 + x q42214321 := by
  have u2 : q42213321 + e 2 = q42313321 := by decide
  have u4 : q42213321 + e 4 = q42214321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2,u4]
set_option maxHeartbeats 800000 in
theorem row42313221 (s : k) (x : R → k) : Z11 s x q42313221 = -x q42323221 + x q42313321 := by
  have u3 : q42313221 + e 3 = q42323221 := by decide
  have u5 : q42313221 + e 5 = q42313321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u3,u5]
set_option maxHeartbeats 800000 in
theorem row42323211 (s : k) (x : R → k) : Z11 s x q42323211 = x q42323221 := by
  have u6 : q42323211 + e 6 = q42323221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u6]
set_option maxHeartbeats 800000 in
theorem row42214321 (s : k) (x : R → k) : Z11 s x q42214321 = -x q42314321 := by
  have u2 : q42214321 + e 2 = q42314321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2]
set_option maxHeartbeats 800000 in
theorem row42313321 (s : k) (x : R → k) : Z11 s x q42313321 = -x q42323321 + x q42314321 := by
  have u3 : q42313321 + e 3 = q42323321 := by decide
  have u4 : q42313321 + e 4 = q42314321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u3,u4]
set_option maxHeartbeats 800000 in
theorem row42323221 (s : k) (x : R → k) : Z11 s x q42323221 = x q42323321 := by
  have u5 : q42323221 + e 5 = q42323321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u5]
set_option maxHeartbeats 800000 in
theorem row42314321 (s : k) (x : R → k) : Z11 s x q42314321 = -x q52314321 + -x q42324321 := by
  have u0 : q42314321 + e 0 = q52314321 := by decide
  have u3 : q42314321 + e 3 = q42324321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0,u3]
set_option maxHeartbeats 800000 in
theorem row42323321 (s : k) (x : R → k) : Z11 s x q42323321 = x q42324321 := by
  have u4 : q42323321 + e 4 = q42324321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4]
set_option maxHeartbeats 800000 in
theorem row42324321 (s : k) (x : R → k) : Z11 s x q42324321 = -x q52324321 := by
  have u0 : q42324321 + e 0 = q52324321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0]
set_option maxHeartbeats 800000 in
theorem row52314321 (s : k) (x : R → k) : Z11 s x q52314321 = x q53314321 + -x q52324321 := by
  have u1 : q52314321 + e 1 = q53314321 := by decide
  have u3 : q52314321 + e 3 = q52324321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u3]
set_option maxHeartbeats 800000 in
theorem row52324321 (s : k) (x : R → k) : Z11 s x q52324321 = x q53324321 + -x q52424321 := by
  have u1 : q52324321 + e 1 = q53324321 := by decide
  have u2 : q52324321 + e 2 = q52424321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1,u2]
set_option maxHeartbeats 800000 in
theorem row53314321 (s : k) (x : R → k) : Z11 s x q53314321 = -x q53324321 := by
  have u3 : q53314321 + e 3 = q53324321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u3]
set_option maxHeartbeats 800000 in
theorem row52424321 (s : k) (x : R → k) : Z11 s x q52424321 = x q53424321 := by
  have u1 : q52424321 + e 1 = q53424321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u1]
set_option maxHeartbeats 800000 in
theorem row53324321 (s : k) (x : R → k) : Z11 s x q53324321 = -x q53424321 := by
  have u2 : q53324321 + e 2 = q53424321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2]
set_option maxHeartbeats 800000 in
theorem row53424321 (s : k) (x : R → k) : Z11 s x q53424321 = x q63424321 := by
  have u0 : q53424321 + e 0 = q63424321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u0]
set_option maxHeartbeats 800000 in
theorem row63424321 (s : k) (x : R → k) : Z11 s x q63424321 = -x q63425321 := by
  have u4 : q63424321 + e 4 = q63425321 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u4]
set_option maxHeartbeats 800000 in
theorem row63425321 (s : k) (x : R → k) : Z11 s x q63425321 = -x q63425421 := by
  have u5 : q63425321 + e 5 = q63425421 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u5]
set_option maxHeartbeats 800000 in
theorem row63425421 (s : k) (x : R → k) : Z11 s x q63425421 = -x q63425431 := by
  have u6 : q63425421 + e 6 = q63425431 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u6]
set_option maxHeartbeats 800000 in
theorem row63425431 (s : k) (x : R → k) : Z11 s x q63425431 = -x q63425432 := by
  have u7 : q63425431 + e 7 = q63425432 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u7]
set_option maxHeartbeats 800000 in
theorem row63425432 (s : k) (x : R → k) : Z11 s x q63425432 = 0 := by
  simp +decide [Z11,Fin.sum_univ_eight]
end LiuA45.Orbit
end

/- Solve1 -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def projV (j : ℤ) (f : R → k) : Space k := (0,fun b => if D b b = 1 ∧ j < b 2 then f b else 0)
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem projV_above (j : ℤ) (f : R → k) : Above (j+1) (projV j f) :=
  ⟨fun b h => by simp [projV,h],fun _ => rfl,fun b _ h => by simp [projV,show ¬ j < b 2 by omega]⟩
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem above_ext {x y : Space k} (j : ℤ) (hj : 0 ≤ j) (hx : Above (j+1) x) (hy : Above (j+1) y)
    (he : ∀ b : R, D b b = 1 → j < b 2 → x.2 b = y.2 b) : x=y := by
  apply Prod.ext ((hx.lo.1 (by omega)).trans (hy.lo.1 (by omega)).symm)
  funext b
  by_cases h : D b b = 1
  · by_cases hh : j < b 2
    · exact he _ h hh
    rw [hx.lo.2 _ h (by omega),hy.lo.2 _ h (by omega)]
  rw [hx.supp b h,hy.supp b h]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def Xform (s a g l u v : k) : Space k := projV 1 fun b =>
  if b = q21211000 then a else
  if b = q21211110 then g else
  if b = q21212100 then -g else
  if b = q21211111 then -l else
  if b = q21212110 then l else
  if b = q31212100 then l else
  if b = q21212210 then u else
  if b = q31212110 then u else
  if b = q32212100 then u else
  if b = q21212211 then s else
  if b = q31212111 then s else
  if b = q31212210 then s else
  if b = q32212110 then -s else
  if b = q21212221 then v else
  if b = q31212211 then v else
  if b = q31213210 then v else
  if b = q32212111 then v else
  if b = q32212210 then -v else
  0
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform_above (s a g l u v : k) : Above 2 (Xform s a g l u v) := projV_above 1 _
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21211000 (s a g l u v : k) : (Xform s a g l u v).2 q21211000 = a := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21211100 (s a g l u v : k) : (Xform s a g l u v).2 q21211100 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21211110 (s a g l u v : k) : (Xform s a g l u v).2 q21211110 = g := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21212100 (s a g l u v : k) : (Xform s a g l u v).2 q21212100 = -g := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21211111 (s a g l u v : k) : (Xform s a g l u v).2 q21211111 = -l := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21212110 (s a g l u v : k) : (Xform s a g l u v).2 q21212110 = l := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31212100 (s a g l u v : k) : (Xform s a g l u v).2 q31212100 = l := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21212111 (s a g l u v : k) : (Xform s a g l u v).2 q21212111 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21212210 (s a g l u v : k) : (Xform s a g l u v).2 q21212210 = u := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31212110 (s a g l u v : k) : (Xform s a g l u v).2 q31212110 = u := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32212100 (s a g l u v : k) : (Xform s a g l u v).2 q32212100 = u := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21212211 (s a g l u v : k) : (Xform s a g l u v).2 q21212211 = s := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31212111 (s a g l u v : k) : (Xform s a g l u v).2 q31212111 = s := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31212210 (s a g l u v : k) : (Xform s a g l u v).2 q31212210 = s := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32212110 (s a g l u v : k) : (Xform s a g l u v).2 q32212110 = -s := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform21212221 (s a g l u v : k) : (Xform s a g l u v).2 q21212221 = v := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31212211 (s a g l u v : k) : (Xform s a g l u v).2 q31212211 = v := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31213210 (s a g l u v : k) : (Xform s a g l u v).2 q31213210 = v := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32212111 (s a g l u v : k) : (Xform s a g l u v).2 q32212111 = v := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32212210 (s a g l u v : k) : (Xform s a g l u v).2 q32212210 = -v := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31212221 (s a g l u v : k) : (Xform s a g l u v).2 q31212221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31213211 (s a g l u v : k) : (Xform s a g l u v).2 q31213211 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32212211 (s a g l u v : k) : (Xform s a g l u v).2 q32212211 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32213210 (s a g l u v : k) : (Xform s a g l u v).2 q32213210 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31213221 (s a g l u v : k) : (Xform s a g l u v).2 q31213221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32212221 (s a g l u v : k) : (Xform s a g l u v).2 q32212221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32213211 (s a g l u v : k) : (Xform s a g l u v).2 q32213211 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42213210 (s a g l u v : k) : (Xform s a g l u v).2 q42213210 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform31213321 (s a g l u v : k) : (Xform s a g l u v).2 q31213321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32213221 (s a g l u v : k) : (Xform s a g l u v).2 q32213221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42213211 (s a g l u v : k) : (Xform s a g l u v).2 q42213211 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42313210 (s a g l u v : k) : (Xform s a g l u v).2 q42313210 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform32213321 (s a g l u v : k) : (Xform s a g l u v).2 q32213321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42213221 (s a g l u v : k) : (Xform s a g l u v).2 q42213221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42313211 (s a g l u v : k) : (Xform s a g l u v).2 q42313211 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42323210 (s a g l u v : k) : (Xform s a g l u v).2 q42323210 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42213321 (s a g l u v : k) : (Xform s a g l u v).2 q42213321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42313221 (s a g l u v : k) : (Xform s a g l u v).2 q42313221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42323211 (s a g l u v : k) : (Xform s a g l u v).2 q42323211 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42214321 (s a g l u v : k) : (Xform s a g l u v).2 q42214321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42313321 (s a g l u v : k) : (Xform s a g l u v).2 q42313321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42323221 (s a g l u v : k) : (Xform s a g l u v).2 q42323221 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42314321 (s a g l u v : k) : (Xform s a g l u v).2 q42314321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42323321 (s a g l u v : k) : (Xform s a g l u v).2 q42323321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform42324321 (s a g l u v : k) : (Xform s a g l u v).2 q42324321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform52314321 (s a g l u v : k) : (Xform s a g l u v).2 q52314321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform52324321 (s a g l u v : k) : (Xform s a g l u v).2 q52324321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform53314321 (s a g l u v : k) : (Xform s a g l u v).2 q53314321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform52424321 (s a g l u v : k) : (Xform s a g l u v).2 q52424321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform53324321 (s a g l u v : k) : (Xform s a g l u v).2 q53324321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform53424321 (s a g l u v : k) : (Xform s a g l u v).2 q53424321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform63424321 (s a g l u v : k) : (Xform s a g l u v).2 q63424321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform63425321 (s a g l u v : k) : (Xform s a g l u v).2 q63425321 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform63425421 (s a g l u v : k) : (Xform s a g l u v).2 q63425421 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform63425431 (s a g l u v : k) : (Xform s a g l u v).2 q63425431 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Xform63425432 (s a g l u v : k) : (Xform s a g l u v).2 q63425432 = 0 := by
  simp +decide only [Xform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def sys1 (s : k) (x : Space k) := ∀ b : R, D b b = 1 → 1 < b 2 → Z11 s x.2 b = 0
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem recover1 (h3 : (3:k)=0) (s : k) (x : Space k) (hx : Above 2 x) (h : sys1 s x) :
    x = Xform s (x.2 q21211000) (x.2 q21211110) (x.2 q21212110) (x.2 q32212100) (x.2 q21212221) := by
  apply above_ext 1 (by decide) hx (Xform_above _ _ _ _ _ _)
  intro b hb hh
  have hm := high1_mem b hb hh
  simp only [high1,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Xform21211000]
  · rw [Xform21211100]
    have h21211000 := h q21211000 (by decide) (by decide)
    rw [row21211000] at h21211000
    linear_combination h21211000
  · rw [Xform21211110]
  · rw [Xform21212100]
    have h21211100 := h q21211100 (by decide) (by decide)
    rw [row21211100] at h21211100
    linear_combination h21211100
  · rw [Xform21211111]
    have h21211110 := h q21211110 (by decide) (by decide)
    rw [row21211110] at h21211110
    linear_combination h21211110
  · rw [Xform21212110]
  · rw [Xform31212100]
    have h21212100 := h q21212100 (by decide) (by decide)
    rw [row21212100] at h21212100
    linear_combination -h21212100
  · rw [Xform21212111]
    have h21211111 := h q21211111 (by decide) (by decide)
    rw [row21211111] at h21211111
    linear_combination h21211111
  · rw [Xform21212210]
    have h21211111 := h q21211111 (by decide) (by decide)
    rw [row21211111] at h21211111
    have h21212110 := h q21212110 (by decide) (by decide)
    rw [row21212110] at h21212110
    have h31212100 := h q31212100 (by decide) (by decide)
    rw [row31212100] at h31212100
    linear_combination -h21211111 + h21212110 + h31212100
  · rw [Xform31212110]
    have h31212100 := h q31212100 (by decide) (by decide)
    rw [row31212100] at h31212100
    linear_combination h31212100
  · rw [Xform32212100]
  · rw [Xform21212211]
    have h21212111 := h q21212111 (by decide) (by decide)
    rw [row21212111] at h21212111
    have h21212210 := h q21212210 (by decide) (by decide)
    rw [row21212210] at h21212210
    have h31212110 := h q31212110 (by decide) (by decide)
    rw [row31212110] at h31212110
    have h32212100 := h q32212100 (by decide) (by decide)
    rw [row32212100] at h32212100
    linear_combination -h21212111 - h21212210 - h31212110 - h32212100 + x.2 q21212211 * h3
  · rw [Xform31212111]
    have h21212111 := h q21212111 (by decide) (by decide)
    rw [row21212111] at h21212111
    have h21212210 := h q21212210 (by decide) (by decide)
    rw [row21212210] at h21212210
    have h31212110 := h q31212110 (by decide) (by decide)
    rw [row31212110] at h31212110
    have h32212100 := h q32212100 (by decide) (by decide)
    rw [row32212100] at h32212100
    linear_combination h21212111 - h21212210 - h31212110 - h32212100 + x.2 q31212111 * h3
  · rw [Xform31212210]
    have h21212111 := h q21212111 (by decide) (by decide)
    rw [row21212111] at h21212111
    have h21212210 := h q21212210 (by decide) (by decide)
    rw [row21212210] at h21212210
    have h31212110 := h q31212110 (by decide) (by decide)
    rw [row31212110] at h31212110
    have h32212100 := h q32212100 (by decide) (by decide)
    rw [row32212100] at h32212100
    linear_combination -h21212111 + h21212210 - h31212110 - h32212100 + x.2 q31212210 * h3
  · rw [Xform32212110]
    have h32212100 := h q32212100 (by decide) (by decide)
    rw [row32212100] at h32212100
    linear_combination h32212100
  · rw [Xform21212221]
  · rw [Xform31212211]
    have h21212211 := h q21212211 (by decide) (by decide)
    rw [row21212211] at h21212211
    linear_combination -h21212211
  · rw [Xform31213210]
    have h21212211 := h q21212211 (by decide) (by decide)
    rw [row21212211] at h21212211
    have h31212111 := h q31212111 (by decide) (by decide)
    rw [row31212111] at h31212111
    have h31212210 := h q31212210 (by decide) (by decide)
    rw [row31212210] at h31212210
    have h32212110 := h q32212110 (by decide) (by decide)
    rw [row32212110] at h32212110
    linear_combination -h21212211 + h31212111 + h31212210 + h32212110 - x.2 q31212211 * h3
  · rw [Xform32212111]
    have h21212211 := h q21212211 (by decide) (by decide)
    rw [row21212211] at h21212211
    have h31212111 := h q31212111 (by decide) (by decide)
    rw [row31212111] at h31212111
    linear_combination -h21212211 - h31212111
  · rw [Xform32212210]
    have h21212211 := h q21212211 (by decide) (by decide)
    rw [row21212211] at h21212211
    have h31212111 := h q31212111 (by decide) (by decide)
    rw [row31212111] at h31212111
    have h32212110 := h q32212110 (by decide) (by decide)
    rw [row32212110] at h32212110
    linear_combination h21212211 + h31212111 + h32212110
  · rw [Xform31212221]
    have h21212221 := h q21212221 (by decide) (by decide)
    rw [row21212221] at h21212221
    linear_combination -h21212221
  · rw [Xform31213211]
    have h21212221 := h q21212221 (by decide) (by decide)
    rw [row21212221] at h21212221
    have h31212211 := h q31212211 (by decide) (by decide)
    rw [row31212211] at h31212211
    have h32212111 := h q32212111 (by decide) (by decide)
    rw [row32212111] at h32212111
    linear_combination h21212221 + h31212211 + h32212111
  · rw [Xform32212211]
    have h32212111 := h q32212111 (by decide) (by decide)
    rw [row32212111] at h32212111
    linear_combination h32212111
  · rw [Xform32213210]
    have h21212221 := h q21212221 (by decide) (by decide)
    rw [row21212221] at h21212221
    have h31212211 := h q31212211 (by decide) (by decide)
    rw [row31212211] at h31212211
    have h31213210 := h q31213210 (by decide) (by decide)
    rw [row31213210] at h31213210
    have h32212111 := h q32212111 (by decide) (by decide)
    rw [row32212111] at h32212111
    linear_combination h21212221 + h31212211 - h31213210 + h32212111
  · rw [Xform31213221]
    have h31212221 := h q31212221 (by decide) (by decide)
    rw [row31212221] at h31212221
    have h31213211 := h q31213211 (by decide) (by decide)
    rw [row31213211] at h31213211
    have h32212211 := h q32212211 (by decide) (by decide)
    rw [row32212211] at h32212211
    linear_combination -h31212221 - h31213211 - h32212211 + x.2 q31213221 * h3
  · rw [Xform32212221]
    have h31212221 := h q31212221 (by decide) (by decide)
    rw [row31212221] at h31212221
    have h31213211 := h q31213211 (by decide) (by decide)
    rw [row31213211] at h31213211
    have h32212211 := h q32212211 (by decide) (by decide)
    rw [row32212211] at h32212211
    linear_combination h31212221 - h31213211 - h32212211 + x.2 q32212221 * h3
  · rw [Xform32213211]
    have h31212221 := h q31212221 (by decide) (by decide)
    rw [row31212221] at h31212221
    have h31213211 := h q31213211 (by decide) (by decide)
    rw [row31213211] at h31213211
    have h32212211 := h q32212211 (by decide) (by decide)
    rw [row32212211] at h32212211
    linear_combination -h31212221 + h31213211 - h32212211 + x.2 q32213211 * h3
  · rw [Xform42213210]
    have h31212221 := h q31212221 (by decide) (by decide)
    rw [row31212221] at h31212221
    have h31213211 := h q31213211 (by decide) (by decide)
    rw [row31213211] at h31213211
    have h32212211 := h q32212211 (by decide) (by decide)
    rw [row32212211] at h32212211
    have h32213210 := h q32213210 (by decide) (by decide)
    rw [row32213210] at h32213210
    linear_combination h31212221 - h31213211 + h32212211 + h32213210 - x.2 q32213211 * h3
  · rw [Xform31213321]
    have h31213221 := h q31213221 (by decide) (by decide)
    rw [row31213221] at h31213221
    have h32212221 := h q32212221 (by decide) (by decide)
    rw [row32212221] at h32212221
    linear_combination h31213221 + h32212221
  · rw [Xform32213221]
    have h32212221 := h q32212221 (by decide) (by decide)
    rw [row32212221] at h32212221
    linear_combination h32212221
  · rw [Xform42213211]
    have h32212221 := h q32212221 (by decide) (by decide)
    rw [row32212221] at h32212221
    have h32213211 := h q32213211 (by decide) (by decide)
    rw [row32213211] at h32213211
    linear_combination -h32212221 + h32213211
  · rw [Xform42313210]
    have h32212221 := h q32212221 (by decide) (by decide)
    rw [row32212221] at h32212221
    have h32213211 := h q32213211 (by decide) (by decide)
    rw [row32213211] at h32213211
    have h42213210 := h q42213210 (by decide) (by decide)
    rw [row42213210] at h42213210
    linear_combination -h32212221 + h32213211 - h42213210
  · rw [Xform32213321]
    have h31213321 := h q31213321 (by decide) (by decide)
    rw [row31213321] at h31213321
    linear_combination -h31213321
  · rw [Xform42213221]
    have h31213321 := h q31213321 (by decide) (by decide)
    rw [row31213321] at h31213321
    have h32213221 := h q32213221 (by decide) (by decide)
    rw [row32213221] at h32213221
    linear_combination h31213321 + h32213221
  · rw [Xform42313211]
    have h31213321 := h q31213321 (by decide) (by decide)
    rw [row31213321] at h31213321
    have h32213221 := h q32213221 (by decide) (by decide)
    rw [row32213221] at h32213221
    have h42213211 := h q42213211 (by decide) (by decide)
    rw [row42213211] at h42213211
    linear_combination h31213321 + h32213221 - h42213211
  · rw [Xform42323210]
    have h31213321 := h q31213321 (by decide) (by decide)
    rw [row31213321] at h31213321
    have h32213221 := h q32213221 (by decide) (by decide)
    rw [row32213221] at h32213221
    have h42213211 := h q42213211 (by decide) (by decide)
    rw [row42213211] at h42213211
    have h42313210 := h q42313210 (by decide) (by decide)
    rw [row42313210] at h42313210
    linear_combination h31213321 + h32213221 - h42213211 - h42313210
  · rw [Xform42213321]
    have h32213321 := h q32213321 (by decide) (by decide)
    rw [row32213321] at h32213321
    linear_combination h32213321
  · rw [Xform42313221]
    have h32213321 := h q32213321 (by decide) (by decide)
    rw [row32213321] at h32213321
    have h42213221 := h q42213221 (by decide) (by decide)
    rw [row42213221] at h42213221
    linear_combination h32213321 - h42213221
  · rw [Xform42323211]
    have h32213321 := h q32213321 (by decide) (by decide)
    rw [row32213321] at h32213321
    have h42213221 := h q42213221 (by decide) (by decide)
    rw [row42213221] at h42213221
    have h42313211 := h q42313211 (by decide) (by decide)
    rw [row42313211] at h42313211
    linear_combination h32213321 - h42213221 - h42313211
  · rw [Xform42214321]
    have h42213321 := h q42213321 (by decide) (by decide)
    rw [row42213321] at h42213321
    have h42313221 := h q42313221 (by decide) (by decide)
    rw [row42313221] at h42313221
    have h42323211 := h q42323211 (by decide) (by decide)
    rw [row42323211] at h42323211
    linear_combination h42213321 + h42313221 + h42323211
  · rw [Xform42313321]
    have h42313221 := h q42313221 (by decide) (by decide)
    rw [row42313221] at h42313221
    have h42323211 := h q42323211 (by decide) (by decide)
    rw [row42323211] at h42323211
    linear_combination h42313221 + h42323211
  · rw [Xform42323221]
    have h42323211 := h q42323211 (by decide) (by decide)
    rw [row42323211] at h42323211
    linear_combination h42323211
  · rw [Xform42314321]
    have h42214321 := h q42214321 (by decide) (by decide)
    rw [row42214321] at h42214321
    linear_combination -h42214321
  · rw [Xform42323321]
    have h42214321 := h q42214321 (by decide) (by decide)
    rw [row42214321] at h42214321
    have h42313321 := h q42313321 (by decide) (by decide)
    rw [row42313321] at h42313321
    linear_combination -h42214321 - h42313321
  · rw [Xform42324321]
    have h42323321 := h q42323321 (by decide) (by decide)
    rw [row42323321] at h42323321
    linear_combination h42323321
  · rw [Xform52314321]
    have h42314321 := h q42314321 (by decide) (by decide)
    rw [row42314321] at h42314321
    have h42323321 := h q42323321 (by decide) (by decide)
    rw [row42323321] at h42323321
    linear_combination -h42314321 - h42323321
  · rw [Xform52324321]
    have h42324321 := h q42324321 (by decide) (by decide)
    rw [row42324321] at h42324321
    linear_combination -h42324321
  · rw [Xform53314321]
    have h42324321 := h q42324321 (by decide) (by decide)
    rw [row42324321] at h42324321
    have h52314321 := h q52314321 (by decide) (by decide)
    rw [row52314321] at h52314321
    linear_combination -h42324321 + h52314321
  · rw [Xform52424321]
    have h52324321 := h q52324321 (by decide) (by decide)
    rw [row52324321] at h52324321
    have h53314321 := h q53314321 (by decide) (by decide)
    rw [row53314321] at h53314321
    linear_combination -h52324321 - h53314321
  · rw [Xform53324321]
    have h53314321 := h q53314321 (by decide) (by decide)
    rw [row53314321] at h53314321
    linear_combination -h53314321
  · rw [Xform53424321]
    have h52424321 := h q52424321 (by decide) (by decide)
    rw [row52424321] at h52424321
    linear_combination h52424321
  · rw [Xform63424321]
    have h53424321 := h q53424321 (by decide) (by decide)
    rw [row53424321] at h53424321
    linear_combination h53424321
  · rw [Xform63425321]
    have h63424321 := h q63424321 (by decide) (by decide)
    rw [row63424321] at h63424321
    linear_combination -h63424321
  · rw [Xform63425421]
    have h63425321 := h q63425321 (by decide) (by decide)
    rw [row63425321] at h63425321
    linear_combination -h63425321
  · rw [Xform63425431]
    have h63425421 := h q63425421 (by decide) (by decide)
    rw [row63425421] at h63425421
    linear_combination -h63425421
  · rw [Xform63425432]
    have h63425431 := h q63425431 (by decide) (by decide)
    rw [row63425431] at h63425431
    linear_combination -h63425431
end LiuA45.Orbit
end

/- Solve2 -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def Yform (f : R → k) (p q : k) : Space k := projV 2 fun b =>
  if b = q42313210 then p else
  if b = q42313211 then q else
  if b = q42323210 then -f q42313210 + q else
  if b = q42313221 then f q42313211 + f q42323210 else
  if b = q42323211 then f q42323210 else
  if b = q42313321 then f q42313221 + f q42323211 else
  if b = q42323221 then f q42323211 else
  if b = q42314321 then f q42313321 + f q42323221 else
  if b = q42323321 then f q42323221 else
  if b = q42324321 then f q42323321 else
  if b = q52314321 then -f q42314321 - f q42323321 else
  if b = q52324321 then -f q42324321 else
  if b = q53314321 then -f q42324321 + f q52314321 else
  if b = q52424321 then -f q52324321 - f q53314321 else
  if b = q53324321 then -f q53314321 else
  if b = q53424321 then f q52424321 else
  if b = q63424321 then f q53424321 else
  if b = q63425321 then -f q63424321 else
  if b = q63425421 then -f q63425321 else
  if b = q63425431 then -f q63425421 else
  if b = q63425432 then -f q63425431 else
  0
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform_above (f : R → k) (p q : k) : Above 3 (Yform f p q) := projV_above 2 _
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42313210 (f : R → k) (p q : k) : (Yform f p q).2 q42313210 = p := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42313211 (f : R → k) (p q : k) : (Yform f p q).2 q42313211 = q := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42323210 (f : R → k) (p q : k) : (Yform f p q).2 q42323210 = -f q42313210 + q := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42313221 (f : R → k) (p q : k) : (Yform f p q).2 q42313221 = f q42313211 + f q42323210 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42323211 (f : R → k) (p q : k) : (Yform f p q).2 q42323211 = f q42323210 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42313321 (f : R → k) (p q : k) : (Yform f p q).2 q42313321 = f q42313221 + f q42323211 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42323221 (f : R → k) (p q : k) : (Yform f p q).2 q42323221 = f q42323211 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42314321 (f : R → k) (p q : k) : (Yform f p q).2 q42314321 = f q42313321 + f q42323221 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42323321 (f : R → k) (p q : k) : (Yform f p q).2 q42323321 = f q42323221 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform42324321 (f : R → k) (p q : k) : (Yform f p q).2 q42324321 = f q42323321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform52314321 (f : R → k) (p q : k) : (Yform f p q).2 q52314321 = -f q42314321 - f q42323321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform52324321 (f : R → k) (p q : k) : (Yform f p q).2 q52324321 = -f q42324321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform53314321 (f : R → k) (p q : k) : (Yform f p q).2 q53314321 = -f q42324321 + f q52314321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform52424321 (f : R → k) (p q : k) : (Yform f p q).2 q52424321 = -f q52324321 - f q53314321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform53324321 (f : R → k) (p q : k) : (Yform f p q).2 q53324321 = -f q53314321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform53424321 (f : R → k) (p q : k) : (Yform f p q).2 q53424321 = f q52424321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform63424321 (f : R → k) (p q : k) : (Yform f p q).2 q63424321 = f q53424321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform63425321 (f : R → k) (p q : k) : (Yform f p q).2 q63425321 = -f q63424321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform63425421 (f : R → k) (p q : k) : (Yform f p q).2 q63425421 = -f q63425321 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform63425431 (f : R → k) (p q : k) : (Yform f p q).2 q63425431 = -f q63425421 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Yform63425432 (f : R → k) (p q : k) : (Yform f p q).2 q63425432 = -f q63425431 := by
  simp +decide only [Yform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def sys2 (f : R → k) (x : Space k) := ∀ b : R, D b b = 1 → 2 < b 2 → Z11 0 x.2 b = f b
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem recover2 (h3 : (3:k)=0) (f : R → k) (x : Space k) (hx : Above 3 x) (h : sys2 f x) :
    x = Yform f (x.2 q42313210) (x.2 q42313211) := by
  apply above_ext 2 (by decide) hx (Yform_above _ _ _)
  intro b hb hh
  have hm := high2_mem b hb hh
  simp only [high2,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Yform42313210]
  · rw [Yform42313211]
  · rw [Yform42323210]
    have h42313210 := h q42313210 (by decide) (by decide)
    rw [row42313210] at h42313210
    linear_combination -h42313210
  · rw [Yform42313221]
    have h42313211 := h q42313211 (by decide) (by decide)
    rw [row42313211] at h42313211
    have h42323210 := h q42323210 (by decide) (by decide)
    rw [row42323210] at h42323210
    linear_combination h42313211 + h42323210
  · rw [Yform42323211]
    have h42323210 := h q42323210 (by decide) (by decide)
    rw [row42323210] at h42323210
    linear_combination h42323210
  · rw [Yform42313321]
    have h42313221 := h q42313221 (by decide) (by decide)
    rw [row42313221] at h42313221
    have h42323211 := h q42323211 (by decide) (by decide)
    rw [row42323211] at h42323211
    linear_combination h42313221 + h42323211
  · rw [Yform42323221]
    have h42323211 := h q42323211 (by decide) (by decide)
    rw [row42323211] at h42323211
    linear_combination h42323211
  · rw [Yform42314321]
    have h42313321 := h q42313321 (by decide) (by decide)
    rw [row42313321] at h42313321
    have h42323221 := h q42323221 (by decide) (by decide)
    rw [row42323221] at h42323221
    linear_combination h42313321 + h42323221
  · rw [Yform42323321]
    have h42323221 := h q42323221 (by decide) (by decide)
    rw [row42323221] at h42323221
    linear_combination h42323221
  · rw [Yform42324321]
    have h42323321 := h q42323321 (by decide) (by decide)
    rw [row42323321] at h42323321
    linear_combination h42323321
  · rw [Yform52314321]
    have h42314321 := h q42314321 (by decide) (by decide)
    rw [row42314321] at h42314321
    have h42323321 := h q42323321 (by decide) (by decide)
    rw [row42323321] at h42323321
    linear_combination -h42314321 - h42323321
  · rw [Yform52324321]
    have h42324321 := h q42324321 (by decide) (by decide)
    rw [row42324321] at h42324321
    linear_combination -h42324321
  · rw [Yform53314321]
    have h42324321 := h q42324321 (by decide) (by decide)
    rw [row42324321] at h42324321
    have h52314321 := h q52314321 (by decide) (by decide)
    rw [row52314321] at h52314321
    linear_combination -h42324321 + h52314321
  · rw [Yform52424321]
    have h52324321 := h q52324321 (by decide) (by decide)
    rw [row52324321] at h52324321
    have h53314321 := h q53314321 (by decide) (by decide)
    rw [row53314321] at h53314321
    linear_combination -h52324321 - h53314321
  · rw [Yform53324321]
    have h53314321 := h q53314321 (by decide) (by decide)
    rw [row53314321] at h53314321
    linear_combination -h53314321
  · rw [Yform53424321]
    have h52424321 := h q52424321 (by decide) (by decide)
    rw [row52424321] at h52424321
    linear_combination h52424321
  · rw [Yform63424321]
    have h53424321 := h q53424321 (by decide) (by decide)
    rw [row53424321] at h53424321
    linear_combination h53424321
  · rw [Yform63425321]
    have h63424321 := h q63424321 (by decide) (by decide)
    rw [row63424321] at h63424321
    linear_combination -h63424321
  · rw [Yform63425421]
    have h63425321 := h q63425321 (by decide) (by decide)
    rw [row63425321] at h63425321
    linear_combination -h63425321
  · rw [Yform63425431]
    have h63425421 := h q63425421 (by decide) (by decide)
    rw [row63425421] at h63425421
    linear_combination -h63425421
  · rw [Yform63425432]
    have h63425431 := h q63425431 (by decide) (by decide)
    rw [row63425431] at h63425431
    linear_combination -h63425431
end LiuA45.Orbit
end

/- Solve3 -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def Dform (f : R → k) (w : k) : Space k := projV 3 fun b =>
  if b = q52424321 then w else
  if b = q53424321 then f q52424321 else
  if b = q63424321 then f q53424321 else
  if b = q63425321 then -f q63424321 else
  if b = q63425421 then -f q63425321 else
  if b = q63425431 then -f q63425421 else
  if b = q63425432 then -f q63425431 else
  0
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform_above (f : R → k) (w : k) : Above 4 (Dform f w) := projV_above 3 _
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform52424321 (f : R → k) (w : k) : (Dform f w).2 q52424321 = w := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform53424321 (f : R → k) (w : k) : (Dform f w).2 q53424321 = f q52424321 := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform63424321 (f : R → k) (w : k) : (Dform f w).2 q63424321 = f q53424321 := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform63425321 (f : R → k) (w : k) : (Dform f w).2 q63425321 = -f q63424321 := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform63425421 (f : R → k) (w : k) : (Dform f w).2 q63425421 = -f q63425321 := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform63425431 (f : R → k) (w : k) : (Dform f w).2 q63425431 = -f q63425421 := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem Dform63425432 (f : R → k) (w : k) : (Dform f w).2 q63425432 = -f q63425431 := by
  simp +decide only [Dform,projV,ite_true,ite_false,true_and,and_true]
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
def sys3 (f : R → k) (x : Space k) := ∀ b : R, D b b = 1 → 3 < b 2 → Z11 0 x.2 b = f b
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem recover3 (h3 : (3:k)=0) (f : R → k) (x : Space k) (hx : Above 4 x) (h : sys3 f x) :
    x = Dform f (x.2 q52424321) := by
  apply above_ext 3 (by decide) hx (Dform_above _ _)
  intro b hb hh
  have hm := high3_mem b hb hh
  simp only [high3,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Dform52424321]
  · rw [Dform53424321]
    have h52424321 := h q52424321 (by decide) (by decide)
    rw [row52424321] at h52424321
    linear_combination h52424321
  · rw [Dform63424321]
    have h53424321 := h q53424321 (by decide) (by decide)
    rw [row53424321] at h53424321
    linear_combination h53424321
  · rw [Dform63425321]
    have h63424321 := h q63424321 (by decide) (by decide)
    rw [row63424321] at h63424321
    linear_combination -h63424321
  · rw [Dform63425421]
    have h63425321 := h q63425321 (by decide) (by decide)
    rw [row63425321] at h63425321
    linear_combination -h63425321
  · rw [Dform63425431]
    have h63425421 := h q63425421 (by decide) (by decide)
    rw [row63425421] at h63425421
    linear_combination -h63425421
  · rw [Dform63425432]
    have h63425431 := h q63425431 (by decide) (by decide)
    rw [row63425431] at h63425431
    linear_combination -h63425431
end LiuA45.Orbit
end

/- OrbitSuff -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem compat2 (f : R → k) (y : Space k) (h : sys2 f y) :
    f q52424321 + f q53324321 = 0 ∧ f q63425432 = 0 := by
  rw [← h q52424321 (by decide) (by decide),← h q53324321 (by decide) (by decide),
     ← h q63425432 (by decide) (by decide),row52424321,row53324321,row63425432,add_neg_cancel]
  exact ⟨rfl,rfl⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem compat3 (f : R → k) (d : Space k) (h : sys3 f d) : f q63425432 = 0 := by
  rw [← h q63425432 (by decide) (by decide),row63425432]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem solves1 (s a g l u v : k) (h3 : (3:k)=0) :
    sys1 s (Xform s a g l u v) := by
  intro b hb hh
  have hm := high1_mem b hb hh
  simp only [high1,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [row21211000,Xform21211100]
    all_goals ring
  · rw [row21211100,Xform21212100,Xform21211110]
    all_goals ring
  · rw [row21211110,Xform21212110,Xform21211111]
    all_goals ring
  · rw [row21212100,Xform31212100,Xform21212110]
    all_goals ring
  · rw [row21211111,Xform21212111]
    all_goals ring
  · rw [row21212110,Xform31212110,Xform21212210,Xform21212111]
    all_goals ring
  · rw [row31212100,Xform32212100,Xform31212110]
    all_goals ring
  · rw [row21212111,Xform31212111,Xform21212211]
    all_goals ring
  · rw [row21212210,Xform31212210,Xform21212211]
    all_goals ring
  · rw [row31212110,Xform32212110,Xform31212210,Xform31212111]
    linear_combination s * h3
  · rw [row32212100,Xform32212110]
    all_goals ring
  · rw [row21212211,Xform31212211,Xform21212221]
    all_goals ring
  · rw [row31212111,Xform32212111,Xform31212211]
    all_goals ring
  · rw [row31212210,Xform32212210,Xform31213210,Xform31212211]
    linear_combination v * h3
  · rw [row32212110,Xform32212210,Xform32212111]
    all_goals ring
  · rw [row21212221,Xform31212221]
    all_goals ring
  · rw [row31212211,Xform32212211,Xform31213211,Xform31212221]
    all_goals ring
  · rw [row31213210,Xform32213210,Xform31213211]
    all_goals ring
  · rw [row32212111,Xform32212211]
    all_goals ring
  · rw [row32212210,Xform32213210,Xform32212211]
    all_goals ring
  · rw [row31212221,Xform32212221,Xform31213221]
    all_goals ring
  · rw [row31213211,Xform32213211,Xform31213221]
    all_goals ring
  · rw [row32212211,Xform32213211,Xform32212221]
    all_goals ring
  · rw [row32213210,Xform42213210,Xform32213211]
    all_goals ring
  · rw [row31213221,Xform32213221,Xform31213321]
    all_goals ring
  · rw [row32212221,Xform32213221]
    all_goals ring
  · rw [row32213211,Xform42213211,Xform32213221]
    all_goals ring
  · rw [row42213210,Xform42313210,Xform42213211]
    all_goals ring
  · rw [row31213321,Xform32213321]
    all_goals ring
  · rw [row32213221,Xform42213221,Xform32213321]
    all_goals ring
  · rw [row42213211,Xform42313211,Xform42213221]
    all_goals ring
  · rw [row42313210,Xform42323210,Xform42313211]
    all_goals ring
  · rw [row32213321,Xform42213321]
    all_goals ring
  · rw [row42213221,Xform42313221,Xform42213321]
    all_goals ring
  · rw [row42313211,Xform42323211,Xform42313221]
    all_goals ring
  · rw [row42323210,Xform42323211]
    all_goals ring
  · rw [row42213321,Xform42313321,Xform42214321]
    all_goals ring
  · rw [row42313221,Xform42323221,Xform42313321]
    all_goals ring
  · rw [row42323211,Xform42323221]
    all_goals ring
  · rw [row42214321,Xform42314321]
    all_goals ring
  · rw [row42313321,Xform42323321,Xform42314321]
    all_goals ring
  · rw [row42323221,Xform42323321]
    all_goals ring
  · rw [row42314321,Xform52314321,Xform42324321]
    all_goals ring
  · rw [row42323321,Xform42324321]
    all_goals ring
  · rw [row42324321,Xform52324321]
    all_goals ring
  · rw [row52314321,Xform53314321,Xform52324321]
    all_goals ring
  · rw [row52324321,Xform53324321,Xform52424321]
    all_goals ring
  · rw [row53314321,Xform53324321]
    all_goals ring
  · rw [row52424321,Xform53424321]
    all_goals ring
  · rw [row53324321,Xform53424321]
    all_goals ring
  · rw [row53424321,Xform63424321]
    all_goals ring
  · rw [row63424321,Xform63425321]
    all_goals ring
  · rw [row63425321,Xform63425421]
    all_goals ring
  · rw [row63425421,Xform63425431]
    all_goals ring
  · rw [row63425431,Xform63425432]
    all_goals ring
  · rw [row63425432]
    all_goals ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem solves2 (f : R → k) (p q : k) (h23 : f q52424321 + f q53324321 = 0) (h29 : f q63425432 = 0) :
    sys2 f (Yform f p q) := by
  intro b hb hh
  have hm := high2_mem b hb hh
  simp only [high2,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [row42313210,Yform42323210,Yform42313211]
    all_goals ring
  · rw [row42313211,Yform42323211,Yform42313221]
    all_goals ring
  · rw [row42323210,Yform42323211]
    all_goals ring
  · rw [row42313221,Yform42323221,Yform42313321]
    all_goals ring
  · rw [row42323211,Yform42323221]
    all_goals ring
  · rw [row42313321,Yform42323321,Yform42314321]
    all_goals ring
  · rw [row42323221,Yform42323321]
    all_goals ring
  · rw [row42314321,Yform52314321,Yform42324321]
    all_goals ring
  · rw [row42323321,Yform42324321]
    all_goals ring
  · rw [row42324321,Yform52324321]
    all_goals ring
  · rw [row52314321,Yform53314321,Yform52324321]
    all_goals ring
  · rw [row52324321,Yform53324321,Yform52424321]
    all_goals ring
  · rw [row53314321,Yform53324321]
    all_goals ring
  · rw [row52424321,Yform53424321]
    all_goals ring
  · rw [row53324321,Yform53424321]
    linear_combination -h23
  · rw [row53424321,Yform63424321]
    all_goals ring
  · rw [row63424321,Yform63425321]
    all_goals ring
  · rw [row63425321,Yform63425421]
    all_goals ring
  · rw [row63425421,Yform63425431]
    all_goals ring
  · rw [row63425431,Yform63425432]
    all_goals ring
  · rw [row63425432]
    exact h29.symm
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem solves3 (f : R → k) (w : k) (h29 : f q63425432 = 0) :
    sys3 f (Dform f w) := by
  intro b hb hh
  have hm := high3_mem b hb hh
  simp only [high3,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [row52424321,Dform53424321]
    all_goals ring
  · rw [row53424321,Dform63424321]
    all_goals ring
  · rw [row63424321,Dform63425321]
    all_goals ring
  · rw [row63425321,Dform63425421]
    all_goals ring
  · rw [row63425421,Dform63425431]
    all_goals ring
  · rw [row63425431,Dform63425432]
    all_goals ring
  · rw [row63425432]
    exact h29.symm
end LiuA45.Orbit
end
