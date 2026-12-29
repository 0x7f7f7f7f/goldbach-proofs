import Conjectures.LanglandsBridges.TenParameterContactChart.PotentialTrim

/-! Sparse expansions of the eight simple-root coordinates and ten marked
    field coordinates. Each row is checked against the root action. -/
namespace TC.Calc
open MvPolynomial

namespace Table

def p0 : Terms :=
  [(1,[26,33]), (-1,[24,35]), (1,[22,37]), (1,[14,46]), (1,[12,47]), (1,[7,52])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p0_eq : (formal γ₀).2 (e 0) = p0 := by decide +kernel

def p1 : Terms :=
  [(1,[29,30]), (-1,[28,32]), (1,[25,34]), (-1,[11,48]), (-1,[10,50]), (-1,[0,51])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p1_eq : (formal γ₀).2 (e 1) = p1 := by decide +kernel

def p2 : Terms :=
  [(-1,[23,36]), (1,[21,38]), (-1,[19,41]), (1,[16,43]), (1,[10,49]), (-1,[8,51])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p2_eq : (formal γ₀).2 (e 2) = p2 := by decide +kernel

def p3 : Terms :=
  [(-1,[20,39]), (1,[18,42]), (1,[14,45]), (1,[11,47]), (-1,[9,50]), (-1,[1,44])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p3_eq : (formal γ₀).2 (e 3) = p3 := by decide +kernel

def p4 : Terms :=
  [(1,[27,32]), (1,[19,40]), (1,[13,45]), (-1,[6,53]), (-1,[3,30]), (1,[1,43])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p4_eq : (formal γ₀).2 (e 4) = p4 := by decide +kernel

def p5 : Terms :=
  [(1,[28,31]), (-1,[24,34]), (-1,[21,37]), (-1,[18,41]), (-1,[15,44]), (1,[5,54])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p5_eq : (formal γ₀).2 (e 5) = p5 := by decide +kernel

def p6 : Terms :=
  [(1,[26,32]), (1,[23,35]), (1,[20,38]), (1,[17,42]), (-1,[4,55]), (-1,[3,29])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p6_eq : (formal γ₀).2 (e 6) = p6 := by decide +kernel

def p7 : Terms :=
  [(-1,[14,15,19]), (-1,[13,16,18]), (1,[13,14,21]), (1,[12,18,19]), (-1,[11,15,22]), (1,[11,13,24]), (-1,[11,12,27]), (1,[10,18,22]), (1,[10,14,27]), (-1,[9,15,25]), (1,[9,13,28]), (-1,[9,12,30]), (1,[9,10,33]), (1,[8,18,25]), (1,[8,14,30]), (-1,[8,11,33]), (-1,[7,21,25]), (1,[7,19,28]), (-1,[7,16,30]), (-1,[7,11,36]), (-1,[7,10,39]), (1,[6,24,25]), (-1,[6,22,28]), (-1,[6,16,33]), (-1,[6,14,36]), (-1,[6,12,39]), (1,[5,25,27]), (-1,[5,22,30]), (-1,[5,19,33]), (-1,[5,13,39]), (1,[4,27,28]), (-1,[4,24,30]), (-1,[4,21,33]), (-1,[4,18,36]), (-1,[4,15,39]), (-1,[2,2,55]), (-3,[2,56]), (-1,[2,27,29]), (-2,[2,26,30]), (1,[2,25,31]), (1,[2,24,32]), (-2,[2,23,33]), (-1,[2,22,34]), (1,[2,21,35]), (-2,[2,20,36]), (-1,[2,19,37]), (1,[2,18,38]), (-2,[2,17,39]), (1,[2,16,40]), (1,[2,15,42]), (1,[2,14,43]), (-1,[2,13,44]), (1,[2,12,45]), (1,[2,11,46]), (1,[2,10,47]), (-1,[2,9,48]), (-1,[2,8,50]), (-1,[2,7,51]), (-1,[2,6,52]), (1,[2,5,53]), (-1,[2,4,54]), (2,[2,3,28]), (4,[2,56]), (2,[2,27,29]), (2,[2,26,30]), (-2,[2,25,31]), (-2,[2,24,32]), (2,[2,23,33]), (2,[2,22,34]), (-2,[2,21,35]), (2,[2,20,36]), (2,[2,19,37]), (-2,[2,18,38]), (2,[2,17,39]), (-2,[2,16,40]), (-2,[2,15,42]), (-2,[2,14,43]), (2,[2,13,44]), (-2,[2,12,45]), (-2,[2,11,46]), (-2,[2,10,47]), (2,[2,9,48]), (2,[2,8,50]), (2,[2,7,51]), (2,[2,6,52]), (-2,[2,5,53]), (2,[2,4,54]), (-2,[2,3,28]), (1,[1,15,16]), (-1,[1,12,21]), (-1,[1,10,24]), (-1,[1,8,28]), (-1,[1,5,36]), (1,[1,2,41]), (-1,[0,21,22]), (1,[0,19,24]), (-1,[0,16,27]), (1,[0,9,36]), (1,[0,8,39]), (-1,[0,2,49])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem p7_eq : (formal γ₀).2 (e 7) = p7 := by decide +kernel

end Table
open Table

def H₀ : Terms := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7

set_option maxRecDepth 24000 in
theorem bare_eq : bare = H₀ := by
  have h : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide +kernel
  simp only [bare,h,List.flatMap_cons,List.flatMap_nil,p0_eq,p1_eq,p2_eq,p3_eq,
    p4_eq,p5_eq,p6_eq,p7_eq,List.append_nil,List.append_assoc,H₀]

def marked : Fin 10 → Terms := ![
  [(1,[])], [(1,[0])], [(-1,[22])], [(1,[37])], [(1,[16])], [(1,[33])], [(-1,[47])], [(-1,[55])], [(1,[44])], [(-1,[53])]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem marked_eq (j : Fin 10) : (formal γ₀).2 (-(β₀ (fieldRoots j))) = marked j := by
  revert j
  decide +kernel

end TC.Calc
