import Conjectures.OddPerfect.ZelinskyZ12First103.Defs103
import Conjectures.OddPerfect.ZelinskyZ12First103.Division0
import Conjectures.OddPerfect.ZelinskyZ12First103.Division1

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! The sixteen rectangles below are excluded using their sixth-prime
interval only. The radical bounds in Rect.Holds are not needed. -/
namespace Z12Gen.Example103

open Z12Reduce Z12Sweep

private theorem toPossible {n y u v : ℕ} (h : Case param103 n y u v)
    (hyu : y < u) (huv : u < v) : Possible 13689215 13689216 y := by
  have hy : 13689216 < y := h.yB
  have hu : u.Prime := Nat.prime_of_mem_primeFactors (n := n)
    (by rw [← h.primes]; simp [Param.support])
  have hv : v.Prime := Nat.prime_of_mem_primeFactors (n := n)
    (by rw [← h.primes]; simp [Param.support])
  refine ⟨h.yp,h.yo,u,v,hu,hv,hyu,huv,by omega,?_,?_⟩
  · rw [show 13689216*(y-1)-13689215*y = y-13689216 by omega]
    exact h.uLo
  · have hs : (y-13689216)*(u*v) + 13689216*(y-1) + 1 = 13689216*(y-1)*(u+v) :=
      h.sum
    have hy1 : 1 ≤ y := by omega
    have hu1 : 1 ≤ u := by omega
    have hv1 : 1 ≤ v := by omega
    zify [hy.le,hy1,hu1,hv1] at hs ⊢
    linear_combination -hs

private theorem ofClear (b : Rect) (h : Clear 13689215 13689216 b.y0 b.y1) :
    Closed b := by
  intro n y u v hc hyu huv hr
  exact h y hr.1 hr.2.1 (toPossible hc hyu huv)

theorem close11 : Done 11 := ofClear (boxes.getD 11 ⟨0,0,0,0⟩) Division.pass11
theorem close16 : Done 16 := ofClear (boxes.getD 16 ⟨0,0,0,0⟩) Division.pass16
theorem close17 : Done 17 := ofClear (boxes.getD 17 ⟨0,0,0,0⟩) Division.pass17
theorem close18 : Done 18 := ofClear (boxes.getD 18 ⟨0,0,0,0⟩) Division.pass18
theorem close19 : Done 19 := ofClear (boxes.getD 19 ⟨0,0,0,0⟩) Division.pass19
theorem close20 : Done 20 := ofClear (boxes.getD 20 ⟨0,0,0,0⟩) Division.pass20
theorem close21 : Done 21 := ofClear (boxes.getD 21 ⟨0,0,0,0⟩) Division.pass21
theorem close22 : Done 22 := ofClear (boxes.getD 22 ⟨0,0,0,0⟩) Division.pass22
theorem close23 : Done 23 := ofClear (boxes.getD 23 ⟨0,0,0,0⟩) Division.pass23
theorem close24 : Done 24 := ofClear (boxes.getD 24 ⟨0,0,0,0⟩) Division.pass24
theorem close25 : Done 25 := ofClear (boxes.getD 25 ⟨0,0,0,0⟩) Division.pass25
theorem close26 : Done 26 := ofClear (boxes.getD 26 ⟨0,0,0,0⟩) Division.pass26
theorem close31 : Done 31 := ofClear (boxes.getD 31 ⟨0,0,0,0⟩) Division.pass31
theorem close32 : Done 32 := ofClear (boxes.getD 32 ⟨0,0,0,0⟩) Division.pass32
theorem close35 : Done 35 := ofClear (boxes.getD 35 ⟨0,0,0,0⟩) Division.pass35
theorem close36 : Done 36 := ofClear (boxes.getD 36 ⟨0,0,0,0⟩) Division.pass36

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
