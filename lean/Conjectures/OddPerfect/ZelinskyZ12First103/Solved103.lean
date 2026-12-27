import Conjectures.OddPerfect.ZelinskyZ12First103.Tail103
import Conjectures.OddPerfect.ZelinskyZ12First103.Rectangles
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103A
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103B
import Conjectures.OddPerfect.ZelinskyZ12Tail103Upper

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Finish103
open Z12Branch
open Z12Bands

open Zed08

theorem high : Clear 29355 29376 1439 4196 0 0 := by
  intro x y u v hx hx' _ _ ht
  obtain ⟨ho,hp,_,he⟩ := ht
  simp [List.pairwise_cons] at ho
  simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
    mul_one,← mul_assoc] at he
  exact Conjectures.OddPerfect.ZelinskyZ12Tail103Upper x y u v hx hx' (by omega) (by omega) (by omega)
    (hp x (by simp)).1 (hp y (by simp)).1 (hp u (by simp)).1 (hp v (by simp)).1 he

theorem regular103 : Clear 29355 29376 1399 4196 0 0 :=
  Clear.join_x (Clear.join_x Z12Row19D103A.cleared Z12Row19D103B.cleared)
    high

theorem noTail103 : NoTail 19 103 :=
  finish103 Z12Gen.Example103.all_closed regular103

theorem solved103 : Solved 19 103 :=
  of_noTail (by decide) (by decide) noTail103

end Finish103

end Conjectures.OddPerfect.ZelinskyZ12First103
