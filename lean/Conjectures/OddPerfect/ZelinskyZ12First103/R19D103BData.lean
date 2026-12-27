import Conjectures.OddPerfect.ZelinskyZ12First313.Bands
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103BValues0
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103BValues1
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103BValues2
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103BValues3

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row19D103B
def cut (x : ℕ) : ℕ :=
  (if x ≤ 1427 then (if x ≤ 1423 then 103393 else 86539) else (if x ≤ 1429 then 79987 else (if x ≤ 1433 then 69499 else 58199)))

def at1423 (y : ℕ) : ℕ :=
  (if y ≤ 92863 then at1423L y else at1423R y)

def witness (x y : ℕ) : ℕ :=
  (if x ≤ 1427 then (if x ≤ 1423 then at1423 y else at1427 y) else (if x ≤ 1429 then at1429 y else (if x ≤ 1433 then at1433 y else at1439 y)))
end Z12Row19D103B

end Conjectures.OddPerfect.ZelinskyZ12First103
