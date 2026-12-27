import Conjectures.OddPerfect.ZelinskyZ12First313.Bands
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103AValues0
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103AValues1
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103AValues2
import Conjectures.OddPerfect.ZelinskyZ12First103.R19D103AValues3

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Row19D103A
def cut (_x : ℕ) : ℕ :=
  281339

def at1409LL (y : ℕ) : ℕ :=
  (if y ≤ 205267 then at1409LLL y else at1409LLR y)

def at1409LR (y : ℕ) : ℕ :=
  (if y ≤ 226547 then at1409LRL y else at1409LRR y)

def at1409L (y : ℕ) : ℕ :=
  (if y ≤ 215797 then at1409LL y else at1409LR y)

def at1409RL (y : ℕ) : ℕ :=
  (if y ≤ 248587 then at1409RLL y else at1409RLR y)

def at1409RR (y : ℕ) : ℕ :=
  (if y ≤ 270493 then at1409RRL y else at1409RRR y)

def at1409R (y : ℕ) : ℕ :=
  (if y ≤ 259339 then at1409RL y else at1409RR y)

def at1409 (y : ℕ) : ℕ :=
  (if y ≤ 237683 then at1409L y else at1409R y)

def witness (_x y : ℕ) : ℕ :=
  at1409 y
end Z12Row19D103A

end Conjectures.OddPerfect.ZelinskyZ12First103
