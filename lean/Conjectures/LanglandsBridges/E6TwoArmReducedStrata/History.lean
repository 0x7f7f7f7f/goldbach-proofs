import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms

noncomputable section
open scoped Classical
namespace ETS
namespace Chain

variable {k : Type} [Field k]

def root : ℕ → D
  | 0 => xR 0
  | 1 => xR 1
  | 2 => xR 2
  | 3 => xR 3
  | 4 => xR 4
  | 5 => xR 5
  | 6 => xR 6
  | 7 => xR 7
  | 8 => wR 0
  | 9 => wR 1
  | 10 => wR 2
  | 11 => wR 3
  | 12 => wR 4
  | 13 => wR 5
  | 14 => wR 6
  | 15 => wR 7
  | 16 => zR 0
  | 17 => zR 1
  | 18 => zR 2
  | 19 => zR 3
  | 20 => zR 4
  | 21 => zR 5
  | 22 => zR 6
  | 23 => zR 7
  | _ => 0

def val (x w z : Vec k) : ℕ → Pol k
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | 4 => x 4
  | 5 => x 5
  | 6 => x 6
  | 7 => x 7
  | 8 => w 0
  | 9 => w 1
  | 10 => w 2
  | 11 => w 3
  | 12 => w 4
  | 13 => w 5
  | 14 => w 6
  | 15 => w 7
  | 16 => z 0
  | 17 => z 1
  | 18 => z 2
  | 19 => z 3
  | 20 => z 4
  | 21 => z 5
  | 22 => z 6
  | 23 => z 7
  | _ => 0

def run (x w z : Vec k) : ℕ → Rws k
  | 0 => init k
  | i+1 => applyOne (val x w z i) (run x w z i) (root i)

def ht (s : D) : ℤ := ∑ i, s i
def negative (s : D) : Prop := ∃ i : Fin 6, s = (fun j => if j = i then -1 else 0)

end Chain

variable {k : Type} [Field k]

def word (len : D → ℕ) (f : Coord k) : Rws k := (xs ++ ws ++ zs).foldl (act len f) (init k)

end ETS
