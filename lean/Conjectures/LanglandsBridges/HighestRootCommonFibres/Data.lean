import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Lattice

noncomputable section
open scoped Classical
namespace HRC
open EIC (L e ip Rt)

variable {n : ℕ}

def theta : L := ![6,3,4,2,5,4,3,2]
def alpha : L := e 7
def xi (j : Fin n) : L :=
  if j.val = 0 then theta else if n = 3 ∧ j.val = 1 then alpha else 0

def delta (i : Fin n) : L :=
  if n = 2 then (if i.val = 0 then theta - alpha else alpha)
  else theta - (if i.val = 0 then ![4,2,3,2,3,2,2,1] else
    if i.val = 1 then ![4,2,3,1,3,3,2,1] else ![4,2,2,1,4,3,2,1])

def beta (i : Fin n) : L := theta - delta i
def gamma (i j : Fin n) : L := xi j - delta i
def lam (i : Fin n) : L := (∑ j : Fin n, delta j) - n • delta i
def Aroot (a b : Fin n) : L := xi a - xi b

end HRC
