import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Solve
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Mix

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k]

def inU (a : ℕ) (p : Par k) : Pol k := pack (2*a) (fun j => p (0,j))
def inP (b : ℕ) (p : Par k) : Pol k := pack (2*b) (fun j => p (1,j))
def inH (s : ℕ) (p : Par k) : Pol k := pack s (fun j => p (2,j))
def inV (a b : ℕ) (p : Par k) : Pol k := trunc (2*b) (inU a p + inP b p)
def inY (a : ℕ) (p : Par k) := splitEven a (inU a p)
def inX (a : ℕ) (p : Par k) := splitOdd a (inU a p)
def inZ (a b : ℕ) (p : Par k) := splitEven b (inV a b p)
def inR (a b : ℕ) (p : Par k) := splitOdd b (inV a b p)
def inB (a b s : ℕ) (p : Par k) :=
  sol (2*b) s (inP b p) (shift (2*a) (numer (inX a p) (inY a p))) (inH s p)
def inC (a b s : ℕ) (p : Par k) :=
  vtr b (pivot (inX a p) (inY a p) (inR a b p) (inZ a b p)
    (splitOdd b (inB a b s p)) (splitEven b (inB a b s p)))

def outC (a b : ℕ) (f : Coord k) :=
  let x := coX (short a b) f
  let r := coZ (short a b) f
  coordC a b (x 0) (x 4) (r 0) (r 4) (coW (short a b) f)
def outB (a b : ℕ) (f : Coord k) := mix (outC a b f 3) (outC a b f 0)
def forward (a b s : ℕ) (f : Coord k) : Par k :=
  fun i => if i.1 = 0 then U f i.2 else if i.1 = 1 then P b f i.2 else
    (shift (2*b-s) (outB a b f)).coeff i.2

def parOk (a b s : ℕ) (p : Par k) : Prop :=
  (∀ j, (inU a p).coeff j = p (0,j)) ∧
  (∀ j, (inP b p).coeff j = p (1,j)) ∧
  (∀ j, (inH s p).coeff j = p (2,j)) ∧
  Polynomial.X ^ cut a b s ∣ inU a p ∧ lead (2*b) s (inP b p)

end ETS
