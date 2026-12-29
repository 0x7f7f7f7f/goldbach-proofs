import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

variable {K : Type} [CommRing K] {a b : ℕ}

def hess (c : Cub K) (x : V K) : Mat K :=
  Matrix.of fun i j => ∑ k, c ![i,j,k] * x k

def qCub (K : Type) [CommRing K] [Algebra ℚ K] (c : Cub ℚ) : Cub K :=
  fun z => algebraMap ℚ K (c z)

def qTen (K : Type) [CommRing K] [Algebra ℚ K] (F : Ten ℚ a b) : Ten K a b :=
  fun x y => algebraMap ℚ K (F x y)

abbrev P := MvPolynomial (I × I) ℚ

def gen : Mat P := Matrix.of fun i j => MvPolynomial.X (i,j)

def R (c : Cub ℚ) : Subalgebra ℚ P :=
  Algebra.adjoin ℚ (Set.range (push gen (qCub P c)))

def ev (A : Mat ℚ) : P →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun p => A p.1 p.2

abbrev Func := Mat ℚ → ℚ
abbrev Bi := Mat ℚ → Mat ℚ → ℚ

def cubicAlg (c : Cub ℚ) : Subalgebra ℚ Func :=
  Algebra.adjoin ℚ (Set.range (fun z => fun A : Mat ℚ => push A c z))

def placeAlg (c d : Cub ℚ) (l r : Prop) : Subalgebra ℚ Bi :=
  Algebra.adjoin ℚ {f : Bi |
    (l ∧ ∃ z, f = fun A _ => push A c z) ∨
    (r ∧ ∃ z, f = fun _ B => push B d z) ∨
    (∃ i j, f = fun A B => pair A B i j)}

end MCV
