import Mathlib

noncomputable section
namespace PrefixH

abbrev Idx {N : ℕ} (j : Fin (N+1)) := {s : Finset (Fin N) // s.card = j.val}
abbrev Mat (F : Type) (N : ℕ) := Matrix (Fin N) (Fin N) F
abbrev Space (d : ℕ) := Fin d → ℝ

variable {F : Type} [Field F] {N d : ℕ}

def wedge (A : Mat F N) (j : Fin (N+1)) : Matrix (Idx j) (Idx j) F :=
  Matrix.of fun I J =>
    (A.submatrix (I.val.orderEmbOfFin I.property) (J.val.orderEmbOfFin J.property)).det

def normV (v : AddValuation F (WithTop ℝ)) (b : Fin N → ℝ) (f : Fin N → F) :=
  Finset.univ.inf fun i => v (f i) + (b i : WithTop ℝ)

def normE (v : AddValuation F (WithTop ℝ)) (b : Fin N → ℝ)
    (j : Fin (N+1)) (z : Idx j → F) :=
  Finset.univ.inf fun I => v (z I) + ((∑ i ∈ I.val, b i : ℝ) : WithTop ℝ)

def wt (q : Fin N → Space d →ₗ[ℝ] ℝ) (c : Fin N → ℝ) (x : Space d) (i : Fin N) :=
  c i + q i x

def lam (v : AddValuation F (WithTop ℝ)) (U : (Mat F N)ˣ) (b : Fin N → ℝ)
    (j : Fin (N+1)) (I : Idx j) :=
  (normE v b j (fun J => wedge (U : Mat F N) j J I)).untopD 0

def pref (v : AddValuation F (WithTop ℝ)) (U : (Mat F N)ˣ) (b : Fin N → ℝ)
    (q : Fin N → Space d →ₗ[ℝ] ℝ) (c : Fin N → ℝ) (j : Fin (N+1)) (x : Space d) :=
  (Finset.univ.sup fun I : Idx j =>
    (((∑ i : Fin N, if i ∈ I.val then (c i+q i x) else 0) - lam v U b j I : ℝ) : WithBot ℝ)).unbotD 0

def inc (S : Fin (N+1) → Space d → ℝ) (x : Space d) (i : Fin N) :=
  S i.succ x - S i.castSucc x

def phi (D : ℕ) (t : ℝ) :=
  let k : ℤ := ⌊(D:ℝ)*t⌋
  ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*t-k))/(D:ℝ)^2

def cell (D : ℕ) (β : Fin N → Space d →ₗ[ℝ] ℝ) (k : Fin N → ℤ) :=
  {x : Space d | ∀ i, (k i:ℝ)/(D:ℝ) ≤ β i x ∧ β i x ≤ ((k i:ℝ)+1)/(D:ℝ)}

def height (D : ℕ) (S : Fin (N+1) → Space d → ℝ) (x : Space d) :=
  ∑ i, phi D (inc S x i)

def hinge (S : Fin (N+1) → Space d → ℝ) (r : ℝ) (x : Space d) :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N+1) => S j x - (j.val:ℝ)*r

def topSum {N : ℕ} (y : Fin N → ℝ) (j : Fin (N+1)) :=
  (Finset.univ.sup fun I : Idx j => ((∑ i ∈ I.val, y i : ℝ) : WithBot ℝ)).unbotD 0

end PrefixH
