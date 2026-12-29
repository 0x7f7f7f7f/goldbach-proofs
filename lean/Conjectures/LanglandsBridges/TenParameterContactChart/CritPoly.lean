import Conjectures.LanglandsBridges.TenParameterContactChart.Basic

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

variable {S T : Type} [CommRing S] [CommRing T]

def Dx (r : S) (q : Fin 10 → S) (x y : S) : S :=
  r * (5 * x ^ 4) + ∑ j, q j * (a j * x ^ (a j - 1)) * y ^ b j

def Dy (s : S) (q : Fin 10 → S) (x y : S) : S :=
  s * (3 * y ^ 2) + ∑ j, q j * x ^ a j * (b j * y ^ (b j - 1))

theorem map_poly (φ : S →+* T) (r s : S) (q : Fin 10 → S) (x y : S) :
    φ (poly r s q x y) = poly (φ r) (φ s) (fun j => φ (q j)) (φ x) (φ y) := by
  simp only [poly,map_add,map_mul,map_pow,map_sum]

theorem map_Dx (φ : S →+* T) (r : S) (q : Fin 10 → S) (x y : S) :
    φ (Dx r q x y) = Dx (φ r) (fun j => φ (q j)) (φ x) (φ y) := by
  simp [Dx,map_ofNat]

theorem map_Dy (φ : S →+* T) (s : S) (q : Fin 10 → S) (x y : S) :
    φ (Dy s q x y) = Dy (φ s) (fun j => φ (q j)) (φ x) (φ y) := by
  simp [Dy,map_ofNat]

abbrev J (m : ℕ) := Fin m ⊕ Fin m
abbrev Ring (m : ℕ) (S : Type) [CommRing S] := MvPolynomial (J m) S

variable {m : ℕ}

def family (r s : S) (q : Fin m → Fin 10 → S) (i : Fin m) : Ring m S :=
  poly (C r) (C s) (fun j => C (q i j)) (X (Sum.inl i)) (X (Sum.inr i))

theorem family_dx (r s : S) (q : Fin m → Fin 10 → S) (i : Fin m) :
    pderiv (Sum.inl i) (family r s q i) =
      Dx (C r) (fun j => C (q i j)) (X (Sum.inl i)) (X (Sum.inr i)) := by
  simp [family,poly,Dx,pderiv_X]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem family_dy (r s : S) (q : Fin m → Fin 10 → S) (i : Fin m) :
    pderiv (Sum.inr i) (family r s q i) =
      Dy (C s) (fun j => C (q i j)) (X (Sum.inl i)) (X (Sum.inr i)) := by
  simp [family,poly,Dy,pderiv_X]

theorem eval_family (r s : S) (q : Fin m → Fin 10 → S) (x y : Fin m → S) (i : Fin m) :
    eval (Sum.elim x y) (family r s q i) = poly r s (q i) (x i) (y i) := by
  simp [family,map_poly]

theorem eval_dx (r s : S) (q : Fin m → Fin 10 → S) (x y : Fin m → S) (i : Fin m) :
    eval (Sum.elim x y) (pderiv (Sum.inl i) (family r s q i)) = Dx r (q i) (x i) (y i) := by
  simp [family_dx,map_Dx]

theorem eval_dy (r s : S) (q : Fin m → Fin 10 → S) (x y : Fin m → S) (i : Fin m) :
    eval (Sum.elim x y) (pderiv (Sum.inr i) (family r s q i)) = Dy s (q i) (x i) (y i) := by
  simp [family_dy,map_Dy]

end TC.Crit
