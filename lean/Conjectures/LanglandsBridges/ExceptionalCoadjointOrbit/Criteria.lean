import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Descent

noncomputable section
open scoped Classical
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (k : Type) [Field k]

def Criterion : Prop :=
  (∀ i, wt a i < p * (p+1)) ∧
  Regular a p k ∧ Raise a p (Polynomial k) ∧ TopOK a p k ∧
  ∃ q : Fin n, ∃ b : Fin n → k, RankOK a p k q ∧ Joint a p q b

def Result : Prop :=
  ∃ (q : Fin n) (C D : Fin n → MvPolynomial (Fin n) k)
    (E : Slot r n → MvPolynomial (Fin n) k) (R : Fin n → MvPolynomial (Slot r n) k),
    wt a q = p+1 ∧
    (∀ x : Fin n → k,
      ev C (ev D x) = x ∧ ev D (ev C x) = x ∧ ev R (ev E x) = x ∧
      ev (pol a p k) x = ev E (power p q (ev C x))) ∧
    (∀ (s : k) (x : Fin n → k),
      ev C (sc (wt a) s x) = sc (wt a) s (ev C x) ∧
      ev E (sc (newwt a p q) s x) = sc (ow a) s (ev E x)) ∧
    Kernel a p q k D ∧ Additive a p q k D

end ECO
