import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Ad

noncomputable section
open scoped Classical
namespace EFC

def flag {K : Type} [CommRing K] (v : Space K) : Prop :=
  ∃ (w : List (L × K)) (r : K), r ≠ 0 ∧ (∀ p ∈ w, Rt p.1) ∧
    v = r • w.foldl (fun x₀ p => x p.1 p.2 x₀) (start K)
def expAct {K : Type} [Field K] (n v : Space K) : Space K :=
  v + ad n v + (2 : K)⁻¹ • ad n (ad n v)
def point {K : Type} [Field K] (n : Space K) := expAct n (start K)
def crit {K : Type} [Field K] (S : Finset L) (l u : L → K) (d : K) (v : Space K) : Prop :=
  flag v ∧ zeroTest S l v = 0 ∧ ad (A S l) v = 0 ∧ jet S u d v = 0

end EFC
