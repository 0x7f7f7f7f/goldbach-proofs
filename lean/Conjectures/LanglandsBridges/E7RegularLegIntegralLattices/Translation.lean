import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Groups
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.GradingBasic

noncomputable section
open scoped Classical
namespace ERL

def readOut {K : Type} [CommRing K] (n : L → K) (a : L) : K :=
  if out a then n a else 0

def drift {K : Type} [CommRing K] (c : K) (n : L → K) (b : L) : K :=
  (∑ i : Fin 6, sign K (-e i.castSucc) (b + e i.castSucc) * readOut n (b + e i.castSucc)) +
    c * (sign K beta (b - beta) * readOut n (b - beta))

def action {K : Type} [Field K] (w : List (L × K)) : Op K :=
  (w.reverse.map (fun p => x p.1 p.2)).prod

def valid {K : Type} (w : List (L × K)) : Prop := ∀ p ∈ w, Rt p.1
def steps {K : Type} (S : Finset L) [Field K] (n : L → K) :=
  S.toList.map (fun b => (b, -(n b)))

def normalTest {k : Type} [Field k] (S : Finset L) (c : O k) (l : L → O k) : Prop :=
  (∀ g ∈ words (F k) Rt, Integral (g (fieldAt S c l)) →
    ∃ (d : ℕ) (n : L → F k), central S c n ∧ Same g (normal S d n)) ∧
  (∀ (d : ℕ) (n : L → F k), central S c n →
    Integral (normal S d n (fieldAt S c l)) ∧ normal S d n ∈ words (F k) Rt) ∧
  (∀ (d f : ℕ) (n z : L → F k), central S c n → central S c z →
    (Same (normal S d n) (normal S f z) ↔
      d = f ∧ ∀ b ∈ S, Level (ip (mu d) b) (n b - z b)))

end ERL
