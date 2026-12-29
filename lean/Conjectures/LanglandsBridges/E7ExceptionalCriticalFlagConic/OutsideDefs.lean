import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Ad

noncomputable section
open scoped Classical
namespace EFC

def system {K : Type} [CommRing K] (l : L → K) (n : Space K) : Prop :=
  ∀ a : L, reg a → l a + coord (ad (f K) n) a = 0

def rows (a : L) : Prop :=
  a = ![1,0,1,1,1,1,1] ∨
  a = ![1,1,1,1,1,1,1] ∨
  a = ![2,1,1,1,1,1,1] ∨
  a = ![2,1,1,1,2,1,1] ∨
  a = ![2,1,2,1,1,1,1] ∨
  a = ![2,1,2,1,2,1,1] ∨
  a = ![2,1,1,1,2,2,1] ∨
  a = ![3,1,2,1,2,1,1] ∨
  a = ![2,1,2,1,2,2,1] ∨
  a = ![3,2,2,1,2,1,1] ∨
  a = ![3,1,2,1,2,2,1] ∨
  a = ![3,2,2,1,2,2,1] ∨
  a = ![3,1,2,1,3,2,1] ∨
  a = ![3,2,2,1,3,2,1] ∨
  a = ![4,2,2,1,3,2,1] ∨
  a = ![4,2,3,1,3,2,1] ∨
  a = ![4,2,3,2,3,2,1]

end EFC
