import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Witness

open Finset S24
open scoped Classical
noncomputable section
namespace OP

def BaseEst : Prop := ∀ {P L r n : ℕ} {u : ℝ} {z : Head}, 1 ≤ P → 1 ≤ r → r ≤ 4 →
    r ∣ L → goodHead P L n r z →
    (∀ D : ℕ, P^2 ≤ D → D ≤ Qmax P → u ≤ MT.mainSum L n D) →
    2*u + (dilErr P L L r 1 n z).re ≤ amount r n z

def SmallEst : Prop := ∀ {P L r n p : ℕ} {u : ℝ} {z : Head}, 1 ≤ P → 1 ≤ r →
    r ≤ 4 → r ∣ L → Free n → p.Prime → p.Coprime L → p^3 ≤ P →
    p ∣ z.1 → p ∣ z.2 → goodHead P L n r z → 0 < u →
    (∀ D : ℕ, P ≤ D → D ≤ Qmax P → |MT.mainSum (L*p) n D| ≤ 64*u) →
    amount r n z ≤ 512*u + ∑ j ∈ range 4, if p^j ∣ n then
      (dilErr P L (L*p) r (p^j) n z).re else 0

def ForceEst : Prop := ∀ {T L P Y n : ℕ} {u : ℝ}, 1000000 ≤ T → L = MT.level T →
    1 ≤ L → 1 ≤ P → 1 ≤ Y → L*Y ≤ P → Y^3 ≤ P → slab P n → Free n → ¬ Rep n → 0 < u →
    (∀ m : ℕ, 0 < m → m ≤ top P → (m.divisors.card:ℝ) ≤ u * Y / (64 * (L:ℝ)^2)) →
    (∀ D : ℕ, P^2 ≤ D → D ≤ Qmax P → u ≤ MT.mainSum L n D) →
    (∀ p : ℕ, p.Prime → T < p → ∀ D : ℕ, P ≤ D → D ≤ Qmax P →
      |MT.mainSum (L*p) n D| ≤ 64*u) →
    Win P L Y n (u/(64*(L:ℝ)^2*Y))

end OP
end
