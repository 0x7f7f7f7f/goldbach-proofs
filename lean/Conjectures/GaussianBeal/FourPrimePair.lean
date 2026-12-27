import Mathlib
import Conjectures.GaussianBeal.FourFiveLarge.Height
import Conjectures.GaussianBeal.FourPrimePair.Order
import Conjectures.GaussianBeal.FourPrimePair.Finish

/- Apply the verified height estimate to both possible orders. Equal
sevens are handled by a fourth-power factorization of the difference,
and larger exponents by a direct bound on the two coordinates of c. -/

theorem Conjectures.GaussianBeal.FourPrimePair : (by
  classical
  exact ∀ q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime q → Nat.Prime r → 7 ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ q ≠ c ^ r) := by
  intro q r a b c
  dsimp only
  intro pq pr hq hr ha hb hc ab ac bc he
  obtain ⟨B,C⟩ := Gaussian47.bounds (@G45Large.heavy) pq hq hr ha hb hc ab ac bc he
  exact Gaussian47.close pq pr hq hr hb hc bc B C he
