import Mathlib
import Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.Decomposition
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SignedBound
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.TotalBound
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.MiddleArcs

-- SPDX-License-Identifier: Apache-2.0

/-!
Goldbach for the full ring of integers of the pure quartic field generated
by the positive fourth root of three. The local obstruction comes from its
unique degree-one prime above two. The prime box excludes norm two.

The proof adapts the unit averaging and prime sampling argument of dhw1225
(2e79e8c715) to a field with two real places and one complex pair. The
complex coordinate is subdivided in logarithmic radius and angle. The
congruence levels are general ideals. Individual modules credit the
Apache-2.0 sources and the related quartic developments used here.
-/

theorem Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture : (by
  classical
  exact
    let nmQ3 (a b c d : ℤ) : ℤ :=
      a ^ 4 - 12 * a ^ 2 * b * d - 6 * a ^ 2 * c ^ 2 + 12 * a * b ^ 2 * c + 36 * a * c * d ^ 2 -
      3 * b ^ 4 + 18 * b ^ 2 * d ^ 2 - 36 * b * c ^ 2 * d + 9 * c ^ 4 - 27 * d ^ 4
    ∀ u v w z : ℤ,
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
        3 ≤ (nmQ3 a₁ b₁ c₁ d₁).natAbs ∧ (nmQ3 a₁ b₁ c₁ d₁).natAbs.Prime ∧
        3 ≤ (nmQ3 a₂ b₂ c₂ d₂).natAbs ∧ (nmQ3 a₂ b₂ c₂ d₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w ∧ d₁ + d₂ = z) ↔ Even (u + v + w + z)) := by
  have hh : ∀ z : Quartic3.Quad, Quartic3.Admissible z → Quartic3.Hit z := by
    refine Quartic3.Supply.representation ?_ ?_
    · intro t z r hz
      apply Quartic3.Blend.lower r hz
      intro b C η θ hb _ hη hθ hsmall hsep
      exact Quartic3.Low.signed hb hη.1 hθ hsmall hsep hz
    · intro t z r hz
      exact r.upper_result hz (Quartic3.Sparse.goal r)
  dsimp only
  intro u v w z
  simp only [← Quartic3.norm_expand]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,h₁,hx,h₂,hy,rfl,rfl,rfl,rfl⟩
    apply Quartic3.Hit.admissible (z := (a+e,b+f,c+g,d+h))
    exact ⟨(a,b,c,d),(e,f,g,h),⟨hx,h₁⟩,⟨hy,h₂⟩,rfl⟩
  intro hev
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,hx,hy,he⟩ := hh (u,v,w,z) hev
  change (a+e,b+f,c+g,d+h) = (u,v,w,z) at he
  simp only [Prod.mk.injEq] at he
  exact ⟨a,b,c,d,e,f,g,h,hx.2,hx.1,hy.2,hy.1,he⟩
