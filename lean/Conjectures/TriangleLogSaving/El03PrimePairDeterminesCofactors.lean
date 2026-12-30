import Mathlib

theorem prime_pair_determines_cofactors {n P Q a₁ b₁ a₂ b₂ : ℕ}
    (hP : P.Prime) (hQ : Q.Prime) (hPQ : P ≠ Q)
    (hnP : n < P ^ 2) (hnQ : n < Q ^ 2)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ * P + b₁ * Q = n) (h₂ : a₂ * P + b₂ * Q = n) :
    a₁ < Q ∧ b₁ < P ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hPQn : n < P * Q := by
    by_contra h
    push_neg at h
    nlinarith [hnP, hnQ, h, hP.pos, hQ.pos,
      Nat.mul_le_mul hnP.le hnQ.le]
  have haQ : ∀ {a b : ℕ}, 0 < b → a * P + b * Q = n → a < Q := by
    intro a b hb hab
    by_contra h
    push_neg at h
    have h1 : P * Q ≤ a * P := by rw [Nat.mul_comm P Q]; exact Nat.mul_le_mul_right P h
    have h2 : 0 < b * Q := Nat.mul_pos hb hQ.pos
    omega
  have hbP : ∀ {a b : ℕ}, 0 < a → a * P + b * Q = n → b < P := by
    intro a b ha hab
    by_contra h
    push_neg at h
    have h1 : P * Q ≤ b * Q := Nat.mul_le_mul_right Q h
    have h2 : 0 < a * P := Nat.mul_pos ha hP.pos
    omega
  have key : ∀ {a b a' b' : ℕ}, 0 < b → 0 < b' →
      a * P + b * Q = n → a' * P + b' * Q = n → a ≤ a' → a = a' := by
    intro a b a' b' hb hb' hab hab' hle
    have ha'Q : a' < Q := haQ hb' hab'
    have hmul : a * P ≤ a' * P := Nat.mul_le_mul_right P hle
    have hb'le : b' ≤ b := by
      have h3 : b' * Q ≤ b * Q := by omega
      exact Nat.le_of_mul_le_mul_right h3 hQ.pos
    have hdiff : (a' - a) * P = (b - b') * Q := by
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    have hdvd : Q ∣ (a' - a) * P := ⟨b - b', by rw [hdiff, Nat.mul_comm]⟩
    rcases (Nat.Prime.dvd_mul hQ).mp hdvd with hdvd | hdvd
    · have hlt : a' - a < Q := by omega
      have : a' - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · exfalso
      have hQP : Q = P := by
        rcases (Nat.dvd_prime hP).mp hdvd with h | h
        · have := hQ.two_le; omega
        · exact h
      exact hPQ hQP.symm
  have haa : a₁ = a₂ := by
    rcases le_total a₁ a₂ with hle | hle
    · exact key hb₁ hb₂ h₁ h₂ hle
    · exact (key hb₂ hb₁ h₂ h₁ hle).symm
  subst haa
  have hbb : b₁ = b₂ := by
    have h3 : b₁ * Q = b₂ * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ.pos h3
  exact ⟨haQ hb₁ h₁, hbP ha₁ h₁, rfl, hbb⟩

theorem Conjectures.TriangleLogSaving.El03PrimePairDeterminesCofactors : (∀ {n P Q a₁ b₁ a₂ b₂ : ℕ}, P.Prime → Q.Prime → P ≠ Q → n < P ^ 2 → n < Q ^ 2 → 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ → a₁ * P + b₁ * Q = n → a₂ * P + b₂ * Q = n → a₁ < Q ∧ b₁ < P ∧ a₁ = a₂ ∧ b₁ = b₂) := by
  exact prime_pair_determines_cofactors
