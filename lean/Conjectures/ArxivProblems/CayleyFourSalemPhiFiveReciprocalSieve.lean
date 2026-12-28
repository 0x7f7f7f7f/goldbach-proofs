import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiFiveReciprocalSieve : ∀ A B C D : ℤ, (((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = 1 ∨ ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = 4 ∨ ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = 25) → ((C = 0 ∧ A = B) ∨ (A = 0 ∧ D = B) ∨ (D = 0 ∧ A = C) ∨ (B = 0 ∧ D = C) ∨ (D = A ∧ C = B)) → (((C = 0 ∧ A = B) ∧ (A ^ 2 + A * D - D ^ 2 = 1 ∨ A ^ 2 + A * D - D ^ 2 = (-1) ∨ A ^ 2 + A * D - D ^ 2 = 5 ∨ A ^ 2 + A * D - D ^ 2 = (-5))) ∨ ((A = 0 ∧ D = B) ∧ (B ^ 2 + B * C - C ^ 2 = 1 ∨ B ^ 2 + B * C - C ^ 2 = (-1) ∨ B ^ 2 + B * C - C ^ 2 = 5 ∨ B ^ 2 + B * C - C ^ 2 = (-5))) ∨ ((D = 0 ∧ A = C) ∧ (A ^ 2 + A * B - B ^ 2 = 1 ∨ A ^ 2 + A * B - B ^ 2 = (-1) ∨ A ^ 2 + A * B - B ^ 2 = 5 ∨ A ^ 2 + A * B - B ^ 2 = (-5))) ∨ ((B = 0 ∧ D = C) ∧ (A ^ 2 - A * C - C ^ 2 = 1 ∨ A ^ 2 - A * C - C ^ 2 = (-1) ∨ A ^ 2 - A * C - C ^ 2 = 5 ∨ A ^ 2 - A * C - C ^ 2 = (-5))) ∨ ((D = A ∧ C = B) ∧ (A ^ 2 - 3 * A * B + B ^ 2 = 1 ∨ A ^ 2 - 3 * A * B + B ^ 2 = (-1) ∨ A ^ 2 - 3 * A * B + B ^ 2 = 5 ∨ A ^ 2 - 3 * A * B + B ^ 2 = (-5)))) := by
  intro A B C D hres hrec
  have hmod : ∀ x y : ℤ, x ^ 2 + x * y - y ^ 2 ≠ 2 ∧ x ^ 2 + x * y - y ^ 2 ≠ (-2) := by
    intro x y
    constructor
    · intro h
      have h5 : (x : ZMod 5) ^ 2 + (x : ZMod 5) * (y : ZMod 5) - (y : ZMod 5) ^ 2 = 2 := by
        have hc := congrArg (fun t : ℤ => (t : ZMod 5)) h
        push_cast at hc
        exact hc
      have hall : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 ≠ 2 := by decide
      exact hall _ _ h5
    · intro h
      have h5 : (x : ZMod 5) ^ 2 + (x : ZMod 5) * (y : ZMod 5) - (y : ZMod 5) ^ 2 = (-2) := by
        have hc := congrArg (fun t : ℤ => (t : ZMod 5)) h
        push_cast at hc
        exact hc
      have hall : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 ≠ (-2) := by decide
      exact hall _ _ h5
  have key : ∀ T : ℤ, (T ^ 2 = 1 ∨ T ^ 2 = 4 ∨ T ^ 2 = 25) → T ≠ 2 → T ≠ (-2) → (T = 1 ∨ T = (-1) ∨ T = 5 ∨ T = (-5)) := by
    intro T hT h2 hm2
    have hle : T ^ 2 ≤ 25 := by rcases hT with h | h | h <;> omega
    have hb1 : -5 ≤ T := by nlinarith [sq_nonneg (T + 5), hle]
    have hb2 : T ≤ 5 := by nlinarith [sq_nonneg (T - 5), hle]
    interval_cases T <;> try norm_num at hT <;> try norm_num at h2 <;> try norm_num at hm2 <;> norm_num
  rcases hrec with ⟨hC, hAB⟩ | ⟨hA, hD⟩ | ⟨hD, hAC⟩ | ⟨hB, hD⟩ | ⟨hD, hC⟩
  · have hid : ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = (A ^ 2 + A * D - D ^ 2) ^ 2 := by rw [hC, hAB]; ring
    have hT : (A ^ 2 + A * D - D ^ 2) ^ 2 = 1 ∨ (A ^ 2 + A * D - D ^ 2) ^ 2 = 4 ∨ (A ^ 2 + A * D - D ^ 2) ^ 2 = 25 := by
      rcases hres with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hne2 : A ^ 2 + A * D - D ^ 2 ≠ 2 := by
      have h := (hmod A D).1
      rwa [show A ^ 2 + A * D - D ^ 2 = A ^ 2 + A * D - D ^ 2 from by ring] at h
    have hnem2 : A ^ 2 + A * D - D ^ 2 ≠ (-2) := by
      have h := (hmod A D).2
      rwa [show A ^ 2 + A * D - D ^ 2 = A ^ 2 + A * D - D ^ 2 from by ring] at h
    exact Or.inl ⟨⟨hC, hAB⟩, key _ hT hne2 hnem2⟩
  · have hid : ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = (B ^ 2 + B * C - C ^ 2) ^ 2 := by rw [hA, hD]; ring
    have hT : (B ^ 2 + B * C - C ^ 2) ^ 2 = 1 ∨ (B ^ 2 + B * C - C ^ 2) ^ 2 = 4 ∨ (B ^ 2 + B * C - C ^ 2) ^ 2 = 25 := by
      rcases hres with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hne2 : B ^ 2 + B * C - C ^ 2 ≠ 2 := by
      have h := (hmod B C).1
      rwa [show B ^ 2 + B * C - C ^ 2 = B ^ 2 + B * C - C ^ 2 from by ring] at h
    have hnem2 : B ^ 2 + B * C - C ^ 2 ≠ (-2) := by
      have h := (hmod B C).2
      rwa [show B ^ 2 + B * C - C ^ 2 = B ^ 2 + B * C - C ^ 2 from by ring] at h
    exact Or.inr (Or.inl ⟨⟨hA, hD⟩, key _ hT hne2 hnem2⟩)
  · have hid : ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = (A ^ 2 + A * B - B ^ 2) ^ 2 := by rw [hD, hAC]; ring
    have hT : (A ^ 2 + A * B - B ^ 2) ^ 2 = 1 ∨ (A ^ 2 + A * B - B ^ 2) ^ 2 = 4 ∨ (A ^ 2 + A * B - B ^ 2) ^ 2 = 25 := by
      rcases hres with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hne2 : A ^ 2 + A * B - B ^ 2 ≠ 2 := by
      have h := (hmod A B).1
      rwa [show A ^ 2 + A * B - B ^ 2 = A ^ 2 + A * B - B ^ 2 from by ring] at h
    have hnem2 : A ^ 2 + A * B - B ^ 2 ≠ (-2) := by
      have h := (hmod A B).2
      rwa [show A ^ 2 + A * B - B ^ 2 = A ^ 2 + A * B - B ^ 2 from by ring] at h
    exact Or.inr (Or.inr (Or.inl ⟨⟨hD, hAC⟩, key _ hT hne2 hnem2⟩))
  · have hid : ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = (A ^ 2 - A * C - C ^ 2) ^ 2 := by rw [hB, hD]; ring
    have hT : (A ^ 2 - A * C - C ^ 2) ^ 2 = 1 ∨ (A ^ 2 - A * C - C ^ 2) ^ 2 = 4 ∨ (A ^ 2 - A * C - C ^ 2) ^ 2 = 25 := by
      rcases hres with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hne2 : A ^ 2 - A * C - C ^ 2 ≠ 2 := by
      have h := (hmod A (-C)).1
      rwa [show A ^ 2 + A * (-C) - (-C) ^ 2 = A ^ 2 - A * C - C ^ 2 from by ring] at h
    have hnem2 : A ^ 2 - A * C - C ^ 2 ≠ (-2) := by
      have h := (hmod A (-C)).2
      rwa [show A ^ 2 + A * (-C) - (-C) ^ 2 = A ^ 2 - A * C - C ^ 2 from by ring] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hB, hD⟩, key _ hT hne2 hnem2⟩)))
  · have hid : ((A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) ^ 2 - (A ^ 2 - A * C - A * D + B ^ 2 - B * D + C ^ 2 + D ^ 2) * (A * B - A * C - A * D + B * C - B * D + C * D) - (A * B - A * C - A * D + B * C - B * D + C * D) ^ 2) = (A ^ 2 - 3 * A * B + B ^ 2) ^ 2 := by rw [hD, hC]; ring
    have hT : (A ^ 2 - 3 * A * B + B ^ 2) ^ 2 = 1 ∨ (A ^ 2 - 3 * A * B + B ^ 2) ^ 2 = 4 ∨ (A ^ 2 - 3 * A * B + B ^ 2) ^ 2 = 25 := by
      rcases hres with h | h | h
      · exact Or.inl (by rw [← hid]; exact h)
      · exact Or.inr (Or.inl (by rw [← hid]; exact h))
      · exact Or.inr (Or.inr (by rw [← hid]; exact h))
    have hne2 : A ^ 2 - 3 * A * B + B ^ 2 ≠ 2 := by
      have h := (hmod (A - 2 * B) B).1
      rwa [show (A - 2 * B) ^ 2 + (A - 2 * B) * B - B ^ 2 = A ^ 2 - 3 * A * B + B ^ 2 from by ring] at h
    have hnem2 : A ^ 2 - 3 * A * B + B ^ 2 ≠ (-2) := by
      have h := (hmod (A - 2 * B) B).2
      rwa [show (A - 2 * B) ^ 2 + (A - 2 * B) * B - B ^ 2 = A ^ 2 - 3 * A * B + B ^ 2 from by ring] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hD, hC⟩, key _ hT hne2 hnem2⟩)))
