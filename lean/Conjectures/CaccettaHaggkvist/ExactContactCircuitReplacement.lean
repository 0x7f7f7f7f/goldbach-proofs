import Mathlib
theorem Conjectures.CaccettaHaggkvist.ExactContactCircuitReplacement : (∀ (Point : Type) (arc : Point → Point → Prop) (q : ℕ) (visit : Fin (q + 1) → Point) (i : Fin (q + 1)) (a : Point), 3 ≤ q → Function.Injective visit → (∀ j : Fin (q + 1), arc (visit j) (visit ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)) → (∀ j : Fin (q + 1), a ≠ visit j) → arc (visit i) a → arc a (visit ⟨(i.val + 2) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) → ∃ visit' : Fin (q + 1) → Point, Function.Injective visit' ∧ (∀ j : Fin (q + 1), arc (visit' j) (visit' ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)) ∧ visit' ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = a ∧ ∀ j : Fin (q + 1), j ≠ ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ → visit' j = visit j) := by
  intro Point arc q visit i a hq hinj hcirc ha hia hai
  have hi : i.val < q + 1 := i.isLt
  have hkey : ∀ x y : ℕ, x < q + 1 → y < q + 1 → (x + 1) % (q + 1) = (y + 1) % (q + 1) → x = y := by
    intro x y hx hy h
    by_cases hx1 : x + 1 < q + 1
    · by_cases hy1 : y + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at h
        omega
      · have hyq : y = q := by omega
        rw [hyq, Nat.mod_eq_of_lt hx1, Nat.mod_self] at h
        omega
    · have hxq : x = q := by omega
      by_cases hy1 : y + 1 < q + 1
      · rw [hxq, Nat.mod_self, Nat.mod_eq_of_lt hy1] at h
        omega
      · omega
  have hsucc : ((i.val + 1) % (q + 1) + 1) % (q + 1) = (i.val + 2) % (q + 1) := by
    by_cases h1 : i.val + 2 < q + 1
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < q + 1), Nat.mod_eq_of_lt h1]
    · by_cases h2 : i.val = q
      · rw [h2]
        have e1 : (q + 1) % (q + 1) = 0 := Nat.mod_self _
        have e2 : (0 + 1) % (q + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        have e3 : (q + 2) % (q + 1) = 1 := by
          have hle : q + 1 ≤ q + 2 := by omega
          rw [Nat.mod_eq_sub_mod hle]
          have : q + 2 - (q + 1) = 1 := by omega
          rw [this]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1, e2, e3]
      · have h3 : i.val + 1 = q := by omega
        have e1 : (i.val + 1) % (q + 1) = q := by
          rw [h3]
          exact Nat.mod_eq_of_lt (by omega)
        have e2 : (q + 1) % (q + 1) = 0 := Nat.mod_self _
        have e3 : (i.val + 2) % (q + 1) = 0 := by
          have : i.val + 2 = q + 1 := by omega
          rw [this]
          exact Nat.mod_self _
        rw [e1, e2, e3]
  have hne : (⟨(i.val + 2) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin (q + 1)) ≠ ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
    intro h
    have hv : (i.val + 2) % (q + 1) = (i.val + 1) % (q + 1) := congrArg Fin.val h
    by_cases h1 : i.val + 2 < q + 1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : i.val + 1 < q + 1)] at hv
      omega
    · by_cases h2 : i.val = q
      · rw [h2] at hv
        have e1 : (q + 2) % (q + 1) = 1 := by
          have hle : q + 1 ≤ q + 2 := by omega
          rw [Nat.mod_eq_sub_mod hle]
          have : q + 2 - (q + 1) = 1 := by omega
          rw [this]
          exact Nat.mod_eq_of_lt (by omega)
        have e2 : (q + 1) % (q + 1) = 0 := Nat.mod_self _
        rw [e1, e2] at hv
        omega
      · have h3 : i.val + 1 = q := by omega
        have e1 : (i.val + 2) % (q + 1) = 0 := by
          have : i.val + 2 = q + 1 := by omega
          rw [this]
          exact Nat.mod_self _
        have e2 : (i.val + 1) % (q + 1) = q := by
          rw [h3]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1, e2] at hv
        omega
  set s1 : Fin (q + 1) := ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ with hs1
  have hne' : (⟨(i.val + 2) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin (q + 1)) ≠ s1 := hne
  refine ⟨fun j => if j = s1 then a else visit j, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = s1
    · by_cases hy : y = s1
      · rw [hx, hy]
      · simp only [hx, hy, if_true, if_false] at hxy
        exact absurd hxy (ha y)
    · by_cases hy : y = s1
      · simp only [hx, hy, if_true, if_false] at hxy
        exact absurd hxy.symm (ha x)
      · simp only [hx, hy, if_false] at hxy
        exact hinj hxy
  · intro j
    by_cases hj : j = s1
    · have hsuccidx : (⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin (q + 1)) = ⟨(i.val + 2) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
        have hjv : j.val = (i.val + 1) % (q + 1) := congrArg Fin.val hj
        have hval : (j.val + 1) % (q + 1) = (i.val + 2) % (q + 1) := by
          rw [hjv]
          exact hsucc
        exact Fin.ext hval
      have e1 : (fun t => if t = s1 then a else visit t) j = a := by simp only [hj, if_true]
      have e2 : (fun t => if t = s1 then a else visit t) ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ = visit ⟨(i.val + 2) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
        rw [hsuccidx]
        simp only [hne', if_false]
      rw [e1, e2]
      exact hai
    · have e1 : (fun t => if t = s1 then a else visit t) j = visit j := by simp only [hj, if_false]
      by_cases hs : (⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin (q + 1)) = s1
      · have hji : j = i := by
          apply Fin.ext
          have hv : (j.val + 1) % (q + 1) = (i.val + 1) % (q + 1) := congrArg Fin.val hs
          exact hkey j.val i.val j.isLt i.isLt hv
        have e2 : (fun t => if t = s1 then a else visit t) ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ = a := by simp only [hs, if_true]
        rw [e1, e2, hji]
        exact hia
      · have e2 : (fun t => if t = s1 then a else visit t) ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ = visit ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := by simp only [hs, if_false]
        rw [e1, e2]
        exact hcirc j
  · simp only [if_true]
  · intro j hj
    simp only [hj, if_false]
