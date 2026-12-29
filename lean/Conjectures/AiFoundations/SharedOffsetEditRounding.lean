import Mathlib

theorem Conjectures.AiFoundations.SharedOffsetEditRounding : (by
  classical
  exact ∀ (V : Type) (E : V → V → Prop) (x z : V → ℝ) (q : V → V → ℤ),
    (∀ i, 0 ≤ x i ∧ 0 ≤ z i) →
    (∀ i j, E i j → (q i j : ℝ) ≤ x i + z j) →
    let X := fun (u : ℝ) (i : V) => ⌊x i + u⌋
    let Z := fun (u : ℝ) (i : V) => ⌊z i + 1 - u⌋
    ∀ u : ℝ, 0 < u → u < 1 →
      (∀ i, 0 ≤ X u i ∧ 0 ≤ Z u i) ∧
      (∀ i j, E i j → q i j ≤ X u i + Z u j) ∧
      ∀ i, ∀ b : ℤ, x i + z i < b →
        X u i + Z u i ≤ b ∧
        ∀ v : ℝ, 0 < v → v < 1 → |(X u i + Z u i) - (X v i + Z v i)| ≤ 1) := by
  intro V E x z q hn he X Z u hu hv
  have bounds (t : ℝ) (i j : V) :
      x i + z j - 1 < ((X t i + Z t j : ℤ) : ℝ) ∧
      ((X t i + Z t j : ℤ) : ℝ) ≤ x i + z j + 1 := by
    unfold X Z
    rw [Int.cast_add]
    constructor
    · linarith [Int.lt_floor_add_one (x i + t), Int.lt_floor_add_one (z j + 1 - t)]
    · linarith [Int.floor_le (x i + t), Int.floor_le (z j + 1 - t)]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨Int.floor_nonneg.mpr (by linarith [(hn i).1]), Int.floor_nonneg.mpr (by linarith [(hn i).2])⟩
  · intro i j hij
    have hh : (q i j : ℝ) < ((X u i + Z u j : ℤ) : ℝ) + 1 := by
      linarith [(bounds u i j).1, he i j hij]
    have hx : q i j < X u i + Z u j + 1 := by exact_mod_cast hh
    omega
  · intro i b hb
    constructor
    · have hh : ((X u i + Z u i : ℤ) : ℝ) < (b : ℝ) + 1 := by
        linarith [(bounds u i i).2]
      have hx : X u i + Z u i < b + 1 := by exact_mod_cast hh
      omega
    · intro v _ _
      have cmp (a c : ℝ) : X a i + Z a i < X c i + Z c i + 2 := by
        have hh : ((X a i + Z a i : ℤ) : ℝ) < ((X c i + Z c i : ℤ) : ℝ) + 2 := by
          linarith [(bounds a i i).2, (bounds c i i).1]
        exact_mod_cast hh
      rw [abs_le]
      have := cmp u v
      have := cmp v u
      omega
