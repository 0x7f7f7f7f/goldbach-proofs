import Mathlib

theorem Conjectures.LanglandsBridges.DanusPieriThresholdMinor : (by
  classical
  exact
    ∀ (n : ℕ) (a b : Fin n → ℕ),
      StrictAnti a → StrictAnti b →
      Matrix.det (fun i j => if b i ≥ a j then (1:ℤ) else 0) =
        if (∀ i, b i ≥ a i) ∧ (∀ i j : Fin n, i.val+1=j.val → a i > b j)
        then 1 else 0) := by
  intro n a b ha hb
  by_cases hcond : (∀ i, b i ≥ a i) ∧ (∀ i j : Fin n, i.val+1=j.val → a i > b j)
  · rw [if_pos hcond]
    obtain ⟨h1, h2⟩ := hcond
    refine (Matrix.det_of_upperTriangular ?_).trans ?_
    rotate_left
    · apply Finset.prod_eq_one
      intro i _
      exact if_pos (h1 i)
    · intro i j hij
      have hij' : j < i := hij
      have hlt : j.val < i.val := hij'
      have h3 := h2 j ⟨j.val+1, by omega⟩ rfl
      have h4 : b i ≤ b ⟨j.val+1, by omega⟩ := hb.antitone (by rw [Fin.le_def]; exact hlt)
      exact if_neg (by omega)
  · rw [if_neg hcond]
    by_contra hdet
    apply hcond
    obtain ⟨c, hc⟩ : ∃ c : Fin n → ℕ, ∀ i j, b i ≥ a j ↔ c i ≤ j.val := by
      refine ⟨fun i => (Finset.univ.filter (fun j => b i < a j)).card, fun i j => ?_⟩
      constructor
      · intro h
        have hs : Finset.univ.filter (fun j => b i < a j) ⊆ Finset.Iio j := by
          intro l hl
          rw [Finset.mem_filter] at hl
          rw [Finset.mem_Iio]
          by_contra hn
          have := ha.antitone (not_lt.mp hn)
          have := hl.2
          omega
        have := Finset.card_le_card hs
        rwa [Fin.card_Iio] at this
      · intro h
        by_contra hn
        have hs : Finset.Iic j ⊆ Finset.univ.filter (fun j => b i < a j) := by
          intro l hl
          rw [Finset.mem_Iic] at hl
          rw [Finset.mem_filter]
          have := ha.antitone hl
          exact ⟨Finset.mem_univ _, by omega⟩
        have h5 := Finset.card_le_card hs
        rw [Fin.card_Iic] at h5
        have h6 : (Finset.univ.filter (fun j => b i < a j)).card ≤ j.val := h
        omega
    have hlt : ∀ i, c i < n := by
      intro i
      by_contra hn
      apply hdet
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      refine if_neg fun h => ?_
      have := (hc i j).mp h
      omega
    have hinj : ∀ i j, i < j → c i < c j := by
      intro i j hij
      have hle : c i ≤ c j := by
        have h1 := (hc j ⟨c j, hlt j⟩).mpr le_rfl
        have h2 := hb hij
        exact (hc i ⟨c j, hlt j⟩).mp (by omega)
      refine lt_of_le_of_ne hle fun heq => hdet ?_
      apply Matrix.det_zero_of_row_eq hij.ne
      funext l
      have : (b i ≥ a l) ↔ (b j ≥ a l) := by rw [hc, hc, heq]
      simp only [this]
    have hge : ∀ m (h : m < n), m ≤ c ⟨m, h⟩ := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro h
        have h1 := ih (by omega)
        have h2 := hinj ⟨m, by omega⟩ ⟨m+1, h⟩ (by rw [Fin.lt_def]; exact Nat.lt_succ_self m)
        omega
    have hup : ∀ d m (h : m < n), m + d + 1 = n → c ⟨m, h⟩ ≤ m := by
      intro d
      induction d with
      | zero =>
        intro m h h1
        have := hlt ⟨m, h⟩
        omega
      | succ d ih =>
        intro m h h1
        have h3 := ih (m+1) (by omega) (by omega)
        have h2 := hinj ⟨m, h⟩ ⟨m+1, by omega⟩ (by rw [Fin.lt_def]; exact Nat.lt_succ_self m)
        omega
    constructor
    · intro i
      exact (hc i i).mpr (hup (n - i.val - 1) i.val i.isLt (by omega))
    · intro i j hij
      by_contra hn
      have h1 := (hc j i).mp (not_lt.mp hn)
      have h2 := hge j.val j.isLt
      have h3 : c ⟨j.val, j.isLt⟩ = c j := rfl
      omega
