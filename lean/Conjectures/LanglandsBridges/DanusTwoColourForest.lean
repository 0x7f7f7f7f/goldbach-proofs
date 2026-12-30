import Mathlib

theorem Conjectures.LanglandsBridges.DanusTwoColourForest : (by
  classical
  exact
    ∀ (n : ℕ) (s : Finset (Fin n)) (p : Fin n → Fin n) (b : Fin n → ZMod 2),
      (∀ j ∈ s, p j < j) →
      let good := Finset.univ.filter (fun c : Fin n → ZMod 2 =>
        ∀ j ∈ s, c j - c (p j) = b j)
      good.card * 2^s.card = 2^n) := by
  classical
  intro n s p b hp good
  let D := fun (c : Fin n → ZMod 2) (j : Fin n) =>
    if j ∈ s then c j - c (p j) else c j
  have hi : Function.Injective D := by
    intro c d h
    funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have e := congrFun h j
      by_cases hj : j ∈ s
      · simpa [D, hj, ih (p j) (hp j hj)] using e
      · simpa [D, hj] using e
  let choices := fun j : Fin n => if j ∈ s then ({b j} : Finset (ZMod 2)) else Finset.univ
  have hm (c : Fin n → ZMod 2) : c ∈ good ↔ D c ∈ Fintype.piFinset choices := by
    rw [Fintype.mem_piFinset]
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      by_cases hj : j ∈ s
      · simpa [choices, D, hj] using h j hj
      · simp [choices, hj]
    · intro h j hj
      simpa [choices, D, hj] using h j
  have hc : good.card = (Fintype.piFinset choices).card := by
    refine Finset.card_bij (fun c _ => D c) (fun c h => (hm c).mp h)
      (fun _ _ _ _ h => hi h) ?_
    intro d hd
    obtain ⟨c, rfl⟩ := Finite.surjective_of_injective hi d
    exact ⟨c, (hm c).mpr hd, rfl⟩
  have hcard (j : Fin n) : (choices j).card = if j ∈ sᶜ then 2 else 1 := by
    by_cases hj : j ∈ s <;> simp [choices, hj, ZMod.card]
  rw [hc, Fintype.card_piFinset]
  simp only [hcard, Fintype.prod_ite_mem, Finset.prod_const, ← pow_add,
    Finset.card_compl_add_card, Fintype.card_fin]
