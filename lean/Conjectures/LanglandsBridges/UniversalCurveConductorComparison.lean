import Mathlib

theorem Conjectures.LanglandsBridges.UniversalCurveConductorComparison : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X]
      (χ : ℤ) (r : Bool → ℤ) (stalk : Bool → X → ℤ)
      (n : Bool → X → ℕ)
      (s : ∀ b x, Fin (n b x) → ℚ) (a : ∀ b x, Fin (n b x) → ℤ),
      let sw := fun b x =>
        ∑ j, s b x j * (a b x j : ℚ)
      let art := fun b x => (r b : ℚ) - stalk b x + sw b x
      let base := fun b => (χ : ℚ) * r b - ∑ x, sw b x
      let cover := fun (x : X) (m : ℕ) (b : Bool) =>
        ∑ u : Fin p, ((χ : ℚ) * r b -
          ∑ z : X, ∑ j : Fin (n b z),
            (if z = x ∧ u.val ≠ 0 then max (s b z j) (m : ℚ)
              else s b z j) * (a b z j : ℚ))
      (∀ b x j, 0 ≤ s b x j) →
      (∀ b x, (∑ j, a b x j) = r b) →
      r false = r true →
      (∀ x, stalk false x = stalk true x) →
      base false = base true →
      (∀ x : X, ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ p ∣ m ∧
        (∀ b j, s b x j < (m : ℚ)) ∧ cover x m false = cover x m true) →
      (∀ x : X, sw false x = sw true x ∧ art false x = art true x) ∧
      (∀ x : X, (r false : ℚ) + sw false x = (r true : ℚ) + sw true x)) := by
  classical
  intro p hp X _ χ r stalk n s a sw art base cover _ ha hr hs hb hc
  have hsw (x : X) : sw false x = sw true x := by
    obtain ⟨m,_,_,hm,hcov⟩ := hc x 0
    have calcCover (b : Bool) : cover x m b =
        (p : ℚ) * base b - ((p : ℚ)-1) * ((m : ℚ) * r b - sw b x) := by
      let δ := (m : ℚ) * r b - sw b x
      have he (u : Fin p) (z : X) :
          (∑ j : Fin (n b z), (if z = x ∧ u.val ≠ 0 then max (s b z j) (m : ℚ)
            else s b z j) * (a b z j : ℚ)) =
          sw b z + (if z = x then δ - (if u = 0 then δ else 0) else 0) := by
        by_cases hz : z = x
        · subst z
          by_cases hu : u = 0
          · subst u
            simp [sw]
          · have hn : u.val ≠ 0 := fun h => hu (Fin.ext h)
            have hmax (j : Fin (n b x)) : max (s b x j) (m : ℚ) = (m : ℚ) := max_eq_right (hm b j).le
            simp only [ne_eq, hn, not_false_eq_true, and_self, if_true, if_neg hu, sub_zero, hmax]
            rw [← Finset.mul_sum, ← Int.cast_sum, ha]
            dsimp [δ]
            ring
        · simp [hz, sw]
      unfold cover
      simp_rw [he, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      dsimp [δ, base]
      ring
    rw [calcCover, calcCover, hr, hb] at hcov
    have hpn : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one)
    exact sub_right_inj.mp (mul_left_cancel₀ hpn (sub_right_inj.mp hcov))
  exact ⟨fun x => ⟨hsw x, by simp only [art,hr,hs,hsw]⟩, fun x => by rw [hr,hsw]⟩
