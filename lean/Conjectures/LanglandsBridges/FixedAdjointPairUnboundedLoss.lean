import Mathlib

theorem Conjectures.LanglandsBridges.FixedAdjointPairUnboundedLoss : (by
  classical
  exact
    ∀ (K T : Type) [Field K] [CharZero K] [AddCommGroup T] [Module K T]
      (Y : List Bool → ℤ → Type) [∀ w M, AddCommGroup (Y w M)]
      [∀ w M, Module K (Y w M)]
      (ev : ∀ w M, T →ₗ[K] Y w M),
      let D := fun w : List Bool => (w.map (fun a => if a then (6 : ℕ) else 4)).sum
      let tail := fun l : ℕ => List.replicate l true
      let word := fun m : ℕ => [false, false] ++ tail m
      Function.Injective (ev [false] 4) →
      (∀ (w : List Bool) (M : ℤ) (l : ℕ),
        w ≠ [] → ev w M ≠ 0 →
        2 * M < 12 * (w.length : ℤ) → 4 * D w < l →
        ev (w ++ [false] ++ tail l) (M + 4 + 6 * (l : ℤ) - 1) ≠ 0) →
      (∀ (w : List Bool) (M : ℤ) (l : ℕ),
        w ≠ [] → ev w M ≠ 0 →
        M < (D w : ℤ) → 2 * D w < l →
        ev (w ++ tail l) (M + 6 * (l : ℤ) - 1) ≠ 0) →
      (Nontrivial T → ∀ d m : ℕ, 1 ≤ d → 17 * (13 ^ d - 1) / 12 ≤ m →
        ev (word m) (8 + 6 * (m : ℤ) - (d : ℤ)) ≠ 0) ∧
      ((∃ L : ℕ, ∀ m : ℕ,
        ev (word m) (8 + 6 * (m : ℤ) - ((L : ℤ) + 1)) = 0) → Subsingleton T)) := by
  classical
  intro K T _ _ _ _ Y _ _ ev D tail word h0 h1 h2
  suffices main : Nontrivial T → ∀ d m : ℕ, 1 ≤ d → 17 * (13 ^ d - 1) / 12 ≤ m →
      ev (word m) (8 + 6 * (m : ℤ) - (d : ℤ)) ≠ 0 by
    refine ⟨main, ?_⟩
    rintro ⟨L,h⟩
    by_contra! hn
    have e := main hn (L+1) _ (by omega) le_rfl
    push_cast at e
    exact e (h _)
  intro ht d
  have nonzero : ev [false] 4 ≠ 0 := by
    intro he
    obtain ⟨x,y,hxy⟩ := ht
    apply hxy
    apply h0
    rw [he]
    rfl
  induction d with
  | zero => intro m hd; omega
  | succ d ih =>
    intro m hd hm
    by_cases h : d = 0
    · subst d
      norm_num at hm
      have e := h1 [false] 4 m (by simp) nonzero (by simp) (by simp [D]; omega)
      rw [show (4:ℤ) + 4 + 6 * (m:ℤ) - 1 = 8 + 6 * (m:ℤ) - ((0 + 1:ℕ):ℤ) by omega] at e
      exact e
    let r := 17 * (13 ^ d - 1) / 12
    have hpow : 0 < 13 ^ d := by positivity
    rw [pow_succ] at hm
    have lo : 13 * r + 17 ≤ m := by unfold r; omega
    have eq : D (word r) = 8 + 6 * r := by
      simp [D,word,tail,List.sum_replicate,smul_eq_mul] <;> omega
    have e := h2 (word r) (8 + 6 * (r : ℤ) - (d : ℤ)) (m - r)
      (by simp [word]) (ih r (by omega) le_rfl) (by omega) (by omega)
    have hw : word r ++ tail (m-r) = word m := by
      simp only [word,tail,List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le (show r ≤ m by omega)]
    rw [hw, show 8 + 6 * (r : ℤ) - (d : ℤ) + 6 * ((m-r : ℕ) : ℤ) - 1 =
          8 + 6 * (m : ℤ) - ((d+1 : ℕ) : ℤ) by omega] at e
    exact e
