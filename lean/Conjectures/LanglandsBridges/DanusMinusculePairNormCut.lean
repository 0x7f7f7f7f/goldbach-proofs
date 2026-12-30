import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.DanusMinusculePairNormCut : (by
  classical
  exact
    ∀ (x : Fin 7 → ℕ),
      let B : Matrix (Fin 7) (Fin 7) ℕ :=
        !![24,12,16,8,18,12,6;12,7,8,4,9,6,3;16,8,12,6,12,8,4;
           8,4,6,4,6,4,2;18,9,12,6,15,10,5;12,6,8,4,10,8,4;6,3,4,2,5,4,3]
      let q := ∑ i, ∑ j, x i * B i j * x j
      ((q < 12 ∧ (∀ i, 2 ∣ ∑ j, B i j * x j)) ↔
        (x = 0 ∨ x = ![0,0,0,1,0,0,0] ∨ x = ![0,0,0,0,0,1,0]))) := by
  classical
  intro x B q
  constructor
  · rintro ⟨hq, par⟩
    have diag (i : Fin 7) : x i * B i i * x i < 12 := by
      apply lt_of_le_of_lt _ hq
      unfold q
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, x a * B a b * x b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun b => x i * B i b * x b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have ban (i : Fin 7) (h : 12 ≤ B i i) : x i = 0 := by
      by_contra! hn
      have l : 1 ≤ x i := by omega
      have e := Nat.mul_le_mul (Nat.mul_le_mul l h) l
      have := diag i
      omega
    have bit (i : Fin 7) (h : 3 ≤ B i i) : x i ≤ 1 := by
      by_contra! hn
      have l : 2 ≤ x i := by omega
      have e := Nat.mul_le_mul (Nat.mul_le_mul l h) l
      have := diag i
      omega
    have a := ban 0 (by decide)
    have b := bit 1 (by decide)
    have c := ban 2 (by decide)
    have d := bit 3 (by decide)
    have e := ban 4 (by decide)
    have f := bit 5 (by decide)
    have g := bit 6 (by decide)
    have h := par 1
    norm_num [q, B, Fin.sum_univ_succ, a, c, e] at h hq
    have bd : x 1 = 0 := by
      by_contra! nb
      have hb : x 1 = 1 := by omega
      have hg : x 6 = 1 := by omega
      rw [hb, hg] at hq
      norm_num at hq
      omega
    have gg : x 6 = 0 := by omega
    rw [bd, gg] at hq
    norm_num at hq
    by_cases hd : x 3 = 0
    · by_cases hf : x 5 = 0
      · left
        funext i
        fin_cases i <;> simp [a, bd, c, hd, e, hf, gg]
      · right; right
        have hf' : x 5 = 1 := by omega
        funext i
        fin_cases i <;> simp [a, bd, c, hd, e, hf', gg]
    · have hd' : x 3 = 1 := by omega
      have hf : x 5 = 0 := by
        by_contra! nf
        have hf' : x 5 = 1 := by omega
        rw [hd', hf'] at hq
        norm_num at hq
      right; left
      funext i
      fin_cases i <;> simp [a, bd, c, hd', e, hf, gg]
  · unfold q B
    rintro (rfl | rfl | rfl) <;> decide +kernel
