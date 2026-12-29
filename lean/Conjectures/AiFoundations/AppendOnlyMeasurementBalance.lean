import Mathlib

theorem Conjectures.AiFoundations.AppendOnlyMeasurementBalance : (by
  classical
  exact ∀ (I R : Type) [Fintype I] [Fintype R] (M : R → I → ℤ) (F G : ℤ → ℝ),
    (∀ a k, M a k = 0 ∨ M a k = 1) →
    (∀ i j : I, i ≠ j → ∃ σ : R ≃ R, ∀ a k,
      M (σ a) k = if k = i then M a j else if k = j then M a i else M a k) →
    (∀ x y : ℤ, y+3 ≤ x → F (x-2)+F (y+2) ≤ F x+F y) →
    (∀ x y : ℤ, y+3 ≤ x → G (x-2)+G (y+2) ≤ G x+G y) →
    ∀ (k : I) (m : I → ℤ), (∀ i, 0 ≤ m i) →
    let cost := fun (H : ℤ → ℝ) (v : I → ℤ) => ∑ a, H (∑ i, M a i * v i)
    let add := fun (v : I → ℤ) (i : I) => v i + if i = k then 1 else 0
    ∃ n : I → ℤ, (∀ i, 0 ≤ n i) ∧ (∑ i, n i) = (∑ i, m i) ∧
      (∀ i, 2 ∣ n i-m i) ∧ cost F n ≤ cost F m ∧ cost G (add n) ≤ cost G (add m) ∧
      ∀ i j, n i ≤ n j+3 ∧ add n i ≤ add n j+3 ∧ (i ≠ k → j ≠ k → n i ≤ n j+2)) := by
  classical
  intro I R _ _ M F G hM hσ hF hG k m hm cost add
  let move := fun (v : I → ℤ) (i j l : I) =>
    v l + (if l = i then -2 else 0) + (if l = j then 2 else 0)
  have adjust (i j : I) (hij : i ≠ j) (v w : I → ℤ)
      (h : ∀ l, l ≠ i → l ≠ j → w l = v l) :
      (∑ l, w l) = (∑ l, v l) + (w i - v i) + (w j - v j) := by
    have hh (l : I) : w l = v l + (if l = i then w i-v i else 0) +
        (if l = j then w j-v j else 0) := by
      by_cases hi : l = i
      · subst l
        simp [hij]
      by_cases hj : l = j
      · subst l
        simp [hij.symm]
      simp [hi,hj,h l hi hj]
    rw [Finset.sum_congr rfl (fun l _ => hh l)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have improve (H : ℤ → ℝ)
      (hH : ∀ x y : ℤ, y+3 ≤ x → H (x-2)+H (y+2) ≤ H x+H y)
      (v : I → ℤ) (i j : I) (hij : i ≠ j) (hgap : v j + 3 ≤ v i) :
      cost H (move v i j) ≤ cost H v := by
    obtain ⟨σ, hs⟩ := hσ i j hij
    let A := fun (a : R) (w : I → ℤ) => ∑ l, M a l * w l
    have hmoved (a : R) : A a (move v i j) = A a v - 2*M a i + 2*M a j := by
      have e := adjust i j hij (fun l => M a l * v l) (fun l => M a l * move v i j l)
        (by intro l hi hj; simp [move, hi, hj])
      unfold A
      rw [e]
      simp only [move, ite_true, ite_eq_right hij, ite_eq_right hij.symm]
      ring
    have hswap (a : R) : A (σ a) v = A a v + (M a j - M a i)*(v i - v j) := by
      have e := adjust i j hij (fun l => M a l * v l) (fun l => M (σ a) l * v l)
        (by intro l hi hj; simp [hs, hi, hj])
      unfold A
      rw [e, hs a i, hs a j]
      simp only [ite_true, ite_eq_right hij.symm]
      ring
    have pair (a : R) : H (A a (move v i j)) + H (A (σ a) (move v i j)) ≤
        H (A a v) + H (A (σ a) v) := by
      rw [hmoved, hmoved, hswap, hs a i, hs a j]
      simp only [ite_true, ite_eq_right hij.symm]
      rcases hM a i with hi|hi <;> rcases hM a j with hj|hj <;>
        simp only [hi,hj,zero_sub,sub_zero,sub_self,zero_mul,one_mul,mul_zero,mul_one,add_zero,neg_mul]
      · exact le_rfl
      · rw [add_comm (H (A a v + 2)), add_comm (H (A a v))]
        apply hH
        omega
      · apply hH
        omega
      · simp
    have hf := Finset.sum_le_sum (s := Finset.univ) (fun a _ => pair a)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun a => H (A a (move v i j))), Equiv.sum_comp σ (fun a => H (A a v))] at hf
    change (∑ a, H (A a (move v i j))) ≤ ∑ a, H (A a v)
    linarith
  let good := fun n : I → ℤ => (∀ i, 0 ≤ n i) ∧ (∑ i, n i) = (∑ i, m i) ∧
      (∀ i, 2 ∣ n i-m i) ∧ cost F n ≤ cost F m ∧ cost G (add n) ≤ cost G (add m)
  let pot := fun n : I → ℤ => (∑ i, (n i)^2).toNat
  let possible := fun t : ℕ => ∃ n, good n ∧ pot n = t
  have hex : ∃ t, possible t :=
    ⟨pot m, m, ⟨hm, rfl, fun i => by simp, le_rfl, le_rfl⟩, rfl⟩
  obtain ⟨n, ⟨hn, hsum, hpar, hfn, hgn⟩, hpot⟩ := Nat.find_spec hex
  refine ⟨n, hn, hsum, hpar, hfn, hgn, ?_⟩
  intro i j
  by_contra hbad
  have hgap : n j + 3 ≤ n i ∧ add n j + 3 ≤ add n i := by
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [add, hi, hj] at hbad ⊢ <;> omega
  have hij : i ≠ j := fun h => by subst j; omega
  let w := move n i j
  have wi : w i = n i - 2 := by simp [w, move, hij]; omega
  have wj : w j = n j + 2 := by simp [w, move, hij.symm]
  have wo (l : I) (hi : l ≠ i) (hj : l ≠ j) : w l = n l := by simp [w, move, hi, hj]
  have hw : good w := by
    refine ⟨?_, ?_, ?_, (improve F hF n i j hij hgap.1).trans hfn, ?_⟩
    · intro l
      by_cases hi : l = i
      · rw [hi, wi]
        have := hn j
        omega
      by_cases hj : l = j
      · rw [hj, wj]
        have := hn j
        omega
      rw [wo l hi hj]
      exact hn l
    · rw [adjust i j hij n w wo, wi, wj, hsum]
      omega
    · intro l
      specialize hpar l
      by_cases hi : l = i
      · subst l
        rw [wi]
        omega
      by_cases hj : l = j
      · subst l
        rw [wj]
        omega
      rw [wo l hi hj]
      exact hpar
    · have hcomm : add w = move (add n) i j := by
        funext l
        dsimp only [add, w, move]
        omega
      rw [hcomm]
      exact (improve G hG (add n) i j hij hgap.2).trans hgn
  have hmin : Nat.find hex ≤ pot w := Nat.find_min' hex ⟨w, hw, rfl⟩
  have hlt : (∑ l, (w l)^2) < ∑ l, (n l)^2 := by
    rw [adjust i j hij (fun l => (n l)^2) (fun l => (w l)^2)
      (by intro l hi hj; rw [wo l hi hj]), wi, wj]
    nlinarith only [hgap.1]
  have hpos : 0 ≤ ∑ l, (w l)^2 := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  unfold pot at hpot hmin
  omega

