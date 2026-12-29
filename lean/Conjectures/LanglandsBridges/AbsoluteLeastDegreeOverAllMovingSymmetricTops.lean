import Mathlib

theorem Conjectures.LanglandsBridges.AbsoluteLeastDegreeOverAllMovingSymmetricTops : (by
  classical
  exact
    ∀ (C : Type) (X : C → Type) (dimx : ∀ c, X c → ℕ)
      (star shriek : ∀ c, X c → ℤ → ℕ)
      (bundle : C)
      (top special cutGen cutSp near defect marked finalObj :
        List (Bool × ℕ) → C)
      (b : ℤ) (δ h : ℕ),
      let m := fun a : List (Bool × ℕ) => ((a.map (fun s : Bool × ℕ => s.2 + 1)).sum : ℕ)
      let low := fun (c : C) (t : ℤ) =>
        ∀ (x : X c) (j : ℤ), (j + (dimx c x : ℤ) < t → shriek c x j = 0)
      let hit := fun (c : C) (j : ℤ) => ∃ x : X c, star c x j ≠ 0
      low bundle b →
      (∀ a t, (low bundle t →
        low (top a) (t + (δ : ℤ) + 17 * (m a : ℤ) - 16 * (m a : ℤ)))) →
      (∀ a t, (low (top a) t → low (special a) t)) →
      (∀ a t, (low (top a) t → low (cutGen a) (t - 1))) →
      (∀ a t, (low (special a) t → low (cutSp a) (t - 1))) →
      (∀ a t, (low (cutGen a) t → low (near a) t)) →
      (∀ a (x : X (defect a)) j, (shriek (defect a) x j ≠ 0 →
        (∃ y : X (near a), dimx (near a) y = dimx (defect a) x ∧
          shriek (near a) y j ≠ 0) ∨
        (∃ y : X (cutSp a), dimx (cutSp a) y = dimx (defect a) x ∧
          shriek (cutSp a) y (j+1) ≠ 0))) →
      (∀ a t, (low (defect a) t → low (marked a) (t - (h : ℤ)))) →
      (∀ a t, (low (marked a) t → low (finalObj a) t)) →
      (∀ a, ∃ n : ℤ, ∀ j, (hit (finalObj a) j → n ≤ j)) →
      (∀ a j, (hit (finalObj a) j →
        (∀ i, (i < j → ¬ hit (finalObj a) i)) →
          ∃ x : X (finalObj a), star (finalObj a) x j ≠ 0 ∧
            shriek (finalObj a) x j ≠ 0)) →
      (∀ a (x : X (finalObj a)) j, (star (finalObj a) x j ≠ 0 →
        ∃ (s : ℕ) (n r : Fin s → ℕ), (∑ u, n u) = m a ∧
          (∀ u, 1 ≤ n u ∧ r u ≤ n u ∧ n u ≤ 3 * r u) ∧
          dimx (finalObj a) x ≤ ∑ u, (1 + (n u - r u)))) →
      (∃ i, hit (finalObj []) i) →
      (∀ a, low (finalObj a) (b + (δ : ℤ) + (m a : ℤ) - 2 - (h : ℤ))) ∧
      (∀ a j, (hit (finalObj a) j → b + (δ : ℤ) - 2 - (h : ℤ) ≤ j)) ∧
      ∃ q : ℤ, (∃ a, hit (finalObj a) q) ∧
        (∀ a j, (hit (finalObj a) j → q ≤ j))) := by
  classical
  intro C X d st sh bundle top sp gc sc near defect marked obj b δ h m low hit hb ht hs hg hc hn hd hm ho bounded both dims base
  have hl (a : List (Bool × ℕ)) : low (obj a) (b + (δ : ℤ) + (m a : ℤ) - 2 - (h : ℤ)) := by
    apply ho
    apply hm
    have ht' := ht a _ hb
    have near' := hn a _ (hg a _ ht')
    have cut' := hc a _ (hs a _ ht')
    intro x j hlt
    by_contra ne
    obtain (⟨y,hy,hy'⟩|⟨y,hy,hy'⟩) := hd a x j ne
    · exact hy' (near' y j (by omega))
    · exact hy' (cut' y (j+1) (by omega))
  have bound (a : List (Bool × ℕ)) (j : ℤ) (hj : hit (obj a) j) :
      b + (δ : ℤ) - 2 - (h : ℤ) ≤ j := by
    obtain ⟨l,h₁,h₂⟩ := Int.exists_least_of_bdd (bounded a) ⟨j,hj⟩
    obtain ⟨x,hx,hx'⟩ := both a l h₁ (fun i hi h' => (not_le_of_gt hi) (h₂ i h'))
    obtain ⟨s,n,r,he,hr,hx''⟩ := dims a x l hx
    have high : d (obj a) x ≤ m a := by
      apply hx''.trans
      rw [← he]
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨_,_,_⟩ := hr u
      omega
    have v := h₂ j hj
    have hlow := mt (hl a x l) hx'
    omega
  refine ⟨hl,bound,?_⟩
  obtain ⟨i,hi⟩ := base
  obtain ⟨q,hq,hq'⟩ := Int.exists_least_of_bdd (P := fun j => ∃ a, hit (obj a) j)
    ⟨_,fun j ⟨a,hj⟩ => bound a j hj⟩ ⟨i,[],hi⟩
  exact ⟨q,hq,fun a j h => hq' j ⟨a,h⟩⟩
