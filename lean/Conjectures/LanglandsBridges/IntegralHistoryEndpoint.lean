import Mathlib

theorem Conjectures.LanglandsBridges.IntegralHistoryEndpoint : (
by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] (p : G → ℕ),
      (∀ a : G, p a = 0 ↔ a = 0) →
      (∀ a b : G, p (a + b) ≤ max (p a) (p b)) →
      ∀ (n m : ℕ) (x y z : G),
        let step := fun (a b : ℕ) (u v w : G) =>
          let M := max a b
          let d := (a - b) + (b - a)
          let t := if d = 2 then 0 else 1
          d ≤ 2 ∧ a + b ≠ 1 ∧ 2 * p u ≤ M + t ∧
            2 * p v ≤ M + t + 1 ∧ p w ≤ M + (if d = 0 then 1 else 0)
        let B := n + m / 2
        let e := m % 2
        ((∃ (f : ℕ → ℕ) (X Y Z : ℕ → G),
            f 0 = 0 ∧ X 0 = 0 ∧ Y 0 = 0 ∧ Z 0 = 0 ∧
            f n = m ∧ X n = x ∧ Y n = y ∧ Z n = z ∧
            (∀ i : ℕ, i ≤ n → p (Y i) ≤ f i) ∧
            ∀ i : ℕ, i < n → step (f i) (f (i + 1))
              (X (i + 1) - X i) (Y (i + 1) - Y i) (Z (i + 1) - Z i)) ↔
          m ≤ B ∧ (m = 1 → 2 ≤ n) ∧ p y ≤ m ∧
            p z ≤ B ∧ 2 * p x ≤ B + e ∧ 2 * p y ≤ B + 1 + e)
) := by
  classical
  intro G _ p h0 hsum n m x y z step B e
  have hp := (h0 0).mpr rfl
  constructor
  · rintro ⟨f,X,Y,Z,hf,hX,hY,hZ,hm,hx,hy,hz,hy',hs⟩
    have diff (i : ℕ) (hi : i < n) : f i - f (i+1) + (f (i+1) - f i) ≤ 2 :=
      (hs i hi).1
    have left (i : ℕ) (hi : i ≤ n) : f i ≤ 2*i := by
      induction i with
      | zero => omega
      | succ i ih =>
        have := ih (by omega)
        have := diff i hi
        omega
    have right (i : ℕ) (hi : i ≤ n) : f i ≤ m + 2*(n-i) := by
      induction hi using Nat.decreasingInduction with
      | self => omega
      | of_succ i hi ih => have := diff i hi; omega
    have bound (i : ℕ) (hi : i ≤ n) :
        p (Z i) ≤ B ∧ 2 * p (X i) ≤ B + e ∧ 2 * p (Y i) ≤ B + 1 + e := by
      induction i with
      | zero => simp [hX,hY,hZ,hp]
      | succ i ih =>
        have hl := left i (by omega)
        have hr := right (i+1) hi
        have ho := ih (by omega)
        have h := hs i hi
        have plus (g : ℕ → G) :
            p (g (i+1)) ≤ max (p (g (i+1) - g i)) (p (g i)) := by
          simpa only [sub_add_cancel] using hsum (g (i+1)-g i) (g i)
        have hx' := plus X
        have hy'' := plus Y
        have hz' := plus Z
        dsimp only [step] at h
        unfold B e at *
        split_ifs at h <;> omega
    refine ⟨?_,?_,?_,?_⟩
    · have := left n le_rfl; unfold B; omega
    · intro h
      by_contra! hn
      interval_cases n
      · omega
      · have he := (hs 0 (by omega)).2.1
        simp [hf,hm,h] at he
    · simpa [hy,hm] using hy' n le_rfl
    · simpa only [hx,hy,hz] using bound n le_rfl
  · rintro ⟨hm,h1,hy,hz,hx,hy'⟩
    let J := if m % 2 = 0 ∧ B % 2 = 0 then B/2 - 1 else B/2
    let f := fun i : ℕ => min (2*i) (m+2*(n-i))
    let H := fun (v : G) (i : ℕ) => if i ≤ J then 0 else v
    have hmn : m ≤ 2*n := by unfold B at hm; omega
    have hj : n = 0 ∨ J < n := by unfold J B; split <;> omega
    have hn (v : G) (h : 2*p v ≤ 2*B+1+e) : H v n = v := by
      unfold H
      split
      · symm; apply (h0 _).mp; unfold B e at *; omega
      · rfl
    refine ⟨f,H x,H y,H z,by simp [f],by simp [H],by simp [H],by simp [H],
      by simp [f,hmn], hn x (by omega),hn y (by omega),hn z (by omega),?_,?_⟩
    · intro i hi
      unfold H f
      split
      · omega
      · unfold J B at *; split_ifs at * <;> omega
    · intro i hi
      have hb : f i - f (i+1) + (f (i+1) - f i) ≤ 2 ∧ f i + f (i+1) ≠ 1 := by
        unfold f
        omega
      refine ⟨hb.1,hb.2,?_⟩
      by_cases he : i = J
      · have hu (v : G) : H v (i+1) - H v i = v := by simp [he,H]
        rw [hu,hu,hu]
        unfold J at he
        unfold f B e at *
        split_ifs at he ⊢ <;> omega
      · have hu (v : G) : H v (i+1) - H v i = 0 := by
          unfold H
          split_ifs <;> first | exact sub_self _ | omega
        rw [hu,hu,hu,hp]
        omega

