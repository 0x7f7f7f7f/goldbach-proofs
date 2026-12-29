import Mathlib
import Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection.Orthogonality

theorem Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ε < 1/2 →
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
    ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E],
      let I := Fin 26
      let J := Fin 4
      let M := Matrix I I E
      let a := fun i j : J =>
        if i = j then (2 : E)
        else if i = 2 ∧ j = 1 then -2
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
      let der := fun X : M =>
        Matrix.of fun (x y : I × I) =>
          (if x.2 = y.2 then X x.1 y.1 else 0) +
          (if x.1 = y.1 then X x.2 y.2 else 0)
      ∀ (e f h : J → M) (P : Matrix (I × I) (I × I) E),
        e ≠ 0 →
        (∀ i j, h i * h j = h j * h i ∧
          h i * e j - e j * h i = a i j • e j ∧
          h i * f j - f j * h i = (-a i j) • f j ∧
          e i * f j - f j * e i = (if i = j then h i else 0)) →
        P * P = P → P.rank = 26 →
        (∀ i, P * der (e i) = der (e i) * P ∧ P * der (f i) = der (f i) * P) →
        ∀ n r t : ℕ, 1 ≤ n → 2*r ≤ n →
          let W := Fin t × (Fin n → I)
          let S := ((Fin r × Bool) ⊕ Fin (n-2*r)) ≃ Fin n
          let A := fun p : S => Matrix.of fun (x y : W) =>
            (if x.1 = y.1 ∧ ∀ j, x.2 (p (Sum.inr j)) = y.2 (p (Sum.inr j))
             then (1 : E) else 0) *
            ∏ i : Fin r,
              P (x.2 (p (Sum.inl (i,false))), x.2 (p (Sum.inl (i,true))))
                (y.2 (p (Sum.inl (i,false))), y.2 (p (Sum.inl (i,true))))
          let D := Submodule.span E {v : W → E | ∃ (p : S) (w : W → E), v = (A p).mulVec w}
          (r = 0 → D = ⊤) ∧
          (∀ (Y : Type) [AddCommGroup Y] [Module E Y] (g : (W → E) →ₗ[E] Y),
            (∀ v, g v = 0 → ∀ p : S, (A p).mulVec v = 0) → Set.InjOn g D) ∧
          (N ≤ n → (r : ℝ) ≤ (1/2 - ε) * (n : ℝ) →
            (1 - Real.exp (-c * (n : ℝ))) * (26 : ℝ)^n * t ≤
              (Module.finrank E ↥D : ℝ))) := by
  classical
  intro ε heps heps'
  obtain ⟨c,N,hc,hexp⟩ := MatchingB.exponential heps heps'
  refine ⟨c,N,hc,?_⟩
  intro E _ _ _ I J M a der e f h P he hr hp hd hcomm n r t _ hn W S A D
  have hder (X : M) : MatchingB.deriv X = der X := by
    ext i j;exact MatchingB.deriv_apply X i j
  have hcompat : MatchingB.Compatible P e f := by
    intro i
    unfold MatchingB.Central
    rw [hder,hder]
    exact hcomm i
  refine ⟨?_,?_,hexp E e f h P he hr hp hd hcompat n r t hn⟩
  · intro hz
    change MatchingB.D P n r t = ⊤
    rw [hz];exact MatchingB.zero_pairs P
  · intro Y _ _ g hg x hx y hy heq
    apply sub_eq_zero.mp
    exact MatchingB.joint_zero (e := e) (f := f) (h := h) (r := r) hr he hp hd hcompat
      (D.sub_mem hx hy) (hg (x-y) (by rw [map_sub,heq,sub_self]))
