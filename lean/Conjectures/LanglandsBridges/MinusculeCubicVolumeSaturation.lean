import Mathlib
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Classification

theorem Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation : (by
  classical
  exact
    ∃ A : ℕ, 0 < A ∧
      ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
        (w : Fin 27 → Fin 6 → ℤ),
        let Ctn := fun i j : Fin 6 =>
          if i = j then (2 : ℤ)
          else if (i,j) ∈ ({(0,1),(0,2),(2,3),(0,4),(4,5)} :
                    Finset (Fin 6 × Fin 6)) ∨
                  (j,i) ∈ ({(0,1),(0,2),(2,3),(0,4),(4,5)} :
                    Finset (Fin 6 × Fin 6)) then -1 else 0
        let op := fun (i : Fin 6) (s : ℤ) (r t : Fin 27) =>
          if ∀ j, w r j = w t j + s * Ctn i j then (1 : E) else 0
        let Word := fun n : ℕ => Fin n → Fin 27
        let inv := fun (a b : ℕ) (F : Word a → Word b → E) =>
          ∀ (i : Fin 6) (s : ℤ), (s = 1 ∨ s = -1) →
            ∀ (x : Word a) (y : Word b),
              (∑ j : Fin a, ∑ t : Fin 27,
                op i s (x j) t * F (Function.update x j t) y) =
              (∑ j : Fin b, ∑ t : Fin 27,
                op i s t (y j) * F x (Function.update y j t))
        let alt := fun z : Word 27 =>
          (Matrix.of (fun i j : Fin 27 => if z i = j then (1 : E) else 0)).det
        Function.Injective w →
        (∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
          ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0) →
        (∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
          ∀ j : Fin 6, w t j = w r j - w r i * Ctn i j) →
        ∀ C D : Word 3 → E,
          C ≠ 0 → D ≠ 0 →
          (∀ (z : Word 3) (π : Equiv.Perm (Fin 3)), C (z ∘ π) = C z ∧ D (z ∘ π) = D z) →
          inv 3 0 (fun x _ => C x) → inv 0 3 (fun _ y => D y) →
          let spanDisjoint := fun (m n : ℕ) (left right : Prop) =>
            Submodule.span E {f : Word m → Word n → E |
              ∃ (r s t : ℕ)
                (u : ((Fin r × Fin 3) ⊕ Fin t) ≃ Fin m)
                (v : ((Fin s × Fin 3) ⊕ Fin t) ≃ Fin n),
                (left ∨ r = 0) ∧ (right ∨ s = 0) ∧
                ∀ x y, f x y =
                  (∏ j : Fin r, C (fun i => x (u (Sum.inl (j,i))))) *
                  (∏ j : Fin s, D (fun i => y (v (Sum.inl (j,i))))) *
                  (∏ j : Fin t, if x (u (Sum.inr j)) = y (v (Sum.inr j)) then (1 : E) else 0)}
          ∀ (a b : ℕ) (F : Word a → Word b → E), inv a b F →
            ∀ k l : ℕ, (k = 0 ∨ A * (a+b+1) ≤ k) →
              (l = 0 ∨ A * (a+b+1) ≤ l) → 0 < k+l →
              ∀ (p : (Fin a ⊕ (Fin k × Fin 27)) ≃ Fin (a+k*27))
                (q : (Fin b ⊕ (Fin l × Fin 27)) ≃ Fin (b+l*27))
                (c d : E), c ≠ 0 → d ≠ 0 →
                (fun (x : Word (a+k*27)) (y : Word (b+l*27)) => F (fun i => x (p (Sum.inl i))) (fun i => y (q (Sum.inl i))) *
                    (∏ j : Fin k, c * alt (fun i => x (p (Sum.inr (j,i))))) *
                    (∏ j : Fin l, d * alt (fun i => y (q (Sum.inr (j,i))))))
                  ∈ spanDisjoint (a+k*27) (b+l*27) (0 < k) (0 < l)) := by
  obtain ⟨A, hA, h⟩ := MCV.standard_of_rational MCV.rational_case
  refine ⟨A, hA, ?_⟩
  intro E _ _ _ w Ctn op Word inv alt hw hi hr
  exact MCV.of_standard (w := w) ⟨hw, hi, hr⟩ (h E)
