import Mathlib
-- Danus, Langlands_function_fields_fact_graph, facts/d15733fd28d61d76.md L141. Weight six obstruction in the least Levi.
-- Related manuscript https://jihaoliu.org/abs/2612.0205v1/.
namespace LeviSix

theorem full {k : Type} [Field k] [CharP k 2] (M : Matrix (Fin 6) (Fin 5) k)
    (h : ∀ x : Fin 5 → k, M.mulVec x = ![x 0 + x 1, x 0 + x 2, x 1,
      x 1 + x 2 + x 3, x 2 + x 4, x 3 + x 4]) (b : Fin 6 → k)
    (hb : b 2 + b 3 + b 4 + b 5 = 0) : ∃! x, M.mulVec x = b := by
  let u := b 0 - b 2
  let v := b 1 - u
  let w := b 3 - (b 2 + v)
  let z := b 4 - v
  have hh (a : k) : a + a = 0 := by
    have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    rw [← two_mul, h2, zero_mul]
  have hend : w + z = b 5 := by
    dsimp only [w, z]
    linear_combination hb - hh (b 2) - hh v - hh (b 5)
  refine ⟨![u, b 2, v, w, z], ?_, ?_⟩
  · change M.mulVec ![u, b 2, v, w, z] = b
    rw [h]
    funext i
    fin_cases i
    · exact sub_add_cancel (b 0) (b 2)
    · exact (show u + (b 1 - u) = b 1 by abel)
    · rfl
    · exact (show b 2 + v + (b 3 - (b 2 + v)) = b 3 by abel)
    · exact (show v + (b 4 - v) = b 4 by abel)
    · exact hend
  · intro y hy
    rw [h] at hy
    have h0 : y 0 + y 1 = b 0 := congrFun hy 0
    have h1 : y 0 + y 2 = b 1 := congrFun hy 1
    have h2 : y 1 = b 2 := congrFun hy 2
    have h3 : y 1 + y 2 + y 3 = b 3 := congrFun hy 3
    have h4 : y 2 + y 4 = b 4 := congrFun hy 4
    have hu : y 0 = u := by rw [h2] at h0; exact eq_sub_of_add_eq h0
    have hv : y 2 = v := by rw [hu] at h1; exact eq_sub_of_add_eq' h1
    have hw : y 3 = w := by rw [h2, hv] at h3; exact eq_sub_of_add_eq' h3
    have hz : y 4 = z := by rw [hv] at h4; exact eq_sub_of_add_eq' h4
    funext i
    fin_cases i
    · exact hu
    · exact h2
    · exact hv
    · exact hw
    · exact hz


theorem partialRows {k : Type} [Field k] (f : (Fin 5 → k) → (Fin 6 → k))
    (h : ∀ x, f x 2 + f x 3 + f x 4 + f x 5 = 0)
    (g : ∀ b : Fin 6 → k, b 2 + b 3 + b 4 + b 5 = 0 → ∃! x, f x = b)
    (b : Fin 6 → k) (j : Fin 6) (hj : 2 ≤ j.val) :
    ∃! x, ∀ i, i ≠ j → f x i = b i := by
  let total (v : Fin 6 → k) := v 2 + v 3 + v 4 + v 5
  have upd (z : k) : total (Function.update b j z) = total b - b j + z := by
    fin_cases j <;> simp (config := { decide := true }) [total] at hj ⊢ <;> ring
  let c := Function.update b j (b j - total b)
  have hc : total c = 0 := by unfold c; rw [upd]; ring
  obtain ⟨x,hx,hu⟩ := g c hc
  refine ⟨x,?_,?_⟩
  · intro i hi
    rw [hx]
    exact Function.update_of_ne hi _ _
  · intro y hy
    have ey : f y = Function.update b j (f y j) := by
      funext i
      by_cases hi : i = j
      · subst i
        rw [Function.update_self]
      · rw [Function.update_of_ne hi,hy i hi]
    have e : total (f y) = 0 := h y
    rw [ey,upd] at e
    have ez : f y j = b j - total b := by linear_combination e
    apply hu
    calc
      f y = Function.update b j (f y j) := ey
      _ = c := by rw [ez]


end LeviSix

theorem Conjectures.LanglandsBridges.DanusLeviWeightSixObstruction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (b : Fin 6 → k),
      let M : Matrix (Fin 6) (Fin 5) k :=
        !![1,1,0,0,0; 1,0,1,0,0; 0,1,0,0,0; 0,1,1,1,0; 0,0,1,0,1; 0,0,0,1,1]
      ((∃! x : Fin 5 → k, M.mulVec x = b) ↔ b 2 + b 3 + b 4 + b 5 = 0) ∧
      (∀ j : Fin 6, 2 ≤ j.val → ∃! x : Fin 5 → k, ∀ i, i ≠ j → M.mulVec x i = b i)) := by
  classical
  intro k _ _ b M
  have rows (x : Fin 5 → k) :
      M.mulVec x = ![x 0+x 1,x 0+x 2,x 1,x 1+x 2+x 3,x 2+x 4,x 3+x 4] := by
    funext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]
  have zero (x : Fin 5 → k) :
      M.mulVec x 2 + M.mulVec x 3 + M.mulVec x 4 + M.mulVec x 5 = 0 := by
    have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    rw [rows]
    change x 1 + (x 1 + x 2 + x 3) + (x 2 + x 4) + (x 3 + x 4) = 0
    linear_combination (x 1+x 2+x 3+x 4) * h2
  exact ⟨⟨fun ⟨x,hx,_⟩ => hx ▸ zero x, LeviSix.full M rows b⟩,
    LeviSix.partialRows M.mulVec zero (LeviSix.full M rows) b⟩
