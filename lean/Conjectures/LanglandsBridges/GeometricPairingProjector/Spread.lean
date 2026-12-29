import Mathlib

namespace GeoProj

theorem spread (k Ω S : Type*) [Field k] (n : ℕ) (m : Ω → S → ℕ)
    (U : Set (Ω → k)) (q : Ω → k) (B : Submodule k (Ω → k))
    (hm : ∀ i, (fun w => (m w i : k)) ∈ Submodule.span k U)
    (ha : ∀ a : List (Ω → k), a.length ≤ n → (∀ b, b ∈ a → b ∈ U) → q * a.prod ∈ B)
    (a : List (Ω → k)) (h : ∀ f ∈ a, ∃ (i : S) (r : k), f = fun w => (m w i : k) - r)
    (h₀ : a.length ≤ n) : q * a.prod ∈ B := by
  have aux (x : List (Ω → k)) (hx : ∀ f ∈ x, ∃ (i : S) (r : k), f = fun w => (m w i : k) - r)
      (l : List (Ω → k)) (hl : ∀ b ∈ l, b ∈ U) (hxl : x.length + l.length ≤ n) :
      q * (x.prod * l.prod) ∈ B := by
    induction x generalizing l with
    | nil => simpa using ha l (by simpa using hxl) hl
    | cons f x ih =>
      obtain ⟨i,r,rfl⟩ := hx f (List.mem_cons_self ..)
      have step := ih (fun a h => hx a (List.mem_cons_of_mem _ h))
      have base := step l hl (by simp only [List.length_cons] at hxl; omega)
      have mul (v : Ω → k) (hv : v ∈ Submodule.span k U) :
          v * (q * (x.prod * l.prod)) ∈ B := by
        induction hv using Submodule.span_induction with
        | mem v hv =>
          have he := step (v :: l) (by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hv
            · exact hl b hb) (by simp only [List.length_cons] at hxl ⊢; omega)
          rw [List.prod_cons] at he
          convert he using 1
          ring
        | zero => rw [zero_mul]; exact B.zero_mem
        | add u v _ _ hu hv => rw [add_mul]; exact B.add_mem hu hv
        | smul c u _ hu => rw [smul_mul_assoc]; exact B.smul_mem c hu
      have e : (fun w => (m w i : k) - r) = (fun w => (m w i : k)) - r • (1 : Ω → k) := by
        ext w
        simp
      rw [List.prod_cons,e]
      convert B.sub_mem (mul _ (hm i)) (B.smul_mem r base) using 1
      rw [Algebra.smul_def,Algebra.smul_def]
      ring
  simpa using aux a h [] (by simp) (by simpa using h₀)

end GeoProj
