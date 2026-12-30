import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusAffineGraphCone : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (δ : k), δ ≠ 0 →
      let S := {x : Fin 6 → k // x 0*x 5 - x 1*x 4 = δ*x 3^3 ∧ x 1 = 0 ∧ x 5 = 0}
      let C := {x : Fin 4 → k // x 0*x 3 = x 1^2}
      ∃ f : S → C, (∀ x, (f x).val = ![x.val 0^2,x.val 0*x.val 2,x.val 4,x.val 2^2]) ∧
        Function.Surjective f ∧
        (∀ x y, f x = f y ↔ (x.val 4 = y.val 4 ∧
          ((x.val 0 = y.val 0 ∧ x.val 2 = y.val 2) ∨
           (x.val 0 = -y.val 0 ∧ x.val 2 = -y.val 2))))) := by
  classical
  intro k _ _ _ δ _ S C
  let f : S → C := fun x => ⟨![x.val 0^2,x.val 0*x.val 2,x.val 4,x.val 2^2],by
    simp;ring⟩
  refine ⟨f,fun _ => rfl,?_,?_⟩
  · intro z
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.val 0) zero_lt_two
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (z.val 3) zero_lt_two
    have hab : (a*b)^2 = z.val 1 ^ 2 := by rw [mul_pow,ha,hb];exact z.property
    obtain ⟨t,ht,hb'⟩ : ∃ t : k, a*t = z.val 1 ∧ t^2 = z.val 3 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with e|e
      · exact ⟨b,e,hb⟩
      · exact ⟨-b,by rw [mul_neg,e,neg_neg], by rw [neg_sq,hb]⟩
    refine ⟨⟨![a,0,t,0,z.val 2,0],by simp⟩, Subtype.ext ?_⟩
    funext i
    fin_cases i <;> simp [f,ha,ht,hb']
  · intro x y
    constructor
    · intro h
      have hh (j : Fin 4) := congrFun (congrArg Subtype.val h) j
      have ha : x.val 0 ^ 2 = y.val 0 ^ 2 := hh 0
      have hb : x.val 2 ^ 2 = y.val 2 ^ 2 := hh 3
      have he : x.val 0 * x.val 2 = y.val 0 * y.val 2 := hh 1
      refine ⟨hh 2,?_⟩
      by_cases hy : y.val 0 = 0
      · have hx : x.val 0 = 0 := by simpa [hy] using ha
        simpa [hx,hy] using sq_eq_sq_iff_eq_or_eq_neg.mp hb
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with e|e
      · rw [e] at he
        exact Or.inl ⟨e,mul_left_cancel₀ hy he⟩
      · rw [e,neg_mul,neg_eq_iff_eq_neg,←mul_neg] at he
        exact Or.inr ⟨e,mul_left_cancel₀ hy he⟩
    · rintro ⟨he,⟨a,b⟩|⟨a,b⟩⟩ <;> apply Subtype.ext <;> simp [f,a,b,he]
