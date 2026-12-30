import Mathlib

theorem Conjectures.LanglandsBridges.V29Part9PinnedCentralizerFibres : (by
  classical
  exact
    ∀ (k Γ H : Type) [Field k] [CharZero k] [Group Γ] [Group H]
      (n : ℕ) (ε : Γ →* ℤˣ),
      let M := Matrix (Fin n) (Fin n) k
      let J : M := Matrix.of fun i j : Fin n =>
        if i.val + j.val + 1 = n then (-1 : k)^i.val else 0
      ∀ (p : Mˣ →* H) (r : Γ → Mˣ), 0 < n → (∃ g, ε g = -1) →
        (∀ x y : Mˣ, Iff (p x = p y) (∃ a : kˣ, x.val = a.val • y.val)) →
        let T := fun g (x : Mˣ) =>
          if ε g = 1 then x.val else J * (x⁻¹).val.transpose * J⁻¹
        let C := {x : Mˣ | ∀ g, x.val * (r g).val = (r g).val * T g x}
        let D := {h : H | ∃ x : Mˣ, p x = h ∧
          ∀ g, ∃ a : kˣ, x.val * (r g).val = a.val • ((r g).val * T g x)}
        D.Finite → C.Finite ∧ C.ncard ≤ 2*D.ncard ∧
          ∀ x ∈ C, {y ∈ C | p y = p x} = {x, -x}) := by
  classical
  intro k Γ H _ _ _ _ n ε M J p r hn hε hp T C D hd
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨g,hg⟩ := hε
  have hneg : ε g ≠ 1 := by rw [hg]; decide
  have fib (x : Mˣ) (hx : x ∈ C) : {y ∈ C | p y = p x} = {x,-x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy,hpy⟩
      obtain ⟨a,ha⟩ := (hp y x).mp hpy
      have hi : (y⁻¹).val = (a.val)⁻¹ • (x⁻¹).val := by
        have h : y.val * ((a.val)⁻¹ • (x⁻¹).val) = 1 := by
          rw [ha, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ a.ne_zero, one_smul]
          exact x.val_inv
        calc
          _ = (y⁻¹).val * 1 := (mul_one _).symm
          _ = _ := by rw [← h, ← mul_assoc, show (y⁻¹).val * y.val = 1 from y.inv_val, one_mul]
      have ht : T g y = (a.val)⁻¹ • T g x := by
        unfold T
        rw [ite_eq_right hneg, ite_eq_right hneg, hi, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
      have e := hy g
      rw [ha, ht, Matrix.smul_mul, Matrix.mul_smul, ← hx g] at e
      have hnz : x.val * (r g).val ≠ 0 := (x * r g).ne_zero
      have he := smul_left_injective k hnz e
      have he' : a.val ^ 2 = 1 := by rw [sq, ← mul_inv_cancel₀ a.ne_zero]; exact congrArg (a.val * ·) he
      rcases sq_eq_one_iff.mp he' with h|h
      · left
        exact Units.ext (by rw [ha, h, one_smul])
      · right
        exact Units.ext (by rw [ha, h, neg_one_smul]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨hx,rfl⟩
      refine ⟨?_, (hp _ _).mpr ⟨-1, by simp⟩⟩
      intro i
      have h : T i (-x) = -T i x := by
        unfold T
        split <;> simp
        change J * (-(x⁻¹).val.transpose) * J⁻¹ = _
        rw [mul_neg, neg_mul]
      rw [h, Units.val_neg, Matrix.neg_mul, Matrix.mul_neg, hx i]
  have sel (h : H) : ∃ x : Mˣ, h ∈ p '' C → x ∈ C ∧ p x = h := by
    by_cases h' : h ∈ p '' C
    · obtain ⟨x,hx,hp'⟩ := h'
      exact ⟨x,fun _ => ⟨hx,hp'⟩⟩
    exact ⟨1, fun h'' => (h' h'').elim⟩
  choose s hs using sel
  let f : Bool × H → Mˣ := fun b => if b.1 then s b.2 else -s b.2
  have sub : C ⊆ f '' ((Set.univ : Set Bool) ×ˢ D) := by
    intro x hx
    have h : p x ∈ D := ⟨x,rfl,fun i => ⟨1,by simp [hx i]⟩⟩
    obtain ⟨hs1,hs2⟩ := hs (p x) ⟨x,hx,rfl⟩
    have hm : x ∈ ({s (p x), -s (p x)} : Set Mˣ) := by
      rw [← fib _ hs1]
      exact ⟨hx,hs2.symm⟩
    rcases Set.mem_insert_iff.mp hm with he|he
    · exact ⟨(true,p x),⟨Set.mem_univ _,h⟩,he.symm⟩
    · exact ⟨(false,p x),⟨Set.mem_univ _,h⟩,(Set.mem_singleton_iff.mp he).symm⟩
  have hf := (Set.finite_univ (α := Bool)).prod hd
  refine ⟨(hf.image f).subset sub, ?_, fib⟩
  apply (Set.ncard_le_ncard sub (hf.image f)).trans
  apply (Set.ncard_image_le (f := f) (s := (Set.univ : Set Bool) ×ˢ D) hf).trans
  simp [Set.ncard_prod]


