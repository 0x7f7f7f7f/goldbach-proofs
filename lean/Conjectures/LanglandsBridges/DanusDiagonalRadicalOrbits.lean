import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusDiagonalRadicalOrbits : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
      (A B Z : Submodule k V), A ≤ Z → B ≤ Z →
      let S := {p : V × V // p.1 + p.2 ∈ Z}
      let f := fun p : S => (A ⊔ B).mkQ (p.val.1 + p.val.2)
      (∀ p : S, ∀ w : V, ∀ a ∈ A, ∀ b ∈ B, (p.val.1+w+a)+(p.val.2+w+b) ∈ Z) ∧
      (∀ p q : S, (f p = f q ↔
        ∃ w : V, ∃ a ∈ A, ∃ b ∈ B, q.val.1 = p.val.1+w+a ∧ q.val.2 = p.val.2+w+b)) ∧
      Set.range f = (↑(Z.map (A ⊔ B).mkQ) : Set (V ⧸ (A ⊔ B)))) := by
  intro k V _ _ _ _ A B Z ha hb S f
  have dbl (w : V) : w + w = 0 := by
    rw [← two_smul k w,CharTwo.two_eq_zero,zero_smul]
  have eq (x y w a b : V) : (x+w+a)+(y+w+b) = x+y+(a+b) := by
    calc
      _ = x+y+(a+b)+(w+w) := by abel
      _ = _ := by rw [dbl,add_zero]
  refine ⟨?_,?_,?_⟩
  · intro p w a ea b eb
    rw [eq]
    exact Z.add_mem p.property (Z.add_mem (ha ea) (hb eb))
  · intro p q
    have h : f p = f q ↔ q.val.1 + q.val.2 - (p.val.1+p.val.2) ∈ A ⊔ B := by
      dsimp only [f]
      rw [eq_comm,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [h,Submodule.mem_sup]
    constructor
    · rintro ⟨a,ea,b,eb,e⟩
      let w := q.val.1 - p.val.1 - a
      have hw : q.val.1 = p.val.1 + w + a := by dsimp [w];abel
      refine ⟨w,a,ea,b,eb,hw,?_⟩
      apply add_left_cancel (a := q.val.1)
      conv_rhs => lhs;rw [hw]
      rw [eq,e]
      abel
    · rintro ⟨w,a,ea,b,eb,e1,e2⟩
      exact ⟨a,ea,b,eb,by rw [e1,e2,eq];abel⟩
  · ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,p.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨(x,0),by simpa using hx⟩,by simp [f]⟩
