import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open CategoryTheory

theorem Conjectures.LanglandsBridges.OppositeCubicDecksStabilizedStalk : (by
  classical
  exact
    (∀ (k : Type) [Field k] [IsAlgClosed k] (w : k),
      w ^ 3 = 1 → w ≠ 1 →
      (∀ x y : k, (x^3 + y^3 = 0 ↔ ∃ i : Fin 3, x = -(w^i.val) * y)) ∧
      (∀ (a x y : k), a ≠ 0 → (x ≠ 0 ∨ y ≠ 0) →
        ∃ z : k, x^3 + y^3 = a * z^3 ∧
          ∀ u : k, (x^3 + y^3 = a * u^3 ↔ ∃ i : Fin 3, u = w^i.val * z))) ∧
    ∀ (E : Type) [Field E] [CharZero E] (ζ : E), ζ^3 = 1 → ζ ≠ 1 →
      ∀ (B : Type) (Z : Set B) (n : B → ℤ → ℕ),
        let F := fun b i => Fin (n b i) → E
        let L := Fin 3 → E
        let R := fun (v : L) => (![v 1,v 2,v 0] : L)
        let S := fun (v : L) => (![v 2,v 0,v 1] : L)
        ∀ (u v : ∀ b i, F b i →ₗ[E] F b i)
          (read : ∀ b, F b 2 →ₗ[E] E),
          (∀ b ∈ Z, ∀ i : ℤ, (i ≠ 2 → ∀ x : F b i, u b i x = x)) →
          (∀ b ∈ Z, ∃ φ : F b 2 ≃ₗ[E] L,
            ∀ x, φ (u b 2 x) = R (φ x) ∧ φ (v b 2 x) = S (φ x) ∧
              read b x = φ x 0) →
          (∀ b : B, b ∉ Z → ∀ i : ℤ,
            ∃ (m : ℕ) (p : (Fin m → E) →ₗ[E] F b i)
              (t : F b i →ₗ[E] (Fin m → E)),
              (∀ y, u b i (p y) = p y) ∧
              ∀ x, p (t x) = x + u b i (v b i x) +
                u b i (v b i (u b i (v b i x)))) →
          let eig := fun b i =>
            {x : F b i | u b i x = ζ • x ∧ v b i x = ζ⁻¹ • x}
          let top := fun b => Function.Bijective
            (fun x : ↥(eig b 2) => read b x.val)
          let vanish := fun b i => ∀ x ∈ eig b i, x = 0
          let check := fun b =>
            (b ∈ Z → top b) ∧ (∀ i, ((b ∉ Z ∨ i ≠ 2) → vanish b i))
          (∀ b, check b) ∧
          ∀ (D A : Type) [CategoryTheory.Category.{0} D]
            [CategoryTheory.Category.{0} A] [CategoryTheory.Preadditive A]
            (P Q : D) (f : Quiver.Hom P Q) (cut : CategoryTheory.Functor D A),
            ((∀ b, check b) → CategoryTheory.IsIso f) →
            CategoryTheory.IsIso (cut.map f) ∧
            (CategoryTheory.CategoryStruct.id (cut.obj Q) ≠ 0 →
              CategoryTheory.CategoryStruct.id (cut.obj P) ≠ 0)) := by
  classical
  constructor
  · intro k _ _ w hw nw
    have sq : w^2+w+1=0 := by
      apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1)=0 by linear_combination hw)).resolve_right
      exact sub_ne_zero.mpr nw
    have cubes (x y : k) : x^3=y^3 ↔ ∃ i : Fin 3, x=w^i.val*y := by
      constructor
      · intro he
        have fac : (x-y)*(x-w*y)*(x-w^2*y) = 0 := by
          linear_combination he - x^2*y*sq + x*y^2*w*sq - y^3*hw
        rcases mul_eq_zero.mp fac with h|h
        · rcases mul_eq_zero.mp h with h|h
          · exact ⟨0,by simpa using sub_eq_zero.mp h⟩
          · exact ⟨1,by simpa using sub_eq_zero.mp h⟩
        · exact ⟨2,sub_eq_zero.mp h⟩
      · rintro ⟨i,rfl⟩
        rw [mul_pow,← pow_mul,mul_comm i.val,pow_mul,hw,one_pow,one_mul]
    constructor
    · intro x y
      rw [← eq_neg_iff_add_eq_zero,show -(y^3)=(-y)^3 by ring,cubes]
      simp only [mul_neg,neg_mul]
    · intro a x y ha _
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x^3+y^3)/a) (show 0 < 3 by decide)
      have e : x^3+y^3=a*z^3 := by rw [hz,mul_div_cancel₀ _ ha]
      refine ⟨z,e,fun u => ?_⟩
      rw [e,mul_right_inj' ha,eq_comm,cubes]
  · intro E _ _ ζ hz nz B Z n F L R S u v read away fiber outside eig top vanish check
    have ne : ζ ≠ 0 := fun h => by rw [h,zero_pow (by decide)] at hz; exact zero_ne_one hz
    have sq : ζ⁻¹ = ζ^2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ',hz])
    have fixed {V : Type} [AddCommGroup V] [Module E V] (x : V)
        (h : ζ • x = x) : x = 0 := by
      have hh : (ζ-1) • x = 0 := by rw [sub_smul,h,one_smul,sub_self]
      exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr nz)
    have checks (b : B) : check b := by
      constructor
      · intro hb
        obtain ⟨φ,rot⟩ := fiber b hb
        have form (x : ↥(eig b 2)) : φ x.val = ![read b x.val,ζ * read b x.val,ζ^2 * read b x.val] := by
          have h := (rot x.val).1
          rw [x.property.1,map_smul] at h
          have one : ζ * φ x.val 0 = φ x.val 1 := congrFun h 0
          have two : ζ * φ x.val 1 = φ x.val 2 := congrFun h 1
          rw [(rot x.val).2.2]
          funext j
          fin_cases j
          · rfl
          · exact one.symm
          · change φ x.val 2 = ζ^2 * φ x.val 0
            rw [← two,← one,pow_two,mul_assoc]
        constructor
        · intro x y e
          apply Subtype.ext
          apply φ.injective
          change read b x.val = read b y.val at e
          rw [form x,form y,e]
        · intro a
          let x := φ.symm ![a,ζ*a,ζ^2*a]
          have fx : φ x = ![a,ζ*a,ζ^2*a] := φ.apply_symm_apply _
          have ux : u b 2 x = ζ • x := by
            apply φ.injective
            rw [(rot x).1,map_smul,fx]
            funext j
            fin_cases j
            · rfl
            · change ζ^2*a = ζ*(ζ*a)
              rw [pow_two,mul_assoc]
            · change a = ζ*(ζ^2*a)
              rw [← mul_assoc,← pow_succ',hz,one_mul]
          have vx : v b 2 x = ζ⁻¹ • x := by
            apply φ.injective
            rw [(rot x).2.1,map_smul,fx,sq]
            funext j
            fin_cases j
            · rfl
            · change a = ζ^2*(ζ*a)
              rw [← mul_assoc,← pow_succ,hz,one_mul]
            · change ζ*a = ζ^2*(ζ^2*a)
              rw [← mul_assoc,← pow_add,show 2+2=3+1 by rfl,pow_succ,hz,one_mul]
          refine ⟨⟨x,ux,vx⟩,?_⟩
          change read b x = a
          rw [(rot x).2.2,fx]
          rfl
      · intro i h x hx
        by_cases hb : b ∈ Z
        · exact fixed x (hx.1.symm.trans (away b hb i (h.resolve_left (not_not.mpr hb)) x))
        obtain ⟨m,p,t,fix,trace⟩ := outside b hb i
        have uv : u b i (v b i x) = x := by rw [hx.2,map_smul,hx.1,inv_smul_smul₀ ne]
        have tr := trace x
        rw [uv,uv] at tr
        have hu := fix (t x)
        rw [tr,map_add,map_add,hx.1] at hu
        have zz := fixed (x+x+x) (by rw [smul_add,smul_add];exact hu)
        have mul : (3 : E) • x = 0 := by rw [show (3:E)=2+1 by ring,add_smul,two_smul,one_smul,zz]
        exact (smul_eq_zero.mp mul).resolve_left (by norm_num)
    refine ⟨checks,?_⟩
    intro D A _ _ _ P Q f cut detect
    letI : IsIso f := detect checks
    refine ⟨inferInstance,?_⟩
    intro nq hp
    apply nq
    change 𝟙 (cut.obj P) = 0 at hp
    change 𝟙 (cut.obj Q) = 0
    calc
      _ = inv (cut.map f) ≫ cut.map f := (IsIso.inv_hom_id _).symm
      _ = inv (cut.map f) ≫ 𝟙 (cut.obj P) ≫ cut.map f := by rw [Category.id_comp]
      _ = 0 := by rw [hp,Limits.zero_comp,Limits.comp_zero]
