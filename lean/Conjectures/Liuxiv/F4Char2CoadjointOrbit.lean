import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.Liuxiv.F4Char2CoadjointOrbit : (∀ (k : Type) [Field k] [Infinite k] [CharP k 2] (a b c d : k),
    b ≠ 0 → c ≠ 0 →
    let M : Matrix (Fin 7) (Fin 6) k :=
      !![c,0,0,0,0,0; d,2*b,0,0,0,0; 0,c,a,0,0,0; 0,0,b,0,0,0;
         0,0,0,2*b,0,0; 0,0,0,d,c,2*a; 0,0,0,0,0,c]
    let π := fun x : Fin 7 → k => ![d*x 0 - c*x 1, x 4]
    let X := fun i : Fin 7 => (MvPolynomial.X i : MvPolynomial (Fin 7) k)
    let σ := MvPolynomial.bind₁ ![MvPolynomial.C d * X 0 - MvPolynomial.C c * X 1, X 4]
    (∀ x y, (∃ t, y = x + M.mulVec t) ↔ π x = π y) ∧
    ∀ f : MvPolynomial (Fin 7) k,
      (∀ x t, MvPolynomial.eval (x + M.mulVec t) f = MvPolynomial.eval x f) ↔
      ∃! g : MvPolynomial (Fin 2) k, σ g = f) := by
  classical
  intro k _ _ _ a b c d hb hc M π X σ
  have h2 : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have mat (t : Fin 6 → k) :
      M.mulVec t = ![c*t 0, d*t 0, c*t 1 + a*t 2, b*t 2, 0, d*t 3+c*t 4, c*t 5] := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,M,h2]
  have same (x : Fin 7 → k) (t : Fin 6 → k) : π x = π (x + M.mulVec t) := by
    rw [mat]
    funext i
    fin_cases i
    · change d*x 0-c*x 1=d*(x 0+c*t 0)-c*(x 1+d*t 0)
      ring
    · change x 4 = x 4 + 0
      simp
  have orb (x y : Fin 7 → k) : (∃ t, y = x + M.mulVec t) ↔ π x = π y := by
    constructor
    · rintro ⟨t,rfl⟩
      exact same x t
    intro h
    have h₀ : d*x 0-c*x 1=d*y 0-c*y 1 := congrFun h 0
    have h₄ : x 4 = y 4 := congrFun h 1
    let t : Fin 6 → k := ![(y 0-x 0)/c, (y 2-x 2-a*((y 3-x 3)/b))/c,
      (y 3-x 3)/b, 0, (y 5-x 5)/c, (y 6-x 6)/c]
    refine ⟨t,?_⟩
    rw [mat]
    funext i
    fin_cases i <;> simp [t,h₄] <;> field_simp <;> first | ring1 | linear_combination h₀
  refine ⟨orb,fun f => ?_⟩
  let Y := fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) k)
  let R : Fin 7 → MvPolynomial (Fin 2) k :=
    ![0, MvPolynomial.C (-c⁻¹)*Y 0, 0, 0, Y 1, 0, 0]
  let ρ := MvPolynomial.bind₁ R
  let sec := fun y : Fin 2 → k => (![0,-c⁻¹*y 0,0,0,y 1,0,0] : Fin 7 → k)
  have hsec (y) : π (sec y) = y := by
    funext i
    fin_cases i <;> simp [π,sec] <;> field_simp
  have comp {α β : Type} (e : β → k) (q : α → MvPolynomial β k) (p : MvPolynomial α k) :
      MvPolynomial.eval e (MvPolynomial.bind₁ q p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval e (q i)) p :=
    MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) e q p
  have pull (x : Fin 7 → k) (p : MvPolynomial (Fin 2) k) :
      MvPolynomial.eval x (σ p) = MvPolynomial.eval (π x) p := by
    unfold σ
    rw [comp]
    congr 2
    funext i
    fin_cases i <;> simp [π,X]
  have back (y : Fin 2 → k) :
      MvPolynomial.eval y (ρ f) = MvPolynomial.eval (sec y) f := by
    unfold ρ
    rw [comp]
    congr 2
    funext i
    fin_cases i <;> simp [sec,R,Y]
  constructor
  · intro hi
    refine ⟨ρ f, MvPolynomial.funext (fun x => ?_),fun g hg => ?_⟩
    · rw [pull,back]
      obtain ⟨t,ht⟩ := (orb x (sec (π x))).mpr (hsec _).symm
      rw [ht,hi]
    · apply MvPolynomial.funext
      intro y
      rw [back,←hg,pull,hsec]
  · rintro ⟨g,rfl,_⟩ x t
    rw [pull,pull,←same]
