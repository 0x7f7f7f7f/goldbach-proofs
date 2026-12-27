import Mathlib

open scoped Matrix.Norms.Operator

private theorem additive_flow : (by
  classical
  exact ∀ (n : ℕ) (f g : ℂ → Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ), f 0 = 1 → g 0 = 1 → (∀ s t, f (s+t) = f s * f t) → (∀ s t, g (s+t) = g s * g t) → HasDerivAt f N 0 → HasDerivAt g N 0 → f = g) := by
  intro n f g N hf hg ef eg df dg
  funext t
  let F := fun x => f x * g (t - x)
  have der (x : ℂ) : HasDerivAt F 0 x := by
    have h : HasDerivAt f (f x * N) x := by
      have a := (show HasDerivAt f N (x - x) by simpa).comp_sub_const x x
      have b := a.const_mul (f x)
      simpa only [← ef, add_sub_cancel] using! b
    have k : HasDerivAt g (N * g (t - x)) (t - x) := by
      have a := (show HasDerivAt g N ((t-x) - (t-x)) by simpa).comp_sub_const (t-x) (t-x)
      simpa only [← eg, sub_add_cancel] using! a.mul_const (g (t - x))
    have r : HasDerivAt (fun y => g (t - y)) (-(N * g (t-x))) x := by
      simpa [Function.comp_def] using! k.scomp x ((hasDerivAt_id' x).const_sub t)
    simpa [F, Pi.mul_def, mul_assoc] using! h.mul r
  have e := is_const_of_deriv_eq_zero (fun x => (der x).differentiableAt)
    (fun x => (der x).deriv) t 0
  simpa [F, hf, hg] using! e



theorem Conjectures.GeneralizedRamanujan.FullTripleIntegration : (by
  classical
  exact ∀ (n : ℕ) (W : Type) [Group W] (f g : W × Matrix.SpecialLinearGroup (Fin 2) ℂ →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : W → Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : (Matrix (Fin n) (Fin n) ℂ)ˣ), (∀ w, a * f (w,d w) = g (w,d w) * a) → (∃ N : Matrix (Fin n) (Fin n) ℂ, HasDerivAt (fun t : ℂ => (f (1,(Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t : Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) N 0 ∧ HasDerivAt (fun t : ℂ => (↑(a⁻¹ * g (1,(Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t : Matrix.SpecialLinearGroup (Fin 2) ℂ)) * a) : Matrix (Fin n) (Fin n) ℂ)) N 0) → (∃ N : Matrix (Fin n) (Fin n) ℂ, HasDerivAt (fun t : ℂ => (f (1,(Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero t : Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) N 0 ∧ HasDerivAt (fun t : ℂ => (↑(a⁻¹ * g (1,(Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero t : Matrix.SpecialLinearGroup (Fin 2) ℂ)) * a) : Matrix (Fin n) (Fin n) ℂ)) N 0) → ∀ t, a * f t = g t * a) := by
  intro n W _ f g d a hd h₁ h₂
  have line (i j : Fin 2) (hij : i ≠ j) :
      let U : ℂ → W × Matrix.SpecialLinearGroup (Fin 2) ℂ :=
        fun t => (1, Matrix.SpecialLinearGroup.transvection hij t)
      (∃ N, HasDerivAt (fun t => (f (U t) : Matrix (Fin n) (Fin n) ℂ)) N 0 ∧
        HasDerivAt (fun t => (↑(a⁻¹ * g (U t) * a) : Matrix (Fin n) (Fin n) ℂ)) N 0) →
          ∀ t, a * f (U t) = g (U t) * a := by
    intro U e
    obtain ⟨N,d₁,d₂⟩ := e
    have h (s t : ℂ) : U (s + t) = U s * U t := by
      simp [U, Matrix.SpecialLinearGroup.transvection_add]
    have z : U 0 = 1 := by
      apply mul_left_cancel (a := U 0)
      rw [← h, add_zero, mul_one]
    have eq := additive_flow n (fun t => ↑(f (U t))) (fun t => ↑(a⁻¹ * g (U t) * a)) N
      (by simp [z]) (by simp [z]) (by intro s t; rw [h,map_mul]; rfl)
      (by
        intro s t
        rw [h, map_mul]
        have he : a⁻¹ * (g (U s) * g (U t)) * a =
            a⁻¹ * g (U s) * a * (a⁻¹ * g (U t) * a) := by group
        rw [he]; rfl) d₁ d₂
    intro t
    have hh : f (U t) = a⁻¹ * g (U t) * a := Units.ext (congrFun eq t)
    rw [hh]
    group
  have prod (x y) (hx : a * f x = g x * a) (hy : a * f y = g y * a) :
      a * f (x * y) = g (x * y) * a := by
    rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  have hs : ∀ s, a * f (1, s) = g (1, s) * a := by
    refine Matrix.SL2.transvection_induction (fun s => a * f (1,s) = g (1,s) * a) ?_ ?_
    · intro i j hij t
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact line 0 1 zero_ne_one h₁ t
      · exact line 1 0 one_ne_zero h₂ t
      · exact (hij rfl).elim
    · intro s t h k
      simpa using prod (1,s) (1,t) h k
  rintro ⟨w,s⟩
  simpa [mul_assoc] using prod (w,d w) (1,(d w)⁻¹ * s) (hd w) (hs _)
