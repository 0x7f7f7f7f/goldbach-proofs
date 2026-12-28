import Mathlib

set_option maxHeartbeats 1800000 in
theorem Conjectures.GeneralizedRamanujan.LoweredPrimitiveVanishing : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e f : L),
    IsSl2Triple h e f → ∀ (n : ℕ), 2 ≤ n → ∀ x : L, ⁅h, x⁆ = (2 * (n : ℂ)) • x →
    ⁅e, ((fun y : L => ⁅f, y⁆)^[n - 1]) x⁆ = 0 → x = 0) := by
  classical
  intro L _ _ _ h e f t
  have kill (m : ℕ) (hm : 0 < m) (y : L) (hy : ⁅h,y⁆ = (2*(m:ℂ)) • y)
      (hf : ⁅e,⁅f,y⁆⁆ = 0) : y = 0 := by
    let v (k : ℕ) := ((LieModule.toEnd ℂ L L e)^k) y
    have step (k : ℕ) : ⁅e,v k⁆ = v (k+1) := by simp [v,pow_succ']
    have h0 : v 0 = y := by simp [v]
    have w (k : ℕ) : ⁅h,v k⁆ = (2*m+2*k:ℂ) • v k := by
      induction k with
      | zero => simpa [h0] using hy
      | succ k ih =>
        rw [← step,leibniz_lie,t.lie_h_e_smul ℂ,smul_lie,ih,lie_smul,Nat.cast_succ]
        module
    have a (k : ℕ) : ⁅f,v (k+1)⁆ = (-((k+1)*(2*m+k)):ℂ) • v k := by
      induction k with
      | zero =>
        rw [← step,h0,leibniz_lie,← lie_skew f e,t.lie_e_f,neg_lie,hf,hy]
        norm_num
      | succ k ih =>
        rw [← step,leibniz_lie,← lie_skew f e,t.lie_e_f,neg_lie,w,ih,lie_smul,step,Nat.cast_succ]
        module
    by_contra neq
    have nz (k : ℕ) : v k ≠ 0 := by
      induction k with
      | zero => rwa [h0]
      | succ k ih =>
        intro hn
        have hne : (2*(m:ℂ)+k) ≠ 0 := by exact_mod_cast (show 2*m+k ≠ 0 by omega)
        have u := a k
        rw [hn,lie_zero] at u
        exact (smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_add_one_ne_zero k) hne)) ih) u.symm
    let g (k : ℕ) := (2*m+2*k:ℂ)
    have inj : Function.Injective g := fun i j h => by simpa [g] using h
    have H (r : Set.range g) : (LieModule.toEnd ℂ L L h).HasEigenvector r.val (v r.property.choose) := by
      set k := r.property.choose
      refine ⟨?_,nz _⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply,← r.property.choose_spec]
      exact w _
    haveI := ((LieModule.toEnd ℂ L L h).eigenvectors_linearIndependent (Set.range g) _ H).finite
    exact (Set.infinite_range_of_injective inj) (Set.toFinite _)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn x hx hz
    apply kill (n+1) (by omega) x hx
    by_cases hn' : n = 1
    · subst n; exact hz
    have hy : ⁅h,⁅f,x⁆⁆ = (2*(n:ℂ)) • ⁅f,x⁆ := by
      rw [leibniz_lie,t.lie_lie_smul_f ℂ,neg_lie,smul_lie,hx,lie_smul,Nat.cast_succ]
      module
    have z : ⁅f,x⁆ = 0 := by
      apply ih (by omega) _ hy
      rw [show n+1-1 = (n-1)+1 by omega,Function.iterate_succ_apply] at hz
      exact hz
    rw [z,lie_zero]
