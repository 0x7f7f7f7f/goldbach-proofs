import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.GeneralizedRamanujan.OppositeLineRigidity : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e f : L),
    IsSl2Triple h e f → ∀ (x : L) (c : ℂ), ⁅h, x⁆ = (-2 : ℂ) • x →
    (x = c • f ↔ ⁅e, ⁅e, x⁆⁆ = (-2 * c : ℂ) • e)) := by
  classical
  intro L _ _ _ h e f t x c hx
  have key : ⁅e, ⁅e, c • f⁆⁆ = (-2 * c : ℂ) • e := by
    rw [lie_smul,lie_smul,t.lie_e_f,← lie_skew e h, t.lie_h_e_smul ℂ]
    module
  refine ⟨fun h => h.symm ▸ key, fun he => ?_⟩
  let y := x - c • f
  have hy : ⁅h,y⁆ = (-2:ℂ) • y := by
    dsimp [y]
    rw [lie_sub,hx,lie_smul,t.lie_lie_smul_f ℂ]
    module
  have hz : ⁅e,⁅e,y⁆⁆ = 0 := by simp only [y,lie_sub,he,key,sub_self]
  have hf : ⁅f,⁅e,y⁆⁆ = 0 := by
    by_cases g : ⁅e,y⁆ = 0
    · rw [g,lie_zero]
    have p : t.HasPrimitiveVectorWith ⁅e,y⁆ (0:ℂ) := by
      refine ⟨g,?_,hz⟩
      rw [leibniz_lie,t.lie_h_e_smul ℂ,hy,smul_lie,lie_smul]
      module
    simpa using p.pow_toEnd_f_eq_zero_of_eq_nat (n:=0) (by simp)
  let v (n : ℕ) := ((LieModule.toEnd ℂ L L f)^n) y
  have step (n : ℕ) : ⁅f,v n⁆ = v (n+1) := by simp [v,pow_succ']
  have h0 : v 0 = y := by simp [v]
  have w (n : ℕ) : ⁅h,v n⁆ = (-2-2*n:ℂ) • v n := by
    induction n with
    | zero => simpa [h0] using hy
    | succ n ih =>
      rw [← step,leibniz_lie,t.lie_lie_smul_f ℂ,neg_lie,smul_lie,ih,lie_smul,Nat.cast_succ]
      module
  have a (n : ℕ) : ⁅e,v (n+1)⁆ = ((n+1)*(-2-n):ℂ) • v n := by
    induction n with
    | zero =>
      rw [← step,h0,leibniz_lie,t.lie_e_f,hf,hy]
      norm_num
    | succ n ih =>
      rw [← step,leibniz_lie,t.lie_e_f,w,ih,lie_smul,step,Nat.cast_succ]
      module
  by_contra neq
  have nz (n : ℕ) : v n ≠ 0 := by
    induction n with
    | zero => rwa [h0,show y = x-c • f from rfl,sub_ne_zero]
    | succ n ih =>
      intro hn
      have hne : (-2-(n:ℂ)) ≠ 0 := by
        rw [show (-2-(n:ℂ)) = -(2+n) by ring,neg_ne_zero]
        exact_mod_cast (show 2+n ≠ 0 by omega)
      have u := a n
      rw [hn,lie_zero] at u
      exact (smul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero n) hne) ih) u.symm
  let g (n : ℕ) := (-2-2*n:ℂ)
  have inj : Function.Injective g := fun i j h => by simpa [g] using h
  have H (r : Set.range g) : (LieModule.toEnd ℂ L L h).HasEigenvector r.val (v r.property.choose) := by
    set k := r.property.choose
    refine ⟨?_,nz _⟩
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply,← r.property.choose_spec]
    exact w _
  haveI := ((LieModule.toEnd ℂ L L h).eigenvectors_linearIndependent (Set.range g) _ H).finite
  exact (Set.infinite_range_of_injective inj) (Set.toFinite _)
