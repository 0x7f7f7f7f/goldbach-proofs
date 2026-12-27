import Mathlib

theorem Conjectures.GeneralizedRamanujan.RootSubgroupDerivative : (by
  classical
  exact ∀ (n : ℕ) (f g : ℂ → Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ), f 0 = 1 → g 0 = 1 → (∀ s t, f (s+t) = f s * f t) → (∀ s t, g (s+t) = g s * g t) → HasDerivAt f N 0 → HasDerivAt g N 0 → f = g) := by
  classical
  intro n f g N hf0 hg0 hfadd hgadd hdf0 hdg0
  have hdf0_e : ∀ i j : Fin n, HasDerivAt (fun s : ℂ => f s i j) (N i j) 0 := fun i j =>
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hdf0) i)) j
  have hdg0_e : ∀ i j : Fin n, HasDerivAt (fun s : ℂ => g s i j) (N i j) 0 := fun i j =>
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hdg0) i)) j
  have hdf_e : ∀ (t : ℂ) (i j : Fin n),
      HasDerivAt (fun s : ℂ => f s i j) ((f t * N) i j) t := by
    intro t i j
    have hsum : HasDerivAt (fun h : ℂ => ∑ k : Fin n, f t i k * f h k j)
        (∑ k : Fin n, f t i k * N k j) 0 :=
      HasDerivAt.fun_sum fun k _ => (hdf0_e k j).const_mul (f t i k)
    have hfeq : (fun h : ℂ => ∑ k : Fin n, f t i k * f h k j) = fun h : ℂ => f (t + h) i j := by
      ext h
      have := congrFun (congrFun (hfadd t h) i) j
      simpa [Matrix.mul_apply] using this.symm
    rw [hfeq] at hsum
    have hcomp := (show HasDerivAt (fun h : ℂ => f (t + h) i j) (∑ k : Fin n, f t i k * N k j) (t - t) from by simpa using hsum).comp_sub_const t t
    have hsimp : (fun s : ℂ => f (t + (id s - t)) i j) = fun s : ℂ => f s i j := by
      ext s; simp
    have hder : (∑ k : Fin n, f t i k * N k j) = (f t * N) i j := by
      simp [Matrix.mul_apply]
    simpa [Function.comp_def, hsimp, hder] using hcomp
  have hdg_e : ∀ (t : ℂ) (i j : Fin n),
      HasDerivAt (fun s : ℂ => g s i j) ((N * g t) i j) t := by
    intro t i j
    have hsum : HasDerivAt (fun h : ℂ => ∑ k : Fin n, g h i k * g t k j)
        (∑ k : Fin n, N i k * g t k j) 0 :=
      HasDerivAt.fun_sum fun k _ => (hdg0_e i k).mul_const (g t k j)
    have hgeq : (fun h : ℂ => ∑ k : Fin n, g h i k * g t k j) = fun h : ℂ => g (h + t) i j := by
      ext h
      have := congrFun (congrFun (hgadd h t) i) j
      simpa [Matrix.mul_apply] using this.symm
    rw [hgeq] at hsum
    have hcomp := (show HasDerivAt (fun h : ℂ => g (h + t) i j) (∑ k : Fin n, N i k * g t k j) (t - t) from by simpa using hsum).comp_sub_const t t
    have hsimp : (fun s : ℂ => g ((id s - t) + t) i j) = fun s : ℂ => g s i j := by
      ext s; simp
    have hder : (∑ k : Fin n, N i k * g t k j) = (N * g t) i j := by
      simp [Matrix.mul_apply]
    simpa [Function.comp_def, hsimp, hder] using hcomp
  have hH_const : ∀ (i j : Fin n) (t : ℂ), (f t * g (-t)) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    intro i j t
    let H : ℂ → ℂ := fun s => (f s * g (-s)) i j
    have hdH : ∀ s : ℂ, HasDerivAt H 0 s := by
      intro s
      have hHeq : H = fun u => ∑ k : Fin n, f u i k * g (-u) k j := by
        ext u; simp [H, Matrix.mul_apply]
      rw [hHeq]
      have hterm : ∀ k : Fin n,
          HasDerivAt (fun u : ℂ => f u i k * g (-u) k j)
            ((f s * N) i k * g (-s) k j + f s i k * (-((N * g (-s)) k j))) s := by
        intro k
        have hgn : HasDerivAt (fun u : ℂ => g (-u) k j) (-((N * g (-s)) k j)) s := by
          have := (hdg_e (-s) k j).comp s (hasDerivAt_neg s)
          simpa [Function.comp_def] using this
        exact (hdf_e s i k).mul hgn
      have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
      have hzero : ∑ k : Fin n, ((f s * N) i k * g (-s) k j + f s i k * (-((N * g (-s)) k j))) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ k : Fin n, (f s * N) i k * g (-s) k j = ((f s * N) * g (-s)) i j := by
          simp [Matrix.mul_apply]
        have h2 : ∑ k : Fin n, f s i k * (-((N * g (-s)) k j)) = -(f s * (N * g (-s))) i j := by
          simp [Matrix.mul_apply]
        rw [h1, h2, Matrix.mul_assoc, add_neg_cancel]
      rw [hzero] at hsum
      exact hsum
    have := is_const_of_deriv_eq_zero (fun s => (hdH s).differentiableAt) (fun s => (hdH s).deriv) t 0
    simpa [H, hf0, hg0] using this
  ext t i j
  have hHt : f t * g (-t) = 1 := by
    ext a b; exact hH_const a b t
  have hgt_inv : g (-t) * g t = 1 := by
    rw [← hgadd (-t) t, neg_add_cancel, hg0]
  have hfg : f t = g t := by
    calc f t = f t * 1 := (Matrix.mul_one _).symm
      _ = f t * (g (-t) * g t) := by rw [hgt_inv]
      _ = (f t * g (-t)) * g t := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * g t := by rw [hHt]
      _ = g t := Matrix.one_mul _
  exact congrFun (congrFun hfg i) j
