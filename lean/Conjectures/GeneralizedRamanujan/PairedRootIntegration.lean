import Mathlib
import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration

-- Volume IV, C3, pinned root subgroups.
-- Flow uniqueness follows carl-joseph-lee's FullTripleIntegration (c5870063d6).


open scoped Matrix.Norms.Operator

private theorem paired_flow_unique : (by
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



private theorem paired_deriv (m n : ℕ) (M : Matrix (Fin m) (Fin m) ℂ)
    (hn : 2 ≤ n) : HasDerivAt
    (fun t : ℂ => ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • M^k) M 0 := by
  let D (k : ℕ) := (((k : ℂ) * (0 : ℂ)^(k-1) * 1) / (k.factorial : ℂ)) • M^k
  have h : (∑ k ∈ Finset.range n, D k) = M := by
    rw [Finset.sum_eq_single 1]
    · simp [D]
    · intro k _ hk
      by_cases hk0 : k = 0
      · simp [hk0, D]
      · have hk1 : k - 1 ≠ 0 := by omega
        simp [D, zero_pow hk1]
    · simp [show 1 < n by omega]
  have hd (k : ℕ) (_ : k ∈ Finset.range n) :
      HasDerivAt (fun t : ℂ => (t^k / (k.factorial : ℂ)) • M^k) (D k) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).pow k).div_const _).smul_const _
  have ds := HasDerivAt.fun_sum hd
  rw [h] at ds
  exact ds

theorem Conjectures.GeneralizedRamanujan.PairedRootIntegration : (by
  classical
  exact ∀ (m : ℕ) (u v : ℂ → (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (E H F : Matrix (Fin m) (Fin m) ℂ),
    u 0 = 1 → v 0 = 1 →
    (∀ x y, u (x + y) = u x * u y) → (∀ x y, v (x + y) = v x * v y) →
    HasDerivAt (fun z : ℂ => (u z).val) E 0 →
    HasDerivAt (fun z : ℂ => (v z).val) F 0 →
    E * F = F * E + H → E * H = H * E - (2 : ℂ) • E → H * F = F * H - (2 : ℂ) • F →
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (Matrix (Fin m) (Fin m) ℂ)ˣ,
      (∀ z, φ (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one z) = u z) ∧
      (∀ z, φ (Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero z) = v z)) := by
  intro m u v E H F hu hv a b du dv he hh hf
  let e : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'
  have h1 : e E * e F = e F * e E + e H := by simpa using congrArg e he
  have h2 : e E * e H = e H * e E - (2 : ℂ) • e E := by simpa using congrArg e hh
  have h3 : e H * e F = e F * e H - (2 : ℂ) • e F := by simpa using congrArg e hf
  obtain ⟨n, ρ, hn, _, _, up, lo, _⟩ :=
    Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration (Fin m → ℂ) (e E) (e H) (e F)
      (fun x => DFunLike.congr_fun h1 x) (fun x => DFunLike.congr_fun h2 x)
      (fun x => DFunLike.congr_fun h3 x)
  let φ := (e.symm.toMonoidHom.comp ρ).toHomUnits
  have agree {i j : Fin 2} (hij : i ≠ j)
      (u' : ℂ → (Matrix (Fin m) (Fin m) ℂ)ˣ) (M : Matrix (Fin m) (Fin m) ℂ)
      (h0 : u' 0 = 1) (ha : ∀ x y, u' (x+y) = u' x * u' y)
      (hd : HasDerivAt (fun z : ℂ => (u' z).val) M 0)
      (hρ : ∀ t : ℂ, ρ (Matrix.SpecialLinearGroup.transvection hij t) =
        ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • (e M)^k) :
      ∀ t : ℂ, φ (Matrix.SpecialLinearGroup.transvection hij t) = u' t := by
    let w (t : ℂ) := φ (Matrix.SpecialLinearGroup.transvection hij t)
    have wa (s t : ℂ) : w (s+t) = w s * w t := by
      simp only [w, Matrix.SpecialLinearGroup.transvection_add, map_mul]
    have wz : w 0 = 1 := by
      apply mul_left_cancel (a := w 0)
      simpa only [add_zero, mul_one] using (wa 0 0).symm
    have wd : HasDerivAt (fun t : ℂ => (w t).val) M 0 := by
      have heq : (fun t : ℂ => (w t).val) =
          fun t : ℂ => ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • M^k := by
        funext t
        change e.symm (ρ (Matrix.SpecialLinearGroup.transvection hij t)) = _
        rw [hρ]
        simp [map_sum]
      rw [heq]
      exact paired_deriv m n M hn
    have hw := paired_flow_unique m (fun z => (w z).val) (fun z => (u' z).val) M
      (by simp [wz]) (by simp [h0]) (by intros; simp [wa]) (by intros; simp [ha]) wd hd
    intro t
    exact Units.ext (congrFun hw t)
  exact ⟨φ, agree zero_ne_one u E hu a du up, agree one_ne_zero v F hv b dv lo⟩
