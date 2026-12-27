import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

theorem Conjectures.MolsTen.AnalyticIteratedDerivFactorialLeading : (∀ (𝕜 E : Type) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f g : 𝕜 → E) (x : 𝕜) (n : ℕ), AnalyticAt 𝕜 g x → Filter.EventuallyEq (nhds x) f (fun z => (z - x) ^ n • g z) → iteratedDeriv n f x = (n.factorial : 𝕜) • g x) := by
  intro K E _ _ _ _ f g x n hg hf
  let u : K → K := fun z => (z - x) ^ n
  have hu : ContDiffAt K (↑n) u x := (contDiffAt_id.sub contDiffAt_const).pow n
  have v := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ
    hu.contDiffWithinAt (hg.contDiffAt (n := (↑n))).contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at v
  rw [hf.iteratedDeriv_eq n]
  change iteratedDeriv n (u • g) x = _
  have aux (k : ℕ) : iteratedDeriv k u x = if k = n then (n.factorial : K) else 0 := by
    dsimp [u]
    simp only [iteratedDeriv_comp_sub_const k (fun z : K => z ^ n) x, sub_self, iteratedDeriv_fun_pow_zero]
    by_cases e : k = n <;> simp [e]
  rw [v, Finset.sum_eq_single n]
  · simp [aux]
  · intro i _ hi
    simp [aux,hi]
  · simp
