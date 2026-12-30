import Mathlib
-- Danus Langlands_function_fields_fact_graph, facts/fe35b9012632b50c.md L96, Commutant on a finite lattice quotient. Source digest 9c6ac3a25495064d3d33e1984c56a77ea7aef9f60e80fdd95f566086311dd17b. Related manuscript https://jihaoliu.org/abs/2612.0205v1/

theorem Conjectures.LanglandsBridges.DanusOscillatorLatticeCommutant : (by
  classical
  exact
    ∀ (k G I : Type) [Field k] [AddCommGroup G] [Fintype G] (χ : I → G → k)
      (T : Module.End k (G → k)),
      (∀ x y, x ≠ y → ∃ i, χ i x ≠ χ i y) →
      (∀ i f x, T (fun z => χ i z * f z) x = χ i x * T f x) →
      (∀ a f x, T (fun z => f (z+a)) x = T f (x+a)) →
      ∃ c : k, ∀ f, T f = c • f) := by
  classical
  intro k G I _ _ _ χ T sep hm ht
  let e : G → G → k := fun y z => if y = z then 1 else 0
  have vanish (y : G) (hy : y ≠ 0) : T (e y) 0 = 0 := by
    obtain ⟨i,hi⟩ := sep y 0 hy
    have he : (fun z => χ i z * e y z) = χ i y • e y := by
      funext z
      by_cases h : y = z
      · subst z
        simp [e]
      · simp [e,h]
    have h := hm i (e y) 0
    rw [he, map_smul, Pi.smul_apply, smul_eq_mul] at h
    exact of_not_not fun hne => hi (mul_right_cancel₀ hne h)
  have ev (f : G → k) : T f 0 = T (e 0) 0 * f 0 := by
    have hf : (∑ y : G, f y • e y) = f := by
      funext z
      simp [Finset.sum_apply, e]
    calc
      T f 0 = T (∑ y : G, f y • e y) 0 := by rw [hf]
      _ = ∑ y : G, f y * T (e y) 0 := by simp [map_sum, Finset.sum_apply]
      _ = T (e 0) 0 * f 0 := by
        rw [Finset.sum_eq_single 0, mul_comm]
        · intro y _ hy
          rw [vanish y hy,mul_zero]
        · simp
  refine ⟨T (e 0) 0, fun f => ?_⟩
  funext x
  have h := ht x f 0
  rw [ev] at h
  simpa using h.symm
