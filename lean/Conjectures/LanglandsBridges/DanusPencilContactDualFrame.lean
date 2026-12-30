import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
/- Danus Langlands_function_fields_fact_graph, facts/7ac9f57eb2cd212e.md L85. Related manuscript by Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/ . Original proof. -/

theorem Conjectures.LanglandsBridges.DanusPencilContactDualFrame : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Fintype I]
      (J : V →ₗ[k] (I → k × k)) (h : V),
      Function.Surjective J → LinearMap.ker J = Submodule.span k {h} →
      h ≠ 0 → ∀ l : V →ₗ[k] k, l h = 0 →
        ∃! c : I → k × k, ∀ v, l v = ∑ i, ((c i).1 * (J v i).1 + (c i).2 * (J v i).2)) := by
  classical
  intro k V I _ _ _ _ J h hJ hk _ l hl
  choose u hu using fun i : I => hJ (fun j => if i = j then ((1:k),(0:k)) else 0)
  choose w hw using fun i : I => hJ (fun j => if i = j then ((0:k),(1:k)) else 0)
  refine ⟨fun i => (l (u i), l (w i)), ?_, ?_⟩
  · intro v
    let y := ∑ i, ((J v i).1 • u i + (J v i).2 • w i)
    have hy : J y = J v := by
      unfold y
      rw [map_sum]
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [hu, hw, Prod.smul_mk, smul_eq_mul]
      · intro i _ hij
        simp [hu, hw, hij]
      · simp
    have hsub : v - y ∈ LinearMap.ker J := by rw [LinearMap.mem_ker, map_sub, hy, sub_self]
    have hle : LinearMap.ker J ≤ LinearMap.ker l := by
      rw [hk, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hl
    have hly := LinearMap.mem_ker.mp (hle hsub)
    rw [map_sub, sub_eq_zero] at hly
    rw [hly]
    simp [y, smul_eq_mul, mul_comm]
  · intro c hc
    funext i
    apply Prod.ext
    · symm
      rw [hc, Finset.sum_eq_single i]
      · simp [hu]
      · intro j _ hji
        simp [hu, Ne.symm hji]
      · simp
    · change (c i).2 = l (w i)
      symm
      rw [hc, Finset.sum_eq_single i]
      · simp [hw]
      · intro j _ hji
        simp [hw, Ne.symm hji]
      · simp
