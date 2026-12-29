import Mathlib

theorem Conjectures.LanglandsBridges.FullSupportEvaluationRelation : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [Infinite K]
      (V : Type*) [AddCommGroup V] [Module K V]
      (ι : Type*) [Fintype ι] [Nonempty ι] (e : ι → (V →ₗ[K] K)),
      ((∀ i : ι, ∀ x : V, (∀ j : ι, j ≠ i → e j x = 0) → x = 0) ↔
        ((∀ x : V, (∀ i : ι, e i x = 0) → x = 0) ∧
          ∃ w : ι → K, (∀ i, w i ≠ 0) ∧ ∀ x : V, (∑ i : ι, w i * e i x) = 0))) := by
  classical
  intro K _ _ V _ _ ι _ _ e
  constructor
  · intro h
    have hall (x : V) (hx : ∀ i, e i x = 0) : x = 0 :=
      h (Classical.choice ‹Nonempty ι›) x (fun j _ => hx j)
    let E : V →ₗ[K] (ι → K) := LinearMap.pi e
    have hn (i : ι) : (Pi.single i (1 : K) : ι → K) ∉ E.range := by
      rintro ⟨x, hx⟩
      have hx0 : x = 0 := h i x (fun j hj => by
        have hjx := congrFun hx j
        change e j x = Pi.single (M := fun _ : ι => K) i (1 : K) j at hjx
        simpa [Pi.single_eq_of_ne hj] using hjx)
      have hi := congrFun hx i
      change e i x = Pi.single (M := fun _ : ι => K) i (1 : K) i at hi
      simp [hx0] at hi
    let f (i : ι) : Module.Dual K (Module.Dual K (ι → K)) :=
      Module.Dual.eval K (ι → K) (Pi.single i 1)
    have hf (i : ι) : ∃ q ∈ E.range.dualAnnihilator, f i q ≠ 0 := by
      obtain ⟨q, hq, hk⟩ := Submodule.exists_le_ker_of_notMem (hn i)
      exact ⟨q, (Submodule.mem_dualAnnihilator q).mpr (fun v hv =>
        LinearMap.mem_ker.mp (hk hv)), hq⟩
    obtain ⟨q, hq, hqn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ f hf
    refine ⟨hall, fun i => q (Pi.single i 1), hqn, ?_⟩
    intro x
    have hz := (Submodule.mem_dualAnnihilator q).mp hq (E x) ⟨x, rfl⟩
    have hs : E x = ∑ i, e i x • Pi.single i (1 : K) := pi_eq_sum_univ' (E x)
    rw [hs, map_sum] at hz
    simpa [map_smul, smul_eq_mul, mul_comm] using hz
  · rintro ⟨hall, w, hwn, hw⟩ i x hx
    apply hall x
    intro j
    by_cases hj : j = i
    · subst j
      have hz := hw x
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hx j hj, mul_zero])
        (fun hi => (hi (Finset.mem_univ i)).elim)] at hz
      exact (mul_eq_zero.mp hz).resolve_left (hwn i)
    · exact hx j hj
