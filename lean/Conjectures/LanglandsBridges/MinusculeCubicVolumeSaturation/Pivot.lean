import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeoCert

noncomputable section
open scoped Classical
namespace MCV.Geo

variable {K : Type} [Field K] {G : Subgroup (AutV K)}

theorem index_cases (i : I) : i = 0 ∨ X i ∨ ∃ j : Y, i = y j := by
  by_cases hi : i = 0
  · exact .inl hi
  by_cases hx : X i
  · exact .inr (.inl hx)
  refine .inr (.inr ?_)
  by_contra he
  exact hx ⟨hi, fun j hj => he ⟨j, hj⟩⟩

private theorem pivot_X (ha : Available G) (v : V K) (i : I) (hi : X i) (hv : v i ≠ 0) :
    ∃ g ∈ G, g v 0 ≠ 0 := by
  by_cases h : v 0 = 0
  · obtain ⟨g, hg, he, _⟩ := ha 0 i (adj_X hi).2 1
    exact ⟨g, hg, by rw [he, h, one_mul, zero_add]; exact hv⟩
  · exact ⟨1, G.one_mem, h⟩

private theorem pivot (ha : Available G) (v : V K) (hv : v ≠ 0) :
    ∃ g ∈ G, g v 0 ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  rcases index_cases i with rfl | hx | ⟨j, rfl⟩
  · exact ⟨1, G.one_mem, hi⟩
  · exact pivot_X ha v i hx hi
  · obtain ⟨a, hax, hay⟩ := adj_y j
    by_cases h : v a = 0
    · obtain ⟨g, hg, he, _⟩ := ha a (y j) hay 1
      obtain ⟨u, hu, hv⟩ := pivot_X ha (g v) a hax (by rw [he, h, one_mul, zero_add]; exact hi)
      exact ⟨u * g, G.mul_mem hu hg, hv⟩
    · exact pivot_X ha v a hax h

private theorem clear_X (ha : Available G) (v : V K) (h₀ : v 0 ≠ 0)
    (s : Finset I) (hs : ∀ i ∈ s, X i) :
    ∃ g ∈ G, g v 0 ≠ 0 ∧ ∀ i ∈ s, g v i = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.one_mem, h₀, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, h0, hv⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hx := hs i (Finset.mem_insert_self i s)
    obtain ⟨g, hg, he, hf⟩ := ha i 0 (adj_X hx).1 (-u v i / u v 0)
    refine ⟨g * u, G.mul_mem hg hu, ?_, ?_⟩
    · change g (u v) 0 ≠ 0
      rw [hf]
      · exact h0
      · intro r hr
        rcases shift_X hx hr with ⟨h, _⟩ | ⟨⟨j, h⟩, _⟩
        · exact (hx.1 h.symm).elim
        · exact (y_ne_zero j h.symm).elim
    · intro j hj
      change g (u v) j = 0
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [he, div_mul_cancel₀ _ h0, add_neg_cancel]
      · rw [hf]
        · exact hv j hjs
        · intro r hr
          rcases shift_X hx hr with ⟨rfl, _⟩ | ⟨⟨k, h⟩, _⟩
          · exact (hi hjs).elim
          · exact ((hs j (Finset.mem_insert_of_mem hjs)).2 k h).elim

/-- Move a nonzero entry to the first position and clear its sixteen neighbours. -/
theorem reduce_X (ha : Available G) (v : V K) (hv : v ≠ 0) :
    ∃ g ∈ G, g v 0 ≠ 0 ∧ ∀ i, X i → g v i = 0 := by
  obtain ⟨g, hg, h0⟩ := pivot ha v hv
  obtain ⟨u, hu, hz, hx⟩ := clear_X ha (g v) h0 (Finset.univ.filter X)
    (fun _ h => (Finset.mem_filter.mp h).2)
  exact ⟨u * g, G.mul_mem hu hg, hz, fun i hi => hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

/-- The opposite operations fix all ten final rows. On the subspace
where these rows vanish, only the first coordinate changes. -/
theorem shear (ha : Available G) (s : Finset I) (hs : ∀ i ∈ s, X i) (a : I → K) :
    ∃ g ∈ G, (∀ v : V K, ∀ j, g v (y j) = v (y j)) ∧
      ∀ v : V K, (∀ j, v (y j) = 0) →
        (∀ i, i ≠ 0 → g v i = v i) ∧ g v 0 = v 0 + ∑ i ∈ s, a i * v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.one_mem, fun _ _ => rfl, fun v _ => ⟨fun _ _ => rfl, by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hy, hv⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hx := hs i (Finset.mem_insert_self i s)
    obtain ⟨g, hg, he, hf⟩ := ha 0 i (adj_X hx).2 (a i)
    refine ⟨g * u, G.mul_mem hg hu, ?_, ?_⟩
    · intro v j
      change g (u v) (y j) = v (y j)
      rw [hf]
      · exact hy v j
      · intro r hr
        rcases shift_zero hx hr with ⟨h, _⟩ | ⟨h, _⟩
        · exact (y_ne_zero j h).elim
        · exact (h.2 j rfl).elim
    · intro v h
      obtain ⟨hfix, hrow⟩ := hv v h
      constructor
      · intro j hj
        change g (u v) j = v j
        rw [hf]
        · exact hfix j hj
        · intro r hr
          rcases shift_zero hx hr with ⟨h₁, _⟩ | ⟨_, ⟨k, rfl⟩⟩
          · exact (hj h₁).elim
          · rw [hy, h]
      · change g (u v) 0 = _
        rw [he, hrow, hfix i hx.1, Finset.sum_insert hi, add_assoc, add_comm _ (a i * v i)]

end MCV.Geo
