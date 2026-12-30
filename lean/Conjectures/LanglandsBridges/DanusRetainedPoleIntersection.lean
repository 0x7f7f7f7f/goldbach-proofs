import Mathlib
-- Danus, Langlands_function_fields_fact_graph, facts/20a65792b8b75bc7.md L89. Retained identity ideals.
-- Related manuscript https://jihaoliu.org/abs/2612.0205v1/.

theorem Conjectures.LanglandsBridges.DanusRetainedPoleIntersection : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (I : Ideal R) (p : ℕ → R) (n : ℕ),
      let J := fun m => Ideal.span (p '' (↑(Finset.range m) : Set ℕ))
      (∀ i < n, ∀ x : R, p i * x ∈ I ⊔ J i → x ∈ I ⊔ J i) →
      I ⊓ J n = I * J n) := by
  intro R _ I p n J h
  induction n with
  | zero => simp [J]
  | succ n ih =>
    specialize ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have e : J (n+1) = Ideal.span {p n} ⊔ J n := by
      unfold J
      rw [Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    have old : J n ≤ J (n+1) := by rw [e]; exact le_sup_right
    have gen : p n ∈ J (n+1) := by
      rw [e]
      exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    refine le_antisymm ?_ Ideal.mul_le_inf
    intro x hx
    obtain ⟨hi,hj⟩ := Submodule.mem_inf.mp hx
    rw [e,Ideal.mem_span_singleton_sup] at hj
    obtain ⟨a,b,hb,rfl⟩ := hj
    have ha : a ∈ I ⊔ J n := h n (Nat.lt_succ_self n) a (by
      rw [mul_comm]
      exact Submodule.mem_sup.mpr ⟨_,hi,-b,(J n).neg_mem hb,by abel⟩)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul,add_assoc] at hi ⊢
    have hleft := Ideal.mul_mem_mul hu gen
    have hrest : v * p n + b ∈ I ⊓ J n := by
      refine Submodule.mem_inf.mpr ⟨?_, (J n).add_mem ((J n).mul_mem_right _ hv) hb⟩
      simpa only [add_sub_cancel_left] using I.sub_mem hi (I.mul_mem_right (p n) hu)
    rw [ih] at hrest
    exact (I * J (n+1)).add_mem hleft (Ideal.mul_mono le_rfl old hrest)
