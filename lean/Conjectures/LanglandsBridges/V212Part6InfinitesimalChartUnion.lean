import Mathlib

theorem Conjectures.LanglandsBridges.V212Part6InfinitesimalChartUnion : (by
  classical
  exact
    ∀ (k I J : Type) [CommRing k],
      let R := MvPolynomial (I ⊕ J) k
      let t := fun i : I => (MvPolynomial.X (Sum.inl i) : R)
      let z := fun j : J => (MvPolynomial.X (Sum.inr j) : R)
      let T : Ideal R := Ideal.span (Set.range t)
      let Z : Ideal R := Ideal.span (Set.range z)
      let P := Z * T + Z ^ 2
      P = Z ⊓ (T + Z ^ 2) ∧
      ∀ a b : R, a - b ∈ T + Z →
        ∃ c : R, c - a ∈ Z ∧ c - b ∈ T + Z ^ 2 ∧
          ∀ d : R, d - a ∈ Z → d - b ∈ T + Z ^ 2 → d - c ∈ P) := by
  classical
  intro k I J _ R t z T Z P
  let π : R →+* R := MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim t (fun _ => 0))
  have hπ_t : ∀ i : I, π (t i) = t i := fun i => by
    change MvPolynomial.eval₂ MvPolynomial.C (Sum.elim t (fun _ => 0)) (MvPolynomial.X (Sum.inl i)) = t i
    rw [MvPolynomial.eval₂_X]
    rfl
  have hπ_z : ∀ j : J, π (z j) = 0 := fun j => by
    change MvPolynomial.eval₂ MvPolynomial.C (Sum.elim t (fun _ => 0)) (MvPolynomial.X (Sum.inr j)) = 0
    rw [MvPolynomial.eval₂_X]
    rfl
  have hsub_mem_Z : ∀ f : R, f - π f ∈ Z := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : π (MvPolynomial.C a) = MvPolynomial.C a := by
        change MvPolynomial.eval₂ MvPolynomial.C (Sum.elim t (fun _ => 0)) (MvPolynomial.C a) = MvPolynomial.C a
        rw [MvPolynomial.eval₂_C]
      rw [hC, sub_self]
      exact Z.zero_mem
    | add f g hf hg =>
      have hfg : (f + g) - π (f + g) = (f - π f) - (-(g - π g)) := by
        simp [map_add]
        ring
      rw [hfg]
      exact Z.sub_mem hf (Z.neg_mem hg)
    | mul_X f s hf =>
      cases s with
      | inl i =>
        have hfx : f * MvPolynomial.X (Sum.inl i) - π (f * MvPolynomial.X (Sum.inl i)) =
            (f - π f) * t i := by
          rw [map_mul, show π (MvPolynomial.X (Sum.inl i)) = t i from hπ_t i]
          simp [t]
          ring
        rw [hfx]
        exact Z.mul_mem_right (t i) hf
      | inr j =>
        have hfx : f * MvPolynomial.X (Sum.inr j) - π (f * MvPolynomial.X (Sum.inr j)) =
            f * z j := by
          rw [map_mul, show π (MvPolynomial.X (Sum.inr j)) = 0 from hπ_z j]
          simp [z]
        rw [hfx]
        exact Z.mul_mem_left f (Ideal.subset_span ⟨j, rfl⟩)
  have hπ_zero_of_mem_Z : ∀ g ∈ Z, π g = 0 := by
    intro g hg
    have hle : Z ≤ RingHom.ker π := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hπ_z j
    exact hle hg
  have hZT : Z ⊓ T ≤ Z * T := by
    rintro u ⟨huZ, huT⟩
    have hmem : u ∈ Submodule.span R (Set.range t) := huT
    rcases (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem with ⟨f, rfl⟩
    have hπu : π (f.sum fun i r => r • t i) = 0 := hπ_zero_of_mem_Z _ huZ
    have hrew : (f.sum fun i r => r • t i) =
        ∑ i ∈ f.support, (f i - π (f i)) * t i := by
      have h0 : ∑ i ∈ f.support, π (f i) * t i = 0 := by
        calc ∑ i ∈ f.support, π (f i) * t i
            = ∑ i ∈ f.support, π (f i * t i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [map_mul, hπ_t i]
          _ = π (∑ i ∈ f.support, f i * t i) := by simp [map_sum]
          _ = π (f.sum fun i r => r • t i) := by simp [Finsupp.sum, smul_eq_mul]
          _ = 0 := hπu
      calc (f.sum fun i r => r • t i)
          = (∑ i ∈ f.support, f i * t i) - 0 := by simp [Finsupp.sum, smul_eq_mul]
        _ = (∑ i ∈ f.support, f i * t i) - ∑ i ∈ f.support, π (f i) * t i := by rw [h0]
        _ = ∑ i ∈ f.support, (f i * t i - π (f i) * t i) := by rw [Finset.sum_sub_distrib]
        _ = ∑ i ∈ f.support, (f i - π (f i)) * t i := by
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    refine Submodule.sum_mem (Z * T) fun i _ => ?_
    exact Ideal.mul_mem_mul (hsub_mem_Z (f i)) (Ideal.subset_span ⟨i, rfl⟩)
  have hP : P = Z ⊓ (T + Z ^ 2) := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · exact sup_le Ideal.mul_le_left (by rw [pow_two]; exact Ideal.mul_le_right)
      · exact sup_le (le_trans Ideal.mul_le_right le_sup_left) le_sup_right
    · rintro x ⟨hxZ, hxTZ⟩
      rw [show T + Z ^ 2 = T ⊔ Z ^ 2 from Ideal.add_eq_sup] at hxTZ
      change x ∈ T ⊔ Z ^ 2 at hxTZ
      rw [Submodule.mem_sup] at hxTZ
      rcases hxTZ with ⟨u, huT, v, hvZ2, rfl⟩
      have hvZ : v ∈ Z := (by rw [pow_two]; exact Ideal.mul_le_right : Z ^ 2 ≤ Z) hvZ2
      have huZ : u ∈ Z := by
        have : u = (u + v) - v := by ring
        rw [this]
        exact Z.sub_mem hxZ hvZ
      have huZT : u ∈ Z * T := hZT ⟨huZ, huT⟩
      have hsup : u + v ∈ Z * T ⊔ Z ^ 2 := by
        rw [Submodule.mem_sup]
        exact ⟨u, huZT, v, hvZ2, rfl⟩
      exact hsup
  refine ⟨hP, ?_⟩
  intro a b hab
  rw [show T + Z = T ⊔ Z from Ideal.add_eq_sup, Submodule.mem_sup] at hab
  rcases hab with ⟨u, huT, v, hvZ, huv⟩
  refine ⟨a - v, ?_, ?_, ?_⟩
  · have : (a - v) - a = -v := by ring
    rw [this]
    exact Z.neg_mem hvZ
  · have : (a - v) - b = u := by
      calc (a - v) - b = (a - b) - v := by ring
        _ = (u + v) - v := by rw [← huv]
        _ = u := by ring
    rw [this]
    exact Submodule.mem_sup_left huT
  · intro d hda hdb
    rw [hP]
    refine ⟨?_, ?_⟩
    · have : d - (a - v) = (d - a) - (-v) := by ring
      rw [this]
      exact Z.sub_mem hda (Z.neg_mem hvZ)
    · have hcb : (a - v) - b ∈ T + Z ^ 2 := by
        have : (a - v) - b = u := by
          calc (a - v) - b = (a - b) - v := by ring
            _ = (u + v) - v := by rw [← huv]
            _ = u := by ring
        rw [this]
        exact Submodule.mem_sup_left huT
      have : d - (a - v) = (d - b) - ((a - v) - b) := by ring
      rw [this]
      exact (T + Z ^ 2).sub_mem hdb hcb
