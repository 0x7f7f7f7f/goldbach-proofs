import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralizerIntegralWitness : (by
  classical
  exact
    ∀ (I J G : Type) [Fintype I] [Fintype J] [Group G]
      (ρ : Representation ℚ G (I → ℚ)) (β : J → (I → ℚ) →ₗ[ℚ] ℚ)
      (Z : Set J),
      (∀ j, (j ∈ Z ↔ ∀ x ∈ ρ.invariants, β j x = 0)) →
      ∃ y : I → ℤ, (fun i => (y i : ℚ)) ∈ ρ.invariants ∧
        ∀ j, (β j (fun i => (y i : ℚ)) = 0 ↔ j ∈ Z)) := by
  classical
  intro I J G _ _ _ ρ β Z hz
  have pick (S : Finset J) : ∃ x ∈ ρ.invariants, ∀ i ∈ S, i ∉ Z → β i x ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,ρ.invariants.zero_mem,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨x,hx,hn⟩ := ih
      by_cases hgood : j ∉ Z → β j x ≠ 0
      · exact ⟨x,hx,by intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi; exact hgood; exact hn _ hi⟩
      push Not at hgood
      have hu := mt (hz j).mpr hgood.1
      push Not at hu
      obtain ⟨v,hv,hvj⟩ := hu
      let B := S.filter (fun i => i ∉ Z)
      let F := fun i => {t : ℚ | β i (x + t • v) = 0}
      have hF : ∀ i ∈ (↑B : Set J), (F i).Finite := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        apply Set.Subsingleton.finite
        intro a ha b hb
        simp only [F,Set.mem_setOf_eq,map_add,map_smul,smul_eq_mul] at ha hb
        by_cases h : β i v = 0
        · exact (hn i hi'.1 hi'.2 (by simpa [h] using ha)).elim
        exact mul_right_cancel₀ h (add_left_cancel (ha.trans hb.symm))
      obtain ⟨t,ht⟩ := ((B.finite_toSet.biUnion hF).insert 0).exists_notMem
      have ht0 : t ≠ 0 := by intro h; exact ht (by simp [h])
      refine ⟨x + t • v,ρ.invariants.add_mem hx (ρ.invariants.smul_mem t hv),?_⟩
      intro i hi hz' h0
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [hgood.2,ht0,hvj] using h0
      have hb : i ∈ (↑B : Set J) := Finset.mem_filter.mpr ⟨hi,hz'⟩
      exact ht (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hb,h0⟩⟩))
  obtain ⟨x,hx,hn⟩ := pick Finset.univ
  let d := ∏ i, (x i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (x i).den_ne_zero
  have hy (i : I) : ∃ z : ℤ, (z : ℚ) = (d : ℚ) * x i := by
    have hv : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨r,hr⟩ := hv
    refine ⟨(r : ℤ) * (x i).num,?_⟩
    have h0 : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
    have he := (div_eq_iff h0).mp (x i).num_div_den
    rw [hr,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,he]
    ring
  choose y hy using hy
  refine ⟨y,?_⟩
  rw [show (fun i => (y i : ℚ)) = (d : ℚ) • x from funext hy]
  have hm := ρ.invariants.smul_mem (d : ℚ) hx
  refine ⟨hm,fun j => ⟨?_,fun h => (hz j).mp h _ hm⟩⟩
  intro h
  by_contra hh
  rw [map_smul,smul_eq_mul] at h
  exact mul_ne_zero (by exact_mod_cast hd : (d : ℚ) ≠ 0) (hn j (Finset.mem_univ _) hh) h
