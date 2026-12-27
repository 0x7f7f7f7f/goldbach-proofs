import Mathlib


theorem Conjectures.ArxivProblems.CayleyFourAlgebraicIntegralEvalThreeColor :
    ∀ α : ℂ, IsIntegral ℤ α →
      ((minpoly ℤ α).eval 1 ∉ ({-1, 0, 1} : Set ℤ) ∨
        (minpoly ℤ α).eval (-1) ∉ ({-1, 0, 1} : Set ℤ)) →
      ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 3,
        ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ),
          (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y := by
  intro α hα hcond
  obtain ⟨a, ha, hm⟩ :
      ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ 2 ≤ ((minpoly ℤ α).eval a).natAbs := by
    rcases hcond with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      omega
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      omega
  set m := ((minpoly ℤ α).eval a).natAbs with hmdef
  haveI : NeZero m := ⟨by omega⟩
  have hrep : ∀ x : Algebra.adjoin ℤ ({α} : Set ℂ),
      ∃ p : Polynomial ℤ, Polynomial.aeval α p = (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ (Polynomial.aeval α : Polynomial ℤ →ₐ[ℤ] ℂ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ α]
      exact x.2
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, hp⟩
  choose rep hrep using hrep
  have hadj : ∀ z : ZMod m,
      (if (z + 1).val = 0 ∧ m % 2 = 1 then (2 : Fin 3)
       else if (z + 1).val % 2 = 0 then 0 else 1) ≠
      (if z.val = 0 ∧ m % 2 = 1 then (2 : Fin 3)
       else if z.val % 2 = 0 then 0 else 1) := by
    intro z
    have hr : z.val < m := ZMod.val_lt z
    have hval : (z + 1).val = (z.val + 1) % m := by
      have h1 : z + 1 = ((z.val + 1 : ℕ) : ZMod m) := by
        push_cast
        rw [ZMod.natCast_val]
        simp
      rw [h1, ZMod.val_natCast]
    rw [hval]
    by_cases hlt : z.val + 1 < m
    · have k : (z.val + 1) % m = z.val + 1 := Nat.mod_eq_of_lt hlt
      rw [k]
      by_cases hmpar : m % 2 = 1 <;>
        split_ifs <;> first | decide | (exfalso; omega) | (exfalso; simp_all)
    · have heq : z.val + 1 = m := by omega
      have hmod : (z.val + 1) % m = 0 := by rw [heq]; exact Nat.mod_self m
      rw [hmod]
      by_cases hmpar : m % 2 = 1 <;>
        split_ifs <;> first | decide | (exfalso; omega) | (exfalso; simp_all)
  refine ⟨fun x => if (((rep x).eval a : ℤ) : ZMod m).val = 0 ∧ m % 2 = 1 then 2
                    else if (((rep x).eval a : ℤ) : ZMod m).val % 2 = 0 then 0 else 1, ?_⟩
  intro x y hxyedge
  obtain ⟨n, hn⟩ := hxyedge
  have hkey : (((rep y).eval a : ℤ) : ZMod m) = (((rep x).eval a : ℤ) : ZMod m) + 1 ∨
              (((rep y).eval a : ℤ) : ZMod m) = (((rep x).eval a : ℤ) : ZMod m) - 1 := by
    obtain ⟨s, hs, hdiff⟩ :
        ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (y : ℂ) - x = (s : ℂ) * α ^ n := by
      rcases hn with hn | hn
      · exact ⟨1, Or.inl rfl, by simpa using hn⟩
      · exact ⟨-1, Or.inr rfl, by push_cast; simpa using hn⟩
    have hzero :
        Polynomial.aeval α (rep y - rep x - Polynomial.C s * Polynomial.X ^ n) = 0 := by
      have h1 : Polynomial.aeval α (rep y - rep x - Polynomial.C s * Polynomial.X ^ n)
          = (y : ℂ) - x - (s : ℂ) * α ^ n := by
        simp [map_sub, map_mul, hrep x, hrep y]
      rw [h1, hdiff, sub_self]
    have hdvd : minpoly ℤ α ∣ rep y - rep x - Polynomial.C s * Polynomial.X ^ n := by
      have hmonic : (minpoly ℤ α).Monic := minpoly.monic hα
      set p := rep y - rep x - Polynomial.C s * Polynomial.X ^ n with hpdef
      have hdiv : p %ₘ minpoly ℤ α + minpoly ℤ α * (p /ₘ minpoly ℤ α) = p :=
        Polynomial.modByMonic_add_div p (minpoly ℤ α)
      have hr0 : p %ₘ minpoly ℤ α = 0 := by
        by_contra hr
        have hf1 : minpoly ℤ α ≠ 1 := by
          intro h0
          have h1 := minpoly.aeval ℤ α
          rw [h0] at h1
          simp at h1
        have hdeg : (p %ₘ minpoly ℤ α).natDegree < (minpoly ℤ α).natDegree :=
          Polynomial.natDegree_modByMonic_lt p hmonic hf1
        have haevalr : Polynomial.aeval α (p %ₘ minpoly ℤ α) = 0 := by
          have h1 : Polynomial.aeval α (p %ₘ minpoly ℤ α)
              + Polynomial.aeval α (minpoly ℤ α)
                * Polynomial.aeval α (p /ₘ minpoly ℤ α) = 0 := by
            have h2 := congrArg (Polynomial.aeval α) hdiv
            simpa [map_add, map_mul, hzero] using h2
          rw [minpoly.aeval] at h1
          simpa using h1
        have hdvdq : minpoly ℚ α ∣ (p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ) := by
          apply minpoly.dvd
          rw [Polynomial.aeval_map_algebraMap]
          exact haevalr
        have hmapne : (p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ) ≠ 0 := by
          intro h0
          apply hr
          have hinj : Function.Injective (algebraMap ℤ ℚ) := by
            rw [algebraMap_int_eq]
            exact Int.cast_injective
          have h2 := Polynomial.map_injective (algebraMap ℤ ℚ) hinj
          apply h2
          rw [h0]
          simp
        have hdegq : (minpoly ℚ α).natDegree
            ≤ ((p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvdq hmapne
        have hdegf : (minpoly ℚ α).natDegree = (minpoly ℤ α).natDegree := by
          rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα]
          exact hmonic.natDegree_map (algebraMap ℤ ℚ)
        have hdegmap : ((p %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree
            ≤ (p %ₘ minpoly ℤ α).natDegree :=
          Polynomial.natDegree_map_le
        omega
      refine ⟨p /ₘ minpoly ℤ α, ?_⟩
      rw [hr0, zero_add] at hdiv
      exact hdiv.symm
    obtain ⟨q, hq⟩ := hdvd
    have heval := congrArg (Polynomial.eval a) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at heval
    have hf0 : (((minpoly ℤ α).eval a : ℤ) : ZMod m) = 0 := by
      have hself : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self _
      by_cases hs' : 0 ≤ (minpoly ℤ α).eval a
      · have ht : (minpoly ℤ α).eval a = (m : ℤ) := by omega
        rw [ht]
        exact_mod_cast hself
      · have ht : (minpoly ℤ α).eval a = -((m : ℤ)) := by omega
        rw [ht]
        push_cast
        rw [hself, neg_zero]
    have hcast : (((rep y).eval a - (rep x).eval a - s * a ^ n : ℤ) : ZMod m) = 0 := by
      rw [heval]
      push_cast
      rw [hf0, zero_mul]
    have hsa : s * a ^ n = 1 ∨ s * a ^ n = -1 := by
      have han : a ^ n = 1 ∨ a ^ n = -1 := by
        rcases ha with rfl | rfl
        · simp
        · rcases Nat.even_or_odd n with h | h
          · exact Or.inl h.neg_one_pow
          · exact Or.inr h.neg_one_pow
      rcases hs with rfl | rfl <;> rcases han with h | h <;> simp [h]
    have hsub : (((rep y).eval a : ℤ) : ZMod m) - (((rep x).eval a : ℤ) : ZMod m)
        = ((s * a ^ n : ℤ) : ZMod m) := by
      have h2 := hcast
      push_cast at h2
      push_cast
      exact sub_eq_zero.mp h2
    rcases hsa with h | h <;> rw [h] at hsub
    · left
      push_cast at hsub
      linear_combination hsub
    · right
      push_cast at hsub
      linear_combination hsub
  dsimp only
  rcases hkey with h | h
  · rw [h]
    exact Ne.symm (hadj _)
  · have h2 := hadj ((((rep x).eval a : ℤ) : ZMod m) - 1)
    rw [sub_add_cancel] at h2
    rw [h]
    exact h2
