import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourPrimitiveEvalColoring : (∀ α : ℂ, ∀ f : Polynomial ℤ, f.IsPrimitive → Irreducible f → Polynomial.aeval α f = 0 → (f.eval 1 ∉ ({-1, 0, 1} : Set ℤ) ∨ f.eval (-1) ∉ ({-1, 0, 1} : Set ℤ)) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 3, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro α f hprim hirr hroot hcond
  have hrat : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hr : Polynomial.aeval α (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hroot
  have divides (g : Polynomial ℤ) (hg : Polynomial.aeval α g = 0) : f ∣ g := by
    apply (hprim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
    apply (hrat.dvd_iff_aeval_eq_zero hr).mp
    rw [Polynomial.aeval_map_algebraMap]
    exact hg
  obtain ⟨a, ha, hm⟩ :
      ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ 2 ≤ ((f).eval a).natAbs := by
    rcases hcond with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      omega
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      omega
  set m := ((f).eval a).natAbs with hmdef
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
    have hdvd := divides _ hzero
    obtain ⟨q, hq⟩ := hdvd
    have heval := congrArg (Polynomial.eval a) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at heval
    have hf0 : (((f).eval a : ℤ) : ZMod m) = 0 := by
      have hself : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self _
      by_cases hs' : 0 ≤ (f).eval a
      · have ht : (f).eval a = (m : ℤ) := by omega
        rw [ht]
        exact_mod_cast hself
      · have ht : (f).eval a = -((m : ℤ)) := by omega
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
