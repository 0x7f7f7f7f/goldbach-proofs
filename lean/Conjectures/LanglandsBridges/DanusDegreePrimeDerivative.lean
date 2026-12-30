import Mathlib

theorem Conjectures.LanglandsBridges.DanusDegreePrimeDerivative : (by
  classical
  exact
    ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
      (F : Subfield K) [FiniteDimensional (↥F) K]
      (D : K →+ K),
      (∀ x : K, (x ∈ F ↔ (∃ y : K, y ^ p = x))) →
      Module.finrank (↥F) K = p →
      (∀ x y, D (x*y) = x * D y + y * D x) →
      D ≠ 0 → ∀ x : K, (D x = 0 ↔ x ∈ F)) := by
  classical
  intro K _ p _ _ F _ D hF hd hm hn
  have h1 : D 1 = 0 := by
    have h := hm 1 1
    simpa using h.symm
  have hh (y : K) (n : ℕ) : y * D (y^n) = (n : K) * y^n * D y := by
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ,hm,Nat.cast_succ]
      linear_combination y * ih
  have hv (x : K) (hx : x ∈ F) : D x = 0 := by
    obtain ⟨y,rfl⟩ := (hF x).mp hx
    by_cases h : y = 0
    · rw [h,zero_pow (Fact.out (p:=p.Prime)).ne_zero,map_zero]
    have e := hh y p
    rw [CharP.cast_eq_zero K p,zero_mul,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left h
  let A := Algebra.adjoin F {x : K | D x = 0}
  have hh' : ∀ x ∈ A, D x = 0 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact h
    | algebraMap x => exact hv _ x.property
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | mul x y _ _ hx hy => rw [hm,hx,hy,mul_zero,mul_zero,add_zero]
  haveI := Subalgebra.isSimpleOrder_of_finrank_prime F K (by rw [hd]; exact Fact.out)
  have ha : A = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top A).resolve_right (by
    intro h
    apply hn
    ext x
    exact hh' x (by rw [h]; trivial))
  intro x
  refine ⟨fun hx => ?_,hv x⟩
  have e : x ∈ A := Algebra.subset_adjoin hx
  rw [ha] at e
  obtain ⟨y,rfl⟩ := (show ∃ y : F, algebraMap F K y = x from e)
  exact y.property
