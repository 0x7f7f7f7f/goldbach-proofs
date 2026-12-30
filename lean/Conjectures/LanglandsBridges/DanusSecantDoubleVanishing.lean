import Mathlib

theorem Conjectures.LanglandsBridges.DanusSecantDoubleVanishing : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (x : I → k) (s a : Polynomial k),
      Function.Injective x → (∀ i, a.eval (x i) ≠ 0) →
      ((∀ i, (Polynomial.X - Polynomial.C (x i))^2 ∣ s*a^2) ↔
        (∏ i, (Polynomial.X - Polynomial.C (x i))^2) ∣ s)) := by
  classical
  intro k I _ _ x s a hx ha
  constructor
  · intro h
    refine Fintype.prod_dvd_of_coprime (fun i j hij =>
      IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C hx hij)) ?_
    intro i
    have hc : IsCoprime (Polynomial.X - Polynomial.C (x i)) a :=
      (Polynomial.irreducible_X_sub_C (x i)).coprime_iff_not_dvd.mpr
        (fun hd => ha i (Polynomial.dvd_iff_isRoot.mp hd))
    exact (hc.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right (h i)
  · intro h i
    exact dvd_mul_of_dvd_left
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans h) _
