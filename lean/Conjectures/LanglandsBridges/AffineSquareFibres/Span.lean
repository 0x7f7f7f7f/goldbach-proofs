import Mathlib

namespace SqAff

theorem spanning {k : Type*} [Field k] [CharP k 2] [IsAlgClosed k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k) :
      let X : Fin n → MvPolynomial (Fin n) k := MvPolynomial.X
      let f := fun i : Fin n =>
        X i ^ 2 - (MvPolynomial.C (b i) + ∑ j : Fin n, MvPolynomial.C (A i j) * X j)
      let I := Ideal.span (Set.range f)
      let B := fun s : Finset (Fin n) => Ideal.Quotient.mk I (∏ i ∈ s, X i)
      Submodule.span k (Set.range B) = ⊤ := by
  classical
  intro X f I B
  let M := Submodule.span k (Set.range B)
  let Q := Ideal.Quotient.mk I
  have hb (s) : B s ∈ M := Submodule.subset_span (Set.mem_range_self s)
  have hc (c : k) : Q (MvPolynomial.C c) = algebraMap k _ c :=
    Ideal.Quotient.mk_algebraMap k I c
  have rel (i) : Q (X i) ^ 2 = algebraMap k _ (b i) +
      ∑ j, algebraMap k _ (A i j) * Q (X j) := by
    have h : Q (X i ^ 2) = Q (MvPolynomial.C (b i) +
        ∑ j, MvPolynomial.C (A i j) * X j) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self (f := f) i))
    simpa only [map_pow, map_add, map_sum, map_mul, hc] using h
  have step (s : Finset (Fin n)) : ∀ i, Q (X i) * B s ∈ M := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro i
      by_cases hi : i ∈ s
      · have hs : B s = Q (X i) * B (s.erase i) := by
          change Q _ = Q _ * Q _
          rw [← map_mul, Finset.mul_prod_erase s X hi]
        rw [hs, ← mul_assoc, ← sq, rel, add_mul, Finset.sum_mul]
        refine M.add_mem ?_ (M.sum_mem fun j _ => ?_)
        · rw [← Algebra.smul_def]
          exact M.smul_mem _ (hb _)
        · rw [mul_assoc, ← Algebra.smul_def]
          exact M.smul_mem _ (ih _ (Finset.erase_ssubset hi) j)
      · have hs : B (insert i s) = Q (X i) * B s := by
          change Q _ = Q _ * Q _
          rw [Finset.prod_insert hi, map_mul]
        rw [← hs]
        exact hb _
  have stable (i) (x) (hx : x ∈ M) : Q (X i) * x ∈ M := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact step s i
    | zero => rw [mul_zero]; exact M.zero_mem
    | add x y _ _ h₁ h₂ => rw [mul_add]; exact M.add_mem h₁ h₂
    | smul a x _ h => rw [mul_smul_comm]; exact M.smul_mem a h
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Q p ∈ M
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : (1 : MvPolynomial (Fin n) k ⧸ I) ∈ M := by
      simpa only [B, Finset.prod_empty, map_one] using hb ∅
    rw [hc, ← mul_one (algebraMap k (MvPolynomial (Fin n) k ⧸ I) a), ← Algebra.smul_def]
    exact M.smul_mem a h
  | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
  | mul_X p i hp => rw [map_mul, mul_comm]; exact stable i _ hp

end SqAff
