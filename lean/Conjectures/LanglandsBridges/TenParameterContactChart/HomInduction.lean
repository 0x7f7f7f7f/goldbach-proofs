import Conjectures.LanglandsBridges.TenParameterContactChart.WeightedBind

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {V R : Type} [Fintype V] [CommRing R]
variable {wt : V → ℕ} {p : MvPolynomial V R} {t : ℕ}

/-- Graded induction by products of individual variables and sums in one degree. -/
theorem Hom.by_degree (hp : Hom wt p 0 t) (F : ℕ → MvPolynomial V R → Prop)
    (hz : ∀ n, F n 0) (hc : ∀ c, F 0 (MvPolynomial.C c))
    (ha : ∀ n p q, F n p → F n q → F n (p + q))
    (hm : ∀ n p i, Hom wt p 0 n → F n p → F (n + wt i) (p * MvPolynomial.X i)) :
    F t p := by
  have hmon (c : R) (m : V →₀ ℕ) :
      F (∑ j, m j * wt j) (MvPolynomial.monomial m c) := by
    induction m using Finsupp.induction with
    | zero =>
      simp only [Finsupp.coe_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
      exact hc c
    | single_add i e m _ _ ih =>
      rw [add_comm]
      suffices ∀ k : ℕ, F (∑ j, (m + Finsupp.single i k) j * wt j)
          (MvPolynomial.monomial (m + Finsupp.single i k) c) from this e
      intro k
      induction k with
      | zero => simpa using ih
      | succ k h =>
        rw [Finsupp.single_add,← add_assoc,monomial_add_single,pow_one]
        have he (s : V →₀ ℕ) :
            (∑ j, (s + Finsupp.single i 1 : V →₀ ℕ) j * wt j) = (∑ j, s j * wt j) + wt i := by
          simp [Finsupp.single_apply,Nat.add_mul,ite_mul,Finset.sum_add_distrib]
        rw [he]
        exact hm _ _ _ (Hom.monomial _ _ _) h
  have hsum (s : Finset (V →₀ ℕ)) (hs : s ⊆ p.support) :
      F t (∑ m ∈ s, MvPolynomial.monomial m (p.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hz t
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      refine ha _ _ _ ?_ (ih (by exact fun _ h => hs (Finset.mem_insert_of_mem h)))
      have he := hp m (hs (Finset.mem_insert_self ..))
      rw [add_zero] at he
      rw [← he]
      exact hmon _ _
  simpa only [← MvPolynomial.as_sum] using hsum p.support (Finset.Subset.refl _)

end TC
