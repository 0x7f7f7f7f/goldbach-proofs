import Conjectures.LanglandsBridges.TenParameterContactChart.Probe

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {I J A : Type*} [Fintype I] [CommRing A]
variable {wt : I → ℕ} {p : MvPolynomial I A} {a b : ℕ}

theorem Hom.monomial (wt : I → ℕ) (m : I →₀ ℕ) (r : A) :
    Hom wt (MvPolynomial.monomial m r) 0 (∑ j : I, m j * wt j) := by
  intro n hn
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hn)
  rfl

theorem Hom.prod (s : Finset J) (deg : J → ℕ) {f : J → MvPolynomial I A}
    (h : ∀ j ∈ s, Hom wt (f j) 0 (deg j)) : Hom wt (∏ j ∈ s, f j) 0 (∑ j ∈ s, deg j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact Hom.one wt _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Hom.bind_with [Fintype J] (hp : Hom wt p a b) (wt' : J → ℕ)
    (F : I → MvPolynomial J A) (hF : ∀ j ∈ p.vars, Hom wt' (F j) 0 (wt j)) :
    Hom wt' (bind₁ F p) a b := by
  rw [p.as_sum,map_sum]
  apply Hom.sum
  intro m hm
  rw [bind₁_monomial]
  have he : (∑ j ∈ m.support, m j * wt j) + a = b := by
    rw [← hp m hm]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj,zero_mul]
  have h := Hom.prod m.support (fun j => m j * wt j) (f := fun j => F j ^ m j)
    (wt := wt') (by
      intro j hj
      have ht := (hF j (support_subset_vars_of_mem_support hm hj)).pow (m j)
      rwa [Nat.mul_zero] at ht)
  exact ((Hom.C wt' _ 0).trans h).adjust (by omega)

theorem Hom.bind (hp : Hom wt p a b) (F : I → MvPolynomial I A)
    (hF : ∀ j, Hom wt (F j) 0 (wt j)) : Hom wt (bind₁ F p) a b :=
  hp.bind_with wt F (fun i _ => hF i)

theorem Hom.coeff_eq_zero (hp : Hom wt p a b) (m : I →₀ ℕ)
    (hne : (∑ j, m j * wt j) + a ≠ b) : p.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => hne (hp m hm))

-- A graded injection also reflects homogeneity. Retain just the terms of
-- the required degree and compare the coefficients after substitution.
theorem Hom.preimage {F : I → MvPolynomial I A} (hp : Hom wt (bind₁ F p) a b)
    (hF : ∀ j, Hom wt (F j) 0 (wt j)) (hinj : Function.Injective (bind₁ F)) :
    Hom wt p a b := by
  let deg := fun m : I →₀ ℕ => ∑ j, m j * wt j
  let term := fun m => MvPolynomial.monomial m (p.coeff m)
  let q := ∑ m ∈ p.support, if deg m + a = b then term m else 0
  have hq : Hom wt q a b := by
    apply Hom.sum
    intro m _
    split
    · exact (Hom.monomial wt m _).adjust (by rwa [add_zero])
    · exact Hom.zero _ _ _
  have he : bind₁ F q = bind₁ F p := by
    ext n
    by_cases hn : deg n + a = b
    · change (bind₁ F q).coeff n = (bind₁ F p).coeff n
      conv_rhs => rw [p.as_sum]
      unfold q
      rw [map_sum,map_sum,coeff_sum,coeff_sum]
      apply Finset.sum_congr rfl
      intro m _
      split
      · rfl
      · rename_i hm
        rw [map_zero,AddMonoidAlgebra.coeff_zero]
        symm
        apply ((Hom.monomial wt m _).bind F hF).coeff_eq_zero
        change deg n + 0 ≠ deg m
        omega
    · rw [(hq.bind F hF).coeff_eq_zero n hn,hp.coeff_eq_zero n hn]
  rwa [← hinj he]

theorem inverse_hom {F G : I → MvPolynomial I A} (hF : ∀ j, Hom wt (F j) 0 (wt j))
    (hinv : ∀ j, bind₁ F (G j) = X j ∧ bind₁ G (F j) = X j)
    (j : I) : Hom wt (G j) 0 (wt j) := by
  have h : Function.LeftInverse (bind₁ G) (bind₁ F) := by
    intro p
    rw [bind₁_bind₁,show (fun j => bind₁ G (F j)) = X from funext fun j => (hinv j).2,
      bind₁_X_left]
    rfl
  apply Hom.preimage _ hF h.injective
  rw [(hinv j).1]
  exact Hom.X _ _

end TC
