import Mathlib

/-! Reflection of a component selected by infinitely many diagonal zeros.
The coefficient variable is z and the outer variable is w. -/

noncomputable section
open Polynomial
open scoped ComplexConjugate

namespace LDReflect

abbrev Poly := Polynomial (Polynomial ℂ)

/-- Zeros in the prescribed set, retaining their first coordinate. -/
def traceZeros (E : Set ℂ) (P : Poly) : Set ℂ :=
  {z | z ∈ E ∧ P.evalEval z (conj z) = 0}

/-- Exchange z and w, then conjugate every scalar coefficient. -/
def reflect : Poly ≃+* Poly :=
  (Bivariate.swap (R := ℂ)).toRingEquiv.trans
    (mapEquiv (mapEquiv (starRingAut : ℂ ≃+* ℂ)))

theorem eval_swap (P : Poly) (z w : ℂ) :
    (Bivariate.swap P).evalEval z w = P.evalEval w z := by
  simpa only [coe_aevalAeval_eq_evalEval] using
    (Bivariate.aevalAeval_swap z w P)

theorem eval_reflect (P : Poly) (z w : ℂ) :
    (reflect P).evalEval z w = conj (P.evalEval (conj w) (conj z)) := by
  have h := map_mapRingHom_evalEval (starRingEnd ℂ) (Bivariate.swap P) (conj z) (conj w)
  rw [starRingEnd_self_apply, starRingEnd_self_apply, eval_swap] at h
  exact h

/-- Coefficient form of the exchange, with the outer index first. -/
theorem coeff_swap (P : Poly) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = i <;> by_cases hn : n = j <;>
        simp only [coeff_monomial_apply, hm, hn, ite_true, ite_false, coeff_zero]

theorem coeff_reflect (P : Poly) (i j : ℕ) :
    ((reflect P).coeff i).coeff j = conj ((P.coeff j).coeff i) := by
  change (((Bivariate.swap P).map (mapRingHom (starRingEnd ℂ))).coeff i).coeff j = _
  rw [coeff_map]
  change (((Bivariate.swap P).coeff i).map (starRingEnd ℂ)).coeff j = _
  rw [coeff_map, coeff_swap]

theorem reflect_reflect (P : Poly) : reflect (reflect P) = P := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro j
  rw [coeff_reflect, coeff_reflect, starRingEnd_self_apply]

theorem natDegree_reflect (P : Poly) :
    (reflect P).natDegree = (Bivariate.swap P).natDegree := by
  have inj : Function.Injective (mapRingHom (starRingEnd ℂ)) :=
    (mapEquiv (starRingAut : ℂ ≃+* ℂ)).injective
  exact natDegree_map_eq_of_injective inj (Bivariate.swap P)

/-- An infinite trace rules out polynomials independent of w. -/
theorem natDegree_pos_of_trace {P : Poly} {E : Set ℂ}
    (hP : P ≠ 0) (hE : (traceZeros E P).Infinite) : 0 < P.natDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have hC := eq_C_of_natDegree_eq_zero h
  have hz : P.coeff 0 = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine hE.mono ?_
    intro z hZ
    have hval := hZ.2
    rw [hC, evalEval_C] at hval
    exact hval
  exact hP (hC.trans (by rw [hz, map_zero]))

/-- Pick an actual irreducible polynomial factor, without choosing a parametrization. -/
theorem exists_irreducible_trace {E : Set ℂ} (G : Poly) :
    G ≠ 0 → (traceZeros E G).Infinite →
      ∃ P : Poly, Irreducible P ∧ P ∣ G ∧ (traceZeros E P).Infinite := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => (h rfl).elim
  | unit U hu =>
    intro _ hinf
    obtain ⟨z, _, hz⟩ := hinf.nonempty
    have hnon : U.evalEval z (conj z) ≠ 0 :=
      (hu.map (evalEvalRingHom z (conj z))).ne_zero
    exact (hnon hz).elim
  | mul A B hA hB ih =>
    intro _ hinf
    have h : (traceZeros E B ∪ traceZeros E A).Infinite := by
      refine hinf.mono ?_
      rintro z ⟨hz, hval⟩
      rw [evalEval_mul, mul_eq_zero] at hval
      exact hval.imp (fun hb => ⟨hz, hb⟩) (fun ha => ⟨hz, ha⟩)
    rcases Set.infinite_union.mp h with hb | ha
    · exact ⟨B, hB, dvd_mul_right _ _, hb⟩
    · obtain ⟨P, hp, hd, hi⟩ := ih hA ha
      exact ⟨P, hp, hd.trans (dvd_mul_left _ _), hi⟩

/-- Specialize the resultant Bézout identity. This remains valid
at points where specialization lowers either degree. -/
theorem resultant_zero_of_common {P Q : Poly}
    (hp : 0 < P.natDegree)
    (hinf : {z : ℂ | ∃ w : ℂ, P.evalEval z w = 0 ∧ Q.evalEval z w = 0}.Infinite) :
    P.resultant Q = 0 := by
  obtain ⟨A, B, _, _, hAB⟩ := exists_mul_add_mul_eq_C_resultant P Q
    (le_refl P.natDegree) (le_refl Q.natDegree) (Or.inl hp.ne')
  apply eq_zero_of_infinite_isRoot
  refine hinf.mono ?_
  rintro z ⟨w, hP, hQ⟩
  have h := congrArg (evalEval z w) hAB
  rw [evalEval_add, evalEval_mul, evalEval_mul, evalEval_C, hP, hQ,
    zero_mul, zero_mul, add_zero] at h
  exact h.symm

private theorem irreducible_dvd_of_resultant_zero {k : Type*} [Field k]
    {p q : Polynomial k} (hp : Irreducible p) (hr : p.resultant q = 0) : p ∣ q :=
  (EuclideanDomain.dvd_or_coprime p q hp).resolve_right
    (fun hc => resultant_ne_zero p q hc hr)

/-- Infinitely many common first coordinates force divisibility in the
polynomial ring itself. The second coordinate can vary without any regularity. -/
theorem dvd_of_infinite_common {P Q : Poly}
    (hP : Irreducible P) (hp : 0 < P.natDegree)
    (hinf : {z : ℂ | ∃ w : ℂ, P.evalEval z w = 0 ∧ Q.evalEval z w = 0}.Infinite) :
    P ∣ Q := by
  let K := FractionRing (Polynomial ℂ)
  let ι := algebraMap (Polynomial ℂ) K
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hprim := hP.isPrimitive hp.ne'
  have hir : Irreducible (P.map ι) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hP
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := K)
  apply irreducible_dvd_of_resultant_zero hir
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map, resultant_zero_of_common hp hinf, map_zero]

/-- A primitive polynomial has no identically zero specialization. -/
theorem fiber_ne_zero {P : Poly} (hp : P.IsPrimitive) (z : ℂ) :
    P.map (evalRingHom z) ≠ 0 := by
  intro he
  apply not_isUnit_X_sub_C z
  apply isPrimitive_iff_isUnit_of_C_dvd.mp hp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot]
  have hx := congrArg (fun f : Polynomial ℂ => f.coeff i) he
  change (P.map (evalRingHom z)).coeff i = (0 : Polynomial ℂ).coeff i at hx
  rw [coeff_map, coeff_zero] at hx
  exact hx

/-- Data for applying the degree and pole arguments to a chosen component. -/
structure Component (E : Set ℂ) (G P : Poly) : Prop where
  irreducible : Irreducible P
  divides : P ∣ G
  infinite : (traceZeros E P).Infinite
  positive : 0 < P.natDegree
  equal_degrees : (Bivariate.swap P).natDegree = P.natDegree
  associated : Associated P (reflect P)
  symmetric : ∀ z w : ℂ, P.evalEval z w = 0 ↔ P.evalEval (conj w) (conj z) = 0

/-- Choose a reflected irreducible component meeting the given diagonal set
infinitely often. The symmetry holds on all fibers, with no poles removed. -/
theorem exists_component {G : Poly} {E : Set ℂ}
    (hG : G ≠ 0) (hE : (traceZeros E G).Infinite) :
    ∃ P : Poly, Component E G P := by
  obtain ⟨P, hp, hd, hi⟩ := exists_irreducible_trace G hG hE
  have hdeg := natDegree_pos_of_trace hp.ne_zero hi
  have hir : Irreducible (reflect P) := hp.map reflect
  have hdv : P ∣ reflect P := by
    apply dvd_of_infinite_common hp hdeg
    refine hi.mono ?_
    rintro z ⟨_, hz⟩
    refine ⟨conj z, hz, ?_⟩
    rw [eval_reflect, starRingEnd_self_apply, hz, map_zero]
  have hdv' := hp.dvd_symm hir hdv
  have heq : (Bivariate.swap P).natDegree = P.natDegree := by
    rw [← natDegree_reflect]
    exact le_antisymm (natDegree_le_of_dvd hdv' hp.ne_zero)
      (natDegree_le_of_dvd hdv hir.ne_zero)
  refine ⟨P, hp, hd, hi, hdeg, heq, hp.associated_of_dvd hir hdv, ?_⟩
  intro z w
  have h : P.evalEval z w = 0 ↔ (reflect P).evalEval z w = 0 := by
    constructor
    · intro hv
      simpa only [hv, zero_dvd_iff] using evalEval_dvd z w hdv
    · intro hv
      simpa only [hv, zero_dvd_iff] using evalEval_dvd z w hdv'
  simpa only [eval_reflect, starRingEnd_apply, star_eq_zero] using h

namespace Component
variable {E : Set ℂ} {G P : Poly}

theorem outer_degree_le (h : Component E G P) (hg : G ≠ 0) :
    P.natDegree ≤ G.natDegree := natDegree_le_of_dvd h.divides hg

theorem fiber_nonzero (h : Component E G P) (z : ℂ) :
    P.map (evalRingHom z) ≠ 0 :=
  fiber_ne_zero (h.irreducible.isPrimitive h.positive.ne') z

theorem swapped_fiber_nonzero (h : Component E G P) (w : ℂ) :
    (Bivariate.swap P).map (evalRingHom w) ≠ 0 := by
  have hr : Irreducible (Bivariate.swap P) := h.irreducible.map Bivariate.swap
  exact fiber_ne_zero (hr.isPrimitive (by rw [h.equal_degrees]; exact h.positive.ne')) w

/-- Removing the zeros of the leading coefficient still leaves infinitely many
selected points, at which specialization preserves the full outer degree. -/
theorem regular_trace (h : Component E G P) :
    {z ∈ traceZeros E P | (P.map (evalRingHom z)).natDegree = P.natDegree}.Infinite := by
  have hf := finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr h.irreducible.ne_zero)
  refine (h.infinite.sdiff hf).mono ?_
  intro z hz
  exact ⟨hz.1, natDegree_map_of_leadingCoeff_ne_zero (evalRingHom z) hz.2⟩

theorem specialize_dvd (h : Component E G P) (z : ℂ) :
    P.map (evalRingHom z) ∣ G.map (evalRingHom z) :=
  Polynomial.map_dvd _ h.divides

/-- The same normalization works over the rational function field and
at every ordinary fiber where the leading coefficient survives. -/
theorem normalized_dvd {k : Type*} [Field k] (h : Component E G P)
    (ι : Polynomial ℂ →+* k) (hr : ι P.leadingCoeff ≠ 0) :
    (P.map ι * C (ι P.leadingCoeff)⁻¹).Monic ∧
    (P.map ι * C (ι P.leadingCoeff)⁻¹).natDegree = P.natDegree ∧
    P.map ι * C (ι P.leadingCoeff)⁻¹ ∣ G.map ι := by
  have he := leadingCoeff_map_of_leadingCoeff_ne_zero ι hr
  have hn : P.map ι ≠ 0 := leadingCoeff_ne_zero.mp (he.trans_ne hr)
  refine ⟨?_, ?_, ?_⟩
  · rw [← he]
    exact monic_mul_leadingCoeff_inv hn
  · rw [natDegree_mul_C (inv_ne_zero hr), natDegree_map_of_leadingCoeff_ne_zero ι hr]
  · have hu : IsUnit (C (ι P.leadingCoeff)⁻¹) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hr))
    exact hu.mul_right_dvd.mpr (Polynomial.map_dvd ι h.divides)

theorem coefficient_degree_le (h : Component E G P) (i : ℕ) :
    (P.coeff i).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt (h.equal_degrees.trans_lt hj), coeff_zero]

theorem horizontal_finite (h : Component E G P) (w : ℂ) :
    {z : ℂ | P.evalEval z w = 0}.Finite := by
  apply (finite_setOfPred_isRoot (h.swapped_fiber_nonzero w)).subset
  intro z hz
  change ((Bivariate.swap P).map (evalRingHom w)).eval z = 0
  rw [map_evalRingHom_eval, eval_swap]
  exact hz

/-- Associates differ here by a single scalar, even at exceptional fibers. -/
theorem proportional (h : Component E G P) :
    ∃ c : ℂ, c ≠ 0 ∧ reflect P = P * C (C c) := by
  obtain ⟨u, hu⟩ := h.associated
  obtain ⟨r, hr, hr'⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, hc, hc'⟩ := Polynomial.isUnit_iff.mp hr
  exact ⟨c, hc.ne_zero, by rw [hc', hr', hu]⟩

/-- The coefficient-square symmetry has a single unimodular multiplier. -/
theorem coefficient_symmetry (h : Component E G P) :
    ∃ c : ℂ, c * conj c = 1 ∧ ∀ i j : ℕ,
      conj ((P.coeff i).coeff j) = (P.coeff j).coeff i * c := by
  obtain ⟨c, _, he⟩ := h.proportional
  have hs (i j : ℕ) : conj ((P.coeff i).coeff j) = (P.coeff j).coeff i * c := by
    rw [← coeff_reflect P j i, he, coeff_mul_C, coeff_mul_C]
  refine ⟨c, ?_, hs⟩
  have hv : (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h.irreducible.ne_zero)
  apply mul_left_cancel₀ hv
  rw [← mul_assoc, ← hs P.leadingCoeff.natDegree P.natDegree, ← map_mul,
    ← hs P.natDegree P.leadingCoeff.natDegree, starRingEnd_self_apply, mul_one]

/-- The selected component divides every relation on any infinite subtrace. -/
theorem divides_relation (h : Component E G P) {Q : Poly}
    (hs : (traceZeros (traceZeros E P) Q).Infinite) : P ∣ Q := by
  apply dvd_of_infinite_common h.irreducible h.positive
  refine hs.mono ?_
  intro z hz
  exact ⟨conj z, hz.1.2, hz.2⟩

theorem minimal (h : Component E G P) {Q : Poly} (hq : Q ≠ 0)
    (hs : (traceZeros (traceZeros E P) Q).Infinite) :
    P.natDegree ≤ Q.natDegree := natDegree_le_of_dvd (h.divides_relation hs) hq

end Component

/-- Minimize the w-degree over all polynomial relations on any infinite
subset of the original trace. The minimizer can still be taken to be an
irreducible factor of G satisfying exact reflected symmetry. -/
theorem exists_minimal_component {G : Poly} {E : Set ℂ}
    (hG : G ≠ 0) (hE : (traceZeros E G).Infinite) :
    ∃ P : Poly, Component E G P ∧
      ∀ Q : Poly, Q ≠ 0 → (traceZeros (traceZeros E G) Q).Infinite →
        P.natDegree ≤ Q.natDegree := by
  classical
  let R : ℕ → Prop := fun n => ∃ Q : Poly, Q ≠ 0 ∧
    (traceZeros (traceZeros E G) Q).Infinite ∧ Q.natDegree = n
  have hex : ∃ n, R n := by
    refine ⟨G.natDegree, G, hG, ?_, rfl⟩
    refine hE.mono ?_
    intro z hz
    exact ⟨hz, hz.2⟩
  obtain ⟨Q, hQ, hi, hn⟩ := Nat.find_spec hex
  obtain ⟨P, hp⟩ := exists_component hQ hi
  have hd : P ∣ G := by
    apply hp.divides_relation
    refine hp.infinite.mono ?_
    intro z hz
    exact ⟨hz, hz.1.2⟩
  have hs : (traceZeros E P).Infinite := by
    refine hp.infinite.mono ?_
    intro z hz
    exact ⟨hz.1.1, hz.2⟩
  refine ⟨P, ⟨hp.irreducible, hd, hs, hp.positive, hp.equal_degrees,
    hp.associated, hp.symmetric⟩, ?_⟩
  intro T ht hti
  exact (hp.outer_degree_le hQ).trans
    (hn.le.trans (Nat.find_min' hex (show R T.natDegree from ⟨T, ht, hti, rfl⟩)))

/-! ## Algebra of the two limiting cases

The hypotheses below only describe the limiting polynomial and the weights
of its surviving terms. No choice of roots along the family is involved. -/

/-- A polynomial with at most one distinct root over the complex numbers
is a scalar times a power of its linear factor, with full multiplicity. -/
theorem eq_pow_of_unique_root {H : Polynomial ℂ} {b : ℂ}
    (hu : ∀ x : ℂ, H.eval x = 0 → x = b) :
    H = C H.leadingCoeff * (X - C b) ^ H.natDegree := by
  have hs : H.Splits := IsAlgClosed.splits H
  have hr : H.roots = Multiset.replicate H.natDegree b :=
    Multiset.eq_replicate.mpr ⟨hs.natDegree_eq_card_roots.symm,
      fun x hx => hu x (isRoot_of_mem_roots hx)⟩
  have h := hs.eq_prod_roots
  rw [hr, Multiset.map_replicate, Multiset.prod_replicate] at h
  exact h

/-- Any nonzero term below the leading term rules out b = 0. -/
theorem root_ne_zero_of_lower_term {H : Polynomial ℂ} {b : ℂ} {i : ℕ}
    (hu : ∀ x : ℂ, H.eval x = 0 → x = b)
    (hi : i < H.natDegree) (hn : H.coeff i ≠ 0) : b ≠ 0 := by
  intro he
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff i) (eq_pow_of_unique_root hu)
  apply hn
  simpa only [he, map_zero, sub_zero, coeff_C_mul_X_pow, ite_eq_right hi.ne] using hh

/-- The full binomial profile, valid also when i exceeds the degree. -/
theorem coeff_of_unique_root {H : Polynomial ℂ} {b : ℂ}
    (hu : ∀ x : ℂ, H.eval x = 0 → x = b) (i : ℕ) :
    H.coeff i = H.leadingCoeff * ((-b) ^ (H.natDegree - i) * (H.natDegree.choose i : ℂ)) := by
  have he : H = C H.leadingCoeff * (X + C (-b)) ^ H.natDegree := by
    rw [map_neg, ← sub_eq_add_neg]
    exact eq_pow_of_unique_root hu
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff i) he
  simpa only [coeff_C_mul, coeff_X_add_C_pow] using hh

/-- A nonzero sole root gives every coefficient through the degree.
Characteristic zero enters in the nonvanishing binomial coefficient. -/
theorem surviving_coeff {H : Polynomial ℂ} {b : ℂ} {i : ℕ}
    (hd : 0 < H.natDegree) (hu : ∀ x : ℂ, H.eval x = 0 → x = b) (hb : b ≠ 0)
    (hi : i ≤ H.natDegree) : H.coeff i ≠ 0 := by
  have hn : H ≠ 0 := by
    intro h
    simp [h] at hd
  rw [coeff_of_unique_root hu]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hb))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'))

theorem surviving_coeffs {H : Polynomial ℂ} {b : ℂ}
    (hd : 0 < H.natDegree) (hu : ∀ x : ℂ, H.eval x = 0 → x = b) (hb : b ≠ 0) :
    H.coeff 0 ≠ 0 ∧ H.coeff (H.natDegree - 1) ≠ 0 :=
  ⟨surviving_coeff hd hu hb (Nat.zero_le _), surviving_coeff hd hu hb (Nat.sub_le _ _)⟩

/-- Arithmetic behind the slope argument. The two equalities say that the
terms of outer degrees 0 and d-1 tie the leading term at weight N*e+r*d.
Here n and l are their respective coefficient degrees. -/
theorem weight_rigidity {N r d e n l : ℕ} (hN : 0 < N) (hr : 0 < r) (hd : 0 < d)
    (hn : n ≤ d) (hc : N * n + r * 0 = N * e + r * d)
    (hl : N * l + r * (d - 1) = N * e + r * d) :
    e = 0 ∧ r = N ∧ n = d ∧ l = 1 := by
  have hstep : N * l = N * e + r := by
    have he : r * d = r * (d - 1) + r := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    omega
  have hel : e + 1 ≤ l := by
    by_contra h
    have hle := Nat.mul_le_mul_left N (show l ≤ e by omega)
    omega
  have hNr : N ≤ r := by
    have hle := Nat.mul_le_mul_left N hel
    rw [Nat.mul_succ] at hle
    omega
  have hnd := Nat.mul_le_mul_left N hn
  have hyd := Nat.mul_le_mul_right d hNr
  simp only [mul_zero, add_zero] at hc
  have he := (Nat.mul_eq_zero.mp (show N * e = 0 by omega)).resolve_left hN.ne'
  have heq : r = N := mul_right_cancel₀ hd.ne' (show r * d = N * d by omega)
  have hnd' : n = d := mul_left_cancel₀ hN.ne' (show N * n = N * d by omega)
  refine ⟨he, heq, hnd', mul_left_cancel₀ hN.ne' ?_⟩
  rw [mul_one, hstep, he, mul_zero, zero_add, heq]

namespace Component
variable {E : Set ℂ} {G P : Poly}

/-- Conjugating the highest z-coefficient in w gives a scalar multiple
of the leading coefficient in w, regarded as a polynomial in z. -/
theorem leading_z_identity (h : Component E G P) :
    ∃ c : ℂ, c ≠ 0 ∧
      ((Bivariate.swap P).coeff P.natDegree).map (starRingEnd ℂ) =
        P.leadingCoeff * C c := by
  obtain ⟨c, hc, hs⟩ := h.coefficient_symmetry
  have hn : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  refine ⟨c, hn, ?_⟩
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  rw [coeff_map, coeff_swap, coeff_mul_C]
  simpa only [coeff_natDegree] using hs i P.natDegree

theorem leading_z_degree (h : Component E G P) :
    ((Bivariate.swap P).coeff P.natDegree).natDegree = P.leadingCoeff.natDegree := by
  obtain ⟨c, hc, he⟩ := h.leading_z_identity
  have hh := congrArg Polynomial.natDegree he
  rw [natDegree_map, natDegree_mul_C hc] at hh
  exact hh

theorem leading_z_root_iff (h : Component E G P) (z : ℂ) :
    P.leadingCoeff.eval z = 0 ↔
      ((Bivariate.swap P).coeff P.natDegree).eval (conj z) = 0 := by
  obtain ⟨c, hc, he⟩ := h.leading_z_identity
  have hv := congrArg (eval z) he
  have hs := eval_map_apply (p := (Bivariate.swap P).coeff P.natDegree)
    (starRingEnd ℂ) (conj z)
  rw [starRingEnd_self_apply] at hs
  rw [hs, eval_mul, eval_C] at hv
  rw [← mul_eq_zero_iff_right hc, ← hv]
  simp

/-- Bounded case. The original leading coefficient vanishes only at the
reflected limit root, with its full outer degree as multiplicity. -/
theorem bounded_denom (h : Component E G P) {b : ℂ}
    (hd : P.leadingCoeff.natDegree = P.natDegree)
    (hu : ∀ x : ℂ, ((Bivariate.swap P).coeff P.natDegree).eval x = 0 → x = b) :
    P.leadingCoeff = C P.leadingCoeff.leadingCoeff * (X - C (conj b)) ^ P.natDegree := by
  have hp : ∀ z : ℂ, P.leadingCoeff.eval z = 0 → z = conj b := by
    intro z hz
    have he := hu (conj z) ((h.leading_z_root_iff z).mp hz)
    rw [← he, starRingEnd_self_apply]
  simpa only [hd] using eq_pow_of_unique_root hp

/-- Reflection interchanges the extreme monomials z^e w^d and z^d w^e. -/
theorem reflected_corner_degree (h : Component E G P) :
    (P.coeff P.leadingCoeff.natDegree).natDegree = P.natDegree := by
  refine (h.coefficient_degree_le _).antisymm (le_natDegree_of_ne_zero ?_)
  obtain ⟨c, _, hs⟩ := h.coefficient_symmetry
  have he := hs P.natDegree P.leadingCoeff.natDegree
  intro hz
  rw [coeff_natDegree, coeff_natDegree, hz, zero_mul] at he
  exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h.irreducible.ne_zero)
    (by simpa using he)

/-- Unbounded case, recorded with the two extremal coefficient degrees.
Any positive integer denominator N works for the slope r/N. -/
theorem critical_slope_degrees (h : Component E G P)
    {H : Polynomial ℂ} {b : ℂ} {N r : ℕ}
    (hd : H.natDegree = P.natDegree) (hu : ∀ x : ℂ, H.eval x = 0 → x = b)
    (hb : b ≠ 0) (hN : 0 < N) (hr : 0 < r)
    (hw : ∀ i : ℕ, H.coeff i ≠ 0 →
      N * (P.coeff i).natDegree + r * i = N * P.leadingCoeff.natDegree + r * P.natDegree) :
    P.leadingCoeff.natDegree = 0 ∧ r = N ∧ (P.coeff 0).natDegree = P.natDegree ∧
    (P.coeff (P.natDegree - 1)).natDegree = 1 := by
  have hc := surviving_coeffs (hd.symm ▸ h.positive) hu hb
  rw [hd] at hc
  exact weight_rigidity hN hr h.positive (h.coefficient_degree_le 0)
    (hw 0 hc.1) (hw (P.natDegree - 1) hc.2)

theorem critical_slope (h : Component E G P)
    {H : Polynomial ℂ} {b : ℂ} {N r : ℕ}
    (hd : H.natDegree = P.natDegree) (hu : ∀ x : ℂ, H.eval x = 0 → x = b)
    (hb : b ≠ 0) (hN : 0 < N) (hr : 0 < r)
    (hw : ∀ i : ℕ, H.coeff i ≠ 0 →
      N * (P.coeff i).natDegree + r * i = N * P.leadingCoeff.natDegree + r * P.natDegree) :
    P.leadingCoeff.natDegree = 0 ∧ r = N ∧ (P.coeff 0).natDegree = P.natDegree := by
  obtain ⟨he, hs, hn, _⟩ := h.critical_slope_degrees hd hu hb hN hr hw
  exact ⟨he, hs, hn⟩

/-- Every coefficient row is nonzero and has its exact complementary
degree. No inequality for absent terms of the limit is required. -/
theorem critical_profile (h : Component E G P)
    {H : Polynomial ℂ} {b : ℂ} {N r : ℕ}
    (hd : H.natDegree = P.natDegree) (hu : ∀ x : ℂ, H.eval x = 0 → x = b)
    (hb : b ≠ 0) (hN : 0 < N) (hr : 0 < r)
    (hw : ∀ i : ℕ, H.coeff i ≠ 0 →
      N * (P.coeff i).natDegree + r * i = N * P.leadingCoeff.natDegree + r * P.natDegree)
    (i : ℕ) (hi : i ≤ P.natDegree) :
    (P.coeff i).natDegree + i = P.natDegree ∧ P.coeff i ≠ 0 := by
  obtain ⟨he, hs, _⟩ := h.critical_slope hd hu hb hN hr hw
  have hn := surviving_coeff (hd.symm ▸ h.positive) hu hb (hi.trans_eq hd.symm)
  have ht := hw i hn
  rw [he, mul_zero, zero_add, hs, ← Nat.mul_add] at ht
  have ht' := mul_left_cancel₀ hN.ne' ht
  refine ⟨ht', ?_⟩
  intro hz
  rw [hz, natDegree_zero, zero_add] at ht'
  rw [ht', coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr h.irreducible.ne_zero hz

end Component

end LDReflect
