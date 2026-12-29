import Mathlib

/-!
The valuation argument uses both isolated-zero hypotheses. If v = (X, τD)
had a coordinate of value larger than one, the full system would first show
that τv reduces to zero. Dividing v by a coordinate of maximal value then
produces a nonzero reduction on which the leading quadrics vanish.

The involution on the fraction field gives the decomposition into its
invariant and anti-invariant parts. The recovery hypothesis on the leading
quadrics is used for the boundary calculation modulo τ.
-/

namespace LB7
open Polynomial
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [Field B] [Algebra A B]

-- The displayed finite sums are precisely monic equations over the subalgebra.
lemma monic_sum (W : Subalgebra k A) (z : B) :
    (∃ (d : ℕ) (c : Fin d → A), (∀ i, c i ∈ W) ∧
      z ^ d + (∑ i : Fin d, algebraMap A B (c i) * z ^ i.val) = 0) ↔
    IsIntegral W z := by
  constructor
  · rintro ⟨d, c, hc, he⟩
    let q : Fin d → W := fun i => ⟨c i, hc i⟩
    refine ⟨X ^ d + ∑ i : Fin d, C (q i) * X ^ i.val,
      monic_X_pow_add (degree_sum_fin_lt q), ?_⟩
    rw [← aeval_def]
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    exact he
  · rintro ⟨f, hf, he⟩
    refine ⟨f.natDegree, fun i => f.coeff i.val, fun i => (f.coeff i.val).property, ?_⟩
    change aeval z f = 0 at he
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_smul, add_comm,
      ← Fin.sum_univ_eq_sum_range] at he
    simp only [Algebra.smul_def, Subalgebra.algebraMap_def] at he
    exact he

lemma integral_by_valuations [IsIntegrallyClosed A] [IsFractionRing A B]
    (W : Subalgebra k A)
    (h : ∀ V : ValuationSubring B, (∀ p ∈ W, algebraMap A B p ∈ V) →
      ∀ p : A, algebraMap A B p ∈ V) (z : B) :
    (∃ (d : ℕ) (c : Fin d → A), (∀ i, c i ∈ W) ∧
      z ^ d + (∑ i : Fin d, algebraMap A B (c i) * z ^ i.val) = 0) ↔
    ∃ p : A, z = algebraMap A B p := by
  rw [monic_sum]
  constructor
  · intro hz
    obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff B).mp
      (inferInstance : IsIntegrallyClosed A) (hz.tower_top (A := A))
    exact ⟨p, hp.symm⟩
  · rintro ⟨p, rfl⟩
    rw [← mem_integralClosure_iff]
    by_contra hn
    obtain ⟨V, hV, hnot⟩ :=
      Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
        (R := (integralClosure W B).toSubring) hn
    exact hnot (h V (fun q hq => hV
      ((integralClosure W B).algebraMap_mem (⟨q, hq⟩ : W))) p)

end LB7

namespace LB7
open MvPolynomial
variable {k K I J Γ : Type} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]

lemma polynomial_bound (ν : Valuation K Γ) (ι : k →+* K) (hι : ∀ x, ν (ι x) ≤ 1)
    (u : I → K) (hu : ∀ i, ν (u i) ≤ 1) (p : MvPolynomial I k) :
    ν (eval₂Hom ι u p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [eval₂Hom_C]; exact hι x
  | add p q hp hq =>
    rw [map_add]
    exact (ν.map_add _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, eval₂Hom_X', ν.map_mul]
    exact (mul_le_of_le_one_left zero_le hp).trans (hu i)

-- A family vanishing only at the origin still detects reduction to the origin
-- over arbitrary valuation rings. A power of each coordinate lies in its ideal.
lemma radical_bound [IsAlgClosed k] [Finite I] (ν : Valuation K Γ)
    (ι : k →+* K) (hι : ∀ x, ν (ι x) ≤ 1)
    (f : J → MvPolynomial I k)
    (horigin : ∀ x : I → k, (∀ j, aeval x (f j) = 0) → x = 0)
    (u : I → K) (hu : ∀ i, ν (u i) ≤ 1)
    (hf : ∀ j, ν (eval₂Hom ι u (f j)) < 1) (i : I) : ν (u i) < 1 := by
  let L := Ideal.span (Set.range f)
  have hx : (X i : MvPolynomial I k) ∈ L.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    apply mem_vanishingIdeal_iff.mpr
    intro x h
    rw [aeval_X, horigin x (fun j =>
      mem_zeroLocus_iff.mp h _ (Ideal.subset_span (Set.mem_range_self j)))]
    rfl
  have hsmall (p : MvPolynomial I k) (hp : p ∈ L) : ν (eval₂Hom ι u p) < 1 := by
    refine Submodule.span_induction (s := Set.range f)
      (p := fun q _ => ν (eval₂Hom ι u q) < 1) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      exact hf j
    · rw [map_zero, map_zero]
      exact zero_lt_one
    · intro p q _ _ h₁ h₂
      rw [map_add]
      exact (ν.map_add _ _).trans_lt (max_lt h₁ h₂)
    · intro p q _ hq
      rw [smul_eq_mul, map_mul, ν.map_mul]
      exact (mul_le_of_le_one_left zero_le
        (polynomial_bound ν ι hι u hu p)).trans_lt hq
  obtain ⟨d, hd⟩ := hx
  have h := hsmall _ hd
  rw [map_pow, eval₂Hom_X', ν.map_pow] at h
  exact lt_of_not_ge fun hn => h.not_ge (one_le_pow₀ hn)

end LB7

namespace LB7
open MvPolynomial
variable {k K A B I N M J Γ : Type}
  [Field k] [Field K] [CommRing A] [CommRing B] [LinearOrderedCommGroupWithZero Γ]

def quad [Fintype I] (ι : k →+* A) (c : I → I → k) (u : I → A) : A :=
  ∑ i, ∑ j, ι (c i j) * u i * u j

lemma quad_map [Fintype I] (ι : k →+* A) (c : I → I → k) (u : I → A) (f : A →+* B) :
    f (quad ι c u) = quad (f.comp ι) c (fun i => f (u i)) := by
  simp only [quad, map_sum, map_mul, RingHom.comp_apply]

lemma quad_scale [Fintype I] (ι : k →+* A) (c : I → I → k) (u : I → A) (t : A) :
    quad ι c (fun i => t * u i) = t^2 * quad ι c u := by
  simp only [quad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quad_bound [Fintype I] (ν : Valuation K Γ)
    (ι : k →+* K) (hι : ∀ x, ν (ι x) ≤ 1)
    (u : I → K) (hu : ∀ i, ν (u i) ≤ 1) (c : I → I → k) :
    ν (quad ι c u) ≤ 1 := by
  refine ν.map_sum_le (fun i _ => ν.map_sum_le fun j _ => ?_)
  rw [ν.map_mul, ν.map_mul]
  exact (mul_le_of_le_one_right zero_le (hu j)).trans
    ((mul_le_of_le_one_right zero_le (hu i)).trans (hι _))

variable [Fintype N] [Fintype M] [IsAlgClosed k]

lemma quadratic_bound (ν : Valuation K Γ)
    (ι : k →+* K) (hι : ∀ x, ν (ι x) ≤ 1)
    (P : M → N ⊕ M → N ⊕ M → k) (R : J → N ⊕ M → N ⊕ M → k)
    (horigin : ∀ x : N ⊕ M → k,
      (∀ i, x (.inr i) + quad (RingHom.id k) (P i) x = 0) →
      (∀ j, quad (RingHom.id k) (R j) x = 0) → x = 0)
    (u : N ⊕ M → K) (hu : ∀ i, ν (u i) ≤ 1)
    (hp : ∀ i, ν (u (.inr i) + quad ι (P i) u) < 1)
    (hr : ∀ j, ν (quad ι (R j) u) < 1) (i : N ⊕ M) :
    ν (u i) < 1 := by
  let f : M ⊕ J → MvPolynomial (N ⊕ M) k := Sum.elim
    (fun i => X (.inr i) + quad C (P i) X) (fun j => quad C (R j) X)
  refine radical_bound ν ι hι f ?_ u hu ?_ i
  · intro x hx
    refine horigin x (fun i => ?_) (fun j => ?_)
    · simpa [f, quad, map_sum] using hx (.inl i)
    · simpa [f, quad, map_sum] using hx (.inr j)
  · rintro (i | j)
    · simpa [f, quad, map_sum] using hp i
    · simpa [f, quad, map_sum] using hr j

lemma leading_bound (ν : Valuation K Γ)
    (ι : k →+* K) (hι : ∀ x, ν (ι x) ≤ 1)
    (R : J → N ⊕ M → N ⊕ M → k)
    (horigin : ∀ x : N → k,
      (∀ j, quad (RingHom.id k) (R j) (Sum.elim x (fun _ => 0)) = 0) → x = 0)
    (u : N ⊕ M → K) (hu : ∀ i, ν (u i) ≤ 1)
    (hp : ∀ i, ν (u (.inr i)) < 1)
    (hr : ∀ j, ν (quad ι (R j) u) < 1) (i : N ⊕ M) :
    ν (u i) < 1 := by
  refine quadratic_bound ν ι hι (fun _ _ _ => 0) R ?_ u hu ?_ hr i
  · intro x hx hy
    have hzero : ∀ i, x (.inr i) = 0 := by simpa [quad] using hx
    have he : x = Sum.elim (fun i => x (.inl i)) (fun _ => 0) := by
      funext i
      rcases i with i | i
      · rfl
      · exact hzero i
    have hleft := horigin (fun i => x (.inl i)) (fun j => by rw [← he]; exact hy j)
    rw [he, hleft]
    funext j
    cases j <;> rfl
  · simpa [quad] using hp

end LB7

namespace LB7
variable {k K N M J Γ : Type} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]

lemma small_square_mul (ν : Valuation K Γ) {s x : K} (hs : ν s < 1) (hx : ν x ≤ 1) :
    ν (s^2 * x) < 1 := by
  rw [ν.map_mul, ν.map_pow]
  exact (mul_le_of_le_one_right zero_le hx).trans_lt (pow_lt_one₀ zero_le hs two_ne_zero)

variable [Fintype N] [Fintype M] [IsAlgClosed k]

-- Let v = (X,τD). For a valuation ring containing the chart generators,
-- assume that a coordinate of v has value above one. First apply the
-- full vanishing condition to τv. Then rescale v by a largest coordinate
-- and apply the vanishing condition on the leading quadrics.
lemma chart_bound (ν : Valuation K Γ)
    (ι : k →+* K) (hι : ∀ x, ν (ι x) ≤ 1)
    (P : M → N ⊕ M → N ⊕ M → k) (R : J → N ⊕ M → N ⊕ M → k)
    (hF : ∀ x : N ⊕ M → k,
      (∀ i, x (.inr i) + quad (RingHom.id k) (P i) x = 0) →
      (∀ j, quad (RingHom.id k) (R j) x = 0) → x = 0)
    (hQ : ∀ x : N → k,
      (∀ j, quad (RingHom.id k) (R j) (Sum.elim x (fun _ => 0)) = 0) → x = 0)
    (τ : K) (D : M → K) (v : N ⊕ M → K)
    (hv : ∀ j, v (.inr j) = τ * D j)
    (hτv : ∀ i, ν (τ * v i) ≤ 1)
    (hP : ∀ j, ν (D j + quad ι (P j) v) ≤ 1)
    (hR : ∀ j, ν (quad ι (R j) v) ≤ 1) :
    (∀ i, ν (v i) ≤ 1) ∧ ∀ j, ν (D j) ≤ 1 := by
  have hb : ∀ i, ν (v i) ≤ 1 := by
    intro i
    by_contra! hi
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
      (fun a => ν (v a)) ⟨i, Finset.mem_univ i⟩
    have ht : 1 < ν (v j) := hi.trans_le (hj i (Finset.mem_univ i))
    have hτ : ν τ < 1 := by
      by_contra! hn
      have hval := hτv j
      rw [ν.map_mul] at hval
      exact ht.not_ge ((le_mul_of_one_le_left zero_le hn).trans hval)
    have hτv' : ν (τ * v j) < 1 := by
      refine quadratic_bound ν ι hι P R hF (fun l => τ * v l) hτv ?_ ?_ j
      · intro r
        rw [quad_scale, hv r, ← mul_assoc, ← sq, ← mul_add]
        exact small_square_mul ν hτ (hP r)
      · intro r
        rw [quad_scale]
        exact small_square_mul ν hτ (hR r)
    let s := (v j)⁻¹
    have hpos := zero_lt_one.trans ht
    have hn : v j ≠ 0 := by
      intro h
      rw [h, ν.map_zero] at hpos
      exact (lt_irrefl _) hpos
    have hs : ν s < 1 := by
      rw [show s = (v j)⁻¹ from rfl, ν.map_inv]
      exact (inv_lt_one₀ hpos).mpr ht
    have hsv (l : N ⊕ M) : ν (s * v l) ≤ 1 := by
      rw [ν.map_mul, show s = (v j)⁻¹ from rfl, ν.map_inv]
      exact (inv_mul_le_one₀ hpos).mpr (hj l (Finset.mem_univ _))
    have hD (r : M) : ν (s^2 * D r) ≤ 1 := by
      have hq := quad_bound ν ι hι (fun l => s * v l) hsv (P r)
      rw [quad_scale] at hq
      have hp := small_square_mul ν hs (hP r)
      rw [show s^2 * D r = s^2 * (D r + quad ι (P r) v) - s^2 * quad ι (P r) v by ring]
      exact (ν.map_sub _ _).trans (max_le hp.le hq)
    have hlead : ν (s * v j) < 1 := by
      refine leading_bound ν ι hι R hQ (fun l => s * v l) hsv ?_ ?_ j
      · intro r
        rw [hv r, show s * (τ * D r) = τ * v j * (s^2 * D r) by
          unfold s
          field_simp, ν.map_mul]
        exact (mul_le_of_le_one_right zero_le (hD r)).trans_lt hτv'
      · intro r
        rw [quad_scale]
        exact small_square_mul ν hs (hR r)
    rw [show s * v j = 1 from inv_mul_cancel₀ hn, ν.map_one] at hlead
    exact (lt_irrefl _) hlead
  refine ⟨hb, fun j => ?_⟩
  have hq := quad_bound ν ι hι v hb (P j)
  rw [show D j = D j + quad ι (P j) v - quad ι (P j) v by ring]
  exact (ν.map_sub _ _).trans (max_le (hP j) hq)

end LB7

namespace LB7

theorem integral_criterion : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (n m r : ℕ),
      let N := Fin (n + 1)
      let M := Fin m
      let I := N ⊕ M
      let A := MvPolynomial (Option I) k
      let B := FractionRing A
      let τ : A := MvPolynomial.X none
      let X := fun i : N => (MvPolynomial.X (some (Sum.inl i)) : A)
      let D := fun j : M => (MvPolynomial.X (some (Sum.inr j)) : A)
      let ι := algebraMap A B
      let H := fun (c : I → I → k) (v : I → k) =>
        ∑ i, ∑ j, c i j * v i * v j
      let G := fun (c : I → I → k) (v : I → A) =>
        ∑ i, ∑ j, algebraMap k A (c i j) * v i * v j
      ∀ (P : M → I → I → k) (R : Fin r → I → I → k),
        (∀ v : I → k, (∀ i : M, v (Sum.inr i) + H (P i) v = 0) →
          (∀ j : Fin r, H (R j) v = 0) → v = 0) →
        (∀ x : N → k, (∀ j : Fin r, H (R j) (Sum.elim x (fun _ => 0)) = 0) →
          x = 0) →
        let v := Sum.elim X (fun j : M => τ * D j)
        let W := Algebra.adjoin k
          ({τ ^ 2} ∪ Set.range (fun i : N => τ * X i) ∪
            Set.range (fun j : M => τ ^ 2 * D j) ∪
            Set.range (fun j : M => D j + G (P j) v) ∪
            Set.range (fun j : Fin r => G (R j) v))
        let integral := fun z : B =>
          ∃ (d : ℕ) (c : Fin d → A), (∀ i, c i ∈ W) ∧
            z ^ d + (∑ i : Fin d, ι (c i) * z ^ i.val) = 0
        (∀ z : B, integral z ↔ ∃ p : A, z = ι p)) := by
  classical
  intro k _ _ _ n m r N M I A B τ X D ι H G P R hF hQ v W integral
  apply integral_by_valuations W
  intro V hV
  let ν := V.valuation
  let η := ι.comp (algebraMap k A)
  have hmem (p : A) (hp : p ∈ W) : ν (ι p) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (hV p hp)
  have hη (x : k) : ν (η x) ≤ 1 := hmem _ (W.algebraMap_mem x)
  have hτ : ν (ι τ) ≤ 1 := by
    have hsq : ν (ι (τ ^ 2)) ≤ 1 :=
      hmem _ (Algebra.subset_adjoin (.inl (.inl (.inl (.inl rfl)))))
    rw [map_pow, ν.map_pow] at hsq
    exact le_of_not_gt fun h => hsq.not_gt (one_lt_pow₀ h two_ne_zero)
  have hv (j : M) : ι (v (.inr j)) = ι τ * ι (D j) := map_mul ι _ _
  have hτv (i : I) : ν (ι τ * ι (v i)) ≤ 1 := by
    cases i with
    | inl i =>
      rw [← map_mul]
      exact hmem _ (Algebra.subset_adjoin (.inl (.inl (.inl (.inr ⟨i, rfl⟩)))))
    | inr j =>
      rw [hv, ← mul_assoc, ← sq, ← map_pow, ← map_mul]
      exact hmem _ (Algebra.subset_adjoin (.inl (.inl (.inr ⟨j, rfl⟩))))
  have hP (j : M) : ν (ι (D j) + quad η (P j) (fun i => ι (v i))) ≤ 1 := by
    rw [show quad η (P j) (fun i => ι (v i)) = ι (G (P j) v) from
      (quad_map (algebraMap k A) _ _ ι).symm, ← map_add]
    exact hmem _ (Algebra.subset_adjoin (.inl (.inr ⟨j, rfl⟩)))
  have hR (j : Fin r) : ν (quad η (R j) (fun i => ι (v i))) ≤ 1 := by
    rw [show quad η (R j) (fun i => ι (v i)) = ι (G (R j) v) from
      (quad_map (algebraMap k A) _ _ ι).symm]
    exact hmem _ (Algebra.subset_adjoin (.inr ⟨j, rfl⟩))
  obtain ⟨hX, hD⟩ := chart_bound ν η hη P R hF hQ (ι τ)
    (fun j => ι (D j)) (fun i => ι (v i)) hv hτv hP hR
  have hvar (i : Option I) : ν (ι (MvPolynomial.X i)) ≤ 1 := by
    rcases i with _ | (i | j)
    · exact hτ
    · exact hX (.inl i)
    · exact hD j
  intro p
  apply (V.valuation_le_one_iff _).mp
  change ν (ι p) ≤ 1
  induction p using MvPolynomial.induction_on with
  | C x => exact hη x
  | add p q hp hq =>
    rw [map_add]
    exact (ν.map_add _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, ν.map_mul]
    exact (mul_le_of_le_one_left zero_le hp).trans (hvar i)

end LB7

namespace LB7
theorem fixedField {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (B : Type) [Field B] [Algebra A B] [IsFractionRing A B]
    (W : Subalgebra k A) (τ : A) (σ : A →ₐ[k] A)
    (h2 : (2 : A) ≠ 0) (ht : τ ≠ 0) (hts : σ τ = -τ)
    (hinv : ∀ p, σ (σ p) = p) (hfix : ∀ p ∈ W, σ p = p)
    (hrep : ∀ p, σ p = p → ∃ a b : A, a ∈ W ∧ b ∈ W ∧ b ≠ 0 ∧ b * p = a) :
    let ι := algebraMap A B
    let base := fun z : B => ∃ a b : A, a ∈ W ∧ b ∈ W ∧ b ≠ 0 ∧ z * ι b = ι a
    ¬ base (ι τ) ∧
    (∀ z : B, ∃ a b : B, base a ∧ base b ∧ z = a + ι τ * b ∧
      ∀ a' b' : B, base a' → base b' → z = a' + ι τ * b' → a' = a ∧ b' = b) ∧
    (∀ p, base (ι p) ↔ σ p = p) := by
  intro ι base
  have hi : Function.Injective ι := IsFractionRing.injective A B
  have hn {a : A} (ha : a ≠ 0) : ι a ≠ 0 :=
    fun h => ha (hi (h.trans (map_zero ι).symm))
  have hσ : Function.Injective σ := Function.LeftInverse.injective hinv
  let η := ι.comp σ.toRingHom
  have hη : Function.Injective η := hi.comp hσ
  let χ : B →+* B := IsFractionRing.lift hη
  have hχ (x : A) : χ (ι x) = ι (σ x) := IsFractionRing.lift_algebraMap hη x
  have hχ₂ (z : B) : χ (χ z) = z := by
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective A z
    change χ (χ (ι x / ι y)) = ι x / ι y
    rw [map_div₀, hχ, hχ, map_div₀, hχ, hχ, hinv, hinv]
  have hbase (z : B) : base z ↔ χ z = z := by
    constructor
    · rintro ⟨a, b, ha, hb, hbn, he⟩
      have h := congrArg χ he
      rw [map_mul, hχ, hχ, hfix a ha, hfix b hb] at h
      exact mul_right_cancel₀ (hn hbn) (h.trans he.symm)
    · intro hz
      obtain ⟨x, y, hy, he⟩ := IsFractionRing.div_surjective A z
      have hyn : y ≠ 0 := nonZeroDivisors.ne_zero hy
      have hsy : σ y ≠ 0 := fun h => hyn (hσ (h.trans (map_zero σ).symm))
      let p := x * σ y
      let q := y * σ y
      have hqn : q ≠ 0 := mul_ne_zero hyn hsy
      have hq : σ q = q := by rw [show q = y * σ y by rfl, map_mul, hinv, mul_comm]
      have hclear : z * ι q = ι p := by
        change ι x / ι y = z at he
        unfold p q
        rw [← he, map_mul, ← mul_assoc, div_mul_cancel₀ _ (hn hyn), map_mul]
      have hp : σ p = p := by
        have h := congrArg χ hclear
        rw [map_mul, hz, hχ, hχ, hq, hclear] at h
        exact hi h.symm
      obtain ⟨a, b, ha, hb, hbn, ha'⟩ := hrep p hp
      obtain ⟨c, d, hc, hd, hdn, hc'⟩ := hrep q hq
      have hcn : c ≠ 0 := hc' ▸ mul_ne_zero hdn hqn
      refine ⟨a*d, b*c, W.mul_mem ha hd, W.mul_mem hb hc, mul_ne_zero hbn hcn, ?_⟩
      rw [← hc', ← ha', map_mul ι b (d*q), map_mul ι d q, map_mul ι (b*p) d, map_mul ι b p]
      calc
        _ = z * ι q * (ι b * ι d) := by ring
        _ = _ := by rw [hclear]; ring
  have hpoly (p : A) : base (ι p) ↔ σ p = p := by
    rw [hbase, hχ, hi.eq_iff]
  refine ⟨?_, ?_, hpoly⟩
  · intro h
    have he := (hpoly τ).mp h
    rw [hts] at he
    apply mul_ne_zero h2 ht
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact he
  intro z
  have h2' : (2 : B) ≠ 0 := by simpa only [map_ofNat] using hn h2
  have ht' := hn ht
  have hneg : χ (ι τ) = -ι τ := by rw [hχ, hts, map_neg]
  let a := (z + χ z) / 2
  let b := (z - χ z) / (2 * ι τ)
  refine ⟨a, b, (hbase _).mpr ?_, (hbase _).mpr ?_, ?_, ?_⟩
  · unfold a
    rw [map_div₀, map_add, map_ofNat, hχ₂, add_comm]
  · unfold b
    rw [map_div₀, map_sub, map_mul, map_ofNat, hχ₂, hneg, mul_neg, ← neg_sub, neg_div_neg_eq]
  · unfold a b
    field_simp
    ring
  · intro a' b' ha' hb' h
    have hc := congrArg χ h
    rw [map_add, map_mul, (hbase _).mp ha', (hbase _).mp hb', hneg] at hc
    constructor
    · unfold a
      rw [eq_div_iff h2', hc, h]
      ring
    · unfold b
      rw [eq_div_iff (mul_ne_zero h2' ht'), hc, h]
      ring

end LB7

namespace LB7

section Approximation

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (W : Subalgebra k A) (d : A) (P : A → Prop) (u : P 1)
    (m : ∀ ⦃x y : A⦄, P x → P y → P (x * y))

/-- Fractions from W with prescribed denominators, computed modulo d. -/
def approx (u : P 1) (m : ∀ ⦃x y : A⦄, P x → P y → P (x * y)) :
    Subalgebra k A :=
  { add_mem' := by
      rintro x y ⟨a,b,ha,hb,hb',hx⟩ ⟨c,e,hc,he,he',hy⟩
      refine ⟨a*e+b*c,b*e,W.add_mem (W.mul_mem ha he) (W.mul_mem hb hc),
        W.mul_mem hb he,m hb' he',?_⟩
      rw [show b * e * (x + y) - (a*e+b*c) = (b*x-a) * e + b * (e*y-c) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
    carrier := {z | ∃ a b : A, a ∈ W ∧ b ∈ W ∧ P b ∧ d ∣ b * z - a}
    mul_mem' := by
      rintro x y ⟨a,b,ha,hb,hb',hx⟩ ⟨c,e,hc,he,he',hy⟩
      refine ⟨a*c,b*e,W.mul_mem ha hc,W.mul_mem hb he,m hb' he',?_⟩
      rw [show b * e * (x * y) - a * c = (b*x-a) * (e*y) + a * (e*y-c) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
    algebraMap_mem' a := ⟨_,1,W.algebraMap_mem a,W.one_mem,u,by simp⟩
    zero_mem' := ⟨0,1,W.zero_mem,W.one_mem,u,by simp⟩
    one_mem' := ⟨1,1,W.one_mem,W.one_mem,u,by simp⟩ }

lemma approx_mem (x : A) :
    x ∈ approx W d P u m ↔ ∃ a b : A, a ∈ W ∧ b ∈ W ∧ P b ∧ d ∣ b * x - a := Iff.rfl

lemma subsetApprox : W ≤ approx W d P u m := by
  intro x hx
  exact ⟨x,1,hx,W.one_mem,u,by simp⟩

lemma approx_of_dvd {x : A} (h : d ∣ x) : x ∈ approx W d P u m :=
  ⟨0,1,W.zero_mem,W.one_mem,u,by simpa using h⟩

lemma approx_cancel {t : A} (ht : Prime t)
    (u : ¬ t ∣ 1) (m : ∀ ⦃x y : A⦄, (¬ t ∣ x) → (¬ t ∣ y) → ¬ t ∣ x*y)
    {x y : A} (hx : x ∈ approx W t (fun a => ¬ t ∣ a) u m)
    (hxy : x*y ∈ approx W t (fun a => ¬ t ∣ a) u m) (hn : ¬ t ∣ x) :
    y ∈ approx W t (fun a => ¬ t ∣ a) u m := by
  obtain ⟨a,b,ha,hb,nb,hd⟩ := hx
  obtain ⟨c,e,hc,he,ne,hf⟩ := hxy
  have na : ¬ t ∣ a := by
    intro h
    apply (ht.dvd_or_dvd (show t ∣ b*x by simpa using dvd_add hd h)).elim nb hn
  refine ⟨b*c,a*e,W.mul_mem hb hc,W.mul_mem ha he,m na ne,?_⟩
  rw [show a*e*y-b*c = b*(e*(x*y)-c) - (b*x-a)*(e*y) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_left hd _)

end Approximation

open MvPolynomial

lemma invariant_mem {k I : Type} [Field k] [CharP k 3]
    (U : Subalgebra k (MvPolynomial I k)) (σ : MvPolynomial I k →ₐ[k] MvPolynomial I k)
    (O : Set I)
    (odd : ∀ i ∈ O, σ (X i) = -X i)
    (even : ∀ i ∉ O, σ (X i) = X i ∧ X i ∈ U)
    (pairs : ∀ i ∈ O, ∀ j ∈ O, X i * X j ∈ U)
    (p : MvPolynomial I k) (hp : σ p = p) : p ∈ U := by
  classical
  have all (f : MvPolynomial I k) :
      f + σ f ∈ U ∧ ∀ i ∈ O, X i * (f - σ f) ∈ U := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      change algebraMap k _ a + σ (algebraMap k _ a) ∈ U ∧ _
      rw [σ.commutes]
      refine ⟨U.add_mem (U.algebraMap_mem _) (U.algebraMap_mem _),fun i _ => ?_⟩
      change X i * (algebraMap k _ a - σ (algebraMap k _ a)) ∈ U
      rw [σ.commutes,sub_self,mul_zero]
      exact U.zero_mem
    | add f g hf hg =>
      rw [map_add, add_add_add_comm]
      refine ⟨U.add_mem hf.1 hg.1,fun i hi => ?_⟩
      rw [add_sub_add_comm, mul_add]
      exact U.add_mem (hf.2 i hi) (hg.2 i hi)
    | mul_X f j hf =>
      rw [map_mul]
      by_cases hj : j ∈ O
      · rw [odd j hj,mul_neg, ← sub_eq_add_neg, ← sub_mul]
        refine ⟨by rw [mul_comm]; exact hf.2 j hj,fun i hi => ?_⟩
        rw [sub_neg_eq_add, ← add_mul, mul_comm (f + σ f), ← mul_assoc]
        exact U.mul_mem (pairs i hi j hj) hf.1
      · obtain ⟨h,h'⟩ := even j hj
        rw [h,← add_mul,← sub_mul]
        refine ⟨U.mul_mem hf.1 h',fun i hi => ?_⟩
        rw [← mul_assoc]
        exact U.mul_mem (hf.2 i hi) h'
  have hn : (2 : k) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff k 3 2).mp (by decide : ¬3 ∣ (2 : ℕ)))
  have hs : (2 : k) • p ∈ U := by
    rw [two_smul]
    simpa only [hp] using (all p).1
  exact (U.toSubmodule.smul_mem_iff hn).mp hs


set_option maxHeartbeats 2400000 in


theorem rest : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (n m r : ℕ),
      let N := Fin (n + 1)
      let M := Fin m
      let I := N ⊕ M
      let A := MvPolynomial (Option I) k
      let B := FractionRing A
      let τ : A := MvPolynomial.X none
      let X := fun i : N => (MvPolynomial.X (some (Sum.inl i)) : A)
      let D := fun j : M => (MvPolynomial.X (some (Sum.inr j)) : A)
      let ι := algebraMap A B
      let H := fun (c : I → I → k) (v : I → k) =>
        ∑ i, ∑ j, c i j * v i * v j
      let G := fun (c : I → I → k) (v : I → A) =>
        ∑ i, ∑ j, algebraMap k A (c i j) * v i * v j
      ∀ (P : M → I → I → k) (R : Fin r → I → I → k),
        (∀ v : I → k, (∀ i : M, v (Sum.inr i) + H (P i) v = 0) →
          (∀ j : Fin r, H (R j) v = 0) → v = 0) →
        (∀ x : N → k, (∀ j : Fin r, H (R j) (Sum.elim x (fun _ => 0)) = 0) →
          x = 0) →
        let q := fun j : Fin r => G (R j) (Sum.elim X (fun _ => 0))
        let T := Algebra.adjoin k (Set.range q)
        (∀ i j : N, ∃ a b : A, a ∈ T ∧ b ∈ T ∧ b ≠ 0 ∧ b * (X i * X j) = a) →
        let v := Sum.elim X (fun j : M => τ * D j)
        let W := Algebra.adjoin k
          ({τ ^ 2} ∪ Set.range (fun i : N => τ * X i) ∪
            Set.range (fun j : M => τ ^ 2 * D j) ∪
            Set.range (fun j : M => D j + G (P j) v) ∪
            Set.range (fun j : Fin r => G (R j) v))
        let σ : A →ₐ[k] A := MvPolynomial.aeval
          (fun i : Option I => Option.elim i (-τ) (Sum.elim (fun j => -X j) D))
        let base := fun z : B =>
          ∃ a b : A, a ∈ W ∧ b ∈ W ∧ b ≠ 0 ∧ z * ι b = ι a
        let integral := fun z : B =>
          ∃ (d : ℕ) (c : Fin d → A), (∀ i, c i ∈ W) ∧
            z ^ d + (∑ i : Fin d, ι (c i) * z ^ i.val) = 0
        (∀ z : B, integral z ↔ ∃ p : A, z = ι p) →
        (∀ p : A, σ (σ p) = p) ∧ σ τ = -τ ∧
        (∀ i : N, σ (X i) = -X i) ∧ (∀ j : M, σ (D j) = D j) ∧
        (∀ p ∈ W, σ p = p) ∧ ¬ base (ι τ) ∧
        (∀ z : B, ∃ a b : B, base a ∧ base b ∧ z = a + ι τ * b ∧
          ∀ a' b' : B, base a' → base b' → z = a' + ι τ * b' → a' = a ∧ b' = b) ∧
        (∀ z : B, integral z ↔ ∃ p : A, z = ι p) ∧
        (∀ z : B, base z ∧ integral z ↔ ∃ p : A, σ p = p ∧ z = ι p) ∧
        Prime τ ∧ ¬ τ ∣ (X 0) ^ 2 ∧ σ (τ * X 0) = τ * X 0 ∧
        (τ * X 0) ^ 2 = τ ^ 2 * (X 0) ^ 2 ∧
        (∀ p : A, σ p = p →
          (τ ∣ p ↔ ∃ e : A, σ e = e ∧ p ^ 2 = τ ^ 2 * e) ∧
          (τ ∣ p → ∃ e : A, σ e = e ∧ p * (X 0) ^ 2 = τ * X 0 * e) ∧
          (∃ a b : A, a ∈ W ∧ b ∈ W ∧ ¬ τ ∣ b ∧ τ ∣ (b * p - a)))) := by
  classical
  intro k _ _ _ n m r N M I A B τ X D ι H G P R _ _ q T hq v W σ base integral hint
  have ht : Prime τ := MvPolynomial.prime_X
  have htσ : σ τ = -τ := MvPolynomial.aeval_X _ _
  have hx (i : N) : σ (X i) = -X i := MvPolynomial.aeval_X _ _
  have hd (j : M) : σ (D j) = D j := MvPolynomial.aeval_X _ _
  have hinv : ∀ p, σ (σ p) = p := by
    have h : σ.comp σ = AlgHom.id k A := by
      apply MvPolynomial.algHom_ext
      rintro (_ | (i | j))
      · change σ (σ τ) = τ
        rw [htσ, map_neg, htσ, neg_neg]
      · change σ (σ (X i)) = X i
        rw [hx, map_neg, hx, neg_neg]
      · change σ (σ (D j)) = D j
        rw [hd, hd]
    exact fun p => DFunLike.congr_fun h p
  have hv (i : I) : σ (v i) = -v i := by
    rcases i with i | j
    · exact hx i
    · change σ (τ * D j) = -(τ * D j)
      rw [map_mul, htσ, hd, neg_mul]
  have hg (c : I → I → k) : σ (G c v) = G c v := by
    simp only [G, map_sum, map_mul, AlgHom.commutes, hv, mul_neg, neg_mul, neg_neg]
  have hfix : ∀ p ∈ W, σ p = p := by
    change W ≤ AlgHom.equalizer σ (AlgHom.id k A)
    apply Algebra.adjoin_le
    rintro p ((((h|⟨i,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)
    · obtain rfl : p = τ ^ 2 := h
      change σ (τ ^ 2) = τ ^ 2
      rw [map_pow,htσ,neg_sq]
    · change σ (τ * X i) = τ * X i
      rw [map_mul,htσ,hx,neg_mul_neg]
    · change σ (τ ^ 2 * D j) = τ ^ 2 * D j
      rw [map_mul,map_pow,htσ,neg_sq,hd]
    · change σ (D j + G (P j) v) = D j + G (P j) v
      rw [map_add,hd,hg]
    · exact hg _
  have wt : τ ^ 2 ∈ W := Algebra.subset_adjoin (.inl (.inl (.inl (.inl rfl))))
  have wx (i : N) : τ * X i ∈ W :=
    Algebra.subset_adjoin (.inl (.inl (.inl (.inr ⟨i,rfl⟩))))
  have wd (j : M) : τ ^ 2 * D j ∈ W :=
    Algebra.subset_adjoin (.inl (.inl (.inr ⟨j,rfl⟩)))
  have wp (j : M) : D j + G (P j) v ∈ W :=
    Algebra.subset_adjoin (.inl (.inr ⟨j,rfl⟩))
  have wr (j : Fin r) : G (R j) v ∈ W :=
    Algebra.subset_adjoin (.inr ⟨j,rfl⟩)
  have sub (U : Subalgebra k A) (hw : W ≤ U)
      (hD : ∀ j : M, D j ∈ U) (hX : ∀ i j : N, X i * X j ∈ U) :
      ∀ p, σ p = p → p ∈ U := by
    let O : Set (Option I) := {i | Option.elim i True (Sum.elim (fun _ => True) (fun _ => False))}
    apply invariant_mem U σ O
    · rintro (_ | (i | j)) h
      · exact htσ
      · exact hx i
      · exact False.elim h
    · rintro (_ | (i | j)) h
      · exact (h trivial).elim
      · exact (h trivial).elim
      · exact ⟨hd j,hD j⟩
    · rintro (_ | (i | j)) h (_ | (l | u)) g
      · exact hw (by simpa only [sq] using wt)
      · exact hw (wx l)
      · exact False.elim g
      · rw [mul_comm]
        exact hw (wx i)
      · exact hX i l
      · exact False.elim g
      all_goals exact False.elim h
  have hu : (1 : A) ≠ 0 := one_ne_zero
  have hm : ∀ ⦃x y : A⦄, x ≠ 0 → y ≠ 0 → x*y ≠ 0 := fun _ _ => mul_ne_zero
  let U := approx W 0 (fun a => a ≠ 0) hu hm
  have huD (j : M) : D j ∈ U :=
    ⟨_,_,wd j,wt,pow_ne_zero _ ht.ne_zero,by simp⟩
  have huX (i j : N) : X i * X j ∈ U := by
    refine ⟨_,_,W.mul_mem (wx i) (wx j),wt,pow_ne_zero _ ht.ne_zero,?_⟩
    rw [zero_dvd_iff,sub_eq_zero]
    ring
  have hrep (p : A) (hp : σ p = p) :
      ∃ a b : A, a ∈ W ∧ b ∈ W ∧ b ≠ 0 ∧ b * p = a := by
    obtain ⟨a,b,ha,hb,hb',he⟩ := sub U (subsetApprox _ _ _ _ _) huD huX p hp
    exact ⟨a,b,ha,hb,hb',sub_eq_zero.mp (zero_dvd_iff.mp he)⟩
  have h2 : (2 : A) ≠ 0 := by
    have hn : (2 : k) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff k 3 2).mp (by decide : ¬3 ∣ (2 : ℕ)))
    simpa only [map_ofNat] using ((map_ne_zero (algebraMap k A)).mpr hn)
  obtain ⟨hbase,hsplit,heq⟩ := fixedField B W τ σ h2 ht.ne_zero htσ hinv hfix hrep
  let π : A →ₐ[k] A := MvPolynomial.aeval
    (fun i : Option I => Option.elim i 0 (fun s => MvPolynomial.X (some s)))
  have pτ : π τ = 0 := MvPolynomial.aeval_X _ _
  have px (i : N) : π (X i) = X i := MvPolynomial.aeval_X _ _
  have psub (p : A) : τ ∣ p - π p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change τ ∣ algebraMap k A a - π (algebraMap k A a)
      rw [π.commutes,sub_self]
      exact dvd_zero _
    | add a b ha hb =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add ha hb
    | mul_X a i ha =>
      rw [map_mul]
      cases i with
      | none =>
        change τ ∣ a * τ - π a * π τ
        rw [pτ,mul_zero,sub_zero]
        exact dvd_mul_left _ _
      | some i =>
        rw [show π (MvPolynomial.X (some i)) = MvPolynomial.X (some i)
          from MvPolynomial.aeval_X _ _, ← sub_mul]
        exact dvd_mul_of_dvd_left ha _
  let v₀ := Sum.elim X (fun _ : M => (0 : A))
  have pv (i : I) : π (v i) = v₀ i := by
    cases i with
    | inl i => exact px i
    | inr j =>
      change π (τ * D j) = 0
      rw [map_mul,pτ,zero_mul]
  have pg (c : I → I → k) : π (G c v) = G c v₀ := by
    simp only [G,map_sum,map_mul,AlgHom.commutes,pv]
  have pq (j : Fin r) : π (q j) = q j := by
    have h (i : I) : π (v₀ i) = v₀ i := by
      rcases i with i|j
      · exact px i
      · exact map_zero π
    change π (G (R j) v₀) = G (R j) v₀
    simp only [G,map_sum,map_mul,AlgHom.commutes,h]
  have pt : ∀ b ∈ T, π b = b := by
    change T ≤ AlgHom.equalizer π (AlgHom.id k A)
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact pq i
  have hm' : ∀ ⦃x y : A⦄, (¬ τ ∣ x) → (¬ τ ∣ y) → ¬ τ ∣ x*y :=
    fun _ _ a b t => (ht.dvd_or_dvd t).elim a b
  let V := approx W τ (fun a => ¬ τ ∣ a) ht.not_dvd_one hm'
  have vw : W ≤ V := subsetApprox _ _ _ _ _
  have vv {p : A} (hp : τ ∣ p) : p ∈ V := approx_of_dvd _ _ _ _ _ hp
  have vt : T ≤ V := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    have h := V.sub_mem (vw (wr i)) (vv (psub (G (R i) v)))
    rw [sub_sub_cancel,pg] at h
    exact h
  have vx (i j : N) : X i * X j ∈ V := by
    obtain ⟨a,b,ha,hb,hn,he⟩ := hq i j
    apply approx_cancel W ht ht.not_dvd_one hm' (vt hb) (by rw [he]; exact vt ha)
    rintro ⟨c,hc⟩
    apply hn
    calc
      b = π b := (pt b hb).symm
      _ = 0 := by rw [hc,map_mul,pτ,zero_mul]
  have vD (j : M) : D j ∈ V := by
    have vg : G (P j) v ∈ V := by
      apply V.sum_mem
      intro a _
      apply V.sum_mem
      intro b _
      rw [mul_assoc]
      apply V.mul_mem (V.algebraMap_mem _)
      rcases a with a|a
      · rcases b with b|b
        · exact vx a b
        · exact vv (dvd_mul_of_dvd_right (dvd_mul_right τ (D b)) _)
      · exact vv (dvd_mul_of_dvd_left (dvd_mul_right τ (D a)) _)
    simpa only [add_sub_cancel_right] using V.sub_mem (vw (wp j)) vg
  have hn : ¬ τ ∣ (X 0)^2 := by
    intro h
    have r := MvPolynomial.X_dvd_X.mp (ht.dvd_of_dvd_pow h)
    cases r
  refine ⟨hinv,htσ,hx,hd,hfix,hbase,hsplit,hint,?_,ht,hn,hfix _ (wx 0),
    mul_pow τ (X 0) 2,?_⟩
  · intro z
    rw [hint]
    constructor
    · rintro ⟨hb,p,rfl⟩
      exact ⟨p,(heq p).mp hb,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(heq p).mpr hp,p,rfl⟩
  · intro p hp
    have hall : τ ∣ p → ∃ s, p = τ * s ∧ σ s = -s := by
      rintro ⟨s,rfl⟩
      refine ⟨s,rfl,mul_left_cancel₀ ht.ne_zero ?_⟩
      rw [map_mul,htσ,neg_mul] at hp
      rw [mul_neg,← hp,neg_neg]
    refine ⟨⟨?_,?_⟩,?_,sub V vw vD vx p hp⟩
    · intro hh
      obtain ⟨s,rfl,hs⟩ := hall hh
      exact ⟨s^2,by rw [map_pow,hs,neg_sq],mul_pow _ _ _⟩
    · rintro ⟨e,_,he⟩
      apply ht.dvd_of_dvd_pow (n := 2)
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    · intro hh
      obtain ⟨s,rfl,hs⟩ := hall hh
      exact ⟨s * X 0,by rw [map_mul,hs,hx,neg_mul_neg],by ring⟩

end LB7

theorem Conjectures.LanglandsBridges.E7OutsideQuadraticNormalizationAndBoundary : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (n m r : ℕ),
      let N := Fin (n + 1)
      let M := Fin m
      let I := N ⊕ M
      let A := MvPolynomial (Option I) k
      let B := FractionRing A
      let τ : A := MvPolynomial.X none
      let X := fun i : N => (MvPolynomial.X (some (Sum.inl i)) : A)
      let D := fun j : M => (MvPolynomial.X (some (Sum.inr j)) : A)
      let ι := algebraMap A B
      let H := fun (c : I → I → k) (v : I → k) =>
        ∑ i, ∑ j, c i j * v i * v j
      let G := fun (c : I → I → k) (v : I → A) =>
        ∑ i, ∑ j, algebraMap k A (c i j) * v i * v j
      ∀ (P : M → I → I → k) (R : Fin r → I → I → k),
        (∀ v : I → k, (∀ i : M, v (Sum.inr i) + H (P i) v = 0) →
          (∀ j : Fin r, H (R j) v = 0) → v = 0) →
        (∀ x : N → k, (∀ j : Fin r, H (R j) (Sum.elim x (fun _ => 0)) = 0) →
          x = 0) →
        let q := fun j : Fin r => G (R j) (Sum.elim X (fun _ => 0))
        let T := Algebra.adjoin k (Set.range q)
        (∀ i j : N, ∃ a b : A, a ∈ T ∧ b ∈ T ∧ b ≠ 0 ∧ b * (X i * X j) = a) →
        let v := Sum.elim X (fun j : M => τ * D j)
        let W := Algebra.adjoin k
          ({τ ^ 2} ∪ Set.range (fun i : N => τ * X i) ∪
            Set.range (fun j : M => τ ^ 2 * D j) ∪
            Set.range (fun j : M => D j + G (P j) v) ∪
            Set.range (fun j : Fin r => G (R j) v))
        let σ : A →ₐ[k] A := MvPolynomial.aeval
          (fun i : Option I => Option.elim i (-τ) (Sum.elim (fun j => -X j) D))
        let base := fun z : B =>
          ∃ a b : A, a ∈ W ∧ b ∈ W ∧ b ≠ 0 ∧ z * ι b = ι a
        let integral := fun z : B =>
          ∃ (d : ℕ) (c : Fin d → A), (∀ i, c i ∈ W) ∧
            z ^ d + (∑ i : Fin d, ι (c i) * z ^ i.val) = 0
        (∀ p : A, σ (σ p) = p) ∧ σ τ = -τ ∧
        (∀ i : N, σ (X i) = -X i) ∧ (∀ j : M, σ (D j) = D j) ∧
        (∀ p ∈ W, σ p = p) ∧ ¬ base (ι τ) ∧
        (∀ z : B, ∃ a b : B, base a ∧ base b ∧ z = a + ι τ * b ∧
          ∀ a' b' : B, base a' → base b' → z = a' + ι τ * b' → a' = a ∧ b' = b) ∧
        (∀ z : B, integral z ↔ ∃ p : A, z = ι p) ∧
        (∀ z : B, base z ∧ integral z ↔ ∃ p : A, σ p = p ∧ z = ι p) ∧
        Prime τ ∧ ¬ τ ∣ (X 0) ^ 2 ∧ σ (τ * X 0) = τ * X 0 ∧
        (τ * X 0) ^ 2 = τ ^ 2 * (X 0) ^ 2 ∧
        (∀ p : A, σ p = p →
          (τ ∣ p ↔ ∃ e : A, σ e = e ∧ p ^ 2 = τ ^ 2 * e) ∧
          (τ ∣ p → ∃ e : A, σ e = e ∧ p * (X 0) ^ 2 = τ * X 0 * e) ∧
          (∃ a b : A, a ∈ W ∧ b ∈ W ∧ ¬ τ ∣ b ∧ τ ∣ (b * p - a)))) := by
  classical
  intro k _ _ _ n m r N M I A B τ X D ι H G P R hF hQ q T hrec
  exact LB7.rest k n m r P R hF hQ hrec (LB7.integral_criterion k n m r P R hF hQ)
