import Mathlib

section
namespace Cone52

variable {k F : Type} [Field k] [CharP k 2] [Field F] [Algebra k F]

private def q (c : F) (y : F × F) := y.2 ^ 2 + c * y.1 ^ 2
private def polar (c : F) (x y : F × F) : F × F := (x.1 * q c y, x.2 * q c y)

private theorem anisotropic (c : F) (hc : ∀ z : F, z^2 ≠ c) {y : F × F} (hy : y ≠ 0)
    [CharP F 2] : q c y ≠ 0 := by
  intro h
  have he : y.2 ^ 2 = c * y.1 ^ 2 := CharTwo.add_eq_zero.mp h
  by_cases h1 : y.1 = 0
  · have h2 : y.2 = 0 := by simpa [h1] using he
    exact hy (Prod.ext h1 h2)
  apply hc (y.2 / y.1)
  rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ h1)]

private theorem polar_zero (c : F) {x y : F × F} (hy : q c y ≠ 0)
    (h : polar c x y = 0) : x = 0 := by
  apply Prod.ext
  · exact (mul_eq_zero.mp (show x.1 * q c y = 0 from congrArg Prod.fst h)).resolve_right hy
  · exact (mul_eq_zero.mp (show x.2 * q c y = 0 from congrArg Prod.snd h)).resolve_right hy

private theorem cube_lift (k : Type) [Field k] [IsAlgClosed k] [Algebra k F]
    (z : F) (hz : z^3 = 1) : ∃ b : k, b^3 = 1 ∧ algebraMap k F b = z := by
  have hi : IsIntegral k z := IsIntegral.of_pow (n := 3) (by decide)
    (by rw [hz]; exact isIntegral_one)
  have hm : (minpoly k z).leadingCoeff = 1 := minpoly.monic hi
  have hd : (minpoly k z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  have he := minpoly.aeval k z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, hm, Polynomial.C_1, one_mul,
    map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at he
  have he' : algebraMap k F (-(minpoly k z).coeff 0) = z := by rw [map_neg]; exact he.symm
  refine ⟨_, ?_, he'⟩
  apply (algebraMap k F).injective
  rw [map_pow, he', hz, map_one]

omit [CharP k 2] in
private theorem polar_expand [CharP F 2] (c : F) (X Y : F × F) (z : k) :
    polar c (X + z • Y) (X + z • Y) =
      polar c X X + (z • polar c Y X + z^2 • polar c X Y) + z^3 • polar c Y Y := by
  apply Prod.ext <;>
    simp only [polar, q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;>
    simp only [Algebra.smul_def, map_pow, CharTwo.add_sq] <;> ring

private theorem separate {n d : ℕ}
    (a : Fin d → Fin n → Fin n → k)
    (coords : (Fin n → k) → Fin d → k)
    (hcoords : ∀ t l, coords t l = ∑ i, ∑ j, a l i j * t i * (t j)^2)
    (t x : Fin n → k)
    (hx : ∀ l, ∑ i, ∑ j, a l i j * x i * (t j)^2 = 0) (z : k) :
    coords (t + z • x) = coords t +
      z^2 • (fun l => ∑ i, ∑ j, a l i j * t i * (x j)^2) + z^3 • coords x := by
  funext l
  have hid (i j : Fin n) :
      a l i j * (t i + z * x i) * (t j + z * x j)^2 =
        a l i j * t i * (t j)^2 + z * (a l i j * x i * (t j)^2) +
          z^2 * (a l i j * t i * (x j)^2) + z^3 * (a l i j * x i * (x j)^2) := by
    rw [CharTwo.add_sq]
    ring
  simp only [hcoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hid, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, mul_zero, add_zero]

theorem geom (k F : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field F] [Algebra k F]
    (c : F) (n d : ℕ)
    (v : (Fin n → k) →ₗ[k] (F × F))
    (w : (Fin d → k) →ₗ[k] (F × F))
    (a : Fin d → Fin n → Fin n → k)
    (coords : (Fin n → k) → Fin d → k)
    (hcoords : ∀ t l, coords t l = ∑ i, ∑ j, a l i j * t i * (t j)^2)
    (hc : ∀ z : F, z^2 ≠ c) (hv : Function.Injective v) (_hw : Function.Injective w)
    (he : ∀ t, w (coords t) =
      ((v t).1 * ((v t).2 ^ 2 + c * (v t).1 ^ 2),
       (v t).2 * ((v t).2 ^ 2 + c * (v t).1 ^ 2))) :
    (∀ t, coords t = 0 → t = 0) ∧
    (∀ u t, coords u = coords t → ∃ z : k, z ^ 3 = 1 ∧ u = z • t) ∧
    (∀ t : Fin n → k, t ≠ 0 → ∀ x : Fin n → k,
      (∀ l, ∑ i, ∑ j, a l i j * x i * (t j)^2 = 0) → x = 0) := by
  classical
  have hchar : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
  have hp (t) : w (coords t) = polar c (v t) (v t) := he t
  have hv0 (t) (ht : t ≠ 0) : v t ≠ 0 := fun h => ht (hv (h.trans (map_zero v).symm))
  have hq (t) (ht : t ≠ 0) : q c (v t) ≠ 0 := anisotropic c hc (hv0 t ht)
  have hzero (t) (ht : coords t = 0) : t = 0 := by
    by_contra hne
    apply hv0 t hne
    exact polar_zero c (hq t hne) (by rw [← hp, ht, map_zero])
  refine ⟨hzero, ?_, ?_⟩
  · intro u t hut
    by_cases hu : u = 0
    · have ht : t = 0 := by
        apply hzero
        rw [← hut, hu]
        funext j
        simp [hcoords]
      exact ⟨1, one_pow _, by rw [one_smul, ht, hu]⟩
    have hpair : polar c (v u) (v u) = polar c (v t) (v t) := by rw [← hp, ← hp, hut]
    have h1 : (v u).1 * q c (v u) = (v t).1 * q c (v t) := congrArg Prod.fst hpair
    have h2 : (v u).2 * q c (v u) = (v t).2 * q c (v t) := congrArg Prod.snd hpair
    have h3 : q c (v u)^3 = q c (v t)^3 := by
      calc
        _ = ((v u).2 * q c (v u))^2 + c * ((v u).1 * q c (v u))^2 := by unfold q; ring
        _ = _ := by rw [h1,h2]; unfold q; ring
    obtain ⟨z,hz,hz'⟩ := cube_lift k (q c (v t) / q c (v u)) (by
      rw [div_pow, ← h3, div_self (pow_ne_zero _ (hq u hu))])
    refine ⟨z, hz, hv ?_⟩
    rw [map_smul]
    apply Prod.ext
    · change (v u).1 = z • (v t).1
      rw [Algebra.smul_def, hz', div_mul_eq_mul_div, eq_div_iff (hq u hu), h1, mul_comm]
    · change (v u).2 = z • (v t).2
      rw [Algebra.smul_def, hz', div_mul_eq_mul_div, eq_div_iff (hq u hu), h2, mul_comm]
  · intro t ht x hx
    let B : Fin d → k := fun l => ∑ i, ∑ j, a l i j * t i * (x j)^2
    let X := polar c (v x) (v t)
    let Y := polar c (v t) (v x)
    have hline (z : k) : z • X + z^2 • Y = z^2 • w B := by
      have h := hp (t + z • x)
      rw [separate a coords hcoords t x hx z, map_add, map_add, map_smul, map_smul,
        hp, hp, map_add, map_smul, polar_expand] at h
      exact (add_left_cancel (add_right_cancel h)).symm
    have hone : X + Y = w B := by simpa using hline 1
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have h := hline z
    rw [← hone, smul_add] at h
    have hX : X = 0 := by
      by_contra hne
      have heq : z = z^2 := smul_left_injective k hne (add_right_cancel h)
      exact hz.2 (mul_left_cancel₀ hz.1 (show z * z = z * 1 by rw [← sq, mul_one, ← heq]))
    exact hv ((polar_zero c (hq t ht) hX).trans (map_zero v).symm)

end Cone52
end

section
namespace Cone52
open MvPolynomial

private theorem peel {n a : ℕ} {d : Fin n →₀ ℕ} (h : d.degree = a + 1) :
    ∃ u i, d = u + Finsupp.single i 1 ∧ u.degree = a := by
  obtain ⟨i, hi⟩ : d.support.Nonempty := by
    by_contra he
    have hd : d = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)
    simp [hd] at h
  obtain ⟨u, hu⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i 1 ≤ d by simpa [Nat.one_le_iff_ne_zero] using hi)
  refine ⟨u, i, hu, ?_⟩
  simpa [hu] using h

private theorem cube_mem {k : Type} [Field k] {n : ℕ} (d : Fin n →₀ ℕ)
    (c : k) (hd : 3 ∣ d.degree) :
    monomial d c ∈ Algebra.adjoin k {p : MvPolynomial (Fin n) k |
      ∃ i j l : Fin n, p = X i * X j * X l} := by
  obtain ⟨m, hm⟩ := hd
  induction m generalizing d with
  | zero =>
    have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by simpa using hm)
    rw [he, ← C_apply, ← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  | succ m ih =>
    obtain ⟨u, i, rfl, hu⟩ := peel (d := d) (a := 3*m + 2) (by omega)
    obtain ⟨v, j, rfl, hv⟩ := peel (d := u) (a := 3*m + 1) hu
    obtain ⟨w, l, rfl, hw⟩ := peel (d := v) (a := 3*m) hv
    simp only [monomial_add_single, pow_one]
    rw [mul_assoc _ (X j) (X i), mul_assoc _ (X l) (X j * X i)]
    exact mul_mem (ih w hw) (Algebra.subset_adjoin ⟨l, j, i, (mul_assoc _ _ _).symm⟩)

theorem inv_iff {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] {n : ℕ}
    (p : MvPolynomial (Fin n) k) :
    (p ∈ Algebra.adjoin k {p : MvPolynomial (Fin n) k |
      ∃ i j l : Fin n, p = X i * X j * X l} ↔
    ∀ z : k, (z^3 = 1 → ∀ t : Fin n → k, eval (z • t) p = eval t p)) := by
  constructor
  · intro hp z hz t
    induction hp using Algebra.adjoin_induction with
    | mem q hq =>
      obtain ⟨i, j, l, rfl⟩ := hq
      simp only [map_mul, eval_X, Pi.smul_apply, smul_eq_mul]
      calc
        _ = z^3 * (t i * t j * t l) := by ring
        _ = _ := by rw [hz, one_mul]
    | algebraMap r => simp [MvPolynomial.algebraMap_eq]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  · intro hp
    let _ : NeZero ((3 : ℕ) : k) := ⟨by rw [ne_eq, CharP.cast_eq_zero_iff k 2]; decide⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
    have hq : (∑ d ∈ p.support, z ^ d.degree • monomial d (p.coeff d)) = p := by
      apply MvPolynomial.funext
      intro t
      rw [← hp z hz.pow_eq_one t]
      conv_rhs => rw [p.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [(isHomogeneous_monomial (d := d) (p.coeff d) rfl).eval_smul,
        smul_eq_C_mul, map_mul, eval_C]
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => cube_mem d _ ?_
    have hc := congrArg (fun q : MvPolynomial (Fin n) k => q.coeff d) hq
    rw [coeff_sum, Finset.sum_eq_single_of_mem d hd] at hc
    · apply hz.dvd_of_pow_eq_one
      apply mul_right_cancel₀ (mem_support_iff.mp hd)
      simpa [coeff_smul, coeff_monomial, smul_eq_mul] using hc
    · intro e _ he
      simp [coeff_monomial, he]

end Cone52
end

section
namespace Cone52

open MvPolynomial

private theorem all_high {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
    (Q : Fin d → MvPolynomial (Fin n) k)
    (hz : ∀ t : Fin n → k, (∀ l, eval t (Q l) = 0) → t = 0) :
    ∃ N : ℕ, ∀ D ≥ N, ∀ p : MvPolynomial (Fin n) k, p.IsHomogeneous D →
      p ∈ Ideal.span (Set.range Q) := by
  let J := Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) k))
  let I := Ideal.span (Set.range Q)
  have hj : J ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro t ht
    have ht0 : t = 0 := hz t fun l => (mem_zeroLocus_iff.mp ht) _
      (Ideal.subset_span (Set.mem_range_self l))
    rw [aeval_X, ht0]
    rfl
  have hfg : J.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hj hfg
  refine ⟨N, fun D hD p hp => hN (Ideal.pow_le_pow_right hD ?_)⟩
  apply (Ideal.mem_span_pow_iff_exists_isHomogeneous X p).mpr
  refine ⟨MvPolynomial.map C p, hp.map C, ?_⟩
  rw [eval_map]
  exact aeval_X_left_apply p

theorem finite_poly {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
    (a : Fin d → Fin n → Fin n → k) (Q : Fin d → MvPolynomial (Fin n) k)
    (hQ : ∀ l, Q l = ∑ i, ∑ j, C (a l i j) * X i * X j ^ 2)
    (hz : ∀ t : Fin n → k, (∀ l, eval t (Q l) = 0) → t = 0) :
    Module.Finite (Algebra.adjoin k (Set.range Q)) (MvPolynomial (Fin n) k) := by
  classical
  have hhom (l : Fin d) : (Q l).IsHomogeneous 3 := by
    rw [hQ]
    refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    exact (isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X_pow _ 2)
  obtain ⟨N,hN⟩ := all_high Q hz
  let S := Algebra.adjoin k (Set.range Q)
  let L := restrictTotalDegree (Fin n) k N
  let P := Submodule.span S (L : Set (MvPolynomial (Fin n) k))
  have hL : L.FG := Module.Finite.iff_fg.mp (by unfold L; infer_instance)
  have hP : P.FG := hL.span
  have hgen (D : ℕ) (p : MvPolynomial (Fin n) k) (hp : p.IsHomogeneous D) : p ∈ P := by
    induction D using Nat.strong_induction_on generalizing p with
    | ind D ih =>
      by_cases hD : D ≤ N
      · apply Submodule.subset_span
        exact (mem_restrictTotalDegree _ _ _).mpr (hp.totalDegree_le.trans hD)
      obtain ⟨f,hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hN D (by omega) p hp)
      rw [← homogeneousComponent_eq_self hp, ← hf, map_sum]
      refine P.sum_mem fun l _ => ?_
      rw [← sum_homogeneousComponent (f l), Finset.sum_mul, map_sum]
      refine P.sum_mem fun j _ => ?_
      rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous j (f l)).mul (hhom l))]
      split
      · rw [mul_comm]
        exact P.smul_mem (⟨Q l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ : S)
          (ih j (by omega) _ (homogeneousComponent_isHomogeneous j (f l)))
      · exact P.zero_mem
  have htop : P = ⊤ := by
    apply top_unique
    intro p _
    rw [← sum_homogeneousComponent p]
    exact P.sum_mem fun j _ => hgen j _ (homogeneousComponent_isHomogeneous j p)
  exact ⟨htop ▸ hP⟩

end Cone52
end

section
namespace Cone52
open MvPolynomial
variable {k : Type} [Field k] [CharP k 2] {n d : ℕ}

theorem tangent (a : Fin d → Fin n → Fin n → k) (Q : Fin d → (MvPolynomial (Fin n) k))
    (hQ : ∀ l, Q l = ∑ i, ∑ j, C (a l i j) * X i * X j ^ 2)
    (I : Ideal (MvPolynomial (Fin n) k)) (t : Fin n → k)
    (hq : ∀ l, Q l - C (eval t (Q l)) ∈ I)
    (hder : ∀ x : Fin n → k, (∀ l, ∑ i, ∑ j, a l i j * x i * (t j)^2 = 0) → x = 0)
    (i : Fin n) : X i - C (t i) ∈ I ⊔ (RingHom.ker (eval t)) ^ 2 := by
  classical
  let K : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (eval t)
  let J : Ideal (MvPolynomial (Fin n) k) := I ⊔ K ^ 2
  let D (j : Fin n) := (X j - C (t j) : (MvPolynomial (Fin n) k))
  have hD (j : Fin n) : D j ∈ K := by
    change eval t (D j) = 0
    simp [D]
  have hsq (j : Fin n) : (X j ^ 2 - C (t j)^2 : (MvPolynomial (Fin n) k)) ∈ J := by
    apply (le_sup_right : K ^ 2 ≤ J)
    rw [← show (D j)^2 = X j ^ 2 - C (t j)^2 by
      rw [show D j = X j - C (t j) from rfl, sub_sq, (CharTwo.two_eq_zero : (2 : (MvPolynomial (Fin n) k)) = 0)]
      simp [CharTwo.sub_eq_add]]
    exact Ideal.pow_mem_pow (hD j) _
  have hlin (l : Fin d) : ∑ i, ∑ j, (a l i j * (t j)^2) • D i ∈ J := by
    have h : Q l - C (eval t (Q l)) ∈ J := (le_sup_left : I ≤ J) (hq l)
    have he : (Q l - C (eval t (Q l))) - (∑ i, ∑ j, (a l i j * (t j)^2) • D i) ∈ J := by
      simp only [hQ, map_sum, map_mul, eval_C, eval_X, map_pow, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro b _
      apply Ideal.sum_mem
      intro j _
      convert J.mul_mem_left (C (a l b j) * X b) (hsq j) using 1
      simp only [D, Algebra.smul_def, algebraMap_eq, map_mul, map_pow]
      ring
    simpa only [sub_sub_cancel] using J.sub_mem h he
  change D i ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  let ρ := Ideal.Quotient.mkₐ k J
  have he := hder (fun i ↦ φ (ρ (D i))) (by
    intro l
    have e : ρ (∑ i, ∑ j, (a l i j * (t j)^2) • D i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hlin l)
    have e' := congrArg φ e
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at e'
    convert e' using 1
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro j _
    ring)
  exact congrFun he i

end Cone52
end

section
namespace Cone52

open MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

private theorem eval_ker_le (J : Ideal (MvPolynomial (Fin n) k)) (u : Fin n → k)
    (h : ∀ i, X i - C (u i) ∈ J) : RingHom.ker (eval u) ≤ J := by
  let f := Ideal.Quotient.mk J
  have he : f = (f.comp C).comp (eval u) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp only [RingHom.comp_apply, eval_X]
      rw [← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  intro q hq
  have hz : eval u q = 0 := hq
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f q = 0
  exact (DFunLike.congr_fun he q).trans (by simp [hz])

theorem fiber [IsAlgClosed k] (I : Ideal (MvPolynomial (Fin n) k)) (t : Fin n → k)
    (hpts : ∀ u : Fin n → k, (∀ p ∈ I, eval u p = 0) → ∃ z : k, z^3 = 1 ∧ u = z • t)
    (htan : ∀ z : k, z^3 = 1 → ∀ i, X i - C (z * t i) ∈ I ⊔ (RingHom.ker (eval (z • t))) ^ 2)
    (p : MvPolynomial (Fin n) k) (hp : ∀ z : k, z^3 = 1 → eval (z • t) p = 0) : p ∈ I := by
  by_contra hnot
  have hproper : I.colon {p} ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Fin n) k) ∈ I.colon {p} := h.symm ▸ Submodule.mem_top
    exact hnot (by simpa using Submodule.mem_colon_singleton.mp h1)
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨u, hu⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hJ
  have hvan : ∀ q ∈ I.colon {p}, eval u q = 0 := by
    intro q hq
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff u q).mp (hu ▸ hle hq)
  obtain ⟨z, hz, rfl⟩ := hpts u (fun q hq => hvan q (Ideal.le_colon hq))
  let m := RingHom.ker (eval (z • t))
  have hmt : m ≤ I ⊔ m^2 := eval_ker_le _ _ (htan z hz)
  rw [pow_two] at hmt
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := m) (N := I) (P := m) (N' := m) m.fg_of_isNoetherianRing le_rfl hmt
  have hp' : p ∈ m := hp z hz
  have hac : a ∈ I.colon {p} := Submodule.mem_colon_singleton.mpr
    (ha' (Submodule.smul_mem_pointwise_smul p a m hp'))
  have ha0 : eval (z • t) (a - 1) = 0 := ha
  rw [map_sub, map_one, hvan a hac, sub_eq_zero] at ha0
  exact zero_ne_one ha0

end Cone52
end

section
namespace Cone52

open scoped Pointwise

private theorem point_above {k R : Type} [Field k] [IsAlgClosed k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] (S : Subalgebra k R) [Module.Finite S R]
    (J : Ideal S) [J.IsMaximal] :
    ∃ t : R →ₐ[k] k, RingHom.ker (t.comp S.val).toRingHom = J := by
  obtain ⟨Q, hQ, hJ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R) J (by
    intro a ha
    have h : a = 0 := Subtype.ext (RingHom.mem_ker.mp ha)
    exact h.symm ▸ J.zero_mem)
  let := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ Q)
  let e : (R ⧸ Q) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ k Q), ?_⟩
  rw [← hJ]
  ext a
  change e (Ideal.Quotient.mk Q (a : R)) = 0 ↔ (a : R) ∈ Q
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem clear {k R : Type} [Field k] [IsAlgClosed k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R]
    (S U : Subalgebra k R) (hle : S ≤ U) (hft : S.FG) (hfin : Module.Finite S R)
    (q : R) (hq : q ∈ S)
    (π : R →ₗ[S] R) (hπ : ∀ p, π p ∈ U) (hi : ∀ p ∈ U, π p = p)
    (hf : ∀ t : R →ₐ[k] k, t q ≠ 0 → ∀ p ∈ U,
      p - algebraMap k R (t p) ∈ Ideal.map (algebraMap S R) (RingHom.ker (t.comp S.val).toRingHom)) :
    ∀ p ∈ U, ∃ m : ℕ, p * q ^ m ∈ S := by
  have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType S).mp hft
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  let D : Submodule S R := LinearMap.range (Algebra.linearMap S R)
  let P : Submodule S R := LinearMap.range π
  let I : Ideal S := D.colon (P : Set R)
  have hP : P.FG := by
    unfold P
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map π
  have hrad : (⟨q,hq⟩ : S) ∈ I.radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hIJ, hJ⟩
    by_contra hqJ
    obtain ⟨t, ht⟩ := point_above S J
    have htq : t q ≠ 0 := fun h => hqJ (ht ▸ (show (⟨q,hq⟩ : S) ∈
        RingHom.ker (t.comp S.val).toRingHom from h))
    have hs : P ≤ D ⊔ J • P := by
      intro p hp
      have hu : p ∈ U := by
        obtain ⟨x, rfl⟩ := hp
        exact hπ x
      let z := algebraMap k R (t p)
      have hz : z ∈ S := S.algebraMap_mem _
      have hm : p - z ∈ J • (⊤ : Submodule S R) := by
        rw [Ideal.smul_top_eq_map, ← ht]
        exact hf t htq p hu
      have hm' : π (p-z) ∈ (J • (⊤ : Submodule S R)).map π :=
        Submodule.mem_map_of_mem hm
      rw [Submodule.map_smul'', Submodule.map_top, map_sub, hi p hu, hi z (hle hz)] at hm'
      exact Submodule.mem_sup.mpr ⟨z, ⟨⟨z,hz⟩, rfl⟩, p-z, hm', add_sub_cancel _ _⟩
    obtain ⟨a, ha, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hP le_rfl hs
    have hI : a ∈ I := Submodule.mem_colon.mpr fun x hx =>
      hmul (Submodule.smul_mem_pointwise_smul x a P hx)
    exact Ideal.one_notMem J (by simpa using J.sub_mem (hIJ hI) ha)
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
  intro p hp
  have hmem : p ∈ P := ⟨p, hi p hp⟩
  obtain ⟨a, ha⟩ := Submodule.mem_colon.mp hm p hmem
  change (a : R) = q ^ m * p at ha
  exact ⟨m, by rw [mul_comm, ← ha]; exact a.property⟩

end Cone52
end

section
namespace Cone52
open MvPolynomial

theorem averaging {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] {n : ℕ}
    (S U : Subalgebra k (MvPolynomial (Fin n) k)) (hle : S ≤ U)
    (hinv : ∀ p, p ∈ U ↔ ∀ z : k, z^3 = 1 → ∀ t : Fin n → k,
      eval (z • t) p = eval t p) :
    ∃ π : MvPolynomial (Fin n) k →ₗ[S] MvPolynomial (Fin n) k,
      (∀ p, π p ∈ U) ∧ (∀ p ∈ U, π p = p) := by
  classical
  let R := MvPolynomial (Fin n) k
  have : NeZero ((3 : ℕ) : k) := ⟨by rw [Ne, CharP.cast_eq_zero_iff k 2]; decide⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
  let D : R →ₐ[k] R := aeval (fun i => C z * X i)
  have he (t : Fin n → k) (p : R) : eval t (D p) = eval (z • t) p := by
    have h : (aeval t).comp D = aeval (z • t) := by
      ext i
      simp [D]
    exact DFunLike.congr_fun h p
  have hs (x : S) : D (x : R) = (x : R) := by
    apply MvPolynomial.funext
    intro t
    rw [he]
    exact (hinv _).mp (hle x.property) z hz.pow_eq_one t
  let δ : R →ₗ[S] R :=
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro x p
        change D ((x : R) * p) = (x : R) * D p
        rw [map_mul, hs] }
  let π : R →ₗ[S] R := LinearMap.id + δ + δ.comp δ
  have hp (p : R) : π p = p + D p + D (D p) := rfl
  refine ⟨π, ?_, ?_⟩
  · intro p
    apply (hinv _).mpr
    have hfix (t : Fin n → k) : eval (z • t) (π p) = eval t (π p) := by
      have he3 : z • z • z • t = t := by
        rw [smul_smul, smul_smul, ← sq, ← pow_succ, hz.pow_eq_one, one_smul]
      simp only [hp, map_add, he, he3]
      ac_rfl
    intro u hu t
    obtain ⟨m, hm, rfl⟩ := hz.eq_pow_of_pow_eq_one hu
    clear hm hu
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, hfix, ih]
  · intro p h
    have hs' : D p = p := by
      apply MvPolynomial.funext
      intro t
      rw [he]
      exact (hinv _).mp h z hz.pow_eq_one t
    rw [hp, hs', hs', CharTwo.add_self_eq_zero, zero_add]

theorem gens {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (S U : Subalgebra k R) (hfin : Module.Finite S R) (π : R →ₗ[S] R)
    (hπ : ∀ p, π p ∈ U) (hi : ∀ p ∈ U, π p = p) :
    ∃ m : ℕ, ∃ b : Fin m → R, (∀ i, b i ∈ U) ∧
      ∀ p ∈ U, ∃ f : Fin m → ↥S, p = ∑ i, (f i : R) * b i := by
  obtain ⟨m, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfin.fg_top
  refine ⟨m, fun i ↦ π (b i), fun i ↦ hπ _, ?_⟩
  intro p hp
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (↥S)).mp
    (show p ∈ Submodule.span (↥S) (Set.range b) by rw [hb]; trivial)
  refine ⟨f, ?_⟩
  have he := congrArg π hf
  rw [map_sum, hi p hp] at he
  simp only [map_smul] at he
  exact he.symm

end Cone52
end

section
namespace Cone52
open MvPolynomial

theorem point_zero {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
    (Q : Fin d → MvPolynomial (Fin n) k)
    (hz : ∀ t : Fin n → k, (∀ l, eval t (Q l) = 0) → t = 0)
    (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (f g : MvPolynomial (Fin n) k →ₐ[k] L)
    (hf : ∀ j, f (Q j) = 0) (hg : ∀ j, g (Q j) = 0) : f = g := by
  let I := Ideal.span (Set.range Q)
  have h (i : Fin n) : X i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    apply mem_vanishingIdeal_iff.mpr
    intro t ht
    rw [aeval_X, hz t (fun l => (mem_zeroLocus_iff.mp ht) _ (Ideal.subset_span (Set.mem_range_self l)))]
    rfl
  have hX (φ : MvPolynomial (Fin n) k →ₐ[k] L) (he : ∀ j, φ (Q j) = 0) (i : Fin n) :
      φ (X i) = 0 := by
    have hle : I ≤ RingHom.ker φ.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact he j
    obtain ⟨m, hm⟩ := h i
    have hh : φ (X i ^ m) = 0 := hle hm
    rw [map_pow] at hh
    exact eq_zero_of_pow_eq_zero hh
  ext i
  rw [hX f hf, hX g hg]

end Cone52
end

section
namespace Cone52

private theorem ring_extend {A R L : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Module.Finite A R] [Field L] [IsAlgClosed L]
    (hi : Function.Injective (algebraMap A R)) (f : A →+* L) :
    ∃ g : R →+* L, ∀ x, g (algebraMap A R x) = f x := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨P,_,hP,hunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker f) (⊥ : Ideal R) (by
      change Ideal.comap (algebraMap A R) ⊥ ≤ RingHom.ker f
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hi]
      exact bot_le)
  let q := P.comap (algebraMap A R)
  have hq : q = RingHom.ker f := hunder
  have hz : ∀ x ∈ q, f x = 0 := fun x hx => RingHom.mem_ker.mp (hq ▸ hx)
  let φ := Ideal.Quotient.lift q f hz
  have hφ : Function.Injective φ := (Ideal.injective_lift_iff hz).mpr hq.symm
  let _ : Algebra (A ⧸ q) L := φ.toAlgebra
  have : Module.IsTorsionFree (A ⧸ q) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hφ
  have : Module.IsTorsionFree (A ⧸ q) (R ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  have : Module.Finite (A ⧸ q) (R ⧸ P) :=
    inferInstanceAs (Module.Finite (A ⧸ P.under A) (R ⧸ P))
  let ψ : (R ⧸ P) →ₐ[A ⧸ q] L := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk P),fun x => ψ.commutes (Ideal.Quotient.mk q x)⟩

private theorem extend {k R L : Type} [Field k] [CommRing R] [Algebra k R] [Field L]
    [IsAlgClosed L] [Algebra k L] (S : Subalgebra k R) (hfin : Module.Finite S R)
    (f : S →ₐ[k] L) : ∃ g : R →ₐ[k] L, ∀ x : S, g x = f x := by
  obtain ⟨g,hg⟩ := ring_extend (show Function.Injective (algebraMap S R) from
    Subtype.val_injective) f.toRingHom
  have hc : ∀ x : k, g (algebraMap k R x) = algebraMap k L x :=
    fun x => (hg (algebraMap k S x)).trans (f.commutes x)
  exact ⟨⟨g,hc⟩,hg⟩

theorem lift {k R : Type} [Field k] [CommRing R] [Algebra k R] {d : ℕ}
    (Q : Fin d → R) (S U : Subalgebra k R) (hle : S ≤ U) (hfin : Module.Finite S R)
    (hq : ∀ j, Q j ∈ S) (hclear : ∀ j, ∀ p ∈ U, ∃ m : ℕ, p * Q j ^ m ∈ S)
    (hzero : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L] (f g : R →ₐ[k] L),
      (∀ j, f (Q j) = 0) → (∀ j, g (Q j) = 0) → f = g) :
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L] (f : ↥S →ₐ[k] L),
      ∃! g : ↥U →ₐ[k] L, ∀ x : ↥S, ∀ y : ↥U, ((x : R) = (y : R) → f x = g y) := by
  intro L _ _ _ f
  obtain ⟨F,hF⟩ := extend S hfin f
  refine ⟨F.comp U.val,fun x y hxy => (hF x).symm.trans (congrArg F hxy),?_⟩
  intro g hg
  let _ : Algebra S U := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower S U R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hU : Module.Finite U R := Module.Finite.of_restrictScalars_finite S U R
  obtain ⟨G,hG⟩ := extend U hU g
  have agree (x : R) (hx : x ∈ S) : F x = G x :=
    (hF ⟨x,hx⟩).trans ((hg ⟨x,hx⟩ ⟨x,hle hx⟩ rfl).trans (hG ⟨x,hle hx⟩).symm)
  apply AlgHom.ext
  intro y
  change g y = F y.val
  rw [← hG]
  by_cases hz : ∀ j, F (Q j) = 0
  · have hz' (j : Fin d) : G (Q j) = 0 := (agree _ (hq j)).symm.trans (hz j)
    rw [hzero L F G hz hz']
  · obtain ⟨j,hj⟩ := not_forall.mp hz
    obtain ⟨m,hm⟩ := hclear j y.val y.property
    have he := agree _ hm
    rw [map_mul,map_mul,map_pow,map_pow,← agree _ (hq j)] at he
    exact (mul_right_cancel₀ (pow_ne_zero m hj) he).symm

end Cone52
end

section
namespace Cone52
open MvPolynomial

theorem punctured {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] {n d : ℕ}
    (a : Fin d → Fin n → Fin n → k) (Q : Fin d → MvPolynomial (Fin n) k)
    (hQ : ∀ l, Q l = ∑ i, ∑ j, C (a l i j) * X i * X j ^ 2)
    (S U : Subalgebra k (MvPolynomial (Fin n) k)) (hle : S ≤ U)
    (hft : S.FG) (hfin : Module.Finite S (MvPolynomial (Fin n) k))
    (hq : ∀ j, Q j ∈ S)
    (hinv : ∀ p, p ∈ U ↔ ∀ z : k, z^3 = 1 → ∀ t : Fin n → k,
      eval (z • t) p = eval t p)
    (π : MvPolynomial (Fin n) k →ₗ[S] MvPolynomial (Fin n) k)
    (hπ : ∀ p, π p ∈ U) (hi : ∀ p ∈ U, π p = p)
    (hsep : ∀ u t : Fin n → k, (∀ l, eval u (Q l) = eval t (Q l)) →
      ∃ z : k, z^3 = 1 ∧ u = z • t)
    (hder : ∀ t : Fin n → k, t ≠ 0 → ∀ x : Fin n → k,
      (∀ l, ∑ i, ∑ j, a l i j * x i * (t j)^2 = 0) → x = 0)
    (j : Fin d) : ∀ p ∈ U, ∃ m : ℕ, p * Q j ^ m ∈ S := by
  apply Cone52.clear S U hle hft hfin (Q j) (hq j) π hπ hi
  intro φ
  obtain ⟨t, rfl⟩ : ∃ t : Fin n → k, φ = aeval t := by
    refine ⟨fun i ↦ φ (X i), ?_⟩
    ext i
    rw [aeval_X]
  intro ht p hp
  let R := MvPolynomial (Fin n) k
  let I := Ideal.map (algebraMap S R) (RingHom.ker ((aeval t).comp S.val).toRingHom)
  have he (l : Fin d) : Q l - C (eval t (Q l)) ∈ I := by
    let x : S := ⟨Q l, hq l⟩
    let y : S := x - algebraMap k S (eval t (Q l))
    have hy : y ∈ RingHom.ker ((aeval t).comp S.val).toRingHom := by
      change ((aeval t).comp S.val) (x - algebraMap k S (eval t (Q l))) = 0
      rw [map_sub, AlgHom.commutes]
      exact sub_self _
    exact Ideal.mem_map_of_mem (algebraMap S R) hy
  refine Cone52.fiber I t ?_ ?_ _ ?_
  · intro u hu
    apply hsep
    intro l
    simpa only [map_sub, eval_C, sub_eq_zero] using hu _ (he l)
  · intro z hz i
    have eqs (l : Fin d) := (hinv _).mp (hle (hq l)) z hz t
    have hne : z • t ≠ 0 := by
      intro hu
      have h0 := eqs j
      rw [hu] at h0
      apply ht
      change eval t (Q j) = 0
      rw [← h0, hQ]
      simp
    exact tangent a Q hQ I (z • t) (fun l ↦ by rw [eqs]; exact he l)
      (hder _ hne) i
  · intro z hz
    change eval (z • t) (p - C (eval t p)) = 0
    rw [map_sub, eval_C, (hinv _).mp hp z hz t, sub_self]

end Cone52
end

theorem Conjectures.LanglandsBridges.ResidualCubicConeUniversalQuotient : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field F] [Algebra k F]
      (c : F) (n d : ℕ)
      (v : (Fin n → k) →ₗ[k] (F × F))
      (w : (Fin d → k) →ₗ[k] (F × F))
      (a : Fin d → Fin n → Fin n → k),
      let R := MvPolynomial (Fin n) k
      let X : Fin n → R := MvPolynomial.X
      let Q := fun l : Fin d =>
        ∑ i, ∑ j, MvPolynomial.C (a l i j) * X i * X j ^ 2
      let S := Algebra.adjoin k (Set.range Q)
      let U := Algebra.adjoin k {p : R | ∃ i j l, p = X i * X j * X l}
      let coords := fun t : Fin n → k => fun l => MvPolynomial.eval t (Q l)
      (∀ z : F, z ^ 2 ≠ c) →
      Function.Injective v → Function.Injective w →
      (∀ t, w (coords t) =
        ((v t).1 * ((v t).2 ^ 2 + c * (v t).1 ^ 2),
         (v t).2 * ((v t).2 ^ 2 + c * (v t).1 ^ 2))) →
      (∀ p : R, (p ∈ U ↔ ∀ z : k, (z ^ 3 = 1 → ∀ t : Fin n → k,
        MvPolynomial.eval (z • t) p = MvPolynomial.eval t p))) ∧
      S ≤ U ∧
      (∃ m : ℕ, ∃ b : Fin m → R, (∀ i, b i ∈ U) ∧
        ∀ p ∈ U, ∃ f : Fin m → ↥S, p = ∑ i, (f i : R) * b i) ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L] (f : ↥S →ₐ[k] L),
        ∃! g : ↥U →ₐ[k] L, ∀ x : ↥S, ∀ y : ↥U, ((x : R) = (y : R) → f x = g y)) ∧
      (∀ j : Fin d, ∀ p ∈ U, ∃ m : ℕ, p * Q j ^ m ∈ S)) := by
  classical
  intro k F _ _ _ _ _ c n d v w a R X Q S U coords hc hv hw he
  have hcoords (t : Fin n → k) (l : Fin d) :
      coords t l = ∑ i, ∑ j, a l i j * t i * (t j)^2 := by
    simp [coords,Q,X]
  obtain ⟨hz,hsep,hder⟩ := Cone52.geom k F c n d v w a coords hcoords hc hv hw he
  have h0 (t : Fin n → k) (h : ∀ l, MvPolynomial.eval t (Q l) = 0) : t = 0 :=
    hz t (funext h)
  have hinv : ∀ p : R, p ∈ U ↔ ∀ z : k, z^3 = 1 → ∀ t : Fin n → k,
      MvPolynomial.eval (z • t) p = MvPolynomial.eval t p :=
    fun p ↦ Cone52.inv_iff p
  have hq (l : Fin d) : Q l ∈ S := Algebra.subset_adjoin (Set.mem_range_self l)
  have hle : S ≤ U := by
    apply Algebra.adjoin_le
    rintro _ ⟨l,rfl⟩
    apply (hinv _).mpr
    intro z h t
    change coords (z • t) l = coords t l
    rw [hcoords, hcoords]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      _ = z^3 * (a l i j * t i * t j^2) := by ring
      _ = _ := by rw [h,one_mul]
  have hfin : Module.Finite S R := Cone52.finite_poly a Q (fun _ ↦ rfl) h0
  have hft : S.FG := Subalgebra.fg_def.mpr ⟨Set.range Q, Set.finite_range Q, rfl⟩
  obtain ⟨π,hπ,hi⟩ := Cone52.averaging S U hle hinv
  have hclear := Cone52.punctured a Q (fun _ ↦ rfl) S U hle hft hfin hq hinv π hπ hi
    (fun u t h ↦ hsep u t (funext h)) hder
  exact ⟨hinv, hle, Cone52.gens S U hfin π hπ hi,
    Cone52.lift Q S U hle hfin hq hclear (Cone52.point_zero Q h0), hclear⟩
