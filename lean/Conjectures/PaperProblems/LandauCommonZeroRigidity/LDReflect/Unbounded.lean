import Mathlib

/-! The unbounded branch after the first scaling.
The inner polynomial variable is z and the outer variable is w.
Translation by the negative mean of the roots kills the coefficient
of w^(d-1). A one-root face with a lower term would restore it. -/

noncomputable section
open Polynomial
open scoped ComplexConjugate

namespace LDReflect

section Translation

variable {R : Type*} [CommRing R]

/-- All translations preserve the outer degree and leading coefficient. -/
theorem translation_data (P : Polynomial R) (m : R) :
    (P.comp (C m + X)).natDegree = P.natDegree ∧
    (P.comp (C m + X)).leadingCoeff = P.leadingCoeff := by
  rw [add_comm (C m), ← taylor_apply]
  exact ⟨natDegree_taylor P m, leadingCoeff_taylor m P⟩

/-- The Hasse derivative of order d-1 is linear in the shift. -/
theorem translation_penultimate {P : Polynomial R} (hd : 0 < P.natDegree) (m : R) :
    (P.comp (C m + X)).coeff (P.natDegree - 1) =
      (P.natDegree : R) * P.leadingCoeff * m + P.coeff (P.natDegree - 1) := by
  have hb : (hasseDeriv (P.natDegree - 1) P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P _).trans (by omega)
  have he := congrArg (eval m) (eq_X_add_C_of_natDegree_le_one hb)
  rw [eval_add, eval_mul, eval_C, eval_X, eval_C, hasseDeriv_coeff,
    hasseDeriv_coeff, show 1 + (P.natDegree - 1) = P.natDegree by omega,
    Nat.choose_symm hd, Nat.choose_one_right, coeff_natDegree, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul] at he
  rw [add_comm (C m), ← taylor_apply, taylor_coeff]
  exact he

end Translation

variable {P : Polynomial (Polynomial ℂ)}

/-- For a constant nonzero leading coefficient D, this is -P_(d-1)/(d D). -/
def centerShift (P : Polynomial (Polynomial ℂ)) : Polynomial ℂ :=
  C (-((P.natDegree : ℂ) * P.leadingCoeff.coeff 0)⁻¹) * P.coeff (P.natDegree - 1)

theorem centerShift_degree
    (hp : ∀ i ≤ P.natDegree, (P.coeff i).natDegree + i ≤ P.natDegree) :
    (centerShift P).natDegree ≤ 1 := by
  unfold centerShift
  refine (natDegree_C_mul_le _ _).trans ?_
  have hh := hp (P.natDegree - 1) (Nat.sub_le _ _)
  omega

theorem centered_penultimate (hd : 0 < P.natDegree) (hl : P.leadingCoeff ≠ 0)
    (hc : P.leadingCoeff.natDegree = 0) :
    (P.comp (C (centerShift P) + X)).coeff (P.natDegree - 1) = 0 := by
  have ha := eq_C_of_natDegree_eq_zero hc
  have hn : P.leadingCoeff.coeff 0 ≠ 0 := by
    intro hz
    exact hl (ha.trans (by rw [hz, map_zero]))
  have hD : (P.natDegree : ℂ) * P.leadingCoeff.coeff 0 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hn
  have hm : (P.natDegree : Polynomial ℂ) * P.leadingCoeff =
      C ((P.natDegree : ℂ) * P.leadingCoeff.coeff 0) := by
    rw [map_mul, map_natCast, ← ha]
  rw [translation_penultimate hd, hm, centerShift, ← mul_assoc, ← map_mul,
    mul_neg, mul_inv_cancel₀ hD, map_neg, map_one, neg_one_mul, neg_add_cancel]

/-- If a centered face has a single root, Vieta forces that root to be
zero. Its full multiplicity then rules out every lower coefficient. -/
theorem centered_face_no_lower {H : Polynomial ℂ} {b : ℂ}
    (hd : 0 < H.natDegree) (hc : H.coeff (H.natDegree - 1) = 0)
    (hu : ∀ x : ℂ, H.eval x = 0 → x = b) :
    ∀ i < H.natDegree, H.coeff i = 0 := by
  classical
  have hs : H.Splits := IsAlgClosed.splits H
  have hr : H.roots = Multiset.replicate H.natDegree b :=
    Multiset.eq_replicate.mpr ⟨hs.natDegree_eq_card_roots.symm,
      fun x hx => hu x (isRoot_of_mem_roots hx)⟩
  have hn : H ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hv := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos hd, hc, hr, Multiset.sum_replicate, nsmul_eq_mul] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left
    (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))
  have hb : b = 0 := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
  have hm := pow_rootMultiplicity_dvd H b
  rw [← count_roots, hr, Multiset.count_replicate_self, hb, map_zero, sub_zero] at hm
  exact X_pow_dvd_iff.mp hm

/-- Only support inclusion and existence of a lower term are needed
from the analytic face construction. The coefficient weights are immaterial. -/
def HasCollapsedFaces (P : Polynomial (Polynomial ℂ)) : Prop :=
  ∀ m : Polynomial ℂ, m.natDegree ≤ 1 →
    let J := P.comp (C m + X)
    J.leadingCoeff.natDegree = 0 → J.natDegree = P.natDegree →
    (∃ i : ℕ, 0 < (J.coeff i).natDegree) →
    ∃ H : Polynomial ℂ, H.natDegree = J.natDegree ∧
      (∃ b : ℂ, ∀ x : ℂ, H.eval x = 0 → x = b) ∧
      (∃ i < H.natDegree, H.coeff i ≠ 0) ∧
      (∀ i : ℕ, H.coeff i ≠ 0 → J.coeff i ≠ 0)

/-- After centering, all coefficients are independent of z. -/
theorem centered_constant (hd : 0 < P.natDegree) (hl : P.leadingCoeff ≠ 0)
    (hc : P.leadingCoeff.natDegree = 0)
    (hp : ∀ i ≤ P.natDegree, (P.coeff i).natDegree + i ≤ P.natDegree)
    (hlimit : HasCollapsedFaces P) :
    ∀ i : ℕ, ((P.comp (C (centerShift P) + X)).coeff i).natDegree = 0 := by
  intro i
  by_contra hn
  obtain ⟨hj, hjl⟩ := translation_data P (centerShift P)
  obtain ⟨H, he, ⟨b, hu⟩, ⟨k, hk, hk'⟩, hw⟩ :=
    hlimit (centerShift P) (centerShift_degree hp) (by rw [hjl, hc]) hj
      ⟨i, Nat.pos_of_ne_zero hn⟩
  have hH : 0 < H.natDegree := by rw [he, hj]; exact hd
  have hz : H.coeff (H.natDegree - 1) = 0 := by
    by_contra hv
    exact hw _ hv (by rw [he, hj]; exact centered_penultimate hd hl hc)
  exact hk' (centered_face_no_lower hH hz hu k hk)

/-- A z-independent translate of positive outer degree yields a polynomial
root of P by selecting an ordinary complex root of its constant fiber. -/
theorem root_of_constant_translate {m : Polynomial ℂ} (hd : 0 < P.natDegree)
    (hc : ∀ i : ℕ, ((P.comp (C m + X)).coeff i).natDegree = 0) :
    ∃ b : ℂ, P.eval (m + C b) = 0 := by
  let J := P.comp (C m + X)
  let Q := J.map (evalRingHom (0 : ℂ))
  have he : Q.map C = J := by
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro i
    rw [coeff_map]
    dsimp only [Q]
    rw [coeff_map]
    change C ((J.coeff i).eval 0) = J.coeff i
    rw [← coeff_zero_eq_eval_zero]
    exact (eq_C_of_natDegree_eq_zero (hc i)).symm
  have hq : Q.natDegree = P.natDegree := by
    calc
      _ = (Q.map (C : ℂ →+* Polynomial ℂ)).natDegree := (natDegree_map _).symm
      _ = J.natDegree := by rw [he]
      _ = _ := (translation_data P m).1
  have hn : 0 < Q.natDegree := hd.trans_eq hq.symm
  obtain ⟨b, hb⟩ := (IsAlgClosed.splits Q).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne hn.ne')
  have hy : J.eval (C b) = 0 := by rw [← he, eval_map_apply, hb, map_zero]
  dsimp only [J] at hy
  rw [eval_comp, eval_add, eval_C, eval_X] at hy
  exact ⟨b, hy⟩

/-- Irreducibility forces the outer degree down to one. Centering then
identifies the precise linear factor, including its scalar multiplier. -/
theorem unbounded_factorization (hP : Irreducible P) (hd : 0 < P.natDegree)
    (hc : P.leadingCoeff.natDegree = 0)
    (hp : ∀ i ≤ P.natDegree, (P.coeff i).natDegree + i ≤ P.natDegree)
    (hlimit : HasCollapsedFaces P) :
    P.natDegree = 1 ∧ P = C P.leadingCoeff * (X - C (centerShift P)) := by
  let m := centerShift P
  have hl := leadingCoeff_ne_zero.mpr hP.ne_zero
  have hj := centered_constant hd hl hc hp hlimit
  obtain ⟨b, hb⟩ := root_of_constant_translate (m := m) hd hj
  have hx : X - C (m + C b) ∣ P := dvd_iff_isRoot.mpr hb
  have hi := irreducible_X_sub_C (m + C b)
  have hle := natDegree_le_of_dvd (hi.dvd_symm hP hx) hi.ne_zero
  rw [natDegree_X_sub_C] at hle
  have hdeg : P.natDegree = 1 := hle.antisymm hd
  refine ⟨hdeg, ?_⟩
  obtain ⟨ht, ht'⟩ := translation_data P m
  have h1 := ht.trans hdeg
  have htop : (P.comp (C m + X)).coeff 1 = P.leadingCoeff := by
    rw [← h1, coeff_natDegree, ht']
  have hz : (P.comp (C m + X)).coeff 0 = 0 := by
    simpa only [hdeg, Nat.sub_self] using centered_penultimate hd hl hc
  have he := eq_X_add_C_of_natDegree_le_one h1.le
  rw [htop, hz, map_zero, add_zero] at he
  have hinv : (C m + X).comp (X - C m) = X := by
    rw [add_comp, C_comp, X_comp, add_comm, sub_add_cancel]
  calc
    P = (P.comp (C m + X)).comp (X - C m) := by rw [comp_assoc, hinv, comp_X]
    _ = _ := by rw [he, C_mul_comp, X_comp]

/-- The entire zero set is a single affine graph. In particular all
original accumulation points of the diagonal trace are retained. -/
theorem unbounded_affine (hP : Irreducible P) (hd : 0 < P.natDegree)
    (hc : P.leadingCoeff.natDegree = 0)
    (hp : ∀ i ≤ P.natDegree, (P.coeff i).natDegree + i ≤ P.natDegree)
    (hlimit : HasCollapsedFaces P) :
    ∃ a b : ℂ, ∀ z w : ℂ, P.evalEval z w = 0 ↔ w = a * z + b := by
  obtain ⟨_, hf⟩ := unbounded_factorization hP hd hc hp hlimit
  refine ⟨(centerShift P).coeff 1, (centerShift P).coeff 0, ?_⟩
  intro z w
  have hn : P.leadingCoeff.eval z ≠ 0 := by
    intro hz
    have ha := eq_C_of_natDegree_eq_zero hc
    rw [ha, eval_C] at hz
    exact leadingCoeff_ne_zero.mpr hP.ne_zero (ha.trans (by rw [hz, map_zero]))
  have hm := congrArg (eval z) (eq_X_add_C_of_natDegree_le_one (centerShift_degree hp))
  rw [eval_add, eval_mul, eval_C, eval_X, eval_C] at hm
  have he := congrArg (evalEval z w) hf
  rw [evalEval_mul, evalEval_C, evalEval_sub, evalEval_X, evalEval_C] at he
  rw [he, mul_eq_zero_iff_left hn, sub_eq_zero, hm]

theorem unbounded_affine_trace {E : Set ℂ}
    (hP : Irreducible P) (hd : 0 < P.natDegree)
    (hc : P.leadingCoeff.natDegree = 0)
    (hp : ∀ i ≤ P.natDegree, (P.coeff i).natDegree + i ≤ P.natDegree)
    (hlimit : HasCollapsedFaces P)
    (hi : {z ∈ E | P.evalEval z (conj z) = 0}.Infinite) :
    ∃ a b : ℂ, {z ∈ E | P.evalEval z (conj z) = 0 ∧ conj z = a * z + b}.Infinite := by
  obtain ⟨a, b, he⟩ := unbounded_affine hP hd hc hp hlimit
  refine ⟨a, b, hi.mono ?_⟩
  intro z hz
  exact ⟨hz.1, hz.2, (he z (conj z)).mp hz.2⟩

end LDReflect
