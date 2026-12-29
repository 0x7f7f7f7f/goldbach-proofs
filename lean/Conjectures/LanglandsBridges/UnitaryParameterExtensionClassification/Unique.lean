import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical Matrix
namespace UPEC

open Polynomial
variable {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H] {n : ℕ}

private lemma scalar_correction {a p q t : k} (ha : a ≠ 0) (h : p ^ 2 - a = q * t) :
    ∃ c : k, t + 2 * p * c + q * c ^ 2 = 0 := by
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by
      intro hp
      simp [hp, hq, ha] at h
    refine ⟨-t / (2 * p), ?_⟩
    rw [hq, zero_mul, add_zero, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp), add_neg_cancel]
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
    refine ⟨(b - p) / q, ?_⟩
    apply mul_left_cancel₀ hq
    rw [mul_zero]
    calc
      _ = q * t + 2 * p * (q * ((b - p) / q)) + (q * ((b - p) / q)) ^ 2 := by ring
      _ = 0 := by
        rw [← h, mul_div_cancel₀ _ hq]
        linear_combination hb

-- Lifting by one linear factor also handles repeated roots of the characteristic polynomial.
private lemma lift_square_root {a : k} (ha : a ≠ 0) {p q : k[X]} (h : q ∣ p ^ 2 - X) :
    ∃ v : k[X], (X - C a) * q ∣ v ^ 2 - X := by
  obtain ⟨t, ht⟩ := h
  have hs : p.eval a ^ 2 - a = q.eval a * t.eval a := by
    simpa using congrArg (eval a) ht
  obtain ⟨c, hc⟩ := scalar_correction ha hs
  let f := t + 2 * p * C c + q * C c ^ 2
  have hd : X - C a ∣ f := by
    rw [dvd_iff_isRoot]
    simpa [IsRoot, f] using hc
  obtain ⟨v, hv⟩ := hd
  refine ⟨p + q * C c, v, ?_⟩
  calc
    _ = q * f := by
      unfold f
      linear_combination ht
    _ = _ := by rw [hv]; ring

private lemma square_root_mod_product (s : Multiset k) (hs : 0 ∉ s) :
    ∃ p : k[X], (s.map fun a => X - C a).prod ∣ p ^ 2 - X := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    simp only [Multiset.mem_cons, not_or] at hs
    obtain ⟨p, hp⟩ := ih hs.2
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact lift_square_root (Ne.symm hs.1) hp

private lemma square_root_poly {M : Mat k n} (hM : IsUnit M) :
    ∃ p : k[X], (aeval M p) ^ 2 = M := by
  have hd := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  rw [Matrix.det_eq_prod_roots_charpoly, Ne, Multiset.prod_eq_zero_iff] at hd
  obtain ⟨p, hp⟩ := square_root_mod_product _ hd
  rw [← (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic] at hp
  obtain ⟨q, hq⟩ := hp
  refine ⟨p, sub_eq_zero.mp ?_⟩
  simpa [Matrix.aeval_self_charpoly] using congrArg (aeval M) hq

variable {r : H →* Mat k n}

omit [CharZero k] [IsAlgClosed k] in
private lemma poly_pair {M C : Mat k n} (hcomm : ∀ h, Commute M (r h))
    (hsym : SemiconjBy C M Mᵀ) (p : k[X]) :
    (∀ h, aeval M p * r h = r h * aeval M p) ∧ (aeval M p)ᵀ * C = C * aeval M p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    constructor
    · intro h
      rw [Matrix.add_mul, Matrix.mul_add, hf.1 h, hg.1 h]
    · rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hf.2, hg.2]
  | monomial d a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    constructor
    · intro h
      rw [Matrix.smul_mul, Matrix.mul_smul, ((hcomm h).pow_left d).eq]
    · rw [Matrix.transpose_smul, Matrix.transpose_pow, Matrix.smul_mul, Matrix.mul_smul,
        (hsym.pow_right d).eq]

theorem isom_of_pair {τ : H →* H} {u : H} {ε : k} {B C : Mat k n}
    (ht : Twist τ u) (he : ε * ε = 1) (hb : Pair τ u r ε B) (hc : Pair τ u r ε C) :
    (IsomSet r B C).Nonempty := by
  let M := C⁻¹ * B
  have hM : IsUnit M := (Matrix.isUnit_nonsing_inv_iff.mpr hc.unit).mul hb.unit
  have hCM : C * M = B :=
    Matrix.mul_nonsing_inv_cancel_left C B ((Matrix.isUnit_iff_isUnit_det C).mp hc.unit)
  have hτ : Function.Surjective τ := by
    intro h
    refine ⟨τ (u⁻¹ * h * u), ?_⟩
    rw [ht.sq]
    group
  have hcomm (h : H) : Commute M (r h) := by
    obtain ⟨a, rfl⟩ := hτ h
    have ha := (Matrix.isUnit_transpose (r a)).mpr ((Group.isUnit a).map r)
    apply (ha.mul hc.unit).mul_left_cancel
    calc
      (r a)ᵀ * C * (M * r (τ a)) = (r a)ᵀ * B * r (τ a) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ C M, hCM]
      _ = B := hb.inv a
      _ = (r a)ᵀ * C * (r (τ a) * M) := by rw [← Matrix.mul_assoc, hc.inv, hCM]
  have hsym : SemiconjBy C M Mᵀ := by
    have hh := congrArg Matrix.transpose hCM
    rw [Matrix.transpose_mul, hc.sym, hb.sym, Matrix.mul_smul, ← Matrix.mul_assoc] at hh
    have hε : ε ≠ 0 := by
      intro h
      simp [h] at he
    exact hCM.trans (((Group.isUnit u).map r).mul_right_cancel ((smul_right_inj hε).mp hh)).symm
  -- A polynomial square root of M inherits equivariance and self-adjointness.
  obtain ⟨p, hp⟩ := square_root_poly hM
  obtain ⟨hpc, hps⟩ := poly_pair hcomm hsym p
  rw [← hp] at hM
  refine ⟨aeval M p, (isUnit_pow_iff two_ne_zero).mp hM, hpc, ?_⟩
  rw [hps, Matrix.mul_assoc, ← sq, hp, hCM]

end UPEC
