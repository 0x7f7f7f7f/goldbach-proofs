import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.SimpleMatrix

noncomputable section
open scoped Classical
namespace MCV

namespace CubicProof
open Geo

variable {K : Type} [Field K] {c : Cub K} {i j k : I}

private theorem op_line (a : J) {s : ℤ} (hs : s = 1 ∨ s = -1) (r : I) (f : I → K) :
    (∑ t, op K wt a s r t * f t) = if wt r a = s then f (refl a r) else 0 := by
  by_cases hr : wt r a = s <;> simp [op_apply_row K a hs, hr, ite_mul]

private theorem slot_equation (hc : CubInv c) (a : J) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (i j k : I) :
    (if wt i a = s then c ![refl a i, j, k] else 0) +
    (if wt j a = s then c ![i, refl a j, k] else 0) +
    (if wt k a = s then c ![i, j, refl a k] else 0) = 0 := by
  have h := hc a s hs ![i,j,k] (fun _ => 0)
  have h0 (t : I) : Function.update ![i,j,k] 0 t = ![t,j,k] := by
    funext m
    fin_cases m <;> rfl
  have h1 (t : I) : Function.update ![i,j,k] 1 t = ![i,t,k] := by
    funext m
    fin_cases m <;> rfl
  have h2 (t : I) : Function.update ![i,j,k] 2 t = ![i,j,t] := by
    funext m
    fin_cases m <;> rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_zero] at h
  simp only [h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    op_line a hs] at h
  exact h

private theorem move_first (hc : CubInv c) (a : J) (i j k : I) (h : wt i a ≠ 0) :
    c ![i,j,k] +
    (if wt j a = -wt i a then c ![refl a i, refl a j, k] else 0) +
    (if wt k a = -wt i a then c ![refl a i, j, refl a k] else 0) = 0 := by
  have hs : -wt i a = 1 ∨ -wt i a = -1 := by
    have := wt_cases i a
    omega
  simpa only [refl_wt_self, refl_invol, ite_true] using slot_equation hc a hs (refl a i) j k

private theorem move_second (hc : CubInv c) (a : J) (i j k : I) (h : wt j a ≠ 0) :
    c ![i,j,k] +
    (if wt i a = -wt j a then c ![refl a i, refl a j, k] else 0) +
    (if wt k a = -wt j a then c ![i, refl a j, refl a k] else 0) = 0 := by
  have hs : -wt j a = 1 ∨ -wt j a = -1 := by
    have := wt_cases j a
    omega
  rw [add_comm (c _)]
  simpa only [refl_wt_self, refl_invol, ite_true] using slot_equation hc a hs i (refl a j) k

private theorem move_third (hc : CubInv c) (a : J) (i j k : I) (h : wt k a ≠ 0) :
    c ![i,j,k] +
    (if wt i a = -wt k a then c ![refl a i, j, refl a k] else 0) +
    (if wt j a = -wt k a then c ![i, refl a j, refl a k] else 0) = 0 := by
  have hs : -wt k a = 1 ∨ -wt k a = -1 := by
    have := wt_cases k a
    omega
  rw [add_assoc, add_comm (c _)]
  simpa only [refl_wt_self, refl_invol, ite_true] using slot_equation hc a hs i j (refl a k)

private def crossTerm (x y : ℤ) (u : K) := if y = -x then (x : K) * u else 0

private theorem cross_flip (x y : ℤ) (u : K) : crossTerm y x u = -crossTerm x y u := by
  by_cases h : y = -x
  · subst y
    simp [crossTerm]
  · have h' : x ≠ -y := by omega
    simp [crossTerm, h, h']

private theorem weighted (x y z : ℤ) (u v w : K)
    (h : x ≠ 0 → u + (if y = -x then v else 0) + (if z = -x then w else 0) = 0) :
    (x : K) * u + crossTerm x y v + crossTerm x z w = 0 := by
  by_cases hx : x = 0
  · simp [hx, crossTerm]
  · simpa only [crossTerm, mul_add, mul_ite, mul_zero] using congrArg ((x : K) * ·) (h hx)

private theorem cartan_equation (hc : CubInv c) (a : J) (i j k : I) :
    ((wt i a + wt j a + wt k a : ℤ) : K) * c ![i,j,k] = 0 := by
  have hi := weighted (wt i a) (wt j a) (wt k a) _ _ _ (move_first hc a i j k)
  have hj := weighted (wt j a) (wt i a) (wt k a) _ _ _ (move_second hc a i j k)
  have hk := weighted (wt k a) (wt i a) (wt j a) _ _ _ (move_third hc a i j k)
  rw [cross_flip (wt i a) (wt j a)] at hj
  rw [cross_flip (wt i a) (wt k a), cross_flip (wt j a) (wt k a)] at hk
  rw [Int.cast_add, Int.cast_add]
  linear_combination hi + hj + hk

end CubicProof

theorem cub_zero_of_not_tri {K : Type} [Field K] [CharZero K] {c : Cub K}
    (hc : CubInv c) {i j k : I} (ht : ¬ tri i j k) : c ![i,j,k] = 0 := by
  obtain ⟨a, ha⟩ := not_forall.mp ht
  exact (mul_eq_zero.mp (CubicProof.cartan_equation hc a i j k)).resolve_left
    (Int.cast_ne_zero.mpr ha)

namespace CubicProof
open Geo

variable {i j k : I}

private theorem tri_refl (ht : tri i j k) (a : J) : tri (refl a i) (refl a j) (refl a k) := by
  intro b
  rw [refl_wt, refl_wt, refl_wt]
  linear_combination ht b - Ctn a b * ht a

private theorem change_sign {K : Type} [Field K] {c : Cub K} (hc : CubInv c)
    (ht : tri i j k) (a : J) (h : wt i a = -1 ∨ wt i a = 0 ∧ wt j a = -1) :
    c ![i,j,k] = -c ![refl a i, refl a j, refl a k] := by
  have hcases : (wt i a = -1 ∧ wt j a = 1 ∧ wt k a = 0) ∨
      (wt i a = -1 ∧ wt j a = 0 ∧ wt k a = 1) ∨
      (wt i a = 0 ∧ wt j a = -1 ∧ wt k a = 1) := by
    have := ht a
    have := wt_cases j a
    have := wt_cases k a
    omega
  apply eq_neg_iff_add_eq_zero.mpr
  rcases hcases with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · simpa [hi, hj, hk, refl_fixed a k hk] using move_first hc a i j k (by omega)
  · simpa [hi, hj, hk, refl_fixed a j hj] using move_first hc a i j k (by omega)
  · simpa [hi, hj, hk, refl_fixed a i hi] using move_second hc a i j k (by omega)

private theorem first_step (i : I) :
    i = 0 ∨ ∃ a : J, wt i a = -1 ∧ refl a i < i := by
  revert i
  decide +kernel

private theorem second_step (j : I) :
    j = 0 ∨ j = 1 ∨ j = 14 ∨ ∃ a : J, wt 0 a = 0 ∧ wt j a = -1 ∧ refl a j < j := by
  revert j
  decide +kernel

private theorem descent (ht : tri i j k) :
    (i = 0 ∧ j = 14 ∧ k = 26) ∨
      ∃ a : J, (wt i a = -1 ∨ wt i a = 0 ∧ wt j a = -1) ∧
        (refl a i).val * 27 + (refl a j).val < i.val * 27 + j.val := by
  rcases first_step i with rfl | ⟨a, ha, hi⟩
  · rcases second_step j with rfl | rfl | rfl | ⟨a, h0, ha, hj⟩
    · exact ((show ∀ k, ¬tri 0 0 k by decide +kernel) k ht).elim
    · exact ((show ∀ k, ¬tri 0 1 k by decide +kernel) k ht).elim
    · exact Or.inl ⟨rfl, rfl, (show ∀ k, tri 0 14 k → k = 26 by decide +kernel) k ht⟩
    · refine Or.inr ⟨a, Or.inr ⟨h0, ha⟩, ?_⟩
      rw [refl_fixed a 0 h0]
      exact Nat.add_lt_add_left (Fin.lt_def.mp hj) _
  · have hlt := Fin.lt_def.mp hi
    exact Or.inr ⟨a, Or.inl ha, by omega⟩

private theorem universal_sign (ht : tri i j k) :
    ∃ u : ℚ, (u = 1 ∨ u = -1) ∧
      ∀ (K : Type) [Field K] [CharZero K] (c : Cub K), CubInv c →
        c ![i,j,k] = (u : K) * c ![0,14,26] := by
  generalize hsize : i.val * 27 + j.val = d
  induction d using Nat.strong_induction_on generalizing i j k with
  | ind d ih =>
    rcases descent ht with ⟨rfl, rfl, rfl⟩ | ⟨a, ha, hlt⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro K _ _ c _
      rw [Rat.cast_one, one_mul]
    · obtain ⟨u, hu, he⟩ := ih _ (hlt.trans_eq hsize) (tri_refl ht a) rfl
      refine ⟨-u, ?_, ?_⟩
      · rcases hu with rfl | rfl <;> simp
      · intro K _ _ c hc
        rw [change_sign hc ht a ha, he K c hc, Rat.cast_neg, neg_mul]

private theorem universal_coeff (z : Word 3) :
    ∃ u : ℚ, (u = 0 ∨ u = 1 ∨ u = -1) ∧ (u ≠ 0 ↔ tri (z 0) (z 1) (z 2)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (c : Cub K), CubInv c →
        c z = (u : K) * c ![0,14,26] := by
  have hz : z = ![z 0, z 1, z 2] := by funext m; fin_cases m <;> rfl
  by_cases ht : tri (z 0) (z 1) (z 2)
  · obtain ⟨u, hu, he⟩ := universal_sign ht
    refine ⟨u, Or.inr hu, ?_, ?_⟩
    · rcases hu with rfl | rfl <;> simp [ht]
    · intro K _ _ c hc
      exact (congrArg c hz).trans (he K c hc)
  · refine ⟨0, Or.inl rfl, by simp [ht], ?_⟩
    intro K _ _ c hc
    rw [Rat.cast_zero, zero_mul]
    exact (congrArg c hz).trans (cub_zero_of_not_tri hc ht)

private theorem map_op_rat {E : Type} [Field E] [CharZero E]
    (a : J) (s : ℤ) (i t : I) :
    Rat.castHom E (op ℚ wt a s i t) = op E wt a s i t := by
  simp only [op, Matrix.of_apply, apply_ite (Rat.castHom E), map_one, map_zero]

private theorem inv_of_cast {E : Type} [Field E] [CharZero E]
    {c : Cub E} (hc : CubInv c) (q : Cub ℚ) (t : E)
    (ht : ∀ z, Rat.castHom E (q z) = c z * t) : CubInv q := by
  intro i s hs x y
  apply (Rat.castHom E).injective
  rw [Fin.sum_univ_zero, map_zero]
  simp only [map_sum, map_mul, map_op_rat, ht, ← mul_assoc, ← Finset.sum_mul]
  have h := hc i s hs x y
  rw [Fin.sum_univ_zero] at h
  exact (congrArg (· * t) h).trans (zero_mul t)

end CubicProof

theorem cub_base_ne {E : Type} [Field E] [CharZero E] {c : Cub E}
    (hc : CubInv c) (hne : c ≠ 0) : c ![0,14,26] ≠ 0 := by
  intro hb
  apply hne
  funext z
  obtain ⟨_, _, _, he⟩ := CubicProof.universal_coeff z
  rw [he E c hc, hb, mul_zero, Pi.zero_apply]

theorem cub_rational {E : Type} [Field E] [CharZero E] {c : Cub E}
    (hs : Sym c) (hc : CubInv c) (hne : c ≠ 0) :
    ∃ q : Cub ℚ, Sym q ∧ CubInv q ∧ q ![0,14,26] = 1 ∧
      (∀ i j k, q ![i,j,k] ≠ 0 ↔ tri i j k) ∧
      (∀ z, q z = 0 ∨ q z = 1 ∨ q z = -1) ∧
      ∀ (K : Type) [Field K] [CharZero K] (d : Cub K), CubInv d →
        ∃ u : K, ∀ z, d z = u * (q z : K) := by
  choose q hval hsupp hcoeff using CubicProof.universal_coeff
  have hb := cub_base_ne hc hne
  have he (z : Word 3) : Rat.castHom E (q z) = c z * (c ![0,14,26])⁻¹ := by
    change (q z : E) = _
    rw [hcoeff z E c hc, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  refine ⟨q, ?_, CubicProof.inv_of_cast hc q _ he, ?_, ?_, hval, ?_⟩
  · intro z π
    apply (Rat.castHom E).injective
    rw [he, he, hs]
  · apply (Rat.castHom E).injective
    rw [he, mul_inv_cancel₀ hb, map_one]
  · exact fun i j k => hsupp ![i,j,k]
  · intro K _ _ d hd
    refine ⟨d ![0,14,26], fun z => ?_⟩
    rw [mul_comm]
    exact hcoeff z K d hd

theorem cub_sign {K : Type} [Field K] [CharZero K] {c : Cub K}
    (hc : CubInv c) {i j k : I} (ht : tri i j k) :
    c ![i,j,k] = c ![0,14,26] ∨ c ![i,j,k] = -c ![0,14,26] := by
  obtain ⟨u, hu, he⟩ := CubicProof.universal_sign ht
  rw [he K c hc]
  rcases hu with rfl | rfl <;> simp

theorem cub_support {K : Type} [Field K] [CharZero K] {c : Cub K}
    (hc : CubInv c) (hne : c ≠ 0) (i j k : I) : c ![i,j,k] ≠ 0 ↔ tri i j k := by
  refine ⟨fun h => of_not_not fun ht => h (cub_zero_of_not_tri hc ht), fun ht => ?_⟩
  rcases cub_sign hc ht with h | h
  · exact h.symm ▸ cub_base_ne hc hne
  · rw [h]
    exact neg_ne_zero.mpr (cub_base_ne hc hne)

theorem cub_unique {K : Type} [Field K] [CharZero K] {c d : Cub K}
    (hc : CubInv c) (hne : c ≠ 0) (hd : CubInv d) :
    ∃ u : K, ∀ z, d z = u * c z := by
  refine ⟨d ![0,14,26] / c ![0,14,26], fun z => ?_⟩
  obtain ⟨_, _, _, he⟩ := CubicProof.universal_coeff z
  rw [he K d hd, he K c hc, mul_left_comm, div_mul_cancel₀ _ (cub_base_ne hc hne)]

end MCV
