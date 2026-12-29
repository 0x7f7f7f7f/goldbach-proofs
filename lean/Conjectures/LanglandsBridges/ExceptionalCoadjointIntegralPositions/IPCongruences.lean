import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates

/-! Integral solutions of the Cartan equations. In ranks six and seven the
last coordinate is eliminated using the indicated congruence. -/
namespace IP

set_option maxHeartbeats 800000 in
theorem lat6 (adj : Bool) (x : D) :
    lat 6 adj x ↔ adj = true ∨ (3 : ℤ) ∣ x 2 - x 3 - x 4 + x 5 := by
  unfold lat
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨y, hy, h⟩
    have hz := hy 6 (by decide)
    rw [← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide)]
    norm_num [C]
    omega
  · rintro ⟨z, hz⟩
    refine ⟨![6*x 0 + 3*x 1 + 2*x 2 + 4*x 3 + 6*x 4 + 6*z,
      3*x 0 + 2*x 1 + x 2 + 2*x 3 + 3*x 4 + 3*z,
      4*x 0 + 2*x 1 + 2*x 2 + 3*x 3 + 4*x 4 + 4*z,
      2*x 0 + x 1 + x 2 + 2*x 3 + 2*x 4 + 2*z,
      4*x 0 + 2*x 1 + x 2 + 3*x 3 + 5*x 4 + 5*z,
      2*x 0 + x 1 + 2*x 3 + 3*x 4 + 4*z, 0, 0], ?_, ?_⟩
    · intro i hi
      fin_cases i <;> norm_num [rootsys] at hi <;> rfl
    · intro i hi
      fin_cases i <;> norm_num [rootsys] at hi <;> norm_num [C] <;> omega

set_option maxHeartbeats 800000 in
theorem lat7 (adj : Bool) (x : D) :
    lat 7 adj x ↔ adj = true ∨ (2 : ℤ) ∣ x 1 + x 4 + x 6 := by
  unfold lat
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨y, hy, h⟩
    have hz := hy 7 (by decide)
    rw [← h 1 (by decide), ← h 4 (by decide), ← h 6 (by decide)]
    norm_num [C]
    omega
  · rintro ⟨z, hz⟩
    refine ⟨![12*x 0 + 3*x 1 + 8*x 2 + 4*x 3 + 6*x 4 + 6*x 5 + 6*z,
      6*x 0 + 2*x 1 + 4*x 2 + 2*x 3 + 3*x 4 + 3*x 5 + 3*z,
      8*x 0 + 2*x 1 + 6*x 2 + 3*x 3 + 4*x 4 + 4*x 5 + 4*z,
      4*x 0 + x 1 + 3*x 2 + 2*x 3 + 2*x 4 + 2*x 5 + 2*z,
      9*x 0 + 2*x 1 + 6*x 2 + 3*x 3 + 5*x 4 + 5*x 5 + 5*z,
      6*x 0 + x 1 + 4*x 2 + 2*x 3 + 3*x 4 + 4*x 5 + 4*z,
      3*x 0 + 2*x 2 + x 3 + x 4 + 2*x 5 + 3*z, 0], ?_, ?_⟩
    · intro i hi
      fin_cases i <;> norm_num [rootsys] at hi
      rfl
    · intro i hi
      fin_cases i <;> norm_num [rootsys] at hi <;> norm_num [C] <;> omega

set_option maxHeartbeats 800000 in
theorem lat8 (adj : Bool) (x : D) : lat 8 adj x := by
  right
  refine ⟨![30*x 0 + 15*x 1 + 20*x 2 + 10*x 3 + 24*x 4 + 18*x 5 + 12*x 6 + 6*x 7,
    15*x 0 + 8*x 1 + 10*x 2 + 5*x 3 + 12*x 4 + 9*x 5 + 6*x 6 + 3*x 7,
    20*x 0 + 10*x 1 + 14*x 2 + 7*x 3 + 16*x 4 + 12*x 5 + 8*x 6 + 4*x 7,
    10*x 0 + 5*x 1 + 7*x 2 + 4*x 3 + 8*x 4 + 6*x 5 + 4*x 6 + 2*x 7,
    24*x 0 + 12*x 1 + 16*x 2 + 8*x 3 + 20*x 4 + 15*x 5 + 10*x 6 + 5*x 7,
    18*x 0 + 9*x 1 + 12*x 2 + 6*x 3 + 15*x 4 + 12*x 5 + 8*x 6 + 4*x 7,
    12*x 0 + 6*x 1 + 8*x 2 + 4*x 3 + 10*x 4 + 8*x 5 + 6*x 6 + 3*x 7,
    6*x 0 + 3*x 1 + 4*x 2 + 2*x 3 + 5*x 4 + 4*x 5 + 3*x 6 + 2*x 7], ?_, ?_⟩
  · intro i hi
    exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩)).elim
  · intro i _
    fin_cases i <;> norm_num [C] <;> omega

end IP

namespace IP

private theorem lattice_kernel (n : ℕ) (adj : Bool) (h6 : 6 ≤ n) (h8 : n ≤ 8) :
    ∃ f : D →+ ZMod (if n = 6 then 3 else 2), ∀ x, lat n adj x ↔ f x = 0 := by
  by_cases ha : adj = true
  · exact ⟨0, fun x => iff_of_true (Or.inl ha) rfl⟩
  interval_cases n
  · let f : D →+ ZMod 3 :=
      { toFun := fun x => ((x 2 - x 3 - x 4 + x 5 : ℤ) : ZMod 3)
        map_zero' := by simp
        map_add' := by intros; simp; ring }
    refine ⟨f, fun x => ?_⟩
    change lat 6 adj x ↔ ((x 2 - x 3 - x 4 + x 5 : ℤ) : ZMod 3) = 0
    rw [lat6, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ha]
  · let f : D →+ ZMod 2 :=
      { toFun := fun x => ((x 1 + x 4 + x 6 : ℤ) : ZMod 2)
        map_zero' := by simp
        map_add' := by intros; simp; ring }
    refine ⟨f, fun x => ?_⟩
    change lat 7 adj x ↔ ((x 1 + x 4 + x 6 : ℤ) : ZMod 2) = 0
    rw [lat7, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ha]
  · exact ⟨0, fun x => iff_of_true (lat8 adj x) rfl⟩

/-- A nonzero residue on one allowed coordinate already generates the whole
prime-order quotient. If every allowed basis vector vanishes, so does the image. -/
theorem lattice_index (n : ℕ) (adj : Bool) (h6 : 6 ≤ n) (h8 : n ≤ 8) :
    ∃ (p : ℕ) (_ : NeZero p) (f : D →+ ZMod p), (∀ x, lat n adj x ↔ f x = 0) ∧
      ∀ I : Finset N, Nat.card {g : ZMod p //
        ∃ y : D, (∀ i, i ∉ J n I → y i = 0) ∧ f y = g} = idx n adj I := by
  classical
  let p := if n = 6 then 3 else 2
  have hp : p.Prime := by unfold p; split <;> decide
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf⟩ := lattice_kernel n adj h6 h8
  refine ⟨p, inferInstance, f, hf, fun I => ?_⟩
  unfold idx
  split
  next h =>
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0, 0, fun _ _ => rfl, map_zero f⟩, ?_⟩
    rintro ⟨g, y, hy, he⟩
    apply Subtype.ext
    change g = 0
    have hexp : y = ∑ i, y i • e i := by
      funext j
      simp [e, Finset.sum_apply, mul_ite]
    rw [← he, hexp, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ J n I
    · rw [map_zsmul, (hf _).mp (h j hj), smul_zero]
    · rw [hy j hj, zero_smul, map_zero]
  next h =>
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hn : f (e j) ≠ 0 := fun hz => hne ((hf _).mpr hz)
    let q : ZMod p → Prop := fun g => ∃ y : D, (∀ i, i ∉ J n I → y i = 0) ∧ f y = g
    have hq (g : ZMod p) : q g := by
      let a : ZMod p := g * (f (e j))⁻¹
      refine ⟨(a.val : ℤ) • e j, fun i hi => ?_, ?_⟩
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        simp [e, hji]
      · rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        unfold a
        rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
    let equiv : {g : ZMod p // q g} ≃ ZMod p :=
      { toFun := Subtype.val
        invFun := fun g => ⟨g, hq g⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr equiv).trans ((Nat.card_eq_fintype_card).trans (ZMod.card p))

end IP

namespace IP

set_option maxHeartbeats 500000 in
theorem targets6 (d : V) :
    (∃ r ∈ targets 6, grade d (vec r) ≤ 1) ↔
      grade d (vec 21101000) ≤ 1 ∨
        (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 4 = 0 ∧ (d 3 = 0 ∨ d 5 = 0)) := by
  norm_num [targets, grade, Fin.sum_univ_succ, vec]
  omega

set_option maxHeartbeats 700000 in
theorem targets7 (adj : Bool) (d : V) (hv : valid 7 d) (hl : lat 7 adj (cast d)) :
    (∃ r ∈ targets 7, grade d (vec r) ≤ 1) ↔
      grade d (vec 21102210) ≤ 1 ∨ cast d = e 5 ∨ (adj = true ∧ cast d = e 4) := by
  have hz := hv 7 (by decide)
  have hp := (lat7 adj _).mp hl
  norm_num [targets, grade, Fin.sum_univ_succ, vec, funext_iff, Fin.forall_fin_succ, cast, e] at hp ⊢
  cases adj <;> simp at hp ⊢ <;> omega

set_option maxHeartbeats 500000 in
theorem targets8 (d : V) :
    (∃ r ∈ targets 8, grade d (vec r) ≤ 1) ↔
      grade d (vec 42323210) ≤ 1 ∨ cast d = e 3 := by
  norm_num [targets, grade, Fin.sum_univ_succ, vec, funext_iff, Fin.forall_fin_succ, cast, e]
  omega

end IP
