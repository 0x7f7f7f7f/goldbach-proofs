import Mathlib

namespace Rib
open PowerSeries

private theorem oddSq {K : Type} [Field K] [CharP K 2] (v : PowerSeries K)
    (n : ℕ) (h : ¬ 2 ∣ n) : coeff n (v ^ 2) = 0 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map,
    coeff_expand_of_not_dvd _ _ _ h, map_zero]

private theorem evenSq {K : Type} [Field K] [CharP K 2] (v : PowerSeries K)
    (j : ℕ) : coeff (2*j) (v ^ 2) = (coeff j v) ^ 2 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul, frobenius_def]

private theorem shiftSq {K : Type} [Field K] [CharP K 2] (v : PowerSeries K)
    (i : ℕ) : coeff i (X * v ^ 2) = if 1 ≤ i then coeff (i-1) (v ^ 2) else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' (v ^ 2) 1 i

theorem square {K : Type} [Field K] [CharP K 2] [PerfectRing K 2] (b t : ℕ) :
    let s := (PowerSeries.X : PowerSeries K)
    let p := fun v : PowerSeries K × PowerSeries K => (s ^ b * v.1) ^ 2 + s * (s ^ t * v.2) ^ 2
    Function.Injective p ∧ ∀ f : PowerSeries K, f ∈ Set.range p ↔
      ((∀ j : ℕ, j < b → PowerSeries.coeff (2 * j) f = 0) ∧
       (∀ j : ℕ, j < t → PowerSeries.coeff (2 * j + 1) f = 0)) := by
  intro s p
  have he (v : PowerSeries K × PowerSeries K) (j : ℕ) :
      coeff (2*j) (p v) = (if b ≤ j then coeff (j-b) v.1 else 0) ^ 2 := by
    dsimp only [p, s]
    rw [map_add, evenSq, coeff_X_pow_mul', shiftSq]
    split_ifs with h <;> first | exact add_zero _ | rw [oddSq _ _ (by omega), add_zero]
  have ho (v : PowerSeries K × PowerSeries K) (j : ℕ) :
      coeff (2*j+1) (p v) = (if t ≤ j then coeff (j-t) v.2 else 0) ^ 2 := by
    dsimp only [p, s]
    rw [map_add, oddSq _ _ (by omega), zero_add, shiftSq, ite_eq_left (by omega),
      Nat.add_sub_cancel, evenSq, coeff_X_pow_mul']
  have hf : Function.Bijective (fun x : K => x ^ 2) :=
    PerfectRing.bijective_frobenius
  constructor
  · intro v w h
    apply Prod.ext
    · apply PowerSeries.ext
      intro j
      apply hf.injective
      simpa only [he, Nat.le_add_left, ite_true, Nat.add_sub_cancel] using
        congrArg (coeff (2*(j+b))) h
    · apply PowerSeries.ext
      intro j
      apply hf.injective
      simpa only [ho, Nat.le_add_left, ite_true, Nat.add_sub_cancel] using
        congrArg (coeff (2*(j+t)+1)) h
  intro f
  constructor
  · rintro ⟨v, rfl⟩
    constructor
    · intro j hj
      rw [he, ite_eq_right (by omega), zero_pow (by decide : 2 ≠ 0)]
    · intro j hj
      rw [ho, ite_eq_right (by omega), zero_pow (by decide : 2 ≠ 0)]
  rintro ⟨hb, ht⟩
  choose root hr using hf.surjective
  refine ⟨(PowerSeries.mk (fun i => root (coeff (2*(i+b)) f)),
    PowerSeries.mk (fun i => root (coeff (2*(i+t)+1) f))), ?_⟩
  apply PowerSeries.ext
  intro n
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [he]
    split
    · next h => simp only [coeff_mk, Nat.sub_add_cancel h, hr]
    · rw [hb j (by omega), zero_pow (by decide : 2 ≠ 0)]
  · rw [ho]
    split
    · next h => simp only [coeff_mk, Nat.sub_add_cancel h, hr]
    · rw [ht j (by omega), zero_pow (by decide : 2 ≠ 0)]

end Rib
