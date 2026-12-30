import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Defs

noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- Following Sebastian Sonntag, PROOF_OMEGA.md §2 step 6.
   Average over all scalings, then normalize translations by the value at zero. -/

private def zeros (p : ℕ) [Fact p.Prime] : Finset (Perm (ZMod p)) :=
  univ.filter fun σ => score σ = 0

private theorem weight_zero (ho : Odd p) : ∑ i : ZMod p, wt i = 0 := by
  have hw : ∀ i : ZMod p, wt (-i) = -wt i := by
    intro i
    simp [wt, neg_eq_iff_eq_neg, or_comm]
    split <;> simp
  have he := Equiv.sum_comp (Equiv.neg (ZMod p)) wt
  change ∑ i : ZMod p, wt (-i) = ∑ i : ZMod p, wt i at he
  simp only [hw, sum_neg_distrib] at he
  rcases (ZMod.neg_eq_self_iff _).mp he with hz | hz
  · exact hz
  · obtain ⟨k, hk⟩ := ho
    omega

private theorem zeros_dvd (ho : Odd p) : p ∣ (zeros p).card := by
  let f := fun σ : Perm (ZMod p) => σ 0
  refine ⟨((zeros p).filter fun σ => f σ = 0).card, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (s := zeros p)
    (fun _ _ => mem_univ _)]
  have hshift (a : ZMod p) :
      ((zeros p).filter fun σ => f σ = 0).card =
        ((zeros p).filter fun σ => f σ = a).card := by
    apply card_equiv (Equiv.mulLeft (Equiv.addRight a))
    intro σ
    have hs : score (Equiv.mulLeft (Equiv.addRight a) σ) = score σ := by
      change ∑ i : ZMod p, wt i * (σ i + a) = ∑ i : ZMod p, wt i * σ i
      simp only [mul_add, sum_add_distrib, ← sum_mul, weight_zero ho, zero_mul, add_zero]
    have hf : f (Equiv.mulLeft (Equiv.addRight a) σ) = f σ + a := rfl
    simp only [zeros, mem_filter, mem_univ, true_and, hs, hf, add_eq_right]
  simp_rw [← hshift]
  simp [ZMod.card]

private theorem scaled (t : ZMod p) (ht : t ≠ 0) :
    ∑ σ : Perm (ZMod p), ZMod.stdAddChar (t * score σ) = amp p := by
  let e := Equiv.mulLeft (Equiv.mulLeft₀ t ht)
  have hs (σ : Perm (ZMod p)) : score (e σ) = t * score σ := by
    change ∑ i : ZMod p, wt i * (t * σ i) = t * ∑ i : ZMod p, wt i * σ i
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [← hs]
  exact Equiv.sum_comp e (fun σ => ZMod.stdAddChar (score σ))

private theorem avg (p : ℕ) [Fact p.Prime] :
    (p : ℂ) * ((zeros p).card : ℂ) = (p.factorial : ℂ) + (p - 1 : ℂ) * amp p := by
  let F := fun (t : ZMod p) (σ : Perm (ZMod p)) => ZMod.stdAddChar (t * score σ)
  calc
    _ = ∑ σ : Perm (ZMod p), ∑ t : ZMod p, F t σ := by
      simp only [F, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card,
        apply_ite Nat.cast, Nat.cast_zero]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = ∑ t : ZMod p, ∑ σ : Perm (ZMod p), F t σ := sum_comm
    _ = _ := by
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
      congr 1
      · simp [F, Fintype.card_perm, ZMod.card]
      · rw [sum_congr rfl (g := fun _ => amp p) (fun t ht => scaled t (mem_erase.mp ht).1),
          sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
          Nat.cast_sub (Fact.out : Nat.Prime p).one_le, Nat.cast_one]

private theorem count_eq (n : ℤ) (h : amp p = 2 * (p : ℂ) * (n : ℂ)) :
    ((zeros p).card : ℤ) = ((p - 1).factorial : ℤ) + 2 * ((p : ℤ) - 1) * n := by
  have hp := (Fact.out : Nat.Prime p).ne_zero
  have h' := avg p
  rw [h, ← Nat.mul_factorial_pred hp, Nat.cast_mul] at h'
  have he : ((zeros p).card : ℂ) = ((p - 1).factorial : ℂ) + 2 * ((p : ℂ) - 1) * n := by
    apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp)
    rw [h']
    ring
  exact_mod_cast he

theorem wilson (ho : Odd p) (n : ℤ) (h : amp p = 2 * (p : ℂ) * (n : ℂ)) :
    (-2*n) ≡ (1 : ℤ) [ZMOD (p : ℤ)] := by
  have he := congrArg (fun a : ℤ => (a : ZMod p)) (count_eq n h)
  have hz : ((zeros p).card : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (zeros_dvd ho)
  push_cast at he
  rw [hz, ZMod.wilsons_lemma p, ZMod.natCast_self] at he
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  linear_combination -he

end OrthoP
