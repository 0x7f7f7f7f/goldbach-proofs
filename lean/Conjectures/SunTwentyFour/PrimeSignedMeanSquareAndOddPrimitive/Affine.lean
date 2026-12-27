import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

open Finset S24
open scoped Classical
namespace OP
/- The character orthogonality step follows allezgavin's S24.wav_orthogonal
   in Sun24ExceptionalSet11Part16.Averaging, directly over ZMod. -/
private lemma aff_cross {D T : Type*} [Fintype D] [Fintype T] [DecidableEq T]
    (F : D → T) (a b : D → ℂ) :
    (∑ n, (∑ z ∈ univ.filter (fun z => F z = n), a z) *
      starRingEnd ℂ (∑ z ∈ univ.filter (fun z => F z = n), b z)) =
    ∑ xy ∈ univ.filter (fun xy : D × D => F xy.1 = F xy.2),
      a xy.1 * starRingEnd ℂ (b xy.2) := by
  simp only [map_sum, sum_filter, Fintype.sum_prod_type]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset T))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := (univ : Finset T))]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : F x = F y
  · simp [h, ite_mul]
  · simp [h, Ne.symm h, ite_mul]

private lemma aff_average {p : ℕ} [Fact p.Prime] {D : Type*} [DecidableEq D]
    (s : Finset D) (f : D → ZMod p)
    (h : ∀ r : ZMod p, r ≠ 0 →
      (∑ z ∈ s, ZMod.stdAddChar (r * f z)) = ∑ z ∈ s, ZMod.stdAddChar (f z)) :
    ((p - 1 : ℕ) : ℂ) * (∑ z ∈ s, ZMod.stdAddChar (f z)) =
      -(s.card : ℂ) + (p : ℂ) * ((s.filter (fun z => f z = 0)).card : ℂ) := by
  let g (r : ZMod p) := ∑ z ∈ s, ZMod.stdAddChar (r * f z)
  have hall : ∑ r, g r = (p : ℂ) * ((s.filter (fun z => f z = 0)).card : ℂ) := by
    unfold g
    rw [sum_comm]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_congr rfl
    intro z _
    split <;> simp_all
  have hr : ∑ r ∈ univ.erase (0 : ZMod p), g r =
      ((p - 1 : ℕ) : ℂ) * (∑ z ∈ s, ZMod.stdAddChar (f z)) := by
    rw [sum_congr rfl (fun r hr => h r (mem_erase.mp hr).1), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul]
  rw [sum_erase_eq_sub (mem_univ _), hall] at hr
  rw [← hr]
  simp [g, sub_eq_add_neg, add_comm]

theorem affine :
    (∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p (6 * 577) →
      letI : Fact p.Prime := ⟨hp⟩
      ∀ u v : ZMod p × ZMod p,
        let ep : ZMod p → ℂ := fun x =>
          Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)))
        let Psi : ZMod p → ZMod p × ZMod p → ℂ := fun n w =>
          ∑ z ∈ Finset.univ.filter (fun z : ZMod p × ZMod p =>
            z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 = n), ep (w.1 * z.1 + w.2 * z.2)
        let SAff : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
          Finset.univ.filter (fun xy =>
            xy ≠ ((0, 0), (0, 0)) ∧
            xy.1.1 ^ 4 + (xy.1.2 * (xy.1.1 + 6 * xy.1.2)) ^ 2 =
            xy.2.1 ^ 4 + (xy.2.2 * (xy.2.1 + 6 * xy.2.2)) ^ 2)
        let SHAff : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
          SAff.filter (fun xy =>
            u.1 * xy.1.1 + u.2 * xy.1.2 = v.1 * xy.2.1 + v.2 * xy.2.2)
        ((p - 1 : ℕ) : ℂ) * (∑ n : ZMod p, Psi n u * starRingEnd ℂ (Psi n v)) =
          ((p - 1 : ℕ) : ℂ) - (SAff.card : ℂ) + (p : ℂ) * (SHAff.card : ℂ)) := by
  intro p hp _
  let : Fact p.Prime := ⟨hp⟩
  intro u v
  dsimp only
  let F (x : ZMod p × ZMod p) := x.1 ^ 4 + (x.2 * (x.1 + 6 * x.2)) ^ 2
  let lin (w x : ZMod p × ZMod p) := w.1 * x.1 + w.2 * x.2
  let f (xy : (ZMod p × ZMod p) × (ZMod p × ZMod p)) := lin u xy.1 - lin v xy.2
  let T := univ.filter (fun xy : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    F xy.1 = F xy.2)
  let s := T.erase 0
  have he (x : ZMod p) :
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ))) =
        ZMod.stdAddChar x := by
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    rw [show (x.val : ZMod p) = ((x.val : ℤ) : ZMod p) by simp, ZMod.stdAddChar_coe]
    push_cast
    rw [mul_div_assoc]
  simp_rw [he]
  rw [aff_cross F (fun x => ZMod.stdAddChar (lin u x)) (fun x => ZMod.stdAddChar (lin v x))]
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  have h0 : (0 : (ZMod p × ZMod p) × (ZMod p × ZMod p)) ∈ T := by simp [T]
  have hzero : f 0 = 0 := by simp [f, lin]
  have hs : s = univ.filter (fun xy : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      xy ≠ ((0, 0), (0, 0)) ∧ F xy.1 = F xy.2) := by
    ext xy
    simp [s, T]
    exact fun _ => Iff.rfl
  have hr (r : ZMod p) (hr : r ≠ 0) :
      (∑ z ∈ s, ZMod.stdAddChar (r * f z)) = ∑ z ∈ s, ZMod.stdAddChar (f z) := by
    let scale (a : ZMod p) (z : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
      ((a*z.1.1, a*z.1.2), (a*z.2.1, a*z.2.2))
    have hm (a : ZMod p) (ha : a ≠ 0) (z) (hz : z ∈ s) : scale a z ∈ s := by
      simp only [s, T, mem_erase, mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨?_, ?_⟩
      · simpa [scale, Prod.ext_iff, ha] using hz.1
      · have hf (x : ZMod p × ZMod p) : F (a*x.1, a*x.2) = a^4 * F x := by
          unfold F
          ring
        change F (a*z.1.1, a*z.1.2) = F (a*z.2.1, a*z.2.2)
        rw [hf, hf, hz.2]
    refine sum_bij' (fun z _ => scale r z) (fun z _ => scale r⁻¹ z)
      (fun z hz => hm r hr z hz) (fun z hz => hm _ (inv_ne_zero hr) z hz) ?_ ?_ ?_
    · intro z _
      simp [scale, hr]
    · intro z _
      simp [scale, hr]
    · intro z _
      congr 1
      unfold f lin scale
      ring
  have hsum := aff_average s f hr
  rw [show (∑ z ∈ T, ZMod.stdAddChar (f z)) =
      (∑ z ∈ s, ZMod.stdAddChar (f z)) + 1 by
    rw [← sum_erase_add T _ h0, hzero, AddChar.map_zero_eq_one]]
  rw [mul_add, mul_one, hsum, hs]
  simp only [f, lin, sub_eq_zero, F]
  ring

end OP
