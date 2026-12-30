import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Spend

open Finset S24
open scoped Classical
namespace HalfSun

private theorem turn_mass {q : ℕ} [NeZero q] (u : ℕ) (f : ZMod q → ℂ) :
    mass (turn u f) ≤ mass f := by
  by_cases hu : u.Coprime q
  · have h := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hu)
    have e : ∀ x : ZMod q, (u:ZMod q)^4 * ((u:ZMod q)⁻¹ ^ 4 * x) = x :=
      fun x => by rw [←mul_assoc,←mul_pow,h,one_pow,one_mul]
    unfold mass turn
    simp only [ite_eq_left hu]
    refine le_of_eq (sum_bij' (fun x _ => (u:ZMod q)⁻¹ ^ 4 * x)
      (fun y _ => (u:ZMod q)^4 * y) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => e x) (fun y _ => ?_) (fun _ _ => rfl))
    rw [mul_left_comm,e]
  · simpa [mass,turn,hu] using mass_nn f

private theorem walk_mass {q : ℕ} [NeZero q] (S : Finset ℕ) (f : ZMod q → ℂ) :
    mass (walk S f) ≤ (S.card:ℝ)^2 * mass f := by
  calc
    _ ≤ ∑ x : ZMod q, (S.card:ℝ) * ∑ u ∈ S, ‖turn u f x‖^2 := by
      unfold mass walk
      exact sum_le_sum fun x _ =>
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    _ = (S.card:ℝ) * ∑ u ∈ S, mass (turn u f) := by rw [←mul_sum,sum_comm]; rfl
    _ ≤ (S.card:ℝ) * ∑ _u ∈ S, mass f :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => turn_mass u f) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,sq,mul_assoc]

end HalfSun

open Finset S24
open scoped Classical
namespace HalfSun
theorem walk_spend {R : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 R)
    (B : Finset (ℕ×ℕ)) (Q L : ℕ) :
    spend Q L (walks S B) ≤ (R:ℝ)^2 * spend Q L (boxes B) := by
  have hc : S.card ≤ R := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs
  rw [spend,spend,mul_sum]
  refine sum_le_sum fun q hq => ?_
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  by_cases h : q.Coprime L
  · rw [ite_eq_left h,ite_eq_left h,cash_eq,cash_eq,walks,boxes]
    exact (walk_mass S (raw q B)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hc) 2) (mass_nn _))
  · simp [h]

end HalfSun
