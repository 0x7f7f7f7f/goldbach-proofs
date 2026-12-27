import Conjectures.Goldbach.RoughShiftExceptionalSet.Part003
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part032

/-! 固定频率的公分母 b。所有包含 b 的严格倍数层在正负抵消后消失。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset ArithmeticFunction
noncomputable section

def signal (b d : ℕ) : ℝ := if b ∣ d then 1 / (d:ℝ) else 0
def mode (b : ℕ) : ℝ := (moebius b:ℝ) / (b.totient:ℝ)

theorem factors_test {b : ℕ} {S T : Finset ℕ} (hs : PrimeSet S)
    (h : b ∣ den S) (ht : T ⊆ S) :
    (∏ p ∈ S \ T, if p ∣ b then (0:ℝ) else 1) = if b ∣ den T then 1 else 0 := by
  have hq : Squarefree b := Squarefree.squarefree_of_dvd h hs.squarefree
  have hb := (Nat.pos_of_dvd_of_pos h hs.pos).ne'
  have hsub : b.primeFactors ⊆ S :=
    hs.factors ▸ Nat.primeFactors_mono h hs.pos.ne'
  split
  · rename_i hd
    apply prod_eq_one
    intro p hp
    refine ite_eq_right ?_
    intro hpb
    have hm : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hs p (mem_sdiff.mp hp).1,hpb,hb⟩
    have hm' := Nat.primeFactors_mono hd (hs.mono ht).pos.ne' hm
    rw [(hs.mono ht).factors] at hm'
    exact (mem_sdiff.mp hp).2 hm'
  · rename_i hn
    have hnot : ¬ b.primeFactors ⊆ T := by
      intro hst
      have he : den b.primeFactors = b := Nat.prod_primeFactors_of_squarefree hq
      exact hn (he ▸ den_dvd hst)
    obtain ⟨p,hp,hp'⟩ := not_subset.mp hnot
    apply prod_eq_zero (mem_sdiff.mpr ⟨hsub hp,hp'⟩)
    exact ite_eq_left (Nat.mem_primeFactors.mp hp).2.1

theorem signal_cancel (b : ℕ) {S : Finset ℕ} (hs : PrimeSet S) :
    (∑ T ∈ S.powerset, if b ∣ den T then (-1:ℝ)^T.card else 0) =
      if b = den S then (-1:ℝ)^S.card else 0 := by
  by_cases hb : b ∣ den S
  · have he : (∑ T ∈ S.powerset, if b ∣ den T then (-1:ℝ)^T.card else 0) =
        ∏ p ∈ S, (-1 + (if p ∣ b then (0:ℝ) else 1)) := by
      rw [prod_add (fun _ => (-1:ℝ)) (fun p => if p ∣ b then (0:ℝ) else 1)]
      refine sum_congr rfl fun T ht => ?_
      rw [prod_const,factors_test hs hb (mem_powerset.mp ht)]
      split <;> simp
    rw [he]
    split
    · rename_i eq
      subst b
      have h₁ (p : ℕ) (hp : p ∈ S) : -1 + (if p ∣ den S then (0:ℝ) else 1) = -1 :=
        by rw [ite_eq_left (show p ∣ den S from dvd_prod_of_mem id hp),add_zero]
      rw [prod_congr rfl h₁,prod_const]
    · rename_i hne
      have hn : ¬ ∀ p ∈ S, p ∣ b := by
        intro hall
        have hq := Squarefree.squarefree_of_dvd hb hs.squarefree
        have hsub : S ⊆ b.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨hs p hp,hall p hp,(Nat.pos_of_dvd_of_pos hb hs.pos).ne'⟩
        have he : den b.primeFactors = b := Nat.prod_primeFactors_of_squarefree hq
        have hd := den_dvd hsub
        rw [he] at hd
        exact hne (Nat.dvd_antisymm hb hd)
      push Not at hn
      obtain ⟨p,hp,hnp⟩ := hn
      apply prod_eq_zero hp
      simp [hnp]
  · rw [ite_eq_right (show b ≠ den S from fun e => hb (dvd_of_eq e))]
    exact sum_eq_zero fun T ht =>
      ite_eq_right (fun h => hb (h.trans (den_dvd (mem_powerset.mp ht))))

theorem signal_layer (b : ℕ) {S : Finset ℕ} (hs : PrimeSet S) :
    ∑ T ∈ S.powerset, rWeight S T * signal b (den T) =
      if b = den S then mode b else 0 := by
  have e : ∑ T ∈ S.powerset, rWeight S T * signal b (den T) =
      (∑ T ∈ S.powerset, if b ∣ den T then (-1:ℝ)^T.card else 0) / (den S).totient := by
    rw [sum_div]
    refine sum_congr rfl fun T ht => ?_
    have h : (0:ℝ) < den T := Nat.cast_pos.mpr (hs.mono (mem_powerset.mp ht)).pos
    unfold rWeight signal
    split
    · field_simp
    · simp
  rw [e,signal_cancel b hs]
  split
  · rename_i e'
    subst b
    unfold mode
    rw [hs.mu]
    push_cast
    rfl
  · rw [zero_div]

theorem resonance {D b : ℕ} (hb : 0 < b) :
    rEval D (signal b) = if b ≤ D then mode b else 0 := by
  have e : rEval D (signal b) = ∑ S ∈ rIndex D, if b = den S then mode b else 0 :=
    sum_congr rfl fun S hs => signal_layer b (rIndex_iff.mp hs).1
  rw [e]
  by_cases h : b ≤ D ∧ Squarefree b
  · have hb' : den b.primeFactors = b := Nat.prod_primeFactors_of_squarefree h.2
    have hm : b.primeFactors ∈ rIndex D := rIndex_iff.mpr
      ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,hb'.trans_le h.1⟩
    rw [sum_eq_single_of_mem _ hm,ite_eq_left h.1,ite_eq_left hb'.symm]
    intro S hs hne
    exact ite_eq_right (fun he => hne ((rIndex_iff.mp hs).1.factors.symm.trans
      (congrArg Nat.primeFactors he.symm)))
  · have hz : ∀ S ∈ rIndex D, (if b = den S then mode b else 0) = 0 := by
      intro S hs
      apply ite_eq_right
      intro he
      subst b
      exact h ⟨(rIndex_iff.mp hs).2,(rIndex_iff.mp hs).1.squarefree⟩
    rw [sum_eq_zero hz]
    split
    · rename_i hle
      have hn : ¬Squarefree b := fun hs => h ⟨hle,hs⟩
      simp [mode,moebius_eq_zero_of_not_squarefree hn]
    · rfl

end
end ExceptionalSetResearch.RoughShift

/-! 逐个除数在有理小弧上的一致余项。 -/

namespace ExceptionalSetResearch.RoughShift
open Real
noncomputable section

theorem inverse_exp_error {z : ℂ} (hz : z ≠ 0) (hs : ‖z‖ ≤ 1/2) :
    ‖(1 - Complex.exp (-z))⁻¹ - z⁻¹‖ ≤ 2 := by
  let u := 1 - Complex.exp (-z)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h₁ : ‖z-u‖ ≤ ‖z‖^2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := -z)
      (by rw [norm_neg]; linarith only [hs])
    rw [norm_neg,show Complex.exp (-z) - 1 - -z = z-u by unfold u; ring] at h
    exact h
  have h₂ : ‖z‖/2 ≤ ‖u‖ := by
    linarith only [norm_sub_norm_le z u,h₁,mul_le_mul_of_nonneg_left hs hn.le]
  have hp : 0 < ‖u‖ := by linarith only [h₂,hn]
  have hu := norm_pos_iff.mp hp
  change ‖u⁻¹-z⁻¹‖ ≤ 2
  rw [show u⁻¹-z⁻¹ = (z-u)/(u*z) by field_simp,norm_div,norm_mul,
    div_le_iff₀ (mul_pos hp hn)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hn.le]

theorem off_center_error {m b : ℕ} {z : ℂ} (hb : 0 < b) (hm : ¬ b ∣ m)
    (hs : ‖z‖ ≤ (1/2)/(b:ℝ)) :
    ‖(1 - rationalWave m b * Complex.exp (-z))⁻¹‖ ≤ (b:ℝ) := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have h₁ : ‖z‖ ≤ 1 := hs.trans ((div_le_iff₀ hb').mpr
    (by have h : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr hb
        linarith))
  let w := rationalWave m b
  have h₂ : ‖w*Complex.exp (-z)-w‖ ≤ 2*‖z‖ := by
    rw [← mul_sub_one,norm_mul,rational_norm,one_mul]
    simpa only [norm_neg] using Complex.norm_exp_sub_one_le (x := -z) (by simpa using h₁)
  have h₄ := norm_sub_le (w-w*Complex.exp (-z)) (1-w*Complex.exp (-z))
  rw [sub_sub_sub_cancel_right,norm_sub_rev w (w*Complex.exp (-z))] at h₄
  rw [norm_inv]
  apply inv_le_of_inv_le₀ hb'
  rw [← one_div]
  have h₅ := wave_separation hb hm
  change 4/(b:ℝ) ≤ ‖w-1‖ at h₅
  rw [show 4/(b:ℝ) = 4*(1/b) by ring] at h₅
  rw [show (1/2)/(b:ℝ) = (1/b)/2 by ring] at hs
  linarith only [h₄,h₅,h₂,hs,norm_nonneg z]

theorem geometric_error {X a b d : ℕ} {β : ℝ} (hx : 0 < X) (h : Arc X a b β)
    (hr : 2*(1+4*π) ≤ root4 X) (hp : 0 < d) (hd : d ≤ depth X) :
    ‖geometric X d (β+(a:ℝ)/b) - (signal b d:ℂ)/pole X β‖ ≤ 2*sqrt X := by
  have hs := arc_small hx h hr hd
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast h.pos
  have h₁ : 1 ≤ sqrt X := hb.trans h.small
  rw [geometric,damp_phase,damp,neg_mul,signal]
  split_ifs with hc
  · rw [wave_trivial h.pos (dvd_mul_of_dvd_right hc a),one_mul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_natCast,div_div,one_div]
    have hz : pole X β ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by positivity : 0 < (X:ℝ)⁻¹) (pole_lower X β))
    have hu : ‖(d:ℂ)*pole X β‖ ≤ 1/2 :=
      hs.trans (div_le_self (by norm_num) hb)
    exact (inverse_exp_error (mul_ne_zero (by exact_mod_cast hp.ne') hz) hu).trans
      (by linarith only [h₁])
  · have hm : ¬ b ∣ a*d := fun he => hc (h.cop.symm.dvd_of_dvd_mul_left he)
    rw [Complex.ofReal_zero,zero_div,sub_zero]
    exact (off_center_error h.pos hm hs).trans (by linarith only [h.small,h₁])

end
end ExceptionalSetResearch.RoughShift
