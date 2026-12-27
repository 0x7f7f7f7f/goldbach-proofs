import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowRational
-- SPDX-License-Identifier: Apache-2.0

/- Use the linear test and the energy of short progressions from
Ogp02GowersLong with the new two-scale frequency test. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]

def majorEnergy (H Q : ℕ) (f : ZMod N → ℂ) (y : ZMod N) :=
  ∑ q ∈ Icc 1 Q, energy H q (delta y f)

lemma majorEnergy_nonneg (H Q : ℕ) (f : ZMod N → ℂ) (y : ZMod N) :
    0 ≤ majorEnergy H Q f y := sum_nonneg (fun _ _ => energy_nonneg ..)

lemma majorEnergy_le (H Q : ℕ) {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (y : ZMod N) : majorEnergy H Q f y ≤ Q := by
  have h := sum_le_sum (s:=Icc 1 Q) (fun q _ => energy_one H q (delta_one hf y))
  simpa [majorEnergy,Nat.card_Icc] using h

lemma majorEnergy_atom {H Q q : ℕ} {E e : ℝ}
    (hE : 16 ≤ E) (he : 0 ≤ e) (heH : 32*e*H ≤ 1)
    (hh : 0 < H) (hq : 0 < q) (hq' : q ≤ Q)
    {f : ZMod N → ℂ} {y k : ZMod N}
    (hc : 1/E ≤ ‖coeff (delta y f) k‖) (hn : near (q*fraction k) e) :
    1/E^3 ≤ majorEnergy H Q f y := by
  have hE0 : 0 < E := by linarith
  calc
    _ ≤ ((1/E)/2)^2 := by
      rw [div_div,div_pow,one_pow,one_div_le_one_div (by positivity) (by positivity)]
      have hh' : 4 ≤ E := by linarith
      linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg E)]
    _ ≤ (‖coeff (delta y f) k‖/2)^2 := by gcongr
    _ ≤ energy H q (delta y f) := energy_atom hh he heH hn
    _ ≤ _ := single_le_sum (f:=fun q => energy H q (delta y f))
      (fun q _ => energy_nonneg ..) (mem_Icc.mpr ⟨hq,hq'⟩)

lemma large_window_test {A B : ℕ} {D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < D) {V : ℕ → ZMod N → ℂ} (hV : ∀ a x, ‖V a x‖ ≤ 1)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1)
    (hm : 1/D ≤ bi A B 2 V β) :
    ∃ (P : ℕ → Prop) (k : ℕ → ZMod N) (ψ : ℝ),
      (∀ a, P a → mark A a) ∧ many A (8*D^2) P ∧
      (∀ a, P a → 1/(8*D^2) ≤ ‖coeff (V a) (k a)‖) ∧
      (∀ a, P a → near (a*fraction (k a)-ψ) (8*D^2/B)) := by
  obtain ⟨k,ψ,P,j,hp,hc,hwin,hs⟩ := select_test hA hB hV hd hβ hm
  have hcut : 1/(8*D^2) ≤ 1/(4*D^2) := by gcongr; norm_num
  refine ⟨P,k,ψ,hp,?_,(fun a ha => hcut.trans (hc a ha)),?_⟩
  · refine (hcut.trans hs).trans (expect_le_expect ?_)
    intro a _
    by_cases ha : P a
    · rw [ite_eq_left ha]
      exact av_one (fun x _ => bound_mul (hV a x) (by rw [wave,ite_eq_left ha,character_norm]))
    · simp [wave,ha]
  intro a ha
  have ha0 : (0:ℝ) < a := by exact_mod_cast hA.trans_le (hp a ha).2.1
  have ha2 : (a:ℝ) ≤ 2*A := by exact_mod_cast (hp a ha).2.2.le
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  refine ⟨j a,?_⟩
  rw [show (a:ℝ)*fraction (k a)-ψ-j a =
    a*(fraction (k a)-((j a:ℝ)/a+ψ*recip a)) by unfold recip; field_simp; ring,
    abs_mul,abs_of_pos ha0]
  exact (mul_le_mul ha2 (hwin a ha) (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

lemma row_to_energy {A B H Q : ℕ} {D E : ℝ}
    (hd : 16 ≤ D) (hDE : (8*D^2)^100 ≤ E)
    (hA : E^200 ≤ A) (hB : A ≤ B)
    (hh : 0 < H) (heH : 32*(E^124/(A*B:ℝ))*H ≤ 1) (hQ : ⌊E^31⌋₊ ≤ Q)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1) {t : ZMod N}
    (hm : 1/D ≤ bi A B 2 (fun a => delta (a • t) f) β) :
    1/E^4 ≤ meanA A (fun a => majorEnergy H Q f (a • t)) := by
  have hD : 0 < D := by linarith only [hd]
  have hd8 : 16 ≤ 8*D^2 := by nlinarith only [hd]
  have he : 8*D^2 ≤ E := (le_self_pow₀ (by linarith only [hd8]) (by norm_num)).trans hDE
  have hE := hd8.trans he
  have hE0 : 0 < E := by linarith only [hE]
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) hA
  have ha : 0 < A := by exact_mod_cast hA0
  obtain ⟨P,k,ψ,hp,hm',hc,hw⟩ := large_window_test ha (ha.trans_le hB) hD
    (fun a => delta_one hf (a • t)) hβ hm
  obtain ⟨q,hq,hq',hmq⟩ := rational_rows hd8 hDE hA (Nat.cast_le.mpr hB) hf
    (fun a ha => (hp a ha).2) hm' hc hw
  have hqQ := (Nat.le_floor hq').trans hQ
  rw [show 1/E^4=1/E^3*(1/E) by field_simp]
  apply le_trans (mul_le_mul_of_nonneg_left hmq (by positivity))
  rw [mul_expect]
  refine expect_le_expect (fun a _ => ?_)
  split
  next h =>
    rw [ite_eq_left (hp a h.1),mul_one]
    exact majorEnergy_atom hE (by positivity) heH hh hq hqQ
      ((one_div_le_one_div_of_le (by positivity) he).trans (hc a h.1)) h.2
  next =>
    rw [mul_zero]
    split
    · exact majorEnergy_nonneg ..
    · exact le_rfl

end Conjectures.Goldbach.Maynard11over21.Single
