import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Energy
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Spend
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Push

-- We use the centered energy estimate and residue conventions of allezgavin
-- in S24, and the radical sum of roadtoagi in Sun24TargetFourierDropAndRadical.
open Finset S24
open scoped Classical
namespace HalfSun

private lemma rho_total {q : ℕ} (hq : 0 < q) :
    (∑ n ∈ range q, (rho q n : ℝ)) = (q:ℝ)^2 := by
  let f (z : ℕ × ℕ) := F0 z.1 z.2 % q
  let U := range q ×ˢ range q
  have hm : Set.MapsTo f U (range q) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
  have h := card_eq_sum_card_fiberwise hm
  unfold U at h
  rw [card_product, card_range] at h
  rw [← Nat.cast_sum, ← Nat.cast_pow]
  apply congrArg (Nat.cast : ℕ → ℝ)
  rw [sq, h]
  exact sum_congr rfl fun n hn => by
    unfold rho
    rw [Nat.mod_eq_of_lt (mem_range.mp hn)]

private lemma rho_energy {q : ℕ} (hq : 0 < q) {A : ℝ}
    (hr : ∀ n, (rho q n:ℝ) ≤ A) :
    energy (range q ×ˢ range q) q ≤ A * (q:ℝ)^2 := by
  unfold energy
  rw [← rho_total hq, mul_sum]
  refine sum_le_sum fun n _ => ?_
  change (rho q n:ℝ)^2 ≤ _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hr n) (by positivity)

private lemma raw_per {q : ℕ} [NeZero q] {A : ℝ} (B : Finset (ℕ×ℕ))
    (hr : ∀ n, (rho q n:ℝ) ≤ A * q^2 / xvRad q) :
    cash q (boxes B) ≤ 2 * energy B q +
      2 * (B.card:ℝ)^2 * A * (1 / (xvRad q:ℝ)) := by
  have he : cash q (boxes B) = powerV q B := by
    rw [cash_eq, boxes, mass, ← xvSum_range q (fun x => ‖raw q B x‖^2)]
    exact sum_congr rfl fun n hn => by
      unfold raw
      rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]
  rw [he]
  refine (power_est B q).trans (add_le_add le_rfl ?_)
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine (mul_le_mul_of_nonneg_left (rho_energy (NeZero.pos q) hr)
    (show 0 ≤ 2 * ((B.card:ℝ) / (q:ℝ)^2)^2 by positivity)).trans_eq ?_
  field_simp

private lemma raw_sum {Q L : ℕ} {A : ℝ} (hA : 0 < A) (B : Finset (ℕ×ℕ))
    (hr : ∀ q ∈ Icc 1 Q, q.Coprime L → ∀ n, (rho q n:ℝ) ≤ A * q^2 / xvRad q) :
    spend Q L (boxes B) ≤ 2 * (∑ q ∈ Icc 1 Q, energy B q) +
      2 * (B.card:ℝ)^2 * A * (∑ q ∈ Icc 1 Q, 1 / (xvRad q:ℝ)) := by
  rw [spend, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  let : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  split
  · rename_i hc
    exact raw_per B (hr q hq hc)
  · unfold energy
    positivity

private lemma uncentered (B : Finset (ℕ×ℕ)) (q : ℕ) :
    energy B q = ∑ n ∈ range q,
      ‖∑ z ∈ B, if F0 z.1 z.2 % q = n then (1:ℂ) else 0‖^2 := by
  unfold energy occur
  apply sum_congr rfl
  intro n hn
  rw [Nat.mod_eq_of_lt (mem_range.mp hn), sum_boole, Complex.norm_natCast]

private lemma raw_total {E C R X Z Y T : ℝ} (he : 0 < E) (hc : 0 < C) (hr : 0 < R)
    (hx : 1 ≤ X) (hz : 1 ≤ Z) (ht : Y^4 ≤ T) :
    2 * (E * Z * T) + 2*(4*Y^2)^2 * (C*X)*(R*X) ≤
      (2*E + 32*C*R) * (X*X) * Z * T := by
  have hx' := one_le_mul_of_one_le_of_one_le hx hx
  have ht' : 0 ≤ T := (by positivity : 0 ≤ Y^4).trans ht
  have h₁ := le_mul_of_one_le_right (show 0 ≤ 2 * (E*Z*T) by positivity) hx'
  have h₂ := mul_le_mul_of_nonneg_left (ht.trans (le_mul_of_one_le_left ht' hz))
    (show 0 ≤ 32*C*R*(X*X) by positivity)
  linarith only [h₁,h₂]

theorem raw_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q L Y : ℕ) (B : Finset (ℕ×ℕ)),
    1 ≤ Q → 6*577 ∣ L → 1 ≤ Y → B ⊆ range (Y+1) ×ˢ range (Y+1) →
    spend Q L (boxes B) ≤ C * (Q:ℝ)^ε * (Y:ℝ)^ε * ((Q:ℝ)*Y^2+(Y:ℝ)^4) := by
  have hd : 0 < ε/2 := by positivity
  obtain ⟨E,hE,he⟩ := box_energy ε hε
  obtain ⟨C,hC,hp⟩ := push (ε/2) hd
  obtain ⟨R,hR,hr⟩ := Conjectures.Oeis.Sun24TargetFourierDropAndRadical.2.2 (ε/2) hd
  refine ⟨2*E + 32*C*R, by positivity, ?_⟩
  intro Q L Y B hQ hL hY hB
  have hs := hr Q hQ
  change (∑ q ∈ Icc 1 Q, 1 / (xvRad q:ℝ)) ≤ R * (Q:ℝ)^(ε/2) at hs
  have hb : (∑ q ∈ Icc 1 Q, energy B q) ≤ E * (Y:ℝ)^ε * ((Q:ℝ)*Y^2+(Y:ℝ)^4) := by
    simp_rw [uncentered]
    exact he Q Y B hY hB
  have hcard : (B.card : ℝ) ≤ 4*(Y:ℝ)^2 := by
    have hh := card_le_card hB
    rw [card_product,card_range] at hh
    exact_mod_cast (hh.trans (show (Y+1)*(Y+1) ≤ 4*Y^2 by nlinarith))
  have hm (q : ℕ) (hq : q ∈ Icc 1 Q) (hc : q.Coprime L) (n : ℕ) :
      (rho q n:ℝ) ≤ C*(Q:ℝ)^(ε/2)*q^2/xvRad q := by
    let : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    refine ((hp q (hc.of_dvd_right hL)).1 n).trans ?_
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (q:ℝ))
      (show (q:ℝ) ≤ Q by exact_mod_cast (mem_Icc.mp hq).2) hd.le
    gcongr
  have hX : 1 ≤ (Q:ℝ)^(ε/2) := Real.one_le_rpow (by exact_mod_cast hQ) hd.le
  have hZ : 1 ≤ (Y:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hY) hε.le
  refine (raw_sum (show 0 < C*(Q:ℝ)^(ε/2) by positivity) B hm).trans ?_
  calc
    _ ≤ 2 * (E * (Y:ℝ)^ε * ((Q:ℝ)*Y^2+(Y:ℝ)^4)) +
        2*(4*(Y:ℝ)^2)^2 * (C*(Q:ℝ)^(ε/2))*(R*(Q:ℝ)^(ε/2)) := by gcongr
    _ ≤ _ := by
      have hpow : (Q:ℝ)^ε = (Q:ℝ)^(ε/2) * (Q:ℝ)^(ε/2) := by
        rw [← Real.rpow_add (by positivity : 0 < (Q:ℝ)), add_halves]
      rw [hpow]
      exact raw_total hE hC hR hX hZ (le_add_of_nonneg_left (by positivity))

end HalfSun
