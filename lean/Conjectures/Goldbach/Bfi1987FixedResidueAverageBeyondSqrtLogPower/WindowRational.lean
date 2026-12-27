import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowStride
-- SPDX-License-Identifier: Apache-2.0

/- A common small denominator for many rows of the order-three dual. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]

lemma fraction_relation {x y u : ZMod N} (h : x-y=u) :
    near (fraction y - fraction x + fraction u) 0 := by
  have h₀ : (((y.val:ℤ) - x.val + u.val : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← h]; abel
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
  have hz' := congrArg (Int.cast : ℤ → ℝ) hz
  push_cast at hz'
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨z,?_⟩
  rw [fraction,fraction,fraction,← sub_div,← add_div,hz',mul_div_cancel_left₀ _ hn,sub_self,abs_zero]

lemma window_difference {x y w : ZMod N} {a d : ℕ} {b e : ℝ}
    (h₁ : near (a*fraction x-b) e) (h₂ : near ((a+d:ℕ)*fraction y-b) e)
    (hw : x - y = w) : near (d*fraction x + (a+d:ℝ)*(-fraction w)) (e+e) := by
  have ht := (h₂.sub h₁).sub (near_mul_nat (fraction_relation hw) (a+d))
  rw [mul_zero,add_zero] at ht
  convert ht using 1
  push_cast
  ring

lemma pick_long_stride {A : ℕ} {E : ℝ} (he : 16 ≤ E) (hA : E^200 ≤ A) :
    ∃ R : ℕ, 0 < R ∧ E^25*R ≤ A ∧ (A:ℝ) ≤ E^26*R := by
  have he0 : 0 < E := by linarith
  let R := ⌊(A:ℝ)/E^25⌋₊
  have hr : 1 ≤ R := Nat.le_floor ((one_le_div (by positivity)).mpr
    ((absorb_pow he (by decide)).trans hA))
  refine ⟨R,hr,(le_div_iff₀' (by positivity)).mp (Nat.floor_le (by positivity)),?_⟩
  have h₁ : (A:ℝ)/E^25 < R+1 := Nat.lt_floor_add_one _
  have h₂ : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h₃ : (A:ℝ)/E^25 ≤ E*R := by nlinarith only [h₁,h₂,he]
  exact ((div_le_iff₀ (by positivity)).mp h₃).trans_eq (by ring)

lemma rational_rows {D E B : ℝ} {A : ℕ} (hd : 16 ≤ D)
    (hDE : D^100 ≤ E) (hA : E^200 ≤ A) (hB : (A:ℝ) ≤ B)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {P : ℕ → Prop} (hp : ∀ a, P a → A ≤ a ∧ a < 2*A) (hm : many A D P)
    {t : ZMod N} {k : ℕ → ZMod N} {b : ℝ}
    (hc : ∀ a, P a → 1/D ≤ ‖coeff (delta (a • t) f) (k a)‖)
    (hw : ∀ a, P a → near (a*fraction (k a)-b) (D/B)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ E^31 ∧
      many A E (fun a => P a ∧ near (q*fraction (k a)) (E^124/(A*B:ℝ))) := by
  have hD : 0 < D := by linarith
  have hDE1 : D ≤ E := (le_self_pow₀ (by linarith only [hd]) (by norm_num)).trans hDE
  have hE : 16 ≤ E := hd.trans hDE1
  have hE0 : 0 < E := by linarith
  have hA0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) hA
  have hB0 := hA0.trans_le hB
  have heA : E ≤ A := (le_self_pow₀ (show 1 ≤ E by linarith) (by norm_num : 200 ≠ 0)).trans hA
  have h6 : D^6*↑(1:ℕ) ≤ (A:ℝ) := by
    rw [Nat.cast_one,mul_one]; exact (absorb_pow hd (by decide)).trans (hDE.trans heA)
  obtain ⟨h,hh,hh',u,hm'⟩ := window_stride hd (R:=1) Nat.one_pos h6 hf hp hm hc
  have hhE : (h:ℝ) ≤ E := hh'.trans (by rw [Nat.cast_one,mul_one]; exact (absorb_pow hd (by decide)).trans hDE)
  obtain ⟨R,hR,hR1,hR2⟩ := pick_long_stride hE hA
  have h60 : (D^10)^6 ≤ E := by rw [← pow_mul]; exact (absorb_pow hd (by decide)).trans hDE
  have he25 : E ≤ E^25 := le_self_pow₀ (by linarith) (by norm_num)
  have h10 : 16 ≤ D^10 := hd.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hR60 : (D^10)^6*R ≤ A :=
    (mul_le_mul_of_nonneg_right (h60.trans he25) (Nat.cast_nonneg _)).trans hR1
  have hfrac : 1/D^10 ≤ 1/D := one_div_le_one_div_of_le hD (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨s,hs,hs',v,hms⟩ := window_stride h10 hR hR60 hf
    (fun a ha => hp a ha.1.1) hm' (k:=k) (t:=t)
    (fun a ha => hfrac.trans (hc a ha.1.1))
  rw [← pow_mul,show 10*10=100 by rfl] at hms
  have hms := hms.weaken (by positivity) hDE (fun _ h => h)
  have hsE : E^24*s ≤ (A:ℝ) := by
    calc
      _ ≤ E^24*(E*R) := mul_le_mul_of_nonneg_left
        (hs'.trans (mul_le_mul_of_nonneg_right h60 (by positivity))) (by positivity)
      _ = E^25*R := by ring
      _ ≤ _ := hR1
  have hsE' : (A:ℝ) ≤ E^26*s := hR2.trans (by gcongr)
  have hmain : D/B+D/B ≤ E/B := by
    rw [← add_div,← two_mul]
    exact div_le_div_of_nonneg_right (by
      have ht := absorb_const hd (by norm_num : (2:ℝ) ≤ 256) (by decide : 1+2 ≤ 100)
      simpa only [pow_one] using ht.trans hDE) hB0.le
  obtain ⟨m,hm0,hmE,l,c,hl⟩ := window_pair (f:=fun a => fraction (k a))
    (u:=-fraction u) (v:=-fraction v) hE hA hB hh hhE hsE hsE' hms
    (fun a ha => hp a ha.1.1.1.1)
    (fun a ha => (window_difference (hw a ha.1.1.1.1) (hw _ ha.1.1.1.2) ha.1.1.2).mono hmain)
    (fun a ha => (window_difference (hw a ha.1.1.1.1) (hw _ ha.1.2.1.1) ha.2).mono hmain)
  obtain ⟨q,hq,hq',hqf⟩ := affine_to_rational hE hA hB hm0 hmE hms
    (fun a ha => hp a ha.1.1.1.1) (b:=b)
    (fun a ha => (hw _ ha.1.1.1.1).mono
      (div_le_div_of_nonneg_right hDE1 hB0.le)) hl
  exact ⟨q,hq,hq',hms.weaken hE0 le_rfl (fun a ha => ⟨ha.1.1.1.1,hqf a ha⟩)⟩

end Conjectures.Goldbach.Maynard11over21.Single
