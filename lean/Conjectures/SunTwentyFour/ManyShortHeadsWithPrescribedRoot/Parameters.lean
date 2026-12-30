import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Windows
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Growth
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Sizes

open Filter
namespace Heads
theorem parameters (A D : ℕ) (hd : 40*(3*A+30)+A+10 ≤ D) :
    ∀ᶠ X : ℕ in atTop, ∃ H k T U Z : ℕ, Ready A D X H k T U Z := by
  have large := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop ((1000000 * 4^(2*D) : ℕ) : ℝ))
  filter_upwards [growth A D, eventually_ge_atTop 3, large] with X hg hx hl
  let H := ⌈1 + Real.log (X:ℝ)⌉₊
  let J := H^(A+5)
  let k := Nat.sqrt X / J
  let T := H^(D-1)
  let U := H^(3*A+30)
  let Z := U^10
  have low : 1 + Real.log X ≤ (H:ℝ) := Nat.le_ceil _
  have high : (H:ℝ) ≤ Real.log X + 2 := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log X by
      exact add_nonneg zero_le_one (Real.log_natCast_nonneg X))
    unfold H
    linarith
  have hh : 1000000 * 4^(2*D) ≤ H := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hl.trans ((le_add_of_nonneg_left zero_le_one).trans low)
  have hH : 1 ≤ H := (show 0 < 1000000 * 4^(2*D) by positivity).trans_le hh
  obtain ⟨hz,loc,cut,hk⟩ := hg
  change 10000000000 * H^(2*D+3) ≤ k at hk
  have hbase : H^(2*D+3) ≤ k := (Nat.le_mul_of_pos_left _ (by decide)).trans hk
  have hj : J ≤ k := (Nat.pow_le_pow_right hH (show A+5 ≤ 2*D+3 by omega)).trans hbase
  have hp : 1 ≤ k := (one_le_pow₀ hH).trans hj
  have hw : Nat.sqrt X ≤ 2*J*k := by
    calc
      _ ≤ J*(k+1) := (Nat.lt_mul_div_succ (Nat.sqrt X) (pow_pos hH (A+5))).le
      _ ≤ J*(2*k) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hwin : Nat.sqrt X / k ≤ 2*J :=
    le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hw) hp
  have hs : Nat.sqrt X ≤ 2*k^2 := hw.trans (by rw [sq, ← mul_assoc]; gcongr)
  have ht : Z^4 ≤ T := by
    unfold Z U T
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hH (by omega)
  have hm : T ≤ k := (Nat.pow_le_pow_right hH (show D-1 ≤ 2*D+3 by omega)).trans hbase
  exact ⟨H,k,T,U,Z,hx,hH,hp,low,Nat.div_mul_le_self _ _,hwin,
    Nat.pow_le_pow_right hH (by omega),one_le_pow₀ hH,rfl,hz,ht,hm,loc,cut,rfl,
    by omega, sizes D H X k T hh (by omega) rfl hk high hs⟩

end Heads
