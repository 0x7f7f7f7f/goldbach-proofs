import Conjectures.GaussianBeal.CubeSevenLarge.Height
import Conjectures.GaussianBeal.CubeSevenSeven.Cross

noncomputable section
namespace G377
open GaussianBealOdd
open Real SeventeenThreeHighMaster GaussDSharp GaussCross

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem limits {A U V : ℝ} (huv : U ≤ V) (h : XView A U V)
    (d : Estimate G377D.rB (rC 7) (d2 7) (19/110) U V) :
    log U < 98*log 2 ∧ log V < 137*log 2 := by
  have de : Estimate 0.02979 0.0702 0.367 (19/110) U V := by
    simpa only [G377D.rB, rC, d2, if_neg (by decide : ¬ 13 ≤ (7:ℕ)),
      if_neg (by decide : ¬ 11 ≤ (7:ℕ))] using d
  by_cases f : log U + 12*log 2 ≤ log V
  · have c := h.flip.cap137 f
    have b := de.far h.hu h.hv 6 (by norm_num; exact f)
    norm_num [Charge] at b
    exact ⟨by linarith only [b,c,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9],c⟩
  · have b := de.uniform h.hu huv
    unfold Charge at b
    constructor <;> linarith only [b,f,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound {a b c : G} (s : Solution a b c 3 7 7) (le : N b ^ 7 ≤ N c ^ 7) :
    N b ^ 7 < 2^98 ∧ N c ^ 7 < 2^137 := by
  have free : Free 7 7 := by
    intro x y z
    exact GCLHeight.area (a:=x) (b:=y) (c:=z) (m:=7) (z:=7) le_rfl le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have h' : ∃ A : ℝ, XView A (gN b^7 : ℕ) (gN c^7 : ℕ) := by
    by_cases hb : 2 ∣ gN b
    · have h := not_two_dvd_both s.bc hb
      have f := Dual.swapPair s
      have t := G377X.observed7 (-a) c b 7 7 le_rfl le_rfl (by decide)
        f.ha f.hb f.hc f.ab f.ac f.bc f.eqn h
      exact ⟨_, t.flip⟩
    · exact ⟨_, G377X.observed7 a b c 7 7 le_rfl le_rfl (by decide)
        s.ha s.hb s.hc s.ab s.ac s.bc s.eqn hb⟩
  obtain ⟨A,h⟩ := h'
  have d := G377D.measured a b c 7 7 le_rfl le_rfl (by decide)
    s.ha s.hb s.hc s.ab s.ac s.bc s.eqn free
  have hle : gN b ^ 7 ≤ gN c ^ 7 := le
  obtain ⟨f,g⟩ := limits (by exact_mod_cast hle) h d
  exact ⟨DualHeight.logBound h.hu (by simpa only [gN, N, Nat.cast_ofNat] using f),
    DualHeight.logBound h.hv (by simpa only [gN, N, Nat.cast_ofNat] using g)⟩

end G377
end
