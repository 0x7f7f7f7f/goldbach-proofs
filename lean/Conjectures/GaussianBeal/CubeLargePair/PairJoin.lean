import Conjectures.GaussianBeal.CubeLargePair.PairSector
import Conjectures.GaussianBeal.CubeLargePair.PairBridge
import Conjectures.GaussianBeal.CubeLargePair.PairLimits
import Conjectures.GaussianBeal.CubeLargePair.PairLine
import Conjectures.GaussianBeal.CubeLargePair.PairCut

noncomputable section
namespace DualHeight
open Real SeventeenThreeHighMaster GaussDSharp GaussCross

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma logs {A U V : ℝ} {n : ℕ} (hn : 11 ≤ n) (hu : 1 ≤ U) (huv : U ≤ V)
    (h : XView A U V) (d : Estimate rB (rC n) (d2 n) (19/110) U V) :
    log U < 82*log 2 ∧ log V < 135*log 2 := by
  have ld : Estimate 0.028146 0.0743 (17/50) (19/110) U V := by
    have r : 0.0743 ≤ rC n := by unfold rC; simp only [hn, ite_true]; split <;> norm_num
    have x : d2 n ≤ 17/50 := by unfold d2; simp only [hn, ite_true]; split <;> norm_num
    have rv := mul_le_mul_of_nonneg_right r (log_nonneg (hu.trans huv))
    have xx := mul_le_mul_of_nonneg_right x (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
    unfold Estimate rB at d
    unfold Estimate
    linarith only [d,rv,xx]
  by_cases f : log U + 16*log 2 ≤ log V
  · have c := h.flip.cap135 f
    have b := ld.far h.hu h.hv 8 (by norm_num; exact f)
    norm_num [Charge] at b
    exact ⟨by linarith only [b,c,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9],c⟩
  · have b := ld.uniform h.hu huv
    unfold Charge at b
    constructor <;> linarith only [b,f,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma logBound {z k : ℕ} (hz : 0 < (z:ℝ)) (h : log z < k*log 2) : z < 2^k := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff hz (pow_pos (by norm_num : (0:ℝ)<2) k)).mp h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound {a b c : GaussianInt} {m n : ℕ} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pm : m.Prime) (pn : n.Prime)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a ^ 3 + b ^ m = c ^ n) (le : gN b ^ m ≤ gN c ^ n) :
    gN b ^ m < 2^82 ∧ gN c ^ n < 2^135 := by
  have om := pm.odd_of_ne_two (by omega)
  have on' := pn.odd_of_ne_two (by omega)
  have free : Free m n := by
    intro x y z
    exact PairLine.area (a:=x) (b:=y) (c:=z) hm hn pm pn (by omega) on'
  have h := observed a b c m n hm (by omega) om ha hb hc ab ac bc he
  have d := measured a b c m n hm (by omega) om ha hb hc ab ac bc he free
  have t : 1 ≤ gN b ^ m := Nat.succ_le_of_lt (pow_pos (by omega : 0 < gN b) m)
  obtain ⟨f,g⟩ := logs hn (by exact_mod_cast t) (by exact_mod_cast le) h d
  exact ⟨logBound h.hu (by simpa only [Nat.cast_ofNat] using f), logBound h.hv (by simpa only [Nat.cast_ofNat] using g)⟩

end DualHeight

namespace Dual
open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ordered {a b c : G} {m n : Nat} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n)
    (le : N b ^ m ≤ N c ^ n) : False := by
  obtain ⟨a',c',b',s',le',sector⟩ := sectorPair (pn.odd_of_ne_two (by omega)) (swapPair s) le
  have f := swapPair s'
  have bound := DualHeight.bound hm hn pm pn f.ha f.hb f.hc f.ab f.ac f.bc f.eqn le'
  exact finite hm hn pm pn f bound.1 bound.2 sector

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem solve {a b c : G} {m n : Nat} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n) : False := by
  rcases le_total (N b ^ m) (N c ^ n) with h|h
  · exact ordered hm hn pm pn s h
  · exact ordered hn hm pn pm (swapPair s) h
end Dual
