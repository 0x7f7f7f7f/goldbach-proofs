import Conjectures.GaussianBeal.CubeLargePair.PairJoin

namespace GCLHeight
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem integer {m n : ℕ} (hm : 7 ≤ m) (hn : 7 ≤ n) (pm : m.Prime) (pn : n.Prime) : Exclude 3 m n := by
  intro a b c s
  have height := global_of_spectral @Spectral.inequality localBridge
  rcases le_total m n with h|h
  · exact Pair.exclude (rationalBounds height) (degreeSix_of_global height)
      (degreeTwelve_of_global height) (i := 3) (j := m) (k := n)
      ⟨le_rfl,.inl (by decide)⟩ ⟨by omega,.inl pm⟩ ⟨by omega,.inl pn⟩
      (by omega) h (.inr (by omega)) s
  · exact Pair.exclude (rationalBounds height) (degreeSix_of_global height)
      (degreeTwelve_of_global height) (i := 3) (j := n) (k := m)
      ⟨le_rfl,.inl (by decide)⟩ ⟨by omega,.inl pn⟩ ⟨by omega,.inl pm⟩
      (by omega) h (.inr (by omega)) s.acb

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem not_parallel {a b c : G} {m n : ℕ} (hm : 7 ≤ m) (hn : 7 ≤ n) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n) (oz : Odd n) :
    ¬Parallel (a^3) (b^m) := by
  intro par
  obtain ⟨w,d,e,u,g,i,j⟩ := line s par
  obtain ⟨r,hr,f⟩ := odd_length s.ha (by decide : Odd 3) (length_eq g u)
  obtain ⟨t,ht,k⟩ := odd_length s.hb (pm.odd_of_ne_two (by omega)) (length_eq i u)
  obtain ⟨v,hv,l⟩ := odd_length s.hc oz (length_eq j u)
  have ab : IsCoprime (a^3) (b^m) := s.ab.pow_left.pow_right
  have bc : IsCoprime (b^m) (c^n) := s.bc.pow_left.pow_right
  have ac : IsCoprime (a^3) (c^n) := s.ac.pow_left.pow_right
  rw [g,i] at ab
  rw [i,j] at bc
  rw [g,j] at ac
  have A := PairLine.cop_mag ab
  have B := PairLine.cop_mag bc
  have C := PairLine.cop_mag ac
  rw [f,k] at A
  rw [k,l] at B
  rw [f,l] at C
  exact integer hm hn pm pn (a := r) (b := t) (c := v)
    ⟨pow_pos hr _,pow_pos ht _,pow_pos hv _,A,B,C,by omega⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem area {a b c : GaussianInt} {m z : ℕ} (hm : 7 ≤ m) (hn : 7 ≤ z) (pm : m.Prime) (pn : z.Prime)
    (hz : 3 ≤ z) (oz : Odd z)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^m = c^z) :
    (a^3).re * (b^m).im - (a^3).im * (b^m).re ≠ 0 := by
  have s : Solution a b c 3 m z := ⟨ha,hb,hc,le_rfl,by omega,hz,ab,ac,bc,he⟩
  exact fun eq => not_parallel hm hn pm pn s oz (sub_eq_zero.mp eq)

end GCLHeight

noncomputable section
namespace GCLHeight
open GaussianBealOdd
open Real SeventeenThreeHighMaster GaussDSharp GaussCross

set_option maxRecDepth 65000 in
set_option maxHeartbeats 35000000 in
theorem limits {A U V : ℝ} (h : XView A U V)
    (d : Estimate rB (rC 7) (d2 7) (19/110) U V) :
    log U < 137*log 2 ∧ log V < 137*log 2 := by
  have de : Estimate 0.028146 0.0702 0.367 (19/110) U V := by
    simpa only [rB, rC, d2, if_neg (by decide : ¬ 13 ≤ (7:ℕ)),
      if_neg (by decide : ¬ 11 ≤ (7:ℕ))] using d
  rcases le_total U V with huv | hvu
  · have e := log_le_log h.hu huv
    by_cases f : log U + 12*log 2 ≤ log V
    · have b := h.flip.cap137 f
      exact ⟨e.trans_lt b, b⟩
    have b := de.uniform h.hu huv
    unfold Charge at b
    have t : log V < 137*log 2 := by
      linarith only [b, f, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
    exact ⟨e.trans_lt t, t⟩
  · have e := log_le_log h.hv hvu
    by_cases f : log V + 12*log 2 ≤ log U
    · have b := h.cap137 f
      exact ⟨b, e.trans_lt b⟩
    have t : log U < 137*log 2 := by
      by_cases j : log V + 8*log 2 ≤ log U
      · have b := de.swap.far h.hv h.hu 4 (by norm_num; exact j)
        norm_num [Charge] at b
        linarith only [b, f, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
      have b := de.swap.uniform h.hv hvu
      unfold Charge at b
      linarith only [b, j, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
    exact ⟨t, e.trans_lt t⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound {a b c : G} {r : ℕ} (hr : 11 ≤ r) (pr : r.Prime)
    (s : Solution a b c 3 r 7) : N b ^ r < 2^137 ∧ N c ^ 7 < 2^137 := by
  have om := pr.odd_of_ne_two (by omega)
  have free : Free r 7 := by
    intro x y z
    exact area (a:=x) (b:=y) (c:=z) (by omega) (by decide) pr (by decide) (by decide) (by decide)
  have h := observed a b c r 7 hr le_rfl om s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  have d := measured a b c r 7 hr le_rfl om s.ha s.hb s.hc s.ab s.ac s.bc s.eqn free
  obtain ⟨f,g⟩ := limits h d
  exact ⟨DualHeight.logBound h.hu (by simpa only [gN, N, Nat.cast_ofNat] using f),
    DualHeight.logBound h.hv (by simpa only [gN, N, Nat.cast_ofNat] using g)⟩

open Dual
variable {a b c : G} {m n : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sector (om : Odd m) (s : Solution a b c 3 m n) :
    ∃ a' b' c' : G, Solution a' b' c' 3 m n ∧ 0 ≤ c'.im ∧ c'.im ≤ c'.re := by
  rcases c with ⟨x,y⟩
  have q : (0 ≤ y ∧ y ≤ x) ∨
      (0 ≤ -y ∧ -y ≤ x) ∨ (0 ≤ -y ∧ -y ≤ -x) ∨
      (0 ≤ y ∧ y ≤ -x) ∨ (0 ≤ -x ∧ -x ≤ y) ∨
      (0 ≤ -x ∧ -x ≤ -y) ∨ (0 ≤ x ∧ x ≤ -y) ∨
      (0 ≤ x ∧ x ≤ y) := by omega
  rcases q with h|h|h|h|h|h|h|h
  · exact ⟨_,_,_,s,h⟩
  · exact ⟨_,_,_,conjugatePair s,h⟩
  · refine ⟨_,_,_,rotatePair om s (-1) (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotatePair om (conjugatePair s) (-1) (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotatePair om s ⟨0,-1⟩ (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotatePair om (conjugatePair s) ⟨0,-1⟩ (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotatePair om s ⟨0,1⟩ (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotatePair om (conjugatePair s) ⟨0,1⟩ (by decide) (by decide), ?_⟩
    simpa using h

end GCLHeight
end
