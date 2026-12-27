import Conjectures.GaussianBeal.CubeFiveFive.Cross
import Conjectures.GaussianBeal.CubeFiveFive.Measure
import Conjectures.GaussianBeal.CubeLargePair.PairJoin

namespace G355H
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem integer {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (pm : m.Prime) (pn : n.Prime) : Exclude 3 m n := by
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
theorem not_parallel {a b c : G} {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n) (oz : Odd n) :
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
theorem area {a b c : GaussianInt} {m z : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ z) (pm : m.Prime) (pn : z.Prime)
    (hz : 3 ≤ z) (oz : Odd z)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^m = c^z) :
    (a^3).re * (b^m).im - (a^3).im * (b^m).re ≠ 0 := by
  have s : Solution a b c 3 m z := ⟨ha,hb,hc,le_rfl,by omega,hz,ab,ac,bc,he⟩
  exact fun eq => not_parallel hm hn pm pn s oz (sub_eq_zero.mp eq)

end G355H

noncomputable section
namespace G355H
open GaussianBealOdd
open Real SeventeenThreeHighMaster GaussDSharp GaussCross

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem limits {A U V : ℝ} (h : XView A U V) (le : U ≤ V)
    (d : Estimate 0.0281464 0.0628922 0.119356 0.085464 U V) :
    log U < 126*log 2 ∧ log V < 138*log 2 := by
  have t := log_two_gt_d9
  have f := log_two_lt_d9
  have g := log_three_lt_d9
  by_cases a : log U + 12*log 2 ≤ log V
  · have q := h.flip.cap137 a
    constructor <;> linarith only [q,a,t]
  by_cases b : log U + 10*log 2 ≤ log V
  · have q := d.far h.hu h.hv 5 (by norm_num; exact b)
    norm_num [Charge] at q
    constructor <;> linarith only [q,a,t,f,g]
  by_cases c : log U + 6*log 2 ≤ log V
  · have q := d.far h.hu h.hv 3 (by norm_num; exact c)
    norm_num [Charge] at q
    constructor <;> linarith only [q,b,t,f,g]
  by_cases j : log U + 4*log 2 ≤ log V
  · have q := d.far h.hu h.hv 2 (by norm_num; exact j)
    norm_num [Charge] at q
    constructor <;> linarith only [q,c,t,f,g]
  have q := d.uniform h.hu le
  unfold Charge at q
  constructor <;> linarith only [q,j,t,f,g]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound {a b c : G} (s : Solution a b c 3 5 5) (hle : N b ^ 5 ≤ N c ^ 5) :
    N b ^ 5 < 2^126 ∧ N c ^ 5 < 2^138 := by
  have free : Free 5 5 := by
    intro x y z
    exact area (a:=x) (b:=y) (c:=z) le_rfl le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have h' : ∃ A : ℝ, XView A (gN b^5 : ℕ) (gN c^5 : ℕ) := by
    by_cases hb : 2 ∣ gN b
    · have h := not_two_dvd_both s.bc hb
      have f := Dual.swapPair s
      have t := G355X.observed5 (-a) c b 5 5 le_rfl le_rfl (by decide)
        f.ha f.hb f.hc f.ab f.ac f.bc f.eqn h
      exact ⟨_, t.flip⟩
    · exact ⟨_, G355X.observed5 a b c 5 5 le_rfl le_rfl (by decide)
        s.ha s.hb s.hc s.ab s.ac s.bc s.eqn hb⟩
  obtain ⟨A,h⟩ := h'
  have d := G355D.measured a b c 5 5 rfl rfl (by decide)
    s.ha s.hb s.hc s.ab s.ac s.bc s.eqn free
  have le : gN b ^ 5 ≤ gN c ^ 5 := hle
  obtain ⟨f,g⟩ := limits h (by exact_mod_cast le) d
  exact ⟨DualHeight.logBound h.hu (by simpa only [gN, N, Nat.cast_ofNat] using f),
    DualHeight.logBound h.hv (by simpa only [gN, N, Nat.cast_ofNat] using g)⟩

end G355H
end
