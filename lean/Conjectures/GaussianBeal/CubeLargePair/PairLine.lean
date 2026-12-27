import Conjectures.GaussianBeal.CubeLargePair.GBLineCore
import Conjectures.Erdos.Oai14Beal.TwoCubesPart01
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.GaussianBeal.CubeLargePair.FifthCyclicPart02
import Conjectures.GaussianBeal.CubeLargePair.FifthCyclicPart03
import Conjectures.GaussianBeal.CubeLargePair.FifthPairPart01
import Conjectures.GaussianBeal.CubeLargePair.FifthSpectralBoundPart01

namespace PairLine
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem integer {m n : ℕ} (hm : 11 ≤ m) (hn : 11 ≤ n) (pm : m.Prime) (pn : n.Prime) : Exclude 3 m n := by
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
theorem cop_mag {u v : ℤ} {w : G} (cp : IsCoprime ((u:G)*w) ((v:G)*w)) :
    Nat.Coprime u.natAbs v.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp pu pv
  have unit := cp.isUnit_of_dvd' (div_cast pu) (div_cast pv)
  have val : N (p:G)=1 := Zsqrtd.norm_eq_one_iff.mpr unit
  have sq : N (p:G)=p^2 := by simpa using int_norm p
  nlinarith [hp.two_le]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem not_parallel {a b c : G} {m n : ℕ} (hm : 11 ≤ m) (hn : 11 ≤ n) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n) (oz : Odd n) :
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
  have A := cop_mag ab
  have B := cop_mag bc
  have C := cop_mag ac
  rw [f,k] at A
  rw [k,l] at B
  rw [f,l] at C
  exact integer hm hn pm pn (a := r) (b := t) (c := v)
    ⟨pow_pos hr _,pow_pos ht _,pow_pos hv _,A,B,C,by omega⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem area {a b c : GaussianInt} {m z : ℕ} (hm : 11 ≤ m) (hn : 11 ≤ z) (pm : m.Prime) (pn : z.Prime)
    (hz : 3 ≤ z) (oz : Odd z)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^m = c^z) :
    (a^3).re * (b^m).im - (a^3).im * (b^m).re ≠ 0 := by
  have s : Solution a b c 3 m z := ⟨ha,hb,hc,le_rfl,by omega,hz,ab,ac,bc,he⟩
  exact fun eq => not_parallel hm hn pm pn s oz (sub_eq_zero.mp eq)

end PairLine
