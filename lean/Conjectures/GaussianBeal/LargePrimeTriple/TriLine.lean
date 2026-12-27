import Conjectures.GaussianBeal.LargePrimeTriple.GBLineCore
import Conjectures.Erdos.Oai14Beal.TwoCubesPart01
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.GaussianBeal.LargePrimeTriple.FifthCyclicPart02
import Conjectures.GaussianBeal.LargePrimeTriple.FifthCyclicPart03
import Conjectures.GaussianBeal.LargePrimeTriple.FifthPairPart01
import Conjectures.GaussianBeal.LargePrimeTriple.FifthSpectralBoundPart01

namespace TriLine
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem integer {l m n : ℕ} (hl : 7 ≤ l) (hm : 7 ≤ m) (hn : 7 ≤ n)
    (pl : l.Prime) (pm : m.Prime) (pn : n.Prime) : Exclude l m n := by
  intro a b c s
  have height := global_of_spectral @Spectral.inequality localBridge
  have go {i j k : ℕ} (pi : i.Prime) (pj : j.Prime) (pk : k.Prime)
      (hi : 7 ≤ i) (ij : i ≤ j) (jk : j ≤ k) : Exclude i j k :=
    Pair.exclude (rationalBounds height) (degreeSix_of_global height)
      (degreeTwelve_of_global height) ⟨by omega,.inl pi⟩ ⟨by omega,.inl pj⟩
      ⟨by omega,.inl pk⟩ ij jk (.inr (by omega))
  rcases le_total l m with lm|ml
  · rcases le_total m n with mn|nm
    · exact go pl pm pn hl lm mn s
    rcases le_total l n with ln|nl
    · exact go pl pn pm hl ln nm s.acb
    · exact go pn pl pm hn nl lm s.cab
  · rcases le_total l n with ln|nl
    · exact go pm pl pn hm ml ln s.bac
    rcases le_total m n with mn|nm
    · exact go pm pn pl hm mn nl s.bca
    · exact go pn pm pl hn nm ml s.cba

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
theorem not_parallel {a b c : G} {l m n : ℕ} (hl : 7 ≤ l) (pl : l.Prime) (hm : 7 ≤ m) (hn : 7 ≤ n) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c l m n) (oz : Odd n) :
    ¬Parallel (a^l) (b^m) := by
  intro par
  obtain ⟨w,d,e,u,g,i,j⟩ := line s par
  obtain ⟨r,hr,f⟩ := odd_length s.ha (pl.odd_of_ne_two (by omega)) (length_eq g u)
  obtain ⟨t,ht,k⟩ := odd_length s.hb (pm.odd_of_ne_two (by omega)) (length_eq i u)
  obtain ⟨v,hv,ll⟩ := odd_length s.hc oz (length_eq j u)
  have ab : IsCoprime (a^l) (b^m) := s.ab.pow_left.pow_right
  have bc : IsCoprime (b^m) (c^n) := s.bc.pow_left.pow_right
  have ac : IsCoprime (a^l) (c^n) := s.ac.pow_left.pow_right
  rw [g,i] at ab
  rw [i,j] at bc
  rw [g,j] at ac
  have A := cop_mag ab
  have B := cop_mag bc
  have C := cop_mag ac
  rw [f,k] at A
  rw [k,ll] at B
  rw [f,ll] at C
  exact integer hl hm hn pl pm pn (a := r) (b := t) (c := v)
    ⟨pow_pos hr _,pow_pos ht _,pow_pos hv _,A,B,C,by omega⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem area {a b c : GaussianInt} {l m z : ℕ} (hl : 7 ≤ l) (pl : l.Prime) (hm : 7 ≤ m) (hn : 7 ≤ z) (pm : m.Prime) (pn : z.Prime)
    (hz : 3 ≤ z) (oz : Odd z)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^l + b^m = c^z) :
    (a^l).re * (b^m).im - (a^l).im * (b^m).re ≠ 0 := by
  have s : Solution a b c l m z := ⟨ha,hb,hc,by omega,by omega,hz,ab,ac,bc,he⟩
  exact fun eq => not_parallel hl pl hm hn pm pn s oz (sub_eq_zero.mp eq)

end TriLine
