import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Encode
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Edges

/-!
The number of scales is fixed before q is chosen. The energy cutoff
can therefore depend on q independently of the number of scales.
-/

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

structure Stage (N q : ℕ) where
  m : ℕ
  H : ℕ
  L : ℕ
  d : ℕ
  r : ℕ
  Z : ℝ
  T : ℝ
  cap : ℝ
  hm : 1000000000 ≤ m
  hr : 1 ≤ r
  hq : q = 6*r
  hL : L = 3*d + 3*r
  hbig : 100*r ≤ d
  hH : 1 ≤ H
  hN : 2*H*L ≤ N
  hgap : N+2 ≤ 2*H*L + 2*H
  hroom : N ≤ 8*H*d
  hZ : 0 < Z
  hT : 0 < T
  hZd : Z^2 = (d:ℝ)*(q:ℝ)^2
  hTN : T^2 = (N:ℝ)*(q:ℝ)^2
  hmix : 1000000*(d:ℝ)*T ≤ N*(q:ℝ)^2
  hcut : (d:ℝ) ≤ cap
  absorb : ∀ h : ℕ, 1 ≤ h → h ≤ N →
    (q:ℝ)^2 * min (h:ℝ) cap ≤ 10^12*(h:ℝ)*Real.log (2*(N:ℝ)/h)^2

structure Slow (m N : ℕ) (T cap : ℝ) (g : Seq) : Prop where
  small : ∀ i ∈ Icc 1 N, |g i| ≤ (1:ℝ)/4
  l1 : norm1 g N ≤ 4 * m * T
  big : (m:ℝ) * T^2 / 8 ≤ S g N N
  lower : ∀ t : ℕ, -((m:ℝ) * T^2 / 10000) ≤ S g N t
  upper : ∀ t : ℕ, S g N t ≤ S g N N + (m:ℝ) * T^2 / 10000
  en : ∀ h : ℕ, 1 ≤ h → ∀ X : Finset ℕ,
    (∑ x ∈ X, (D g N h x)^2) ≤ 1000*T^2*min (h:ℝ) cap

variable {N q : ℕ}

lemma Stage.q_ge (s : Stage N q) : 6 ≤ q := by have := s.hq; have := s.hr; omega

lemma Stage.n_pos (s : Stage N q) : 0 < N := by
  have h := s.hN
  have := s.hH
  have := s.hr
  have := s.hL
  have h₁ : 0 < s.H := by omega
  have h₂ : 0 < s.L := by omega
  exact lt_of_lt_of_le (by positivity) h

structure Scene (N q : ℕ) extends Stage N q where
  parity : N % 2 = 0
  count : ∃ n b : ℕ, N=(2*n+b)*q ∧ 100 ≤ n ∧ b ≤ 1
  hlog : 0 < Real.log N ∧ Real.log N ≤ (q:ℝ)+1
  hpd : 2^(50*m) ≤ d
  ht : (2*d) % 4 = 0
  ht' : (2*d) % 3 ≠ 0
  c : ℝ
  hc : 0 < c
  hc' : c ≤ 1/4
  hg : Z * 2^(40*m) ≤ c*d
  thin : c*(4*((windowFactor (budget m)*q:ℕ):ℝ)) ≤ q
  R : Rail m N q (2*d) T
  slow : Slow m N T cap R.G

end
end GS03
