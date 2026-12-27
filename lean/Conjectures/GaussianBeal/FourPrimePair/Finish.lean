import Conjectures.GaussianBeal.FourPrimePair.Difference
import Conjectures.GaussianBeal.FourPrimePair.Eleven
import Conjectures.GaussianBeal.FourPrimePair.Thirteen
import Conjectures.GaussianBeal.FourPrimePair.Tail
import Conjectures.GaussianBeal.FourPrimePair.Sevens

namespace Gaussian47

lemma small_primes {r : ℕ} (pr : r.Prime) (lo : 7 ≤ r) (hi : r < 17) :
    r = 7 ∨ r = 11 ∨ r = 13 := by
  have lemmaAll : G33.spanB (fun k => if k.Prime then decide (k = 7 ∨ k = 11 ∨ k = 13)
      else true) 7 10 = true := by decide +kernel
  have h := G33.readSpan lemmaAll lo (by omega)
  simpa [pr] using h

theorem cover {q r : ℕ} (pq : q.Prime) (pr : r.Prime) (lo : 7 ≤ q) (le : q ≤ r)
    (hi : r < 103) (hn : r ≠ 7) : grid q r = true := by
  by_cases hr : 17 ≤ r
  · have h := G33.readSpan certTail hr (by omega)
    rw [batch, ite_eq_left ⟨by omega, pr⟩] at h
    have k := G33.readSpan h (Nat.zero_le q) (by omega)
    simpa [lo, pq] using k
  have x := small_primes pq lo (by omega)
  have y := small_primes pr (by omega) (by omega)
  rcases x with rfl|rfl|rfl
  · rcases y with rfl|rfl|rfl
    · omega
    · exact cert7by11
    · exact cert7by13
  · rcases y with rfl|rfl|rfl
    · omega
    · exact cert11by11
    · exact cert11by13
  · rcases y with rfl|rfl|rfl
    · omega
    · omega
    · exact cert13by13

set_option maxRecDepth 65000 in
set_option maxHeartbeats 2000000 in
theorem radii : G33.spanB (fun r => if 7 < r ∧ r.Prime then
    decide (2^103 ≤ ((radius r + 1)^2)^r) else true) 0 103 = true := by decide +kernel

lemma small_norm {z : GaussianInt} {m : ℕ} (hm : 7 ≤ m) (_hz : 2 ≤ z.norm.natAbs)
    (cap : z.norm.natAbs ^ m < 2^103) : z.norm.natAbs ≤ 26880 := by
  by_contra bad
  have h1 : (2:ℕ)^103 ≤ 26881^7 := by decide
  have h2 := Nat.pow_le_pow_left (show 26881 ≤ z.norm.natAbs by omega) 7
  exact (not_lt.mpr (h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) hm)))) cap

theorem close {q r : ℕ} {a b c : GaussianInt} (pq : q.Prime) (pr : r.Prime)
    (lo : 7 ≤ q) (le : q ≤ r) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (bc : IsCoprime b c) (B : b.norm.natAbs ^ q < 2^103) (C : c.norm.natAbs ^ r < 2^103) :
    a^4 + b^q ≠ c^r := by
  have bs := small_norm lo hb B
  by_cases h7 : r = 7
  · have hq : q = 7 := by omega
    subst r q
    intro eqn
    obtain ⟨t,u,ht,ht',hu,h⟩ := difference bc hc bs (small_norm (by decide) hc C) eqn
    have T := useSquare certBoth (z := t) (by omega)
    rw [sept, ite_eq_left ⟨ht, ht'⟩] at T
    have U := useSquare T (z := u) (by omega)
    rw [ite_eq_left hu] at U
    exact reject U bs hc bc (by rw [rhs, ite_eq_left rfl, ← h]; ring) eqn
  · have hi : r < 103 := by
      by_contra! bad
      have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) bad
      exact (not_lt.mpr (h.trans (Nat.pow_le_pow_left hc r))) C
    have hrad := G33.readSpan radii (Nat.zero_le r) (by omega)
    rw [ite_eq_left ⟨by omega, pr⟩, decide_eq_true_eq] at hrad
    have hsmall : c.norm.natAbs < (radius r+1)^2 := by
      by_contra! bad
      exact (not_lt.mpr (hrad.trans (Nat.pow_le_pow_left bad r))) C
    obtain ⟨i,j,hi',hj',he⟩ := coords hsmall
    have h := cover pq pr lo le hi h7
    unfold grid at h
    have hrow := G33.readSpan h (Nat.zero_le i) (by omega)
    unfold row at hrow
    have htest := G33.readSpan hrow (Nat.zero_le j) (by omega)
    rw [entry, he, ite_eq_left ⟨hc,C⟩] at htest
    exact reject htest bs hc bc (by simp [rhs, h7])

end Gaussian47
