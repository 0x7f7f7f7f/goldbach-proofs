import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTBase

open Finset
open scoped Classical

/-! Bounded stopping for the two recurrence rules. -/
namespace HT01.Lift

open Finset BinaryTiles

/-- The residual of every disjoint pair belongs to the designated upper layer. -/
theorem P.word_spec {δ A B t : ℕ} (h : P δ A B) (hs : A &&& B = 0)
    (ht : t = A+B-δ) :
    word t A B < 2^t ∧ (wt t (word t A B) : ℤ) = (A : ℤ)-δ := by
  subst t
  simp only [P, hs, ite_true] at h
  obtain ⟨_, _, d, _⟩ := h
  obtain ⟨hr, hw⟩ := mem_filter.mp (d.upper (d.residual (mem_singleton_self _)))
  exact ⟨mem_range.mp hr, by simpa only [sub_add_cancel] using hw⟩

private theorem stop_plain {δ A B n : ℕ} {j : ℤ} (h : P δ A B)
    (hc : A &&& B ≠ 0) (hn : A+B-δ = n) (hj : (A : ℤ)-δ = j+1) :
    Sol n j (pool δ n (j+1)) ∅ ∅ := by
  simpa only [P, hc, ite_false, hn, hj, add_sub_cancel_right] using h

/-- Two units below the boundary an entire cylinder can be solved immediately. -/
private theorem stop_low {δ A B p k t l : ℕ}
    (hq : 2*p = 2^k) (ha : 2*p ∣ A) (hb : 2*p ∣ B) (hgap : B + 2*p ≤ A)
    (hd : δ = 0 ∨ (δ = 4 ∧ 12 ≤ A)) (ht : t = A+B-δ) (hl : l < p)
    (main : ∀ a b, PDomain δ a b → a+b-δ = t+l → P δ a b) :
    Sol (t+l) ((A:ℤ)-δ+(-2)) (pool δ (t+l) ((A:ℤ)-δ+(-2)+1)) ∅ ∅ := by
  by_cases dom : PDomain δ (A-1) (B+(l+1))
  · have hn : A-1+(B+(l+1))-δ = t+l := by omega
    have hclash : (A-1) &&& (B+(l+1)) ≠ 0 := by
      rw [Nat.land_comm]
      exact subtract_one_clash hq hb ha (by omega) (by omega) (by omega)
    exact stop_plain (main _ _ dom hn) hclash hn (by omega)
  · unfold PDomain at dom
    rw [pool_empty (by omega) (by omega)]
    exact Sol.empty (empty_subset _)

/-- At positive remaining boundary the two low parts have complementary nonzero sum. -/
private theorem stop_high {δ A B p k t : ℕ} {e : ℤ}
    (hq : 2*p = 2^k) (ha : 2*p ∣ A) (hb : 2*p ∣ B) (hgap : B + 2*p ≤ A)
    (hd : δ = 0 ∨ (δ = 4 ∧ 12 ≤ A)) (ht : t = A+B-δ)
    (he : 0 < e) (he' : e+1 < 2*(p:ℤ))
    (main : ∀ a b, PDomain δ a b → a+b-δ = t → P δ a b) :
    Sol t ((A:ℤ)-δ+e) (pool δ t ((A:ℤ)-δ+e+1)) ∅ ∅ := by
  let r := (e+1).toNat
  have hr : (r:ℤ) = e+1 := by omega
  by_cases hle : r ≤ B
  · have hn : A+r+(B-r)-δ = t := by omega
    have dom : PDomain δ (A+r) (B-r) := by unfold PDomain; omega
    have clash := subtract_clash hq ha hb hle (by omega) (by omega)
    exact stop_plain (main _ _ dom hn) clash hn (by omega)
  · rw [pool_above (by omega)]
    exact Sol.empty (empty_subset _)

/-- Stop on the first excess digit. Otherwise descend to a common residual or vacancy. -/
theorem ready_block {δ A₀ B₀ p k t L : ℕ} {i : ℤ}
    (hp : p = 2^k) (ha : 2*p ∣ A₀) (hb : 2*p ∣ B₀)
    (hs : A₀ &&& B₀ = 0) (hgap : B₀ + 2*p ≤ A₀)
    (hd : δ = 0 ∨ (δ = 4 ∧ 12 ≤ A₀)) (ht : t = A₀+B₀-δ)
    (hL : 0 < L) (hi : 0 ≤ i) (hi' : i+1 < 2*(p:ℤ))
    (hw : (L:ℤ) ≤ p+i+1)
    (main : ∀ A B, PDomain δ A B → A+B-δ < t+L → P δ A B)
    (vac : G δ A₀ B₀) :
    Ready t (word t A₀ B₀) L i
      (pool δ (t+L) ((A₀:ℤ)-δ+i+1)) := by
  have hp' : 0 < p := hp.symm ▸ Nat.two_pow_pos k
  have hq : 2*p = 2^(k+1) := by rw [hp, pow_succ']
  have domain : PDomain δ A₀ B₀ := by unfold PDomain; omega
  have regular := main A₀ B₀ domain (by omega)
  have weight := (regular.word_spec hs ht).2
  have walk : ∀ (l : ℕ) (e : ℤ), -2 ≤ e → e+1 < 2*(p:ℤ) → (l:ℤ) ≤ p+e+1 →
      (l < L ∨ (l = L ∧ 0 ≤ e)) →
      Ready t (word t A₀ B₀) l e (pool δ (t+l) ((A₀:ℤ)-δ+e+1)) := by
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro e he he' width room
      by_cases hstop : e = -2
      · subst e
        apply Ready.stop (by decide)
        rw [weight]
        exact stop_low hq ha hb hgap hd ht (by omega)
          (fun a b h hn => main a b h (by omega))
      cases l with
      | zero =>
        rw [Nat.add_zero]
        apply Ready.leaf
        rw [weight]
        by_cases hres : e = -1
        · subst e
          simpa [P, hs, ← ht, sub_eq_add_neg] using regular
        by_cases hzero : e = 0
        · subst e
          simpa [G, ← ht] using vac
        rw [ite_eq_right hres, ite_eq_right hzero]
        exact stop_high hq ha hb hgap hd ht (by omega) he'
          (fun a b h hn => main a b h (by omega))
      | succ l =>
        have small : l < L := by omega
        have h₀ := ih l (by omega) e he he' (by omega) (Or.inl small)
        have h₁ := ih l (by omega) (e-1) (by omega) (by omega) (by omega) (Or.inl small)
        rw [show t+(l+1) = t+l+1 by omega, pool_step (Or.inr (by omega))]
        apply Ready.branch
        · simpa only [merge, branch_zero] using h₀
        · rw [show (A₀:ℤ)-δ+e+1-1 = (A₀:ℤ)-δ+(e-1)+1 by omega]
          simpa only [merge, branch_one] using h₁
  exact walk L i (by omega) hi' hw (Or.inr ⟨rfl, hi⟩)

end HT01.Lift
