import Conjectures.TriangleLogSaving.Hd04.SWCut
import Conjectures.TriangleLogSaving.Hd04.SWWindow

namespace HD04.SW

def gap (b d C t t' : ℕ) : ℤ := cut b d C t - cut b d C t'

def jump (b d p t t' : ℕ) : ℤ := bit b d p t - bit b d p t'

theorem jump_nonneg (b d p : ℕ) {t t' : ℕ} (htt : t < t') :
    0 ≤ jump b d p t t' := by
  have h := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left p htt.le)
  unfold jump bit
  split_ifs <;> omega

theorem Window.jump_eq {R b d t t' p : ℕ} (h : Window R b d t t' p) :
    jump b d p t t' = 1 := by
  simp [jump,bit,h.first,h.last.not_ge]

theorem gap_mul {b d C t t' p : ℕ} (hC : 0 < C) (ht : d < 2*t) (htt : t < t')
    (hp : p.Prime) (hb : b < 20*p) (hne : ¬ p ∣ C) :
    gap b d (p*C) t t' = gap b d C t t' - jump b d p t t' := by
  rw [gap,cut_mul hC ht hp hb (fun _ => hne),
    cut_mul hC (show d < 2*t' by omega) hp hb (fun _ => hne),gap,jump]
  omega

theorem gap_mul_pair {b d C t t' p q : ℕ}
    (hC : 0 < C) (ht : d < 2*t) (htt : t < t')
    (hp : p.Prime) (hb : b < 20*p) (hne : ¬ p ∣ C)
    (hq : q.Prime) (hb' : b < 20*q) (hne' : ¬ q ∣ C) (hpq : p ≠ q) :
    gap b d (p*q*C) t t' = gap b d C t t' - jump b d q t t' - jump b d p t t' := by
  have hnp : ¬ p ∣ q*C := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    · exact hne h
  rw [Nat.mul_assoc p q C, gap_mul (Nat.mul_pos hq.pos hC) ht htt hp hb hnp,
    gap_mul hC ht htt hq hb' hne']

theorem mixed {a b c d : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b ≠ 0 ∨ (a-1)*(b-d) ≠ 0 ∨ (a-c)*(b-1) ≠ 0 ∨ (a-c-1)*(b-1-d) ≠ 0 := by
  by_contra! h
  obtain ⟨h1,h2,h3,h4⟩ := h
  linarith only [h1,h2,h3,h4,mul_nonneg hc hd]

end HD04.SW
