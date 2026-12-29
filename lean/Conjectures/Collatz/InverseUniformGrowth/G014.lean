import Conjectures.Collatz.InverseUniformGrowth.G005
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
section
 

noncomputable section
namespace MathFind.Prefix

def representative {N : ℕ} (v : ZMod N) (shift : ℤ) : ℝ :=
  (v.val : ℝ) / N + shift

def onGrid (t r : ℕ) (w y : ℝ) : Prop :=
  ∃ k : ℤ, 3^r * y - 2^t * w = k

theorem grid_from_advance {m n : ℕ} (t r : ℕ) (v w : G m n)
    (sv sw : ℤ) (he : advance t r v = w) :
    onGrid t r (representative w sw) (representative v sv) := by
  let N : ℕ := 3^m * 3^n
  have hn : (N:ℝ) ≠ 0 := by unfold N; positivity
  have hm : (2^t * w : G m n) = 3^r * v := by
    rw [← he, advance, ← mul_assoc, two_inv, one_mul]
  have hh : ((2^t * w.val : ℕ) : G m n) = ((3^r * v.val : ℕ) : G m n) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hm
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff ..).mp hh)
  have hℝ : (3:ℝ)^r * v.val - 2^t * w.val = N * (k:ℝ) := by
    unfold N
    exact_mod_cast hk
  refine ⟨k + 3^r * sv - 2^t * sw, ?_⟩
  change (3:ℝ)^r * ((v.val : ℝ)/N + sv) - 2^t * ((w.val : ℝ)/N + sw) = _
  push_cast
  field_simp
  linear_combination hℝ

structure Row where
  time : ℕ
  count : ℕ
  offset : ℝ

def totalTime (rows : List Row) := (rows.map Row.time).sum
def totalCount (rows : List Row) := (rows.map Row.count).sum
def run : List Row → ℝ → ℝ
  | [], x => x
  | a :: rows, x => run rows (3^a.count / 2^a.time * x + a.offset)

theorem transport (rows : List Row) (x y : ℝ) :
    2^totalTime rows * (run rows x - run rows y) = 3^totalCount rows * (x-y) := by
  induction rows generalizing x y with
  | nil => simp [totalTime,totalCount,run]
  | cons a rows ih =>
    have ht : totalTime (a::rows) = a.time + totalTime rows := by
      simp [totalTime]
    have hr : totalCount (a::rows) = a.count + totalCount rows := by
      simp [totalCount]
    rw [ht,hr,pow_add (2:ℝ),pow_add (3:ℝ),run,run,mul_assoc,ih]
    field_simp
    ring


 
def leftEntry (t r : ℕ) (rows : List Row) (base e : ℝ) : ℝ :=
  run rows (3^r / 2^t * e + base)

theorem transported_error (t r : ℕ) (rows : List Row) (base e : ℝ) :
    2^(t + totalTime rows) *
      (leftEntry t r rows base e - run rows base) =
    3^(r + totalCount rows) * e := by
  rw [leftEntry, pow_add (2:ℝ), pow_add (3:ℝ), mul_assoc, transport]
  field_simp
  ring

theorem window (t r R : ℕ) (rows : List Row) (base e : ℝ)
    (he : |e| < 3/4)
    (hc : 2 * 3^(r + totalCount rows + R) ≤ 2^(t + totalTime rows)) :
    |(3:ℝ)^R * (leftEntry t r rows base e - run rows base)| < 3/8 := by
  have hb : 2 * (3:ℝ)^(r + totalCount rows + R) ≤ 2^(t + totalTime rows) := by
    exact_mod_cast hc
  have h := congrArg abs (transported_error t r rows base e)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(t+totalTime rows)),
      abs_of_pos (by positivity : (0:ℝ) < 3^(r+totalCount rows))] at h
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3^R)]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(t + totalTime rows))
  rw [mul_left_comm, h]
  have he' := mul_lt_mul_of_pos_left he (by positivity : (0:ℝ) < 3^(r+totalCount rows+R))
  rw [pow_add (3:ℝ) (r+totalCount rows) R] at he' hb
  linarith only [he',hb]

theorem grid_unique {T R : ℕ} {w y y' b : ℝ}
    (h : onGrid T R w y) (h' : onGrid T R w y')
    (hy : |(3:ℝ)^R*(y-b)| < 3/8) (hy' : |(3:ℝ)^R*(y'-b)| < 3/8) :
    y = y' := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  have he : ((k-l:ℤ) : ℝ) = 3^R*(y-b) - 3^R*(y'-b) := by
    rw [Int.cast_sub, ← hk, ← hl]
    ring
  have hk' : |((k-l:ℤ) : ℝ)| < 1 := by
    rw [he]
    exact (abs_sub _ _).trans_lt (by linarith only [hy,hy'])
  have hh : k - l = 0 := by
    by_contra h0
    have ha : (1:ℝ) ≤ |((k-l:ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    exact (not_le.mpr hk') ha
  rw [Int.eq_of_sub_eq_zero hh] at hk
  exact mul_left_cancel₀ (by positivity : (3:ℝ)^R ≠ 0)
    (by linarith only [hk,hl])

end MathFind.Prefix
end
end
