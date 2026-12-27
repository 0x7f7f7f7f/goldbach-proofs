import Mathlib
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Prices

/-!
Kernel-checked price enclosure for `171 ≤ y < 512` at `(α, β) = (2.49425, 4.321)`
with constant `0.256`, complementing `PriceGrid.at24576.prices_sharp` on `[512, 24576)`.
-/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux
open CentralRamp.Explicit CentralRamp.Explicit.MassCheck CentralRamp.Explicit.PriceGrid

namespace TwinRamp.Price170

def ceilW (n : Nat) : Nat := 249425 * ceilT n + 432100 * ceilV n

def passed170 (a b : Nat) (s : Code) : Bool :=
  decide (b ≤ 171) ||
    decide (s.1 * logHi b ≤
      s.2 + 256 * a * (249425 * (logLo a - 1590000) + 432100000000) * 1000)

def check170 (out : Code) : Nat → Nat → Code → Bool
  | 0, _, s => decide (s = out)
  | n + 1, a, s =>
    let z := extend ceilW a 1 s
    passed170 a (a + 1) z && check170 out n (a + 1) z

structure Covered170 (a : Nat) (s : Code) : Prop where
  start : 1 ≤ a
  track : Tracks ceilW s a
  bound : ∀ y : ℝ, 171 ≤ y → y < a →
    globalCost ceilW y ≤
      256000 * y * (249425 * (L y - 1590000) + 432100000000)

theorem initial170 : Covered170 1 (0, 0) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · simp [Tracks, prefixCost, PriceGrid.line]
  · intro y hy hu
    norm_num at hu
    linarith

theorem Covered170.step {a : Nat} {s : Code} (h : Covered170 a s)
    (hp : passed170 a (a + 1) (extend ceilW a 1 s) = true) :
    Covered170 (a + 1) (extend ceilW a 1 s) := by
  have ha := h.start
  have hu : 1 ≤ a + 1 := by omega
  have ht := h.track.advance ha 1
  refine ⟨hu, ht, ?_⟩
  intro y hy he
  rcases lt_or_ge y (a : ℝ) with hlo | hlo
  · exact h.bound y hy hlo
  simp only [passed170, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with hsmall | hs
  · have h' : ((a + 1 : Nat) : ℝ) ≤ 171 := by exact_mod_cast hsmall
    linarith
  let z := extend ceilW a 1 s
  have h171 : 171 ≤ a := by
    have : (171 : ℝ) < ((a + 1 : Nat) : ℝ) := hy.trans_lt he
    have : 171 < a + 1 := by exact_mod_cast this
    omega
  have hl_ge : 1590000 ≤ logLo a := by
    have hk : 7 ≤ Nat.log2 a := by
      have h128 : 2 ^ 7 ≤ a := by omega
      exact (Nat.le_log2 (by omega)).mpr h128
    have hterm : 7 * 693147 ≤ Nat.log2 a * 693147 := Nat.mul_le_mul_right _ hk
    have hdef : logLo a = Nat.log2 a * 693147 +
        (2 * 1000000 * (a - 2 ^ Nat.log2 a)) / (a + 2 ^ Nat.log2 a) +
        (2 * 1000000 * (a - 2 ^ Nat.log2 a) ^ 3) / (3 * (a + 2 ^ Nat.log2 a) ^ 3) +
        (2 * 1000000 * (a - 2 ^ Nat.log2 a) ^ 5) / (5 * (a + 2 ^ Nat.log2 a) ^ 5) +
        (2 * 1000000 * (a - 2 ^ Nat.log2 a) ^ 7) / (7 * (a + 2 ^ Nat.log2 a) ^ 7) := by
      rw [logLo, ite_eq_right (by omega : ¬ a ≤ 1)]
    have hle : Nat.log2 a * 693147 ≤ logLo a := by
      rw [hdef]
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    omega
  have hc : (z.1 : ℝ) * logHi (a + 1) ≤
      z.2 + 256000 * (a : ℝ) * (249425 * ((logLo a : ℝ) - 1590000) + 432100000000) := by
    have hsub : ((logLo a - 1590000 : Nat) : ℝ) = (logLo a : ℝ) - 1590000 :=
      Nat.cast_sub hl_ge
    have hcN : (z.1 : ℝ) * (logHi (a + 1) : ℝ) ≤
        (z.2 : ℝ) + 256 * (a : ℝ) *
          (249425 * ((logLo a - 1590000 : Nat) : ℝ) + 432100000000) * 1000 := by
      exact_mod_cast hs
    rw [hsub] at hcN
    linarith only [hcN]
  have hLy_ge : (logLo a : ℝ) ≤ L y :=
    (log_bounds ha).1.trans (L_mono (by exact_mod_cast ha) hlo)
  have hloR : (1590000 : ℝ) ≤ (logLo a : ℝ) := by exact_mod_cast hl_ge
  have hval_nn : 0 ≤ 249425 * ((logLo a : ℝ) - 1590000) + 432100000000 := by linarith
  have hmono_log : 249425 * ((logLo a : ℝ) - 1590000) + 432100000000 ≤
      249425 * (L y - 1590000) + 432100000000 := by linarith
  have hmono_mul : 256000 * (a : ℝ) * (249425 * ((logLo a : ℝ) - 1590000) + 432100000000) ≤
      256000 * y * (249425 * (L y - 1590000) + 432100000000) :=
    mul_le_mul (by linarith) hmono_log hval_nn (by linarith)
  have hup := upper_mono ceilW (by linarith : 1 ≤ y) he
  have htr := ht (a + 1 : Nat) le_rfl
  have hlu := line_upper z hu
  linarith only [hup, htr, hlu, hc, hmono_mul]

theorem Covered170.scan {a n : Nat} {s out : Code} (h : Covered170 a s)
    (hv : check170 out n a s = true) : Covered170 (a + n) out := by
  induction n generalizing a s with
  | zero =>
    simp only [check170, decide_eq_true_eq] at hv
    subst out
    simpa using h
  | succ n ih =>
    rw [check170, Bool.and_eq_true] at hv
    have h' := ih (h.step hv.1) hv.2
    rwa [show a + 1 + n = a + (n + 1) by omega] at h'

theorem at86 : Covered170 86 (30618857200925, 111550129613757751625) := by
  have h : check170 (30618857200925, 111550129613757751625) 85 1 (0, 0) = true := by
    decide +kernel
  exact initial170.scan h

theorem at171 : Covered170 171 (66401149966700, 284649205806625497400) := by
  have h : check170 (66401149966700, 284649205806625497400) 85 86
      (30618857200925, 111550129613757751625) = true := by
    decide +kernel
  exact at86.scan h

theorem at256 : Covered170 256 (106855274999525, 501386450910192252100) := by
  have h : check170 (106855274999525, 501386450910192252100) 85 171
      (66401149966700, 284649205806625497400) = true := by
    decide +kernel
  exact at171.scan h

theorem at341 : Covered170 341 (147244961307475, 731222535165957030325) := by
  have h : check170 (147244961307475, 731222535165957030325) 85 256
      (106855274999525, 501386450910192252100) = true := by
    decide +kernel
  exact at256.scan h

theorem at426 : Covered170 426 (189885845694050, 984807503831060470850) := by
  have h : check170 (189885845694050, 984807503831060470850) 85 341
      (147244961307475, 731222535165957030325) = true := by
    decide +kernel
  exact at341.scan h

theorem at512 : Covered170 512 (237648123211425, 1278507574873902934550) := by
  have h : check170 (237648123211425, 1278507574873902934550) 86 426
      (189885845694050, 984807503831060470850) = true := by
    decide +kernel
  exact at426.scan h

theorem prices_171_512 {y : ℝ} (hy : 171 ≤ y) (hu : y < 512) :
    prices y 2.49425 4.321 ≤ 0.256 * y * (2.49425 * (Real.log y - 1.59) + 4.321) := by
  have hb := at512.bound y hy (by norm_num; exact hu)
  have hsc := scaled (a := 249425) (b := 432100) (by norm_num) (by norm_num)
    (by linarith : 1 ≤ y) (by linarith : y < 1048576)
  have hcw : globalCost ceilW y = 249425 * globalCost ceilT y + 432100 * globalCost ceilV y := by
    unfold globalCost ceilW
    simp_rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have hpr : 100000 * prices y 2.49425 4.321 = prices y 249425 432100 := by
    unfold prices
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hcw] at hb
  rw [← hpr] at hsc
  unfold L at hb
  linarith only [hb, hsc]

theorem prices_fine_all {y : ℝ} (hy : 171 ≤ y) (hu : y < 24576) :
    prices y 2.49425 4.321 ≤ 0.256 * y * (2.49425 * (Real.log y - 1.59) + 4.321) := by
  rcases lt_or_ge y 512 with h | h
  · exact prices_171_512 hy h
  · have hs := PriceGrid.at24576.prices_sharp (by decide)
      (a := 2.49425) (b := 4.321) (by norm_num) (by norm_num) h (by norm_num; exact hu)
    have hlog : 1.59 ≤ Real.log y := by
      have h1 := (log_bounds (a := 171) (by decide)).1
      have h2 : (1590000 : ℝ) ≤ logLo 171 := by exact_mod_cast (by decide +kernel : 1590000 ≤ logLo 171)
      have h3 : L 171 ≤ L y := L_mono (by norm_num) (by linarith)
      unfold L at h1 h3
      push_cast at h1
      linarith
    have hpos : 0 ≤ y * (2.49425 * (Real.log y - 1.59) + 4.321) := by
      have := sub_nonneg.mpr hlog
      positivity
    linarith only [hs, hpos]

end TwinRamp.Price170
