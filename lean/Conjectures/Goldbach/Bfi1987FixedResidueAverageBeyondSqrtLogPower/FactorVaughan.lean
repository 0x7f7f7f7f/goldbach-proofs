import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorShort
-- SPDX-License-Identifier: Apache-2.0

/- Vaughan splitting with one common cutoff. The two middle
coefficients are dominated by the full divisor sum of Λ. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def restrict (f : ℕ → ℂ) (U : ℕ) (n : ℕ) := if n ≤ U then f n else 0

lemma divisor_le {n d : ℕ} (hd : d ∈ n.divisors) : d ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1

lemma conv_restrict (α β : ℕ → ℂ) {n U : ℕ} (hn : n ≤ U) :
    conv (restrict α U) (restrict β U) n = conv α β n := by
  exact sum_congr rfl fun p hp => by
    have ha := (divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).trans hn
    have hb := (divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).trans hn
    simp [restrict,ha,hb]

lemma restricted_typeII {L U T : ℕ} {α β g : ℕ → ℂ} {ε W V : ℝ}
    (hs : StripTest U T g ε) (ht : 0 < T) (hW : 0 < W) (hV : 0 < V)
    (hα : ∀ a ≤ U, ‖α a‖ ≤ W) (hβ : ∀ b ≤ U, ‖β b‖ ≤ V)
    (h1 : ∀ a < T, α a = 0) (h2 : ∀ b < T, β b = 0) (hl : 0 < L) :
    ‖∑ n ∈ Icc L U, conv α β n * g n‖ ≤ toll U * W * V * (ε*U) := by
  have hr {H : ℝ} (hh : 0 < H) {f : ℕ → ℂ} (h : ∀ a ≤ U, ‖f a‖ ≤ H) :
      ∀ a, ‖restrict f U a‖ ≤ H := by
    intro a
    unfold restrict
    split
    · exact h _ ‹_›
    · rw [norm_zero]; exact hh.le
  refine le_trans (le_of_eq (congrArg norm ?_)) (hs.typeII ht hW hV (hr hW hα) (hr hV hβ)
    (fun a ha => by simp [restrict,h1 _ ha]) (fun b hb => by simp [restrict,h2 _ hb]) hl)
  exact sum_congr rfl fun n hn => by rw [conv_restrict _ _ (mem_Icc.mp hn).2]

namespace Vaughan
open ArithmeticFunction

abbrev ar := ArithmeticFunction ℝ
def castC (w : ar) (n : ℕ) : ℂ := (w n : ℝ)
def cut (T : ℕ) (w : ar) : ar := ⟨fun n => if n ≤ T then w n else 0, by simp⟩
def mu (T : ℕ) := cut T moebius
def lam (T : ℕ) := cut T vonMangoldt
def short (T : ℕ) := mu T * lam T
def tailM (T : ℕ) := (moebius : ar) - mu T
def tailL (T : ℕ) := (vonMangoldt - lam T) * (zeta : ar)

lemma cut_value (T n : ℕ) (w : ar) : cut T w n = if n ≤ T then w n else 0 := rfl

lemma identity (T : ℕ) : vonMangoldt = lam T + mu T * ArithmeticFunction.log -
    short T * zeta + tailM T * tailL T := by
  unfold tailM tailL short
  rw [← vonMangoldt_mul_zeta]
  calc
    _ = lam T + ((moebius : ar)*zeta) * (vonMangoldt - lam T) := by
      rw [coe_moebius_mul_coe_zeta,one_mul];abel
    _ = _ := by ring

lemma cast_mul (a b : ar) (n : ℕ) :
    ((a*b) n : ℂ) = conv (castC a) (castC b) n := by
  simp only [conv,castC,ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

lemma split {T n : ℕ} (hn : T < n) :
    (vonMangoldt n : ℂ) =
    conv (castC (mu T)) (castC ArithmeticFunction.log) n -
    conv (castC (short T)) (castC zeta) n + conv (castC (tailM T)) (castC (tailL T)) n := by
  have h := DFunLike.congr_fun (identity T) n
  simp only [add_apply,sub_apply,lam,cut_value,ite_eq_right (not_le.mpr hn),zero_add] at h
  rw [h,Complex.ofReal_add,Complex.ofReal_sub,cast_mul,cast_mul,cast_mul]

lemma mu_le (T n : ℕ) : |mu T n| ≤ 1 := by
  rw [mu,cut_value]
  split
  · simpa using (show |(moebius n:ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=n)))
  · simp

lemma mu_tail_le (T n : ℕ) : ‖castC (tailM T) n‖ ≤ 1 := by
  rw [castC,Complex.norm_real,Real.norm_eq_abs,tailM,sub_apply,mu,cut_value]
  split
  · simp
  · rw [sub_zero]
    simpa using (show |(moebius n:ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=n)))

lemma short_zero {T n : ℕ} (h : T^2 < n) : castC (short T) n = 0 := by
  rw [castC,short,ArithmeticFunction.mul_apply,sum_eq_zero,Complex.ofReal_zero]
  intro p hp
  rw [mu,lam,cut_value,cut_value]
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  split
  next h1 =>
    rw [ite_eq_right (show ¬p.2 ≤ T from fun h2 =>
      h.not_ge (by rw [← he,sq];exact Nat.mul_le_mul h1 h2)), mul_zero]
  next => rw [zero_mul]

lemma short_le (T n : ℕ) : ‖castC (short T) n‖ ≤ Real.log n := by
  rw [castC,Complex.norm_real,Real.norm_eq_abs,short,ArithmeticFunction.mul_apply,
    ← vonMangoldt_sum,← Nat.sum_divisorsAntidiagonal' (f:=fun _ d => vonMangoldt d)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul,lam,cut_value]
  split
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (mu_le _ _)
  · simpa using (vonMangoldt_nonneg (n:=p.2))

lemma tailL_eq (T n : ℕ) :
    tailL T n = ∑ d ∈ n.divisors, if d ≤ T then 0 else vonMangoldt d := by
  rw [tailL,coe_mul_zeta_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [sub_apply,lam,cut_value]
  split <;> simp

lemma tailL_le (T n : ℕ) : ‖castC (tailL T) n‖ ≤ Real.log n := by
  rw [castC,Complex.norm_real,Real.norm_eq_abs,tailL_eq,← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  split
  · rw [abs_zero]; exact vonMangoldt_nonneg
  · exact (abs_of_nonneg vonMangoldt_nonneg).le

lemma tailL_zero {T n : ℕ} (h : n < T) : castC (tailL T) n = 0 := by
  rw [castC,tailL_eq,sum_eq_zero,Complex.ofReal_zero]
  exact fun _ hd => ite_eq_left ((divisor_le hd).trans h.le)

lemma tailM_zero {T n : ℕ} (h : n < T) : castC (tailM T) n = 0 := by
  simp [castC,tailM,mu,cut_value,h.le]

end Vaughan
end Conjectures.Goldbach.Maynard11over21.Single
