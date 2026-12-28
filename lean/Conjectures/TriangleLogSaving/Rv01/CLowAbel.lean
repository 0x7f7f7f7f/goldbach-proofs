import Conjectures.TriangleLogSaving.Rv01.CLowPrime

noncomputable section
namespace TriangleRv01.Low
open Finset Real
open scoped Classical
variable {D : Type} [Fintype D] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : D → ℕ} {a : D → ℂ} {B : ℝ}

def Prefix (n : D → ℕ) (a : D → ℂ) (B : ℝ) : Prop :=
  ∀ t : ℕ, ‖∑ i, if n i < t then a i else 0‖ ≤ B

namespace Prefix
lemma nn (h : Prefix n a B) : 0 ≤ B := (norm_nonneg _).trans (h 0)

lemma below (h : Prefix n a B) (t : ℕ) :
    ‖∑ i, if n i ≤ t then a i else 0‖ ≤ B := by
  simpa only [Nat.lt_succ_iff] using h (t+1)

lemma cut (h : Prefix n a B) (u : ℕ) :
    Prefix n (fun i => if n i ≤ u then a i else 0) B := by
  intro t
  simpa only [ite_and,lt_min_iff,Nat.lt_succ_iff] using h (min t (u+1))

lemma cut_mul (h : Prefix n a B) {r : ℕ} (hr : 0 < r) (k : ℕ) :
    Prefix n (fun i => if r*n i ≤ k then a i else 0) B := by
  simpa only [Nat.le_div_iff_mul_le hr,mul_comm _ r] using h.cut (k/r)

lemma log_succ (t : ℕ) : Real.log t ≤ Real.log (t+1:ℝ) := by
  rcases t with _ | t
  · simp
  exact Real.log_le_log (by positivity) (by linarith)

lemma remainder (h : Prefix n a B) {L R : ℝ} (hR : 0 ≤ R) {F : ℝ → E}
    (hf : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → ‖F s - F t‖ ≤ R * (t-s))
    (u : ℕ) (hu : Real.log u ≤ L) :
    ‖∑ i, if n i ≤ u then a i • (F (Real.log (n i)) - F (Real.log u)) else 0‖ ≤
      B*R*Real.log u := by
  induction u with
  | zero =>
    have hh : ∀ i, (if n i ≤ 0 then a i • (F (Real.log (n i)) - F (Real.log 0)) else 0) = 0 := by
      intro i
      split
      · rename_i ht; simp [show n i = 0 by omega]
      · rfl
    rw [Nat.cast_zero,sum_eq_zero (fun i _ => hh i)]
    simp
  | succ t ih =>
    have hl : Real.log t ≤ Real.log (↑(t+1:ℕ)) := by
      simpa only [Nat.cast_succ] using log_succ t
    have he : (∑ i, if n i ≤ t+1 then a i • (F (Real.log (n i)) -
          F (Real.log (↑(t+1:ℕ)))) else 0) =
        (∑ i, if n i ≤ t then a i • (F (Real.log (n i)) - F (Real.log t)) else 0) +
          (∑ i, if n i ≤ t then a i else 0) •
            (F (Real.log t) - F (Real.log (↑(t+1:ℕ)))) := by
      rw [sum_smul,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : n i ≤ t
      · simp only [ite_eq_left hi,ite_eq_left (show n i ≤ t+1 by omega),← smul_add,sub_add_sub_cancel]
      by_cases hi' : n i = t+1
      · simp [hi']
      have hh : ¬ n i ≤ t+1 := by omega
      simp [hh,hi]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add (ih (hl.trans hu))
      (mul_le_mul (h.below t) (hf _ _ (Real.log_natCast_nonneg _) hl hu)
        (norm_nonneg _) h.nn)).trans_eq ?_
    ring

theorem apply (h : Prefix n a B) {L R M : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hs : ∀ i, a i ≠ 0 → Real.log (n i) ≤ L)
    (F : ℝ → E) (hm : ∀ t ∈ Set.Icc (0:ℝ) L, ‖F t‖ ≤ M)
    (hf : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → ‖F s - F t‖ ≤ R * (t-s)) :
    ‖∑ i, a i • F (Real.log (n i))‖ ≤ B*(M+R*L) := by
  let u := ⌊Real.exp L⌋₊
  have hu : Real.log u ≤ L := by
    have hp : 0 < u := Nat.floor_pos.mpr (Real.one_le_exp hL)
    exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mpr
      (Nat.floor_le (Real.exp_pos _).le)
  have ht : ∀ i, a i ≠ 0 → n i ≤ u := by
    intro i hi
    by_cases hn : n i = 0
    · simp [hn]
    exact Nat.le_floor ((Real.log_le_iff_le_exp
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mp (hs i hi))
  have he : (∑ i, a i • F (Real.log (n i))) =
      (∑ i, if n i ≤ u then a i else 0) • F (Real.log u) +
        (∑ i, if n i ≤ u then a i • (F (Real.log (n i)) - F (Real.log u)) else 0) := by
    rw [sum_smul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    simp only [ite_eq_left (ht i hi),← smul_add,add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  refine (add_le_add (mul_le_mul (h.below u) (hm _ ⟨Real.log_natCast_nonneg _,hu⟩)
      (norm_nonneg _) h.nn) (h.remainder hR hf u hu)).trans ?_
  rw [mul_add,← mul_assoc B R]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg h.nn hR))

end Prefix
end TriangleRv01.Low
