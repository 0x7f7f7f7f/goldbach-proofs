import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Energy

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {A : Profile K R} {M k L : ℕ}

def scaleOut (H : ℝ) (t : ℕ) := ((t:ℝ)+1)*H
def scaleIn (K : Type) [Fintype K] (H : ℝ) (t : ℕ) := ((t:ℝ)+1)^2 * q K * H

lemma out_in {H : ℝ} (h : 0 ≤ H) (t : ℕ) :
    scaleOut H t ^ 2 ≤ scaleIn K H t ^ 2 := by
  have hq := q_ge K
  unfold scaleOut scaleIn
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ h) 2
  exact (le_self_pow₀ (by simp) (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_right (sq_nonneg _) hq)

lemma scaleIn_mono {H : ℝ} (h : 0 ≤ H) (t : ℕ) :
    scaleIn K H t ^ 2 ≤ scaleIn K H (t+1) ^ 2 := by
  unfold scaleIn
  gcongr
  omega

lemma scaleIn_step {H : ℝ} (h : 0 ≤ H) (t : ℕ) :
    (scaleIn K H t + q K * scaleOut H t)^2 ≤ scaleIn K H (t+1)^2 := by
  unfold scaleIn scaleOut
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have : 0 ≤ ((t:ℝ) + 2) * q K * H := by positivity
  linarith

lemma scaleOut_step {H : ℝ} (h : 0 ≤ H) (t : ℕ) :
    scaleOut H t ^ 2 + H^2 ≤ scaleOut H (t+1)^2 := by
  unfold scaleOut
  push_cast
  have : 0 ≤ ((t:ℝ)+1)*H^2 := by positivity
  linarith

lemma qi_le {H : ℝ} (h : 0 ≤ H) (t : ℕ) :
    q K * scaleOut H t ^ 2 ≤ scaleIn K H t ^ 2 := by
  have hq := q_ge K
  unfold scaleOut scaleIn
  rw [mul_pow, ← mul_assoc, mul_pow, mul_comm _ (q K), mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul
    (le_self_pow₀ hq (by decide : 2 ≠ 0))
    (le_self_pow₀ (one_le_pow₀ (by simp)) (by decide : 2 ≠ 0)) (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

structure Control (A : Profile K R) (M : ℕ) (H : ℝ) (t : ℕ) : Prop where
  out : eo A M ≤ scaleOut H t ^ 2
  sum : es A M ≤ scaleIn K H t ^ 2
  ins : ei A M ≤ 2 * scaleIn K H t ^ 2

variable {H : ℝ}

lemma Control.init (h : 0 ≤ H) (he : E A M ≤ H^2) : Control A M H 0 := by
  have ho : E A M ≤ scaleOut H 0 ^ 2 := by simpa [scaleOut] using he
  refine ⟨(eo_le _ _).trans ho, ?_, ?_⟩
  · exact (es_le _ _).trans ((mul_le_mul_of_nonneg_left ((ei_le _ _).trans ho)
      (q_pos K).le).trans (qi_le h _))
  · exact ((ei_le _ _).trans (ho.trans (out_in h _))).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

lemma Control.step {t : ℕ} (hc : Control A M H t) (hw : Within A M) (h : 0 ≤ H)
    (hb : ‖advance π A (0,none)‖ ≤ H) :
    Control (advance π A) M H (t+1) := by
  constructor
  · exact (eo_next _ _ _).trans ((add_le_add hc.out
      (pow_le_pow_left₀ (norm_nonneg _) hb 2)).trans (scaleOut_step h t))
  · exact (es_next π hw (by unfold scaleIn; positivity) (by unfold scaleOut; positivity)
      hc.sum hc.out).trans (scaleIn_step h t)
  · rw [two_mul]
    have hm := scaleIn_mono (K := K) h t
    exact (ei_next _ hw).trans (add_le_add (hc.sum.trans hm)
      (((mul_le_mul_of_nonneg_left hc.out (q_pos K).le).trans (qi_le h t)).trans hm))

lemma propagate (hp : ResolventBound π) (ha : Good A) (hw : Within A L) (hz : Balanced A L)
    (hm : L+k ≤ M) :
    Control (run π A k) M (((k:ℝ)+1)^3 * cost K * Real.sqrt (E A M)) k := by
  let b := Real.sqrt (E A M)
  let H := ((k:ℝ)+1)^3 * cost K * b
  have h0 := E_nonneg A M
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc := cost_ge K
  have h : b ≤ H :=
    le_mul_of_one_le_left hb (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) hc)
  have hh : 0 ≤ H := hb.trans h
  have hb' := (hw.mono (show L ≤ M by omega)).bdd
  suffices ∀ t ≤ k, Control (run π A t) M H t from this k le_rfl
  intro t ht
  induction t with
  | zero =>
    apply Control.init hh
    exact (Real.sqrt_le_iff.mp h).2
  | succ t ih =>
    have hw' := (hw.run π t).mono (show L+t ≤ M by omega)
    have hcore : ‖advance π (run π A t) (0,none)‖ ≤ H := by
      rw [← run_succ]
      exact core_bound π hp ha hw hz hb' ht
    rw [run_succ]
    exact (ih (by omega)).step π hw' hh hcore

def loss (K : Type) [Field K] [Fintype K] := 3 * (q K * cost K)^2

theorem energy_bound (hp : ResolventBound π) (ha : Good A) (hw : Within A L) (hz : Balanced A L)
    (hm : L+k ≤ M) :
    E (run π A k) M ≤ loss K * ((k:ℝ)+1)^10 * E A M := by
  let H := ((k:ℝ)+1)^3 * cost K * Real.sqrt (E A M)
  have hc := propagate π hp ha hw hz hm
  have hp' : 0 ≤ H := by have := cost_ge K; unfold H; positivity
  refine (add_le_add (hc.out.trans (out_in (K:=K) hp' k)) hc.ins).trans ?_
  change scaleIn K H k ^ 2 + 2 * scaleIn K H k ^ 2 ≤ _
  have he : Real.sqrt (E A M)^2 = E A M := Real.sq_sqrt (E_nonneg _ _)
  unfold scaleIn H loss
  simp only [mul_pow, he]
  exact le_of_eq (by ring)

end Shell
