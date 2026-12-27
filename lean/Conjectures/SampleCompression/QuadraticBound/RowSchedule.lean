import Conjectures.SampleCompression.QuadraticBound.TransferNumbers
import Conjectures.SampleCompression.QuadraticBound.RowLanding
import Conjectures.SampleCompression.QuadraticBound.RateLetter

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RowSchedule

open Real Finish QueryScale TransferScale
open Potential Compactness GlobalStep GlobalPotential GlobalWalk
open BinaryTrace RowProjection UniformDriving
open Return (Rows old)
open Reduction (logD)
open scoped Classical

section Scale
variable {d C L t R m : ℝ} {j N : ℕ} (h : Scale C d L t R m N)
include h

private lemma duration {a : ℕ} (hj : j ≤ ticks (tick d N) (1/t^a)) :
    (j:ℝ) ≤ (N:ℝ)*d^40/t^a := by
  have hd := h.dp
  have ht := h.tp
  have hn := h.np
  have he : (j:ℝ) ≤ (1/t^a) / tick d N :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by unfold tick; positivity))
  rw [tick, one_div, one_div, div_inv_eq_mul, mul_comm] at he
  exact he

set_option maxRecDepth 16000 in
private lemma variance_numerator :
    230400 * (N:ℝ) * L^2 ≤ t^1005 := by
  have ht := h.tp
  have hc : 230400*C*L^2 ≤ t^2 := by
    have hh := h.room_for (i := 1) (j := 2) (by decide) (by decide)
    linarith only [hh, ht, mul_le_mul_of_nonneg_right (large h) ht.le]
  linarith only [mul_le_mul_of_nonneg_right hc (pow_pos ht 1003).le,
    mul_le_mul_of_nonneg_right h.aux (sq_nonneg L)]

theorem window_step (hj : j ≤ ticks (tick d N) (1/t^1013)) :
    (j:ℝ) * (2*(12*scaleB d L))^2 ≤ windowV t := by
  have ht := h.tp
  have hd := h.dp
  apply (mul_le_mul_of_nonneg_right (duration h hj) (sq_nonneg _)).trans
  unfold scaleB windowV
  field_simp
  linarith only [variance_numerator h]

theorem payload_step (hj : j ≤ ticks (tick d N) (1/t^880)) :
    (j:ℝ) * (2*(12*scaleB d L))^2 ≤ segmentV t := by
  have ht := h.tp
  have hd := h.dp
  apply (mul_le_mul_of_nonneg_right (duration h hj) (sq_nonneg _)).trans
  unfold scaleB segmentV
  field_simp
  linarith only [variance_numerator h]

theorem suffix_step (hj : j ≤ ticks (tick d N) (1/t^880)) (r : ℕ) :
    ((j-r:ℕ):ℝ) * Driving.moment N (scaleB d L) ≤ suffixV t := by
  have ht := h.tp
  have hd := h.dp
  have hn := h.np
  have hl := h.lp
  have hu : 2000*L ≤ t := by
    linarith only [h.room_for (i := 1) (j := 1) (by decide) (by decide),
      mul_le_mul_of_nonneg_right h.constant hl.le, hl]
  apply (mul_le_mul_of_nonneg_right (duration h ((Nat.sub_le _ r).trans hj))
    (show 0 ≤ Driving.moment N (scaleB d L) by unfold Driving.moment; positivity)).trans
  unfold Driving.moment scaleB suffixV
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) hu 2, sq_nonneg L]

end Scale

section Selection
variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [DecidableEq Z] {z : Rows q → Z} {E : Finset ↥S}
    {P : Law (Rows q)} {N d m j : ℕ} {C t R σ : ℝ} {cuts : Finset ℕ}
    {I T : Type} [Fintype I]

theorem card_bound (sc : Scale C d (logD d) t R m N)
    (e : RateLetter.Layout d N j (windows t (tick d N)) σ cuts I) :
    (Fintype.card I : ℝ) ≤ 3*t^133 := by
  have hi : Fintype.card I ≤ cuts.card := by
    simpa using Fintype.card_le_of_injective _ e.right.injective
  exact (Nat.cast_le.mpr (hi.trans e.size)).trans sc.count_windows

variable [LinearOrder I] [Fintype T] [DecidableEq T]
    {M : Machine N (Joint z E N) (scaleB d (logD d))}
    {st : Word N j → Stage z (old q E) N}
    {run : Word N j → Permanent.Run I (Joint z E N) T (List ↥S)}

set_option maxRecDepth 16000 in
theorem selected [Fintype Z] (sc : Scale C d (logD d) t R m N)
    (hm : (m:ℝ) ≤ 2*(d:ℝ)^2)
    (e : RateLetter.Layout d N j (windows t (tick d N)) σ cuts I)
    (a : Schedule M e.hn (fun w => (run w).path) cuts)
    (ref : RateLetter.Record d N σ cuts → I → Joint z E N → ℝ)
    (hp : Cross.positive M.initial)
    (stops : ∀ w k, e.mark w = some k →
      Early (budget sc (card_bound sc e)) M.initial (ref (e.states w)) Sigma.fst
        (RowProjection.read z E N) (theta d (logD d) m) k (run w))
    (win : ∀ k, a.right k - a.left k ≤ ticks (tick d N) (1/t^1013))
    (seg : j ≤ ticks (tick d N) (1/t^880))
    (land : ∀ w, (run w).path.final = mix (GuardedWalk.weights (label z (old q E)) P) (st w)) :
    Selected (UniformDriving.law e.hn j) e.states e.mark P st run
      (limit d m t) (t^290/68) (1/(d:ℝ)^8) := by
  letI : Fintype (RateMachine.Rates d N σ) := RateMachine.finite e.hd
  obtain ⟨ht,hN,hη,hδ,hB,hr,hw,hm',hf⟩ := TransferNumbers.premises sc (card_bound sc e) hm
  obtain ⟨reject,choose,bad,len,info⟩ :=
    uniform_rows (mark := e.mark) (X₀ := run) (P := P) (st₀ := st)
      (budget := budget sc (card_bound sc e)) (RateMachine.step e.hd e.x.val) e.x
      a ref hp ht hN hη hδ hB hr hw hm' hf stops (fun k => window_step sc (win k))
      (payload_step sc seg) (fun k => suffix_step sc seg (a.right k)) land
  exact ⟨reject,choose,bad.trans (TransferNumbers.small sc (card_bound sc e)),len,info⟩

end Selection

end SampleCompression.RowSchedule
end
