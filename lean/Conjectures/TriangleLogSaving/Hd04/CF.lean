import Conjectures.TriangleLogSaving.Hd04.Sites
import Conjectures.TriangleLogSaving.Hd04.Probe
import Conjectures.TriangleLogSaving.Hd04.CubeDiv

/-! Rescale the integral-size flow to the edge capacities in the claim. -/

open Finset

namespace HD04.Cell

def Claim (β δ : ℝ) (n : ℕ) : Prop := (open scoped Classical in
  let E := edges n
  let c := wt n
  let w := fun e : Edge => c e.1.1 * c e.1.2
  let J := Finset.Icc 1 n
  let mass := fun e : Edge => Real.log e.2.1 * Real.log e.2.2
  ∃ x : Edge → ℝ, (∀ e ∈ E, |x e| ≤ mass e) ∧
    (∀ t ∈ J, (∑ e ∈ E.filter (fun e => e.2.1 = t), x e) = 0 ∧
      (∑ e ∈ E.filter (fun e => e.2.2 = t), x e) = 0) ∧
    (∀ d ∈ J, ∀ f ∈ J, d^16 ≤ n → f^16 ≤ n → ((d*f : ℕ) : ℝ) ≤ (n : ℝ)^β →
      (∑ e ∈ E.filter (fun e => d ∣ e.1.1 ∧ f ∣ e.1.2), x e) = 0) ∧
    δ*n ≤ |∑ e ∈ E, w e * x e|)

private lemma power_lower {a b Y n : ℕ} (hp : 0 < Y) (hab : a ≤ b)
    (h : Y^b ≤ n) : Y^a ≤ n := (Nat.pow_le_pow_right hp hab).trans h

private lemma capacity {Y n : ℕ} {e : Edge} (hy : 2 ≤ Y) (hn : Y^2000 ≤ n)
    (he : e ∈ edges n) :
    (Real.log Y)^2 ≤ Real.log e.2.1 * Real.log e.2.2 := by
  have hY : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hY₂ : Y^2 ≤ n := power_lower (by omega) (by decide : 2 ≤ 2000) hn
  have h (p : ℕ) (hp : n < p^2) : Real.log Y ≤ Real.log p := by
    have hle : Y ≤ p := by
      by_contra! h
      exact hp.not_ge ((Nat.pow_le_pow_left h.le 2).trans hY₂)
    exact Real.log_le_log (zero_lt_one.trans_le hY) (by exact_mod_cast hle)
  obtain ⟨_,_,_,_,hp,hq,_⟩ := (mem_filter.mp he).2
  rw [sq]
  exact mul_le_mul (h _ hp) (h _ hq) hlog (hlog.trans (h _ hp))

private lemma scale_zero (E : Finset Edge) (x : Edge → ℝ) (r : ℝ)
    (P : Edge → Prop) [DecidablePred P]
    (h : (∑ e ∈ E, x e * (if P e then 1 else 0)) = 0) :
    (∑ e ∈ E.filter P, r * x e) = 0 := by
  rw [← Finset.mul_sum, sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, mul_zero]

theorem finish {β δ : ℝ} {Y n : ℕ} (hy : 2 ≤ Y) (hn : Y^2000 ≤ n)
    (x : Edge → ℝ) (hx : ∀ e ∈ edges n, |x e| ≤ 16)
    (hp : ∀ t : ℕ, (∑ e ∈ edges n, x e * (if e.2.1 = t then 1 else 0)) = 0 ∧
      (∑ e ∈ edges n, x e * (if e.2.2 = t then 1 else 0)) = 0)
    (hprobe : ∀ i j : ℕ, i^16 ≤ n → j^16 ≤ n → ((i*j : ℕ) : ℝ) ≤ (n : ℝ)^β →
      (∑ e ∈ edges n, x e * probe i j e) = 0)
    (hgain : 16*δ*(n : ℝ) ≤ (Real.log Y)^2 *
      (∑ e ∈ edges n, x e * (wt n e.1.1 * wt n e.1.2))) : Claim β δ n := by
  let r := (Real.log Y)^2 / 16
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨fun e => r * x e, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hx e he) hr).trans
      ((show r * 16 = (Real.log Y)^2 by unfold r; ring).le.trans (capacity hy hn he))
  · intro t _
    exact ⟨scale_zero (edges n) x r (fun e => e.2.1 = t) (hp t).1,
      scale_zero (edges n) x r (fun e => e.2.2 = t) (hp t).2⟩
  · intro d _ f _ hd hf hdf
    exact scale_zero (edges n) x r (fun e => d ∣ e.1.1 ∧ f ∣ e.1.2) (hprobe d f hd hf hdf)
  · apply le_trans _ (le_abs_self _)
    calc
      _ ≤ r * (∑ e ∈ edges n, x e * (wt n e.1.1 * wt n e.1.2)) := by
        unfold r
        linarith only [hgain]
      _ = _ := by
        rw [Finset.mul_sum]
        refine sum_congr rfl (fun e _ => ?_)
        ring

end HD04.Cell
