import Conjectures.TriangleLogSaving.Rv01.CStep
import Conjectures.TriangleLogSaving.Rv01.SievePrime

noncomputable section
namespace TriangleRv01.Case
open Osc Finset MeasureTheory
open PrimeRows (X μ)
open Many (Tune)

def layer (c : Case) (p : ℕ) : Case := {c with p := p}

structure Frame (c : Case) : Prop where
  scale : c.H = c.b.w 2400000
  rich : Rich c.b
  first : ∀ d, Integrable (c.observation c.Q d) (μ c.K)
  steps : ∀ p, c.Q < p → p.Prime → p ≤ Nat.sqrt c.K → (p:ℝ) ≤ c.H^400 →
    (c.layer p).Legal ∧ (c.layer p).Solved

namespace Frame
variable {c : Case} (f : Frame c) {b : ℕ}
include f

lemma integ {q : ℕ} (hq : c.Q ≤ q) (hs : q ≤ Nat.sqrt c.K) (hh : (q:ℝ) ≤ c.H^400)
    (d : Tune) : Integrable (c.observation q d) (μ c.K) := by
  induction q, hq using Nat.le_induction with
  | base => exact f.first d
  | succ q hq ih =>
    by_cases hp : (q+1).Prime
    · exact (f.steps (q+1) (by omega) hp hs hh).2.obs_integrable (Or.inl rfl) d
    rw [c.fixed hp d]
    exact ih (by omega) (le_trans (by exact_mod_cast Nat.le_succ q) hh)

lemma single {q : ℕ} (hq : c.Q ≤ q) (hs : q+1 ≤ Nat.sqrt c.K)
    (hh : ((q+1:ℕ):ℝ) ≤ c.H^400) (d : Tune) :
    |c.effect d (q+1) - c.effect d q| ≤ c.K*c.b.w 2399740 * (((q+1:ℕ):ℝ))⁻¹ := by
  by_cases hp : (q+1).Prime
  · obtain ⟨hc,h⟩ := f.steps (q+1) (by omega) hp hs hh
    rw [← div_eq_mul_inv]
    exact h.step hc f.rich d
  rw [c.fixed_effect hp,sub_self,abs_zero]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (c.b.nn _)) (by positivity)

lemma harmonic (hh : (b:ℝ) ≤ c.H^400) :
    ∑ q ∈ Ico c.Q b, (((q+1:ℕ):ℝ))⁻¹ ≤ c.b.w 1 := by
  let s := (Ico c.Q b).image Nat.succ
  have he : (∑ q ∈ Ico c.Q b, (((q+1:ℕ):ℝ))⁻¹) = ∑ p ∈ s, (p:ℝ)⁻¹ :=
    (sum_image (f := fun p : ℕ => (p:ℝ)⁻¹) Nat.succ_injective.injOn).symm
  rw [he]
  have hy : 1 ≤ c.H := f.scale.symm ▸ c.b.ge (by decide : (0:ℤ) ≤ 2400000)
  apply le_trans (Sieve.harmonic_sub (one_le_pow₀ hy (n:=400)) ?_)
  · rw [Real.log_pow,f.scale,c.b.w_log]
    have hl := f.rich.lg_scale
    norm_num
    linarith only [hl,Real.log_nonneg c.b.one]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact ⟨Nat.succ_pos q,le_trans (by exact_mod_cast (mem_Ico.mp hq).2) hh⟩

lemma series (hs : b ≤ Nat.sqrt c.K) (hh : (b:ℝ) ≤ c.H^400) (d : Tune) :
    (∑ q ∈ Ico c.Q b, |c.effect d (q+1) - c.effect d q|) ≤ c.K*c.b.w 2399741 := by
  calc
    _ ≤ ∑ q ∈ Ico c.Q b, c.K*c.b.w 2399740 * (((q+1:ℕ):ℝ))⁻¹ := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha,hb⟩ := mem_Ico.mp hq
      have he : q+1 ≤ b := hb
      exact f.single ha (he.trans hs) (le_trans (by exact_mod_cast he) hh) d
    _ ≤ c.K*c.b.w 2399740*c.b.w 1 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (f.harmonic hh) (mul_nonneg (Nat.cast_nonneg _) (c.b.nn _))
    _ = _ := by rw [mul_assoc,c.b.prod 2399740 1];rfl

lemma comparison {ε : ℝ} (he : 0 < ε) (hx : ε⁻¹ ≤ c.b.w 1) :
    c.b.w 2399741 ≤ ε*c.H := by
  rw [← inv_mul_le_iff₀ he,f.scale]
  exact c.b.mul_le hx le_rfl (c.b.nn _) (by decide)

end Frame
end TriangleRv01.Case
