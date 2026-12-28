import Conjectures.TriangleLogSaving.Rv01.EnergySmall

noncomputable section
namespace TriangleRv01
open Finset Real
open scoped Classical

namespace Energy.Ready
variable {c : Case} {v : ℝ} (h : Ready c) (m : Modes c)
include h

lemma lower_sum (hv : v ∈ Set.Icc 0 c.Z) :
    (∑ n ∈ (c.band 0 c.H).filter (fun n : ℕ => ¬c.Y ≤ log n),
      ‖m.value (log n+v)‖^2/(n:ℝ)) ≤ c.b.x*(1+m.energy c.Y 0)/4 := by
  let s := (c.band 0 c.H).filter (fun n : ℕ => ¬c.Y ≤ log n)
  have hlo (n) (hn : n ∈ s) : 1 ≤ n :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
  have hhi (n) (hn : n ∈ s) : log n ≤ c.Y := (lt_of_not_ge (mem_filter.mp hn).2).le
  have hs : (∑ n ∈ s, (n:ℝ)⁻¹) ≤ 1+c.Y := by
    have hh := Sieve.harmonic_sub (s := s) (one_le_exp h.Y_pos.le)
      (fun n hn => ⟨hlo n hn,(log_le_iff_le_exp (Nat.cast_pos.mpr (hlo n hn))).mp (hhi n hn)⟩)
    rwa [log_exp] at hh
  let A := c.b.x * (1+m.energy c.Y 0)/4
  have ha : 0 ≤ A := by
    unfold A
    have := h.x_pos
    have := energy_nn m c.Y 0
    positivity
  have hp : 0 < 1+c.Y := by linarith [h.Y_pos]
  apply le_trans (b := (A/(1+c.Y)) * ∑ n ∈ s, (n:ℝ)⁻¹)
  · rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact h.small_price m ⟨by linarith [log_natCast_nonneg n,hv.1],
      by linarith [hhi n hn,hv.2]⟩
  apply (mul_le_mul_of_nonneg_left hs (div_nonneg ha hp.le)).trans_eq
  exact div_mul_cancel₀ _ hp.ne'

lemma total (hv : v ∈ Set.Icc 0 c.Z) :
    m.energy 0 v ≤ c.b.x * (1+m.energy c.Y 0) := by
  have he : (c.band 0 c.H).filter (fun n : ℕ => c.Y ≤ log n) = c.band c.Y c.H := by
    ext n
    simp only [Case.band,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1,log_natCast_nonneg _,h.2.2.2⟩,h.2.2.1⟩⟩
  unfold Modes.energy
  rw [← sum_filter_add_sum_filter_not (c.band 0 c.H) (fun n : ℕ => c.Y ≤ log n),he]
  apply (add_le_add (h.center m hv) (h.lower_sum m hv)).trans
  change 2+m.energy c.Y 0 + c.b.x*(1+m.energy c.Y 0)/4 ≤ c.b.x*(1+m.energy c.Y 0)
  nlinarith [h.x_floor,energy_nn m c.Y 0]

lemma control : m.Controlled := fun _ hv => ⟨h.total m hv,fun _ hy => h.tiny m hv hy⟩

end Energy.Ready

theorem energy (sv : SieveGoal) : EnergyGoal :=
  (Energy.eventually_ready sv).imp fun _ _ h m => h.control m

end TriangleRv01
end
