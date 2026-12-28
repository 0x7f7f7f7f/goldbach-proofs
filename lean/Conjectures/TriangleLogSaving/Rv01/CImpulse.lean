import Conjectures.TriangleLogSaving.Rv01.CResponse

noncomputable section
namespace TriangleRv01.Case
open Osc Finset MeasureTheory
open PrimeRows (X μ)
open Many (Tune)

variable (c : Case)

def observation (q : ℕ) (d : Tune) := Many.rawObs c.G c.K q c.S c.t c.E c.L d
def avg (q : ℕ) (d : Tune) := ∫ x, c.observation q d x ∂μ c.K
def effect (d : Tune) (q : ℕ) := c.avg q d - c.avg q 0

lemma obs_eq (q : ℕ) (d : Tune) (x : X c.K) :
    c.observation q d x = ∑ j ∈ range c.K, c.score j (c.raw q d x) := rfl

variable {c}

lemma window_sum {K : ℕ} (hk : 2 ≤ K) {f : ℕ → ℝ} {A B : ℝ} (ha : 0 ≤ A)
    (he : ∀ j < K, |f j| ≤ B)
    (hi : ∀ j, 1 ≤ j → j+1 < K → |f j| ≤ A) :
    |∑ j ∈ range K, f j| ≤ K*A + 2*B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range K, (A + (if j=0 then B else 0) + (if j=K-1 then B else 0)) := by
      refine sum_le_sum fun j hj => ?_
      have ht := mem_range.mp hj
      by_cases hz : j=0
      · rw [ite_eq_left hz,ite_eq_right (by omega),add_zero]
        exact le_add_of_nonneg_of_le ha (he _ ht)
      rw [ite_eq_right hz,add_zero]
      by_cases hs : j=K-1
      · rw [ite_eq_left hs]
        exact le_add_of_nonneg_of_le ha (he _ ht)
      rw [ite_eq_right hs,add_zero]
      exact hi j (by omega) (by omega)
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
        sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : 0 < K)),
        ite_eq_left (mem_range.mpr (by omega : K-1 < K)),two_mul,add_assoc]

namespace Solved
variable (h : c.Solved)
include h

lemma obs_integrable {q : ℕ} (hq : c.adjacent q) (d : Tune) :
    Integrable (c.observation q d) (μ c.K) := by
  simp_rw [funext (c.obs_eq q d)]
  exact integrable_finsetSum _ fun j hj => (h.boundary j (mem_range.mp hj) q hq d).1

lemma by_window {q : ℕ} (hq : c.adjacent q) (d : Tune) :
    c.avg q d = ∑ j ∈ range c.K, c.byWindow j q d := by
  unfold avg
  simp_rw [funext (c.obs_eq q d)]
  exact integral_finsetSum _ (fun j hj => (h.boundary j (mem_range.mp hj) q hq d).1)

lemma effect_diff (d : Tune) :
    c.effect d c.p - c.effect d (c.p-1) =
      ∑ j ∈ range c.K, (c.jump j d - c.jump j 0) := by
  rw [effect,effect,sub_sub_sub_comm,h.by_window (Or.inl rfl),h.by_window (Or.inr rfl),
    h.by_window (Or.inl rfl),h.by_window (Or.inr rfl)]
  simp only [jump,sum_sub_distrib]

lemma impulses (hc : c.Legal) (d : Tune) :
    |c.effect d c.p - c.effect d (c.p-1)| ≤
      c.K*(2*c.b.w 2399730/c.p + 6*(c.H^500)⁻¹) + 2*(4*c.H^100) := by
  rw [h.effect_diff]
  have hk : 2 ≤ c.K := (by decide : 2 ≤ 1000).trans hc.time.large
  exact window_sum hk (le_add_of_le_of_nonneg
    (div_nonneg (mul_nonneg zero_le_two (c.b.nn 2399730)) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg hc.time.hp.le 500))))
    (fun j hj => h.edge hj d) (fun j hj hk => h.inner ⟨hj,hk⟩ d)

end Solved
end TriangleRv01.Case
