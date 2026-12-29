import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.ReachWords
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RankOne
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Valuation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RadAction

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [Field K] {a : L}

private theorem x_reachable (ha : Rt a) (z : K) : x a z ∈ words K Rt :=
  Submonoid.subset_closure ⟨a, ha, z, rfl⟩

private theorem rep_reachable (ha : Rt a) (z : K) : rep a z ∈ words K Rt :=
  (words K Rt).mul_mem
    ((words K Rt).mul_mem (x_reachable ha z) (x_reachable (rt_neg ha) z⁻¹))
    (x_reachable ha z)

private theorem valid_steps {S : Finset L} (hS : table S) (n : L → K) :
    valid (steps S n) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact ((hS a).mp (Finset.mem_toList.mp ha)).1

variable [CharP K 3]

private theorem tor_of_rt_reachable (ha : Rt a) {z : K} (hz : z ≠ 0) :
    tor a z ∈ words K Rt := by
  have he := rep_mul ha (neg_ne_zero.mpr hz) (one_ne_zero : (1 : K) ≠ 0)
  rw [neg_neg, div_one] at he
  rw [← he]
  exact (words K Rt).mul_mem (rep_reachable ha _) (rep_reachable ha _)

private theorem tor_reachable (a : L) {z : K} (hz : z ≠ 0) : tor a z ∈ words K Rt := by
  have he : ∑ i : I, a i • e i = a := by
    funext j
    simp [Finset.sum_apply, e]
  rw [← he]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, tor_zero]
    exact (words K Rt).one_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tor_add _ _ hz, ← tor_zpow _ hz]
    exact (words K Rt).mul_mem (tor_of_rt_reachable (rt_e i) (zpow_ne_zero _ hz)) ih

theorem normal_mem {k : Type} [Field k] [CharP k 3] {S : Finset L}
    (hS : table S) (d : ℕ) (n : L → F k) : normal S d n ∈ words (F k) Rt := by
  rw [normal, dil, ← radOp_prod hS n]
  exact (words (F k) Rt).mul_mem (tor_reachable _ (tau_ne k)) (action_mem (valid_steps hS n))

end ERL
