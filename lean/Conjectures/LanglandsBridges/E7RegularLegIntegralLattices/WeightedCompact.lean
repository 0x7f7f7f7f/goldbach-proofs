import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Small
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Integral
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RadAction

noncomputable section
open scoped Classical
namespace ERL

private def weightedCompact (k : Type) [Field k] (m : L) : Submonoid (Op (F k)) where
  carrier := {u | ∃ g : Op (F k), Compact g ∧ dil k m * u = g * dil k m}
  one_mem' := ⟨1, compact_one k, by rw [mul_one, one_mul]⟩
  mul_mem' := by
    rintro u v ⟨g, hg, hu⟩ ⟨h, hh, hv⟩
    exact ⟨g * h, hg.mul hh, by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]⟩

variable {k : Type} [Field k]

private theorem weighted_x {m a : L} (ha : Rt a) {z : F k} (hz : Level (ip m a) z) :
    x a z ∈ weightedCompact k m :=
  ⟨x a (tau k ^ (-ip m a) * z), compact_x ha hz, dil_x m ha z⟩

theorem iw_absorb {m : L} (hm : Small m) {u : Op (F k)} (hu : u ∈ iw k) :
    ∃ g : Op (F k), Compact g ∧ dil k m * u = g * dil k m := by
  have h : iw k ≤ weightedCompact k m := by
    apply Submonoid.closure_le.mpr
    rintro g (⟨a, ha, z, hz, rfl⟩ | ⟨a, z, hz, rfl⟩)
    · exact weighted_x ha.1 (hz.mono (small_levi hm ha))
    · exact ⟨tor a z, compact_tor a hz, tor_comm (-m) a (tau k) z⟩
  exact h hu

theorem outer_absorb [CharP k 3] {m : L} {S : Finset L} (hS : table S)
    {n : L → F k} (hn : InLat m n) :
    ∃ g : Op (F k), Compact g ∧ dil k m * radOp (rad S n) = g * dil k m := by
  rw [← radOp_prod hS n]
  change action (steps S n) ∈ weightedCompact k m
  apply Submonoid.list_prod_mem
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  have ho := (hS a).mp (Finset.mem_toList.mp ha)
  exact weighted_x ho.1 (hn a ho).neg

end ERL
