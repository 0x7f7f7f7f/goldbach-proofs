import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RootGeneration
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.SplitStep
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RadAction
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Drift
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.WeightedCompact
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.IwahoriTest

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k]

private def rightFactors (k : Type) [Field k] (U : Submonoid (Op (F k))) :
    Submonoid (Op (F k)) where
  carrier := {h | ∀ g, Split k U g → Split k U (g * h)}
  one_mem' := fun g hg => by simpa using hg
  mul_mem' := by
    intro a b ha hb g hg
    rw [← mul_assoc]
    exact hb _ (ha g hg)

private theorem rightFactors_le (k : Type) [Field k] (U : Submonoid (Op (F k))) :
    U ≤ rightFactors k U := by
  intro h hh g hg
  obtain ⟨p, m, u, hp, hu, rfl⟩ := hg
  exact ⟨p, m, u*h, hp, U.mul_mem hu hh, mul_assoc _ _ _⟩

private theorem split_start {U : Submonoid (Op (F k))} (p : Op (F k)) (m : L)
    (hp : Compact p) : Split k U (p * dil k m) :=
  ⟨p, m, 1, hp, U.one_mem, (mul_one _).symm⟩

variable [CharP k 3] {S : Finset L} {g : Op (F k)}

theorem decompose_word (hS : table S) (hg : g ∈ words (F k) Rt) :
    ∃ (p : Op (F k)) (m : L) (u : Op (F k)) (n : L → F k),
      Compact p ∧ u ∈ iw k ∧ g = p * dil k m * u * radOp (rad S n) := by
  have ht : g ∈ rightFactors k (Upper (F k)) :=
    generate_upper _ (rightFactors_le _ _) (fun i _ hz _ hs => step_upper hs i hz) hg
  have hs : Split k (Upper (F k)) 1 := by
    simpa [dil_zero] using split_start (U := Upper (F k)) _ 0 (compact_one k)
  have he : Split k (Upper (F k)) g := by simpa using ht 1 hs
  obtain ⟨p, m, v, hp, hv, rfl⟩ := he
  obtain ⟨l, r, hl, hr, rfl⟩ := upper_parabolic hv
  obtain ⟨n, rfl⟩ := outer_exists hS hr
  have hj : l ∈ rightFactors k (iw k) :=
    generate_iw _ (rightFactors_le _ _) (fun _ _ ha _ hz _ hh => step_iw hh ha hz) hl
  obtain ⟨q, m', u, hq, hu, heq⟩ := hj _ (split_start p m hp)
  exact ⟨q, m', u, n, hq, hu, by rw [← mul_assoc, heq]⟩

theorem integral_position (hS : table S) {c : O k} (hc : PowerSeries.order c = 1)
    (l : L → O k) (hg : g ∈ words (F k) Rt) (hi : Integral (g (fieldAt S c l))) :
    ∃ (m : L) (n : L → F k), Small m ∧ Same g (dil k m * radOp (rad S n)) := by
  obtain ⟨p, m, u, n, hp, hu, rfl⟩ := decompose_word hS hg
  have hm : Small m := by
    rw [mul_apply_eq_comp, radOp_field hS, mul_assoc p, mul_apply_eq_comp, hp] at hi
    exact iw_test hc (top_rad hS _) hu hi
  obtain ⟨q, hq, he⟩ := iw_absorb hm hu
  refine ⟨m, n, hm, fun v => ?_⟩
  rw [mul_assoc p, he, mul_assoc p, mul_assoc q, mul_apply_eq_comp, hp, mul_apply_eq_comp, hq]

end ERL
