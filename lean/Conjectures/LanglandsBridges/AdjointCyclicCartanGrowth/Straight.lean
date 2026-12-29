import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.StraightToral
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.WeightZero
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Ortho
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.MuCert

noncomputable section
open scoped Classical
open EIC
namespace ACG

theorem get_straight (K : Type) [Field K] [CharZero K] : straight K := by
  intro x y hxy hyx
  rcases x with a | i <;> rcases y with b | j
  · change ¬precedes a.val b.val at hxy
    change ¬precedes b.val a.val at hyx
    by_cases h : ip a.val b.val = 0
    · exact straight_ortho K a b h hxy hyx
    obtain ⟨hr,hp,hw⟩ := PBW.get_witness @mu_cert a.property b.property hxy hyx h
    exact PBW.straight_root K a b hr hp hw
  · change ¬0 < a.val j at hxy
    change ¬a.val j < 0 at hyx
    rw [pairV_comm, cost_inr_eq, add_zero]
    exact PBW.straight_toral K a j (by omega)
  · change ¬b.val i < 0 at hxy
    change ¬0 < b.val i at hyx
    rw [cost_inr_eq, zero_add]
    exact PBW.straight_toral K b i (by omega)
  · exact straight_zero K i j

end ACG
