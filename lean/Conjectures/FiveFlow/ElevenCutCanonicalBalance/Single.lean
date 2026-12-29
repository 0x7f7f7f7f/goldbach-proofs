import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Geometry
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Room

-- Opposite single corners in the eleven-cut route after Mazzuoccolo and Steffen.
open Finset CanonicalFlowPartitionSwitchingAux
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem oneDiag {t h : E → V} {c : E → Fin 4} {Z : Finset V} {m : M → V} {s : C → Finset V}
    {F : M → Finset V} {D : C → Finset M} (G : World t h c Z m s F D)
    {i j : C} {z : M} (ij : i ≠ j) (two : (group i j z).card = 2)
    (ok : ¬ elig D i j (anti i j z)) :
    (bridge t h (wing s i j z) (wing s j i z)).card ≤ 1 := by
  have rc := rc_cap t h c (side_rc G.W i z) (side_rc G.W j z)
  have ro := rc_opp t h c (side_rc G.W i z) (side_rc G.W j z)
  have mc : (Z ∩ cell s i j z).card = 2 := (cell_count G.W i j z).trans two
  have mo : (Z ∩ other s i j z).card = 2 :=
    (other_count G.W i j z).trans ((sizes i j ij z).1.symm.trans two)
  have first : 8 ≤ (Cut t h (cell s i j z)).card := by
    have size : 6 ≤ (cell s i j z).card := by
      have m0 := (mass t h c Z G.H (S := cell s i j z) rc).1
      omega
    by_cases hd : (Cut t h (cell s i j z)).card ≤ 10
    · have ext := offshore t h c Z G.H G.W (Q := cell s i j z) rc mc.le
      have := small t h c Z G.H (card_pos.mp (by omega)) ext hd
      omega
    · omega
  obtain ⟨w, hw, miss⟩ := Finset.not_subset.mp ok
  have contain : F w ⊆ other s i j z := by
    rw [← (diff_cell (s := s) hw).1]
    intro v hv
    refine mem_inter.mpr ⟨(side_mem s i w v).mpr ?_, (side_mem s j w v).mpr ?_⟩
    · exact G.fix w i (fun hi => miss (mem_union.mpr (.inl hi))) v hv
    · exact G.fix w j (fun hj => miss (mem_union.mpr (.inr hj))) v hv
  have second : 12 ≤ (Cut t h (other s i j z)).card := by
    have size := (G.fl w).trans (card_le_card contain)
    have parity := (mass t h c Z G.H (S := other s i j z) ro).2.1
    by_cases hd : (Cut t h (other s i j z)).card ≤ 10
    · have ext := offshore t h c Z G.H G.W (Q := other s i j z) ro mo.le
      have := small t h c Z G.H (card_pos.mp (by omega)) ext hd
      omega
    · omega
  have eq := opp_id t h (side s j z) (side s i z)
  rw [side_size G.W, side_size G.W, inter_comm (side s j z), union_comm (side s j z)] at eq
  change 11 + 11 = (Cut t h (cell s i j z)).card + (Cut t h (other s i j z)).card +
    2 * (bridge t h (wing s i j z) (wing s j i z)).card at eq
  omega

end FourShore
