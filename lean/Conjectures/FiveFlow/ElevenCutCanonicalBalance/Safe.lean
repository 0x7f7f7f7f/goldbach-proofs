import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Geometry
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Room

-- Opposite corners in the eleven-cut route after Mazzuoccolo and Steffen.
open Finset CanonicalFlowPartitionSwitchingAux
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section
variable {t h : E → V} {c : E → Fin 4} {Z : Finset V} {m : M → V} {s : C → Finset V}
    {F : M → Finset V} {D : C → Finset M} (G : World t h c Z m s F D)
include G

omit [DecidableEq E] in
private lemma fixedSide {w : M} {k : C} (hw : w ∉ D k) {v : V} (hv : v ∈ F w) (z : M) :
    v ∈ side s k z ↔ sig w k = sig z k := by
  rw [side_mem, G.fix w k hw v hv]
  cases sig w k <;> cases sig z k <;> simp

private lemma safeSize {i j : C} {z : M} (ij : i ≠ j)
    (sm : (cell s i j z).card ≤ 8) (ok : safe D i j z) :
    9 ≤ (wing s i j z).card := by
  rcases ok with bad | free
  · obtain ⟨w, hw, out⟩ := Finset.not_subset.mp bad
    obtain ⟨hi, hj⟩ := (mem_filter.mp hw).2
    have sub : F w ⊆ wing s i j z := by
      intro v hv
      have oi : w ∉ D i := fun hwi => out (mem_union.mpr (Or.inl hwi))
      have oj : w ∉ D j := fun hwj => out (mem_union.mpr (Or.inr hwj))
      exact mem_sdiff.mpr ⟨(fixedSide G oj hv z).mpr hj, mt (fixedSide G oi hv z).mp hi⟩
    exact le_trans (by decide : 9 ≤ 11) ((G.fl w).trans (card_le_card sub))
  · obtain ⟨w, hw, out⟩ := Finset.not_subset.mp free
    have sub : F w ⊆ side s j z := fun _ hv =>
      (fixedSide G out hv z).mpr (mem_filter.mp hw).2.2
    have room := roomy t h c Z G.H G.W G.fl G.fm G.fr G.fd
      (side_rc G.W j z) (side_count G.W ij z) w sub
    have part : (cell s i j z).card + (wing s i j z).card = (side s j z).card := by
      rw [cell_swap]
      exact card_inter_add_card_sdiff _ _
    omega

private lemma safeCut {i j : C} {z : M} (ij : i ≠ j) (two : (group i j z).card = 2)
    (sm : (cell s i j z).card ≤ 8) (ok : safe D i j z) :
    11 ≤ (Cut t h (wing s i j z)).card := by
  have big := safeSize G ij sm ok
  have rc : RC t h c (wing s i j z) :=
    rc_sub t h c (side_rc G.W j z) (side_rc G.W i z)
  have few : (Z ∩ wing s i j z).card ≤ 2 := by
    rw [wing_count G.W]
    have := (sizes i j ij z).2.1
    omega
  have far := offshore t h c Z G.H G.W rc few
  by_contra hn
  have := small t h c Z G.H (card_pos.mp (by omega)) far (by omega)
  omega

end

theorem noDiag {t h : E → V} {c : E → Fin 4} {Z : Finset V} {m : M → V} {s : C → Finset V}
    {F : M → Finset V} {D : C → Finset M} (G : World t h c Z m s F D)
    {i j : C} {z : M} (ij : i ≠ j) (two : (group i j z).card = 2)
    (sm : (cell s i j z).card ≤ 8) (ok : good D i j z) :
    (diag t h s i j z).card = 0 := by
  have a := safeCut G ij two sm ok.1
  have b := safeCut G ij.symm (by rw [sw_group]; exact two)
    (by rw [cell_swap]; exact sm) ok.2
  have eq := cross_id t h (side s i z) (side s j z)
  rw [side_size G.W, side_size G.W] at eq
  change 11 + 11 = (Cut t h (wing s j i z)).card + (Cut t h (wing s i j z)).card +
    2 * (diag t h s i j z).card at eq
  omega

end FourShore
