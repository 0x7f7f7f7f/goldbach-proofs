import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Geometry
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Room

-- Opposite doubles in the eleven-cut route after Mazzuoccolo and Steffen.
open Finset CanonicalFlowPartitionSwitchingAux
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem chooseCorner {t h : E → V} {c : E → Fin 4} {Z : Finset V}
    {m : M → V} {s : C → Finset V} {F : M → Finset V} {D : C → Finset M}
    (G : World t h c Z m s F D) (i j : C) :
    ∃ z : M, i ≠ j → (group i j z).card = 2 ∧ (cell s i j z).card ≤ 8 := by
  by_cases hij : i = j
  · exact ⟨0, fun hn => (hn hij).elim⟩
  obtain ⟨u,hu⟩ := has_two i j hij
  have ha := (sizes i j hij u).1.symm.trans hu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (anti i j u).card by omega)
  have eq := (diff_cell (s := s) hv).1
  have cnt : (group i j v).card = 2 := by
    rw [← cell_count G.W, eq, other_count G.W, ha]
  have total := opp_id t h (side s i u) (side s j u)
  rw [side_size G.W, side_size G.W] at total
  have pick : ∃ z : M, (group i j z).card = 2 ∧ (Cut t h (cell s i j z)).card ≤ 11 := by
    by_cases b : (Cut t h (cell s i j u)).card ≤ 11
    · exact ⟨u,hu,b⟩
    refine ⟨v,cnt,?_⟩
    rw [eq]
    unfold cell at b
    unfold other
    omega
  obtain ⟨z,hz,hcut⟩ := pick
  refine ⟨z, fun _ => ⟨hz,?_⟩⟩
  have rc : RC t h c (cell s i j z) :=
    rc_cap t h c (side_rc G.W i z) (side_rc G.W j z)
  have marks := (cell_count G.W i j z).trans hz
  obtain ⟨hsize,hpar,_⟩ := mass t h c Z G.H rc
  have he := offshore t h c Z G.H G.W rc marks.le
  have hd : (Cut t h (cell s i j z)).card ≤ 10 := by omega
  have hs := small t h c Z G.H (card_pos.mp (by omega)) he hd
  omega

theorem select {t h : E → V} {c : E → Fin 4} {Z : Finset V} {m : M → V} {s : C → Finset V}
    {F : M → Finset V} {D : C → Finset M} (G : World t h c Z m s F D) :
    ∃ f, Choice D f ∧ ∀ i j, i ≠ j → (cell s i j (f i j)).card ≤ 8 := by
  choose g hg using chooseCorner G
  let f : C → C → M := fun i j => g (min i j) (max i j)
  have symm (i j : C) : f i j = f j i := by
    unfold f
    rw [min_comm, max_comm]
  have pick (i j : C) (ne : i ≠ j) :
      (group i j (f i j)).card = 2 ∧ (cell s i j (f i j)).card ≤ 8 := by
    rcases le_total i j with hle | hle
    · simpa only [f, min_eq_left hle, max_eq_right hle] using hg i j ne
    · rw [sw_group i j, cell_swap s i j]
      simpa only [f, min_eq_right hle, max_eq_left hle] using hg j i ne.symm
  refine ⟨f, ⟨symm, fun i j ne => (pick i j ne).1, ?_⟩, fun i j ne => (pick i j ne).2⟩
  intro i j ne w hw
  obtain ⟨_,hi,hj⟩ := mem_filter.mp hw
  by_contra hn
  have si : w ∉ D i := fun a => hn (mem_union_left _ a)
  have sj : w ∉ D j := fun a => hn (mem_union_right _ a)
  have sub : F w ⊆ cell s i j (f i j) := by
    intro x hx
    rw [cell, mem_inter, side_mem, side_mem, ← hi, ← hj]
    exact ⟨G.fix w i si x hx, G.fix w j sj x hx⟩
  have bad := (G.fl w).trans ((card_le_card sub).trans (pick i j ne).2)
  omega

end FourShore
