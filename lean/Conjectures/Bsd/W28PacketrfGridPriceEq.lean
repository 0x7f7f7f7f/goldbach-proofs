import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det

open Conjectures.Bsd

namespace E134Aux

theorem fmeet_le_init {L : Type*} [SemilatticeInf L] {ι : Type*} (hi : L)
    (s : Finset ι) (f : ι → L) : RadcomMegaC04C06.fmeet hi s f ≤ hi := by
  classical
  induction s using Finset.induction with
  | empty => simp [RadcomMegaC04C06.fmeet]
  | insert a s ha ih =>
      rw [RadcomMegaC04C06.fmeet, Finset.fold_insert ha]
      exact inf_le_right.trans ih

theorem fmeet_le_of_mem {L : Type*} [SemilatticeInf L] {ι : Type*} (hi : L)
    (s : Finset ι) (f : ι → L) {a : ι} (ha : a ∈ s) :
    RadcomMegaC04C06.fmeet hi s f ≤ f a := by
  classical
  induction s using Finset.induction with
  | empty => simp at ha
  | insert b s hb ih =>
      rw [RadcomMegaC04C06.fmeet, Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact inf_le_left
      · exact inf_le_right.trans (ih ha')

theorem le_fmeet {L : Type*} [SemilatticeInf L] {ι : Type*} {x hi : L}
    (s : Finset ι) (f : ι → L) (hhi : x ≤ hi) (hf : ∀ a ∈ s, x ≤ f a) :
    x ≤ RadcomMegaC04C06.fmeet hi s f := by
  classical
  induction s using Finset.induction with
  | empty => simpa [RadcomMegaC04C06.fmeet] using hhi
  | insert a s ha ih =>
      rw [RadcomMegaC04C06.fmeet, Finset.fold_insert ha]
      exact le_inf (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem cell_eq {L : Type*} [Lattice L] {E : SeedEcTower.Curve} (lo : L) (a : ℕ → ℝ)
    (P : ℕ → RadcomC06Faithful.curveDyadic E → ℝ → L) (I : Finset ℕ) (n : ℕ) :
    RadcomMegaC07C08.PacketGrid.cell lo a P I n =
      RadcomMegaC04C06.gridCell lo a P I n := rfl

theorem ker_le_gridKer {C : SeedC03.Sheet} {E : SeedEcTower.Curve}
    (lo hi : C.Cut) (a : ℕ → ℝ) (P : ℕ → RadcomC06Faithful.curveDyadic E → ℝ → C.Cut)
    (I : Finset ℕ) (n : ℕ) (cells : Set (I → RadcomC06Faithful.curveGrid E (2 ^ n))) :
    RadcomMegaC07C08.PacketGrid.ker lo hi a P I n cells ≤
      RadcomMegaC04C06.gridKer lo hi a P I n cells ∧
    (cells.Finite → RadcomMegaC07C08.PacketGrid.ker lo hi a P I n cells =
      RadcomMegaC04C06.gridKer lo hi a P I n cells) := by
  have hker_le_hi : RadcomMegaC07C08.PacketGrid.ker lo hi a P I n cells ≤ hi := by
    unfold RadcomMegaC07C08.PacketGrid.ker
    split_ifs with h
    · exact le_rfl
    · exact inf_le_left
  by_cases hfin : cells.Finite
  · have heq : RadcomMegaC07C08.PacketGrid.ker lo hi a P I n cells =
        RadcomMegaC04C06.gridKer lo hi a P I n cells := by
      by_cases hempty : cells = ∅
      · subst hempty
        unfold RadcomMegaC07C08.PacketGrid.ker RadcomMegaC04C06.gridKer
        simp [RadcomMegaC04C06.fmeet]
      · obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        have hex : ∃ m, IsGLB (RadcomMegaC04C06.gridCell lo a P I n '' cells) m :=
          ⟨RadcomMegaC04C06.fmeet (RadcomMegaC04C06.gridCell lo a P I n x0)
              hfin.toFinset (RadcomMegaC04C06.gridCell lo a P I n),
            fun y hy => by
              obtain ⟨x, hx, rfl⟩ := hy
              exact fmeet_le_of_mem _ _ _ (hfin.mem_toFinset.mpr hx),
            fun z hz => le_fmeet _ _
              (hz ⟨x0, hx0, rfl⟩)
              (fun x hx => hz ⟨x, hfin.mem_toFinset.mp hx, rfl⟩)⟩
        have hglb : IsGLB (RadcomMegaC04C06.gridCell lo a P I n '' cells)
            (sInf (RadcomMegaC04C06.gridCell lo a P I n '' cells)) :=
          Classical.epsilon_spec hex
        unfold RadcomMegaC07C08.PacketGrid.ker RadcomMegaC04C06.gridKer
        rw [if_neg hempty, dif_pos hfin, cell_eq]
        apply le_antisymm
        · apply le_fmeet
          · exact inf_le_left
          · intro x hx
            exact inf_le_right.trans
              (hglb.1 ⟨x, hfin.mem_toFinset.mp hx, rfl⟩)
        · apply le_inf (fmeet_le_init hi hfin.toFinset _)
          apply hglb.2
          rintro y ⟨x, hx, rfl⟩
          exact fmeet_le_of_mem hi hfin.toFinset _
            (hfin.mem_toFinset.mpr hx)
    exact ⟨heq.le, fun _ => heq⟩
  · refine ⟨?_, fun h => absurd h hfin⟩
    unfold RadcomMegaC04C06.gridKer
    rw [dif_neg hfin]
    exact hker_le_hi

end E134Aux

theorem Conjectures.Bsd.W28PacketrfGridPriceEq : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (s : Finset ℕ) (g : Conjectures.Bsd.RadcomMegaC07C08.GridTest E), Conjectures.Bsd.SpineP677.gridCutFixed q s g ≤ Conjectures.Bsd.RadcomMegaC04C06.pktGridCut q s ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩ ∧ (g.cells.Finite → Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice q s ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩ = Conjectures.Bsd.SpineP677.gridPriceFixed q s g)) := by
  intro W _ P _ E q s g
  have hS : RadcomMegaC07C08.PacketRFExt.S q g.A g.B g.B.mass =
      RadcomMegaC04C06.pktS q g.A g.B g.B.mass := rfl
  have hgS : (RadcomMegaC07C08.PacketRFExt.gS q g.A g.B g.B.mass).full =
      (RadcomMegaC04C06.pktGS q g.A g.B g.B.mass).full := rfl
  have hker := E134Aux.ker_le_gridKer (C := W.G) ⊥
    (RadcomMegaC04C06.pktGS q g.A g.B g.B.mass).full (SpineP677.gridAFixed g s)
    (fun i => q.cut g.A g.B g.B.mass (g.v i)) g.I g.n g.cells
  have hcut : SpineP677.gridCutFixed q s g ≤
        RadcomMegaC04C06.pktGridCut q s ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩ ∧
      (g.cells.Finite → SpineP677.gridCutFixed q s g =
        RadcomMegaC04C06.pktGridCut q s ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩) := by
    constructor
    · show RadcomMegaC07C08.PacketGrid.ker ⊥
          (RadcomMegaC07C08.PacketRFExt.gS q g.A g.B g.B.mass).full
          (SpineP677.gridAFixed g s) (fun i => q.cut g.A g.B g.B.mass (g.v i))
          g.I g.n g.cells ≤ _
      rw [hgS]
      exact hker.1
    · intro hfin
      show RadcomMegaC07C08.PacketGrid.ker ⊥
          (RadcomMegaC07C08.PacketRFExt.gS q g.A g.B g.B.mass).full
          (SpineP677.gridAFixed g s) (fun i => q.cut g.A g.B g.B.mass (g.v i))
          g.I g.n g.cells = _
      rw [hgS]
      exact hker.2 hfin
  refine ⟨hcut.1, fun hfin => ?_⟩
  show RadcomMegaC04C06.cohQdeg W (RadcomMegaC04C06.pktS q g.A g.B g.B.mass)
      (RadcomMegaC04C06.pktGridCut q s ⟨g.A, g.B, g.I, g.v, g.n, g.cells⟩) =
    RadcomMegaC07C08.CohExt.qdeg W (RadcomMegaC07C08.PacketRFExt.S q g.A g.B g.B.mass)
      (SpineP677.gridCutFixed q s g)
  unfold RadcomMegaC04C06.cohQdeg RadcomMegaC07C08.CohExt.qdeg
  rw [hS, hcut.2 hfin]
