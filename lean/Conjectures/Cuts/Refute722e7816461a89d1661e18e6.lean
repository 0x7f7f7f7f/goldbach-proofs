import Mathlib
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve
import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Cuts.Refute722e7816461a89d1661e18e6.Contradiction

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM definitions from the frozen BSD spine and its verified dependencies. -/

noncomputable section
namespace Conjectures.Bsd.Front709.Main

open SeedEcTower TowerUnified RadcomMegaC07C08 SpineP677 SpineP677.ProdActV5
open SeedC03 (Coh)
open SeedC04 (GoodSet EvalTheory)
open RadcomC06Faithful (RRegular curveDyadic Monster)
open Integral Separation

theorem no_build [EvalTheory] [C07StageFixed] {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    [Infinite (curveDyadic T.E)] {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W]
    [W.TorComplete] [W.Scaled] {P : GoodSet} [RRegular W P] {Y : Tests T (cohN W)}
    {K b : ℝ} (ha : MarkedAtoms W b) (havoid : Avoids T W P y₀ {0} B 0 b)
    (input : C07InputFixed P Y K) : False := by
  obtain ⟨G, R, _, _, _, _, _, _, det⟩ := C07StageFixed.build input
  obtain ⟨v, hv⟩ := det.primed Cal.axes
  have hh := Cal.intensity_haar_of_ready (v := v) (R := R) (s := Cal.ys) hv.ready
  exact incompatible ha havoid hv.toActions hv.full hv.toMasks hh det.good hv.calibration

theorem no_supply [ev : EvalTheory] [stage : C07StageFixed] (supply : PhaseSupply) : False := by
  letI : Tower.Existence := Conjectures.Bsd.ClosureP03TowerExistence
  obtain ⟨T, he, laws, levels, ⟨bridge⟩⟩ := Tower.exists_tower Torsion.E
  letI : Infinite (curveDyadic T.E) := by rw [he]; exact Torsion.infinite_curveDyadic
  obtain ⟨W, o, dense, trim, mon, tor, scaled, P, reg, Y, K, _, _, input⟩ := supply T
  obtain ⟨b, c, hb, ha, changed⟩ := relabel_input input
  exact @no_build ev stage T laws levels bridge inferInstance W c.coords dense trim mon tor scaled
    P reg Y K b ha hb changed

end Conjectures.Bsd.Front709.Main
end

theorem Conjectures.Cuts.Refute722e7816461a89d1661e18e6 : ¬ (Conjectures.Bsd.SpineP677.FrontTask) := by
  rintro ⟨ev, up, supply, stage, _⟩
  exact @Conjectures.Bsd.Front709.Main.no_supply ev stage supply
