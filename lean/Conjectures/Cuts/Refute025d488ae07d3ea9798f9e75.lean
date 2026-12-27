import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.S1P751HxUnitObject
import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.BoardTest

/-!
A counterexample to the universal reef construction at ledger scale.
The finite obstruction uses a common orthogonal model of seven binary
linear forms. The mesh and averaging arguments recover the hypotheses
on one family of finite representatives of the given field.

The carrier is the certified station P751, and the interface and the
binary recoding conventions are those of the R12 reserve, adapted from
openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75 :
    ¬ (Conjectures.Bsd.R12ArenaStation.XtrReefRoutedTask) :=
  ReefObstruction.no_routed_reef
