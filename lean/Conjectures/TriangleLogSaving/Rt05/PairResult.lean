import Conjectures.TriangleLogSaving.Rt05.PairTree0
import Conjectures.TriangleLogSaving.Rt05.PairTree1
import Conjectures.TriangleLogSaving.Rt05.Fixed
import Conjectures.TriangleLogSaving.Rt05.Base

namespace RTFiveFixed
open RQTenRefine RTFive

def Bad (l : List ℕ) := ∀ m ∈ l, ¬ Ext (Draw swapVal) (RQTenData.pick m)

lemma nilBad : Bad [] := by simp [Bad]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma consBad (m z : ℕ) {ms : List ℕ} (h : Cleared (frame z) 0)
    (ok : ∀ r ∈ Finset.range 49, RQTenData.rowNo z r < 64 ∧
      number.get (RQTenData.rowNo z r) ∈ RQTenPub.bSet ∪ RQTenData.pick m)
    (rest : Bad ms) : Bad (m::ms) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hr
  · exact obstruction z k ok h
  exact rest k hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem allBad : Bad BadMasks :=
  consBad 17 rows17 blocked17 (by decide +kernel) <|
  consBad 65 rows65 blocked65 (by decide +kernel) <|
  consBad 2049 rows2049 blocked2049 (by decide +kernel) <|
  consBad 6 rows6 blocked6 (by decide +kernel) <|
  consBad 18 rows18 blocked18 (by decide +kernel) <|
  consBad 66 rows66 blocked66 (by decide +kernel) <|
  consBad 2050 rows2050 blocked2050 (by decide +kernel) <|
  consBad 12 rows12 blocked12 (by decide +kernel) <|
  consBad 20 rows20 blocked20 (by decide +kernel) <|
  consBad 2052 rows2052 blocked2052 (by decide +kernel) <|
  consBad 16388 rows16388 blocked16388 (by decide +kernel) <|
  consBad 2056 rows2056 blocked2056 (by decide +kernel) <|
  consBad 272 rows272 blocked272 (by decide +kernel) <|
  consBad 2064 rows2064 blocked2064 (by decide +kernel) <|
  consBad 4112 rows4112 blocked4112 (by decide +kernel) <|
  consBad 96 rows96 blocked96 (by decide +kernel) <|
  consBad 2080 rows2080 blocked2080 (by decide +kernel) <|
  consBad 320 rows320 blocked320 (by decide +kernel) <|
  consBad 2112 rows2112 blocked2112 (by decide +kernel) <|
  consBad 16448 rows16448 blocked16448 (by decide +kernel) <|
  consBad 65600 rows65600 blocked65600 (by decide +kernel) <|
  consBad 16512 rows16512 blocked16512 (by decide +kernel) <|
  consBad 1280 rows1280 blocked1280 (by decide +kernel) <|
  consBad 2304 rows2304 blocked2304 (by decide +kernel) <|
  consBad 16640 rows16640 blocked16640 (by decide +kernel) <|
  consBad 2560 rows2560 blocked2560 (by decide +kernel) <|
  consBad 3072 rows3072 blocked3072 (by decide +kernel) <|
  consBad 5120 rows5120 blocked5120 (by decide +kernel) <|
  consBad 6144 rows6144 blocked6144 (by decide +kernel) <|
  consBad 10240 rows10240 blocked10240 (by decide +kernel) <|
  consBad 18432 rows18432 blocked18432 (by decide +kernel) <|
  consBad 34816 rows34816 blocked34816 (by decide +kernel) <|
  consBad 67584 rows67584 blocked67584 (by decide +kernel) <|
  nilBad

end RTFiveFixed
