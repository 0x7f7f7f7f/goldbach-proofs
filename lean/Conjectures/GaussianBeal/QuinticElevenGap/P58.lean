import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 37+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g37_5 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 4048090183411913345354361820⟩,
  ⟨109, 33, 8, 15312124179297113903858483540073⟩,
  ⟨109, 76, 8, 182543594197622043440820194031671⟩,
  ⟨157, 28, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨157, 129, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨181, 19, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨181, 162, 8, 1181222343964627519038317696283618805249520893348810800⟩,
  ⟨193, 81, 8, 804946750368579222070544099566061379721744791463375799298⟩,
  ⟨193, 112, 8, 4128591626442738192085869227678310896527927667815927824844⟩,
  ⟨229, 107, 7, 36389332265642869509554838214429481216018123856771367215563292419333⟩,
  ⟨229, 122, 7, 30645916262432277760140405011051065437828522045525661042204758787082⟩,
  ⟨241, 64, 7, 2706134250991414740115845624006867121768803883649628301623557645427438145⟩]

def l37_5 : List (Nat × Nat) := []

theorem a37_5 : (g37_5).all (G33.approved 37 5 11) = true := by decide +kernel

theorem s37_5_0 : G33.spanB (G33.checked g37_5 l37_5) 0 128 = true := by decide +kernel

theorem s37_5_128 : G33.spanB (G33.checked g37_5 l37_5) 128 128 = true := by decide +kernel

theorem s37_5_256 : G33.spanB (G33.checked g37_5 l37_5) 256 128 = true := by decide +kernel

theorem s37_5_384 : G33.spanB (G33.checked g37_5 l37_5) 384 128 = true := by decide +kernel

theorem s37_5_512 : G33.spanB (G33.checked g37_5 l37_5) 512 128 = true := by decide +kernel

theorem s37_5_640 : G33.spanB (G33.checked g37_5 l37_5) 640 128 = true := by decide +kernel

theorem s37_5_768 : G33.spanB (G33.checked g37_5 l37_5) 768 128 = true := by decide +kernel

theorem s37_5_896 : G33.spanB (G33.checked g37_5 l37_5) 896 128 = true := by decide +kernel

theorem s37_5_1024 : G33.spanB (G33.checked g37_5 l37_5) 1024 128 = true := by decide +kernel

theorem s37_5_1152 : G33.spanB (G33.checked g37_5 l37_5) 1152 128 = true := by decide +kernel

theorem s37_5_1280 : G33.spanB (G33.checked g37_5 l37_5) 1280 128 = true := by decide +kernel

theorem s37_5_1408 : G33.spanB (G33.checked g37_5 l37_5) 1408 128 = true := by decide +kernel

theorem s37_5_1536 : G33.spanB (G33.checked g37_5 l37_5) 1536 128 = true := by decide +kernel

theorem e37_5 : ∀ j, j < 1664 → G33.checked g37_5 l37_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s37_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s37_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s37_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s37_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s37_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s37_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s37_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s37_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s37_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s37_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s37_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s37_5_1408 (by omega) (by omega)
  exact G33.readSpan s37_5_1536 (by omega) (by omega)

theorem shut37_5 : G33.Shut 11 (37, 5) :=
  G33.finish (G33.packCert g37_5 a37_5 e37_5) (by
    intro t ht
    simp [l37_5] at ht)

end QEG
