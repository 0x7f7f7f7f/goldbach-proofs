import Conjectures.Goldbach.LiLiuRampFloor.Checks.Compact10000000
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Sliding
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData12790466
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData20690216
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData32752846
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData50183564
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData69651516
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData91569884
import Conjectures.Goldbach.LiLiuRampFloor.Checks.SlideData101048208

section

namespace CentralRamp.Kernel2

theorem floorThrough12790466 {X : ℕ} (hl : 128 ≤ X) (hu : X ≤ 12790466) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  rcases le_or_gt X 10000000 with h | h
  · exact floor_of_proved Calc.Compact.proved10000000 hl h he
  exact Calc.Slide.floor Calc.Slide.Run12790466.certified12790466 (by omega) (by omega) he

end CentralRamp.Kernel2

end

section

namespace CentralRamp.Kernel2

theorem floorThrough100000000 {X : ℕ} (hl : 128 ≤ X) (hu : X ≤ 100000000) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  rcases le_or_gt X 12790466 with h | h
  · exact floorThrough12790466 hl h he
  rcases le_or_gt X 20690216 with h | h
  · exact Calc.Slide.floor Calc.Slide.Run20690216.certified20690216 (by omega) h he
  rcases le_or_gt X 32752846 with h | h
  · exact Calc.Slide.floor Calc.Slide.Run32752846.certified32752846 (by omega) h he
  rcases le_or_gt X 50183564 with h | h
  · exact Calc.Slide.floor Calc.Slide.Run50183564.certified50183564 (by omega) h he
  rcases le_or_gt X 69651516 with h | h
  · exact Calc.Slide.floor Calc.Slide.Run69651516.certified69651516 (by omega) h he
  rcases le_or_gt X 91569884 with h | h
  · exact Calc.Slide.floor Calc.Slide.Run91569884.certified91569884 (by omega) h he
  exact Calc.Slide.floor Calc.Slide.Run101048208.certified101048208 (by omega) (by omega) he

end CentralRamp.Kernel2

end
