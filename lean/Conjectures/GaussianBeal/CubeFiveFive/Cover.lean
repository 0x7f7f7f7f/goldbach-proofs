import Conjectures.GaussianBeal.CubeFiveFive.Grid0
import Conjectures.GaussianBeal.CubeFiveFive.Grid1
import Conjectures.GaussianBeal.CubeFiveFive.Grid2
import Conjectures.GaussianBeal.CubeFiveFive.Grid3
import Conjectures.GaussianBeal.CubeFiveFive.Grid4
import Conjectures.GaussianBeal.CubeFiveFive.Grid5
import Conjectures.GaussianBeal.CubeFiveFive.Grid6
import Conjectures.GaussianBeal.CubeFiveFive.Grid7
import Conjectures.GaussianBeal.CubeFiveFive.Grid8
import Conjectures.GaussianBeal.CubeFiveFive.Grid9
import Conjectures.GaussianBeal.CubeFiveFive.Grid10
import Conjectures.GaussianBeal.CubeFiveFive.Grid11
import Conjectures.GaussianBeal.CubeFiveFive.Grid12
import Conjectures.GaussianBeal.CubeFiveFive.Grid13
import Conjectures.GaussianBeal.CubeFiveFive.Grid14
import Conjectures.GaussianBeal.CubeFiveFive.Grid15
import Conjectures.GaussianBeal.CubeFiveFive.Grid16
import Conjectures.GaussianBeal.CubeFiveFive.Grid17
import Conjectures.GaussianBeal.CubeFiveFive.Grid18
import Conjectures.GaussianBeal.CubeFiveFive.Grid19
import Conjectures.GaussianBeal.CubeFiveFive.Grid20
import Conjectures.GaussianBeal.CubeFiveFive.Grid21
import Conjectures.GaussianBeal.CubeFiveFive.Grid22
import Conjectures.GaussianBeal.CubeFiveFive.Grid23
import Conjectures.GaussianBeal.CubeFiveFive.Grid24
import Conjectures.GaussianBeal.CubeFiveFive.Grid25
import Conjectures.GaussianBeal.CubeFiveFive.Grid26
import Conjectures.GaussianBeal.CubeFiveFive.Grid27
import Conjectures.GaussianBeal.CubeFiveFive.Grid28
import Conjectures.GaussianBeal.CubeFiveFive.Grid29
import Conjectures.GaussianBeal.CubeFiveFive.Grid30
import Conjectures.GaussianBeal.CubeFiveFive.Grid31
import Conjectures.GaussianBeal.CubeFiveFive.Grid32
import Conjectures.GaussianBeal.CubeFiveFive.Grid33
import Conjectures.GaussianBeal.CubeFiveFive.Grid34
import Conjectures.GaussianBeal.CubeFiveFive.Grid35
import Conjectures.GaussianBeal.CubeFiveFive.Grid36
import Conjectures.GaussianBeal.CubeFiveFive.Grid37
import Conjectures.GaussianBeal.CubeFiveFive.Grid38
import Conjectures.GaussianBeal.CubeFiveFive.Grid39
import Conjectures.GaussianBeal.CubeFiveFive.Grid40
import Conjectures.GaussianBeal.CubeFiveFive.Grid41
import Conjectures.GaussianBeal.CubeFiveFive.Grid42
import Conjectures.GaussianBeal.CubeFiveFive.Grid43
import Conjectures.GaussianBeal.CubeFiveFive.Grid44
import Conjectures.GaussianBeal.CubeFiveFive.Grid45
import Conjectures.GaussianBeal.CubeFiveFive.Grid46
import Conjectures.GaussianBeal.CubeFiveFive.Grid47
import Conjectures.GaussianBeal.CubeFiveFive.Grid48
import Conjectures.GaussianBeal.CubeFiveFive.Grid49
import Conjectures.GaussianBeal.CubeFiveFive.Grid50
import Conjectures.GaussianBeal.CubeFiveFive.Grid51
import Conjectures.GaussianBeal.CubeFiveFive.Grid52
import Conjectures.GaussianBeal.CubeFiveFive.Grid53
import Conjectures.GaussianBeal.CubeFiveFive.Grid54
import Conjectures.GaussianBeal.CubeFiveFive.Grid55
import Conjectures.GaussianBeal.CubeFiveFive.Grid56
import Conjectures.GaussianBeal.CubeFiveFive.Grid57
import Conjectures.GaussianBeal.CubeFiveFive.Grid58
import Conjectures.GaussianBeal.CubeFiveFive.Grid59
import Conjectures.GaussianBeal.CubeFiveFive.Grid60
import Conjectures.GaussianBeal.CubeFiveFive.Grid61
namespace G355

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem allCases (j u : ℕ) (hj : j < 4) (hu : u < 29) : Case j u := by
  interval_cases j <;> interval_cases u
  · intro v hv; change v < 0 at hv; omega
  · exact case0_1
  · exact case0_2
  · exact case0_3
  · exact case0_4
  · exact case0_5
  · exact case0_6
  · exact case0_7
  · exact case0_8
  · exact case0_9
  · exact case0_10
  · exact case0_11
  · exact case0_12
  · exact case0_13
  · exact case0_14
  · exact case0_15
  · exact case0_16
  · exact case0_17
  · exact case0_18
  · exact case0_19
  · exact case0_20
  · exact case0_21
  · exact case0_22
  · exact case0_23
  · exact case0_24
  · exact case0_25
  · exact case0_26
  · exact case0_27
  · exact case0_28
  · intro v hv; change v < 0 at hv; omega
  · exact case1_1
  · exact case1_2
  · exact case1_3
  · exact case1_4
  · exact case1_5
  · exact case1_6
  · exact case1_7
  · exact case1_8
  · exact case1_9
  · exact case1_10
  · exact case1_11
  · exact case1_12
  · exact case1_13
  · exact case1_14
  · exact case1_15
  · exact case1_16
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · exact case2_1
  · exact case2_2
  · exact case2_3
  · exact case2_4
  · exact case2_5
  · exact case2_6
  · exact case2_7
  · exact case2_8
  · exact case2_9
  · exact case2_10
  · exact case2_11
  · exact case2_12
  · exact case2_13
  · exact case2_14
  · exact case2_15
  · exact case2_16
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · exact case3_1
  · exact case3_2
  · exact case3_3
  · exact case3_4
  · exact case3_5
  · exact case3_6
  · exact case3_7
  · exact case3_8
  · exact case3_9
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega
  · intro v hv; change v < 0 at hv; omega

end G355
