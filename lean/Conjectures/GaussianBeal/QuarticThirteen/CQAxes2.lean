import Conjectures.GaussianBeal.QuarticThirteen.CQCatalog
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis6 : group ⟨2,1⟩ ⟨2,1⟩ ⟨1,0⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis7 : group ⟨2,2⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis8 : group ⟨2,3⟩ ⟨2,3⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
