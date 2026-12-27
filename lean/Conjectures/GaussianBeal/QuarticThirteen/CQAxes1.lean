import Conjectures.GaussianBeal.QuarticThirteen.CQCatalog
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis3 : group ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis4 : group ⟨1,4⟩ ⟨1,4⟩ ⟨1,0⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis5 : group ⟨2,0⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
