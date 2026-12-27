import Conjectures.GaussianBeal.QuarticThirteen.CQCatalog
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis12 : group ⟨3,3⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis13 : group ⟨4,0⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis14 : group ⟨4,1⟩ ⟨4,1⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
