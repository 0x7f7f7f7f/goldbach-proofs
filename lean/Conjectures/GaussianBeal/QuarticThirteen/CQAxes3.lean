import Conjectures.GaussianBeal.QuarticThirteen.CQCatalog
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis9 : group ⟨3,0⟩ ⟨1,0⟩ ⟨1,0⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis10 : group ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem axis11 : group ⟨3,2⟩ ⟨3,2⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
