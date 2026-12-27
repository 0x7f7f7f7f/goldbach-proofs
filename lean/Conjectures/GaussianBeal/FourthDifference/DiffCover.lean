import Conjectures.GaussianBeal.FourthDifference.DiffTable
namespace QuartDiff

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gates19 : List Gate := []
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert19 : good 19 gates19 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gates17 : List Gate := []
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert17 : good 17 gates17 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gates13 : List Gate := [(53, 563499709251601), (79, 37857330525270427443217)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert13 : good 13 gates13 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gates11 : List Gate := [(23, 524305), (67, 9232942186063216657)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert11 : good 11 gates11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gates7 : List Gate := [(29, 34079761), (43, 550041583633), (71, 442796171561465315353), (113, 649037185297375682997825912700945)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert7 : good 7 gates7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gates5 : List Gate := [(11, 145), (31, 152045713), (41, 206762446897), (61, 256723045832589937), (71, 189224931076933173841), (101, 158456533119727474176514064401)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert5 : good 5 gates5 = true := by decide +kernel

end QuartDiff
