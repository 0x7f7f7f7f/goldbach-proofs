import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j21p0 : List Task := [
  (1542,38496769614762999808,134458708153073031740347253688276339014326120611840)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p0 : j21p0.all run = true := by decide +kernel

def j21p1 : List Task := [
  (1543,2214138461801362227200,2100908603663172944918241831757792220546919825408),
  (1544,1873503918910590681088,34253944624943037145406721285083752750911586304)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p1 : j21p1.all run = true := by decide +kernel

def j21p2 : List Task := [
  (1545,29291411976417705984,146150698950975056555352352883693779793128196145152)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p2 : j21p2.all run = true := by decide +kernel

def j21p3 : List Task := [
  (1546,1918937639326387798016,2192252455996354377306030162241901411544520982528),
  (1547,1800870427070312742912,35681192317648997026464100560114493717737373696)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p3 : j21p3.all run = true := by decide +kernel

def j21p4 : List Task := [
  (1548,0,602120120360326824821591897263580115936215040),
  (1568,41390183088472836551135177815653661239066755072,0),
  (1569,157842689748877081370330225112896664532237852606464,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p4 : j21p4.all run = true := by decide +kernel

def j21p5 : List Task := [
  (1570,2192252455996354377336475901172286488211867303936,0),
  (1571,37108440010354956907960319907305158237749248000,0),
  (1572,140304670100906246351886006213606903585257342107648,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p5 : j21p5.all run = true := by decide +kernel

def j21p6 : List Task := [
  (1573,2557627865329080106888635021056443726181804539904,0),
  (1574,35681192317648997026921376750969514760347844608,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21p6 : j21p6.all run = true := by decide +kernel

def j21 : List Task := j21p0 ++ j21p1 ++ j21p2 ++ j21p3 ++ j21p4 ++ j21p5 ++ j21p6
theorem ok21 : j21.all run = true := by
  simp only [j21, List.all_append, ok21p0, ok21p1, ok21p2, ok21p3, ok21p4, ok21p5, ok21p6, Bool.and_true]

end CubesFive.Scan
