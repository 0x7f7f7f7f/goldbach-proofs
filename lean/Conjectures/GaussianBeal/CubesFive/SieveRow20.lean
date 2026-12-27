import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j20p0 : List Task := [
  (1510,2374940160662717242080995408950332608324831281152,0),
  (1511,35681192317648997058643717761552304755353583616,0),
  (1512,157842801252603074023446543903489842967126101458944,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p0 : j20p0.all run = true := by decide +kernel

def j20p1 : List Task := [
  (1513,2100908603663172944917804502816029555333466685440,0),
  (1514,34253944624943037176347501197550395014642663424,0),
  (1515,134458752754563428801564309644619245165802107699200,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p1 : j20p1.all run = true := by decide +kernel

def j20p2 : List Task := [
  (1536,30444333481024552960,140304647800161047821301233973445972980505757351936)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p2 : j20p2.all run = true := by decide +kernel

def j20p3 : List Task := [
  (1537,1919009696920425725952,2192252455996354377306068847869282000976559996928)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p3 : j20p3.all run = true := by decide +kernel

def j20p4 : List Task := [
  (1538,1948444661134965866496,34253944624943037145406721285119781547930550272)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p4 : j20p4.all run = true := by decide +kernel

def j20p5 : List Task := [
  (1539,31597254985631399936,134458641250837436148477829081195308045536356990976)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p5 : j20p5.all run = true := by decide +kernel

def j20p6 : List Task := [
  (1540,1845149818606619459584,2100908603663172944918261174570906054613715124224)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p6 : j20p6.all run = true := by decide +kernel

def j20p7 : List Task := [
  (1541,1799717505565705895936,34253944624943037145406721285101767151568551936)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20p7 : j20p7.all run = true := by decide +kernel

def j20 : List Task := j20p0 ++ j20p1 ++ j20p2 ++ j20p3 ++ j20p4 ++ j20p5 ++ j20p6 ++ j20p7
theorem ok20 : j20.all run = true := by
  simp only [j20, List.all_append, ok20p0, ok20p1, ok20p2, ok20p3, ok20p4, ok20p5, ok20p6, ok20p7, Bool.and_true]

end CubesFive.Scan
