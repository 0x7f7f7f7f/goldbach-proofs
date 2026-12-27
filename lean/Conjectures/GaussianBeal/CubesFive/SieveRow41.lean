import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j41p0 : List Task := [
  (2188,2374940160662717242080995408950332612722894569472,0),
  (2189,35681192317648997059881638911371753689110806528,0),
  (2190,157842689748877081370330700825206682886852078206976,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p0 : j41p0.all run = true := by decide +kernel

def j41p1 : List Task := [
  (2191,2192252455996354377305535711555161950635914428416,0),
  (2192,35681192317648997059881657800837685167691661312,0),
  (2193,602120120360326824821464393361505760661471232,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p1 : j41p1.all run = true := by decide +kernel

def j41p2 : List Task := [
  (2208,35019990702432976896,140304670100906246351913234058402983280297157591040)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p2 : j41p2.all run = true := by decide +kernel

def j41p3 : List Task := [
  (2209,1845096056886067724288,2100908603663172944918261174572058976393199878144),
  (2210,2023383433034504077312,32826696932237077264347830852688421500775038976)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p3 : j41p3.all run = true := by decide +kernel

def j41p4 : List Task := [
  (2211,33885083596335611904,134458775055308627332215440351112226954035073122304)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p4 : j41p4.all run = true := by decide +kernel

def j41p5 : List Task := [
  (2212,1918972823698476630016,2100908603663172944918280517385172810253836746752)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p5 : j41p5.all run = true := by decide +kernel

def j41p6 : List Task := [
  (2213,2022231355954827362304,37108440010354956907522386529563988855193862144)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p6 : j41p6.all run = true := by decide +kernel

def j41p7 : List Task := [
  (2214,26967554568694530048,134458730453818230270972871089906083541976422023168)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41p7 : j41p7.all run = true := by decide +kernel

def j41 : List Task := j41p0 ++ j41p1 ++ j41p2 ++ j41p3 ++ j41p4 ++ j41p5 ++ j41p6 ++ j41p7
theorem ok41 : j41.all run = true := by
  simp only [j41, List.all_append, ok41p0, ok41p1, ok41p2, ok41p3, ok41p4, ok41p5, ok41p6, ok41p7, Bool.and_true]

end CubesFive.Scan
