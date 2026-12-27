import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j16p0 : List Task := [
  (1349,1802022785624966168576,39962935395766876669639562931444844036584636416)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p0 : j16p0.all run = true := by decide +kernel

def j16p1 : List Task := [
  (1350,29273397577908224000,140304714702396643413161993004974371648738928099328)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p1 : j16p1.all run = true := by decide +kernel

def j16p2 : List Task := [
  (1351,1771398871108800217088,2374940160662717242081471423525240483824919379968),
  (1352,2169804745594550353920,35681192317648997026464402791605426177418723328)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p2 : j16p2.all run = true := by decide +kernel

def j16p3 : List Task := [
  (1353,33903097994845093888,134458685852327833209725350083226406324142994358272)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p3 : j16p3.all run = true := by decide +kernel

def j16p4 : List Task := [
  (1354,456833887201394688,2831659422328624404020084248119392494957426114560),
  (1376,37108440010354956907979662720418992304510992384,0),
  (1377,157842734350367478431576509393259029443246441889792,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p4 : j16p4.all run = true := by decide +kernel

def j16p5 : List Task := [
  (1378,2192252455996354377337713808155006488397102448640,0),
  (1379,38535687703060916789037948689868491838957027328,0),
  (1380,157842756651112676962199650022282937380636066840576,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p5 : j16p5.all run = true := by decide +kernel

def j16p6 : List Task := [
  (1381,2831659422328624404051825941357846240976227532800,0),
  (1382,41390183088472836551154520628767495305862053888,0),
  (1383,163688763200436288635014389353148069459259797012480,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16p6 : j16p6.all run = true := by decide +kernel

def j16 : List Task := j16p0 ++ j16p1 ++ j16p2 ++ j16p3 ++ j16p4 ++ j16p5 ++ j16p6
theorem ok16 : j16.all run = true := by
  simp only [j16, List.all_append, ok16p0, ok16p1, ok16p2, ok16p3, ok16p4, ok16p5, ok16p6, Bool.and_true]

end CubesFive.Scan
