import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j7p0 : List Task := [
  (868,1845167833005128941568,2283596308329535809693760464286669100135577812992)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p0 : j7p0.all run = true := by decide +kernel

def j7p1 : List Task := [
  (869,2019926638845520510976,31399449239531117383291056040495430252351193088)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p1 : j7p1.all run = true := by decide +kernel

def j7p2 : List Task := [
  (870,30408304684005588992,146150721251720255085975494405540100075625438511104)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p2 : j7p2.all run = true := by decide +kernel

def j7p3 : List Task := [
  (896,35681192317648997027018090816538680696294604800,0),
  (897,140304737003141841943755431727456086241382460555264,0),
  (898,2100908603663172944953697349839927354843677589504,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p3 : j7p3.all run = true := by decide +kernel

def j7p4 : List Task := [
  (899,38535687703060916789250719634120679767811293184,0),
  (900,157842734350367478431576507882101754925097412460544,0),
  (901,2192252455996354377343903513073799872644464508928,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p4 : j7p4.all run = true := by decide +kernel

def j7p5 : List Task := [
  (902,35681192317648997026960062377197169699798908928,0),
  (903,624420865558857447963000111634154122167451648,0),
  (928,2192252455996354377305535107092252134525217275904,0),
  (929,34253944624943037180061302425940604566917611520,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p5 : j7p5.all run = true := by decide +kernel

def j7p6 : List Task := [
  (930,140304714702396643413132727218421604279569235312640,0),
  (931,2192252455996354377305534804860797226469776424960,0),
  (932,38535687703060916818284419066613500286330732544,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p6 : j7p6.all run = true := by decide +kernel

def j7p7 : List Task := [
  (933,140304759303887040474379087661110604912560502210560,0),
  (934,2466284012995898674468726315458010099969918238720,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7p7 : j7p7.all run = true := by decide +kernel

def j7 : List Task := j7p0 ++ j7p1 ++ j7p2 ++ j7p3 ++ j7p4 ++ j7p5 ++ j7p6 ++ j7p7
theorem ok7 : j7.all run = true := by
  simp only [j7, List.all_append, ok7p0, ok7p1, ok7p2, ok7p3, ok7p4, ok7p5, ok7p6, ok7p7, Bool.and_true]

end CubesFive.Scan
