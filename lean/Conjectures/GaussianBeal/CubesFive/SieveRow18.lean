import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j18p0 : List Task := [
  (1442,1803175988604549726208,34253944624943037145405814590664998582428368896)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p0 : j18p0.all run = true := by decide +kernel

def j18p1 : List Task := [
  (1443,28120476073301377024,175380753998338313450050428999831258023901156868096)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p1 : j18p1.all run = true := by decide +kernel

def j18p2 : List Task := [
  (1444,1771326813514762289152,2283596308329535809693702435856550969972046692352),
  (1445,1798565147011052470272,32826696932237077264347528621287561041157292032)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p2 : j18p2.all run = true := by decide +kernel

def j18p3 : List Task := [
  (1446,33903097994845093888,140304670100906246351918185813616397398438670499840)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p3 : j18p3.all run = true := by decide +kernel

def j18p4 : List Task := [
  (1447,1771380856710290735104,2740315569995442971632392631698546631353307234304)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p4 : j18p4.all run = true := by decide +kernel

def j18p5 : List Task := [
  (1448,1874657966315104370688,35681192317648997026465309485970137143931043840)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p5 : j18p5.all run = true := by decide +kernel

def j18p6 : List Task := [
  (1449,30426319082515070976,157842689748877081370358690000556184565798508953600)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p6 : j18p6.all run = true := by decide +kernel

def j18p7 : List Task := [
  (1450,2066510747491134078976,2466284012995898674469221068379663242175109398528)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18p7 : j18p7.all run = true := by decide +kernel

def j18 : List Task := j18p0 ++ j18p1 ++ j18p2 ++ j18p3 ++ j18p4 ++ j18p5 ++ j18p6 ++ j18p7
theorem ok18 : j18.all run = true := by
  simp only [j18, List.all_append, ok18p0, ok18p1, ok18p2, ok18p3, ok18p4, ok18p5, ok18p6, ok18p7, Bool.and_true]

end CubesFive.Scan
