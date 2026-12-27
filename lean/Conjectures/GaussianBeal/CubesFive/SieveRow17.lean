import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j17p0 : List Task := [
  (1384,2192252455996354377343903508351433389772671811584,0),
  (1385,34253944624943037145901776407747670165336096768,0),
  (1386,151996727801043866758761770062393897364622711717888,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p0 : j17p0.all run = true := by decide +kernel

def j17p1 : List Task := [
  (1408,2466284012995898674468726013226555213904760274944,0),
  (1409,35681192317648997058643722483918787762437750784,0),
  (1410,146150721251720255085947659977417874698860918472704,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p1 : j17p1.all run = true := by decide +kernel

def j17p2 : List Task := [
  (1411,2192252455996354377305535409323707038182443843584,0),
  (1412,35681192317648997058643708316819339153502109696,0),
  (1413,163688763200436288635015000162918429749025745928192,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p2 : j17p2.all run = true := by decide +kernel

def j17p3 : List Task := [
  (1414,2374940160662717242080994804487422805408273661952,0),
  (1415,37108440010354956937226123652431039341938081792,0),
  (1416,140304714702396643413132785246860945781776063660032,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p3 : j17p3.all run = true := by decide +kernel

def j17p4 : List Task := [
  (1417,2192252455996354377305534502629342327210546036736,0),
  (1418,34253944624943037176347496475183912213716926464,0),
  (1419,579819375161796201679928675088857399155490816,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p4 : j17p4.all run = true := by decide +kernel

def j17p5 : List Task := [
  (1440,29345455171946151936,134458685852327833209724112143260908764587863572480)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p5 : j17p5.all run = true := by decide +kernel

def j17p6 : List Task := [
  (1441,1771417448457263120384,2192252455996354377305991476616826665121695662080)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17p6 : j17p6.all run = true := by decide +kernel

def j17 : List Task := j17p0 ++ j17p1 ++ j17p2 ++ j17p3 ++ j17p4 ++ j17p5 ++ j17p6
theorem ok17 : j17.all run = true := by
  simp only [j17, List.all_append, ok17p0, ok17p1, ok17p2, ok17p3, ok17p4, ok17p5, ok17p6, Bool.and_true]

end CubesFive.Scan
