import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j28p0 : List Task := [
  (1793,32826696932237077299003011734124626492170174464,0),
  (1794,146150721251720255085947505234912964026329777307648,0),
  (1795,2100908603663172944917805107278939349453948059648,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p0 : j28p0.all run = true := by decide +kernel

def j28p1 : List Task := [
  (1796,54235412322826475511163495325110361253430165504,0),
  (1797,163688740899691090104391742570321474096264541896704,0),
  (1798,2374940160662717242080995711181787507584078446592,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p1 : j28p1.all run = true := by decide +kernel

def j28p2 : List Task := [
  (1799,35681192317648997062357542601774928862013030400,0),
  (1800,140304781604632239005002209854015763726855212892160,0),
  (1801,2283596308329535809693265711368474726910889295872,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p2 : j28p2.all run = true := by decide +kernel

def j28p3 : List Task := [
  (1802,37108440010354956939701989563902351282800689152,0),
  (1803,146150676650229858024701280191915760231805003759616,0),
  (1804,2192252455996354377305534804860797244061996023808,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p3 : j28p3.all run = true := by decide +kernel

def j28p4 : List Task := [
  (1805,38535687703060916819522344938799432295891599360,0),
  (1806,825127572345633056236821576087989375721275392,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p4 : j28p4.all run = true := by decide +kernel

def j28p5 : List Task := [
  (1824,35056019499451940864,140304737003141841943783896610319452802653196648448)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p5 : j28p5.all run = true := by decide +kernel

def j28p6 : List Task := [
  (1825,1771362560836804542464,2283596308329535809693760464290127864718117830656)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p6 : j28p6.all run = true := by decide +kernel

def j28p7 : List Task := [
  (1826,2019926357370543800320,34253944624943037145405814590701027379447332864)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28p7 : j28p7.all run = true := by decide +kernel

def j28 : List Task := j28p0 ++ j28p1 ++ j28p2 ++ j28p3 ++ j28p4 ++ j28p5 ++ j28p6 ++ j28p7
theorem ok28 : j28.all run = true := by
  simp only [j28, List.all_append, ok28p0, ok28p1, ok28p2, ok28p3, ok28p4, ok28p5, ok28p6, ok28p7, Bool.and_true]

end CubesFive.Scan
