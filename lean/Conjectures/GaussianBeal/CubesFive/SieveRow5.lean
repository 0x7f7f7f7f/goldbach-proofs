import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j5p0 : List Task := [
  (738,140304692401651444882509605025516445465276672114688,0),
  (739,2374940160662717242080996013413242433231587901440,0),
  (740,34253944624943037178823371831388189962589437952,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p0 : j5p0.all run = true := by decide +kernel

def j5p1 : List Task := [
  (741,157842734350367478431577080610708797353912287887360,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p1 : j5p1.all run = true := by decide +kernel

def j5p2 : List Task := [
  (768,29273397577908224000,140304714702396643413160755074453607622271037341696)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p2 : j5p2.all run = true := by decide +kernel

def j5p3 : List Task := [
  (769,1771327094989738999808,2466284012995898674469163039938015897034229284864),
  (770,1950749941194226139136,34253944624943037145406116822137916640379011072)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p3 : j5p3.all run = true := by decide +kernel

def j5p4 : List Task := [
  (771,28156504870320340992,134458730453818230270969157274436806340378498170880)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p4 : j5p4.all run = true := by decide +kernel

def j5p5 : List Task := [
  (772,1771326532039785578496,2100908603663172944918299860199439565825238892544)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p5 : j5p5.all run = true := by decide +kernel

def j5p6 : List Task := [
  (773,1799718068515659317248,34253944624943037145405814590701027378373591040),
  (774,0,512917139566204332255430134706773716321173504)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p6 : j5p6.all run = true := by decide +kernel

def j5p7 : List Task := [
  (800,38535687703060916789037948689868505033197223936,0),
  (801,140304714702396643413132290493969268496609528774656,0),
  (802,2466284012995898674499666764805291208570547732480,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5p7 : j5p7.all run = true := by decide +kernel

def j5 : List Task := j5p0 ++ j5p1 ++ j5p2 ++ j5p3 ++ j5p4 ++ j5p5 ++ j5p6 ++ j5p7
theorem ok5 : j5.all run = true := by
  simp only [j5, List.all_append, ok5p0, ok5p1, ok5p2, ok5p3, ok5p4, ok5p5, ok5p6, ok5p7, Bool.and_true]

end CubesFive.Scan
