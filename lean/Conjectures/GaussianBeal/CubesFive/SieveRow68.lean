import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j68p0 : List Task := [
  (3144,151996727801043866758762283251404323773086024335360,0),
  (3145,2283596308329535809693265106905564923994382008320,0),
  (3146,37108440010354956940939953215020146112084312064,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p0 : j68p0.all run = true := by decide +kernel

def j68p1 : List Task := [
  (3147,146150765853210652147193807649162623157118510825472,0),
  (3148,2374940160662717242080996013413242415639385079808,0),
  (3149,38535687703060916788573843956664923293109714944,0),
  (3168,31579240587121917952,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p1 : j68p1.all run = true := by decide +kernel

def j68p2 : List Task := [
  (3169,2066512717815971053568,0),
  (3170,2241286441830128287744,0),
  (3171,32696133294709800960,0),
  (3172,1918954527824990437376,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p2 : j68p2.all run = true := by decide +kernel

def j68p3 : List Task := [
  (3173,1947291458155382308864,0),
  (3174,31597254985631399936,0),
  (3175,1845132648633040109568,0),
  (3176,1802024474474826432512,0),
  (3177,33975155588883021824,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p3 : j68p3.all run = true := by decide +kernel

def j68p4 : List Task := [
  (3178,1845095493936114302976,0),
  (3179,1799718068515659317248,0),
  (3180,29309426374927187968,0),
  (3200,41390183088472836551173863441881316178534596608,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p4 : j68p4.all run = true := by decide +kernel

def j68p5 : List Task := [
  (3201,140304714702396643413132290493969268496540809297920,0),
  (3202,2374940160662717242110698536888337588177162207232,0),
  (3203,34253944624943037145901776407747692155585429504,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p5 : j68p5.all run = true := by decide +kernel

def j68p6 : List Task := [
  (3204,140304759303887040474378572658711449082772976566272,0),
  (3205,2192252455996354377341427647162328560704675643392,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok68p6 : j68p6.all run = true := by decide +kernel

def j68 : List Task := j68p0 ++ j68p1 ++ j68p2 ++ j68p3 ++ j68p4 ++ j68p5 ++ j68p6
theorem ok68 : j68.all run = true := by
  simp only [j68, List.all_append, ok68p0, ok68p1, ok68p2, ok68p3, ok68p4, ok68p5, ok68p6, Bool.and_true]

end CubesFive.Scan
