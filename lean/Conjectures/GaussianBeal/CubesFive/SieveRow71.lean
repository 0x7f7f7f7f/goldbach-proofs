import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j71p0 : List Task := [
  (3331,2192252455996354377305535409323707038182443843584,0),
  (3332,47099173859296676107109996072415300175844605952,0),
  (3333,157842756651112676962200164117987728500070186745856,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p0 : j71p0.all run = true := by decide +kernel

def j71p1 : List Task := [
  (3334,2192252455996354377305534502629342336006622281728,0),
  (3335,37108440010354956938464073136449385218688679936,0),
  (3336,134458819656799024393433714908960949276821977825280,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p1 : j71p1.all run = true := by decide +kernel

def j71p2 : List Task := [
  (3337,2192252455996354377305534804860797244061996023808,0),
  (3338,127503895037480420769792,0),
  (3360,27039612162732457984,0),
  (3361,1845240172074143580160,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p2 : j71p2.all run = true := by decide +kernel

def j71p3 : List Task := [
  (3362,1650990068521469214720,0),
  (3363,29291411976417705984,0),
  (3364,1771326532039785578496,0),
  (3365,1798564584061099048960,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p3 : j71p3.all run = true := by decide +kernel

def j71p4 : List Task := [
  (3366,30426319082515070976,0),
  (3367,2066493296042578018304,0),
  (3368,2021079560350127357952,0),
  (3369,450359962737049600,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p4 : j71p4.all run = true := by decide +kernel

def j71p5 : List Task := [
  (3392,35681192317648997026960062377197174097828642816,0),
  (3393,140304737003141841943755431727456086241313741078528,0),
  (3394,2283596308329535809722968239565936382322606604288,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p5 : j71p5.all run = true := by decide +kernel

def j71p6 : List Task := [
  (3395,44244678473884756313271092567666476782551302144,0),
  (3396,146150721251720255085947030731528765286273859452928,0),
  (3397,2283596308329535809724206160715755831114629906432,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71p6 : j71p6.all run = true := by decide +kernel

def j71 : List Task := j71p0 ++ j71p1 ++ j71p2 ++ j71p3 ++ j71p4 ++ j71p5 ++ j71p6
theorem ok71 : j71.all run = true := by
  simp only [j71, List.all_append, ok71p0, ok71p1, ok71p2, ok71p3, ok71p4, ok71p5, ok71p6, Bool.and_true]

end CubesFive.Scan
