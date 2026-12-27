import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j54p0 : List Task := [
  (2572,2374940160662717242080996617876152222954022764544,0),
  (2573,37108440010354956940939939047920697846746054656,0),
  (2574,134458685852327833209694981751529996391053713735680,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p0 : j54p0.all run = true := by decide +kernel

def j54p1 : List Task := [
  (2575,2557627865329080106856455710808413090920622194688,0),
  (2576,37108440010354956939701984841535868275716521984,0),
  (2577,146150721251720255085947543920539191694459072937984,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p1 : j54p1.all run = true := by decide +kernel

def j54p2 : List Task := [
  (2578,2192252455996354377305534804860797235265919778816,0),
  (2579,34253944624943037145398981325949955014316261376,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p2 : j54p2.all run = true := by decide +kernel

def j54p3 : List Task := [
  (2592,30408304684005588992,146150765853210652147226729251153311276761572442112)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p3 : j54p3.all run = true := by decide +kernel

def j54p4 : List Task := [
  (2593,1845131804208109977600,2100908603663172944918319203014859242832528408576),
  (2594,1802023067099942879232,31399449239531117383289544883256940763975516160)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p4 : j54p4.all run = true := by decide +kernel

def j54p5 : List Task := [
  (2595,29273397577908224000,151996683199553469697546426540029742372407887265792)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p5 : j54p5.all run = true := by decide +kernel

def j54p6 : List Task := [
  (2596,1918919624927878316032,2374940160662717242081510109145703544366756265984)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p6 : j54p6.all run = true := by decide +kernel

def j54p7 : List Task := [
  (2597,1873504481860544102400,32826696932237077264347830852778493493322448896),
  (2598,30426319082515070976,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54p7 : j54p7.all run = true := by decide +kernel

def j54 : List Task := j54p0 ++ j54p1 ++ j54p2 ++ j54p3 ++ j54p4 ++ j54p5 ++ j54p6 ++ j54p7
theorem ok54 : j54.all run = true := by
  simp only [j54, List.all_append, ok54p0, ok54p1, ok54p2, ok54p3, ok54p4, ok54p5, ok54p6, ok54p7, Bool.and_true]

end CubesFive.Scan
