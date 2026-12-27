import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j55p0 : List Task := [
  (2599,2066529606314573692928,0),
  (2600,1797411662556492201984,0),
  (2601,29273397577908224000,0),
  (2602,2066492451617647886336,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p0 : j55p0.all run = true := by decide +kernel

def j55p1 : List Task := [
  (2603,1946138818125752172544,0),
  (2604,29309426374927187968,0),
  (2605,1771327657939692421120,0),
  (2606,1874656840415197528064,0),
  (2607,31579240587121917952,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p1 : j55p1.all run = true := by decide +kernel

def j55p2 : List Task := [
  (2608,1845113226859647074304,0),
  (2609,2023384277459434209280,0),
  (2610,29255383179398742016,0),
  (2611,6755399441055744,0),
  (2624,42817430781178796432251492224444667371911643136,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p2 : j55p2.all run = true := by decide +kernel

def j55p3 : List Task := [
  (2625,146150788153955850677816453827526308712865750581248,0),
  (2626,2283596308329535809724206170160488796853920333824,0),
  (2627,39962935395766876670115577472431829838228094976,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p3 : j55p3.all run = true := by decide +kernel

def j55p4 : List Task := [
  (2628,169534725148269503246582845008113746433983366823936,0),
  (2629,2192252455996354377337713803432640005529604718592,0),
  (2630,37108440010354956907999005533532830769369579520,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p4 : j55p4.all run = true := by decide +kernel

def j55p5 : List Task := [
  (2631,146150743552465453616570170756089763416142738620416,0),
  (2632,2557627865329080106891110915302113935345907138560,0),
  (2633,35681192317648997026960062377197182893921665024,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p5 : j55p5.all run = true := by decide +kernel

def j55p6 : List Task := [
  (2634,151996705500298668228138626713286895294386163154944,0),
  (2635,2283596308329535809724206170160488796852846592000,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok55p6 : j55p6.all run = true := by decide +kernel

def j55 : List Task := j55p0 ++ j55p1 ++ j55p2 ++ j55p3 ++ j55p4 ++ j55p5 ++ j55p6
theorem ok55 : j55.all run = true := by
  simp only [j55, List.all_append, ok55p0, ok55p1, ok55p2, ok55p3, ok55p4, ok55p5, ok55p6, Bool.and_true]

end CubesFive.Scan
