import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j57p0 : List Task := [
  (2669,35681192317648997054929883476596715321720569856,0),
  (2670,151996705500298668228139064344433595788457337159680,0),
  (2671,2374940160662717242080995711181787516380154691584,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p0 : j57p0.all run = true := by decide +kernel

def j57p1 : List Task := [
  (2672,35681192317648997061119583673023616764935667712,0),
  (2673,146150721251720255085947524577726077860395498864640,0),
  (2674,3105690979328168701182837523077019104544307544064,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p1 : j57p1.all run = true := by decide +kernel

def j57p2 : List Task := [
  (2688,28138490471810859008,151996727801043866758793947556375512917517120045056)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p2 : j57p2.all run = true := by decide +kernel

def j57p3 : List Task := [
  (2689,1845150944506526302208,2192252455996354377305991476620285429223199342592),
  (2690,2024536917489064345600,0),
  (2691,28102461674791895040,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p3 : j57p3.all run = true := by decide +kernel

def j57p4 : List Task := [
  (2692,1771362560836804542464,0),
  (2693,2243592847789295403008,0),
  (2694,27003583365713494016,0),
  (2695,1918990838096986112000,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p4 : j57p4.all run = true := by decide +kernel

def j57p5 : List Task := [
  (2696,1797413351406352465920,0),
  (2697,29255383179398742016,0),
  (2698,1845095493936114302976,0),
  (2699,2098323893783902552064,0),
  (2700,29345455171946151936,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p5 : j57p5.all run = true := by decide +kernel

def j57p6 : List Task := [
  (2701,1918918780502948184064,0),
  (2702,1878115886403994779648,0),
  (2703,31597254985631399936,0),
  (2704,1845186691828568555520,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok57p6 : j57p6.all run = true := by decide +kernel

def j57 : List Task := j57p0 ++ j57p1 ++ j57p2 ++ j57p3 ++ j57p4 ++ j57p5 ++ j57p6
theorem ok57 : j57.all run = true := by
  simp only [j57, List.all_append, ok57p0, ok57p1, ok57p2, ok57p3, ok57p4, ok57p5, ok57p6, Bool.and_true]

end CubesFive.Scan
