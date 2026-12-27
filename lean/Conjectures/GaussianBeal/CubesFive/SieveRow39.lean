import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j39p0 : List Task := [
  (2121,35001976303923494912,134458663551582634679103446496918364772821905702912)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p0 : j39p0.all run = true := by decide +kernel

def j39p1 : List Task := [
  (2122,1918918499027971473408,2192252455996354377305991476615673743410930384896)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p1 : j39p1.all run = true := by decide +kernel

def j39p2 : List Task := [
  (2123,2167499184060313370624,32826696932237077264347528621197489049683623936)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p2 : j39p2.all run = true := by decide +kernel

def j39p3 : List Task := [
  (2124,35128077093489868800,140304670100906246351913234062830202135064363401216),
  (2125,1845222720625587519488,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p3 : j39p3.all run = true := by decide +kernel

def j39p4 : List Task := [
  (2126,1724777326291284131840,0),
  (2127,29273397577908224000,0),
  (2128,457396837154816000,0),
  (2144,39962935395766876670115577472431829838211317760,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p4 : j39p4.all run = true := by decide +kernel

def j39p5 : List Task := [
  (2145,134458685852327833209694409627385863769899170529280,0),
  (2146,2374940160662717242110698541610704071047881162752,0),
  (2147,34253944624943037145921119220861535018456973312,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p5 : j39p5.all run = true := by decide +kernel

def j39p6 : List Task := [
  (2148,151996750101789065289384910086954895494766468792320,0),
  (2149,2100908603663172944948745566070953419396928765952,0),
  (2150,35681192317648997026921376750969505964254822400,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p6 : j39p6.all run = true := by decide +kernel

def j39p7 : List Task := [
  (2151,140304670100906246351886006818069813392434490507264,0),
  (2152,2648971717662261539273889443022640654361575817216,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok39p7 : j39p7.all run = true := by decide +kernel

def j39 : List Task := j39p0 ++ j39p1 ++ j39p2 ++ j39p3 ++ j39p4 ++ j39p5 ++ j39p6 ++ j39p7
theorem ok39 : j39.all run = true := by
  simp only [j39, List.all_append, ok39p0, ok39p1, ok39p2, ok39p3, ok39p4, ok39p5, ok39p6, ok39p7, Bool.and_true]

end CubesFive.Scan
