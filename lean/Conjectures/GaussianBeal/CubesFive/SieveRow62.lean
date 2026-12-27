import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j62p0 : List Task := [
  (2862,157842712049622279900953803675298727867082141073408,0),
  (2863,2648971717662261539244185710621725871593744236544,0),
  (2864,38535687703060916820760280255718329357548126208,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p0 : j62p0.all run = true := by decide +kernel

def j62p1 : List Task := [
  (2880,31615269384140881920,0),
  (2881,1845185284453685002240,0),
  (2882,1953055502728463122432,0),
  (2883,28138490471810859008,0),
  (2884,1697557851618433564672,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p1 : j62p1.all run = true := by decide +kernel

def j62p2 : List Task := [
  (2885,1804329191584133283840,0),
  (2886,30426319082515070976,0),
  (2887,2066475563119045246976,0),
  (2888,1871198357376353697792,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p2 : j62p2.all run = true := by decide +kernel

def j62p3 : List Task := [
  (2889,29327440773436669952,0),
  (2890,1992706038272763101184,0),
  (2891,1953056065678416543744,0),
  (2892,31615269384140881920,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p3 : j62p3.all run = true := by decide +kernel

def j62p4 : List Task := [
  (2893,1992723771196295872512,0),
  (2894,1946137973700822040576,0),
  (2895,29309426374927187968,0),
  (2896,475411235664297984,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p4 : j62p4.all run = true := by decide +kernel

def j62p5 : List Task := [
  (2912,38535687703060916789076634316096177564784001024,0),
  (2913,157842756651112676962199650022282937380636066840576,0),
  (2914,2192252455996354377336475882282820556732212707328,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p5 : j62p5.all run = true := by decide +kernel

def j62p6 : List Task := [
  (2915,37108440010354956907999005533532830769453465600,0),
  (2916,146150788153955850677816454129757763616591763734528,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok62p6 : j62p6.all run = true := by decide +kernel

def j62 : List Task := j62p0 ++ j62p1 ++ j62p2 ++ j62p3 ++ j62p4 ++ j62p5 ++ j62p6
theorem ok62 : j62.all run = true := by
  simp only [j62, List.all_append, ok62p0, ok62p1, ok62p2, ok62p3, ok62p4, ok62p5, ok62p6, Bool.and_true]

end CubesFive.Scan
