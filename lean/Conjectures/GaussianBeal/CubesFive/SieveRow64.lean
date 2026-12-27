import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j64p0 : List Task := [
  (2953,2283596308329535809693264804674110029133147799552,0),
  (2954,38535687703060916817046455415495705731925016576,0),
  (2955,151996750101789065289385405444309482587380735016960,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p0 : j64p0.all run = true := by decide +kernel

def j64p1 : List Task := [
  (2956,2557627865329080106856456617502777797494423158784,0),
  (2957,34253944624943037176347477585717980735136071680,0),
  (2958,151996794703279462350631669172932914050036951678976,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p1 : j64p1.all run = true := by decide +kernel

def j64p2 : List Task := [
  (2959,2283596308329535809693264804674109905987862265856,0),
  (2976,30408304684005588992,0),
  (2977,1845167551530152230912,0),
  (2978,1876963246374364643328,0),
  (2979,27003583365713494016,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p2 : j64p2.all run = true := by decide +kernel

def j64p3 : List Task := [
  (2980,1845131804208109977600,0),
  (2981,2097172098179202547712,0),
  (2982,31597254985631399936,0),
  (2983,2140279427912486092800,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p3 : j64p3.all run = true := by decide +kernel

def j64p4 : List Task := [
  (2984,1724777607766260842496,0),
  (2985,37361862508665634816,0),
  (2986,1919027148368981786624,0),
  (2987,1874658247790081081344,0),
  (2988,29345455171946151936,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p4 : j64p4.all run = true := by decide +kernel

def j64p5 : List Task := [
  (2989,1845132085683086688256,0),
  (2990,1799718068515659317248,0),
  (2991,522417556774977536,0),
  (3008,34253944624943037145921119220861513028241195008,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p5 : j64p5.all run = true := by decide +kernel

def j64p6 : List Task := [
  (3009,163688718598945891573768106281711524162742943481856,0),
  (3010,2374940160662717242113174407522175382988743770112,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok64p6 : j64p6.all run = true := by decide +kernel

def j64 : List Task := j64p0 ++ j64p1 ++ j64p2 ++ j64p3 ++ j64p4 ++ j64p5 ++ j64p6
theorem ok64 : j64.all run = true := by
  simp only [j64, List.all_append, ok64p0, ok64p1, ok64p2, ok64p3, ok64p4, ok64p5, ok64p6, Bool.and_true]

end CubesFive.Scan
