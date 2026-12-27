import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j52p0 : List Task := [
  (2506,1992688023874253619200,0),
  (2507,1654449677460219887616,0),
  (2508,33903097994845093888,0),
  (2509,1697593598940475817984,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p0 : j52p0.all run = true := by decide +kernel

def j52p1 : List Task := [
  (2510,1800870427070312742912,0),
  (2511,28174519268829822976,0),
  (2512,1992741785594805354496,0),
  (2513,2022231074479850651648,0),
  (2514,29273397577908224000,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p1 : j52p1.all run = true := by decide +kernel

def j52p2 : List Task := [
  (2515,439945388598755328,0),
  (2528,35681192317648997026902033937855667499396235264,0),
  (2529,140304759303887040474378572356479994178978243936256,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p2 : j52p2.all run = true := by decide +kernel

def j52p3 : List Task := [
  (2530,2374940160662717242110698536888337588176088465408,0),
  (2531,37108440010354956908018348346646660438101590016,0),
  (2532,146150765853210652147193312291808036064572964077568,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p3 : j52p3.all run = true := by decide +kernel

def j52p4 : List Task := [
  (2533,2283596308329535809724206189049954728332501188608,0),
  (2534,39962935395766876670154263098659493573772181504,0),
  (2535,140304692401651444882509149260482450751767877517312,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p4 : j52p4.all run = true := by decide +kernel

def j52p5 : List Task := [
  (2536,2466284012995898674500904714289309554587958509568,0),
  (2537,38535687703060916789076634316096159972547624960,0),
  (2538,146150765853210652147193313198502400775476125630464,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p5 : j52p5.all run = true := by decide +kernel

def j52p6 : List Task := [
  (2539,2283596308329535809725444100755041211389529030656,0),
  (2540,35681192317648997026979405190311008164640718848,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok52p6 : j52p6.all run = true := by decide +kernel

def j52 : List Task := j52p0 ++ j52p1 ++ j52p2 ++ j52p3 ++ j52p4 ++ j52p5 ++ j52p6
theorem ok52 : j52.all run = true := by
  simp only [j52, List.all_append, ok52p0, ok52p1, ok52p2, ok52p3, ok52p4, ok52p5, ok52p6, Bool.and_true]

end CubesFive.Scan
