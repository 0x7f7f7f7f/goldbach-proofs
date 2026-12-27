import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j60p0 : List Task := [
  (2788,1845222157675634098176,0),
  (2789,2318531901163810324480,0),
  (2790,30480362278043516928,0),
  (2791,1992724334146249293824,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p0 : j60p0.all run = true := by decide +kernel

def j60p1 : List Task := [
  (2792,1728236935230034804736,0),
  (2793,28138490471810859008,0),
  (2794,1845167551530152230912,0),
  (2795,2168652105564920217600,0),
  (2796,28156504870320340992,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p1 : j60p1.all run = true := by decide +kernel

def j60p2 : List Task := [
  (2797,1992670009475744137216,0),
  (2798,1872352123305890676736,0),
  (2799,33867069197826129920,0),
  (2800,2066618270932237549568,0),
  (2801,7318349394477056,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p2 : j60p2.all run = true := by decide +kernel

def j60p3 : List Task := [
  (2816,34253944624943037145959804847089194356071989248,0),
  (2817,146150765853210652147193312291808036064710403031040,0),
  (2818,2283596308329535809724206189049954728330353704960,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p3 : j60p3.all run = true := by decide +kernel

def j60p4 : List Task := [
  (2819,34253944624943037145901776407747674563432939520,0),
  (2820,146150743552465453616570170756089763416486336004096,0),
  (2821,2283596308329535809724206165438122313983201378304,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p4 : j60p4.all run = true := by decide +kernel

def j60p5 : List Task := [
  (2822,34253944624943037145901776407747674563432939520,0),
  (2823,151996683199553469697515485782031532453339244527616,0),
  (2824,2374940160662717242111936467482890002713844645888,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p5 : j60p5.all run = true := by decide +kernel

def j60p6 : List Task := [
  (2825,32826696932237077264882176064525856356717035520,0),
  (2826,140304714702396643413132290191737813592952235098112,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok60p6 : j60p6.all run = true := by decide +kernel

def j60 : List Task := j60p0 ++ j60p1 ++ j60p2 ++ j60p3 ++ j60p4 ++ j60p5 ++ j60p6
theorem ok60 : j60.all run = true := by
  simp only [j60, List.all_append, ok60p0, ok60p1, ok60p2, ok60p3, ok60p4, ok60p5, ok60p6, Bool.and_true]

end CubesFive.Scan
