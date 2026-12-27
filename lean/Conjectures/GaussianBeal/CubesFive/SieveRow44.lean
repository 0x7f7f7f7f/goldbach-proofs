import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j44p0 : List Task := [
  (2278,2557627865329080106856456919734232705549796900864,0),
  (2279,37108440010354956937226128374797522486461202432,0),
  (2280,146150765853210652147193807649162623157120658309120,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p0 : j44p0.all run = true := by decide +kernel

def j44p1 : List Task := [
  (2281,2374940160662717242080996315644697319296695533568,0),
  (2282,42817430781178796465173082925718678254838087680,0),
  (2283,146150721251720255085947582606165419362598032244736,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p1 : j44p1.all run = true := by decide +kernel

def j44p2 : List Task := [
  (2284,2283596308329535809693265106905564932790475030528,0),
  (2285,37108440010354956940939934325554214564783980544,0),
  (2286,151996727801043866758762263908591209939024597745664,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p2 : j44p2.all run = true := by decide +kernel

def j44p3 : List Task := [
  (2287,2557627865329080106856455710808413082124529172480,0),
  (2288,35681192317648997058643713039185821885708369920,0),
  (2289,146150765853210652147193846334788850825252101423104,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p3 : j44p3.all run = true := by decide +kernel

def j44p4 : List Task := [
  (2304,35001976303923494912,146150698950975056555357304620312874468799571558400)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p4 : j44p4.all run = true := by decide +kernel

def j44p5 : List Task := [
  (2305,1918937076376434376704,2283596308329535809693741121473555266137501990912)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p5 : j44p5.all run = true := by decide +kernel

def j44p6 : List Task := [
  (2306,1872351560355937255424,39962935395766876669638958468553051119433023488)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p6 : j44p6.all run = true := by decide +kernel

def j44p7 : List Task := [
  (2307,30444333481024552960,151996727801043866758792709611392501260184094507008)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44p7 : j44p7.all run = true := by decide +kernel

def j44 : List Task := j44p0 ++ j44p1 ++ j44p2 ++ j44p3 ++ j44p4 ++ j44p5 ++ j44p6 ++ j44p7
theorem ok44 : j44.all run = true := by
  simp only [j44, List.all_append, ok44p0, ok44p1, ok44p2, ok44p3, ok44p4, ok44p5, ok44p6, ok44p7, Bool.and_true]

end CubesFive.Scan
