import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j6p0 : List Task := [
  (803,41390183088472836551173863441881320576581107712,0),
  (804,169534747449014701777205985939369109274892846497792,0),
  (805,2557627865329080106887397076294791863037260201984,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p0 : j6p0.all run = true := by decide +kernel

def j6p1 : List Task := [
  (806,41390183088472836550690293114035358955519082496,0),
  (832,2192252455996354377305534502629342340404635238400,0),
  (833,31399449239531117417944725764675131218348474368,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p1 : j6p1.all run = true := by decide +kernel

def j6p2 : List Task := [
  (834,146150721251720255085947485892099850192260834525184,0),
  (835,2466284012995898674468726013226555209506680209408,0),
  (836,38535687703060916819522354383532397829023596544,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p2 : j6p2.all run = true := by decide +kernel

def j6p3 : List Task := [
  (837,151996794703279462350631707858559141718169468534784,0),
  (838,2466284012995898674468726315458009994416718086144,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p3 : j6p3.all run = true := by decide +kernel

def j6p4 : List Task := [
  (864,30444333481024552960,146150743552465453616598635940963223398238602133504)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p4 : j6p4.all run = true := by decide +kernel

def j6p5 : List Task := [
  (865,1697539555744947372032,2192252455996354377306010819432246341991546224640)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p5 : j6p5.all run = true := by decide +kernel

def j6p6 : List Task := [
  (866,1948444661134965866496,35681192317648997026466820643226641034037428224)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p6 : j6p6.all run = true := by decide +kernel

def j6p7 : List Task := [
  (867,31633283782650363904,146150698950975056555353590814509691737969528930304)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6p7 : j6p7.all run = true := by decide +kernel

def j6 : List Task := j6p0 ++ j6p1 ++ j6p2 ++ j6p3 ++ j6p4 ++ j6p5 ++ j6p6 ++ j6p7
theorem ok6 : j6.all run = true := by
  simp only [j6, List.all_append, ok6p0, ok6p1, ok6p2, ok6p3, ok6p4, ok6p5, ok6p6, ok6p7, Bool.and_true]

end CubesFive.Scan
