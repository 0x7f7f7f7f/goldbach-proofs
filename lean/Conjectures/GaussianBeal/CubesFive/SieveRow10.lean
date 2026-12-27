import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j10p0 : List Task := [
  (1059,30426319082515070976,134458708153073031740347253683996694956573437460480)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p0 : j10p0.all run = true := by decide +kernel

def j10p1 : List Task := [
  (1060,1771327657939692421120,2192252455996354377306049505059626931423585239040)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p1 : j10p1.all run = true := by decide +kernel

def j10p2 : List Task := [
  (1061,1944986459571098746880,34253944624943037145405814590719041779030556672)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p2 : j10p2.all run = true := by decide +kernel

def j10p3 : List Task := [
  (1062,36262984199587233792,134458752754563428801598488515221446888523774820352)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p3 : j10p3.all run = true := by decide +kernel

def j10p4 : List Task := [
  (1063,1845131804208109977600,2100908603663172944918241831761250985129459843072),
  (1064,7036874417766400,35681192317648997026464402791569397376104792064)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p4 : j10p4.all run = true := by decide +kernel

def j10p5 : List Task := [
  (1088,35681192317648997026960062377197187292001730560,0),
  (1089,157842734350367478431576510904416303961670349225984,0),
  (1090,2466284012995898674503380599090246798005254488064,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p5 : j10p5.all run = true := by decide +kernel

def j10p6 : List Task := [
  (1091,39962935395766876670134920285545663905174388736,0),
  (1092,163688696298200693043144964443761796610724143824896,0),
  (1093,2100908603663172944947507626031668039120955899904,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p6 : j10p6.all run = true := by decide +kernel

def j10p7 : List Task := [
  (1094,35681192317648997026921376750969501566191534080,0),
  (1095,163688740899691090104391247817429796810829571555328,0),
  (1096,2374940160662717242080987980667854944448154697728,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10p7 : j10p7.all run = true := by decide +kernel

def j10 : List Task := j10p0 ++ j10p1 ++ j10p2 ++ j10p3 ++ j10p4 ++ j10p5 ++ j10p6 ++ j10p7
theorem ok10 : j10.all run = true := by
  simp only [j10, List.all_append, ok10p0, ok10p1, ok10p2, ok10p3, ok10p4, ok10p5, ok10p6, ok10p7, Bool.and_true]

end CubesFive.Scan
