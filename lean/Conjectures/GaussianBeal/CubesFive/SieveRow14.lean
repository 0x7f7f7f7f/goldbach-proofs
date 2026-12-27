import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j14p0 : List Task := [
  (1254,28138490471810859008,175380753998338313450054142815079173153122456436736)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p0 : j14p0.all run = true := by decide +kernel

def j14p1 : List Task := [
  (1255,1771327657939692421120,2192252455996354377305991476616826664778098278400)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p1 : j14p1.all run = true := by decide +kernel

def j14p2 : List Task := [
  (1256,1800870708545289453568,42817430781178796431756134870289791113821683712)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p2 : j14p2.all run = true := by decide +kernel

def j14p3 : List Task := [
  (1257,30408304684005588992,157842712049622279900981831522033570784858211352576),
  (1280,32826696932237077264824147625184354156448579584,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p3 : j14p3.all run = true := by decide +kernel

def j14p4 : List Task := [
  (1281,140304714702396643413132289285043448881774195638272,0),
  (1282,2283596308329535809726682054961426040271216312320,0),
  (1283,35681192317648997026902033937855671897425969152,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p4 : j14p4.all run = true := by decide +kernel

def j14p5 : List Task := [
  (1284,146150698950975056555323888289116127926596875059200,0),
  (1285,2466284012995898674500904723734042520322953969664,0),
  (1286,35681192317648997026940719564083340031016566784,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p5 : j14p5.all run = true := by decide +kernel

def j14p6 : List Task := [
  (1287,151996727801043866758761768249005167943091266519040,0),
  (1288,2283596308329535809722968239565936382318311636992,0),
  (1289,37108440010354956908018348346646669234194612224,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p6 : j14p6.all run = true := by decide +kernel

def j14p7 : List Task := [
  (1290,624420865558857447963000111634154122167451648,0),
  (1312,2283596308329535809693265106905564915198372872192,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14p7 : j14p7.all run = true := by decide +kernel

def j14 : List Task := j14p0 ++ j14p1 ++ j14p2 ++ j14p3 ++ j14p4 ++ j14p5 ++ j14p6 ++ j14p7
theorem ok14 : j14.all run = true := by
  simp only [j14, List.all_append, ok14p0, ok14p1, ok14p2, ok14p3, ok14p4, ok14p5, ok14p6, ok14p7, Bool.and_true]

end CubesFive.Scan
