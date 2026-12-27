import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j13p0 : List Task := [
  (1218,140304714702396643413132746561234718113639251836928,0),
  (1219,2374940160662717242080995408950332608324797726720,0),
  (1220,42817430781178796465173097092818126520176345088,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p0 : j13p0.all run = true := by decide +kernel

def j13p1 : List Task := [
  (1221,163688763200436288635014845420413519076493531021312,0),
  (1222,2283596308329535809693264502442655116679828209664,0),
  (1223,41390183088472836580400972116046559149234847744,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p1 : j13p1.all run = true := by decide +kernel

def j13p2 : List Task := [
  (1224,175380798599828710511267562331927625052436473839616,0),
  (1225,2192252455996354377305534804860797120916693712896,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p2 : j13p2.all run = true := by decide +kernel

def j13p3 : List Task := [
  (1248,29327440773436669952,157842734350367478431606211007088288108119190405120)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p3 : j13p3.all run = true := by decide +kernel

def j13p4 : List Task := [
  (1249,1771309362066206228480,2100908603663172944918261174570906054544995647488),
  (1250,1951903144173809696768,35681192317648997026464100560222580112015491072)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p4 : j13p4.all run = true := by decide +kernel

def j13p5 : List Task := [
  (1251,28174519268829822976,146150721251720255085976732354802756903416880955392)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p5 : j13p5.all run = true := by decide +kernel

def j13p6 : List Task := [
  (1252,1697558414568386985984,2283596308329535809693702435855398048536159322112)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p6 : j13p6.all run = true := by decide +kernel

def j13p7 : List Task := [
  (1253,1802023348574919589888,35681192317648997026465611717370997605696274432)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13p7 : j13p7.all run = true := by decide +kernel

def j13 : List Task := j13p0 ++ j13p1 ++ j13p2 ++ j13p3 ++ j13p4 ++ j13p5 ++ j13p6 ++ j13p7
theorem ok13 : j13.all run = true := by
  simp only [j13, List.all_append, ok13p0, ok13p1, ok13p2, ok13p3, ok13p4, ok13p5, ok13p6, ok13p7, Bool.and_true]

end CubesFive.Scan
