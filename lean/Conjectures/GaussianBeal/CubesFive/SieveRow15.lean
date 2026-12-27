import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j15p0 : List Task := [
  (1313,41390183088472836582876847472250836691948929024,0),
  (1314,146150698950975056555324344356381577543900402286592,0),
  (1315,2100908603663172944917804805047484463388840427520,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p0 : j15p0.all run = true := by decide +kernel

def j15p1 : List Task := [
  (1316,41390183088472836581638921600064905094704922624,0),
  (1317,146150698950975056555324383042007805212032919142400,0),
  (1318,2283596308329535809693265106905564928392428519424,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p1 : j15p1.all run = true := by decide +kernel

def j15p2 : List Task := [
  (1319,37108440010354956939701989563902351214081212416,0),
  (1320,169534725148269503246583340365468333526531061055488,0),
  (1321,2192252455996354377305535711555161933043594166272,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p2 : j15p2.all run = true := by decide +kernel

def j15p3 : List Task := [
  (1322,49953669244708595837040126989894401514526474240,0),
  (1344,28156504870320340992,140304803905377437535654559180977814897634419146752)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p3 : j15p3.all run = true := by decide +kernel

def j15p4 : List Task := [
  (1345,1918973105173453340672,2100908603663172944918319203012553399685875761152)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p4 : j15p4.all run = true := by decide +kernel

def j15p5 : List Task := [
  (1346,1800870145595336032256,35681192317648997026464100560132508116246855680)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p5 : j15p5.all run = true := by decide +kernel

def j15p6 : List Task := [
  (1347,32732162091728764928,151996660898808271166925760893834774022081482850304)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p6 : j15p6.all run = true := by decide +kernel

def j15p7 : List Task := [
  (1348,2140297442310995574784,2283596308329535809693702435846174676980340883456)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15p7 : j15p7.all run = true := by decide +kernel

def j15 : List Task := j15p0 ++ j15p1 ++ j15p2 ++ j15p3 ++ j15p4 ++ j15p5 ++ j15p6 ++ j15p7
theorem ok15 : j15.all run = true := by
  simp only [j15, List.all_append, ok15p0, ok15p1, ok15p2, ok15p3, ok15p4, ok15p5, ok15p6, ok15p7, Bool.and_true]

end CubesFive.Scan
