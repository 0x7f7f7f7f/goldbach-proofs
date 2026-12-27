import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j23p0 : List Task := [
  (1632,32714147693219282944,140304737003141841943787610430437310073776065478656)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p0 : j23p0.all run = true := by decide +kernel

def j23p1 : List Task := [
  (1633,1918882751705929220096,2100908603663172944918338545823361390949615796224),
  (1634,1874657403365150949376,31399449239531117383290149346166748079636611072)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p1 : j23p1.all run = true := by decide +kernel

def j23p2 : List Task := [
  (1635,28210548065848786944,128612701603749420067532514366782152366594885419008)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p2 : j23p2.all run = true := by decide +kernel

def j23p3 : List Task := [
  (1636,1918918499027971473408,2100908603663172944918261174577823583710075682816)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p3 : j23p3.all run = true := by decide +kernel

def j23p4 : List Task := [
  (1637,1946138818125752172544,35681192317648997026464402791587411773540532224)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p4 : j23p4.all run = true := by decide +kernel

def j23p5 : List Task := [
  (1638,31633283782650363904,146150765853210652147224253356833855476692617789440)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p5 : j23p5.all run = true := by decide +kernel

def j23p6 : List Task := [
  (1639,1845169240380012494848,2100908603663172944918222488943525464975517679616)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p6 : j23p6.all run = true := by decide +kernel

def j23p7 : List Task := [
  (1640,1874657403365150949376,35681192317648997026466820643244655430399426560)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p7 : j23p7.all run = true := by decide +kernel

def j23p8 : List Task := [
  (1641,31579240587121917952,140304714702396643413160755079397333050506220666880)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23p8 : j23p8.all run = true := by decide +kernel

def j23 : List Task := j23p0 ++ j23p1 ++ j23p2 ++ j23p3 ++ j23p4 ++ j23p5 ++ j23p6 ++ j23p7 ++ j23p8
theorem ok23 : j23.all run = true := by
  simp only [j23, List.all_append, ok23p0, ok23p1, ok23p2, ok23p3, ok23p4, ok23p5, ok23p6, ok23p7, ok23p8, Bool.and_true]

end CubesFive.Scan
