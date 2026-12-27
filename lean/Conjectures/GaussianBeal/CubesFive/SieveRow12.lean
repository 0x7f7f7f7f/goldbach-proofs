import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j12p0 : List Task := [
  (1157,1876963809324318064640,37108440010354956907524199918365468394067591168)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p0 : j12p0.all run = true := by decide +kernel

def j12p1 : List Task := [
  (1158,30408304684005588992,128612768505985015659401938945824132906296084004864)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p1 : j12p1.all run = true := by decide +kernel

def j12p2 : List Task := [
  (1159,1845149818606619459584,2009564751329991512530608243779746623588287905792)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p2 : j12p2.all run = true := by decide +kernel

def j12p3 : List Task := [
  (1160,2169805027069527064576,37108440010354956907522688761036906912070762496),
  (1161,0,691323101154449317387730047987690692314923008)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p3 : j12p3.all run = true := by decide +kernel

def j12p4 : List Task := [
  (1184,42817430781178796432232149411330811314867011584,0),
  (1185,146150676650229858024700746753397855278372808032256,0),
  (1186,2283596308329535809725444110199774177128819458048,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p4 : j12p4.all run = true := by decide +kernel

def j12p5 : List Task := [
  (1187,44244678473884756313290435380780306451283312640,0),
  (1188,146150765853210652147193312594039490968298977230848,0),
  (1189,2192252455996354377337713831766838902745328517120,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p5 : j12p5.all run = true := by decide +kernel

def j12p6 : List Task := [
  (1190,37108440010354956908018348346646664836148101120,0),
  (1191,151996705500298668228138627317749805101632031031296,0),
  (1192,2466284012995898674499666774250024174310911901696,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p6 : j12p6.all run = true := by decide +kernel

def j12p7 : List Task := [
  (1193,47099173859296676074923436991833339501066846208,0),
  (1216,2466284012995898674468726013226555200710603964416,0),
  (1217,37108440010354956939701994286268834289884856320,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12p7 : j12p7.all run = true := by decide +kernel

def j12 : List Task := j12p0 ++ j12p1 ++ j12p2 ++ j12p3 ++ j12p4 ++ j12p5 ++ j12p6 ++ j12p7
theorem ok12 : j12.all run = true := by
  simp only [j12, List.all_append, ok12p0, ok12p1, ok12p2, ok12p3, ok12p4, ok12p5, ok12p6, ok12p7, Bool.and_true]

end CubesFive.Scan
