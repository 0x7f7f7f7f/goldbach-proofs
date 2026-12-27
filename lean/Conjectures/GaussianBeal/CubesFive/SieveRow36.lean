import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j36p0 : List Task := [
  (2027,1948444098185012445184,37108440010354956907522688761018892513561280512)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p0 : j36p0.all run = true := by decide +kernel

def j36p1 : List Task := [
  (2028,30426319082515070976,151996705500298668228172043965640253074378812555264)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p1 : j36p1.all run = true := by decide +kernel

def j36p2 : List Task := [
  (2029,1918955090774943858688,2374940160662717242081452080707514963808416169984),
  (2030,2319685385618370592768,0),
  (2031,30408304684005588992,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p2 : j36p2.all run = true := by decide +kernel

def j36p3 : List Task := [
  (2048,35681192317648997026940719564083335633020387328,0),
  (2049,151996750101789065289384909482491985687451881439232,0),
  (2050,2192252455996354377336475863393354625254705594368,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p3 : j36p3.all run = true := by decide +kernel

def j36p4 : List Task := [
  (2051,37108440010354956907999005533532835167382536192,0),
  (2052,140304781604632239005001714798892631537899314085888,0),
  (2053,2374940160662717242114412352283827246131140624384,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p4 : j36p4.all run = true := by decide +kernel

def j36p5 : List Task := [
  (2054,32826696932237077264843490438298183825046372352,0),
  (2055,140304759303887040474378572658711449082085781798912,0),
  (2056,2100908603663172944948745570793319902269795205120,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p5 : j36p5.all run = true := by decide +kernel

def j36p6 : List Task := [
  (2057,35681192317648997026940719564083340031033344000,0),
  (2058,146150698950975056555323888289116127926803033489408,0),
  (2059,2192252455996354377336475863393354625256853078016,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok36p6 : j36p6.all run = true := by decide +kernel

def j36 : List Task := j36p0 ++ j36p1 ++ j36p2 ++ j36p3 ++ j36p4 ++ j36p5 ++ j36p6
theorem ok36 : j36.all run = true := by
  simp only [j36, List.all_append, ok36p0, ok36p1, ok36p2, ok36p3, ok36p4, ok36p5, ok36p6, Bool.and_true]

end CubesFive.Scan
