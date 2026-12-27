import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j45p0 : List Task := [
  (2308,1845150100081596170240,2192252455996354377305991476619132508130909356032)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p0 : j45p0.all run = true := by decide +kernel

def j45p1 : List Task := [
  (2309,1948444379659989155840,32826696932237077264348435315580214419000393728)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p1 : j45p1.all run = true := by decide +kernel

def j45p2 : List Task := [
  (2310,35001976303923494912,151996772402534263820035278876878289011470271250432)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p2 : j45p2.all run = true := by decide +kernel

def j45p3 : List Task := [
  (2311,1992706319747739811840,2009564751329991512530530872526138365747780386816),
  (2312,2019925794420590379008,34253944624943037145405814590683012980937850880)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p3 : j45p3.all run = true := by decide +kernel

def j45p4 : List Task := [
  (2313,29291411976417705984,134458685852327833209724112152558066093285663834112)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p4 : j45p4.all run = true := by decide +kernel

def j45p5 : List Task := [
  (2314,2140351766981500731392,2283596308329535809693721778662747275148639862784),
  (2315,1873504763335520813056,0),
  (2316,29327440773436669952,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p5 : j45p5.all run = true := by decide +kernel

def j45p6 : List Task := [
  (2317,1697557851618433564672,0),
  (2318,1873504200385567391744,0),
  (2319,28102461674791895040,0),
  (2320,1918918499027971473408,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p6 : j45p6.all run = true := by decide +kernel

def j45p7 : List Task := [
  (2321,1873503918910590681088,0),
  (2322,0,0),
  (2336,38535687703060916789095977129209989641296412672,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok45p7 : j45p7.all run = true := by decide +kernel

def j45 : List Task := j45p0 ++ j45p1 ++ j45p2 ++ j45p3 ++ j45p4 ++ j45p5 ++ j45p6 ++ j45p7
theorem ok45 : j45.all run = true := by
  simp only [j45, List.all_append, ok45p0, ok45p1, ok45p2, ok45p3, ok45p4, ok45p5, ok45p6, ok45p7, Bool.and_true]

end CubesFive.Scan
