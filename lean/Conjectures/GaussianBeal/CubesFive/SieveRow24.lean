import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j24p0 : List Task := [
  (1642,1845149537131642748928,2374940160662717242081452080705209121005360906240)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p0 : j24p0.all run = true := by decide +kernel

def j24p1 : List Task := [
  (1643,1871198638851330408448,32826696932237077264348737547053132474803552256)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p1 : j24p1.all run = true := by decide +kernel

def j24p2 : List Task := [
  (1644,28102461674791895040,151996727801043866758791471676075584034036498038784)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p2 : j24p2.all run = true := by decide +kernel

def j24p3 : List Task := [
  (1664,37108440010354956908057033972874341765814943744,0),
  (1665,151996861605515057942500617765546258736642718171136,0),
  (1666,2192252455996354377335237928076435727851599167488,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p3 : j24p3.all run = true := by decide +kernel

def j24p4 : List Task := [
  (1667,37108440010354956908018348346646673632274677760,0),
  (1668,151996705500298668228138627015518350197906017878016,0),
  (1669,2374940160662717242113174407522175382986596286464,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p4 : j24p4.all run = true := by decide +kernel

def j24p5 : List Task := [
  (1670,35681192317648997026960062377197191689997910016,0),
  (1671,163688740899691090104391246910735432099926410002432,0),
  (1672,2466284012995898674500904714289309554583663542272,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p5 : j24p5.all run = true := by decide +kernel

def j24p6 : List Task := [
  (1673,32826696932237077264862833251412022289921736704,0),
  (1674,151996705500298668228138627015518350198249615261696,0),
  (1675,2740315569995442971664095620423612620773445861376,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p6 : j24p6.all run = true := by decide +kernel

def j24p7 : List Task := [
  (1676,35681192317648997026960062377197178495908708352,0),
  (1677,602120120360326824821464393361505760661471232,0),
  (1696,2648971717662261539244186012853180779649201864704,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24p7 : j24p7.all run = true := by decide +kernel

def j24 : List Task := j24p0 ++ j24p1 ++ j24p2 ++ j24p3 ++ j24p4 ++ j24p5 ++ j24p6 ++ j24p7
theorem ok24 : j24.all run = true := by
  simp only [j24, List.all_append, ok24p0, ok24p1, ok24p2, ok24p3, ok24p4, ok24p5, ok24p6, ok24p7, Bool.and_true]

end CubesFive.Scan
