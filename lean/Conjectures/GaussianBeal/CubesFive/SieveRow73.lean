import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j73p0 : List Task := [
  (3493,2374940160662717242111936472205256485583489859584,0),
  (3520,2283596308329535809693265409137019836447819038720,0),
  (3521,39962935395766876700580626185882444081592795136,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok73p0 : j73p0.all run = true := by decide +kernel

def j73p1 : List Task := [
  (3522,146150832755446247739063309627569896438470209961984,0),
  (3523,2192252455996354377305534804860797239663932735488,0),
  (3524,32826696932237077264340695356500459877933514752,0),
  (3552,29237368780889260032,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok73p1 : j73p1.all run = true := by decide +kernel

def j73p2 : List Task := [
  (3553,2066492170142671175680,0),
  (3554,7318349394477056,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok73p2 : j73p2.all run = true := by decide +kernel

def j73 : List Task := j73p0 ++ j73p1 ++ j73p2
theorem ok73 : j73.all run = true := by
  simp only [j73, List.all_append, ok73p0, ok73p1, ok73p2, Bool.and_true]

end CubesFive.Scan
