import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j38p0 : List Task := [
  (2095,2100908603663172944917805107278939349453931282432,0),
  (2096,52808164630120515599156717818259323265872822272,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p0 : j38p0.all run = true := by decide +kernel

def j38p1 : List Task := [
  (2112,30426319082515070976,151996660898808271166923284995457032027706075643904)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p1 : j38p1.all run = true := by decide +kernel

def j38p2 : List Task := [
  (2113,1918921876727692001280,2374940160662717242081490766333742632010726244352),
  (2114,1874658529265057792000,34253944624943037145405814590664998587797078016)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p2 : j38p2.all run = true := by decide +kernel

def j38p3 : List Task := [
  (2115,29237368780889260032,134458730453818230270971633154662951339390996054016)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p3 : j38p3.all run = true := by decide +kernel

def j38p4 : List Task := [
  (2116,2066529606314573692928,2374940160662717242081432737892095286594968223744)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p4 : j38p4.all run = true := by decide +kernel

def j38p5 : List Task := [
  (2117,1800869864120359321600,34253944624943037145407023516502627609038815232)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p5 : j38p5.all run = true := by decide +kernel

def j38p6 : List Task := [
  (2118,30426319082515070976,140304670100906246351914472003312209663379361497088)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p6 : j38p6.all run = true := by decide +kernel

def j38p7 : List Task := [
  (2119,1918954809299967148032,2192252455996354377305952790989446075277339787264)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p7 : j38p7.all run = true := by decide +kernel

def j38p8 : List Task := [
  (2120,1729390138209618362368,34253944624943037145406419053610834694034685952)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok38p8 : j38p8.all run = true := by decide +kernel

def j38 : List Task := j38p0 ++ j38p1 ++ j38p2 ++ j38p3 ++ j38p4 ++ j38p5 ++ j38p6 ++ j38p7 ++ j38p8
theorem ok38 : j38.all run = true := by
  simp only [j38, List.all_append, ok38p0, ok38p1, ok38p2, ok38p3, ok38p4, ok38p5, ok38p6, ok38p7, ok38p8, Bool.and_true]

end CubesFive.Scan
