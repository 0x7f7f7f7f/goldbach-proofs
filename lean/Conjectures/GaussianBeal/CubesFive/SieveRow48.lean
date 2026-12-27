import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j48p0 : List Task := [
  (2401,1771344827913271771136,2283596308329535809693741121473555266068782514176)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p0 : j48p0.all run = true := by decide +kernel

def j48p1 : List Task := [
  (2402,1876963527849341353984,34253944624943037145405512359282152520246362112)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p1 : j48p1.all run = true := by decide +kernel

def j48p2 : List Task := [
  (2403,26967554568694530048,151996727801043866758792709616410014526731181883392)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p2 : j48p2.all run = true := by decide +kernel

def j48p3 : List Task := [
  (2404,1918936513426480955392,2100908603663172944918261174574364819127535665152),
  (2405,2093712489240451874816,37108440010354956907524502149784343252194820096)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p3 : j48p3.all run = true := by decide +kernel

def j48p4 : List Task := [
  (2406,31615269384140881920,151996727801043866758791471666925996730472890105856)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p4 : j48p4.all run = true := by decide +kernel

def j48p5 : List Task := [
  (2407,1992688023874253619200,2374940160662717242081452080709820806817629863936)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p5 : j48p5.all run = true := by decide +kernel

def j48p6 : List Task := [
  (2408,2022231637429804072960,32826696932237077264348133084107296363197235200),
  (2409,29327440773436669952,535217884764734955396980020079433636783325184)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p6 : j48p6.all run = true := by decide +kernel

def j48p7 : List Task := [
  (2410,1845132648633040109568,0),
  (2411,2391166237429018394624,0),
  (2412,29255383179398742016,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok48p7 : j48p7.all run = true := by decide +kernel

def j48 : List Task := j48p0 ++ j48p1 ++ j48p2 ++ j48p3 ++ j48p4 ++ j48p5 ++ j48p6 ++ j48p7
theorem ok48 : j48.all run = true := by
  simp only [j48, List.all_append, ok48p0, ok48p1, ok48p2, ok48p3, ok48p4, ok48p5, ok48p6, ok48p7, Bool.and_true]

end CubesFive.Scan
