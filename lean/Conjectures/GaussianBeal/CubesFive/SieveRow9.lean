import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j9p0 : List Task := [
  (994,2192252455996354377337713812877372971272116371456,0),
  (995,37108440010354956908018348346646664836198432768,0),
  (996,151996750101789065289384910691417805302149775622144,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p0 : j9p0.all run = true := by decide +kernel

def j9p1 : List Task := [
  (997,2283596308329535809726682045516693074534073368576,0),
  (998,38535687703060916789095977129210002835469500416,0),
  (999,169534747449014701777205986543832019082619750711296,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p1 : j9p1.all run = true := by decide +kernel

def j9p2 : List Task := [
  (1024,2283596308329535809693264502442655116679794655232,0),
  (1025,38535687703060916820760284978084812089754386432,0),
  (1026,157842778951857875492823324996519114982499561766912,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p2 : j9p2.all run = true := by decide +kernel

def j9p3 : List Task := [
  (1027,2192252455996354377305535711555161946237750476800,0),
  (1028,37108440010354956937226118930064556609731821568,0),
  (1029,163688740899691090104391723227508360262199894081536,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p3 : j9p3.all run = true := by decide +kernel

def j9p4 : List Task := [
  (1030,2374940160662717242080995711181787503186031935488,0),
  (1031,38535687703060916819522330771699983412078051328,0),
  (1032,512917139566204332255321520270912314637549568,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p4 : j9p4.all run = true := by decide +kernel

def j9p5 : List Task := [
  (1056,28246576862867750912,134458685852327833209727825958435035800410460782592)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p5 : j9p5.all run = true := by decide +kernel

def j9p6 : List Task := [
  (1057,1845131804208109977600,2374940160662717242081452080706362042235089846272)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p6 : j9p6.all run = true := by decide +kernel

def j9p7 : List Task := [
  (1058,2312767012165799378944,32826696932237077264348737547089161272896258048)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9p7 : j9p7.all run = true := by decide +kernel

def j9 : List Task := j9p0 ++ j9p1 ++ j9p2 ++ j9p3 ++ j9p4 ++ j9p5 ++ j9p6 ++ j9p7
theorem ok9 : j9.all run = true := by
  simp only [j9, List.all_append, ok9p0, ok9p1, ok9p2, ok9p3, ok9p4, ok9p5, ok9p6, ok9p7, Bool.and_true]

end CubesFive.Scan
