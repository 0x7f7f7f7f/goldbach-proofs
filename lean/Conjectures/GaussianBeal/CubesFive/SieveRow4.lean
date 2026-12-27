import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j4p0 : List Task := [
  (645,579819375161796201679928675088857399155490816,0),
  (672,31615269384140881920,140304714702396643413161993019141471937374848024576)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p0 : j4p0.all run = true := by decide +kernel

def j4p1 : List Task := [
  (673,1845150100081596170240,2009564751329991512530530872527291287321106710528),
  (674,1797412225506445623296,35681192317648997026464100560114493718811115520)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p1 : j4p1.all run = true := by decide +kernel

def j4p2 : List Task := [
  (675,28120476073301377024,146150698950975056555353590804917384538165585379328)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p2 : j4p2.all run = true := by decide +kernel

def j4p3 : List Task := [
  (676,1919008289545542172672,2283596308329535809693702435847327598210069823488),
  (677,7318349394477056,32826696932237077264347830852670407103339298816)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p3 : j4p3.all run = true := by decide +kernel

def j4p4 : List Task := [
  (704,37108440010354956907999005533532848361572401152,0),
  (705,157842756651112676962199649720051482477116212117504,0),
  (706,2374940160662717242111936467482890002712770904064,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p4 : j4p4.all run = true := by decide +kernel

def j4p5 : List Task := [
  (707,37108440010354956907979662720418996702591057920,0),
  (708,157842734350367478431576508486564664732411999813632,0),
  (709,2466284012995898674468718277990256150305931526144,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p5 : j4p5.all run = true := by decide +kernel

def j4p6 : List Task := [
  (736,2557627865329080106856456013039867985781806071808,0),
  (737,35681192317648997061119588395390099634580881408,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok4p6 : j4p6.all run = true := by decide +kernel

def j4 : List Task := j4p0 ++ j4p1 ++ j4p2 ++ j4p3 ++ j4p4 ++ j4p5 ++ j4p6
theorem ok4 : j4.all run = true := by
  simp only [j4, List.all_append, ok4p0, ok4p1, ok4p2, ok4p3, ok4p4, ok4p5, ok4p6, Bool.and_true]

end CubesFive.Scan
