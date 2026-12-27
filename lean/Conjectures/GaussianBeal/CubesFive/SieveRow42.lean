import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j42p0 : List Task := [
  (2215,1845096619836021145600,2009564751329991512530511529717636217768131952640)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p0 : j42p0.all run = true := by decide +kernel

def j42p1 : List Task := [
  (2216,2021078434450220515328,47099173859296676074930690547219401663768952832)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p1 : j42p1.all run = true := by decide +kernel

def j42p2 : List Task := [
  (2217,29309426374927187968,134458685852327833209725350120931550639059237863424)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p2 : j42p2.all run = true := by decide +kernel

def j42p3 : List Task := [
  (2218,1845132367158063398912,2283596308329535809693799149915202611278382104576)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p3 : j42p3.all run = true := by decide +kernel

def j42p4 : List Task := [
  (2219,2024537480439017766912,35681192317648997026464402791605426173123756032),
  (2220,29291411976417705984,512917139566204332255439579439457980618113024)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p4 : j42p4.all run = true := by decide +kernel

def j42p5 : List Task := [
  (2221,1845131804208109977600,0),
  (2222,1727083450775474536448,0),
  (2223,29273397577908224000,0),
  (2224,1918991119571962822656,0),
  (2225,6755399441055744,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p5 : j42p5.all run = true := by decide +kernel

def j42p6 : List Task := [
  (2240,35681192317648997026902033937855676295589920768,0),
  (2241,140304714702396643413132290493969268496472089821184,0),
  (2242,2466284012995898674500904704844576588846520598528,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p6 : j42p6.all run = true := by decide +kernel

def j42p7 : List Task := [
  (2243,35681192317648997026960062377197174097845420032,0),
  (2244,169534747449014701777205986846063473985933447004160,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok42p7 : j42p7.all run = true := by decide +kernel

def j42 : List Task := j42p0 ++ j42p1 ++ j42p2 ++ j42p3 ++ j42p4 ++ j42p5 ++ j42p6 ++ j42p7
theorem ok42 : j42.all run = true := by
  simp only [j42, List.all_append, ok42p0, ok42p1, ok42p2, ok42p3, ok42p4, ok42p5, ok42p6, ok42p7, Bool.and_true]

end CubesFive.Scan
