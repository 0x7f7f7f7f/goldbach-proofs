import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j66p0 : List Task := [
  (3047,34253944624943037176347487030450946405707022336,0),
  (3048,169534747449014701777206501243999720008957214851072,0),
  (3049,2374940160662717242080996617876152236148195852288,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p0 : j66p0.all run = true := by decide +kernel

def j66p1 : List Task := [
  (3050,35681192317648997059881657800837685030252707840,0),
  (3051,157842734350367478431577061267895683519844418846720,0),
  (3052,2923003274661805836407376918987483841436642705408,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p1 : j66p1.all run = true := by decide +kernel

def j66p2 : List Task := [
  (3053,38535687703060916819522340216432948945210048512,0),
  (3054,557518629963265578983277658434392599711186944,0),
  (3072,29309426374927187968,0),
  (3073,1992669728000767426560,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p2 : j66p2.all run = true := by decide +kernel

def j66p3 : List Task := [
  (3074,1944985896621145325568,0),
  (3075,31579240587121917952,0),
  (3076,1918936513426480955392,0),
  (3077,2023384558934410919936,0),
  (3078,32750176490238246912,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p3 : j66p3.all run = true := by decide +kernel

def j66p4 : List Task := [
  (3079,1771381982610197577728,0),
  (3080,2169805308544503775232,0),
  (3081,30516391075062480896,0),
  (3082,1992688305349230329856,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p4 : j66p4.all run = true := by decide +kernel

def j66p5 : List Task := [
  (3083,2021078997400173936640,0),
  (3084,29291411976417705984,0),
  (3085,1845150100081596170240,0),
  (3086,7881299347898368,0),
  (3104,35681192317648997026921376750969505964405817344,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p5 : j66p5.all run = true := by decide +kernel

def j66p6 : List Task := [
  (3105,169534769749759900307829128079550291730637659308032,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok66p6 : j66p6.all run = true := by decide +kernel

def j66 : List Task := j66p0 ++ j66p1 ++ j66p2 ++ j66p3 ++ j66p4 ++ j66p5 ++ j66p6
theorem ok66 : j66.all run = true := by
  simp only [j66, List.all_append, ok66p0, ok66p1, ok66p2, ok66p3, ok66p4, ok66p5, ok66p6, Bool.and_true]

end CubesFive.Scan
