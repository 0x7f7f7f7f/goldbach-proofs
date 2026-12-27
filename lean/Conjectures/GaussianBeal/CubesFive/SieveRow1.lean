import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j1p0 : List Task := [
  (320,34253944624943037145921119220861530620477571072,0),
  (321,146150721251720255085947029824834400575164539469824,0),
  (322,2831659422328624404019639500336426353834219012096,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p0 : j1p0.all run = true := by decide +kernel

def j1p1 : List Task := [
  (352,2374940160662717242080996315644697314898632245248,0),
  (353,35681192317648997058643727206285270494644011008,0),
  (354,134458685852327833209694943065903768722920123138048,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p1 : j1p1.all run = true := by decide +kernel

def j1p2 : List Task := [
  (384,29291411976417705984,128612746205239817128781273318371056521664410943488)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p2 : j1p2.all run = true := by decide +kernel

def j1p3 : List Task := [
  (385,1918901047579415412736,2283596308329535809693721778661594353575313539072)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p3 : j1p3.all run = true := by decide +kernel

def j1p4 : List Task := [
  (386,2019924949995660247040,37108440010354956907522386529600017655434051584),
  (387,0,557518629963265578538496848885306094711209984)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p4 : j1p4.all run = true := by decide +kernel

def j1p5 : List Task := [
  (416,35681192317648997026940719564083340030999789568,0),
  (417,134458730453818230270940691792128044355306704076800,0),
  (418,2374940160662717242110698551055437036787171590144,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p5 : j1p5.all run = true := by decide +kernel

def j1p6 : List Task := [
  (419,37108440010354956907515435205686873546337288192,0),
  (448,2740315569995442971631916012666493573516564103168,0),
  (449,35681192317648997063595468473960860046940176384,0),
  (450,140304759303887040474379029632671263410362263797760,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p6 : j1p6.all run = true := by decide +kernel

def j1p7 : List Task := [
  (451,2740315569995442971631916617129403253287668416512,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1p7 : j1p7.all run = true := by decide +kernel

def j1 : List Task := j1p0 ++ j1p1 ++ j1p2 ++ j1p3 ++ j1p4 ++ j1p5 ++ j1p6 ++ j1p7
theorem ok1 : j1.all run = true := by
  simp only [j1, List.all_append, ok1p0, ok1p1, ok1p2, ok1p3, ok1p4, ok1p5, ok1p6, ok1p7, Bool.and_true]

end CubesFive.Scan
