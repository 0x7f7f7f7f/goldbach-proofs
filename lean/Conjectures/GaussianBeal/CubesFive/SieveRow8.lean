import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j8p0 : List Task := [
  (935,34253944624943037145398981325949955014316261376,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p0 : j8p0.all run = true := by decide +kernel

def j8p1 : List Task := [
  (960,28156504870320340992,157842712049622279900984307402112142948384930529280)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p1 : j8p1.all run = true := by decide +kernel

def j8p2 : List Task := [
  (961,1771344546438295060480,2192252455996354377305972133802559909412854562816)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p2 : j8p2.all run = true := by decide +kernel

def j8p3 : List Task := [
  (962,1947291458155382308864,39962935395766876669639260699935897184836255744)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p3 : j8p3.all run = true := by decide +kernel

def j8p4 : List Task := [
  (963,30426319082515070976,151996794703279462350664610108291983293094182256640)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p4 : j8p4.all run = true := by decide +kernel

def j8p5 : List Task := [
  (964,1845132367158063398912,2192252455996354377305952790989446075277339787264),
  (965,2023384840409387630592,32826696932237077264347226389796628585770909696)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p5 : j8p5.all run = true := by decide +kernel

def j8p6 : List Task := [
  (966,28120476073301377024,169534725148269503246611310202579514169968314810368)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p6 : j8p6.all run = true := by decide +kernel

def j8p7 : List Task := [
  (967,421930990089273344,2192252455996354377306088190689313364552032714752),
  (992,35681192317648997026921376750969501566258642944,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p7 : j8p7.all run = true := by decide +kernel

def j8p8 : List Task := [
  (993,146150698950975056555323887986884673023077020336128,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8p8 : j8p8.all run = true := by decide +kernel

def j8 : List Task := j8p0 ++ j8p1 ++ j8p2 ++ j8p3 ++ j8p4 ++ j8p5 ++ j8p6 ++ j8p7 ++ j8p8
theorem ok8 : j8.all run = true := by
  simp only [j8, List.all_append, ok8p0, ok8p1, ok8p2, ok8p3, ok8p4, ok8p5, ok8p6, ok8p7, ok8p8, Bool.and_true]

end CubesFive.Scan
