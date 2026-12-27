import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j27p0 : List Task := [
  (1740,28156504870320340992,140304714702396643413161993009991886327058995871744)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p0 : j27p0.all run = true := by decide +kernel

def j27p1 : List Task := [
  (1741,493425634173779968,2283596308329535809693741121473555266137501990912),
  (1760,37108440010354956907979662720419001100704677888,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p1 : j27p1.all run = true := by decide +kernel

def j27p2 : List Task := [
  (1761,128612746205239817128749094299212639828564334608384,0),
  (1762,2283596308329535809721730299526651002042338770944,0),
  (1763,37108440010354956907979662720419009896730591232,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p2 : j27p2.all run = true := by decide +kernel

def j27p3 : List Task := [
  (1764,169534769749759900307829127777318836827323963015168,0),
  (1765,2374940160662717242113174426411641314468398366720,0),
  (1766,34253944624943037145882433594633853690743619584,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p3 : j27p3.all run = true := by decide +kernel

def j27p4 : List Task := [
  (1767,157842734350367478431576507882101754925097412460544,0),
  (1768,2283596308329535809724206170160488796853920333824,0),
  (1769,38535687703060916789037948689868500635066826752,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p4 : j27p4.all run = true := by decide +kernel

def j27p5 : List Task := [
  (1770,146150743552465453616570170756089763416211458097152,0),
  (1771,2192252455996354377337713798710273522663180730368,0),
  (1772,35681192317648997026960062377197174097795088384,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p5 : j27p5.all run = true := by decide +kernel

def j27p6 : List Task := [
  (1773,140304737003141841943755431425224631337519008448512,0),
  (1792,2740315569995442971631917523823768078608792289280,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27p6 : j27p6.all run = true := by decide +kernel

def j27 : List Task := j27p0 ++ j27p1 ++ j27p2 ++ j27p3 ++ j27p4 ++ j27p5 ++ j27p6
theorem ok27 : j27.all run = true := by
  simp only [j27, List.all_append, ok27p0, ok27p1, ok27p2, ok27p3, ok27p4, ok27p5, ok27p6, Bool.and_true]

end CubesFive.Scan
