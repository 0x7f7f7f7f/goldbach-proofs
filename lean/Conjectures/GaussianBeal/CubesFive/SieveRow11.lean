import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j11p0 : List Task := [
  (1120,2283596308329535809693264804674110011541028864000,0),
  (1121,39962935395766876701818570947534307294856609792,0),
  (1122,140304647800161047821263341296893014002619381710848,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p0 : j11p0.all run = true := by decide +kernel

def j11p1 : List Task := [
  (1123,2192252455996354377305535711555161955033893830656,0),
  (1124,41390183088472836581638912155331939286695018496,0),
  (1125,146150743552465453616570704799070578176889521700864,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p1 : j11p1.all run = true := by decide +kernel

def j11p2 : List Task := [
  (1126,2192252455996354377305535409323707033784380555264,0),
  (1127,38535687703060916818284414344247017485404995584,0),
  (1128,163688718598945891573768543006163859945705871245312,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p2 : j11p2.all run = true := by decide +kernel

def j11p3 : List Task := [
  (1152,30390290285496107008,157842734350367478431608686887388219793155439984640)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p3 : j11p3.all run = true := by decide +kernel

def j11p4 : List Task := [
  (1153,1845150381556572880896,2466284012995898674469201725563090643525774082048),
  (1154,1874657684840127660032,35681192317648997026465309485970137143931043840)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p4 : j11p4.all run = true := by decide +kernel

def j11p5 : List Task := [
  (1155,35038005100942458880,163688740899691090104420950342897148451718103564288)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p5 : j11p5.all run = true := by decide +kernel

def j11p6 : List Task := [
  (1156,1918972542223499919360,2192252455996354377305972133807171595293842997248)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11p6 : j11p6.all run = true := by decide +kernel

def j11 : List Task := j11p0 ++ j11p1 ++ j11p2 ++ j11p3 ++ j11p4 ++ j11p5 ++ j11p6
theorem ok11 : j11.all run = true := by
  simp only [j11, List.all_append, ok11p0, ok11p1, ok11p2, ok11p3, ok11p4, ok11p5, ok11p6, Bool.and_true]

end CubesFive.Scan
