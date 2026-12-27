import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j3p0 : List Task := [
  (576,31561226188612435968,134458775055308627332215440360409386261853803380736)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p0 : j3p0.all run = true := by decide +kernel

def j3p1 : List Task := [
  (577,1771309925016159649792,2374940160662717242081432737890942365227800330240)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p1 : j3p1.all run = true := by decide +kernel

def j3p2 : List Task := [
  (578,1874657121890174238720,42817430781178796431756134870343834310423871488)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p2 : j3p2.all run = true := by decide +kernel

def j3p3 : List Task := [
  (579,30408304684005588992,134458730453818230270970395247827805287395243327488)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p3 : j3p3.all run = true := by decide +kernel

def j3p4 : List Task := [
  (580,458522737061658624,3379722536327712998346485403201112461395196116992),
  (608,35681192317648997027037433629652510365009838080,0),
  (609,140304737003141841943755432029687541144833595801600,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p4 : j3p4.all run = true := by decide +kernel

def j3p5 : List Task := [
  (610,2100908603663172944951221465038990111423160385536,0),
  (611,34253944624943037145843747968406176761043222528,0),
  (612,169534769749759900307829128079550291730568939831296,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p5 : j3p5.all run = true := by decide +kernel

def j3p6 : List Task := [
  (640,2283596308329535809693264804674110011541079195648,0),
  (641,34253944624943037175109537546432600391517470720,0),
  (642,157842756651112676962200125432361500831935522406400,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p6 : j3p6.all run = true := by decide +kernel

def j3p7 : List Task := [
  (643,2283596308329535809693265711368474744503142449152,0),
  (644,32826696932237077297765071694839246217271050240,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3p7 : j3p7.all run = true := by decide +kernel

def j3 : List Task := j3p0 ++ j3p1 ++ j3p2 ++ j3p3 ++ j3p4 ++ j3p5 ++ j3p6 ++ j3p7
theorem ok3 : j3.all run = true := by
  simp only [j3, List.all_append, ok3p0, ok3p1, ok3p2, ok3p3, ok3p4, ok3p5, ok3p6, ok3p7, Bool.and_true]

end CubesFive.Scan
