import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j2p0 : List Task := [
  (480,30426319082515070976,140304737003141841943783896614968032309228070764544)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p0 : j2p0.all run = true := by decide +kernel

def j2p1 : List Task := [
  (481,1771398308158846795776,2009564751329991512530569558152366034087529414656)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p1 : j2p1.all run = true := by decide +kernel

def j2p2 : List Task := [
  (482,2099476533813532688384,34253944624943037145405814590737056176466296832)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p2 : j2p2.all run = true := by decide +kernel

def j2p3 : List Task := [
  (483,33885083596335611904,181226827449897520714737068808337472158111040012288)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p3 : j2p3.all run = true := by decide +kernel

def j2p4 : List Task := [
  (512,34253944624943037145901776407747687757639581696,0),
  (513,157842712049622279900953365741920572469283880173568,0),
  (514,2283596308329535809724206174882855279722491805696,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p4 : j2p4.all run = true := by decide +kernel

def j2p5 : List Task := [
  (515,38535687703060916789057291502982330303832391680,0),
  (516,624420865558857447963000111634154122167451648,0),
  (544,2283596308329535809693265409137019836447819038720,0),
  (545,34253944624943037180061321315406535976778989568,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p5 : j2p5.all run = true := by decide +kernel

def j2p6 : List Task := [
  (546,163688785501181487165637986956131791724860405710848,0),
  (547,2466284012995898674468725106532190507330875424768,0),
  (548,32826696932237077264340695356500459877933514752,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2p6 : j2p6.all run = true := by decide +kernel

def j2 : List Task := j2p0 ++ j2p1 ++ j2p2 ++ j2p3 ++ j2p4 ++ j2p5 ++ j2p6
theorem ok2 : j2.all run = true := by
  simp only [j2, List.all_append, ok2p0, ok2p1, ok2p2, ok2p3, ok2p4, ok2p5, ok2p6, Bool.and_true]

end CubesFive.Scan
