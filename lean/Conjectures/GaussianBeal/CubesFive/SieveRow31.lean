import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j31p0 : List Task := [
  (1890,146150743552465453616570627427818122840622340505600,0),
  (1891,2283596308329535809693266013599929630568250081280,0),
  (1892,34253944624943037176347482308084463742220238848,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p0 : j31p0.all run = true := by decide +kernel

def j31p1 : List Task := [
  (1893,146150765853210652147193788306349509323049568043008,0),
  (1894,2557627865329080106856455408576958187263378849792,0),
  (1895,32826696932237077294051251576983105323854200832,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p1 : j31p1.all run = true := by decide +kernel

def j31p2 : List Task := [
  (1896,146150676650229858024701222163476418729604617863168,0),
  (1897,2557627865329080106856456013039867990179819028480,0),
  (1898,34253944624943037173871611674246668725553987584,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p2 : j31p2.all run = true := by decide +kernel

def j31p3 : List Task := [
  (1899,151996772402534263820008508294401527567607576657920,0),
  (1900,2374940160662717242080995408950332612723012009984,0),
  (1901,35681192317648997056167851850080993089368883200,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p3 : j31p3.all run = true := by decide +kernel

def j31p4 : List Task := [
  (1902,169534747449014701777206462558373492340820403027968,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p4 : j31p4.all run = true := by decide +kernel

def j31p5 : List Task := [
  (1920,28084447276282413056,140304714702396643413163230954532178365228699877376)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p5 : j31p5.all run = true := by decide +kernel

def j31p6 : List Task := [
  (1921,1845113508334623784960,2374940160662717242081452080707514963877135646720)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p6 : j31p6.all run = true := by decide +kernel

def j31p7 : List Task := [
  (1922,1727083169300497825792,31399449239531117383290149346130719282617647104)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31p7 : j31p7.all run = true := by decide +kernel

def j31 : List Task := j31p0 ++ j31p1 ++ j31p2 ++ j31p3 ++ j31p4 ++ j31p5 ++ j31p6 ++ j31p7
theorem ok31 : j31.all run = true := by
  simp only [j31, List.all_append, ok31p0, ok31p1, ok31p2, ok31p3, ok31p4, ok31p5, ok31p6, ok31p7, Bool.and_true]

end CubesFive.Scan
