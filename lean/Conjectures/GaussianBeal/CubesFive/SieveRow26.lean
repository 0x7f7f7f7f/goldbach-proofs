import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j26p0 : List Task := [
  (1731,28156504870320340992,146150721251720255085976732359598910657250514173952)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p0 : j26p0.all run = true := by decide +kernel

def j26p1 : List Task := [
  (1732,1771326532039785578496,2374940160662717242081452080721350021794978856960)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p1 : j26p1.all run = true := by decide +kernel

def j26p2 : List Task := [
  (1733,2022231918904780783616,34253944624943037145406419053556791499579981824)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p2 : j26p2.all run = true := by decide +kernel

def j26p3 : List Task := [
  (1734,32714147693219282944,140304670100906246351916947873577112290842655064064)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p3 : j26p3.all run = true := by decide +kernel

def j26p4 : List Task := [
  (1735,1845150663031549591552,2100908603663172944918261174574364819127535665152)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p4 : j26p4.all run = true := by decide +kernel

def j26p5 : List Task := [
  (1736,1872351841830913966080,31399449239531117383289544883238926364392292352)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p5 : j26p5.all run = true := by decide +kernel

def j26p6 : List Task := [
  (1737,29273397577908224000,134458641250837436148475353191524430934005591834624)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p6 : j26p6.all run = true := by decide +kernel

def j26p7 : List Task := [
  (1738,1918919061977924894720,2831659422328624404020122933744467241586409865216)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p7 : j26p7.all run = true := by decide +kernel

def j26p8 : List Task := [
  (1739,2168653794414780481536,29972201546825157502230956682334527571789611008)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26p8 : j26p8.all run = true := by decide +kernel

def j26 : List Task := j26p0 ++ j26p1 ++ j26p2 ++ j26p3 ++ j26p4 ++ j26p5 ++ j26p6 ++ j26p7 ++ j26p8
theorem ok26 : j26.all run = true := by
  simp only [j26, List.all_append, ok26p0, ok26p1, ok26p2, ok26p3, ok26p4, ok26p5, ok26p6, ok26p7, ok26p8, Bool.and_true]

end CubesFive.Scan
