import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j51p0 : List Task := [
  (2481,198764780195632760141280139869886038899875479814144,0),
  (2482,2557627865329080106856455408576958191661358252032,0),
  (2483,38535687703060916788573834511931957553819287552,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p0 : j51p0.all run = true := by decide +kernel

def j51p1 : List Task := [
  (2496,31579240587121917952,146150676650229858024727973389046754988588263276544)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p1 : j51p1.all run = true := by decide +kernel

def j51p2 : List Task := [
  (2497,1918901047579415412736,2192252455996354377306010819428787577615164637184)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p2 : j51p2.all run = true := by decide +kernel

def j51p3 : List Task := [
  (2498,1873504200385567391744,34253944624943037145406419053646863495348617216)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p3 : j51p3.all run = true := by decide +kernel

def j51p4 : List Task := [
  (2499,29237368780889260032,134458641250837436148479067016512227791764671430656)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p4 : j51p4.all run = true := by decide +kernel

def j51p5 : List Task := [
  (2500,2066492733092624596992,2192252455996354377306030162246513097494228893696)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p5 : j51p5.all run = true := by decide +kernel

def j51p6 : List Task := [
  (2501,1946139381075705593856,37108440010354956907522990992509824964652695552)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p6 : j51p6.all run = true := by decide +kernel

def j51p7 : List Task := [
  (2502,30408304684005588992,140304692401651444882537613538882907505930167910400)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p7 : j51p7.all run = true := by decide +kernel

def j51p8 : List Task := [
  (2503,1845131804208109977600,2192252455996354377305991476620285429291918819328),
  (2504,1804329191584133283840,0),
  (2505,25814633064087683072,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51p8 : j51p8.all run = true := by decide +kernel

def j51 : List Task := j51p0 ++ j51p1 ++ j51p2 ++ j51p3 ++ j51p4 ++ j51p5 ++ j51p6 ++ j51p7 ++ j51p8
theorem ok51 : j51.all run = true := by
  simp only [j51, List.all_append, ok51p0, ok51p1, ok51p2, ok51p3, ok51p4, ok51p5, ok51p6, ok51p7, ok51p8, Bool.and_true]

end CubesFive.Scan
