import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j29p0 : List Task := [
  (1827,30444333481024552960,140304803905377437535659510908521112337863638253568)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p0 : j29p0.all run = true := by decide +kernel

def j29p1 : List Task := [
  (1828,1992705193847832969216,2374940160662717242081471423521781719379818315776)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p1 : j29p1.all run = true := by decide +kernel

def j29p2 : List Task := [
  (1829,2026843604923208171520,38535687703060916788580974730504416448036732928)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p2 : j29p2.all run = true := by decide +kernel

def j29p3 : List Task := [
  (1830,31579240587121917952,163688696298200693043174667281052909800645191532544)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p3 : j29p3.all run = true := by decide +kernel

def j29p4 : List Task := [
  (1831,1845132085683086688256,2192252455996354377305952790992904839997318758400),
  (1832,1725930247795890978816,37108440010354956907522990992473796168707473408)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p4 : j29p4.all run = true := by decide +kernel

def j29p5 : List Task := [
  (1833,30444333481024552960,151996794703279462350659658338616322384114367856640)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p5 : j29p5.all run = true := by decide +kernel

def j29p6 : List Task := [
  (1834,1918972542223499919360,2100908603663172944918261174573211897554209341440),
  (1835,2021078152975243804672,37108440010354956907522688761126978904618172416)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p6 : j29p6.all run = true := by decide +kernel

def j29p7 : List Task := [
  (1836,33921112393354575872,204610831346446768875369170794777550656195719593984)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29p7 : j29p7.all run = true := by decide +kernel

def j29 : List Task := j29p0 ++ j29p1 ++ j29p2 ++ j29p3 ++ j29p4 ++ j29p5 ++ j29p6 ++ j29p7
theorem ok29 : j29.all run = true := by
  simp only [j29, List.all_append, ok29p0, ok29p1, ok29p2, ok29p3, ok29p4, ok29p5, ok29p6, ok29p7, Bool.and_true]

end CubesFive.Scan
