import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j35p0 : List Task := [
  (2017,2066528480414666850304,2466284012995898674469182382749976809458978783232)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p0 : j35p0.all run = true := by decide +kernel

def j35p1 : List Task := [
  (2018,2019925512945613668352,38535687703060916788581276962031377699368337408)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p1 : j35p1.all run = true := by decide +kernel

def j35p2 : List Task := [
  (2019,28174519268829822976,151996727801043866758791471662203631940851067781120)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p2 : j35p2.all run = true := by decide +kernel

def j35p3 : List Task := [
  (2020,1992723771196295872512,2283596308329535809693818492729469366918503727104)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p3 : j35p3.all run = true := by decide +kernel

def j35p4 : List Task := [
  (2021,1946140506975612436480,35681192317648997026464705023114373025945878528)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p4 : j35p4.all run = true := by decide +kernel

def j35p5 : List Task := [
  (2022,36208941004058787840,146150743552465453616603587706211666851029984477184)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p5 : j35p5.all run = true := by decide +kernel

def j35p6 : List Task := [
  (2023,1771344546438295060480,2283596308329535809693760464293586629300657848320),
  (2024,1946138255175798751232,38535687703060916788580974730468387651017768960)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p6 : j35p6.all run = true := by decide +kernel

def j35p7 : List Task := [
  (2025,32714147693219282944,134458685852327833209722874198351680974130776113152)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p7 : j35p7.all run = true := by decide +kernel

def j35p8 : List Task := [
  (2026,1845222720625587519488,2100908603663172944918261174577823583916234113024)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35p8 : j35p8.all run = true := by decide +kernel

def j35 : List Task := j35p0 ++ j35p1 ++ j35p2 ++ j35p3 ++ j35p4 ++ j35p5 ++ j35p6 ++ j35p7 ++ j35p8
theorem ok35 : j35.all run = true := by
  simp only [j35, List.all_append, ok35p0, ok35p1, ok35p2, ok35p3, ok35p4, ok35p5, ok35p6, ok35p7, ok35p8, Bool.and_true]

end CubesFive.Scan
