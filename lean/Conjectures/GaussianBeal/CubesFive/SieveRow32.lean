import Conjectures.GaussianBeal.CubesFive.SieveDefs
namespace CubesFive.Scan

def j32p0 : List Task := [
  (1923,31597254985631399936,146150698950975056555356066690013469409687451467776)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p0 : j32p0.all run = true := by decide +kernel

def j32p1 : List Task := [
  (1924,1771416604032332988416,2466284012995898674469182382751129731101024583680),
  (1925,2022231355954827362304,34253944624943037145407325748047603261027385344)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p1 : j32p1.all run = true := by decide +kernel

def j32p2 : List Task := [
  (1926,32786205287257210880,146150676650229858024729211329159826513927193231360)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p2 : j32p2.all run = true := by decide +kernel

def j32p3 : List Task := [
  (1927,1845133211582993530880,2648971717662261539244642986841818029925184045056)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p3 : j32p3.all run = true := by decide +kernel

def j32p4 : List Task := [
  (1928,1950750785619156271104,37108440010354956907523897686820492742079021056)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p4 : j32p4.all run = true := by decide +kernel

def j32p5 : List Task := [
  (1929,30498376676552998912,169534725148269503246617499883812688163569357815808)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p5 : j32p5.all run = true := by decide +kernel

def j32p6 : List Task := [
  (1930,1771363686736711385088,2283596308329535809693721778660441432208145645568)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p6 : j32p6.all run = true := by decide +kernel

def j32p7 : List Task := [
  (1931,2165192778101146255360,35681192317648997026465007254479204690692145152)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32p7 : j32p7.all run = true := by decide +kernel

def j32 : List Task := j32p0 ++ j32p1 ++ j32p2 ++ j32p3 ++ j32p4 ++ j32p5 ++ j32p6 ++ j32p7
theorem ok32 : j32.all run = true := by
  simp only [j32, List.all_append, ok32p0, ok32p1, ok32p2, ok32p3, ok32p4, ok32p5, ok32p6, ok32p7, Bool.and_true]

end CubesFive.Scan
