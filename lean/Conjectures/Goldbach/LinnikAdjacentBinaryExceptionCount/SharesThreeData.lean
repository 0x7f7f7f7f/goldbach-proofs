import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesTile

/-! Exact certificates for three factors. The vertices below are intersections
of the ordering, visibility and score hyperplanes. Each entry gives a common
denominator followed by three points with coordinates x,y,z,|F|. -/
namespace AdjacentPair.Shares.Cone.Three
open Finset Filter MeasureTheory
open scoped Classical Topology

def t0 : Triangle := ⟨1800,⟨500,650,650,3600⟩,⟨600,600,600,3600⟩,⟨567,567,666,3600⟩⟩
def t1 : Triangle := ⟨5400,⟨1500,1950,1950,10800⟩,⟨1701,1701,1998,10800⟩,⟨1532,1870,1998,10800⟩⟩
def t2 : Triangle := ⟨37800,⟨11907,11907,13986,52542⟩,⟨11400,11400,15000,39360⟩,⟨10724,13090,13986,52542⟩⟩
def t3 : Triangle := ⟨20,⟨3,5,12,0⟩,⟨5,5,10,0⟩,⟨4,4,12,5⟩⟩
def t4 : Triangle := ⟨107100,⟨11900,37366,57834,357⟩,⟨11900,37450,57750,0⟩,⟨12036,37230,57834,0⟩⟩
def t5 : Triangle := ⟨61200,⟨6800,21400,33000,0⟩,⟨6800,21420,32980,85⟩,⟨11016,21420,28764,29070⟩⟩
def t6 : Triangle := ⟨244800,⟨27200,85600,132000,0⟩,⟨44064,85680,115056,116280⟩,⟨55080,74664,115056,145197⟩⟩
def t7 : Triangle := ⟨244800,⟨27200,85600,132000,0⟩,⟨55080,74664,115056,145197⟩,⟨55080,68544,121176,119187⟩⟩
def t8 : Triangle := ⟨244800,⟨27200,85600,132000,0⟩,⟨55080,68544,121176,119187⟩,⟨44064,68544,132192,43452⟩⟩
def t9 : Triangle := ⟨428400,⟨47600,149800,231000,0⟩,⟨77112,119952,231336,76041⟩,⟨48144,148920,231336,0⟩⟩
def t10 : Triangle := ⟨6300,⟨700,2114,3486,0⟩,⟨700,2198,3402,21⟩,⟨708,2190,3402,0⟩⟩
def t11 : Triangle := ⟨12600,⟨1400,3528,7672,175⟩,⟨1400,4228,6972,0⟩,⟨1416,4380,6804,0⟩⟩
def t12 : Triangle := ⟨25200,⟨2800,7056,15344,350⟩,⟨2832,8760,13608,0⟩,⟨4536,7056,13608,4473⟩⟩
def t13 : Triangle := ⟨1600,⟨288,560,752,760⟩,⟨360,560,680,715⟩,⟨360,488,752,949⟩⟩
def t14 : Triangle := ⟨198000,⟨22000,69850,106150,0⟩,⟨22000,77220,98780,3685⟩,⟨22536,77220,98244,0⟩⟩
def t15 : Triangle := ⟨198000,⟨22000,69300,106700,275⟩,⟨22000,69850,106150,0⟩,⟨22536,77220,98244,0⟩⟩
def t16 : Triangle := ⟨198000,⟨22000,69300,106700,275⟩,⟨22536,77220,98244,0⟩,⟨27720,77220,93060,35640⟩⟩
def t17 : Triangle := ⟨3600,⟨400,1260,1940,5⟩,⟨504,1404,1692,648⟩,⟨648,1260,1692,1710⟩⟩
def t18 : Triangle := ⟨1600,⟨224,624,752,288⟩,⟨336,624,640,218⟩,⟨360,600,640,395⟩⟩
def t19 : Triangle := ⟨1600,⟨224,624,752,288⟩,⟨360,600,640,395⟩,⟨360,560,680,715⟩⟩
def t20 : Triangle := ⟨1600,⟨224,624,752,288⟩,⟨360,560,680,715⟩,⟨288,560,752,760⟩⟩
def t21 : Triangle := ⟨1600,⟨400,448,752,684⟩,⟨360,448,792,779⟩,⟨360,488,752,949⟩⟩
def t22 : Triangle := ⟨800,⟨200,280,320,160⟩,⟨224,256,320,1⟩,⟨224,224,352,105⟩⟩
def t23 : Triangle := ⟨800,⟨200,280,320,160⟩,⟨224,224,352,105⟩,⟨200,224,376,342⟩⟩
def t24 : Triangle := ⟨1600,⟨400,560,640,320⟩,⟨400,448,752,684⟩,⟨360,488,752,949⟩⟩
def t25 : Triangle := ⟨1600,⟨400,560,640,320⟩,⟨360,488,752,949⟩,⟨360,560,680,715⟩⟩
def t26 : Triangle := ⟨320,⟨72,120,128,79⟩,⟨80,112,128,64⟩,⟨72,112,136,143⟩⟩

def tiles : List Triangle := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26]

set_option maxHeartbeats 1000000 in
theorem good : tiles.all (Triangle.good 2) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem price : (tiles.map (Triangle.price 2)).sum ≤ 5160744000000 := by decide +kernel


theorem hit0 {x y F : ℝ} (h₀ : 0 ≤ -12*x + 12*y)
    (h₁ : 0 ≤ (332*x + 268*y - 189)/11) (h₂ : 0 ≤ (-200*x - 400*y + 200)/11)
    (hF : |F| ≤ 2) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t0,by simp [tiles],![-12*x + 12*y,(332*x + 268*y - 189)/11,(-200*x - 400*y + 200)/11],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t0]; ring)

theorem hit1 {x y F : ℝ} (h₀ : 0 ≤ (900*x + 900*y - 567)/8)
    (h₁ : 0 ≤ (9000*x + 3600*y - 3800)/169) (h₂ : 0 ≤ (-224100*x - 180900*y + 127575)/1352)
    (hF : |F| ≤ 2) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t1,by simp [tiles],![(900*x + 900*y - 567)/8,(9000*x + 3600*y - 3800)/169,(-224100*x - 180900*y + 127575)/1352],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t1]; ring)

theorem hit2 {x y F : ℝ} (h₀ : 0 ≤ (9000*x + 3600*y - 3800)/169)
    (h₁ : 0 ≤ (-6300*x - 6300*y + 3969)/169) (h₂ : 0 ≤ (-2700*x + 2700*y)/169)
    (hF : |F| ≤ (65*x + 65*y - 34)/5) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t2,by simp [tiles],![(9000*x + 3600*y - 3800)/169,(-6300*x - 6300*y + 3969)/169,(-2700*x + 2700*y)/169],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t2]; ring)

theorem hit3 {x y F : ℝ} (h₀ : 0 ≤ -10*x + 10*y)
    (h₁ : 0 ≤ 10*x + 10*y - 4) (h₂ : 0 ≤ -20*y + 5)
    (hF : |F| ≤ (-20*y + 5)/4) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t3,by simp [tiles],![-10*x + 10*y,10*x + 10*y - 4,-20*y + 5],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t3]; ring)

theorem hit4 {x y F : ℝ} (h₀ : 0 ≤ (-4125*x - 2550*y + 1350)/2)
    (h₁ : 0 ≤ (2550*x + 2550*y - 1173)/2) (h₂ : 0 ≤ (1575*x - 175)/2)
    (hF : |F| ≤ (-55*x - 34*y + 18)/8) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t4,by simp [tiles],![(-4125*x - 2550*y + 1350)/2,(2550*x + 2550*y - 1173)/2,(1575*x - 175)/2],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t4]; ring)

theorem hit5 {x y F : ℝ} (h₀ : 0 ≤ -3060*y + 1071)
    (h₁ : 0 ≤ (-450*x + 94860*y - 33120)/31) (h₂ : 0 ≤ (450*x - 50)/31)
    (hF : |F| ≤ (55*x + 34*y - 18)/8) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t5,by simp [tiles],![-3060*y + 1071,(-450*x + 94860*y - 33120)/31,(450*x - 50)/31],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t5]; ring)

theorem hit6 {x y F : ℝ} (h₀ : 0 ≤ (-5100*x - 5100*y + 2703)/353)
    (h₁ : 0 ≤ (136700*x + 348500*y - 137050)/9531) (h₂ : 0 ≤ (1000*x - 210800*y + 73600)/9531)
    (hF : |F| ≤ (55*x + 34*y - 18)/8) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t6,by simp [tiles],![(-5100*x - 5100*y + 2703)/353,(136700*x + 348500*y - 137050)/9531,(1000*x - 210800*y + 73600)/9531],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t6]; ring)

theorem hit7 {x y F : ℝ} (h₀ : 0 ≤ (-360*x + 81)/41)
    (h₁ : 0 ≤ (416*x + 680*y - 284)/17) (h₂ : 0 ≤ (-10936*x - 27880*y + 10964)/697)
    (hF : |F| ≤ (55*x + 34*y - 18)/8) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t7,by simp [tiles],![(-360*x + 81)/41,(416*x + 680*y - 284)/17,(-10936*x - 27880*y + 10964)/697],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t7]; ring)

theorem hit8 {x y F : ℝ} (h₀ : 0 ≤ (7650*y - 2142)/533)
    (h₁ : 0 ≤ (106600*x + 105400*y - 48700)/4797) (h₂ : 0 ≤ (-2600*x - 4250*y + 1775)/117)
    (hF : |F| ≤ (55*x + 34*y - 18)/8) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t8,by simp [tiles],![(7650*y - 2142)/533,(106600*x + 105400*y - 48700)/4797,(-2600*x - 4250*y + 1775)/117],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t8]; ring)

theorem hit9 {x y F : ℝ} (h₀ : 0 ≤ (2550*x + 2550*y - 1173)/2)
    (h₁ : 0 ≤ (2750*x + 1700*y - 900)/71) (h₂ : 0 ≤ (-186550*x - 184450*y + 85225)/142)
    (hF : |F| ≤ (55*x + 34*y - 18)/8) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t9,by simp [tiles],![(2550*x + 2550*y - 1173)/2,(2750*x + 1700*y - 900)/71,(-186550*x - 184450*y + 85225)/142],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t9]; ring)

theorem hit10 {x y F : ℝ} (h₀ : 0 ≤ (-150*x - 150*y + 69)/2)
    (h₁ : 0 ≤ (-1425*x + 150*y + 108)/2) (h₂ : 0 ≤ (1575*x - 175)/2)
    (hF : |F| ≤ (-475*x + 50*y + 36)/200) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t10,by simp [tiles],![(-150*x - 150*y + 69)/2,(-1425*x + 150*y + 108)/2,(1575*x - 175)/2],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t10]; ring)

theorem hit11 {x y F : ℝ} (h₀ : 0 ≤ (4275*x - 450*y - 324)/25)
    (h₁ : 0 ≤ (-47925*x + 900*y + 5073)/50) (h₂ : 0 ≤ (1575*x - 175)/2)
    (hF : |F| ≤ (475*x - 50*y - 36)/200) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t11,by simp [tiles],![(4275*x - 450*y - 324)/25,(-47925*x + 900*y + 5073)/50,(1575*x - 175)/2],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t11]; ring)

theorem hit12 {x y F : ℝ} (h₀ : 0 ≤ (-450*x - 450*y + 207)/31)
    (h₁ : 0 ≤ (1050*y - 294)/71) (h₂ : 0 ≤ (31950*x - 600*y - 3382)/2201)
    (hF : |F| ≤ (475*x - 50*y - 36)/200) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t12,by simp [tiles],![(-450*x - 450*y + 207)/31,(1050*y - 294)/71,(31950*x - 600*y - 3382)/2201],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t12]; ring)

theorem hit13 {x y F : ℝ} (h₀ : 0 ≤ (-200*x + 45)/9)
    (h₁ : 0 ≤ (200*x + 200*y - 106)/9) (h₂ : 0 ≤ (-200*y + 70)/9)
    (hF : |F| ≤ (-25*x - 130*y + 69)/40) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t13,by simp [tiles],![(-200*x + 45)/9,(200*x + 200*y - 106)/9,(-200*y + 70)/9],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t13]; ring)

theorem hit14 {x y F : ℝ} (h₀ : 0 ≤ (-1800*y + 702)/67)
    (h₁ : 0 ≤ (-24750*x + 1800*y + 2115)/67) (h₂ : 0 ≤ (24750*x - 2750)/67)
    (hF : |F| ≤ (-550*x + 40*y + 47)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t14,by simp [tiles],![(-1800*y + 702)/67,(-24750*x + 1800*y + 2115)/67,(24750*x - 2750)/67],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t14]; ring)

theorem hit15 {x y F : ℝ} (h₀ : 0 ≤ 4950*x - 360*y - 423)
    (h₁ : 0 ≤ (-356400*x + 24120*y + 31158)/67) (h₂ : 0 ≤ (24750*x - 2750)/67)
    (hF : |F| ≤ (550*x - 40*y - 47)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t15,by simp [tiles],![4950*x - 360*y - 423,(-356400*x + 24120*y + 31158)/67,(24750*x - 2750)/67],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t15]; ring)

theorem hit16 {x y F : ℝ} (h₀ : 0 ≤ (-100*y + 39)/4)
    (h₁ : 0 ≤ (-99000*x + 71500*y - 14025)/2592) (h₂ : 0 ≤ (99000*x - 6700*y - 8655)/2592)
    (hF : |F| ≤ (550*x - 40*y - 47)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t16,by simp [tiles],![(-100*y + 39)/4,(-99000*x + 71500*y - 14025)/2592,(99000*x - 6700*y - 8655)/2592],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t16]; ring)

theorem hit17 {x y F : ℝ} (h₀ : 0 ≤ (-900*x - 900*y + 477)/62)
    (h₁ : 0 ≤ (100*y - 35)/4) (h₂ : 0 ≤ (1800*x - 1300*y + 255)/124)
    (hF : |F| ≤ (550*x - 40*y - 47)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t17,by simp [tiles],![(-900*x - 900*y + 477)/62,(100*y - 35)/4,(1800*x - 1300*y + 255)/124],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t17]; ring)

theorem hit18 {x y F : ℝ} (h₀ : 0 ≤ (-100*x - 100*y + 60)/7)
    (h₁ : 0 ≤ (300*x + 1700*y - 705)/21) (h₂ : 0 ≤ (-200*y + 78)/3)
    (hF : |F| ≤ (-50*x - 640*y + 271)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t18,by simp [tiles],![(-100*x - 100*y + 60)/7,(300*x + 1700*y - 705)/21,(-200*y + 78)/3],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t18]; ring)

theorem hit19 {x y F : ℝ} (h₀ : 0 ≤ (-200*x + 45)/17)
    (h₁ : 0 ≤ (320*x + 680*y - 310)/17) (h₂ : 0 ≤ (-120*x - 680*y + 282)/17)
    (hF : |F| ≤ (-50*x - 640*y + 271)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t19,by simp [tiles],![(-200*x + 45)/17,(320*x + 680*y - 310)/17,(-120*x - 680*y + 282)/17],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t19]; ring)

theorem hit20 {x y F : ℝ} (h₀ : 0 ≤ (100*y - 35)/4)
    (h₁ : 0 ≤ (200*x + 200*y - 106)/9) (h₂ : 0 ≤ (-800*x - 1700*y + 775)/36)
    (hF : |F| ≤ (-50*x - 640*y + 271)/80) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t20,by simp [tiles],![(100*y - 35)/4,(200*x + 200*y - 106)/9,(-800*x - 1700*y + 775)/36],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t20]; ring)

theorem hit21 {x y F : ℝ} (h₀ : 0 ≤ 40*x - 9)
    (h₁ : 0 ≤ (-200*x - 200*y + 106)/5) (h₂ : 0 ≤ (200*y - 56)/5)
    (hF : |F| ≤ (-380*x + 680*y - 27)/160) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t21,by simp [tiles],![40*x - 9,(-200*x - 200*y + 106)/5,(200*y - 56)/5],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t21]; ring)

theorem hit22 {x y F : ℝ} (h₀ : 0 ≤ (-100*x + 28)/3)
    (h₁ : 0 ≤ (175*x + 75*y - 70)/3) (h₂ : 0 ≤ -25*x - 25*y + 15)
    (hF : |F| ≤ (-1580*x - 520*y + 609)/160) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t22,by simp [tiles],![(-100*x + 28)/3,(175*x + 75*y - 70)/3,-25*x - 25*y + 15],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t22]; ring)

theorem hit23 {x y F : ℝ} (h₀ : 0 ≤ (100*y - 28)/7)
    (h₁ : 0 ≤ (100*x - 25)/3) (h₂ : 0 ≤ (-700*x - 300*y + 280)/21)
    (hF : |F| ≤ (-1580*x - 520*y + 609)/160) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t23,by simp [tiles],![(100*y - 28)/7,(100*x - 25)/3,(-700*x - 300*y + 280)/21],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t23]; ring)

theorem hit24 {x y F : ℝ} (h₀ : 0 ≤ (100*x + 100*y - 53)/7)
    (h₁ : 0 ≤ (180*x - 100*y - 10)/7) (h₂ : 0 ≤ -40*x + 10)
    (hF : |F| ≤ (-1580*x - 520*y + 609)/160) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t24,by simp [tiles],![(100*x + 100*y - 53)/7,(180*x - 100*y - 10)/7,-40*x + 10],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t24]; ring)

theorem hit25 {x y F : ℝ} (h₀ : 0 ≤ 40*x - 9)
    (h₁ : 0 ≤ (-200*y + 70)/9) (h₂ : 0 ≤ (-360*x + 200*y + 20)/9)
    (hF : |F| ≤ (-1580*x - 520*y + 609)/160) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t25,by simp [tiles],![40*x - 9,(-200*y + 70)/9,(-360*x + 200*y + 20)/9],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t25]; ring)

theorem hit26 {x y F : ℝ} (h₀ : 0 ≤ 40*y - 14)
    (h₁ : 0 ≤ 40*x - 9) (h₂ : 0 ≤ -40*x - 40*y + 24)
    (hF : |F| ≤ (-316*x - 256*y + 175)/32) :
    ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F := by
  refine ⟨t26,by simp [tiles],![40*y - 14,40*x - 9,-40*x - 40*y + 24],?_,?_,?_,?_,?_,hF.trans_eq ?_⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  all_goals (norm_num [Triangle.mix,t26]; ring)

end AdjacentPair.Shares.Cone.Three

