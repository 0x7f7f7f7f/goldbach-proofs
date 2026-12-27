import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 32+4i, 32+5i, 32+6i, 32+7i, 32+8i, 32+9i, 32+10i, 32+11i, 32+12i, 32+13i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g32_4 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 69614881227398585202097788232⟩,
  ⟨109, 33, 8, 25569310481363634206547344628769⟩,
  ⟨109, 76, 8, 1473192199461777888997328066188⟩,
  ⟨157, 28, 8, 23272583777922335097446305992266140955360460960⟩,
  ⟨157, 129, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨181, 19, 8, 769533410094924320745765851738650681084404411251163136⟩,
  ⟨181, 162, 8, 1264381440180550711638915245860957497648655743233382992⟩,
  ⟨193, 81, 8, 2480349367389681202485897854472609757436309102024687501456⟩,
  ⟨193, 112, 8, 705905946316164083428787575371781402005755797163927945737⟩,
  ⟨229, 107, 7, 112296104323874483825463285509736531114067416259151594638789075617081⟩]

def l32_4 : List (Nat × Nat) := []

theorem a32_4 : (g32_4).all (G33.approved 32 4 11) = true := by decide +kernel

theorem s32_4_0 : G33.spanB (G33.checked g32_4 l32_4) 0 128 = true := by decide +kernel

theorem s32_4_128 : G33.spanB (G33.checked g32_4 l32_4) 128 128 = true := by decide +kernel

theorem s32_4_256 : G33.spanB (G33.checked g32_4 l32_4) 256 128 = true := by decide +kernel

theorem s32_4_384 : G33.spanB (G33.checked g32_4 l32_4) 384 128 = true := by decide +kernel

theorem s32_4_512 : G33.spanB (G33.checked g32_4 l32_4) 512 128 = true := by decide +kernel

theorem s32_4_640 : G33.spanB (G33.checked g32_4 l32_4) 640 128 = true := by decide +kernel

theorem s32_4_768 : G33.spanB (G33.checked g32_4 l32_4) 768 128 = true := by decide +kernel

theorem s32_4_896 : G33.spanB (G33.checked g32_4 l32_4) 896 128 = true := by decide +kernel

theorem s32_4_1024 : G33.spanB (G33.checked g32_4 l32_4) 1024 128 = true := by decide +kernel

theorem s32_4_1152 : G33.spanB (G33.checked g32_4 l32_4) 1152 128 = true := by decide +kernel

theorem s32_4_1280 : G33.spanB (G33.checked g32_4 l32_4) 1280 128 = true := by decide +kernel

theorem s32_4_1408 : G33.spanB (G33.checked g32_4 l32_4) 1408 128 = true := by decide +kernel

theorem s32_4_1536 : G33.spanB (G33.checked g32_4 l32_4) 1536 128 = true := by decide +kernel

theorem e32_4 : ∀ j, j < 1664 → G33.checked g32_4 l32_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_4_1408 (by omega) (by omega)
  exact G33.readSpan s32_4_1536 (by omega) (by omega)

theorem shut32_4 : G33.Shut 11 (32, 4) :=
  G33.finish (G33.packCert g32_4 a32_4 e32_4) (by
    intro t ht
    simp [l32_4] at ht)

def g32_5 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 124807103836035010787583079379⟩,
  ⟨97, 75, 9, 7583064110334916469439283667⟩,
  ⟨109, 33, 8, 20369549345152198503539020936458⟩,
  ⟨109, 76, 8, 185881820950257193734588691678728⟩,
  ⟨157, 28, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨157, 129, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨181, 19, 8, 1015763598323292723856672349682899186243488488468460302⟩,
  ⟨181, 162, 8, 4499086151711960991283161666622328419803562803200⟩,
  ⟨193, 81, 8, 3191467609915316690725336060831179122674188331918928257696⟩,
  ⟨193, 112, 8, 10005233026723910256037644117493686512689491044643638632865⟩,
  ⟨229, 107, 7, 617157650419157636199702730760204008392519892843857430361368615201541⟩]

def l32_5 : List (Nat × Nat) := []

theorem a32_5 : (g32_5).all (G33.approved 32 5 11) = true := by decide +kernel

theorem s32_5_0 : G33.spanB (G33.checked g32_5 l32_5) 0 128 = true := by decide +kernel

theorem s32_5_128 : G33.spanB (G33.checked g32_5 l32_5) 128 128 = true := by decide +kernel

theorem s32_5_256 : G33.spanB (G33.checked g32_5 l32_5) 256 128 = true := by decide +kernel

theorem s32_5_384 : G33.spanB (G33.checked g32_5 l32_5) 384 128 = true := by decide +kernel

theorem s32_5_512 : G33.spanB (G33.checked g32_5 l32_5) 512 128 = true := by decide +kernel

theorem s32_5_640 : G33.spanB (G33.checked g32_5 l32_5) 640 128 = true := by decide +kernel

theorem s32_5_768 : G33.spanB (G33.checked g32_5 l32_5) 768 128 = true := by decide +kernel

theorem s32_5_896 : G33.spanB (G33.checked g32_5 l32_5) 896 128 = true := by decide +kernel

theorem s32_5_1024 : G33.spanB (G33.checked g32_5 l32_5) 1024 128 = true := by decide +kernel

theorem s32_5_1152 : G33.spanB (G33.checked g32_5 l32_5) 1152 128 = true := by decide +kernel

theorem s32_5_1280 : G33.spanB (G33.checked g32_5 l32_5) 1280 128 = true := by decide +kernel

theorem s32_5_1408 : G33.spanB (G33.checked g32_5 l32_5) 1408 128 = true := by decide +kernel

theorem s32_5_1536 : G33.spanB (G33.checked g32_5 l32_5) 1536 128 = true := by decide +kernel

theorem e32_5 : ∀ j, j < 1664 → G33.checked g32_5 l32_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_5_1408 (by omega) (by omega)
  exact G33.readSpan s32_5_1536 (by omega) (by omega)

theorem shut32_5 : G33.Shut 11 (32, 5) :=
  G33.finish (G33.packCert g32_5 a32_5 e32_5) (by
    intro t ht
    simp [l32_5] at ht)

def g32_6 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 643240874749110788352⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 82703222778294630267965083657⟩,
  ⟨97, 75, 9, 1245755740652270699663333040⟩,
  ⟨109, 33, 8, 90325443959182476842817722278800⟩,
  ⟨109, 76, 8, 20653804141633892945455143798940⟩,
  ⟨157, 28, 8, 23204014623795759141099959413844691119387971728⟩,
  ⟨157, 129, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨181, 19, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨181, 162, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨193, 81, 8, 3534618845606636358367404294962689549844913594803430703456⟩,
  ⟨193, 112, 8, 5153803457675287447737321137112176257509481340622493240729⟩,
  ⟨229, 107, 7, 113487804348719186337422395731404748037038247453612439564219672830081⟩,
  ⟨229, 122, 7, 462065966806327740853587097192573058232719082884900669793162653446464⟩,
  ⟨241, 64, 7, 376861752012137261020985811432051686916606317748869951297336434994842416⟩]

def l32_6 : List (Nat × Nat) := []

theorem a32_6 : (g32_6).all (G33.approved 32 6 11) = true := by decide +kernel

theorem s32_6_0 : G33.spanB (G33.checked g32_6 l32_6) 0 128 = true := by decide +kernel

theorem s32_6_128 : G33.spanB (G33.checked g32_6 l32_6) 128 128 = true := by decide +kernel

theorem s32_6_256 : G33.spanB (G33.checked g32_6 l32_6) 256 128 = true := by decide +kernel

theorem s32_6_384 : G33.spanB (G33.checked g32_6 l32_6) 384 128 = true := by decide +kernel

theorem s32_6_512 : G33.spanB (G33.checked g32_6 l32_6) 512 128 = true := by decide +kernel

theorem s32_6_640 : G33.spanB (G33.checked g32_6 l32_6) 640 128 = true := by decide +kernel

theorem s32_6_768 : G33.spanB (G33.checked g32_6 l32_6) 768 128 = true := by decide +kernel

theorem s32_6_896 : G33.spanB (G33.checked g32_6 l32_6) 896 128 = true := by decide +kernel

theorem s32_6_1024 : G33.spanB (G33.checked g32_6 l32_6) 1024 128 = true := by decide +kernel

theorem s32_6_1152 : G33.spanB (G33.checked g32_6 l32_6) 1152 128 = true := by decide +kernel

theorem s32_6_1280 : G33.spanB (G33.checked g32_6 l32_6) 1280 128 = true := by decide +kernel

theorem s32_6_1408 : G33.spanB (G33.checked g32_6 l32_6) 1408 128 = true := by decide +kernel

theorem s32_6_1536 : G33.spanB (G33.checked g32_6 l32_6) 1536 128 = true := by decide +kernel

theorem e32_6 : ∀ j, j < 1664 → G33.checked g32_6 l32_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_6_1408 (by omega) (by omega)
  exact G33.readSpan s32_6_1536 (by omega) (by omega)

theorem shut32_6 : G33.Shut 11 (32, 6) :=
  G33.finish (G33.packCert g32_6 a32_6 e32_6) (by
    intro t ht
    simp [l32_6] at ht)

def g32_7 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 79385334689752081963403720601⟩,
  ⟨97, 75, 9, 22418490548846215025273080376⟩,
  ⟨109, 33, 8, 346708517641909149893976400610825⟩,
  ⟨109, 76, 8, 548204495640257580901981669031973⟩,
  ⟨157, 28, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨157, 129, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨181, 19, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨181, 162, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨193, 81, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨193, 112, 8, 4660031997586570448239803460767579618078884057451796530448⟩,
  ⟨229, 107, 7, 83750808500770651957246053593494369528055417694772547794195112842392⟩]

def l32_7 : List (Nat × Nat) := []

theorem a32_7 : (g32_7).all (G33.approved 32 7 11) = true := by decide +kernel

theorem s32_7_0 : G33.spanB (G33.checked g32_7 l32_7) 0 128 = true := by decide +kernel

theorem s32_7_128 : G33.spanB (G33.checked g32_7 l32_7) 128 128 = true := by decide +kernel

theorem s32_7_256 : G33.spanB (G33.checked g32_7 l32_7) 256 128 = true := by decide +kernel

theorem s32_7_384 : G33.spanB (G33.checked g32_7 l32_7) 384 128 = true := by decide +kernel

theorem s32_7_512 : G33.spanB (G33.checked g32_7 l32_7) 512 128 = true := by decide +kernel

theorem s32_7_640 : G33.spanB (G33.checked g32_7 l32_7) 640 128 = true := by decide +kernel

theorem s32_7_768 : G33.spanB (G33.checked g32_7 l32_7) 768 128 = true := by decide +kernel

theorem s32_7_896 : G33.spanB (G33.checked g32_7 l32_7) 896 128 = true := by decide +kernel

theorem s32_7_1024 : G33.spanB (G33.checked g32_7 l32_7) 1024 128 = true := by decide +kernel

theorem s32_7_1152 : G33.spanB (G33.checked g32_7 l32_7) 1152 128 = true := by decide +kernel

theorem s32_7_1280 : G33.spanB (G33.checked g32_7 l32_7) 1280 128 = true := by decide +kernel

theorem s32_7_1408 : G33.spanB (G33.checked g32_7 l32_7) 1408 128 = true := by decide +kernel

theorem s32_7_1536 : G33.spanB (G33.checked g32_7 l32_7) 1536 128 = true := by decide +kernel

theorem e32_7 : ∀ j, j < 1664 → G33.checked g32_7 l32_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_7_1408 (by omega) (by omega)
  exact G33.readSpan s32_7_1536 (by omega) (by omega)

theorem shut32_7 : G33.Shut 11 (32, 7) :=
  G33.finish (G33.packCert g32_7 a32_7 e32_7) (by
    intro t ht
    simp [l32_7] at ht)

def g32_8 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 20440678486120149003908060548⟩,
  ⟨97, 75, 9, 45187490644878707223118759939⟩,
  ⟨109, 33, 8, 507863664736394783188921520016944⟩,
  ⟨109, 76, 8, 332293011063157393407025756703258⟩,
  ⟨157, 28, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨157, 129, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨181, 19, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨181, 162, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨193, 81, 8, 6811176506374782928637776781975183337634960630330212155426⟩,
  ⟨193, 112, 8, 6338912787600592972544766439704584156109605215977970110988⟩]

def l32_8 : List (Nat × Nat) := []

theorem a32_8 : (g32_8).all (G33.approved 32 8 11) = true := by decide +kernel

theorem s32_8_0 : G33.spanB (G33.checked g32_8 l32_8) 0 128 = true := by decide +kernel

theorem s32_8_128 : G33.spanB (G33.checked g32_8 l32_8) 128 128 = true := by decide +kernel

theorem s32_8_256 : G33.spanB (G33.checked g32_8 l32_8) 256 128 = true := by decide +kernel

theorem s32_8_384 : G33.spanB (G33.checked g32_8 l32_8) 384 128 = true := by decide +kernel

theorem s32_8_512 : G33.spanB (G33.checked g32_8 l32_8) 512 128 = true := by decide +kernel

theorem s32_8_640 : G33.spanB (G33.checked g32_8 l32_8) 640 128 = true := by decide +kernel

theorem s32_8_768 : G33.spanB (G33.checked g32_8 l32_8) 768 128 = true := by decide +kernel

theorem s32_8_896 : G33.spanB (G33.checked g32_8 l32_8) 896 128 = true := by decide +kernel

theorem s32_8_1024 : G33.spanB (G33.checked g32_8 l32_8) 1024 128 = true := by decide +kernel

theorem s32_8_1152 : G33.spanB (G33.checked g32_8 l32_8) 1152 128 = true := by decide +kernel

theorem s32_8_1280 : G33.spanB (G33.checked g32_8 l32_8) 1280 128 = true := by decide +kernel

theorem s32_8_1408 : G33.spanB (G33.checked g32_8 l32_8) 1408 128 = true := by decide +kernel

theorem s32_8_1536 : G33.spanB (G33.checked g32_8 l32_8) 1536 128 = true := by decide +kernel

theorem e32_8 : ∀ j, j < 1664 → G33.checked g32_8 l32_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_8_1408 (by omega) (by omega)
  exact G33.readSpan s32_8_1536 (by omega) (by omega)

theorem shut32_8 : G33.Shut 11 (32, 8) :=
  G33.finish (G33.packCert g32_8 a32_8 e32_8) (by
    intro t ht
    simp [l32_8] at ht)

def g32_9 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 91803207086048836858889118804⟩,
  ⟨97, 75, 9, 99170617689733078878650162567⟩,
  ⟨109, 33, 8, 88990250625258916038749604761621⟩,
  ⟨109, 76, 8, 1592051782192587488153697042544⟩,
  ⟨157, 28, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨157, 129, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨181, 19, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨181, 162, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨193, 81, 8, 7169235657102846044463373358438802592960436708141817172131⟩,
  ⟨193, 112, 8, 3141898553476556515127198247949534283623563914411191968104⟩,
  ⟨229, 107, 7, 72481618909376434689134528053407612188130485602827940378897183998412⟩]

def l32_9 : List (Nat × Nat) := []

theorem a32_9 : (g32_9).all (G33.approved 32 9 11) = true := by decide +kernel

theorem s32_9_0 : G33.spanB (G33.checked g32_9 l32_9) 0 128 = true := by decide +kernel

theorem s32_9_128 : G33.spanB (G33.checked g32_9 l32_9) 128 128 = true := by decide +kernel

theorem s32_9_256 : G33.spanB (G33.checked g32_9 l32_9) 256 128 = true := by decide +kernel

theorem s32_9_384 : G33.spanB (G33.checked g32_9 l32_9) 384 128 = true := by decide +kernel

theorem s32_9_512 : G33.spanB (G33.checked g32_9 l32_9) 512 128 = true := by decide +kernel

theorem s32_9_640 : G33.spanB (G33.checked g32_9 l32_9) 640 128 = true := by decide +kernel

theorem s32_9_768 : G33.spanB (G33.checked g32_9 l32_9) 768 128 = true := by decide +kernel

theorem s32_9_896 : G33.spanB (G33.checked g32_9 l32_9) 896 128 = true := by decide +kernel

theorem s32_9_1024 : G33.spanB (G33.checked g32_9 l32_9) 1024 128 = true := by decide +kernel

theorem s32_9_1152 : G33.spanB (G33.checked g32_9 l32_9) 1152 128 = true := by decide +kernel

theorem s32_9_1280 : G33.spanB (G33.checked g32_9 l32_9) 1280 128 = true := by decide +kernel

theorem s32_9_1408 : G33.spanB (G33.checked g32_9 l32_9) 1408 128 = true := by decide +kernel

theorem s32_9_1536 : G33.spanB (G33.checked g32_9 l32_9) 1536 128 = true := by decide +kernel

theorem e32_9 : ∀ j, j < 1664 → G33.checked g32_9 l32_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_9_1408 (by omega) (by omega)
  exact G33.readSpan s32_9_1536 (by omega) (by omega)

theorem shut32_9 : G33.Shut 11 (32, 9) :=
  G33.finish (G33.packCert g32_9 a32_9 e32_9) (by
    intro t ht
    simp [l32_9] at ht)

def g32_10 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 24784922938697845911251543170⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 630657412181985197278546755240300⟩,
  ⟨157, 28, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨157, 129, 8, 99468219733387531960228347034070811285299724352⟩,
  ⟨181, 19, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨181, 162, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨193, 81, 8, 394120182721641693261075600677018428623534076619035128086⟩,
  ⟨193, 112, 8, 6510299407303118122357612304660779763599682284988173392976⟩,
  ⟨229, 107, 7, 80900429787474056268128495229475382072407414678405987560150311300745⟩,
  ⟨229, 122, 7, 603665562046586865287323198538104000606351178128883772502299194168747⟩,
  ⟨241, 64, 7, 125202236179953641452157807497114803652165182723504295819798239810196264⟩]

def l32_10 : List (Nat × Nat) := []

theorem a32_10 : (g32_10).all (G33.approved 32 10 11) = true := by decide +kernel

theorem s32_10_0 : G33.spanB (G33.checked g32_10 l32_10) 0 128 = true := by decide +kernel

theorem s32_10_128 : G33.spanB (G33.checked g32_10 l32_10) 128 128 = true := by decide +kernel

theorem s32_10_256 : G33.spanB (G33.checked g32_10 l32_10) 256 128 = true := by decide +kernel

theorem s32_10_384 : G33.spanB (G33.checked g32_10 l32_10) 384 128 = true := by decide +kernel

theorem s32_10_512 : G33.spanB (G33.checked g32_10 l32_10) 512 128 = true := by decide +kernel

theorem s32_10_640 : G33.spanB (G33.checked g32_10 l32_10) 640 128 = true := by decide +kernel

theorem s32_10_768 : G33.spanB (G33.checked g32_10 l32_10) 768 128 = true := by decide +kernel

theorem s32_10_896 : G33.spanB (G33.checked g32_10 l32_10) 896 128 = true := by decide +kernel

theorem s32_10_1024 : G33.spanB (G33.checked g32_10 l32_10) 1024 128 = true := by decide +kernel

theorem s32_10_1152 : G33.spanB (G33.checked g32_10 l32_10) 1152 128 = true := by decide +kernel

theorem s32_10_1280 : G33.spanB (G33.checked g32_10 l32_10) 1280 128 = true := by decide +kernel

theorem s32_10_1408 : G33.spanB (G33.checked g32_10 l32_10) 1408 128 = true := by decide +kernel

theorem s32_10_1536 : G33.spanB (G33.checked g32_10 l32_10) 1536 128 = true := by decide +kernel

theorem e32_10 : ∀ j, j < 1664 → G33.checked g32_10 l32_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_10_1408 (by omega) (by omega)
  exact G33.readSpan s32_10_1536 (by omega) (by omega)

theorem shut32_10 : G33.Shut 11 (32, 10) :=
  G33.finish (G33.packCert g32_10 a32_10 e32_10) (by
    intro t ht
    simp [l32_10] at ht)

def g32_11 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 3880077524239547239233259908⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 406561044132988341075257007825429⟩,
  ⟨157, 28, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨157, 129, 8, 151491938626855916565114084202950293256810202122⟩,
  ⟨181, 19, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨181, 162, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨193, 81, 8, 6891280263122027524609778384270328079231314425802434809865⟩,
  ⟨193, 112, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨229, 107, 7, 652561142664258942525936397870573070269125505822641369826371712368851⟩]

def l32_11 : List (Nat × Nat) := []

theorem a32_11 : (g32_11).all (G33.approved 32 11 11) = true := by decide +kernel

theorem s32_11_0 : G33.spanB (G33.checked g32_11 l32_11) 0 128 = true := by decide +kernel

theorem s32_11_128 : G33.spanB (G33.checked g32_11 l32_11) 128 128 = true := by decide +kernel

theorem s32_11_256 : G33.spanB (G33.checked g32_11 l32_11) 256 128 = true := by decide +kernel

theorem s32_11_384 : G33.spanB (G33.checked g32_11 l32_11) 384 128 = true := by decide +kernel

theorem s32_11_512 : G33.spanB (G33.checked g32_11 l32_11) 512 128 = true := by decide +kernel

theorem s32_11_640 : G33.spanB (G33.checked g32_11 l32_11) 640 128 = true := by decide +kernel

theorem s32_11_768 : G33.spanB (G33.checked g32_11 l32_11) 768 128 = true := by decide +kernel

theorem s32_11_896 : G33.spanB (G33.checked g32_11 l32_11) 896 128 = true := by decide +kernel

theorem s32_11_1024 : G33.spanB (G33.checked g32_11 l32_11) 1024 128 = true := by decide +kernel

theorem s32_11_1152 : G33.spanB (G33.checked g32_11 l32_11) 1152 128 = true := by decide +kernel

theorem s32_11_1280 : G33.spanB (G33.checked g32_11 l32_11) 1280 128 = true := by decide +kernel

theorem s32_11_1408 : G33.spanB (G33.checked g32_11 l32_11) 1408 128 = true := by decide +kernel

theorem s32_11_1536 : G33.spanB (G33.checked g32_11 l32_11) 1536 128 = true := by decide +kernel

theorem e32_11 : ∀ j, j < 1664 → G33.checked g32_11 l32_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_11_1408 (by omega) (by omega)
  exact G33.readSpan s32_11_1536 (by omega) (by omega)

theorem shut32_11 : G33.Shut 11 (32, 11) :=
  G33.finish (G33.packCert g32_11 a32_11 e32_11) (by
    intro t ht
    simp [l32_11] at ht)

def g32_12 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 11663419868496300269275219434⟩,
  ⟨97, 75, 9, 61987166462953948351398789252⟩,
  ⟨109, 33, 8, 155099816367266060234367385600265⟩,
  ⟨109, 76, 8, 179145523669573597535401557533704⟩,
  ⟨157, 28, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨157, 129, 8, 25872378932048817704008294020171332603486964292⟩,
  ⟨181, 19, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨181, 162, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨193, 81, 8, 3360798639498861229389052622210197221800860386018638043969⟩,
  ⟨193, 112, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨229, 107, 7, 334483356968929448339400377459253290152801055253814016642127601033540⟩]

def l32_12 : List (Nat × Nat) := []

theorem a32_12 : (g32_12).all (G33.approved 32 12 11) = true := by decide +kernel

theorem s32_12_0 : G33.spanB (G33.checked g32_12 l32_12) 0 128 = true := by decide +kernel

theorem s32_12_128 : G33.spanB (G33.checked g32_12 l32_12) 128 128 = true := by decide +kernel

theorem s32_12_256 : G33.spanB (G33.checked g32_12 l32_12) 256 128 = true := by decide +kernel

theorem s32_12_384 : G33.spanB (G33.checked g32_12 l32_12) 384 128 = true := by decide +kernel

theorem s32_12_512 : G33.spanB (G33.checked g32_12 l32_12) 512 128 = true := by decide +kernel

theorem s32_12_640 : G33.spanB (G33.checked g32_12 l32_12) 640 128 = true := by decide +kernel

theorem s32_12_768 : G33.spanB (G33.checked g32_12 l32_12) 768 128 = true := by decide +kernel

theorem s32_12_896 : G33.spanB (G33.checked g32_12 l32_12) 896 128 = true := by decide +kernel

theorem s32_12_1024 : G33.spanB (G33.checked g32_12 l32_12) 1024 128 = true := by decide +kernel

theorem s32_12_1152 : G33.spanB (G33.checked g32_12 l32_12) 1152 128 = true := by decide +kernel

theorem s32_12_1280 : G33.spanB (G33.checked g32_12 l32_12) 1280 128 = true := by decide +kernel

theorem s32_12_1408 : G33.spanB (G33.checked g32_12 l32_12) 1408 128 = true := by decide +kernel

theorem s32_12_1536 : G33.spanB (G33.checked g32_12 l32_12) 1536 128 = true := by decide +kernel

theorem e32_12 : ∀ j, j < 1664 → G33.checked g32_12 l32_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_12_1408 (by omega) (by omega)
  exact G33.readSpan s32_12_1536 (by omega) (by omega)

theorem shut32_12 : G33.Shut 11 (32, 12) :=
  G33.finish (G33.packCert g32_12 a32_12 e32_12) (by
    intro t ht
    simp [l32_12] at ht)

def g32_13 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 1407690537185491805625159889⟩,
  ⟨97, 75, 9, 2482094992818802343865876802⟩,
  ⟨109, 33, 8, 387911963258610264923788470651458⟩,
  ⟨109, 76, 8, 170845938579744570213554092513964⟩,
  ⟨157, 28, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨157, 129, 8, 253109451623979422855683630893211514248070214⟩,
  ⟨181, 19, 8, 105649222152823322423134361332733266676342294166049410⟩,
  ⟨181, 162, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨193, 81, 8, 9852249250361331741695091817234262580356694437206512806880⟩,
  ⟨193, 112, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨229, 107, 7, 433123859579500488221513634282950758533822737580860426168661327242560⟩,
  ⟨229, 122, 7, 664165448846947337718026343516279272451482112021113025245018474750641⟩]

def l32_13 : List (Nat × Nat) := []

theorem a32_13 : (g32_13).all (G33.approved 32 13 11) = true := by decide +kernel

theorem s32_13_0 : G33.spanB (G33.checked g32_13 l32_13) 0 128 = true := by decide +kernel

theorem s32_13_128 : G33.spanB (G33.checked g32_13 l32_13) 128 128 = true := by decide +kernel

theorem s32_13_256 : G33.spanB (G33.checked g32_13 l32_13) 256 128 = true := by decide +kernel

theorem s32_13_384 : G33.spanB (G33.checked g32_13 l32_13) 384 128 = true := by decide +kernel

theorem s32_13_512 : G33.spanB (G33.checked g32_13 l32_13) 512 128 = true := by decide +kernel

theorem s32_13_640 : G33.spanB (G33.checked g32_13 l32_13) 640 128 = true := by decide +kernel

theorem s32_13_768 : G33.spanB (G33.checked g32_13 l32_13) 768 128 = true := by decide +kernel

theorem s32_13_896 : G33.spanB (G33.checked g32_13 l32_13) 896 128 = true := by decide +kernel

theorem s32_13_1024 : G33.spanB (G33.checked g32_13 l32_13) 1024 128 = true := by decide +kernel

theorem s32_13_1152 : G33.spanB (G33.checked g32_13 l32_13) 1152 128 = true := by decide +kernel

theorem s32_13_1280 : G33.spanB (G33.checked g32_13 l32_13) 1280 128 = true := by decide +kernel

theorem s32_13_1408 : G33.spanB (G33.checked g32_13 l32_13) 1408 128 = true := by decide +kernel

theorem s32_13_1536 : G33.spanB (G33.checked g32_13 l32_13) 1536 128 = true := by decide +kernel

theorem e32_13 : ∀ j, j < 1664 → G33.checked g32_13 l32_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s32_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s32_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s32_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s32_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s32_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s32_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s32_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s32_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s32_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s32_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s32_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s32_13_1408 (by omega) (by omega)
  exact G33.readSpan s32_13_1536 (by omega) (by omega)

theorem shut32_13 : G33.Shut 11 (32, 13) :=
  G33.finish (G33.packCert g32_13 a32_13 e32_13) (by
    intro t ht
    simp [l32_13] at ht)

end QEG
