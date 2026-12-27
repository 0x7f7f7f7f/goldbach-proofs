import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 31+6i, 31+7i, 31+8i, 31+9i, 31+10i, 31+11i, 31+12i, 31+13i, 31+14i, 31+15i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g31_6 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 119229484815911279796104505620⟩,
  ⟨97, 75, 9, 52634241268127122303295240880⟩,
  ⟨109, 33, 8, 355542975715965405222310497751744⟩,
  ⟨109, 76, 8, 208081685603178895503005664149520⟩,
  ⟨157, 28, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨157, 129, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨181, 19, 8, 892312705749142591806833340563600405193515026905043969⟩,
  ⟨181, 162, 8, 105649222152823322423134361332733266676342294166049410⟩,
  ⟨193, 81, 8, 332585480859667782587200886657650396281003204464527810672⟩,
  ⟨193, 112, 8, 4145623481490651212814992264825206784847441811595785392191⟩,
  ⟨229, 107, 7, 72876724938913647482656689431985211548183666673009250906523170376866⟩]

def l31_6 : List (Nat × Nat) := []

theorem a31_6 : (g31_6).all (G33.approved 31 6 11) = true := by decide +kernel

theorem s31_6_0 : G33.spanB (G33.checked g31_6 l31_6) 0 128 = true := by decide +kernel

theorem s31_6_128 : G33.spanB (G33.checked g31_6 l31_6) 128 128 = true := by decide +kernel

theorem s31_6_256 : G33.spanB (G33.checked g31_6 l31_6) 256 128 = true := by decide +kernel

theorem s31_6_384 : G33.spanB (G33.checked g31_6 l31_6) 384 128 = true := by decide +kernel

theorem s31_6_512 : G33.spanB (G33.checked g31_6 l31_6) 512 128 = true := by decide +kernel

theorem s31_6_640 : G33.spanB (G33.checked g31_6 l31_6) 640 128 = true := by decide +kernel

theorem s31_6_768 : G33.spanB (G33.checked g31_6 l31_6) 768 128 = true := by decide +kernel

theorem s31_6_896 : G33.spanB (G33.checked g31_6 l31_6) 896 128 = true := by decide +kernel

theorem s31_6_1024 : G33.spanB (G33.checked g31_6 l31_6) 1024 128 = true := by decide +kernel

theorem s31_6_1152 : G33.spanB (G33.checked g31_6 l31_6) 1152 128 = true := by decide +kernel

theorem s31_6_1280 : G33.spanB (G33.checked g31_6 l31_6) 1280 128 = true := by decide +kernel

theorem s31_6_1408 : G33.spanB (G33.checked g31_6 l31_6) 1408 128 = true := by decide +kernel

theorem s31_6_1536 : G33.spanB (G33.checked g31_6 l31_6) 1536 128 = true := by decide +kernel

theorem e31_6 : ∀ j, j < 1664 → G33.checked g31_6 l31_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_6_1408 (by omega) (by omega)
  exact G33.readSpan s31_6_1536 (by omega) (by omega)

theorem shut31_6 : G33.Shut 11 (31, 6) :=
  G33.finish (G33.packCert g31_6 a31_6 e31_6) (by
    intro t ht
    simp [l31_6] at ht)

def g31_7 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 87197789986168170004896559796⟩,
  ⟨97, 75, 9, 54481471383953123584844139558⟩,
  ⟨109, 33, 8, 8659239162015379701595123092510⟩,
  ⟨109, 76, 8, 14619146703561740464892956135684⟩,
  ⟨157, 28, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨157, 129, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨181, 19, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨181, 162, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨193, 81, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨193, 112, 8, 10201490400222569821740169574459876773477898033398795114257⟩,
  ⟨229, 107, 7, 115752833568977362524167892084322271409758037190745691379882118494349⟩,
  ⟨229, 122, 7, 62347654216266629043363756076642908819792553792071677658599644333578⟩,
  ⟨241, 64, 7, 231386547869104610236276273505604444953775346977898322786942031795478596⟩,
  ⟨241, 177, 7, 253518282061025591348180172887068414985241056854985501699524733134769170⟩]

def l31_7 : List (Nat × Nat) := []

theorem a31_7 : (g31_7).all (G33.approved 31 7 11) = true := by decide +kernel

theorem s31_7_0 : G33.spanB (G33.checked g31_7 l31_7) 0 128 = true := by decide +kernel

theorem s31_7_128 : G33.spanB (G33.checked g31_7 l31_7) 128 128 = true := by decide +kernel

theorem s31_7_256 : G33.spanB (G33.checked g31_7 l31_7) 256 128 = true := by decide +kernel

theorem s31_7_384 : G33.spanB (G33.checked g31_7 l31_7) 384 128 = true := by decide +kernel

theorem s31_7_512 : G33.spanB (G33.checked g31_7 l31_7) 512 128 = true := by decide +kernel

theorem s31_7_640 : G33.spanB (G33.checked g31_7 l31_7) 640 128 = true := by decide +kernel

theorem s31_7_768 : G33.spanB (G33.checked g31_7 l31_7) 768 128 = true := by decide +kernel

theorem s31_7_896 : G33.spanB (G33.checked g31_7 l31_7) 896 128 = true := by decide +kernel

theorem s31_7_1024 : G33.spanB (G33.checked g31_7 l31_7) 1024 128 = true := by decide +kernel

theorem s31_7_1152 : G33.spanB (G33.checked g31_7 l31_7) 1152 128 = true := by decide +kernel

theorem s31_7_1280 : G33.spanB (G33.checked g31_7 l31_7) 1280 128 = true := by decide +kernel

theorem s31_7_1408 : G33.spanB (G33.checked g31_7 l31_7) 1408 128 = true := by decide +kernel

theorem s31_7_1536 : G33.spanB (G33.checked g31_7 l31_7) 1536 128 = true := by decide +kernel

theorem e31_7 : ∀ j, j < 1664 → G33.checked g31_7 l31_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_7_1408 (by omega) (by omega)
  exact G33.readSpan s31_7_1536 (by omega) (by omega)

theorem shut31_7 : G33.Shut 11 (31, 7) :=
  G33.finish (G33.packCert g31_7 a31_7 e31_7) (by
    intro t ht
    simp [l31_7] at ht)

def g31_8 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 40571903547513000413546053908⟩,
  ⟨97, 75, 9, 43511998684271588259557345938⟩,
  ⟨109, 33, 8, 310666085778756597465528624240059⟩,
  ⟨109, 76, 8, 46933154005087037193667078863360⟩,
  ⟨157, 28, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨157, 129, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨181, 19, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨181, 162, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨193, 81, 8, 198460160230098384491853512105580275451547989475601853826⟩,
  ⟨193, 112, 8, 7998167007859370687102229280316804432344239692303847948420⟩,
  ⟨229, 107, 7, 141856630134144950059222590245503233335581905972338548339575778019712⟩,
  ⟨229, 122, 7, 67537351071873675108216951579440985108189736619268668200671389207200⟩]

def l31_8 : List (Nat × Nat) := []

theorem a31_8 : (g31_8).all (G33.approved 31 8 11) = true := by decide +kernel

theorem s31_8_0 : G33.spanB (G33.checked g31_8 l31_8) 0 128 = true := by decide +kernel

theorem s31_8_128 : G33.spanB (G33.checked g31_8 l31_8) 128 128 = true := by decide +kernel

theorem s31_8_256 : G33.spanB (G33.checked g31_8 l31_8) 256 128 = true := by decide +kernel

theorem s31_8_384 : G33.spanB (G33.checked g31_8 l31_8) 384 128 = true := by decide +kernel

theorem s31_8_512 : G33.spanB (G33.checked g31_8 l31_8) 512 128 = true := by decide +kernel

theorem s31_8_640 : G33.spanB (G33.checked g31_8 l31_8) 640 128 = true := by decide +kernel

theorem s31_8_768 : G33.spanB (G33.checked g31_8 l31_8) 768 128 = true := by decide +kernel

theorem s31_8_896 : G33.spanB (G33.checked g31_8 l31_8) 896 128 = true := by decide +kernel

theorem s31_8_1024 : G33.spanB (G33.checked g31_8 l31_8) 1024 128 = true := by decide +kernel

theorem s31_8_1152 : G33.spanB (G33.checked g31_8 l31_8) 1152 128 = true := by decide +kernel

theorem s31_8_1280 : G33.spanB (G33.checked g31_8 l31_8) 1280 128 = true := by decide +kernel

theorem s31_8_1408 : G33.spanB (G33.checked g31_8 l31_8) 1408 128 = true := by decide +kernel

theorem s31_8_1536 : G33.spanB (G33.checked g31_8 l31_8) 1536 128 = true := by decide +kernel

theorem e31_8 : ∀ j, j < 1664 → G33.checked g31_8 l31_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_8_1408 (by omega) (by omega)
  exact G33.readSpan s31_8_1536 (by omega) (by omega)

theorem shut31_8 : G33.Shut 11 (31, 8) :=
  G33.finish (G33.packCert g31_8 a31_8 e31_8) (by
    intro t ht
    simp [l31_8] at ht)

def g31_9 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 12392103946405933399121402696⟩,
  ⟨97, 75, 9, 1407690537185491805625159889⟩,
  ⟨109, 33, 8, 496981439532638650077817075168259⟩,
  ⟨109, 76, 8, 182690666163166435055457536868676⟩,
  ⟨157, 28, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨157, 129, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨181, 19, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨181, 162, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨193, 81, 8, 886069970556479719227245109326580424816140559423462554688⟩,
  ⟨193, 112, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨229, 107, 7, 470219386760979467562272516216077744803985454272798968509120697874694⟩]

def l31_9 : List (Nat × Nat) := []

theorem a31_9 : (g31_9).all (G33.approved 31 9 11) = true := by decide +kernel

theorem s31_9_0 : G33.spanB (G33.checked g31_9 l31_9) 0 128 = true := by decide +kernel

theorem s31_9_128 : G33.spanB (G33.checked g31_9 l31_9) 128 128 = true := by decide +kernel

theorem s31_9_256 : G33.spanB (G33.checked g31_9 l31_9) 256 128 = true := by decide +kernel

theorem s31_9_384 : G33.spanB (G33.checked g31_9 l31_9) 384 128 = true := by decide +kernel

theorem s31_9_512 : G33.spanB (G33.checked g31_9 l31_9) 512 128 = true := by decide +kernel

theorem s31_9_640 : G33.spanB (G33.checked g31_9 l31_9) 640 128 = true := by decide +kernel

theorem s31_9_768 : G33.spanB (G33.checked g31_9 l31_9) 768 128 = true := by decide +kernel

theorem s31_9_896 : G33.spanB (G33.checked g31_9 l31_9) 896 128 = true := by decide +kernel

theorem s31_9_1024 : G33.spanB (G33.checked g31_9 l31_9) 1024 128 = true := by decide +kernel

theorem s31_9_1152 : G33.spanB (G33.checked g31_9 l31_9) 1152 128 = true := by decide +kernel

theorem s31_9_1280 : G33.spanB (G33.checked g31_9 l31_9) 1280 128 = true := by decide +kernel

theorem s31_9_1408 : G33.spanB (G33.checked g31_9 l31_9) 1408 128 = true := by decide +kernel

theorem s31_9_1536 : G33.spanB (G33.checked g31_9 l31_9) 1536 128 = true := by decide +kernel

theorem e31_9 : ∀ j, j < 1664 → G33.checked g31_9 l31_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_9_1408 (by omega) (by omega)
  exact G33.readSpan s31_9_1536 (by omega) (by omega)

theorem shut31_9 : G33.Shut 11 (31, 9) :=
  G33.finish (G33.packCert g31_9 a31_9 e31_9) (by
    intro t ht
    simp [l31_9] at ht)

def g31_10 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 79800046049467778137407386132⟩,
  ⟨97, 75, 9, 11663419868496300269275219434⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 163247189732901579739091899412482⟩,
  ⟨157, 28, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨157, 129, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨181, 19, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨181, 162, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨193, 81, 8, 12166413537113645790306663030150432681721630748055660208725⟩,
  ⟨193, 112, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨229, 107, 7, 485322138526533062736084904833987358166214735873780912912810911699997⟩,
  ⟨229, 122, 7, 691719783759900277471870370153176317363625580328037477726459944766213⟩,
  ⟨241, 64, 7, 2486358091304952675484263306396659523202416861027898632319623463150031054⟩]

def l31_10 : List (Nat × Nat) := []

theorem a31_10 : (g31_10).all (G33.approved 31 10 11) = true := by decide +kernel

theorem s31_10_0 : G33.spanB (G33.checked g31_10 l31_10) 0 128 = true := by decide +kernel

theorem s31_10_128 : G33.spanB (G33.checked g31_10 l31_10) 128 128 = true := by decide +kernel

theorem s31_10_256 : G33.spanB (G33.checked g31_10 l31_10) 256 128 = true := by decide +kernel

theorem s31_10_384 : G33.spanB (G33.checked g31_10 l31_10) 384 128 = true := by decide +kernel

theorem s31_10_512 : G33.spanB (G33.checked g31_10 l31_10) 512 128 = true := by decide +kernel

theorem s31_10_640 : G33.spanB (G33.checked g31_10 l31_10) 640 128 = true := by decide +kernel

theorem s31_10_768 : G33.spanB (G33.checked g31_10 l31_10) 768 128 = true := by decide +kernel

theorem s31_10_896 : G33.spanB (G33.checked g31_10 l31_10) 896 128 = true := by decide +kernel

theorem s31_10_1024 : G33.spanB (G33.checked g31_10 l31_10) 1024 128 = true := by decide +kernel

theorem s31_10_1152 : G33.spanB (G33.checked g31_10 l31_10) 1152 128 = true := by decide +kernel

theorem s31_10_1280 : G33.spanB (G33.checked g31_10 l31_10) 1280 128 = true := by decide +kernel

theorem s31_10_1408 : G33.spanB (G33.checked g31_10 l31_10) 1408 128 = true := by decide +kernel

theorem s31_10_1536 : G33.spanB (G33.checked g31_10 l31_10) 1536 128 = true := by decide +kernel

theorem e31_10 : ∀ j, j < 1664 → G33.checked g31_10 l31_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_10_1408 (by omega) (by omega)
  exact G33.readSpan s31_10_1536 (by omega) (by omega)

theorem shut31_10 : G33.Shut 11 (31, 10) :=
  G33.finish (G33.packCert g31_10 a31_10 e31_10) (by
    intro t ht
    simp [l31_10] at ht)

def g31_11 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 7740642303652554564063759637⟩,
  ⟨97, 75, 9, 3880077524239547239233259908⟩,
  ⟨109, 33, 8, 103005873014161969412406165913864⟩,
  ⟨109, 76, 8, 165609965215303046218118834755920⟩,
  ⟨157, 28, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨157, 129, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨181, 19, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨181, 162, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨193, 81, 8, 874013916070497299686127097317494339694391712641632747543⟩,
  ⟨193, 112, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨229, 107, 7, 54005137582642759127883750644539841564546611316768709427160032961106⟩,
  ⟨229, 122, 7, 608300834349915774677205455223220881204614774421714349111689238020891⟩]

def l31_11 : List (Nat × Nat) := []

theorem a31_11 : (g31_11).all (G33.approved 31 11 11) = true := by decide +kernel

theorem s31_11_0 : G33.spanB (G33.checked g31_11 l31_11) 0 128 = true := by decide +kernel

theorem s31_11_128 : G33.spanB (G33.checked g31_11 l31_11) 128 128 = true := by decide +kernel

theorem s31_11_256 : G33.spanB (G33.checked g31_11 l31_11) 256 128 = true := by decide +kernel

theorem s31_11_384 : G33.spanB (G33.checked g31_11 l31_11) 384 128 = true := by decide +kernel

theorem s31_11_512 : G33.spanB (G33.checked g31_11 l31_11) 512 128 = true := by decide +kernel

theorem s31_11_640 : G33.spanB (G33.checked g31_11 l31_11) 640 128 = true := by decide +kernel

theorem s31_11_768 : G33.spanB (G33.checked g31_11 l31_11) 768 128 = true := by decide +kernel

theorem s31_11_896 : G33.spanB (G33.checked g31_11 l31_11) 896 128 = true := by decide +kernel

theorem s31_11_1024 : G33.spanB (G33.checked g31_11 l31_11) 1024 128 = true := by decide +kernel

theorem s31_11_1152 : G33.spanB (G33.checked g31_11 l31_11) 1152 128 = true := by decide +kernel

theorem s31_11_1280 : G33.spanB (G33.checked g31_11 l31_11) 1280 128 = true := by decide +kernel

theorem s31_11_1408 : G33.spanB (G33.checked g31_11 l31_11) 1408 128 = true := by decide +kernel

theorem s31_11_1536 : G33.spanB (G33.checked g31_11 l31_11) 1536 128 = true := by decide +kernel

theorem e31_11 : ∀ j, j < 1664 → G33.checked g31_11 l31_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_11_1408 (by omega) (by omega)
  exact G33.readSpan s31_11_1536 (by omega) (by omega)

theorem shut31_11 : G33.Shut 11 (31, 11) :=
  G33.finish (G33.packCert g31_11 a31_11 e31_11) (by
    intro t ht
    simp [l31_11] at ht)

def g31_12 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 24784922938697845911251543170⟩,
  ⟨109, 33, 8, 250539849349475083259616227119616⟩,
  ⟨109, 76, 8, 144536968535114454138942629995073⟩,
  ⟨157, 28, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨157, 129, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨181, 19, 8, 2601254186956860402887215017921013918381479510986104904⟩,
  ⟨181, 162, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨193, 81, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
  ⟨193, 112, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨229, 107, 7, 784847465780376525846248837767138783034651273832676735348883271258504⟩,
  ⟨229, 122, 7, 543911933401808219047349739994854862218056653614315351290186757081415⟩]

def l31_12 : List (Nat × Nat) := []

theorem a31_12 : (g31_12).all (G33.approved 31 12 11) = true := by decide +kernel

theorem s31_12_0 : G33.spanB (G33.checked g31_12 l31_12) 0 128 = true := by decide +kernel

theorem s31_12_128 : G33.spanB (G33.checked g31_12 l31_12) 128 128 = true := by decide +kernel

theorem s31_12_256 : G33.spanB (G33.checked g31_12 l31_12) 256 128 = true := by decide +kernel

theorem s31_12_384 : G33.spanB (G33.checked g31_12 l31_12) 384 128 = true := by decide +kernel

theorem s31_12_512 : G33.spanB (G33.checked g31_12 l31_12) 512 128 = true := by decide +kernel

theorem s31_12_640 : G33.spanB (G33.checked g31_12 l31_12) 640 128 = true := by decide +kernel

theorem s31_12_768 : G33.spanB (G33.checked g31_12 l31_12) 768 128 = true := by decide +kernel

theorem s31_12_896 : G33.spanB (G33.checked g31_12 l31_12) 896 128 = true := by decide +kernel

theorem s31_12_1024 : G33.spanB (G33.checked g31_12 l31_12) 1024 128 = true := by decide +kernel

theorem s31_12_1152 : G33.spanB (G33.checked g31_12 l31_12) 1152 128 = true := by decide +kernel

theorem s31_12_1280 : G33.spanB (G33.checked g31_12 l31_12) 1280 128 = true := by decide +kernel

theorem s31_12_1408 : G33.spanB (G33.checked g31_12 l31_12) 1408 128 = true := by decide +kernel

theorem s31_12_1536 : G33.spanB (G33.checked g31_12 l31_12) 1536 128 = true := by decide +kernel

theorem e31_12 : ∀ j, j < 1664 → G33.checked g31_12 l31_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_12_1408 (by omega) (by omega)
  exact G33.readSpan s31_12_1536 (by omega) (by omega)

theorem shut31_12 : G33.Shut 11 (31, 12) :=
  G33.finish (G33.packCert g31_12 a31_12 e31_12) (by
    intro t ht
    simp [l31_12] at ht)

def g31_13 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 91803207086048836858889118804⟩,
  ⟨109, 33, 8, 83051777655338168035330327123236⟩,
  ⟨109, 76, 8, 11558696226195661618262321561913⟩,
  ⟨157, 28, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨157, 129, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨181, 19, 8, 1700130745766782979827465693898665460963234609719689474⟩,
  ⟨181, 162, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨193, 81, 8, 7813238521456217994402900524608272584040907996893599505633⟩,
  ⟨193, 112, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨229, 107, 7, 284873931877276649769627708380546774384153809079865737666132967248388⟩]

def l31_13 : List (Nat × Nat) := []

theorem a31_13 : (g31_13).all (G33.approved 31 13 11) = true := by decide +kernel

theorem s31_13_0 : G33.spanB (G33.checked g31_13 l31_13) 0 128 = true := by decide +kernel

theorem s31_13_128 : G33.spanB (G33.checked g31_13 l31_13) 128 128 = true := by decide +kernel

theorem s31_13_256 : G33.spanB (G33.checked g31_13 l31_13) 256 128 = true := by decide +kernel

theorem s31_13_384 : G33.spanB (G33.checked g31_13 l31_13) 384 128 = true := by decide +kernel

theorem s31_13_512 : G33.spanB (G33.checked g31_13 l31_13) 512 128 = true := by decide +kernel

theorem s31_13_640 : G33.spanB (G33.checked g31_13 l31_13) 640 128 = true := by decide +kernel

theorem s31_13_768 : G33.spanB (G33.checked g31_13 l31_13) 768 128 = true := by decide +kernel

theorem s31_13_896 : G33.spanB (G33.checked g31_13 l31_13) 896 128 = true := by decide +kernel

theorem s31_13_1024 : G33.spanB (G33.checked g31_13 l31_13) 1024 128 = true := by decide +kernel

theorem s31_13_1152 : G33.spanB (G33.checked g31_13 l31_13) 1152 128 = true := by decide +kernel

theorem s31_13_1280 : G33.spanB (G33.checked g31_13 l31_13) 1280 128 = true := by decide +kernel

theorem s31_13_1408 : G33.spanB (G33.checked g31_13 l31_13) 1408 128 = true := by decide +kernel

theorem s31_13_1536 : G33.spanB (G33.checked g31_13 l31_13) 1536 128 = true := by decide +kernel

theorem e31_13 : ∀ j, j < 1664 → G33.checked g31_13 l31_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_13_1408 (by omega) (by omega)
  exact G33.readSpan s31_13_1536 (by omega) (by omega)

theorem shut31_13 : G33.Shut 11 (31, 13) :=
  G33.finish (G33.packCert g31_13 a31_13 e31_13) (by
    intro t ht
    simp [l31_13] at ht)

def g31_14 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 20440678486120149003908060548⟩,
  ⟨109, 33, 8, 289392024436859661586592447023136⟩,
  ⟨109, 76, 8, 53727217064463888612655575110916⟩,
  ⟨157, 28, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨157, 129, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨181, 19, 8, 1158795421068769613125223146287120717725217186778338480⟩,
  ⟨181, 162, 8, 1015763598323292723856672349682899186243488488468460302⟩,
  ⟨193, 81, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨193, 112, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨229, 107, 7, 457842728312238039966228726743284153506576537105707636056295519974926⟩]

def l31_14 : List (Nat × Nat) := []

theorem a31_14 : (g31_14).all (G33.approved 31 14 11) = true := by decide +kernel

theorem s31_14_0 : G33.spanB (G33.checked g31_14 l31_14) 0 128 = true := by decide +kernel

theorem s31_14_128 : G33.spanB (G33.checked g31_14 l31_14) 128 128 = true := by decide +kernel

theorem s31_14_256 : G33.spanB (G33.checked g31_14 l31_14) 256 128 = true := by decide +kernel

theorem s31_14_384 : G33.spanB (G33.checked g31_14 l31_14) 384 128 = true := by decide +kernel

theorem s31_14_512 : G33.spanB (G33.checked g31_14 l31_14) 512 128 = true := by decide +kernel

theorem s31_14_640 : G33.spanB (G33.checked g31_14 l31_14) 640 128 = true := by decide +kernel

theorem s31_14_768 : G33.spanB (G33.checked g31_14 l31_14) 768 128 = true := by decide +kernel

theorem s31_14_896 : G33.spanB (G33.checked g31_14 l31_14) 896 128 = true := by decide +kernel

theorem s31_14_1024 : G33.spanB (G33.checked g31_14 l31_14) 1024 128 = true := by decide +kernel

theorem s31_14_1152 : G33.spanB (G33.checked g31_14 l31_14) 1152 128 = true := by decide +kernel

theorem s31_14_1280 : G33.spanB (G33.checked g31_14 l31_14) 1280 128 = true := by decide +kernel

theorem s31_14_1408 : G33.spanB (G33.checked g31_14 l31_14) 1408 128 = true := by decide +kernel

theorem s31_14_1536 : G33.spanB (G33.checked g31_14 l31_14) 1536 128 = true := by decide +kernel

theorem e31_14 : ∀ j, j < 1664 → G33.checked g31_14 l31_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_14_1408 (by omega) (by omega)
  exact G33.readSpan s31_14_1536 (by omega) (by omega)

theorem shut31_14 : G33.Shut 11 (31, 14) :=
  G33.finish (G33.packCert g31_14 a31_14 e31_14) (by
    intro t ht
    simp [l31_14] at ht)

def g31_15 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 79385334689752081963403720601⟩,
  ⟨109, 33, 8, 182543594197622043440820194031671⟩,
  ⟨109, 76, 8, 324803369488570788625938003758084⟩,
  ⟨157, 28, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨157, 129, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨181, 19, 8, 3188564218646326806433703805402972849023969512523777⟩,
  ⟨181, 162, 8, 769533410094924320745765851738650681084404411251163136⟩,
  ⟨193, 81, 8, 3336046388590345915398137971758386185881250336862378734609⟩,
  ⟨193, 112, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨229, 107, 7, 173660953035342932718486548401956038110854655842880964765494331097252⟩]

def l31_15 : List (Nat × Nat) := []

theorem a31_15 : (g31_15).all (G33.approved 31 15 11) = true := by decide +kernel

theorem s31_15_0 : G33.spanB (G33.checked g31_15 l31_15) 0 128 = true := by decide +kernel

theorem s31_15_128 : G33.spanB (G33.checked g31_15 l31_15) 128 128 = true := by decide +kernel

theorem s31_15_256 : G33.spanB (G33.checked g31_15 l31_15) 256 128 = true := by decide +kernel

theorem s31_15_384 : G33.spanB (G33.checked g31_15 l31_15) 384 128 = true := by decide +kernel

theorem s31_15_512 : G33.spanB (G33.checked g31_15 l31_15) 512 128 = true := by decide +kernel

theorem s31_15_640 : G33.spanB (G33.checked g31_15 l31_15) 640 128 = true := by decide +kernel

theorem s31_15_768 : G33.spanB (G33.checked g31_15 l31_15) 768 128 = true := by decide +kernel

theorem s31_15_896 : G33.spanB (G33.checked g31_15 l31_15) 896 128 = true := by decide +kernel

theorem s31_15_1024 : G33.spanB (G33.checked g31_15 l31_15) 1024 128 = true := by decide +kernel

theorem s31_15_1152 : G33.spanB (G33.checked g31_15 l31_15) 1152 128 = true := by decide +kernel

theorem s31_15_1280 : G33.spanB (G33.checked g31_15 l31_15) 1280 128 = true := by decide +kernel

theorem s31_15_1408 : G33.spanB (G33.checked g31_15 l31_15) 1408 128 = true := by decide +kernel

theorem s31_15_1536 : G33.spanB (G33.checked g31_15 l31_15) 1536 128 = true := by decide +kernel

theorem e31_15 : ∀ j, j < 1664 → G33.checked g31_15 l31_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_15_1408 (by omega) (by omega)
  exact G33.readSpan s31_15_1536 (by omega) (by omega)

theorem shut31_15 : G33.Shut 11 (31, 15) :=
  G33.finish (G33.packCert g31_15 a31_15 e31_15) (by
    intro t ht
    simp [l31_15] at ht)

end QEG
