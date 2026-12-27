import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 17+9i, 17+10i, 17+11i, 17+12i, 17+13i, 17+14i, 17+15i, 17+16i, 17+17i, 18+0i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g17_9 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 921013671251281606⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 45058142330897661074510271752⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 451284697686327999375553054408742⟩,
  ⟨109, 76, 8, 71052305476728445900742673697280⟩,
  ⟨157, 28, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨157, 129, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨181, 19, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨181, 162, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨193, 81, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨193, 112, 8, 3630875021863926529079486768605214669053063742394415876171⟩,
  ⟨229, 107, 7, 652561142664258942525936397870573070269125505822641369826371712368851⟩,
  ⟨229, 122, 7, 121320190730632736800787421753180535741063649820924858348136094499073⟩]

def l17_9 : List (Nat × Nat) := []

theorem a17_9 : (g17_9).all (G33.approved 17 9 11) = true := by decide +kernel

theorem s17_9_0 : G33.spanB (G33.checked g17_9 l17_9) 0 128 = true := by decide +kernel

theorem s17_9_128 : G33.spanB (G33.checked g17_9 l17_9) 128 128 = true := by decide +kernel

theorem s17_9_256 : G33.spanB (G33.checked g17_9 l17_9) 256 128 = true := by decide +kernel

theorem s17_9_384 : G33.spanB (G33.checked g17_9 l17_9) 384 128 = true := by decide +kernel

theorem s17_9_512 : G33.spanB (G33.checked g17_9 l17_9) 512 128 = true := by decide +kernel

theorem s17_9_640 : G33.spanB (G33.checked g17_9 l17_9) 640 128 = true := by decide +kernel

theorem s17_9_768 : G33.spanB (G33.checked g17_9 l17_9) 768 128 = true := by decide +kernel

theorem s17_9_896 : G33.spanB (G33.checked g17_9 l17_9) 896 128 = true := by decide +kernel

theorem s17_9_1024 : G33.spanB (G33.checked g17_9 l17_9) 1024 128 = true := by decide +kernel

theorem s17_9_1152 : G33.spanB (G33.checked g17_9 l17_9) 1152 128 = true := by decide +kernel

theorem s17_9_1280 : G33.spanB (G33.checked g17_9 l17_9) 1280 128 = true := by decide +kernel

theorem s17_9_1408 : G33.spanB (G33.checked g17_9 l17_9) 1408 128 = true := by decide +kernel

theorem s17_9_1536 : G33.spanB (G33.checked g17_9 l17_9) 1536 128 = true := by decide +kernel

theorem e17_9 : ∀ j, j < 1664 → G33.checked g17_9 l17_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_9_1408 (by omega) (by omega)
  exact G33.readSpan s17_9_1536 (by omega) (by omega)

theorem shut17_9 : G33.Shut 11 (17, 9) :=
  G33.finish (G33.packCert g17_9 a17_9 e17_9) (by
    intro t ht
    simp [l17_9] at ht)

def g17_10 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 1935033886583836892⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 4983071160895038410896⟩,
  ⟨97, 22, 9, 14856575004485752871897586482⟩,
  ⟨97, 75, 9, 87197789986168170004896559796⟩,
  ⟨109, 33, 8, 96351141808699941631406766622232⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨157, 129, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨181, 19, 8, 1608079451710666112026880558041226705692837672785218311⟩,
  ⟨181, 162, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨193, 81, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨193, 112, 8, 5824336104806011077167694830659638461667687970996304765442⟩,
  ⟨229, 107, 7, 334483356968929448339400377459253290152801055253814016642127601033540⟩,
  ⟨229, 122, 7, 460755409478612523862005381462972738795355775919777998678228289847300⟩]

def l17_10 : List (Nat × Nat) := []

theorem a17_10 : (g17_10).all (G33.approved 17 10 11) = true := by decide +kernel

theorem s17_10_0 : G33.spanB (G33.checked g17_10 l17_10) 0 128 = true := by decide +kernel

theorem s17_10_128 : G33.spanB (G33.checked g17_10 l17_10) 128 128 = true := by decide +kernel

theorem s17_10_256 : G33.spanB (G33.checked g17_10 l17_10) 256 128 = true := by decide +kernel

theorem s17_10_384 : G33.spanB (G33.checked g17_10 l17_10) 384 128 = true := by decide +kernel

theorem s17_10_512 : G33.spanB (G33.checked g17_10 l17_10) 512 128 = true := by decide +kernel

theorem s17_10_640 : G33.spanB (G33.checked g17_10 l17_10) 640 128 = true := by decide +kernel

theorem s17_10_768 : G33.spanB (G33.checked g17_10 l17_10) 768 128 = true := by decide +kernel

theorem s17_10_896 : G33.spanB (G33.checked g17_10 l17_10) 896 128 = true := by decide +kernel

theorem s17_10_1024 : G33.spanB (G33.checked g17_10 l17_10) 1024 128 = true := by decide +kernel

theorem s17_10_1152 : G33.spanB (G33.checked g17_10 l17_10) 1152 128 = true := by decide +kernel

theorem s17_10_1280 : G33.spanB (G33.checked g17_10 l17_10) 1280 128 = true := by decide +kernel

theorem s17_10_1408 : G33.spanB (G33.checked g17_10 l17_10) 1408 128 = true := by decide +kernel

theorem s17_10_1536 : G33.spanB (G33.checked g17_10 l17_10) 1536 128 = true := by decide +kernel

theorem e17_10 : ∀ j, j < 1664 → G33.checked g17_10 l17_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_10_1408 (by omega) (by omega)
  exact G33.readSpan s17_10_1536 (by omega) (by omega)

theorem shut17_10 : G33.Shut 11 (17, 10) :=
  G33.finish (G33.packCert g17_10 a17_10 e17_10) (by
    intro t ht
    simp [l17_10] at ht)

def g17_11 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 609089407597419709724⟩,
  ⟨97, 22, 9, 139041359011524716689617854580⟩,
  ⟨97, 75, 9, 119229484815911279796104505620⟩,
  ⟨109, 33, 8, 355160432422227890847272169507146⟩,
  ⟨109, 76, 8, 182543594197622043440820194031671⟩,
  ⟨157, 28, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨157, 129, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨181, 19, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨181, 162, 8, 342310225503285388941857261554363593192032877315226376⟩,
  ⟨193, 81, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨193, 112, 8, 9918517766707490373537322002890497546825268702267565959188⟩,
  ⟨229, 107, 7, 433123859579500488221513634282950758533822737580860426168661327242560⟩,
  ⟨229, 122, 7, 89428563998374195429185030529978068816601830263243925302772766953799⟩,
  ⟨241, 64, 7, 13791984574655131692098462557191744220201750307443138801007233060771536⟩,
  ⟨241, 177, 7, 163142671055027967605316213574984931594789536974199118244105640835311969⟩,
  ⟨277, 60, 7, 19064012091561423613987773712738028397840824128255697140394343438254075022852363448⟩]

def l17_11 : List (Nat × Nat) := []

theorem a17_11 : (g17_11).all (G33.approved 17 11 11) = true := by decide +kernel

theorem s17_11_0 : G33.spanB (G33.checked g17_11 l17_11) 0 128 = true := by decide +kernel

theorem s17_11_128 : G33.spanB (G33.checked g17_11 l17_11) 128 128 = true := by decide +kernel

theorem s17_11_256 : G33.spanB (G33.checked g17_11 l17_11) 256 128 = true := by decide +kernel

theorem s17_11_384 : G33.spanB (G33.checked g17_11 l17_11) 384 128 = true := by decide +kernel

theorem s17_11_512 : G33.spanB (G33.checked g17_11 l17_11) 512 128 = true := by decide +kernel

theorem s17_11_640 : G33.spanB (G33.checked g17_11 l17_11) 640 128 = true := by decide +kernel

theorem s17_11_768 : G33.spanB (G33.checked g17_11 l17_11) 768 128 = true := by decide +kernel

theorem s17_11_896 : G33.spanB (G33.checked g17_11 l17_11) 896 128 = true := by decide +kernel

theorem s17_11_1024 : G33.spanB (G33.checked g17_11 l17_11) 1024 128 = true := by decide +kernel

theorem s17_11_1152 : G33.spanB (G33.checked g17_11 l17_11) 1152 128 = true := by decide +kernel

theorem s17_11_1280 : G33.spanB (G33.checked g17_11 l17_11) 1280 128 = true := by decide +kernel

theorem s17_11_1408 : G33.spanB (G33.checked g17_11 l17_11) 1408 128 = true := by decide +kernel

theorem s17_11_1536 : G33.spanB (G33.checked g17_11 l17_11) 1536 128 = true := by decide +kernel

theorem e17_11 : ∀ j, j < 1664 → G33.checked g17_11 l17_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_11_1408 (by omega) (by omega)
  exact G33.readSpan s17_11_1536 (by omega) (by omega)

theorem shut17_11 : G33.Shut 11 (17, 11) :=
  G33.finish (G33.packCert g17_11 a17_11 e17_11) (by
    intro t ht
    simp [l17_11] at ht)

def g17_12 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 38299706551699844⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 2808880319038849756872⟩,
  ⟨97, 22, 9, 39840244833388869272299676160⟩,
  ⟨97, 75, 9, 105393097838348297599987620200⟩,
  ⟨109, 33, 8, 36603541804409774878313322961547⟩,
  ⟨109, 76, 8, 289392024436859661586592447023136⟩,
  ⟨157, 28, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨157, 129, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨181, 19, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨181, 162, 8, 1647031066376601586481561332022558236661581743269943909⟩,
  ⟨193, 81, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨193, 112, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨229, 107, 7, 125163967230514343237895171543536456602978624719344083644952358297660⟩]

def l17_12 : List (Nat × Nat) := []

theorem a17_12 : (g17_12).all (G33.approved 17 12 11) = true := by decide +kernel

theorem s17_12_0 : G33.spanB (G33.checked g17_12 l17_12) 0 128 = true := by decide +kernel

theorem s17_12_128 : G33.spanB (G33.checked g17_12 l17_12) 128 128 = true := by decide +kernel

theorem s17_12_256 : G33.spanB (G33.checked g17_12 l17_12) 256 128 = true := by decide +kernel

theorem s17_12_384 : G33.spanB (G33.checked g17_12 l17_12) 384 128 = true := by decide +kernel

theorem s17_12_512 : G33.spanB (G33.checked g17_12 l17_12) 512 128 = true := by decide +kernel

theorem s17_12_640 : G33.spanB (G33.checked g17_12 l17_12) 640 128 = true := by decide +kernel

theorem s17_12_768 : G33.spanB (G33.checked g17_12 l17_12) 768 128 = true := by decide +kernel

theorem s17_12_896 : G33.spanB (G33.checked g17_12 l17_12) 896 128 = true := by decide +kernel

theorem s17_12_1024 : G33.spanB (G33.checked g17_12 l17_12) 1024 128 = true := by decide +kernel

theorem s17_12_1152 : G33.spanB (G33.checked g17_12 l17_12) 1152 128 = true := by decide +kernel

theorem s17_12_1280 : G33.spanB (G33.checked g17_12 l17_12) 1280 128 = true := by decide +kernel

theorem s17_12_1408 : G33.spanB (G33.checked g17_12 l17_12) 1408 128 = true := by decide +kernel

theorem s17_12_1536 : G33.spanB (G33.checked g17_12 l17_12) 1536 128 = true := by decide +kernel

theorem e17_12 : ∀ j, j < 1664 → G33.checked g17_12 l17_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_12_1408 (by omega) (by omega)
  exact G33.readSpan s17_12_1536 (by omega) (by omega)

theorem shut17_12 : G33.Shut 11 (17, 12) :=
  G33.finish (G33.packCert g17_12 a17_12 e17_12) (by
    intro t ht
    simp [l17_12] at ht)

def g17_13 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 1921965336199653982274⟩,
  ⟨97, 22, 9, 141787807687589006809764135553⟩,
  ⟨97, 75, 9, 25099004005659299691764211713⟩,
  ⟨109, 33, 8, 16610839447268358468131596624674⟩,
  ⟨109, 76, 8, 83051777655338168035330327123236⟩,
  ⟨157, 28, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨157, 129, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨181, 19, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨181, 162, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨193, 81, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨193, 112, 8, 858209619129711789234523272956767833506519932886344543717⟩,
  ⟨229, 107, 7, 31284744271897134952788693012340739601571025189942641288443600355403⟩,
  ⟨229, 122, 7, 704901879667620483836445783156512780212628837697533957370548983146775⟩,
  ⟨241, 64, 7, 915398098260495722809476379665078807245807000887311888118013673032715345⟩]

def l17_13 : List (Nat × Nat) := []

theorem a17_13 : (g17_13).all (G33.approved 17 13 11) = true := by decide +kernel

theorem s17_13_0 : G33.spanB (G33.checked g17_13 l17_13) 0 128 = true := by decide +kernel

theorem s17_13_128 : G33.spanB (G33.checked g17_13 l17_13) 128 128 = true := by decide +kernel

theorem s17_13_256 : G33.spanB (G33.checked g17_13 l17_13) 256 128 = true := by decide +kernel

theorem s17_13_384 : G33.spanB (G33.checked g17_13 l17_13) 384 128 = true := by decide +kernel

theorem s17_13_512 : G33.spanB (G33.checked g17_13 l17_13) 512 128 = true := by decide +kernel

theorem s17_13_640 : G33.spanB (G33.checked g17_13 l17_13) 640 128 = true := by decide +kernel

theorem s17_13_768 : G33.spanB (G33.checked g17_13 l17_13) 768 128 = true := by decide +kernel

theorem s17_13_896 : G33.spanB (G33.checked g17_13 l17_13) 896 128 = true := by decide +kernel

theorem s17_13_1024 : G33.spanB (G33.checked g17_13 l17_13) 1024 128 = true := by decide +kernel

theorem s17_13_1152 : G33.spanB (G33.checked g17_13 l17_13) 1152 128 = true := by decide +kernel

theorem s17_13_1280 : G33.spanB (G33.checked g17_13 l17_13) 1280 128 = true := by decide +kernel

theorem s17_13_1408 : G33.spanB (G33.checked g17_13 l17_13) 1408 128 = true := by decide +kernel

theorem s17_13_1536 : G33.spanB (G33.checked g17_13 l17_13) 1536 128 = true := by decide +kernel

theorem e17_13 : ∀ j, j < 1664 → G33.checked g17_13 l17_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_13_1408 (by omega) (by omega)
  exact G33.readSpan s17_13_1536 (by omega) (by omega)

theorem shut17_13 : G33.Shut 11 (17, 13) :=
  G33.finish (G33.packCert g17_13 a17_13 e17_13) (by
    intro t ht
    simp [l17_13] at ht)

def g17_14 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 27859888209735410785096304649⟩,
  ⟨97, 75, 9, 79886915695334382210901610755⟩,
  ⟨109, 33, 8, 30518026716214544694303372058561⟩,
  ⟨109, 76, 8, 250539849349475083259616227119616⟩,
  ⟨157, 28, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨157, 129, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨181, 19, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨181, 162, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨193, 81, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨193, 112, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
  ⟨229, 107, 7, 1900786009329024676837785161249083544471451960201213553150319926629⟩,
  ⟨229, 122, 7, 577322986899561593823012123883422733627530419738699421594586660276635⟩,
  ⟨241, 64, 7, 125202236179953641452157807497114803652165182723504295819798239810196264⟩,
  ⟨241, 177, 7, 745406053718900337444884468357673424840305946686111007766239405209128467⟩,
  ⟨277, 60, 7, 45564925516069993826280750588382757000462967780676985213727641578485419667555616327⟩,
  ⟨277, 217, 7, 27152787209470231671683845714789829906265748523347497585227937663634244295994702865⟩]

def l17_14 : List (Nat × Nat) := []

theorem a17_14 : (g17_14).all (G33.approved 17 14 11) = true := by decide +kernel

theorem s17_14_0 : G33.spanB (G33.checked g17_14 l17_14) 0 128 = true := by decide +kernel

theorem s17_14_128 : G33.spanB (G33.checked g17_14 l17_14) 128 128 = true := by decide +kernel

theorem s17_14_256 : G33.spanB (G33.checked g17_14 l17_14) 256 128 = true := by decide +kernel

theorem s17_14_384 : G33.spanB (G33.checked g17_14 l17_14) 384 128 = true := by decide +kernel

theorem s17_14_512 : G33.spanB (G33.checked g17_14 l17_14) 512 128 = true := by decide +kernel

theorem s17_14_640 : G33.spanB (G33.checked g17_14 l17_14) 640 128 = true := by decide +kernel

theorem s17_14_768 : G33.spanB (G33.checked g17_14 l17_14) 768 128 = true := by decide +kernel

theorem s17_14_896 : G33.spanB (G33.checked g17_14 l17_14) 896 128 = true := by decide +kernel

theorem s17_14_1024 : G33.spanB (G33.checked g17_14 l17_14) 1024 128 = true := by decide +kernel

theorem s17_14_1152 : G33.spanB (G33.checked g17_14 l17_14) 1152 128 = true := by decide +kernel

theorem s17_14_1280 : G33.spanB (G33.checked g17_14 l17_14) 1280 128 = true := by decide +kernel

theorem s17_14_1408 : G33.spanB (G33.checked g17_14 l17_14) 1408 128 = true := by decide +kernel

theorem s17_14_1536 : G33.spanB (G33.checked g17_14 l17_14) 1536 128 = true := by decide +kernel

theorem e17_14 : ∀ j, j < 1664 → G33.checked g17_14 l17_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_14_1408 (by omega) (by omega)
  exact G33.readSpan s17_14_1536 (by omega) (by omega)

theorem shut17_14 : G33.Shut 11 (17, 14) :=
  G33.finish (G33.packCert g17_14 a17_14 e17_14) (by
    intro t ht
    simp [l17_14] at ht)

def g17_15 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 1195726597358092429⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 23095471614564292570321533980⟩,
  ⟨97, 75, 9, 32211455536192159187886633⟩,
  ⟨109, 33, 8, 373959421163346260502149380177999⟩,
  ⟨109, 76, 8, 103005873014161969412406165913864⟩,
  ⟨157, 28, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨157, 129, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨181, 19, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨181, 162, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨193, 81, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨193, 112, 8, 934783089796685111699066986098068663117160417669419140168⟩,
  ⟨229, 107, 7, 216963140889538742595362319382874328292536830729922900116202108195360⟩,
  ⟨229, 122, 7, 664165448846947337718026343516279272451482112021113025245018474750641⟩]

def l17_15 : List (Nat × Nat) := []

theorem a17_15 : (g17_15).all (G33.approved 17 15 11) = true := by decide +kernel

theorem s17_15_0 : G33.spanB (G33.checked g17_15 l17_15) 0 128 = true := by decide +kernel

theorem s17_15_128 : G33.spanB (G33.checked g17_15 l17_15) 128 128 = true := by decide +kernel

theorem s17_15_256 : G33.spanB (G33.checked g17_15 l17_15) 256 128 = true := by decide +kernel

theorem s17_15_384 : G33.spanB (G33.checked g17_15 l17_15) 384 128 = true := by decide +kernel

theorem s17_15_512 : G33.spanB (G33.checked g17_15 l17_15) 512 128 = true := by decide +kernel

theorem s17_15_640 : G33.spanB (G33.checked g17_15 l17_15) 640 128 = true := by decide +kernel

theorem s17_15_768 : G33.spanB (G33.checked g17_15 l17_15) 768 128 = true := by decide +kernel

theorem s17_15_896 : G33.spanB (G33.checked g17_15 l17_15) 896 128 = true := by decide +kernel

theorem s17_15_1024 : G33.spanB (G33.checked g17_15 l17_15) 1024 128 = true := by decide +kernel

theorem s17_15_1152 : G33.spanB (G33.checked g17_15 l17_15) 1152 128 = true := by decide +kernel

theorem s17_15_1280 : G33.spanB (G33.checked g17_15 l17_15) 1280 128 = true := by decide +kernel

theorem s17_15_1408 : G33.spanB (G33.checked g17_15 l17_15) 1408 128 = true := by decide +kernel

theorem s17_15_1536 : G33.spanB (G33.checked g17_15 l17_15) 1536 128 = true := by decide +kernel

theorem e17_15 : ∀ j, j < 1664 → G33.checked g17_15 l17_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_15_1408 (by omega) (by omega)
  exact G33.readSpan s17_15_1536 (by omega) (by omega)

theorem shut17_15 : G33.Shut 11 (17, 15) :=
  G33.finish (G33.packCert g17_15 a17_15 e17_15) (by
    intro t ht
    simp [l17_15] at ht)

def g17_16 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 594483983952249920⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 93477966942722785361774511201⟩,
  ⟨97, 75, 9, 27971407857486238550571828394⟩,
  ⟨109, 33, 8, 529894126590076699003748065411351⟩,
  ⟨109, 76, 8, 292595148110175388870228618290193⟩,
  ⟨157, 28, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨157, 129, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨181, 19, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨181, 162, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨193, 81, 8, 7998167007859370687102229280316804432344239692303847948420⟩,
  ⟨193, 112, 8, 10715739478188679752343020229997419001481653413224565851145⟩,
  ⟨229, 107, 7, 168927634908834341071323425342505266262094254577017918235436613635078⟩,
  ⟨229, 122, 7, 215689450809487007173148761984842101849970898017887396892627304528418⟩]

def l17_16 : List (Nat × Nat) := []

theorem a17_16 : (g17_16).all (G33.approved 17 16 11) = true := by decide +kernel

theorem s17_16_0 : G33.spanB (G33.checked g17_16 l17_16) 0 128 = true := by decide +kernel

theorem s17_16_128 : G33.spanB (G33.checked g17_16 l17_16) 128 128 = true := by decide +kernel

theorem s17_16_256 : G33.spanB (G33.checked g17_16 l17_16) 256 128 = true := by decide +kernel

theorem s17_16_384 : G33.spanB (G33.checked g17_16 l17_16) 384 128 = true := by decide +kernel

theorem s17_16_512 : G33.spanB (G33.checked g17_16 l17_16) 512 128 = true := by decide +kernel

theorem s17_16_640 : G33.spanB (G33.checked g17_16 l17_16) 640 128 = true := by decide +kernel

theorem s17_16_768 : G33.spanB (G33.checked g17_16 l17_16) 768 128 = true := by decide +kernel

theorem s17_16_896 : G33.spanB (G33.checked g17_16 l17_16) 896 128 = true := by decide +kernel

theorem s17_16_1024 : G33.spanB (G33.checked g17_16 l17_16) 1024 128 = true := by decide +kernel

theorem s17_16_1152 : G33.spanB (G33.checked g17_16 l17_16) 1152 128 = true := by decide +kernel

theorem s17_16_1280 : G33.spanB (G33.checked g17_16 l17_16) 1280 128 = true := by decide +kernel

theorem s17_16_1408 : G33.spanB (G33.checked g17_16 l17_16) 1408 128 = true := by decide +kernel

theorem s17_16_1536 : G33.spanB (G33.checked g17_16 l17_16) 1536 128 = true := by decide +kernel

theorem e17_16 : ∀ j, j < 1664 → G33.checked g17_16 l17_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_16_1408 (by omega) (by omega)
  exact G33.readSpan s17_16_1536 (by omega) (by omega)

theorem shut17_16 : G33.Shut 11 (17, 16) :=
  G33.finish (G33.packCert g17_16 a17_16 e17_16) (by
    intro t ht
    simp [l17_16] at ht)

def g17_17 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 578049364083911042617880516756371⟩,
  ⟨109, 76, 8, 496981439532638650077817075168259⟩,
  ⟨157, 28, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨157, 129, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨181, 19, 8, 206715285457905217094445542095969743715462792555421929⟩,
  ⟨181, 162, 8, 269430912559847375175267000478038098439732366306982313⟩,
  ⟨193, 81, 8, 10201490400222569821740169574459876773477898033398795114257⟩,
  ⟨193, 112, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨229, 107, 7, 35807026099279107653658742723273617929945888987068604011846985319987⟩,
  ⟨229, 122, 7, 3373272978952940332743572702110424233175703124039106509870687322185⟩]

def l17_17 : List (Nat × Nat) := []

theorem a17_17 : (g17_17).all (G33.approved 17 17 11) = true := by decide +kernel

theorem s17_17_0 : G33.spanB (G33.checked g17_17 l17_17) 0 128 = true := by decide +kernel

theorem s17_17_128 : G33.spanB (G33.checked g17_17 l17_17) 128 128 = true := by decide +kernel

theorem s17_17_256 : G33.spanB (G33.checked g17_17 l17_17) 256 128 = true := by decide +kernel

theorem s17_17_384 : G33.spanB (G33.checked g17_17 l17_17) 384 128 = true := by decide +kernel

theorem s17_17_512 : G33.spanB (G33.checked g17_17 l17_17) 512 128 = true := by decide +kernel

theorem s17_17_640 : G33.spanB (G33.checked g17_17 l17_17) 640 128 = true := by decide +kernel

theorem s17_17_768 : G33.spanB (G33.checked g17_17 l17_17) 768 128 = true := by decide +kernel

theorem s17_17_896 : G33.spanB (G33.checked g17_17 l17_17) 896 128 = true := by decide +kernel

theorem s17_17_1024 : G33.spanB (G33.checked g17_17 l17_17) 1024 128 = true := by decide +kernel

theorem s17_17_1152 : G33.spanB (G33.checked g17_17 l17_17) 1152 128 = true := by decide +kernel

theorem s17_17_1280 : G33.spanB (G33.checked g17_17 l17_17) 1280 128 = true := by decide +kernel

theorem s17_17_1408 : G33.spanB (G33.checked g17_17 l17_17) 1408 128 = true := by decide +kernel

theorem s17_17_1536 : G33.spanB (G33.checked g17_17 l17_17) 1536 128 = true := by decide +kernel

theorem e17_17 : ∀ j, j < 1664 → G33.checked g17_17 l17_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_17_1408 (by omega) (by omega)
  exact G33.readSpan s17_17_1536 (by omega) (by omega)

theorem shut17_17 : G33.Shut 11 (17, 17) :=
  G33.finish (G33.packCert g17_17 a17_17 e17_17) (by
    intro t ht
    simp [l17_17] at ht)

def g18_0 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 1662539082713792282⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 50373750854901302928747594337⟩,
  ⟨109, 33, 8, 14619146703561740464892956135684⟩,
  ⟨109, 76, 8, 14619146703561740464892956135684⟩,
  ⟨157, 28, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨157, 129, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨181, 19, 8, 694799460551652340224913043496952186951817142030311480⟩,
  ⟨181, 162, 8, 694799460551652340224913043496952186951817142030311480⟩,
  ⟨193, 81, 8, 4128591626442738192085869227678310896527927667815927824844⟩,
  ⟨193, 112, 8, 4128591626442738192085869227678310896527927667815927824844⟩,
  ⟨229, 107, 7, 658909837936283398062305801922669233942138299987431411351379699586100⟩,
  ⟨229, 122, 7, 658909837936283398062305801922669233942138299987431411351379699586100⟩,
  ⟨241, 64, 7, 970614241142850010897435143954752117461338057145932563811825682720690018⟩,
  ⟨241, 177, 7, 970614241142850010897435143954752117461338057145932563811825682720690018⟩,
  ⟨277, 60, 7, 64502941370573794825565301012367435475761762553593463579644986384674865153638268932⟩]

def l18_0 : List (Nat × Nat) := []

theorem a18_0 : (g18_0).all (G33.approved 18 0 11) = true := by decide +kernel

theorem s18_0_0 : G33.spanB (G33.checked g18_0 l18_0) 0 128 = true := by decide +kernel

theorem s18_0_128 : G33.spanB (G33.checked g18_0 l18_0) 128 128 = true := by decide +kernel

theorem s18_0_256 : G33.spanB (G33.checked g18_0 l18_0) 256 128 = true := by decide +kernel

theorem s18_0_384 : G33.spanB (G33.checked g18_0 l18_0) 384 128 = true := by decide +kernel

theorem s18_0_512 : G33.spanB (G33.checked g18_0 l18_0) 512 128 = true := by decide +kernel

theorem s18_0_640 : G33.spanB (G33.checked g18_0 l18_0) 640 128 = true := by decide +kernel

theorem s18_0_768 : G33.spanB (G33.checked g18_0 l18_0) 768 128 = true := by decide +kernel

theorem s18_0_896 : G33.spanB (G33.checked g18_0 l18_0) 896 128 = true := by decide +kernel

theorem s18_0_1024 : G33.spanB (G33.checked g18_0 l18_0) 1024 128 = true := by decide +kernel

theorem s18_0_1152 : G33.spanB (G33.checked g18_0 l18_0) 1152 128 = true := by decide +kernel

theorem s18_0_1280 : G33.spanB (G33.checked g18_0 l18_0) 1280 128 = true := by decide +kernel

theorem s18_0_1408 : G33.spanB (G33.checked g18_0 l18_0) 1408 128 = true := by decide +kernel

theorem s18_0_1536 : G33.spanB (G33.checked g18_0 l18_0) 1536 128 = true := by decide +kernel

theorem e18_0 : ∀ j, j < 1664 → G33.checked g18_0 l18_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s18_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s18_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s18_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s18_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s18_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s18_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s18_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s18_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s18_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s18_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s18_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s18_0_1408 (by omega) (by omega)
  exact G33.readSpan s18_0_1536 (by omega) (by omega)

theorem shut18_0 : G33.Shut 11 (18, 0) :=
  G33.finish (G33.packCert g18_0 a18_0 e18_0) (by
    intro t ht
    simp [l18_0] at ht)

end QEG
