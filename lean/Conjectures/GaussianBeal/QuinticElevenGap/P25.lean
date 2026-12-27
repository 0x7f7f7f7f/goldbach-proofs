import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 21+21i, 22+0i, 22+1i, 22+2i, 22+3i, 22+4i, 22+5i, 22+6i, 22+7i, 22+8i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g21_21 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 261142373214653776867551298⟩,
  ⟨97, 75, 9, 105393097838348297599987620200⟩,
  ⟨109, 33, 8, 123499867617806487766967459545154⟩,
  ⟨109, 76, 8, 164993530962488505303767445948224⟩,
  ⟨157, 28, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨157, 129, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨181, 19, 8, 288109973656052596503399839765753092916960432958286476⟩,
  ⟨181, 162, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨193, 81, 8, 3019234997952893257560997378512209472269065289282716075016⟩,
  ⟨193, 112, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨229, 107, 7, 714781430150231772068106953767562170868924359283352793646909793518189⟩,
  ⟨229, 122, 7, 652561142664258942525936397870573070269125505822641369826371712368851⟩,
  ⟨241, 64, 7, 480512407815940822525632613516182167922349080866646941262258829391272960⟩,
  ⟨241, 177, 7, 1553565268972073268281804941017286569899584694792863959885070221793494832⟩]

def l21_21 : List (Nat × Nat) := []

theorem a21_21 : (g21_21).all (G33.approved 21 21 11) = true := by decide +kernel

theorem s21_21_0 : G33.spanB (G33.checked g21_21 l21_21) 0 128 = true := by decide +kernel

theorem s21_21_128 : G33.spanB (G33.checked g21_21 l21_21) 128 128 = true := by decide +kernel

theorem s21_21_256 : G33.spanB (G33.checked g21_21 l21_21) 256 128 = true := by decide +kernel

theorem s21_21_384 : G33.spanB (G33.checked g21_21 l21_21) 384 128 = true := by decide +kernel

theorem s21_21_512 : G33.spanB (G33.checked g21_21 l21_21) 512 128 = true := by decide +kernel

theorem s21_21_640 : G33.spanB (G33.checked g21_21 l21_21) 640 128 = true := by decide +kernel

theorem s21_21_768 : G33.spanB (G33.checked g21_21 l21_21) 768 128 = true := by decide +kernel

theorem s21_21_896 : G33.spanB (G33.checked g21_21 l21_21) 896 128 = true := by decide +kernel

theorem s21_21_1024 : G33.spanB (G33.checked g21_21 l21_21) 1024 128 = true := by decide +kernel

theorem s21_21_1152 : G33.spanB (G33.checked g21_21 l21_21) 1152 128 = true := by decide +kernel

theorem s21_21_1280 : G33.spanB (G33.checked g21_21 l21_21) 1280 128 = true := by decide +kernel

theorem s21_21_1408 : G33.spanB (G33.checked g21_21 l21_21) 1408 128 = true := by decide +kernel

theorem s21_21_1536 : G33.spanB (G33.checked g21_21 l21_21) 1536 128 = true := by decide +kernel

theorem e21_21 : ∀ j, j < 1664 → G33.checked g21_21 l21_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_21_1408 (by omega) (by omega)
  exact G33.readSpan s21_21_1536 (by omega) (by omega)

theorem shut21_21 : G33.Shut 11 (21, 21) :=
  G33.finish (G33.packCert g21_21 a21_21 e21_21) (by
    intro t ht
    simp [l21_21] at ht)

def g22_0 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 25099004005659299691764211713⟩,
  ⟨97, 75, 9, 25099004005659299691764211713⟩,
  ⟨109, 33, 8, 381367450436453319373476274618552⟩,
  ⟨109, 76, 8, 381367450436453319373476274618552⟩,
  ⟨157, 28, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨157, 129, 8, 47655349778928166326416861975526378351767733298⟩,
  ⟨181, 19, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨181, 162, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨193, 81, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨193, 112, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨229, 107, 7, 365701587617325629158231372284886802531871389952559434746914303684695⟩,
  ⟨229, 122, 7, 365701587617325629158231372284886802531871389952559434746914303684695⟩,
  ⟨241, 64, 7, 789390681658574896458919896453605872058125054064229687286628408615768728⟩]

def l22_0 : List (Nat × Nat) := []

theorem a22_0 : (g22_0).all (G33.approved 22 0 11) = true := by decide +kernel

theorem s22_0_0 : G33.spanB (G33.checked g22_0 l22_0) 0 128 = true := by decide +kernel

theorem s22_0_128 : G33.spanB (G33.checked g22_0 l22_0) 128 128 = true := by decide +kernel

theorem s22_0_256 : G33.spanB (G33.checked g22_0 l22_0) 256 128 = true := by decide +kernel

theorem s22_0_384 : G33.spanB (G33.checked g22_0 l22_0) 384 128 = true := by decide +kernel

theorem s22_0_512 : G33.spanB (G33.checked g22_0 l22_0) 512 128 = true := by decide +kernel

theorem s22_0_640 : G33.spanB (G33.checked g22_0 l22_0) 640 128 = true := by decide +kernel

theorem s22_0_768 : G33.spanB (G33.checked g22_0 l22_0) 768 128 = true := by decide +kernel

theorem s22_0_896 : G33.spanB (G33.checked g22_0 l22_0) 896 128 = true := by decide +kernel

theorem s22_0_1024 : G33.spanB (G33.checked g22_0 l22_0) 1024 128 = true := by decide +kernel

theorem s22_0_1152 : G33.spanB (G33.checked g22_0 l22_0) 1152 128 = true := by decide +kernel

theorem s22_0_1280 : G33.spanB (G33.checked g22_0 l22_0) 1280 128 = true := by decide +kernel

theorem s22_0_1408 : G33.spanB (G33.checked g22_0 l22_0) 1408 128 = true := by decide +kernel

theorem s22_0_1536 : G33.spanB (G33.checked g22_0 l22_0) 1536 128 = true := by decide +kernel

theorem e22_0 : ∀ j, j < 1664 → G33.checked g22_0 l22_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_0_1408 (by omega) (by omega)
  exact G33.readSpan s22_0_1536 (by omega) (by omega)

theorem shut22_0 : G33.Shut 11 (22, 0) :=
  G33.finish (G33.packCert g22_0 a22_0 e22_0) (by
    intro t ht
    simp [l22_0] at ht)

def g22_1 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 105393097838348297599987620200⟩,
  ⟨97, 75, 9, 79886915695334382210901610755⟩,
  ⟨109, 33, 8, 25569310481363634206547344628769⟩,
  ⟨109, 76, 8, 16642257227175271927845246105698⟩,
  ⟨157, 28, 8, 166632719817047675010651417659030275135517065608⟩,
  ⟨157, 129, 8, 17182768327405006128995408948668048504837833020⟩,
  ⟨181, 19, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨181, 162, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨193, 81, 8, 8704798003823829136476112882801320271732530804591205570816⟩,
  ⟨193, 112, 8, 1572496770836199929777184735059903921371170784895684929614⟩,
  ⟨229, 107, 7, 269917077579150097967630743199110687686335212344029570237657292671216⟩]

def l22_1 : List (Nat × Nat) := []

theorem a22_1 : (g22_1).all (G33.approved 22 1 11) = true := by decide +kernel

theorem s22_1_0 : G33.spanB (G33.checked g22_1 l22_1) 0 128 = true := by decide +kernel

theorem s22_1_128 : G33.spanB (G33.checked g22_1 l22_1) 128 128 = true := by decide +kernel

theorem s22_1_256 : G33.spanB (G33.checked g22_1 l22_1) 256 128 = true := by decide +kernel

theorem s22_1_384 : G33.spanB (G33.checked g22_1 l22_1) 384 128 = true := by decide +kernel

theorem s22_1_512 : G33.spanB (G33.checked g22_1 l22_1) 512 128 = true := by decide +kernel

theorem s22_1_640 : G33.spanB (G33.checked g22_1 l22_1) 640 128 = true := by decide +kernel

theorem s22_1_768 : G33.spanB (G33.checked g22_1 l22_1) 768 128 = true := by decide +kernel

theorem s22_1_896 : G33.spanB (G33.checked g22_1 l22_1) 896 128 = true := by decide +kernel

theorem s22_1_1024 : G33.spanB (G33.checked g22_1 l22_1) 1024 128 = true := by decide +kernel

theorem s22_1_1152 : G33.spanB (G33.checked g22_1 l22_1) 1152 128 = true := by decide +kernel

theorem s22_1_1280 : G33.spanB (G33.checked g22_1 l22_1) 1280 128 = true := by decide +kernel

theorem s22_1_1408 : G33.spanB (G33.checked g22_1 l22_1) 1408 128 = true := by decide +kernel

theorem s22_1_1536 : G33.spanB (G33.checked g22_1 l22_1) 1536 128 = true := by decide +kernel

theorem e22_1 : ∀ j, j < 1664 → G33.checked g22_1 l22_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_1_1408 (by omega) (by omega)
  exact G33.readSpan s22_1_1536 (by omega) (by omega)

theorem shut22_1 : G33.Shut 11 (22, 1) :=
  G33.finish (G33.packCert g22_1 a22_1 e22_1) (by
    intro t ht
    simp [l22_1] at ht)

def g22_2 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 8875507814470579791106⟩,
  ⟨97, 22, 9, 119229484815911279796104505620⟩,
  ⟨97, 75, 9, 32211455536192159187886633⟩,
  ⟨109, 33, 8, 20369549345152198503539020936458⟩,
  ⟨109, 76, 8, 609428635648191612111003468475776⟩,
  ⟨157, 28, 8, 24147184450962385260656806221453871456652106051⟩,
  ⟨157, 129, 8, 24367251526180673866158693201215587313670773064⟩,
  ⟨181, 19, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨181, 162, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨193, 81, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨193, 112, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨229, 107, 7, 278985503646529880821750344573190981785073712230586623067518209634346⟩]

def l22_2 : List (Nat × Nat) := []

theorem a22_2 : (g22_2).all (G33.approved 22 2 11) = true := by decide +kernel

theorem s22_2_0 : G33.spanB (G33.checked g22_2 l22_2) 0 128 = true := by decide +kernel

theorem s22_2_128 : G33.spanB (G33.checked g22_2 l22_2) 128 128 = true := by decide +kernel

theorem s22_2_256 : G33.spanB (G33.checked g22_2 l22_2) 256 128 = true := by decide +kernel

theorem s22_2_384 : G33.spanB (G33.checked g22_2 l22_2) 384 128 = true := by decide +kernel

theorem s22_2_512 : G33.spanB (G33.checked g22_2 l22_2) 512 128 = true := by decide +kernel

theorem s22_2_640 : G33.spanB (G33.checked g22_2 l22_2) 640 128 = true := by decide +kernel

theorem s22_2_768 : G33.spanB (G33.checked g22_2 l22_2) 768 128 = true := by decide +kernel

theorem s22_2_896 : G33.spanB (G33.checked g22_2 l22_2) 896 128 = true := by decide +kernel

theorem s22_2_1024 : G33.spanB (G33.checked g22_2 l22_2) 1024 128 = true := by decide +kernel

theorem s22_2_1152 : G33.spanB (G33.checked g22_2 l22_2) 1152 128 = true := by decide +kernel

theorem s22_2_1280 : G33.spanB (G33.checked g22_2 l22_2) 1280 128 = true := by decide +kernel

theorem s22_2_1408 : G33.spanB (G33.checked g22_2 l22_2) 1408 128 = true := by decide +kernel

theorem s22_2_1536 : G33.spanB (G33.checked g22_2 l22_2) 1536 128 = true := by decide +kernel

theorem e22_2 : ∀ j, j < 1664 → G33.checked g22_2 l22_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_2_1408 (by omega) (by omega)
  exact G33.readSpan s22_2_1536 (by omega) (by omega)

theorem shut22_2 : G33.Shut 11 (22, 2) :=
  G33.finish (G33.packCert g22_2 a22_2 e22_2) (by
    intro t ht
    simp [l22_2] at ht)

def g22_3 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 87197789986168170004896559796⟩,
  ⟨97, 75, 9, 27971407857486238550571828394⟩,
  ⟨109, 33, 8, 90325443959182476842817722278800⟩,
  ⟨109, 76, 8, 474933490997117932069542332539581⟩,
  ⟨157, 28, 8, 94569191828787693802235651248317410727076638292⟩,
  ⟨157, 129, 8, 4357890256886119813446073895616897110868813056⟩,
  ⟨181, 19, 8, 59866189920104150122531924414235871518728745258090816⟩,
  ⟨181, 162, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨193, 81, 8, 10715739478188679752343020229997419001481653413224565851145⟩,
  ⟨193, 112, 8, 296386081035412344909184935864035571621544139273053495842⟩]

def l22_3 : List (Nat × Nat) := []

theorem a22_3 : (g22_3).all (G33.approved 22 3 11) = true := by decide +kernel

theorem s22_3_0 : G33.spanB (G33.checked g22_3 l22_3) 0 128 = true := by decide +kernel

theorem s22_3_128 : G33.spanB (G33.checked g22_3 l22_3) 128 128 = true := by decide +kernel

theorem s22_3_256 : G33.spanB (G33.checked g22_3 l22_3) 256 128 = true := by decide +kernel

theorem s22_3_384 : G33.spanB (G33.checked g22_3 l22_3) 384 128 = true := by decide +kernel

theorem s22_3_512 : G33.spanB (G33.checked g22_3 l22_3) 512 128 = true := by decide +kernel

theorem s22_3_640 : G33.spanB (G33.checked g22_3 l22_3) 640 128 = true := by decide +kernel

theorem s22_3_768 : G33.spanB (G33.checked g22_3 l22_3) 768 128 = true := by decide +kernel

theorem s22_3_896 : G33.spanB (G33.checked g22_3 l22_3) 896 128 = true := by decide +kernel

theorem s22_3_1024 : G33.spanB (G33.checked g22_3 l22_3) 1024 128 = true := by decide +kernel

theorem s22_3_1152 : G33.spanB (G33.checked g22_3 l22_3) 1152 128 = true := by decide +kernel

theorem s22_3_1280 : G33.spanB (G33.checked g22_3 l22_3) 1280 128 = true := by decide +kernel

theorem s22_3_1408 : G33.spanB (G33.checked g22_3 l22_3) 1408 128 = true := by decide +kernel

theorem s22_3_1536 : G33.spanB (G33.checked g22_3 l22_3) 1536 128 = true := by decide +kernel

theorem e22_3 : ∀ j, j < 1664 → G33.checked g22_3 l22_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_3_1408 (by omega) (by omega)
  exact G33.readSpan s22_3_1536 (by omega) (by omega)

theorem shut22_3 : G33.Shut 11 (22, 3) :=
  G33.finish (G33.packCert g22_3 a22_3 e22_3) (by
    intro t ht
    simp [l22_3] at ht)

def g22_4 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 1229485310019217672⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 2960003311336788919024⟩,
  ⟨97, 22, 9, 40571903547513000413546053908⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 346708517641909149893976400610825⟩,
  ⟨109, 76, 8, 325431805614663872524353641168967⟩,
  ⟨157, 28, 8, 68745673869117350613478856764863451465144897037⟩,
  ⟨157, 129, 8, 25807054013310163973753292444318228801401755655⟩,
  ⟨181, 19, 8, 105649222152823322423134361332733266676342294166049410⟩,
  ⟨181, 162, 8, 1015763598323292723856672349682899186243488488468460302⟩,
  ⟨193, 81, 8, 934783089796685111699066986098068663117160417669419140168⟩,
  ⟨193, 112, 8, 1889712616071394938121755784916347566676028445424447652644⟩,
  ⟨229, 107, 7, 269616541851320114908734438940016737189024769043825502303693878915853⟩]

def l22_4 : List (Nat × Nat) := []

theorem a22_4 : (g22_4).all (G33.approved 22 4 11) = true := by decide +kernel

theorem s22_4_0 : G33.spanB (G33.checked g22_4 l22_4) 0 128 = true := by decide +kernel

theorem s22_4_128 : G33.spanB (G33.checked g22_4 l22_4) 128 128 = true := by decide +kernel

theorem s22_4_256 : G33.spanB (G33.checked g22_4 l22_4) 256 128 = true := by decide +kernel

theorem s22_4_384 : G33.spanB (G33.checked g22_4 l22_4) 384 128 = true := by decide +kernel

theorem s22_4_512 : G33.spanB (G33.checked g22_4 l22_4) 512 128 = true := by decide +kernel

theorem s22_4_640 : G33.spanB (G33.checked g22_4 l22_4) 640 128 = true := by decide +kernel

theorem s22_4_768 : G33.spanB (G33.checked g22_4 l22_4) 768 128 = true := by decide +kernel

theorem s22_4_896 : G33.spanB (G33.checked g22_4 l22_4) 896 128 = true := by decide +kernel

theorem s22_4_1024 : G33.spanB (G33.checked g22_4 l22_4) 1024 128 = true := by decide +kernel

theorem s22_4_1152 : G33.spanB (G33.checked g22_4 l22_4) 1152 128 = true := by decide +kernel

theorem s22_4_1280 : G33.spanB (G33.checked g22_4 l22_4) 1280 128 = true := by decide +kernel

theorem s22_4_1408 : G33.spanB (G33.checked g22_4 l22_4) 1408 128 = true := by decide +kernel

theorem s22_4_1536 : G33.spanB (G33.checked g22_4 l22_4) 1536 128 = true := by decide +kernel

theorem e22_4 : ∀ j, j < 1664 → G33.checked g22_4 l22_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_4_1408 (by omega) (by omega)
  exact G33.readSpan s22_4_1536 (by omega) (by omega)

theorem shut22_4 : G33.Shut 11 (22, 4) :=
  G33.finish (G33.packCert g22_4 a22_4 e22_4) (by
    intro t ht
    simp [l22_4] at ht)

def g22_5 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 1337717523566825613⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 355268182360602264800⟩,
  ⟨97, 22, 9, 12392103946405933399121402696⟩,
  ⟨97, 75, 9, 56075434448839902036503301730⟩,
  ⟨109, 33, 8, 507863664736394783188921520016944⟩,
  ⟨109, 76, 8, 41298085917313206044390311734685⟩,
  ⟨157, 28, 8, 171312584775723229658651963909861141244772618288⟩,
  ⟨157, 129, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨181, 19, 8, 1922039806349895503282060232601409460467972087683764373⟩,
  ⟨181, 162, 8, 769533410094924320745765851738650681084404411251163136⟩,
  ⟨193, 81, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
  ⟨193, 112, 8, 1925937394173726483720256809021443214458253014349284901025⟩,
  ⟨229, 107, 7, 472787770697231100331606079048634935648986251264411550421969673389696⟩,
  ⟨229, 122, 7, 597333945698064759760169899353636903089620030845610239827200272982044⟩,
  ⟨241, 64, 7, 1352862166544866925585950874449447307713452884626554524069426122791983419⟩,
  ⟨241, 177, 7, 499342135449172626604123638846604447992914745894540771589511332039300809⟩]

def l22_5 : List (Nat × Nat) := []

theorem a22_5 : (g22_5).all (G33.approved 22 5 11) = true := by decide +kernel

theorem s22_5_0 : G33.spanB (G33.checked g22_5 l22_5) 0 128 = true := by decide +kernel

theorem s22_5_128 : G33.spanB (G33.checked g22_5 l22_5) 128 128 = true := by decide +kernel

theorem s22_5_256 : G33.spanB (G33.checked g22_5 l22_5) 256 128 = true := by decide +kernel

theorem s22_5_384 : G33.spanB (G33.checked g22_5 l22_5) 384 128 = true := by decide +kernel

theorem s22_5_512 : G33.spanB (G33.checked g22_5 l22_5) 512 128 = true := by decide +kernel

theorem s22_5_640 : G33.spanB (G33.checked g22_5 l22_5) 640 128 = true := by decide +kernel

theorem s22_5_768 : G33.spanB (G33.checked g22_5 l22_5) 768 128 = true := by decide +kernel

theorem s22_5_896 : G33.spanB (G33.checked g22_5 l22_5) 896 128 = true := by decide +kernel

theorem s22_5_1024 : G33.spanB (G33.checked g22_5 l22_5) 1024 128 = true := by decide +kernel

theorem s22_5_1152 : G33.spanB (G33.checked g22_5 l22_5) 1152 128 = true := by decide +kernel

theorem s22_5_1280 : G33.spanB (G33.checked g22_5 l22_5) 1280 128 = true := by decide +kernel

theorem s22_5_1408 : G33.spanB (G33.checked g22_5 l22_5) 1408 128 = true := by decide +kernel

theorem s22_5_1536 : G33.spanB (G33.checked g22_5 l22_5) 1536 128 = true := by decide +kernel

theorem e22_5 : ∀ j, j < 1664 → G33.checked g22_5 l22_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_5_1408 (by omega) (by omega)
  exact G33.readSpan s22_5_1536 (by omega) (by omega)

theorem shut22_5 : G33.Shut 11 (22, 5) :=
  G33.finish (G33.packCert g22_5 a22_5 e22_5) (by
    intro t ht
    simp [l22_5] at ht)

def g22_6 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 8860788656999711883298⟩,
  ⟨97, 22, 9, 79800046049467778137407386132⟩,
  ⟨97, 75, 9, 50143388594986066453230805764⟩,
  ⟨109, 33, 8, 88990250625258916038749604761621⟩,
  ⟨109, 76, 8, 83707049769393075452886712715816⟩,
  ⟨157, 28, 8, 108861851398643915791708850944298119122343189820⟩,
  ⟨157, 129, 8, 12178625989780362815100609275566819750548549664⟩,
  ⟨181, 19, 8, 708278892258645789961021094138207763677572660319497434⟩,
  ⟨181, 162, 8, 1512036031007378957380625570760439415781803323029073176⟩,
  ⟨193, 81, 8, 858209619129711789234523272956767833506519932886344543717⟩,
  ⟨193, 112, 8, 6832647878849133666969383099724143535726181598607845426978⟩,
  ⟨229, 107, 7, 135780701627544485477695091879538976739305656409734179351390666728962⟩,
  ⟨229, 122, 7, 404413071611395505026973607130254922675040906759872350575281939793446⟩]

def l22_6 : List (Nat × Nat) := []

theorem a22_6 : (g22_6).all (G33.approved 22 6 11) = true := by decide +kernel

theorem s22_6_0 : G33.spanB (G33.checked g22_6 l22_6) 0 128 = true := by decide +kernel

theorem s22_6_128 : G33.spanB (G33.checked g22_6 l22_6) 128 128 = true := by decide +kernel

theorem s22_6_256 : G33.spanB (G33.checked g22_6 l22_6) 256 128 = true := by decide +kernel

theorem s22_6_384 : G33.spanB (G33.checked g22_6 l22_6) 384 128 = true := by decide +kernel

theorem s22_6_512 : G33.spanB (G33.checked g22_6 l22_6) 512 128 = true := by decide +kernel

theorem s22_6_640 : G33.spanB (G33.checked g22_6 l22_6) 640 128 = true := by decide +kernel

theorem s22_6_768 : G33.spanB (G33.checked g22_6 l22_6) 768 128 = true := by decide +kernel

theorem s22_6_896 : G33.spanB (G33.checked g22_6 l22_6) 896 128 = true := by decide +kernel

theorem s22_6_1024 : G33.spanB (G33.checked g22_6 l22_6) 1024 128 = true := by decide +kernel

theorem s22_6_1152 : G33.spanB (G33.checked g22_6 l22_6) 1152 128 = true := by decide +kernel

theorem s22_6_1280 : G33.spanB (G33.checked g22_6 l22_6) 1280 128 = true := by decide +kernel

theorem s22_6_1408 : G33.spanB (G33.checked g22_6 l22_6) 1408 128 = true := by decide +kernel

theorem s22_6_1536 : G33.spanB (G33.checked g22_6 l22_6) 1536 128 = true := by decide +kernel

theorem e22_6 : ∀ j, j < 1664 → G33.checked g22_6 l22_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_6_1408 (by omega) (by omega)
  exact G33.readSpan s22_6_1536 (by omega) (by omega)

theorem shut22_6 : G33.Shut 11 (22, 6) :=
  G33.finish (G33.packCert g22_6 a22_6 e22_6) (by
    intro t ht
    simp [l22_6] at ht)

def g22_7 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 1276035479590248621⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 5710465953238689752233⟩,
  ⟨97, 22, 9, 7740642303652554564063759637⟩,
  ⟨97, 75, 9, 23329864984186832636912943184⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 1473192199461777888997328066188⟩,
  ⟨157, 28, 8, 114453014573225049127687875119285278766817944360⟩,
  ⟨157, 129, 8, 115646868404830872983448166084778389853463511178⟩,
  ⟨181, 19, 8, 2318269090281113765809446067068832677035085237244662979⟩,
  ⟨181, 162, 8, 23945428371062118487277975908315623664705116288845958⟩,
  ⟨193, 81, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨193, 112, 8, 7261733682842092321758120642296596182007519362013271720314⟩,
  ⟨229, 107, 7, 277089961599483759254538234760798377007260484966812560886937806587777⟩]

def l22_7 : List (Nat × Nat) := []

theorem a22_7 : (g22_7).all (G33.approved 22 7 11) = true := by decide +kernel

theorem s22_7_0 : G33.spanB (G33.checked g22_7 l22_7) 0 128 = true := by decide +kernel

theorem s22_7_128 : G33.spanB (G33.checked g22_7 l22_7) 128 128 = true := by decide +kernel

theorem s22_7_256 : G33.spanB (G33.checked g22_7 l22_7) 256 128 = true := by decide +kernel

theorem s22_7_384 : G33.spanB (G33.checked g22_7 l22_7) 384 128 = true := by decide +kernel

theorem s22_7_512 : G33.spanB (G33.checked g22_7 l22_7) 512 128 = true := by decide +kernel

theorem s22_7_640 : G33.spanB (G33.checked g22_7 l22_7) 640 128 = true := by decide +kernel

theorem s22_7_768 : G33.spanB (G33.checked g22_7 l22_7) 768 128 = true := by decide +kernel

theorem s22_7_896 : G33.spanB (G33.checked g22_7 l22_7) 896 128 = true := by decide +kernel

theorem s22_7_1024 : G33.spanB (G33.checked g22_7 l22_7) 1024 128 = true := by decide +kernel

theorem s22_7_1152 : G33.spanB (G33.checked g22_7 l22_7) 1152 128 = true := by decide +kernel

theorem s22_7_1280 : G33.spanB (G33.checked g22_7 l22_7) 1280 128 = true := by decide +kernel

theorem s22_7_1408 : G33.spanB (G33.checked g22_7 l22_7) 1408 128 = true := by decide +kernel

theorem s22_7_1536 : G33.spanB (G33.checked g22_7 l22_7) 1536 128 = true := by decide +kernel

theorem e22_7 : ∀ j, j < 1664 → G33.checked g22_7 l22_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_7_1408 (by omega) (by omega)
  exact G33.readSpan s22_7_1536 (by omega) (by omega)

theorem shut22_7 : G33.Shut 11 (22, 7) :=
  G33.finish (G33.packCert g22_7 a22_7 e22_7) (by
    intro t ht
    simp [l22_7] at ht)

def g22_8 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 216317917686509568⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 38066720688013438224⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 49894846123303265566216842754⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 185881820950257193734588691678728⟩,
  ⟨157, 28, 8, 149666142023599952980044794337085626587173390532⟩,
  ⟨157, 129, 8, 2751968654190298058956723124620264363826532409⟩,
  ⟨181, 19, 8, 2790025087203899434557699859245838994283148373899101427⟩,
  ⟨181, 162, 8, 3183150622141695949739475565360435169587541700151297⟩,
  ⟨193, 81, 8, 9918517766707490373537322002890497546825268702267565959188⟩,
  ⟨193, 112, 8, 2499047138420535103958519616552729109809136961446730796280⟩]

def l22_8 : List (Nat × Nat) := []

theorem a22_8 : (g22_8).all (G33.approved 22 8 11) = true := by decide +kernel

theorem s22_8_0 : G33.spanB (G33.checked g22_8 l22_8) 0 128 = true := by decide +kernel

theorem s22_8_128 : G33.spanB (G33.checked g22_8 l22_8) 128 128 = true := by decide +kernel

theorem s22_8_256 : G33.spanB (G33.checked g22_8 l22_8) 256 128 = true := by decide +kernel

theorem s22_8_384 : G33.spanB (G33.checked g22_8 l22_8) 384 128 = true := by decide +kernel

theorem s22_8_512 : G33.spanB (G33.checked g22_8 l22_8) 512 128 = true := by decide +kernel

theorem s22_8_640 : G33.spanB (G33.checked g22_8 l22_8) 640 128 = true := by decide +kernel

theorem s22_8_768 : G33.spanB (G33.checked g22_8 l22_8) 768 128 = true := by decide +kernel

theorem s22_8_896 : G33.spanB (G33.checked g22_8 l22_8) 896 128 = true := by decide +kernel

theorem s22_8_1024 : G33.spanB (G33.checked g22_8 l22_8) 1024 128 = true := by decide +kernel

theorem s22_8_1152 : G33.spanB (G33.checked g22_8 l22_8) 1152 128 = true := by decide +kernel

theorem s22_8_1280 : G33.spanB (G33.checked g22_8 l22_8) 1280 128 = true := by decide +kernel

theorem s22_8_1408 : G33.spanB (G33.checked g22_8 l22_8) 1408 128 = true := by decide +kernel

theorem s22_8_1536 : G33.spanB (G33.checked g22_8 l22_8) 1536 128 = true := by decide +kernel

theorem e22_8 : ∀ j, j < 1664 → G33.checked g22_8 l22_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s22_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s22_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s22_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s22_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s22_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s22_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s22_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s22_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s22_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s22_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s22_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s22_8_1408 (by omega) (by omega)
  exact G33.readSpan s22_8_1536 (by omega) (by omega)

theorem shut22_8 : G33.Shut 11 (22, 8) :=
  G33.finish (G33.packCert g22_8 a22_8 e22_8) (by
    intro t ht
    simp [l22_8] at ht)

end QEG
