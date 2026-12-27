import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 29+13i, 29+14i, 29+15i, 29+16i, 29+17i, 29+18i, 29+19i, 29+20i, 29+21i, 29+22i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g29_13 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 27859888209735410785096304649⟩,
  ⟨109, 33, 8, 381367450436453319373476274618552⟩,
  ⟨109, 76, 8, 566739651453469154718096764815360⟩,
  ⟨157, 28, 8, 95046494888477193679096393956387917927874877193⟩,
  ⟨157, 129, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨181, 19, 8, 964147163972607382523551841860551337029334153500308649⟩,
  ⟨181, 162, 8, 1007970256509080416093350642002680417676991436824602504⟩,
  ⟨193, 81, 8, 4708465565306330144720990574748698375522480980429436432413⟩,
  ⟨193, 112, 8, 1572496770836199929777184735059903921371170784895684929614⟩,
  ⟨229, 107, 7, 335815603323982104558761137845682172754978119632202523406589984102020⟩,
  ⟨229, 122, 7, 539206959761779546438804539769601890458930792786330111612141692322002⟩]

def l29_13 : List (Nat × Nat) := []

theorem a29_13 : (g29_13).all (G33.approved 29 13 11) = true := by decide +kernel

theorem s29_13_0 : G33.spanB (G33.checked g29_13 l29_13) 0 128 = true := by decide +kernel

theorem s29_13_128 : G33.spanB (G33.checked g29_13 l29_13) 128 128 = true := by decide +kernel

theorem s29_13_256 : G33.spanB (G33.checked g29_13 l29_13) 256 128 = true := by decide +kernel

theorem s29_13_384 : G33.spanB (G33.checked g29_13 l29_13) 384 128 = true := by decide +kernel

theorem s29_13_512 : G33.spanB (G33.checked g29_13 l29_13) 512 128 = true := by decide +kernel

theorem s29_13_640 : G33.spanB (G33.checked g29_13 l29_13) 640 128 = true := by decide +kernel

theorem s29_13_768 : G33.spanB (G33.checked g29_13 l29_13) 768 128 = true := by decide +kernel

theorem s29_13_896 : G33.spanB (G33.checked g29_13 l29_13) 896 128 = true := by decide +kernel

theorem s29_13_1024 : G33.spanB (G33.checked g29_13 l29_13) 1024 128 = true := by decide +kernel

theorem s29_13_1152 : G33.spanB (G33.checked g29_13 l29_13) 1152 128 = true := by decide +kernel

theorem s29_13_1280 : G33.spanB (G33.checked g29_13 l29_13) 1280 128 = true := by decide +kernel

theorem s29_13_1408 : G33.spanB (G33.checked g29_13 l29_13) 1408 128 = true := by decide +kernel

theorem s29_13_1536 : G33.spanB (G33.checked g29_13 l29_13) 1536 128 = true := by decide +kernel

theorem e29_13 : ∀ j, j < 1664 → G33.checked g29_13 l29_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_13_1408 (by omega) (by omega)
  exact G33.readSpan s29_13_1536 (by omega) (by omega)

theorem shut29_13 : G33.Shut 11 (29, 13) :=
  G33.finish (G33.packCert g29_13 a29_13 e29_13) (by
    intro t ht
    simp [l29_13] at ht)

def g29_14 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 141787807687589006809764135553⟩,
  ⟨109, 33, 8, 25569310481363634206547344628769⟩,
  ⟨109, 76, 8, 494393338786247387250052802699648⟩,
  ⟨157, 28, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨157, 129, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨181, 19, 8, 1565468859365490920407620876496074161536594313602553989⟩,
  ⟨181, 162, 8, 517441740328655042947042322005651923841394445006209745⟩,
  ⟨193, 81, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨193, 112, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨229, 107, 7, 96847946694670317710575256739340160267867982257023054997726943877504⟩]

def l29_14 : List (Nat × Nat) := []

theorem a29_14 : (g29_14).all (G33.approved 29 14 11) = true := by decide +kernel

theorem s29_14_0 : G33.spanB (G33.checked g29_14 l29_14) 0 128 = true := by decide +kernel

theorem s29_14_128 : G33.spanB (G33.checked g29_14 l29_14) 128 128 = true := by decide +kernel

theorem s29_14_256 : G33.spanB (G33.checked g29_14 l29_14) 256 128 = true := by decide +kernel

theorem s29_14_384 : G33.spanB (G33.checked g29_14 l29_14) 384 128 = true := by decide +kernel

theorem s29_14_512 : G33.spanB (G33.checked g29_14 l29_14) 512 128 = true := by decide +kernel

theorem s29_14_640 : G33.spanB (G33.checked g29_14 l29_14) 640 128 = true := by decide +kernel

theorem s29_14_768 : G33.spanB (G33.checked g29_14 l29_14) 768 128 = true := by decide +kernel

theorem s29_14_896 : G33.spanB (G33.checked g29_14 l29_14) 896 128 = true := by decide +kernel

theorem s29_14_1024 : G33.spanB (G33.checked g29_14 l29_14) 1024 128 = true := by decide +kernel

theorem s29_14_1152 : G33.spanB (G33.checked g29_14 l29_14) 1152 128 = true := by decide +kernel

theorem s29_14_1280 : G33.spanB (G33.checked g29_14 l29_14) 1280 128 = true := by decide +kernel

theorem s29_14_1408 : G33.spanB (G33.checked g29_14 l29_14) 1408 128 = true := by decide +kernel

theorem s29_14_1536 : G33.spanB (G33.checked g29_14 l29_14) 1536 128 = true := by decide +kernel

theorem e29_14 : ∀ j, j < 1664 → G33.checked g29_14 l29_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_14_1408 (by omega) (by omega)
  exact G33.readSpan s29_14_1536 (by omega) (by omega)

theorem shut29_14 : G33.Shut 11 (29, 14) :=
  G33.finish (G33.packCert g29_14 a29_14 e29_14) (by
    intro t ht
    simp [l29_14] at ht)

def g29_15 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 2561500789462583126999014944⟩,
  ⟨97, 75, 9, 39840244833388869272299676160⟩,
  ⟨109, 33, 8, 20369549345152198503539020936458⟩,
  ⟨109, 76, 8, 81545745394770704942985676412180⟩,
  ⟨157, 28, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨157, 129, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨181, 19, 8, 60808129254669842343521512656496508911682882443510627⟩,
  ⟨181, 162, 8, 215645485649318485547193055318565085546480947496266890⟩,
  ⟨193, 81, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨193, 112, 8, 296386081035412344909184935864035571621544139273053495842⟩,
  ⟨229, 107, 7, 541736484016901904151273000914484704592097320753747232434941666525840⟩]

def l29_15 : List (Nat × Nat) := []

theorem a29_15 : (g29_15).all (G33.approved 29 15 11) = true := by decide +kernel

theorem s29_15_0 : G33.spanB (G33.checked g29_15 l29_15) 0 128 = true := by decide +kernel

theorem s29_15_128 : G33.spanB (G33.checked g29_15 l29_15) 128 128 = true := by decide +kernel

theorem s29_15_256 : G33.spanB (G33.checked g29_15 l29_15) 256 128 = true := by decide +kernel

theorem s29_15_384 : G33.spanB (G33.checked g29_15 l29_15) 384 128 = true := by decide +kernel

theorem s29_15_512 : G33.spanB (G33.checked g29_15 l29_15) 512 128 = true := by decide +kernel

theorem s29_15_640 : G33.spanB (G33.checked g29_15 l29_15) 640 128 = true := by decide +kernel

theorem s29_15_768 : G33.spanB (G33.checked g29_15 l29_15) 768 128 = true := by decide +kernel

theorem s29_15_896 : G33.spanB (G33.checked g29_15 l29_15) 896 128 = true := by decide +kernel

theorem s29_15_1024 : G33.spanB (G33.checked g29_15 l29_15) 1024 128 = true := by decide +kernel

theorem s29_15_1152 : G33.spanB (G33.checked g29_15 l29_15) 1152 128 = true := by decide +kernel

theorem s29_15_1280 : G33.spanB (G33.checked g29_15 l29_15) 1280 128 = true := by decide +kernel

theorem s29_15_1408 : G33.spanB (G33.checked g29_15 l29_15) 1408 128 = true := by decide +kernel

theorem s29_15_1536 : G33.spanB (G33.checked g29_15 l29_15) 1536 128 = true := by decide +kernel

theorem e29_15 : ∀ j, j < 1664 → G33.checked g29_15 l29_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_15_1408 (by omega) (by omega)
  exact G33.readSpan s29_15_1536 (by omega) (by omega)

theorem shut29_15 : G33.Shut 11 (29, 15) :=
  G33.finish (G33.packCert g29_15 a29_15 e29_15) (by
    intro t ht
    simp [l29_15] at ht)

def g29_16 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 115219480978931831999397234234⟩,
  ⟨97, 75, 9, 139041359011524716689617854580⟩,
  ⟨109, 33, 8, 90325443959182476842817722278800⟩,
  ⟨109, 76, 8, 53917327995385081034756955817927⟩,
  ⟨157, 28, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨157, 129, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨181, 19, 8, 2682449610048085728150312426207310911075775347956416661⟩,
  ⟨181, 162, 8, 17401129489689240772309244911642636185262194739102272⟩,
  ⟨193, 81, 8, 1976650625004324670140817307355431229896016879044295428140⟩,
  ⟨193, 112, 8, 1889712616071394938121755784916347566676028445424447652644⟩,
  ⟨229, 107, 7, 35889106836388635711018563966705903900062203699857550230118727458896⟩,
  ⟨229, 122, 7, 1898123485152742033307254275204658932933193788013728519346869783964⟩,
  ⟨241, 64, 7, 1800439446432434518089436839574218752671402921204013927025766062290409672⟩,
  ⟨241, 177, 7, 530416060266386273675051508716099022090387584272082585603101163633404038⟩]

def l29_16 : List (Nat × Nat) := []

theorem a29_16 : (g29_16).all (G33.approved 29 16 11) = true := by decide +kernel

theorem s29_16_0 : G33.spanB (G33.checked g29_16 l29_16) 0 128 = true := by decide +kernel

theorem s29_16_128 : G33.spanB (G33.checked g29_16 l29_16) 128 128 = true := by decide +kernel

theorem s29_16_256 : G33.spanB (G33.checked g29_16 l29_16) 256 128 = true := by decide +kernel

theorem s29_16_384 : G33.spanB (G33.checked g29_16 l29_16) 384 128 = true := by decide +kernel

theorem s29_16_512 : G33.spanB (G33.checked g29_16 l29_16) 512 128 = true := by decide +kernel

theorem s29_16_640 : G33.spanB (G33.checked g29_16 l29_16) 640 128 = true := by decide +kernel

theorem s29_16_768 : G33.spanB (G33.checked g29_16 l29_16) 768 128 = true := by decide +kernel

theorem s29_16_896 : G33.spanB (G33.checked g29_16 l29_16) 896 128 = true := by decide +kernel

theorem s29_16_1024 : G33.spanB (G33.checked g29_16 l29_16) 1024 128 = true := by decide +kernel

theorem s29_16_1152 : G33.spanB (G33.checked g29_16 l29_16) 1152 128 = true := by decide +kernel

theorem s29_16_1280 : G33.spanB (G33.checked g29_16 l29_16) 1280 128 = true := by decide +kernel

theorem s29_16_1408 : G33.spanB (G33.checked g29_16 l29_16) 1408 128 = true := by decide +kernel

theorem s29_16_1536 : G33.spanB (G33.checked g29_16 l29_16) 1536 128 = true := by decide +kernel

theorem e29_16 : ∀ j, j < 1664 → G33.checked g29_16 l29_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_16_1408 (by omega) (by omega)
  exact G33.readSpan s29_16_1536 (by omega) (by omega)

theorem shut29_16 : G33.Shut 11 (29, 16) :=
  G33.finish (G33.packCert g29_16 a29_16 e29_16) (by
    intro t ht
    simp [l29_16] at ht)

def g29_17 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 107866702104070013240786084138⟩,
  ⟨97, 75, 9, 14856575004485752871897586482⟩,
  ⟨109, 33, 8, 346708517641909149893976400610825⟩,
  ⟨109, 76, 8, 507080199585290615445975003562138⟩,
  ⟨157, 28, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨157, 129, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨181, 19, 8, 1550501241044121270893324381071000015156426768841185346⟩,
  ⟨181, 162, 8, 2985581858027166127011863894755259566690784511467954779⟩,
  ⟨193, 81, 8, 9576055875681097048257147374311644569012831610943047843976⟩,
  ⟨193, 112, 8, 1925937394173726483720256809021443214458253014349284901025⟩]

def l29_17 : List (Nat × Nat) := []

theorem a29_17 : (g29_17).all (G33.approved 29 17 11) = true := by decide +kernel

theorem s29_17_0 : G33.spanB (G33.checked g29_17 l29_17) 0 128 = true := by decide +kernel

theorem s29_17_128 : G33.spanB (G33.checked g29_17 l29_17) 128 128 = true := by decide +kernel

theorem s29_17_256 : G33.spanB (G33.checked g29_17 l29_17) 256 128 = true := by decide +kernel

theorem s29_17_384 : G33.spanB (G33.checked g29_17 l29_17) 384 128 = true := by decide +kernel

theorem s29_17_512 : G33.spanB (G33.checked g29_17 l29_17) 512 128 = true := by decide +kernel

theorem s29_17_640 : G33.spanB (G33.checked g29_17 l29_17) 640 128 = true := by decide +kernel

theorem s29_17_768 : G33.spanB (G33.checked g29_17 l29_17) 768 128 = true := by decide +kernel

theorem s29_17_896 : G33.spanB (G33.checked g29_17 l29_17) 896 128 = true := by decide +kernel

theorem s29_17_1024 : G33.spanB (G33.checked g29_17 l29_17) 1024 128 = true := by decide +kernel

theorem s29_17_1152 : G33.spanB (G33.checked g29_17 l29_17) 1152 128 = true := by decide +kernel

theorem s29_17_1280 : G33.spanB (G33.checked g29_17 l29_17) 1280 128 = true := by decide +kernel

theorem s29_17_1408 : G33.spanB (G33.checked g29_17 l29_17) 1408 128 = true := by decide +kernel

theorem s29_17_1536 : G33.spanB (G33.checked g29_17 l29_17) 1536 128 = true := by decide +kernel

theorem e29_17 : ∀ j, j < 1664 → G33.checked g29_17 l29_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_17_1408 (by omega) (by omega)
  exact G33.readSpan s29_17_1536 (by omega) (by omega)

theorem shut29_17 : G33.Shut 11 (29, 17) :=
  G33.finish (G33.packCert g29_17 a29_17 e29_17) (by
    intro t ht
    simp [l29_17] at ht)

def g29_18 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 45058142330897661074510271752⟩,
  ⟨109, 33, 8, 507863664736394783188921520016944⟩,
  ⟨109, 76, 8, 123608119730747906220096810254536⟩,
  ⟨157, 28, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨157, 129, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨181, 19, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨181, 162, 8, 320509511808989975121550915103258654443965393649938571⟩,
  ⟨193, 81, 8, 1185098216333361396935629125511706362289743739060453581722⟩,
  ⟨193, 112, 8, 6832647878849133666969383099724143535726181598607845426978⟩,
  ⟨229, 107, 7, 221159386965475402983039845055376383985224576735831243567617072989543⟩,
  ⟨229, 122, 7, 257594200530695208043948206990096373663019219224465129464758140190948⟩,
  ⟨241, 64, 7, 1333011276818098959864363558025354331514836080693859331730730455772463392⟩]

def l29_18 : List (Nat × Nat) := []

theorem a29_18 : (g29_18).all (G33.approved 29 18 11) = true := by decide +kernel

theorem s29_18_0 : G33.spanB (G33.checked g29_18 l29_18) 0 128 = true := by decide +kernel

theorem s29_18_128 : G33.spanB (G33.checked g29_18 l29_18) 128 128 = true := by decide +kernel

theorem s29_18_256 : G33.spanB (G33.checked g29_18 l29_18) 256 128 = true := by decide +kernel

theorem s29_18_384 : G33.spanB (G33.checked g29_18 l29_18) 384 128 = true := by decide +kernel

theorem s29_18_512 : G33.spanB (G33.checked g29_18 l29_18) 512 128 = true := by decide +kernel

theorem s29_18_640 : G33.spanB (G33.checked g29_18 l29_18) 640 128 = true := by decide +kernel

theorem s29_18_768 : G33.spanB (G33.checked g29_18 l29_18) 768 128 = true := by decide +kernel

theorem s29_18_896 : G33.spanB (G33.checked g29_18 l29_18) 896 128 = true := by decide +kernel

theorem s29_18_1024 : G33.spanB (G33.checked g29_18 l29_18) 1024 128 = true := by decide +kernel

theorem s29_18_1152 : G33.spanB (G33.checked g29_18 l29_18) 1152 128 = true := by decide +kernel

theorem s29_18_1280 : G33.spanB (G33.checked g29_18 l29_18) 1280 128 = true := by decide +kernel

theorem s29_18_1408 : G33.spanB (G33.checked g29_18 l29_18) 1408 128 = true := by decide +kernel

theorem s29_18_1536 : G33.spanB (G33.checked g29_18 l29_18) 1536 128 = true := by decide +kernel

theorem e29_18 : ∀ j, j < 1664 → G33.checked g29_18 l29_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_18_1408 (by omega) (by omega)
  exact G33.readSpan s29_18_1536 (by omega) (by omega)

theorem shut29_18 : G33.Shut 11 (29, 18) :=
  G33.finish (G33.packCert g29_18 a29_18 e29_18) (by
    intro t ht
    simp [l29_18] at ht)

def g29_19 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 12790083061022752⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 85041967743663665161590943933⟩,
  ⟨109, 33, 8, 88990250625258916038749604761621⟩,
  ⟨109, 76, 8, 418649968486022692532834208370786⟩,
  ⟨157, 28, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨157, 129, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨181, 19, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨181, 162, 8, 918216956573984823522470680811252805908180459283616547⟩,
  ⟨193, 81, 8, 1770640437874449466716920389635380870278100174460868896519⟩,
  ⟨193, 112, 8, 7261733682842092321758120642296596182007519362013271720314⟩,
  ⟨229, 107, 7, 598173817294769150589913994626835989183169840910447603827186570953307⟩]

def l29_19 : List (Nat × Nat) := []

theorem a29_19 : (g29_19).all (G33.approved 29 19 11) = true := by decide +kernel

theorem s29_19_0 : G33.spanB (G33.checked g29_19 l29_19) 0 128 = true := by decide +kernel

theorem s29_19_128 : G33.spanB (G33.checked g29_19 l29_19) 128 128 = true := by decide +kernel

theorem s29_19_256 : G33.spanB (G33.checked g29_19 l29_19) 256 128 = true := by decide +kernel

theorem s29_19_384 : G33.spanB (G33.checked g29_19 l29_19) 384 128 = true := by decide +kernel

theorem s29_19_512 : G33.spanB (G33.checked g29_19 l29_19) 512 128 = true := by decide +kernel

theorem s29_19_640 : G33.spanB (G33.checked g29_19 l29_19) 640 128 = true := by decide +kernel

theorem s29_19_768 : G33.spanB (G33.checked g29_19 l29_19) 768 128 = true := by decide +kernel

theorem s29_19_896 : G33.spanB (G33.checked g29_19 l29_19) 896 128 = true := by decide +kernel

theorem s29_19_1024 : G33.spanB (G33.checked g29_19 l29_19) 1024 128 = true := by decide +kernel

theorem s29_19_1152 : G33.spanB (G33.checked g29_19 l29_19) 1152 128 = true := by decide +kernel

theorem s29_19_1280 : G33.spanB (G33.checked g29_19 l29_19) 1280 128 = true := by decide +kernel

theorem s29_19_1408 : G33.spanB (G33.checked g29_19 l29_19) 1408 128 = true := by decide +kernel

theorem s29_19_1536 : G33.spanB (G33.checked g29_19 l29_19) 1536 128 = true := by decide +kernel

theorem e29_19 : ∀ j, j < 1664 → G33.checked g29_19 l29_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_19_1408 (by omega) (by omega)
  exact G33.readSpan s29_19_1536 (by omega) (by omega)

theorem shut29_19 : G33.Shut 11 (29, 19) :=
  G33.finish (G33.packCert g29_19 a29_19 e29_19) (by
    intro t ht
    simp [l29_19] at ht)

def g29_20 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 468520613507764870⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 28359098631189663360118506112⟩,
  ⟨97, 75, 9, 85622268134334961732016779416⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 412522483768480279127951012797665⟩,
  ⟨157, 28, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨157, 129, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨181, 19, 8, 1700126005797885147025764994007280941141257028996170016⟩,
  ⟨181, 162, 8, 404044117441105159550142592658573946921276761942905456⟩,
  ⟨193, 81, 8, 801712102682781689760498792791014462517507212690914721861⟩,
  ⟨193, 112, 8, 2499047138420535103958519616552729109809136961446730796280⟩,
  ⟨229, 107, 7, 664338091026608389931437429501937001597058268471795193690283715906827⟩]

def l29_20 : List (Nat × Nat) := []

theorem a29_20 : (g29_20).all (G33.approved 29 20 11) = true := by decide +kernel

theorem s29_20_0 : G33.spanB (G33.checked g29_20 l29_20) 0 128 = true := by decide +kernel

theorem s29_20_128 : G33.spanB (G33.checked g29_20 l29_20) 128 128 = true := by decide +kernel

theorem s29_20_256 : G33.spanB (G33.checked g29_20 l29_20) 256 128 = true := by decide +kernel

theorem s29_20_384 : G33.spanB (G33.checked g29_20 l29_20) 384 128 = true := by decide +kernel

theorem s29_20_512 : G33.spanB (G33.checked g29_20 l29_20) 512 128 = true := by decide +kernel

theorem s29_20_640 : G33.spanB (G33.checked g29_20 l29_20) 640 128 = true := by decide +kernel

theorem s29_20_768 : G33.spanB (G33.checked g29_20 l29_20) 768 128 = true := by decide +kernel

theorem s29_20_896 : G33.spanB (G33.checked g29_20 l29_20) 896 128 = true := by decide +kernel

theorem s29_20_1024 : G33.spanB (G33.checked g29_20 l29_20) 1024 128 = true := by decide +kernel

theorem s29_20_1152 : G33.spanB (G33.checked g29_20 l29_20) 1152 128 = true := by decide +kernel

theorem s29_20_1280 : G33.spanB (G33.checked g29_20 l29_20) 1280 128 = true := by decide +kernel

theorem s29_20_1408 : G33.spanB (G33.checked g29_20 l29_20) 1408 128 = true := by decide +kernel

theorem s29_20_1536 : G33.spanB (G33.checked g29_20 l29_20) 1536 128 = true := by decide +kernel

theorem e29_20 : ∀ j, j < 1664 → G33.checked g29_20 l29_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_20_1408 (by omega) (by omega)
  exact G33.readSpan s29_20_1536 (by omega) (by omega)

theorem shut29_20 : G33.Shut 11 (29, 20) :=
  G33.finish (G33.packCert g29_20 a29_20 e29_20) (by
    intro t ht
    simp [l29_20] at ht)

def g29_21 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 289180989854859826⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 93833281100068227480159357735⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 348736702265949089667020365324992⟩,
  ⟨157, 28, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨157, 129, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨181, 19, 8, 1584902295362757877618483939999803131719461637202543876⟩,
  ⟨181, 162, 8, 1556443889799168400761379222518396904562137038983036931⟩,
  ⟨193, 81, 8, 3475084949414115652335410206129886181291813247018971825548⟩,
  ⟨193, 112, 8, 2699695442804913343851611058115267564247223513164231115400⟩,
  ⟨229, 107, 7, 72876724938913647482656689431985211548183666673009250906523170376866⟩,
  ⟨229, 122, 7, 27829817685614744970089909318431130526695148833343054646919893033856⟩,
  ⟨241, 64, 7, 1804874137069963017791718422226922387612190923638431487361377105367600659⟩]

def l29_21 : List (Nat × Nat) := []

theorem a29_21 : (g29_21).all (G33.approved 29 21 11) = true := by decide +kernel

theorem s29_21_0 : G33.spanB (G33.checked g29_21 l29_21) 0 128 = true := by decide +kernel

theorem s29_21_128 : G33.spanB (G33.checked g29_21 l29_21) 128 128 = true := by decide +kernel

theorem s29_21_256 : G33.spanB (G33.checked g29_21 l29_21) 256 128 = true := by decide +kernel

theorem s29_21_384 : G33.spanB (G33.checked g29_21 l29_21) 384 128 = true := by decide +kernel

theorem s29_21_512 : G33.spanB (G33.checked g29_21 l29_21) 512 128 = true := by decide +kernel

theorem s29_21_640 : G33.spanB (G33.checked g29_21 l29_21) 640 128 = true := by decide +kernel

theorem s29_21_768 : G33.spanB (G33.checked g29_21 l29_21) 768 128 = true := by decide +kernel

theorem s29_21_896 : G33.spanB (G33.checked g29_21 l29_21) 896 128 = true := by decide +kernel

theorem s29_21_1024 : G33.spanB (G33.checked g29_21 l29_21) 1024 128 = true := by decide +kernel

theorem s29_21_1152 : G33.spanB (G33.checked g29_21 l29_21) 1152 128 = true := by decide +kernel

theorem s29_21_1280 : G33.spanB (G33.checked g29_21 l29_21) 1280 128 = true := by decide +kernel

theorem s29_21_1408 : G33.spanB (G33.checked g29_21 l29_21) 1408 128 = true := by decide +kernel

theorem s29_21_1536 : G33.spanB (G33.checked g29_21 l29_21) 1536 128 = true := by decide +kernel

theorem e29_21 : ∀ j, j < 1664 → G33.checked g29_21 l29_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_21_1408 (by omega) (by omega)
  exact G33.readSpan s29_21_1536 (by omega) (by omega)

theorem shut29_21 : G33.Shut 11 (29, 21) :=
  G33.finish (G33.packCert g29_21 a29_21 e29_21) (by
    intro t ht
    simp [l29_21] at ht)

def g29_22 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 1239618005210603529⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 19849721686398993864824550211⟩,
  ⟨109, 33, 8, 155099816367266060234367385600265⟩,
  ⟨109, 76, 8, 20158884132999307469591362609249⟩,
  ⟨157, 28, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨157, 129, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨181, 19, 8, 815087113900808669885368699561313249892028171818978084⟩,
  ⟨181, 162, 8, 160251159916463348385449022725281731833345705632204099⟩,
  ⟨193, 81, 8, 708041387222308547692658965463381467818734540668987872755⟩,
  ⟨193, 112, 8, 9430978449688017110234309945086572005476715328904700670546⟩,
  ⟨229, 107, 7, 115752833568977362524167892084322271409758037190745691379882118494349⟩,
  ⟨229, 122, 7, 270665779423560134371817539008124707291617545105488275684043621736578⟩,
  ⟨241, 64, 7, 1773755585687800305870606283599019808814820075503651175642228277494420320⟩]

def l29_22 : List (Nat × Nat) := []

theorem a29_22 : (g29_22).all (G33.approved 29 22 11) = true := by decide +kernel

theorem s29_22_0 : G33.spanB (G33.checked g29_22 l29_22) 0 128 = true := by decide +kernel

theorem s29_22_128 : G33.spanB (G33.checked g29_22 l29_22) 128 128 = true := by decide +kernel

theorem s29_22_256 : G33.spanB (G33.checked g29_22 l29_22) 256 128 = true := by decide +kernel

theorem s29_22_384 : G33.spanB (G33.checked g29_22 l29_22) 384 128 = true := by decide +kernel

theorem s29_22_512 : G33.spanB (G33.checked g29_22 l29_22) 512 128 = true := by decide +kernel

theorem s29_22_640 : G33.spanB (G33.checked g29_22 l29_22) 640 128 = true := by decide +kernel

theorem s29_22_768 : G33.spanB (G33.checked g29_22 l29_22) 768 128 = true := by decide +kernel

theorem s29_22_896 : G33.spanB (G33.checked g29_22 l29_22) 896 128 = true := by decide +kernel

theorem s29_22_1024 : G33.spanB (G33.checked g29_22 l29_22) 1024 128 = true := by decide +kernel

theorem s29_22_1152 : G33.spanB (G33.checked g29_22 l29_22) 1152 128 = true := by decide +kernel

theorem s29_22_1280 : G33.spanB (G33.checked g29_22 l29_22) 1280 128 = true := by decide +kernel

theorem s29_22_1408 : G33.spanB (G33.checked g29_22 l29_22) 1408 128 = true := by decide +kernel

theorem s29_22_1536 : G33.spanB (G33.checked g29_22 l29_22) 1536 128 = true := by decide +kernel

theorem e29_22 : ∀ j, j < 1664 → G33.checked g29_22 l29_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_22_1408 (by omega) (by omega)
  exact G33.readSpan s29_22_1536 (by omega) (by omega)

theorem shut29_22 : G33.Shut 11 (29, 22) :=
  G33.finish (G33.packCert g29_22 a29_22 e29_22) (by
    intro t ht
    simp [l29_22] at ht)

end QEG
