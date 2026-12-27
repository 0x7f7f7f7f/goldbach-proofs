import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 29+3i, 29+4i, 29+5i, 29+6i, 29+7i, 29+8i, 29+9i, 29+10i, 29+11i, 29+12i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g29_3 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 703134456154546388⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 261142373214653776867551298⟩,
  ⟨97, 75, 9, 82324330750202977733311627328⟩,
  ⟨109, 33, 8, 548204495640257580901981669031973⟩,
  ⟨109, 76, 8, 170845938579744570213554092513964⟩,
  ⟨157, 28, 8, 58829742289168403729764340211618335530388853776⟩,
  ⟨157, 129, 8, 63897945229820063372796380673413857417999026180⟩,
  ⟨181, 19, 8, 506970078174406243482909144799931333489398697341207061⟩,
  ⟨181, 162, 8, 74961025027966765446975289184066486488545996538545440⟩,
  ⟨193, 81, 8, 7312752382738812707783086532245837719235098453054689671328⟩,
  ⟨193, 112, 8, 5824336104806011077167694830659638461667687970996304765442⟩,
  ⟨229, 107, 7, 543911933401808219047349739994854862218056653614315351290186757081415⟩,
  ⟨229, 122, 7, 500625231650591763971682474600850708138492313443919506964492536561680⟩]

def l29_3 : List (Nat × Nat) := []

theorem a29_3 : (g29_3).all (G33.approved 29 3 11) = true := by decide +kernel

theorem s29_3_0 : G33.spanB (G33.checked g29_3 l29_3) 0 128 = true := by decide +kernel

theorem s29_3_128 : G33.spanB (G33.checked g29_3 l29_3) 128 128 = true := by decide +kernel

theorem s29_3_256 : G33.spanB (G33.checked g29_3 l29_3) 256 128 = true := by decide +kernel

theorem s29_3_384 : G33.spanB (G33.checked g29_3 l29_3) 384 128 = true := by decide +kernel

theorem s29_3_512 : G33.spanB (G33.checked g29_3 l29_3) 512 128 = true := by decide +kernel

theorem s29_3_640 : G33.spanB (G33.checked g29_3 l29_3) 640 128 = true := by decide +kernel

theorem s29_3_768 : G33.spanB (G33.checked g29_3 l29_3) 768 128 = true := by decide +kernel

theorem s29_3_896 : G33.spanB (G33.checked g29_3 l29_3) 896 128 = true := by decide +kernel

theorem s29_3_1024 : G33.spanB (G33.checked g29_3 l29_3) 1024 128 = true := by decide +kernel

theorem s29_3_1152 : G33.spanB (G33.checked g29_3 l29_3) 1152 128 = true := by decide +kernel

theorem s29_3_1280 : G33.spanB (G33.checked g29_3 l29_3) 1280 128 = true := by decide +kernel

theorem s29_3_1408 : G33.spanB (G33.checked g29_3 l29_3) 1408 128 = true := by decide +kernel

theorem s29_3_1536 : G33.spanB (G33.checked g29_3 l29_3) 1536 128 = true := by decide +kernel

theorem e29_3 : ∀ j, j < 1664 → G33.checked g29_3 l29_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_3_1408 (by omega) (by omega)
  exact G33.readSpan s29_3_1536 (by omega) (by omega)

theorem shut29_3 : G33.Shut 11 (29, 3) :=
  G33.finish (G33.packCert g29_3 a29_3 e29_3) (by
    intro t ht
    simp [l29_3] at ht)

def g29_4 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 1764877223814909272⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 9904172331765665814202315313⟩,
  ⟨97, 75, 9, 40869362154748009321844787276⟩,
  ⟨109, 33, 8, 20653804141633892945455143798940⟩,
  ⟨109, 76, 8, 297267572869758349733689570311794⟩,
  ⟨157, 28, 8, 137440301310598031240919040705824330992325231061⟩,
  ⟨157, 129, 8, 103632829174139907899781660920072638857449216036⟩,
  ⟨181, 19, 8, 767752950287523663504341754798947719317612423532513412⟩,
  ⟨181, 162, 8, 107774007800580267613541503106605767355973159321075938⟩,
  ⟨193, 81, 8, 883349053876602583646793227288405675150306135932491409969⟩,
  ⟨193, 112, 8, 9918517766707490373537322002890497546825268702267565959188⟩,
  ⟨229, 107, 7, 608300834349915774677205455223220881204614774421714349111689238020891⟩,
  ⟨229, 122, 7, 118179134981539557608903691904734107556425048625474145611139488304686⟩,
  ⟨241, 64, 7, 943882188616436120451025882769244811743097617787550276569116469383685029⟩,
  ⟨241, 177, 7, 2049818806513448763590748316250294551896494976860347229195936488150536552⟩]

def l29_4 : List (Nat × Nat) := []

theorem a29_4 : (g29_4).all (G33.approved 29 4 11) = true := by decide +kernel

theorem s29_4_0 : G33.spanB (G33.checked g29_4 l29_4) 0 128 = true := by decide +kernel

theorem s29_4_128 : G33.spanB (G33.checked g29_4 l29_4) 128 128 = true := by decide +kernel

theorem s29_4_256 : G33.spanB (G33.checked g29_4 l29_4) 256 128 = true := by decide +kernel

theorem s29_4_384 : G33.spanB (G33.checked g29_4 l29_4) 384 128 = true := by decide +kernel

theorem s29_4_512 : G33.spanB (G33.checked g29_4 l29_4) 512 128 = true := by decide +kernel

theorem s29_4_640 : G33.spanB (G33.checked g29_4 l29_4) 640 128 = true := by decide +kernel

theorem s29_4_768 : G33.spanB (G33.checked g29_4 l29_4) 768 128 = true := by decide +kernel

theorem s29_4_896 : G33.spanB (G33.checked g29_4 l29_4) 896 128 = true := by decide +kernel

theorem s29_4_1024 : G33.spanB (G33.checked g29_4 l29_4) 1024 128 = true := by decide +kernel

theorem s29_4_1152 : G33.spanB (G33.checked g29_4 l29_4) 1152 128 = true := by decide +kernel

theorem s29_4_1280 : G33.spanB (G33.checked g29_4 l29_4) 1280 128 = true := by decide +kernel

theorem s29_4_1408 : G33.spanB (G33.checked g29_4 l29_4) 1408 128 = true := by decide +kernel

theorem s29_4_1536 : G33.spanB (G33.checked g29_4 l29_4) 1536 128 = true := by decide +kernel

theorem e29_4 : ∀ j, j < 1664 → G33.checked g29_4 l29_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_4_1408 (by omega) (by omega)
  exact G33.readSpan s29_4_1536 (by omega) (by omega)

theorem shut29_4 : G33.Shut 11 (29, 4) :=
  G33.finish (G33.packCert g29_4 a29_4 e29_4) (by
    intro t ht
    simp [l29_4] at ht)

def g29_5 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 2186671777297472330⟩,
  ⟨73, 27, 9, 4429236336294633690828⟩,
  ⟨73, 46, 9, 526495861070182812448⟩,
  ⟨97, 22, 9, 119483039480790704982183647105⟩,
  ⟨97, 75, 9, 1559541798184799316178179944⟩,
  ⟨109, 33, 8, 185881820950257193734588691678728⟩,
  ⟨109, 76, 8, 238793683348706957236184988074759⟩,
  ⟨157, 28, 8, 6781169354137801424045944001585147013586580782⟩,
  ⟨157, 129, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨181, 19, 8, 2596627427917926126191489938616430316064709771383697416⟩,
  ⟨181, 162, 8, 781342274426544093282793141839711239375363514800671810⟩,
  ⟨193, 81, 8, 5957085549353350051637729943252402521389494722635526982416⟩,
  ⟨193, 112, 8, 1186258179889685127686766156884392274014403352828055671428⟩,
  ⟨229, 107, 7, 691719783759900277471870370153176317363625580328037477726459944766213⟩,
  ⟨229, 122, 7, 217646967962644130275686309547656366283356765115195144715500839510612⟩]

def l29_5 : List (Nat × Nat) := []

theorem a29_5 : (g29_5).all (G33.approved 29 5 11) = true := by decide +kernel

theorem s29_5_0 : G33.spanB (G33.checked g29_5 l29_5) 0 128 = true := by decide +kernel

theorem s29_5_128 : G33.spanB (G33.checked g29_5 l29_5) 128 128 = true := by decide +kernel

theorem s29_5_256 : G33.spanB (G33.checked g29_5 l29_5) 256 128 = true := by decide +kernel

theorem s29_5_384 : G33.spanB (G33.checked g29_5 l29_5) 384 128 = true := by decide +kernel

theorem s29_5_512 : G33.spanB (G33.checked g29_5 l29_5) 512 128 = true := by decide +kernel

theorem s29_5_640 : G33.spanB (G33.checked g29_5 l29_5) 640 128 = true := by decide +kernel

theorem s29_5_768 : G33.spanB (G33.checked g29_5 l29_5) 768 128 = true := by decide +kernel

theorem s29_5_896 : G33.spanB (G33.checked g29_5 l29_5) 896 128 = true := by decide +kernel

theorem s29_5_1024 : G33.spanB (G33.checked g29_5 l29_5) 1024 128 = true := by decide +kernel

theorem s29_5_1152 : G33.spanB (G33.checked g29_5 l29_5) 1152 128 = true := by decide +kernel

theorem s29_5_1280 : G33.spanB (G33.checked g29_5 l29_5) 1280 128 = true := by decide +kernel

theorem s29_5_1408 : G33.spanB (G33.checked g29_5 l29_5) 1408 128 = true := by decide +kernel

theorem s29_5_1536 : G33.spanB (G33.checked g29_5 l29_5) 1536 128 = true := by decide +kernel

theorem e29_5 : ∀ j, j < 1664 → G33.checked g29_5 l29_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_5_1408 (by omega) (by omega)
  exact G33.readSpan s29_5_1536 (by omega) (by omega)

theorem shut29_5 : G33.Shut 11 (29, 5) :=
  G33.finish (G33.packCert g29_5 a29_5 e29_5) (by
    intro t ht
    simp [l29_5] at ht)

def g29_6 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 288618383766719267⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 3394617775697303962242⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 79291575337552059552771213389⟩,
  ⟨97, 75, 9, 11535575195864282903063429448⟩,
  ⟨109, 33, 8, 1473192199461777888997328066188⟩,
  ⟨109, 76, 8, 334680199941382779427446386383384⟩,
  ⟨157, 28, 8, 53174822995961765272507214806307966231324477858⟩,
  ⟨157, 129, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨181, 19, 8, 1181968988600877976559224135538290773363286860607593012⟩,
  ⟨181, 162, 8, 881736928058376413313606277782890782603012830373630020⟩,
  ⟨193, 81, 8, 654379147541578283835278772468322960160241981367716637753⟩,
  ⟨193, 112, 8, 858209619129711789234523272956767833506519932886344543717⟩,
  ⟨229, 107, 7, 94998317211938514321145607129288124593730455781702266288251519158709⟩]

def l29_6 : List (Nat × Nat) := []

theorem a29_6 : (g29_6).all (G33.approved 29 6 11) = true := by decide +kernel

theorem s29_6_0 : G33.spanB (G33.checked g29_6 l29_6) 0 128 = true := by decide +kernel

theorem s29_6_128 : G33.spanB (G33.checked g29_6 l29_6) 128 128 = true := by decide +kernel

theorem s29_6_256 : G33.spanB (G33.checked g29_6 l29_6) 256 128 = true := by decide +kernel

theorem s29_6_384 : G33.spanB (G33.checked g29_6 l29_6) 384 128 = true := by decide +kernel

theorem s29_6_512 : G33.spanB (G33.checked g29_6 l29_6) 512 128 = true := by decide +kernel

theorem s29_6_640 : G33.spanB (G33.checked g29_6 l29_6) 640 128 = true := by decide +kernel

theorem s29_6_768 : G33.spanB (G33.checked g29_6 l29_6) 768 128 = true := by decide +kernel

theorem s29_6_896 : G33.spanB (G33.checked g29_6 l29_6) 896 128 = true := by decide +kernel

theorem s29_6_1024 : G33.spanB (G33.checked g29_6 l29_6) 1024 128 = true := by decide +kernel

theorem s29_6_1152 : G33.spanB (G33.checked g29_6 l29_6) 1152 128 = true := by decide +kernel

theorem s29_6_1280 : G33.spanB (G33.checked g29_6 l29_6) 1280 128 = true := by decide +kernel

theorem s29_6_1408 : G33.spanB (G33.checked g29_6 l29_6) 1408 128 = true := by decide +kernel

theorem s29_6_1536 : G33.spanB (G33.checked g29_6 l29_6) 1536 128 = true := by decide +kernel

theorem e29_6 : ∀ j, j < 1664 → G33.checked g29_6 l29_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_6_1408 (by omega) (by omega)
  exact G33.readSpan s29_6_1536 (by omega) (by omega)

theorem shut29_6 : G33.Shut 11 (29, 6) :=
  G33.finish (G33.packCert g29_6 a29_6 e29_6) (by
    intro t ht
    simp [l29_6] at ht)

def g29_7 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 73358778790⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 1373745221078200328⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 5368146953049295984401⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 63525885665597530656773505342⟩,
  ⟨97, 75, 9, 120985367535822317944806848523⟩,
  ⟨109, 33, 8, 83707049769393075452886712715816⟩,
  ⟨109, 76, 8, 111802857565338404018058686931137⟩,
  ⟨157, 28, 8, 50048737388294817614183442593198515292271065878⟩,
  ⟨157, 129, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨181, 19, 8, 901034879407239590086979665993215722649419920197681249⟩,
  ⟨181, 162, 8, 2924717492003509746982350365457477436728738222539416860⟩,
  ⟨193, 81, 8, 245991774386361312126891803171606780078417923834562268176⟩,
  ⟨193, 112, 8, 1823685852980184039282742025068184944608593948897349656592⟩,
  ⟨229, 107, 7, 67537351071873675108216951579440985108189736619268668200671389207200⟩]

def l29_7 : List (Nat × Nat) := []

theorem a29_7 : (g29_7).all (G33.approved 29 7 11) = true := by decide +kernel

theorem s29_7_0 : G33.spanB (G33.checked g29_7 l29_7) 0 128 = true := by decide +kernel

theorem s29_7_128 : G33.spanB (G33.checked g29_7 l29_7) 128 128 = true := by decide +kernel

theorem s29_7_256 : G33.spanB (G33.checked g29_7 l29_7) 256 128 = true := by decide +kernel

theorem s29_7_384 : G33.spanB (G33.checked g29_7 l29_7) 384 128 = true := by decide +kernel

theorem s29_7_512 : G33.spanB (G33.checked g29_7 l29_7) 512 128 = true := by decide +kernel

theorem s29_7_640 : G33.spanB (G33.checked g29_7 l29_7) 640 128 = true := by decide +kernel

theorem s29_7_768 : G33.spanB (G33.checked g29_7 l29_7) 768 128 = true := by decide +kernel

theorem s29_7_896 : G33.spanB (G33.checked g29_7 l29_7) 896 128 = true := by decide +kernel

theorem s29_7_1024 : G33.spanB (G33.checked g29_7 l29_7) 1024 128 = true := by decide +kernel

theorem s29_7_1152 : G33.spanB (G33.checked g29_7 l29_7) 1152 128 = true := by decide +kernel

theorem s29_7_1280 : G33.spanB (G33.checked g29_7 l29_7) 1280 128 = true := by decide +kernel

theorem s29_7_1408 : G33.spanB (G33.checked g29_7 l29_7) 1408 128 = true := by decide +kernel

theorem s29_7_1536 : G33.spanB (G33.checked g29_7 l29_7) 1536 128 = true := by decide +kernel

theorem e29_7 : ∀ j, j < 1664 → G33.checked g29_7 l29_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_7_1408 (by omega) (by omega)
  exact G33.readSpan s29_7_1536 (by omega) (by omega)

theorem shut29_7 : G33.Shut 11 (29, 7) :=
  G33.finish (G33.packCert g29_7 a29_7 e29_7) (by
    intro t ht
    simp [l29_7] at ht)

def g29_8 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 7683623140011668966528⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 154123879919147898556244495052⟩,
  ⟨97, 75, 9, 79315319644837829467618476325⟩,
  ⟨109, 33, 8, 41298085917313206044390311734685⟩,
  ⟨109, 76, 8, 492571086474707018172565221574881⟩,
  ⟨157, 28, 8, 29640512005498096571859009953190306038293761034⟩,
  ⟨157, 129, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨181, 19, 8, 1712091608798303891525049635445134136024765850412646883⟩,
  ⟨181, 162, 8, 288109973656052596503399839765753092916960432958286476⟩,
  ⟨193, 81, 8, 11003707437482022211095715454161347508715364961474752070664⟩,
  ⟨193, 112, 8, 934783089796685111699066986098068663117160417669419140168⟩,
  ⟨229, 107, 7, 62347654216266629043363756076642908819792553792071677658599644333578⟩,
  ⟨229, 122, 7, 539463046919940341877736909236024145852756375453152102450956021269192⟩,
  ⟨241, 64, 7, 1352855459563270822600329232491971520897369984883842433199427801263508050⟩,
  ⟨241, 177, 7, 2236311780540700725271093744342379359538183608637154474375934260235233813⟩]

def l29_8 : List (Nat × Nat) := []

theorem a29_8 : (g29_8).all (G33.approved 29 8 11) = true := by decide +kernel

theorem s29_8_0 : G33.spanB (G33.checked g29_8 l29_8) 0 128 = true := by decide +kernel

theorem s29_8_128 : G33.spanB (G33.checked g29_8 l29_8) 128 128 = true := by decide +kernel

theorem s29_8_256 : G33.spanB (G33.checked g29_8 l29_8) 256 128 = true := by decide +kernel

theorem s29_8_384 : G33.spanB (G33.checked g29_8 l29_8) 384 128 = true := by decide +kernel

theorem s29_8_512 : G33.spanB (G33.checked g29_8 l29_8) 512 128 = true := by decide +kernel

theorem s29_8_640 : G33.spanB (G33.checked g29_8 l29_8) 640 128 = true := by decide +kernel

theorem s29_8_768 : G33.spanB (G33.checked g29_8 l29_8) 768 128 = true := by decide +kernel

theorem s29_8_896 : G33.spanB (G33.checked g29_8 l29_8) 896 128 = true := by decide +kernel

theorem s29_8_1024 : G33.spanB (G33.checked g29_8 l29_8) 1024 128 = true := by decide +kernel

theorem s29_8_1152 : G33.spanB (G33.checked g29_8 l29_8) 1152 128 = true := by decide +kernel

theorem s29_8_1280 : G33.spanB (G33.checked g29_8 l29_8) 1280 128 = true := by decide +kernel

theorem s29_8_1408 : G33.spanB (G33.checked g29_8 l29_8) 1408 128 = true := by decide +kernel

theorem s29_8_1536 : G33.spanB (G33.checked g29_8 l29_8) 1536 128 = true := by decide +kernel

theorem e29_8 : ∀ j, j < 1664 → G33.checked g29_8 l29_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_8_1408 (by omega) (by omega)
  exact G33.readSpan s29_8_1536 (by omega) (by omega)

theorem shut29_8 : G33.Shut 11 (29, 8) :=
  G33.finish (G33.packCert g29_8 a29_8 e29_8) (by
    intro t ht
    simp [l29_8] at ht)

def g29_9 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 61976545553843485344011956227⟩,
  ⟨97, 75, 9, 35049380573128481008218290248⟩,
  ⟨109, 33, 8, 325431805614663872524353641168967⟩,
  ⟨109, 76, 8, 187874816465361356768785197302114⟩,
  ⟨157, 28, 8, 86672544322805049545506290753727260758884246066⟩,
  ⟨157, 129, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨181, 19, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨181, 162, 8, 1916944110017549651368249934533729104789167819272340144⟩,
  ⟨193, 81, 8, 4807869625545983342390723997555647839594174782314836394547⟩,
  ⟨193, 112, 8, 10715739478188679752343020229997419001481653413224565851145⟩,
  ⟨229, 107, 7, 10786386548609643424964226250674818635788894265936495025013611657840⟩,
  ⟨229, 122, 7, 297667661463054452760952140929686375124248550514049547668258669675398⟩]

def l29_9 : List (Nat × Nat) := []

theorem a29_9 : (g29_9).all (G33.approved 29 9 11) = true := by decide +kernel

theorem s29_9_0 : G33.spanB (G33.checked g29_9 l29_9) 0 128 = true := by decide +kernel

theorem s29_9_128 : G33.spanB (G33.checked g29_9 l29_9) 128 128 = true := by decide +kernel

theorem s29_9_256 : G33.spanB (G33.checked g29_9 l29_9) 256 128 = true := by decide +kernel

theorem s29_9_384 : G33.spanB (G33.checked g29_9 l29_9) 384 128 = true := by decide +kernel

theorem s29_9_512 : G33.spanB (G33.checked g29_9 l29_9) 512 128 = true := by decide +kernel

theorem s29_9_640 : G33.spanB (G33.checked g29_9 l29_9) 640 128 = true := by decide +kernel

theorem s29_9_768 : G33.spanB (G33.checked g29_9 l29_9) 768 128 = true := by decide +kernel

theorem s29_9_896 : G33.spanB (G33.checked g29_9 l29_9) 896 128 = true := by decide +kernel

theorem s29_9_1024 : G33.spanB (G33.checked g29_9 l29_9) 1024 128 = true := by decide +kernel

theorem s29_9_1152 : G33.spanB (G33.checked g29_9 l29_9) 1152 128 = true := by decide +kernel

theorem s29_9_1280 : G33.spanB (G33.checked g29_9 l29_9) 1280 128 = true := by decide +kernel

theorem s29_9_1408 : G33.spanB (G33.checked g29_9 l29_9) 1408 128 = true := by decide +kernel

theorem s29_9_1536 : G33.spanB (G33.checked g29_9 l29_9) 1536 128 = true := by decide +kernel

theorem e29_9 : ∀ j, j < 1664 → G33.checked g29_9 l29_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_9_1408 (by omega) (by omega)
  exact G33.readSpan s29_9_1536 (by omega) (by omega)

theorem shut29_9 : G33.Shut 11 (29, 9) :=
  G33.finish (G33.packCert g29_9 a29_9 e29_9) (by
    intro t ht
    simp [l29_9] at ht)

def g29_10 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 2359979832649184347942887687⟩,
  ⟨97, 75, 9, 16596799681247298847411634304⟩,
  ⟨109, 33, 8, 474933490997117932069542332539581⟩,
  ⟨109, 76, 8, 163452713362502187848955859767878⟩,
  ⟨157, 28, 8, 17171760983789924414197347742219294884913602590⟩,
  ⟨157, 129, 8, 1439584970372340697326680165250308280678257546⟩,
  ⟨181, 19, 8, 1061875330676870294448436695884624042578778707894286988⟩,
  ⟨181, 162, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨193, 81, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨193, 112, 8, 258520363209403925579712897537798769562432418891513856199⟩,
  ⟨229, 107, 7, 225249844535098168494849096879573151548167622488919926099825161980812⟩,
  ⟨229, 122, 7, 64510662997231620292879950488629528283803947356620009173500663687169⟩,
  ⟨241, 64, 7, 721438390137720572511971151406966103612429391869753487407681504603083786⟩,
  ⟨241, 177, 7, 180308255006545630407253705873573079379697322425890311759285302677833010⟩]

def l29_10 : List (Nat × Nat) := []

theorem a29_10 : (g29_10).all (G33.approved 29 10 11) = true := by decide +kernel

theorem s29_10_0 : G33.spanB (G33.checked g29_10 l29_10) 0 128 = true := by decide +kernel

theorem s29_10_128 : G33.spanB (G33.checked g29_10 l29_10) 128 128 = true := by decide +kernel

theorem s29_10_256 : G33.spanB (G33.checked g29_10 l29_10) 256 128 = true := by decide +kernel

theorem s29_10_384 : G33.spanB (G33.checked g29_10 l29_10) 384 128 = true := by decide +kernel

theorem s29_10_512 : G33.spanB (G33.checked g29_10 l29_10) 512 128 = true := by decide +kernel

theorem s29_10_640 : G33.spanB (G33.checked g29_10 l29_10) 640 128 = true := by decide +kernel

theorem s29_10_768 : G33.spanB (G33.checked g29_10 l29_10) 768 128 = true := by decide +kernel

theorem s29_10_896 : G33.spanB (G33.checked g29_10 l29_10) 896 128 = true := by decide +kernel

theorem s29_10_1024 : G33.spanB (G33.checked g29_10 l29_10) 1024 128 = true := by decide +kernel

theorem s29_10_1152 : G33.spanB (G33.checked g29_10 l29_10) 1152 128 = true := by decide +kernel

theorem s29_10_1280 : G33.spanB (G33.checked g29_10 l29_10) 1280 128 = true := by decide +kernel

theorem s29_10_1408 : G33.spanB (G33.checked g29_10 l29_10) 1408 128 = true := by decide +kernel

theorem s29_10_1536 : G33.spanB (G33.checked g29_10 l29_10) 1536 128 = true := by decide +kernel

theorem e29_10 : ∀ j, j < 1664 → G33.checked g29_10 l29_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_10_1408 (by omega) (by omega)
  exact G33.readSpan s29_10_1536 (by omega) (by omega)

theorem shut29_10 : G33.Shut 11 (29, 10) :=
  G33.finish (G33.packCert g29_10 a29_10 e29_10) (by
    intro t ht
    simp [l29_10] at ht)

def g29_11 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 71613566275⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 15233665989302943319289233425⟩,
  ⟨97, 75, 9, 93477966942722785361774511201⟩,
  ⟨109, 33, 8, 609428635648191612111003468475776⟩,
  ⟨109, 76, 8, 399766045253557673627454167059488⟩,
  ⟨157, 28, 8, 69138146639136521150107590202821269607917376525⟩,
  ⟨157, 129, 8, 34361209341847682697703571090245265348172481838⟩,
  ⟨181, 19, 8, 384456957443903258405822388134468997973234874999180854⟩,
  ⟨181, 162, 8, 180536543744806519700983700520703367714032230401641415⟩,
  ⟨193, 81, 8, 11801772900886955882023848948425137396746428377867830493218⟩,
  ⟨193, 112, 8, 8704798003823829136476112882801320271732530804591205570816⟩,
  ⟨229, 107, 7, 40657153920533590015072657051390273986769409273098562350308957332011⟩]

def l29_11 : List (Nat × Nat) := []

theorem a29_11 : (g29_11).all (G33.approved 29 11 11) = true := by decide +kernel

theorem s29_11_0 : G33.spanB (G33.checked g29_11 l29_11) 0 128 = true := by decide +kernel

theorem s29_11_128 : G33.spanB (G33.checked g29_11 l29_11) 128 128 = true := by decide +kernel

theorem s29_11_256 : G33.spanB (G33.checked g29_11 l29_11) 256 128 = true := by decide +kernel

theorem s29_11_384 : G33.spanB (G33.checked g29_11 l29_11) 384 128 = true := by decide +kernel

theorem s29_11_512 : G33.spanB (G33.checked g29_11 l29_11) 512 128 = true := by decide +kernel

theorem s29_11_640 : G33.spanB (G33.checked g29_11 l29_11) 640 128 = true := by decide +kernel

theorem s29_11_768 : G33.spanB (G33.checked g29_11 l29_11) 768 128 = true := by decide +kernel

theorem s29_11_896 : G33.spanB (G33.checked g29_11 l29_11) 896 128 = true := by decide +kernel

theorem s29_11_1024 : G33.spanB (G33.checked g29_11 l29_11) 1024 128 = true := by decide +kernel

theorem s29_11_1152 : G33.spanB (G33.checked g29_11 l29_11) 1152 128 = true := by decide +kernel

theorem s29_11_1280 : G33.spanB (G33.checked g29_11 l29_11) 1280 128 = true := by decide +kernel

theorem s29_11_1408 : G33.spanB (G33.checked g29_11 l29_11) 1408 128 = true := by decide +kernel

theorem s29_11_1536 : G33.spanB (G33.checked g29_11 l29_11) 1536 128 = true := by decide +kernel

theorem e29_11 : ∀ j, j < 1664 → G33.checked g29_11 l29_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_11_1408 (by omega) (by omega)
  exact G33.readSpan s29_11_1536 (by omega) (by omega)

theorem shut29_11 : G33.Shut 11 (29, 11) :=
  G33.finish (G33.packCert g29_11 a29_11 e29_11) (by
    intro t ht
    simp [l29_11] at ht)

def g29_12 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 81817274408584801207200017408⟩,
  ⟨97, 75, 9, 23095471614564292570321533980⟩,
  ⟨109, 33, 8, 16642257227175271927845246105698⟩,
  ⟨109, 76, 8, 367085213334742642329431117510800⟩,
  ⟨157, 28, 8, 60594959039757944029283750801999348676381721154⟩,
  ⟨157, 129, 8, 11685957994303785874230848384937286891078356001⟩,
  ⟨181, 19, 8, 791703236163664543256656357486876113395961156621305860⟩,
  ⟨181, 162, 8, 670841626175555533562299014446590562446965996597289144⟩,
  ⟨193, 81, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨193, 112, 8, 393157335111704125278494496944730969740655880252040472138⟩,
  ⟨229, 107, 7, 567995803460018332302109459604019876440154199008726559794298148229217⟩,
  ⟨229, 122, 7, 338054414611422788311890752505170416447840760219001028415649354224604⟩,
  ⟨241, 64, 7, 2242054887199383839212733894170351296057762571506176940417282002063170778⟩]

def l29_12 : List (Nat × Nat) := []

theorem a29_12 : (g29_12).all (G33.approved 29 12 11) = true := by decide +kernel

theorem s29_12_0 : G33.spanB (G33.checked g29_12 l29_12) 0 128 = true := by decide +kernel

theorem s29_12_128 : G33.spanB (G33.checked g29_12 l29_12) 128 128 = true := by decide +kernel

theorem s29_12_256 : G33.spanB (G33.checked g29_12 l29_12) 256 128 = true := by decide +kernel

theorem s29_12_384 : G33.spanB (G33.checked g29_12 l29_12) 384 128 = true := by decide +kernel

theorem s29_12_512 : G33.spanB (G33.checked g29_12 l29_12) 512 128 = true := by decide +kernel

theorem s29_12_640 : G33.spanB (G33.checked g29_12 l29_12) 640 128 = true := by decide +kernel

theorem s29_12_768 : G33.spanB (G33.checked g29_12 l29_12) 768 128 = true := by decide +kernel

theorem s29_12_896 : G33.spanB (G33.checked g29_12 l29_12) 896 128 = true := by decide +kernel

theorem s29_12_1024 : G33.spanB (G33.checked g29_12 l29_12) 1024 128 = true := by decide +kernel

theorem s29_12_1152 : G33.spanB (G33.checked g29_12 l29_12) 1152 128 = true := by decide +kernel

theorem s29_12_1280 : G33.spanB (G33.checked g29_12 l29_12) 1280 128 = true := by decide +kernel

theorem s29_12_1408 : G33.spanB (G33.checked g29_12 l29_12) 1408 128 = true := by decide +kernel

theorem s29_12_1536 : G33.spanB (G33.checked g29_12 l29_12) 1536 128 = true := by decide +kernel

theorem e29_12 : ∀ j, j < 1664 → G33.checked g29_12 l29_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s29_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s29_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s29_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s29_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s29_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s29_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s29_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s29_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s29_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s29_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s29_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s29_12_1408 (by omega) (by omega)
  exact G33.readSpan s29_12_1536 (by omega) (by omega)

theorem shut29_12 : G33.Shut 11 (29, 12) :=
  G33.finish (G33.packCert g29_12 a29_12 e29_12) (by
    intro t ht
    simp [l29_12] at ht)

end QEG
