import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 20+12i, 20+13i, 20+14i, 20+15i, 20+16i, 20+17i, 20+18i, 20+19i, 20+20i, 21+0i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g20_12 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 115219480978931831999397234234⟩,
  ⟨97, 75, 9, 79315319644837829467618476325⟩,
  ⟨109, 33, 8, 123608119730747906220096810254536⟩,
  ⟨109, 76, 8, 123499867617806487766967459545154⟩,
  ⟨157, 28, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨157, 129, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨181, 19, 8, 792656869650801159014918406788535405735651126255093379⟩,
  ⟨181, 162, 8, 160251159916463348385449022725281731833345705632204099⟩,
  ⟨193, 81, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨193, 112, 8, 10005233026723910256037644117493686512689491044643638632865⟩]

def l20_12 : List (Nat × Nat) := []

theorem a20_12 : (g20_12).all (G33.approved 20 12 11) = true := by decide +kernel

theorem s20_12_0 : G33.spanB (G33.checked g20_12 l20_12) 0 128 = true := by decide +kernel

theorem s20_12_128 : G33.spanB (G33.checked g20_12 l20_12) 128 128 = true := by decide +kernel

theorem s20_12_256 : G33.spanB (G33.checked g20_12 l20_12) 256 128 = true := by decide +kernel

theorem s20_12_384 : G33.spanB (G33.checked g20_12 l20_12) 384 128 = true := by decide +kernel

theorem s20_12_512 : G33.spanB (G33.checked g20_12 l20_12) 512 128 = true := by decide +kernel

theorem s20_12_640 : G33.spanB (G33.checked g20_12 l20_12) 640 128 = true := by decide +kernel

theorem s20_12_768 : G33.spanB (G33.checked g20_12 l20_12) 768 128 = true := by decide +kernel

theorem s20_12_896 : G33.spanB (G33.checked g20_12 l20_12) 896 128 = true := by decide +kernel

theorem s20_12_1024 : G33.spanB (G33.checked g20_12 l20_12) 1024 128 = true := by decide +kernel

theorem s20_12_1152 : G33.spanB (G33.checked g20_12 l20_12) 1152 128 = true := by decide +kernel

theorem s20_12_1280 : G33.spanB (G33.checked g20_12 l20_12) 1280 128 = true := by decide +kernel

theorem s20_12_1408 : G33.spanB (G33.checked g20_12 l20_12) 1408 128 = true := by decide +kernel

theorem s20_12_1536 : G33.spanB (G33.checked g20_12 l20_12) 1536 128 = true := by decide +kernel

theorem e20_12 : ∀ j, j < 1664 → G33.checked g20_12 l20_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_12_1408 (by omega) (by omega)
  exact G33.readSpan s20_12_1536 (by omega) (by omega)

theorem shut20_12 : G33.Shut 11 (20, 12) :=
  G33.finish (G33.packCert g20_12 a20_12 e20_12) (by
    intro t ht
    simp [l20_12] at ht)

def g20_13 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 667438373662504325570⟩,
  ⟨97, 22, 9, 107866702104070013240786084138⟩,
  ⟨97, 75, 9, 35049380573128481008218290248⟩,
  ⟨109, 33, 8, 507080199585290615445975003562138⟩,
  ⟨109, 76, 8, 490633186908719840535977849264373⟩,
  ⟨157, 28, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨157, 129, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨181, 19, 8, 506970078174406243482909144799931333489398697341207061⟩,
  ⟨181, 162, 8, 3188564218646326806433703805402972849023969512523777⟩,
  ⟨193, 81, 8, 1232180427019142599926752727194498273762498456306379444608⟩,
  ⟨193, 112, 8, 5153803457675287447737321137112176257509481340622493240729⟩,
  ⟨229, 107, 7, 838816553374552030313586276807628181236154495292307358247940542967664⟩,
  ⟨229, 122, 7, 14476893883318961303402045863464989215882643572002659028970740733200⟩,
  ⟨241, 64, 7, 2115560741783221046685438778923975045202360102697043064110478979950973280⟩]

def l20_13 : List (Nat × Nat) := []

theorem a20_13 : (g20_13).all (G33.approved 20 13 11) = true := by decide +kernel

theorem s20_13_0 : G33.spanB (G33.checked g20_13 l20_13) 0 128 = true := by decide +kernel

theorem s20_13_128 : G33.spanB (G33.checked g20_13 l20_13) 128 128 = true := by decide +kernel

theorem s20_13_256 : G33.spanB (G33.checked g20_13 l20_13) 256 128 = true := by decide +kernel

theorem s20_13_384 : G33.spanB (G33.checked g20_13 l20_13) 384 128 = true := by decide +kernel

theorem s20_13_512 : G33.spanB (G33.checked g20_13 l20_13) 512 128 = true := by decide +kernel

theorem s20_13_640 : G33.spanB (G33.checked g20_13 l20_13) 640 128 = true := by decide +kernel

theorem s20_13_768 : G33.spanB (G33.checked g20_13 l20_13) 768 128 = true := by decide +kernel

theorem s20_13_896 : G33.spanB (G33.checked g20_13 l20_13) 896 128 = true := by decide +kernel

theorem s20_13_1024 : G33.spanB (G33.checked g20_13 l20_13) 1024 128 = true := by decide +kernel

theorem s20_13_1152 : G33.spanB (G33.checked g20_13 l20_13) 1152 128 = true := by decide +kernel

theorem s20_13_1280 : G33.spanB (G33.checked g20_13 l20_13) 1280 128 = true := by decide +kernel

theorem s20_13_1408 : G33.spanB (G33.checked g20_13 l20_13) 1408 128 = true := by decide +kernel

theorem s20_13_1536 : G33.spanB (G33.checked g20_13 l20_13) 1536 128 = true := by decide +kernel

theorem e20_13 : ∀ j, j < 1664 → G33.checked g20_13 l20_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_13_1408 (by omega) (by omega)
  exact G33.readSpan s20_13_1536 (by omega) (by omega)

theorem shut20_13 : G33.Shut 11 (20, 13) :=
  G33.finish (G33.packCert g20_13 a20_13 e20_13) (by
    intro t ht
    simp [l20_13] at ht)

def g20_14 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 1372442859284095565859⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 16596799681247298847411634304⟩,
  ⟨109, 33, 8, 53917327995385081034756955817927⟩,
  ⟨109, 76, 8, 397979161447889630890724368319836⟩,
  ⟨157, 28, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨157, 129, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨181, 19, 8, 767752950287523663504341754798947719317612423532513412⟩,
  ⟨181, 162, 8, 1158795421068769613125223146287120717725217186778338480⟩,
  ⟨193, 81, 8, 6674145292680743567220549664748869080793366556001518840086⟩,
  ⟨193, 112, 8, 4660031997586570448239803460767579618078884057451796530448⟩,
  ⟨229, 107, 7, 695087519474218929574257656525004755293214947201027745232517856543634⟩]

def l20_14 : List (Nat × Nat) := []

theorem a20_14 : (g20_14).all (G33.approved 20 14 11) = true := by decide +kernel

theorem s20_14_0 : G33.spanB (G33.checked g20_14 l20_14) 0 128 = true := by decide +kernel

theorem s20_14_128 : G33.spanB (G33.checked g20_14 l20_14) 128 128 = true := by decide +kernel

theorem s20_14_256 : G33.spanB (G33.checked g20_14 l20_14) 256 128 = true := by decide +kernel

theorem s20_14_384 : G33.spanB (G33.checked g20_14 l20_14) 384 128 = true := by decide +kernel

theorem s20_14_512 : G33.spanB (G33.checked g20_14 l20_14) 512 128 = true := by decide +kernel

theorem s20_14_640 : G33.spanB (G33.checked g20_14 l20_14) 640 128 = true := by decide +kernel

theorem s20_14_768 : G33.spanB (G33.checked g20_14 l20_14) 768 128 = true := by decide +kernel

theorem s20_14_896 : G33.spanB (G33.checked g20_14 l20_14) 896 128 = true := by decide +kernel

theorem s20_14_1024 : G33.spanB (G33.checked g20_14 l20_14) 1024 128 = true := by decide +kernel

theorem s20_14_1152 : G33.spanB (G33.checked g20_14 l20_14) 1152 128 = true := by decide +kernel

theorem s20_14_1280 : G33.spanB (G33.checked g20_14 l20_14) 1280 128 = true := by decide +kernel

theorem s20_14_1408 : G33.spanB (G33.checked g20_14 l20_14) 1408 128 = true := by decide +kernel

theorem s20_14_1536 : G33.spanB (G33.checked g20_14 l20_14) 1536 128 = true := by decide +kernel

theorem e20_14 : ∀ j, j < 1664 → G33.checked g20_14 l20_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_14_1408 (by omega) (by omega)
  exact G33.readSpan s20_14_1536 (by omega) (by omega)

theorem shut20_14 : G33.Shut 11 (20, 14) :=
  G33.finish (G33.packCert g20_14 a20_14 e20_14) (by
    intro t ht
    simp [l20_14] at ht)

def g20_15 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 907479021627943821580⟩,
  ⟨97, 22, 9, 61987166462953948351398789252⟩,
  ⟨97, 75, 9, 93477966942722785361774511201⟩,
  ⟨109, 33, 8, 81545745394770704942985676412180⟩,
  ⟨109, 76, 8, 270488834809631834163268087287172⟩,
  ⟨157, 28, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨157, 129, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨181, 19, 8, 2596627427917926126191489938616430316064709771383697416⟩,
  ⟨181, 162, 8, 1700130745766782979827465693898665460963234609719689474⟩,
  ⟨193, 81, 8, 1037627094374281382588857057801224379815805964908916969098⟩,
  ⟨193, 112, 8, 6338912787600592972544766439704584156109605215977970110988⟩,
  ⟨229, 107, 7, 365701587617325629158231372284886802531871389952559434746914303684695⟩,
  ⟨229, 122, 7, 658909837936283398062305801922669233942138299987431411351379699586100⟩]

def l20_15 : List (Nat × Nat) := []

theorem a20_15 : (g20_15).all (G33.approved 20 15 11) = true := by decide +kernel

theorem s20_15_0 : G33.spanB (G33.checked g20_15 l20_15) 0 128 = true := by decide +kernel

theorem s20_15_128 : G33.spanB (G33.checked g20_15 l20_15) 128 128 = true := by decide +kernel

theorem s20_15_256 : G33.spanB (G33.checked g20_15 l20_15) 256 128 = true := by decide +kernel

theorem s20_15_384 : G33.spanB (G33.checked g20_15 l20_15) 384 128 = true := by decide +kernel

theorem s20_15_512 : G33.spanB (G33.checked g20_15 l20_15) 512 128 = true := by decide +kernel

theorem s20_15_640 : G33.spanB (G33.checked g20_15 l20_15) 640 128 = true := by decide +kernel

theorem s20_15_768 : G33.spanB (G33.checked g20_15 l20_15) 768 128 = true := by decide +kernel

theorem s20_15_896 : G33.spanB (G33.checked g20_15 l20_15) 896 128 = true := by decide +kernel

theorem s20_15_1024 : G33.spanB (G33.checked g20_15 l20_15) 1024 128 = true := by decide +kernel

theorem s20_15_1152 : G33.spanB (G33.checked g20_15 l20_15) 1152 128 = true := by decide +kernel

theorem s20_15_1280 : G33.spanB (G33.checked g20_15 l20_15) 1280 128 = true := by decide +kernel

theorem s20_15_1408 : G33.spanB (G33.checked g20_15 l20_15) 1408 128 = true := by decide +kernel

theorem s20_15_1536 : G33.spanB (G33.checked g20_15 l20_15) 1536 128 = true := by decide +kernel

theorem e20_15 : ∀ j, j < 1664 → G33.checked g20_15 l20_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_15_1408 (by omega) (by omega)
  exact G33.readSpan s20_15_1536 (by omega) (by omega)

theorem shut20_15 : G33.Shut 11 (20, 15) :=
  G33.finish (G33.packCert g20_15 a20_15 e20_15) (by
    intro t ht
    simp [l20_15] at ht)

def g20_16 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 7683623140011668966528⟩,
  ⟨97, 22, 9, 28359098631189663360118506112⟩,
  ⟨97, 75, 9, 23095471614564292570321533980⟩,
  ⟨109, 33, 8, 494393338786247387250052802699648⟩,
  ⟨109, 76, 8, 81867544214124593263320411220676⟩,
  ⟨157, 28, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨157, 129, 8, 23204014623795759141099959413844691119387971728⟩,
  ⟨181, 19, 8, 1181968988600877976559224135538290773363286860607593012⟩,
  ⟨181, 162, 8, 2601254186956860402887215017921013918381479510986104904⟩,
  ⟨193, 81, 8, 6880306351445335633489567732097115571545829696893231436819⟩,
  ⟨193, 112, 8, 3141898553476556515127198247949534283623563914411191968104⟩,
  ⟨229, 107, 7, 269917077579150097967630743199110687686335212344029570237657292671216⟩,
  ⟨229, 122, 7, 129749697030043873392006418505513825911323235099478220105931440541706⟩]

def l20_16 : List (Nat × Nat) := []

theorem a20_16 : (g20_16).all (G33.approved 20 16 11) = true := by decide +kernel

theorem s20_16_0 : G33.spanB (G33.checked g20_16 l20_16) 0 128 = true := by decide +kernel

theorem s20_16_128 : G33.spanB (G33.checked g20_16 l20_16) 128 128 = true := by decide +kernel

theorem s20_16_256 : G33.spanB (G33.checked g20_16 l20_16) 256 128 = true := by decide +kernel

theorem s20_16_384 : G33.spanB (G33.checked g20_16 l20_16) 384 128 = true := by decide +kernel

theorem s20_16_512 : G33.spanB (G33.checked g20_16 l20_16) 512 128 = true := by decide +kernel

theorem s20_16_640 : G33.spanB (G33.checked g20_16 l20_16) 640 128 = true := by decide +kernel

theorem s20_16_768 : G33.spanB (G33.checked g20_16 l20_16) 768 128 = true := by decide +kernel

theorem s20_16_896 : G33.spanB (G33.checked g20_16 l20_16) 896 128 = true := by decide +kernel

theorem s20_16_1024 : G33.spanB (G33.checked g20_16 l20_16) 1024 128 = true := by decide +kernel

theorem s20_16_1152 : G33.spanB (G33.checked g20_16 l20_16) 1152 128 = true := by decide +kernel

theorem s20_16_1280 : G33.spanB (G33.checked g20_16 l20_16) 1280 128 = true := by decide +kernel

theorem s20_16_1408 : G33.spanB (G33.checked g20_16 l20_16) 1408 128 = true := by decide +kernel

theorem s20_16_1536 : G33.spanB (G33.checked g20_16 l20_16) 1536 128 = true := by decide +kernel

theorem e20_16 : ∀ j, j < 1664 → G33.checked g20_16 l20_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_16_1408 (by omega) (by omega)
  exact G33.readSpan s20_16_1536 (by omega) (by omega)

theorem shut20_16 : G33.Shut 11 (20, 16) :=
  G33.finish (G33.packCert g20_16 a20_16 e20_16) (by
    intro t ht
    simp [l20_16] at ht)

def g20_17 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 8875507814470579791106⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 22903857121004596615316605584⟩,
  ⟨97, 75, 9, 27859888209735410785096304649⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 204211217647823240795691923567627⟩,
  ⟨157, 28, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨157, 129, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨181, 19, 8, 901034879407239590086979665993215722649419920197681249⟩,
  ⟨181, 162, 8, 96085346683763343331007303114815000419006472619820037⟩,
  ⟨193, 81, 8, 3171029599364211455925636287838190543881065865899712512250⟩,
  ⟨193, 112, 8, 6510299407303118122357612304660779763599682284988173392976⟩,
  ⟨229, 107, 7, 278985503646529880821750344573190981785073712230586623067518209634346⟩,
  ⟨229, 122, 7, 173660953035342932718486548401956038110854655842880964765494331097252⟩]

def l20_17 : List (Nat × Nat) := []

theorem a20_17 : (g20_17).all (G33.approved 20 17 11) = true := by decide +kernel

theorem s20_17_0 : G33.spanB (G33.checked g20_17 l20_17) 0 128 = true := by decide +kernel

theorem s20_17_128 : G33.spanB (G33.checked g20_17 l20_17) 128 128 = true := by decide +kernel

theorem s20_17_256 : G33.spanB (G33.checked g20_17 l20_17) 256 128 = true := by decide +kernel

theorem s20_17_384 : G33.spanB (G33.checked g20_17 l20_17) 384 128 = true := by decide +kernel

theorem s20_17_512 : G33.spanB (G33.checked g20_17 l20_17) 512 128 = true := by decide +kernel

theorem s20_17_640 : G33.spanB (G33.checked g20_17 l20_17) 640 128 = true := by decide +kernel

theorem s20_17_768 : G33.spanB (G33.checked g20_17 l20_17) 768 128 = true := by decide +kernel

theorem s20_17_896 : G33.spanB (G33.checked g20_17 l20_17) 896 128 = true := by decide +kernel

theorem s20_17_1024 : G33.spanB (G33.checked g20_17 l20_17) 1024 128 = true := by decide +kernel

theorem s20_17_1152 : G33.spanB (G33.checked g20_17 l20_17) 1152 128 = true := by decide +kernel

theorem s20_17_1280 : G33.spanB (G33.checked g20_17 l20_17) 1280 128 = true := by decide +kernel

theorem s20_17_1408 : G33.spanB (G33.checked g20_17 l20_17) 1408 128 = true := by decide +kernel

theorem s20_17_1536 : G33.spanB (G33.checked g20_17 l20_17) 1536 128 = true := by decide +kernel

theorem e20_17 : ∀ j, j < 1664 → G33.checked g20_17 l20_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_17_1408 (by omega) (by omega)
  exact G33.readSpan s20_17_1536 (by omega) (by omega)

theorem shut20_17 : G33.Shut 11 (20, 17) :=
  G33.finish (G33.packCert g20_17 a20_17 e20_17) (by
    intro t ht
    simp [l20_17] at ht)

def g20_18 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 8414237359592412046628⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 99170617689733078878650162567⟩,
  ⟨97, 75, 9, 141787807687589006809764135553⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 276413441998823216785268488537662⟩,
  ⟨157, 28, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨157, 129, 8, 23272583777922335097446305992266140955360460960⟩,
  ⟨181, 19, 8, 1712091608798303891525049635445134136024765850412646883⟩,
  ⟨181, 162, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨193, 81, 8, 11389621291224863913093583352823996747248811578244497214528⟩,
  ⟨193, 112, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨229, 107, 7, 36389332265642869509554838214429481216018123856771367215563292419333⟩,
  ⟨229, 122, 7, 457842728312238039966228726743284153506576537105707636056295519974926⟩,
  ⟨241, 64, 7, 2215484235723601252816452578506226894358660246245050591328356177100997639⟩]

def l20_18 : List (Nat × Nat) := []

theorem a20_18 : (g20_18).all (G33.approved 20 18 11) = true := by decide +kernel

theorem s20_18_0 : G33.spanB (G33.checked g20_18 l20_18) 0 128 = true := by decide +kernel

theorem s20_18_128 : G33.spanB (G33.checked g20_18 l20_18) 128 128 = true := by decide +kernel

theorem s20_18_256 : G33.spanB (G33.checked g20_18 l20_18) 256 128 = true := by decide +kernel

theorem s20_18_384 : G33.spanB (G33.checked g20_18 l20_18) 384 128 = true := by decide +kernel

theorem s20_18_512 : G33.spanB (G33.checked g20_18 l20_18) 512 128 = true := by decide +kernel

theorem s20_18_640 : G33.spanB (G33.checked g20_18 l20_18) 640 128 = true := by decide +kernel

theorem s20_18_768 : G33.spanB (G33.checked g20_18 l20_18) 768 128 = true := by decide +kernel

theorem s20_18_896 : G33.spanB (G33.checked g20_18 l20_18) 896 128 = true := by decide +kernel

theorem s20_18_1024 : G33.spanB (G33.checked g20_18 l20_18) 1024 128 = true := by decide +kernel

theorem s20_18_1152 : G33.spanB (G33.checked g20_18 l20_18) 1152 128 = true := by decide +kernel

theorem s20_18_1280 : G33.spanB (G33.checked g20_18 l20_18) 1280 128 = true := by decide +kernel

theorem s20_18_1408 : G33.spanB (G33.checked g20_18 l20_18) 1408 128 = true := by decide +kernel

theorem s20_18_1536 : G33.spanB (G33.checked g20_18 l20_18) 1536 128 = true := by decide +kernel

theorem e20_18 : ∀ j, j < 1664 → G33.checked g20_18 l20_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_18_1408 (by omega) (by omega)
  exact G33.readSpan s20_18_1536 (by omega) (by omega)

theorem shut20_18 : G33.Shut 11 (20, 18) :=
  G33.finish (G33.packCert g20_18 a20_18 e20_18) (by
    intro t ht
    simp [l20_18] at ht)

def g20_19 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 8047464833799917815169⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 45187490644878707223118759939⟩,
  ⟨97, 75, 9, 39840244833388869272299676160⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 71052305476728445900742673697280⟩,
  ⟨157, 28, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨157, 129, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨181, 19, 8, 143704887524031969295313018832700063066410783286003109⟩,
  ⟨181, 162, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨193, 81, 8, 1582014490120227497338225325732374581429654938680126149496⟩,
  ⟨193, 112, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨229, 107, 7, 269616541851320114908734438940016737189024769043825502303693878915853⟩,
  ⟨229, 122, 7, 284873931877276649769627708380546774384153809079865737666132967248388⟩]

def l20_19 : List (Nat × Nat) := []

theorem a20_19 : (g20_19).all (G33.approved 20 19 11) = true := by decide +kernel

theorem s20_19_0 : G33.spanB (G33.checked g20_19 l20_19) 0 128 = true := by decide +kernel

theorem s20_19_128 : G33.spanB (G33.checked g20_19 l20_19) 128 128 = true := by decide +kernel

theorem s20_19_256 : G33.spanB (G33.checked g20_19 l20_19) 256 128 = true := by decide +kernel

theorem s20_19_384 : G33.spanB (G33.checked g20_19 l20_19) 384 128 = true := by decide +kernel

theorem s20_19_512 : G33.spanB (G33.checked g20_19 l20_19) 512 128 = true := by decide +kernel

theorem s20_19_640 : G33.spanB (G33.checked g20_19 l20_19) 640 128 = true := by decide +kernel

theorem s20_19_768 : G33.spanB (G33.checked g20_19 l20_19) 768 128 = true := by decide +kernel

theorem s20_19_896 : G33.spanB (G33.checked g20_19 l20_19) 896 128 = true := by decide +kernel

theorem s20_19_1024 : G33.spanB (G33.checked g20_19 l20_19) 1024 128 = true := by decide +kernel

theorem s20_19_1152 : G33.spanB (G33.checked g20_19 l20_19) 1152 128 = true := by decide +kernel

theorem s20_19_1280 : G33.spanB (G33.checked g20_19 l20_19) 1280 128 = true := by decide +kernel

theorem s20_19_1408 : G33.spanB (G33.checked g20_19 l20_19) 1408 128 = true := by decide +kernel

theorem s20_19_1536 : G33.spanB (G33.checked g20_19 l20_19) 1536 128 = true := by decide +kernel

theorem e20_19 : ∀ j, j < 1664 → G33.checked g20_19 l20_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_19_1408 (by omega) (by omega)
  exact G33.readSpan s20_19_1536 (by omega) (by omega)

theorem shut20_19 : G33.Shut 11 (20, 19) :=
  G33.finish (G33.packCert g20_19 a20_19 e20_19) (by
    intro t ht
    simp [l20_19] at ht)

def g20_20 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 1192342709014253619257⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 22418490548846215025273080376⟩,
  ⟨97, 75, 9, 139041359011524716689617854580⟩,
  ⟨109, 33, 8, 163452713362502187848955859767878⟩,
  ⟨109, 76, 8, 447813113775751045174121944125826⟩,
  ⟨157, 28, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨157, 129, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨181, 19, 8, 1061875330676870294448436695884624042578778707894286988⟩,
  ⟨181, 162, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨193, 81, 8, 3230704570291488601768335761619211888451203048303881093964⟩,
  ⟨193, 112, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨229, 107, 7, 472787770697231100331606079048634935648986251264411550421969673389696⟩,
  ⟨229, 122, 7, 784847465780376525846248837767138783034651273832676735348883271258504⟩]

def l20_20 : List (Nat × Nat) := []

theorem a20_20 : (g20_20).all (G33.approved 20 20 11) = true := by decide +kernel

theorem s20_20_0 : G33.spanB (G33.checked g20_20 l20_20) 0 128 = true := by decide +kernel

theorem s20_20_128 : G33.spanB (G33.checked g20_20 l20_20) 128 128 = true := by decide +kernel

theorem s20_20_256 : G33.spanB (G33.checked g20_20 l20_20) 256 128 = true := by decide +kernel

theorem s20_20_384 : G33.spanB (G33.checked g20_20 l20_20) 384 128 = true := by decide +kernel

theorem s20_20_512 : G33.spanB (G33.checked g20_20 l20_20) 512 128 = true := by decide +kernel

theorem s20_20_640 : G33.spanB (G33.checked g20_20 l20_20) 640 128 = true := by decide +kernel

theorem s20_20_768 : G33.spanB (G33.checked g20_20 l20_20) 768 128 = true := by decide +kernel

theorem s20_20_896 : G33.spanB (G33.checked g20_20 l20_20) 896 128 = true := by decide +kernel

theorem s20_20_1024 : G33.spanB (G33.checked g20_20 l20_20) 1024 128 = true := by decide +kernel

theorem s20_20_1152 : G33.spanB (G33.checked g20_20 l20_20) 1152 128 = true := by decide +kernel

theorem s20_20_1280 : G33.spanB (G33.checked g20_20 l20_20) 1280 128 = true := by decide +kernel

theorem s20_20_1408 : G33.spanB (G33.checked g20_20 l20_20) 1408 128 = true := by decide +kernel

theorem s20_20_1536 : G33.spanB (G33.checked g20_20 l20_20) 1536 128 = true := by decide +kernel

theorem e20_20 : ∀ j, j < 1664 → G33.checked g20_20 l20_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s20_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s20_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s20_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s20_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s20_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s20_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s20_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s20_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s20_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s20_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s20_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s20_20_1408 (by omega) (by omega)
  exact G33.readSpan s20_20_1536 (by omega) (by omega)

theorem shut20_20 : G33.Shut 11 (20, 20) :=
  G33.finish (G33.packCert g20_20 a20_20 e20_20) (by
    intro t ht
    simp [l20_20] at ht)

def g21_0 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1790210581310342348⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 45058142330897661074510271752⟩,
  ⟨97, 75, 9, 45058142330897661074510271752⟩,
  ⟨109, 33, 8, 409055011240080379586510135369760⟩,
  ⟨109, 76, 8, 409055011240080379586510135369760⟩,
  ⟨157, 28, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨157, 129, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨181, 19, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨181, 162, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨193, 81, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨193, 112, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨229, 107, 7, 1158589532862760707953884640169769562321691109481680492930398037063⟩,
  ⟨229, 122, 7, 1158589532862760707953884640169769562321691109481680492930398037063⟩,
  ⟨241, 64, 7, 1038498863859973990695284443918600910268488346032807589998983978132576701⟩,
  ⟨241, 177, 7, 1038498863859973990695284443918600910268488346032807589998983978132576701⟩,
  ⟨277, 60, 7, 134259541756179156368082484776776426730974113251430063280646976599059930742453964949⟩]

def l21_0 : List (Nat × Nat) := []

theorem a21_0 : (g21_0).all (G33.approved 21 0 11) = true := by decide +kernel

theorem s21_0_0 : G33.spanB (G33.checked g21_0 l21_0) 0 128 = true := by decide +kernel

theorem s21_0_128 : G33.spanB (G33.checked g21_0 l21_0) 128 128 = true := by decide +kernel

theorem s21_0_256 : G33.spanB (G33.checked g21_0 l21_0) 256 128 = true := by decide +kernel

theorem s21_0_384 : G33.spanB (G33.checked g21_0 l21_0) 384 128 = true := by decide +kernel

theorem s21_0_512 : G33.spanB (G33.checked g21_0 l21_0) 512 128 = true := by decide +kernel

theorem s21_0_640 : G33.spanB (G33.checked g21_0 l21_0) 640 128 = true := by decide +kernel

theorem s21_0_768 : G33.spanB (G33.checked g21_0 l21_0) 768 128 = true := by decide +kernel

theorem s21_0_896 : G33.spanB (G33.checked g21_0 l21_0) 896 128 = true := by decide +kernel

theorem s21_0_1024 : G33.spanB (G33.checked g21_0 l21_0) 1024 128 = true := by decide +kernel

theorem s21_0_1152 : G33.spanB (G33.checked g21_0 l21_0) 1152 128 = true := by decide +kernel

theorem s21_0_1280 : G33.spanB (G33.checked g21_0 l21_0) 1280 128 = true := by decide +kernel

theorem s21_0_1408 : G33.spanB (G33.checked g21_0 l21_0) 1408 128 = true := by decide +kernel

theorem s21_0_1536 : G33.spanB (G33.checked g21_0 l21_0) 1536 128 = true := by decide +kernel

theorem e21_0 : ∀ j, j < 1664 → G33.checked g21_0 l21_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s21_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s21_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s21_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s21_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s21_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s21_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s21_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s21_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s21_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s21_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s21_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s21_0_1408 (by omega) (by omega)
  exact G33.readSpan s21_0_1536 (by omega) (by omega)

theorem shut21_0 : G33.Shut 11 (21, 0) :=
  G33.finish (G33.packCert g21_0 a21_0 e21_0) (by
    intro t ht
    simp [l21_0] at ht)

end QEG
