import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 26+1i, 26+2i, 26+3i, 26+4i, 26+5i, 26+6i, 26+7i, 26+8i, 26+9i, 26+10i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g26_1 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 541141263267657367⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 907479021627943821580⟩,
  ⟨73, 46, 9, 5368146953049295984401⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 16540569887190709953213047124⟩,
  ⟨109, 33, 8, 187874816465361356768785197302114⟩,
  ⟨109, 76, 8, 399766045253557673627454167059488⟩,
  ⟨157, 28, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨157, 129, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨181, 19, 8, 2183887601488727041071820033794612577819443071008516536⟩,
  ⟨181, 162, 8, 1894866154930446922773647398620324873350816677954724143⟩,
  ⟨193, 81, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨193, 112, 8, 1668696576852378742209238356601309890810645221358058161542⟩,
  ⟨229, 107, 7, 1353019763134239742305516653357648214053503194598342960793070669068⟩,
  ⟨229, 122, 7, 518174131622386156736705364285688908551040772208795694425934416331424⟩,
  ⟨241, 64, 7, 691703769978547213000252517579046700343543794264536841618117597195365396⟩]

def l26_1 : List (Nat × Nat) := []

theorem a26_1 : (g26_1).all (G33.approved 26 1 11) = true := by decide +kernel

theorem s26_1_0 : G33.spanB (G33.checked g26_1 l26_1) 0 128 = true := by decide +kernel

theorem s26_1_128 : G33.spanB (G33.checked g26_1 l26_1) 128 128 = true := by decide +kernel

theorem s26_1_256 : G33.spanB (G33.checked g26_1 l26_1) 256 128 = true := by decide +kernel

theorem s26_1_384 : G33.spanB (G33.checked g26_1 l26_1) 384 128 = true := by decide +kernel

theorem s26_1_512 : G33.spanB (G33.checked g26_1 l26_1) 512 128 = true := by decide +kernel

theorem s26_1_640 : G33.spanB (G33.checked g26_1 l26_1) 640 128 = true := by decide +kernel

theorem s26_1_768 : G33.spanB (G33.checked g26_1 l26_1) 768 128 = true := by decide +kernel

theorem s26_1_896 : G33.spanB (G33.checked g26_1 l26_1) 896 128 = true := by decide +kernel

theorem s26_1_1024 : G33.spanB (G33.checked g26_1 l26_1) 1024 128 = true := by decide +kernel

theorem s26_1_1152 : G33.spanB (G33.checked g26_1 l26_1) 1152 128 = true := by decide +kernel

theorem s26_1_1280 : G33.spanB (G33.checked g26_1 l26_1) 1280 128 = true := by decide +kernel

theorem s26_1_1408 : G33.spanB (G33.checked g26_1 l26_1) 1408 128 = true := by decide +kernel

theorem s26_1_1536 : G33.spanB (G33.checked g26_1 l26_1) 1536 128 = true := by decide +kernel

theorem e26_1 : ∀ j, j < 1664 → G33.checked g26_1 l26_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_1_1408 (by omega) (by omega)
  exact G33.readSpan s26_1_1536 (by omega) (by omega)

theorem shut26_1 : G33.Shut 11 (26, 1) :=
  G33.finish (G33.packCert g26_1 a26_1 e26_1) (by
    intro t ht
    simp [l26_1] at ht)

def g26_2 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 217268926794037552⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 1372442859284095565859⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 7740642303652554564063759637⟩,
  ⟨109, 33, 8, 492571086474707018172565221574881⟩,
  ⟨109, 76, 8, 367085213334742642329431117510800⟩,
  ⟨157, 28, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨157, 129, 8, 26987653197822706207176200676993631601267531952⟩,
  ⟨181, 19, 8, 982690876399121033385451629438339533814740245161517579⟩,
  ⟨181, 162, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨193, 81, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨193, 112, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨229, 107, 7, 107955029854794546534065836838454139780663947108693898516925368744977⟩,
  ⟨229, 122, 7, 8904752790195176109998872044704979758291757530020384027633186280972⟩,
  ⟨241, 64, 7, 749883680445775840347735657816151820027245107512811839893213339657333537⟩,
  ⟨241, 177, 7, 886139969399426417141195247066747493470392184988924262046046968940597381⟩]

def l26_2 : List (Nat × Nat) := []

theorem a26_2 : (g26_2).all (G33.approved 26 2 11) = true := by decide +kernel

theorem s26_2_0 : G33.spanB (G33.checked g26_2 l26_2) 0 128 = true := by decide +kernel

theorem s26_2_128 : G33.spanB (G33.checked g26_2 l26_2) 128 128 = true := by decide +kernel

theorem s26_2_256 : G33.spanB (G33.checked g26_2 l26_2) 256 128 = true := by decide +kernel

theorem s26_2_384 : G33.spanB (G33.checked g26_2 l26_2) 384 128 = true := by decide +kernel

theorem s26_2_512 : G33.spanB (G33.checked g26_2 l26_2) 512 128 = true := by decide +kernel

theorem s26_2_640 : G33.spanB (G33.checked g26_2 l26_2) 640 128 = true := by decide +kernel

theorem s26_2_768 : G33.spanB (G33.checked g26_2 l26_2) 768 128 = true := by decide +kernel

theorem s26_2_896 : G33.spanB (G33.checked g26_2 l26_2) 896 128 = true := by decide +kernel

theorem s26_2_1024 : G33.spanB (G33.checked g26_2 l26_2) 1024 128 = true := by decide +kernel

theorem s26_2_1152 : G33.spanB (G33.checked g26_2 l26_2) 1152 128 = true := by decide +kernel

theorem s26_2_1280 : G33.spanB (G33.checked g26_2 l26_2) 1280 128 = true := by decide +kernel

theorem s26_2_1408 : G33.spanB (G33.checked g26_2 l26_2) 1408 128 = true := by decide +kernel

theorem s26_2_1536 : G33.spanB (G33.checked g26_2 l26_2) 1536 128 = true := by decide +kernel

theorem e26_2 : ∀ j, j < 1664 → G33.checked g26_2 l26_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_2_1408 (by omega) (by omega)
  exact G33.readSpan s26_2_1536 (by omega) (by omega)

theorem shut26_2 : G33.Shut 11 (26, 2) :=
  G33.finish (G33.packCert g26_2 a26_2 e26_2) (by
    intro t ht
    simp [l26_2] at ht)

def g26_3 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 1762044358076399688⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 667438373662504325570⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 79800046049467778137407386132⟩,
  ⟨109, 33, 8, 111802857565338404018058686931137⟩,
  ⟨109, 76, 8, 566739651453469154718096764815360⟩,
  ⟨157, 28, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨157, 129, 8, 37471040548731986876418391138911669952079201009⟩,
  ⟨181, 19, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨181, 162, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨193, 81, 8, 5497257577787814028252494274912631647976125861124925390861⟩,
  ⟨193, 112, 8, 9503005234841652925206396039005429293475045920480661450825⟩]

def l26_3 : List (Nat × Nat) := []

theorem a26_3 : (g26_3).all (G33.approved 26 3 11) = true := by decide +kernel

theorem s26_3_0 : G33.spanB (G33.checked g26_3 l26_3) 0 128 = true := by decide +kernel

theorem s26_3_128 : G33.spanB (G33.checked g26_3 l26_3) 128 128 = true := by decide +kernel

theorem s26_3_256 : G33.spanB (G33.checked g26_3 l26_3) 256 128 = true := by decide +kernel

theorem s26_3_384 : G33.spanB (G33.checked g26_3 l26_3) 384 128 = true := by decide +kernel

theorem s26_3_512 : G33.spanB (G33.checked g26_3 l26_3) 512 128 = true := by decide +kernel

theorem s26_3_640 : G33.spanB (G33.checked g26_3 l26_3) 640 128 = true := by decide +kernel

theorem s26_3_768 : G33.spanB (G33.checked g26_3 l26_3) 768 128 = true := by decide +kernel

theorem s26_3_896 : G33.spanB (G33.checked g26_3 l26_3) 896 128 = true := by decide +kernel

theorem s26_3_1024 : G33.spanB (G33.checked g26_3 l26_3) 1024 128 = true := by decide +kernel

theorem s26_3_1152 : G33.spanB (G33.checked g26_3 l26_3) 1152 128 = true := by decide +kernel

theorem s26_3_1280 : G33.spanB (G33.checked g26_3 l26_3) 1280 128 = true := by decide +kernel

theorem s26_3_1408 : G33.spanB (G33.checked g26_3 l26_3) 1408 128 = true := by decide +kernel

theorem s26_3_1536 : G33.spanB (G33.checked g26_3 l26_3) 1536 128 = true := by decide +kernel

theorem e26_3 : ∀ j, j < 1664 → G33.checked g26_3 l26_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_3_1408 (by omega) (by omega)
  exact G33.readSpan s26_3_1536 (by omega) (by omega)

theorem shut26_3 : G33.Shut 11 (26, 3) :=
  G33.finish (G33.packCert g26_3 a26_3 e26_3) (by
    intro t ht
    simp [l26_3] at ht)

def g26_4 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 4178775910927485927952⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 41554334370764415599890547904⟩,
  ⟨97, 75, 9, 12392103946405933399121402696⟩,
  ⟨109, 33, 8, 334680199941382779427446386383384⟩,
  ⟨109, 76, 8, 494393338786247387250052802699648⟩,
  ⟨157, 28, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨157, 129, 8, 1918077983876370129255814423168032728368162384⟩,
  ⟨181, 19, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨181, 162, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨193, 81, 8, 796919756826097194531656347980416107756319629446214688052⟩,
  ⟨193, 112, 8, 3336046388590345915398137971758386185881250336862378734609⟩,
  ⟨229, 107, 7, 514766957380314321760595875353974470506120277166562244714926911261345⟩,
  ⟨229, 122, 7, 13593937798785677321910163405084985311529567542039408715429306503462⟩,
  ⟨241, 64, 7, 2071172384275522624043771471399532044944851139431445370154784189897308703⟩]

def l26_4 : List (Nat × Nat) := []

theorem a26_4 : (g26_4).all (G33.approved 26 4 11) = true := by decide +kernel

theorem s26_4_0 : G33.spanB (G33.checked g26_4 l26_4) 0 128 = true := by decide +kernel

theorem s26_4_128 : G33.spanB (G33.checked g26_4 l26_4) 128 128 = true := by decide +kernel

theorem s26_4_256 : G33.spanB (G33.checked g26_4 l26_4) 256 128 = true := by decide +kernel

theorem s26_4_384 : G33.spanB (G33.checked g26_4 l26_4) 384 128 = true := by decide +kernel

theorem s26_4_512 : G33.spanB (G33.checked g26_4 l26_4) 512 128 = true := by decide +kernel

theorem s26_4_640 : G33.spanB (G33.checked g26_4 l26_4) 640 128 = true := by decide +kernel

theorem s26_4_768 : G33.spanB (G33.checked g26_4 l26_4) 768 128 = true := by decide +kernel

theorem s26_4_896 : G33.spanB (G33.checked g26_4 l26_4) 896 128 = true := by decide +kernel

theorem s26_4_1024 : G33.spanB (G33.checked g26_4 l26_4) 1024 128 = true := by decide +kernel

theorem s26_4_1152 : G33.spanB (G33.checked g26_4 l26_4) 1152 128 = true := by decide +kernel

theorem s26_4_1280 : G33.spanB (G33.checked g26_4 l26_4) 1280 128 = true := by decide +kernel

theorem s26_4_1408 : G33.spanB (G33.checked g26_4 l26_4) 1408 128 = true := by decide +kernel

theorem s26_4_1536 : G33.spanB (G33.checked g26_4 l26_4) 1536 128 = true := by decide +kernel

theorem e26_4 : ∀ j, j < 1664 → G33.checked g26_4 l26_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_4_1408 (by omega) (by omega)
  exact G33.readSpan s26_4_1536 (by omega) (by omega)

theorem shut26_4 : G33.Shut 11 (26, 4) :=
  G33.finish (G33.packCert g26_4 a26_4 e26_4) (by
    intro t ht
    simp [l26_4] at ht)

def g26_5 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 80653543111842362554224910376⟩,
  ⟨97, 75, 9, 40571903547513000413546053908⟩,
  ⟨109, 33, 8, 238793683348706957236184988074759⟩,
  ⟨109, 76, 8, 81545745394770704942985676412180⟩,
  ⟨157, 28, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨157, 129, 8, 23204014623795759141099959413844691119387971728⟩,
  ⟨181, 19, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨181, 162, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨193, 81, 8, 6669674757444445778198052142801018145118693867184112282142⟩,
  ⟨193, 112, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨229, 107, 7, 648307783464355114741448415638550939972918756465299439594877996894360⟩,
  ⟨229, 122, 7, 4450072561819815491927690689298313164302317777498650500850101125478⟩,
  ⟨241, 64, 7, 226195522542315680459827181070022009869250776670031004634303232467820991⟩,
  ⟨241, 177, 7, 2836618772295295526093093158334648135367404642490250155811930549224306186⟩]

def l26_5 : List (Nat × Nat) := []

theorem a26_5 : (g26_5).all (G33.approved 26 5 11) = true := by decide +kernel

theorem s26_5_0 : G33.spanB (G33.checked g26_5 l26_5) 0 128 = true := by decide +kernel

theorem s26_5_128 : G33.spanB (G33.checked g26_5 l26_5) 128 128 = true := by decide +kernel

theorem s26_5_256 : G33.spanB (G33.checked g26_5 l26_5) 256 128 = true := by decide +kernel

theorem s26_5_384 : G33.spanB (G33.checked g26_5 l26_5) 384 128 = true := by decide +kernel

theorem s26_5_512 : G33.spanB (G33.checked g26_5 l26_5) 512 128 = true := by decide +kernel

theorem s26_5_640 : G33.spanB (G33.checked g26_5 l26_5) 640 128 = true := by decide +kernel

theorem s26_5_768 : G33.spanB (G33.checked g26_5 l26_5) 768 128 = true := by decide +kernel

theorem s26_5_896 : G33.spanB (G33.checked g26_5 l26_5) 896 128 = true := by decide +kernel

theorem s26_5_1024 : G33.spanB (G33.checked g26_5 l26_5) 1024 128 = true := by decide +kernel

theorem s26_5_1152 : G33.spanB (G33.checked g26_5 l26_5) 1152 128 = true := by decide +kernel

theorem s26_5_1280 : G33.spanB (G33.checked g26_5 l26_5) 1280 128 = true := by decide +kernel

theorem s26_5_1408 : G33.spanB (G33.checked g26_5 l26_5) 1408 128 = true := by decide +kernel

theorem s26_5_1536 : G33.spanB (G33.checked g26_5 l26_5) 1536 128 = true := by decide +kernel

theorem e26_5 : ∀ j, j < 1664 → G33.checked g26_5 l26_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_5_1408 (by omega) (by omega)
  exact G33.readSpan s26_5_1536 (by omega) (by omega)

theorem shut26_5 : G33.Shut 11 (26, 5) :=
  G33.finish (G33.packCert g26_5 a26_5 e26_5) (by
    intro t ht
    simp [l26_5] at ht)

def g26_6 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 1790210581310342348⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 7108071833674472001593⟩,
  ⟨97, 22, 9, 52167569383636682353371124818⟩,
  ⟨97, 75, 9, 87197789986168170004896559796⟩,
  ⟨109, 33, 8, 297267572869758349733689570311794⟩,
  ⟨109, 76, 8, 53917327995385081034756955817927⟩,
  ⟨157, 28, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨157, 129, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨181, 19, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨181, 162, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨193, 81, 8, 7380944566388045136296417004489605161862061729214756391341⟩,
  ⟨193, 112, 8, 7813238521456217994402900524608272584040907996893599505633⟩,
  ⟨229, 107, 7, 28901707326676171625139627027838054641217925446603807332498768333828⟩,
  ⟨229, 122, 7, 74353023714759568603213589072578471577101181516324538508174722290008⟩]

def l26_6 : List (Nat × Nat) := []

theorem a26_6 : (g26_6).all (G33.approved 26 6 11) = true := by decide +kernel

theorem s26_6_0 : G33.spanB (G33.checked g26_6 l26_6) 0 128 = true := by decide +kernel

theorem s26_6_128 : G33.spanB (G33.checked g26_6 l26_6) 128 128 = true := by decide +kernel

theorem s26_6_256 : G33.spanB (G33.checked g26_6 l26_6) 256 128 = true := by decide +kernel

theorem s26_6_384 : G33.spanB (G33.checked g26_6 l26_6) 384 128 = true := by decide +kernel

theorem s26_6_512 : G33.spanB (G33.checked g26_6 l26_6) 512 128 = true := by decide +kernel

theorem s26_6_640 : G33.spanB (G33.checked g26_6 l26_6) 640 128 = true := by decide +kernel

theorem s26_6_768 : G33.spanB (G33.checked g26_6 l26_6) 768 128 = true := by decide +kernel

theorem s26_6_896 : G33.spanB (G33.checked g26_6 l26_6) 896 128 = true := by decide +kernel

theorem s26_6_1024 : G33.spanB (G33.checked g26_6 l26_6) 1024 128 = true := by decide +kernel

theorem s26_6_1152 : G33.spanB (G33.checked g26_6 l26_6) 1152 128 = true := by decide +kernel

theorem s26_6_1280 : G33.spanB (G33.checked g26_6 l26_6) 1280 128 = true := by decide +kernel

theorem s26_6_1408 : G33.spanB (G33.checked g26_6 l26_6) 1408 128 = true := by decide +kernel

theorem s26_6_1536 : G33.spanB (G33.checked g26_6 l26_6) 1536 128 = true := by decide +kernel

theorem e26_6 : ∀ j, j < 1664 → G33.checked g26_6 l26_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_6_1408 (by omega) (by omega)
  exact G33.readSpan s26_6_1536 (by omega) (by omega)

theorem shut26_6 : G33.Shut 11 (26, 6) :=
  G33.finish (G33.packCert g26_6 a26_6 e26_6) (by
    intro t ht
    simp [l26_6] at ht)

def g26_7 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 594483983952249920⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 153054368656534031105⟩,
  ⟨97, 22, 9, 41671175102827201287595016456⟩,
  ⟨97, 75, 9, 119229484815911279796104505620⟩,
  ⟨109, 33, 8, 170845938579744570213554092513964⟩,
  ⟨109, 76, 8, 507080199585290615445975003562138⟩,
  ⟨157, 28, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨157, 129, 8, 23272583777922335097446305992266140955360460960⟩,
  ⟨181, 19, 8, 206715285457905217094445542095969743715462792555421929⟩,
  ⟨181, 162, 8, 882597925665756157401270043335688130208053063649959649⟩,
  ⟨193, 81, 8, 7478581233631370002326867529672628725363839248319834792077⟩,
  ⟨193, 112, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
  ⟨229, 107, 7, 260963889465579845390558034144386674683342387180033081682812996424193⟩,
  ⟨229, 122, 7, 580152412203516146423559148975893611161628123046948198534118085232222⟩,
  ⟨241, 64, 7, 698820361756567609908319407268717064594771875223452458565096186455398529⟩]

def l26_7 : List (Nat × Nat) := []

theorem a26_7 : (g26_7).all (G33.approved 26 7 11) = true := by decide +kernel

theorem s26_7_0 : G33.spanB (G33.checked g26_7 l26_7) 0 128 = true := by decide +kernel

theorem s26_7_128 : G33.spanB (G33.checked g26_7 l26_7) 128 128 = true := by decide +kernel

theorem s26_7_256 : G33.spanB (G33.checked g26_7 l26_7) 256 128 = true := by decide +kernel

theorem s26_7_384 : G33.spanB (G33.checked g26_7 l26_7) 384 128 = true := by decide +kernel

theorem s26_7_512 : G33.spanB (G33.checked g26_7 l26_7) 512 128 = true := by decide +kernel

theorem s26_7_640 : G33.spanB (G33.checked g26_7 l26_7) 640 128 = true := by decide +kernel

theorem s26_7_768 : G33.spanB (G33.checked g26_7 l26_7) 768 128 = true := by decide +kernel

theorem s26_7_896 : G33.spanB (G33.checked g26_7 l26_7) 896 128 = true := by decide +kernel

theorem s26_7_1024 : G33.spanB (G33.checked g26_7 l26_7) 1024 128 = true := by decide +kernel

theorem s26_7_1152 : G33.spanB (G33.checked g26_7 l26_7) 1152 128 = true := by decide +kernel

theorem s26_7_1280 : G33.spanB (G33.checked g26_7 l26_7) 1280 128 = true := by decide +kernel

theorem s26_7_1408 : G33.spanB (G33.checked g26_7 l26_7) 1408 128 = true := by decide +kernel

theorem s26_7_1536 : G33.spanB (G33.checked g26_7 l26_7) 1536 128 = true := by decide +kernel

theorem e26_7 : ∀ j, j < 1664 → G33.checked g26_7 l26_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_7_1408 (by omega) (by omega)
  exact G33.readSpan s26_7_1536 (by omega) (by omega)

theorem shut26_7 : G33.Shut 11 (26, 7) :=
  G33.finish (G33.packCert g26_7 a26_7 e26_7) (by
    intro t ht
    simp [l26_7] at ht)

def g26_8 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 1195726597358092429⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 3551635395061923993860⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 105393097838348297599987620200⟩,
  ⟨109, 33, 8, 179145523669573597535401557533704⟩,
  ⟨109, 76, 8, 123608119730747906220096810254536⟩,
  ⟨157, 28, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨157, 129, 8, 39305602431808642509169142266548412942443961377⟩,
  ⟨181, 19, 8, 425759920239926622052791789152678369543587003922125906⟩,
  ⟨181, 162, 8, 445617388482345993162100218745657487781657439812291440⟩,
  ⟨193, 81, 8, 1582720688515721643227504134438648562457355714555187072014⟩,
  ⟨193, 112, 8, 874013916070497299686127097317494339694391712641632747543⟩,
  ⟨229, 107, 7, 552762664778441350433006199874741471605688427214146415921940610032929⟩]

def l26_8 : List (Nat × Nat) := []

theorem a26_8 : (g26_8).all (G33.approved 26 8 11) = true := by decide +kernel

theorem s26_8_0 : G33.spanB (G33.checked g26_8 l26_8) 0 128 = true := by decide +kernel

theorem s26_8_128 : G33.spanB (G33.checked g26_8 l26_8) 128 128 = true := by decide +kernel

theorem s26_8_256 : G33.spanB (G33.checked g26_8 l26_8) 256 128 = true := by decide +kernel

theorem s26_8_384 : G33.spanB (G33.checked g26_8 l26_8) 384 128 = true := by decide +kernel

theorem s26_8_512 : G33.spanB (G33.checked g26_8 l26_8) 512 128 = true := by decide +kernel

theorem s26_8_640 : G33.spanB (G33.checked g26_8 l26_8) 640 128 = true := by decide +kernel

theorem s26_8_768 : G33.spanB (G33.checked g26_8 l26_8) 768 128 = true := by decide +kernel

theorem s26_8_896 : G33.spanB (G33.checked g26_8 l26_8) 896 128 = true := by decide +kernel

theorem s26_8_1024 : G33.spanB (G33.checked g26_8 l26_8) 1024 128 = true := by decide +kernel

theorem s26_8_1152 : G33.spanB (G33.checked g26_8 l26_8) 1152 128 = true := by decide +kernel

theorem s26_8_1280 : G33.spanB (G33.checked g26_8 l26_8) 1280 128 = true := by decide +kernel

theorem s26_8_1408 : G33.spanB (G33.checked g26_8 l26_8) 1408 128 = true := by decide +kernel

theorem s26_8_1536 : G33.spanB (G33.checked g26_8 l26_8) 1536 128 = true := by decide +kernel

theorem e26_8 : ∀ j, j < 1664 → G33.checked g26_8 l26_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_8_1408 (by omega) (by omega)
  exact G33.readSpan s26_8_1536 (by omega) (by omega)

theorem shut26_8 : G33.Shut 11 (26, 8) :=
  G33.finish (G33.packCert g26_8 a26_8 e26_8) (by
    intro t ht
    simp [l26_8] at ht)

def g26_9 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 216317917686509568⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 19849721686398993864824550211⟩,
  ⟨97, 75, 9, 25099004005659299691764211713⟩,
  ⟨109, 33, 8, 406561044132988341075257007825429⟩,
  ⟨109, 76, 8, 418649968486022692532834208370786⟩,
  ⟨157, 28, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨157, 129, 8, 1918005709018500718521825308562672352757862912⟩,
  ⟨181, 19, 8, 2539906121875022761228297268201511252370069927208478092⟩,
  ⟨181, 162, 8, 3756439569478444777224411865973049870985052851258021⟩,
  ⟨193, 81, 8, 804219229072876273015455079499316728705421172555976819008⟩,
  ⟨193, 112, 8, 12166413537113645790306663030150432681721630748055660208725⟩]

def l26_9 : List (Nat × Nat) := []

theorem a26_9 : (g26_9).all (G33.approved 26 9 11) = true := by decide +kernel

theorem s26_9_0 : G33.spanB (G33.checked g26_9 l26_9) 0 128 = true := by decide +kernel

theorem s26_9_128 : G33.spanB (G33.checked g26_9 l26_9) 128 128 = true := by decide +kernel

theorem s26_9_256 : G33.spanB (G33.checked g26_9 l26_9) 256 128 = true := by decide +kernel

theorem s26_9_384 : G33.spanB (G33.checked g26_9 l26_9) 384 128 = true := by decide +kernel

theorem s26_9_512 : G33.spanB (G33.checked g26_9 l26_9) 512 128 = true := by decide +kernel

theorem s26_9_640 : G33.spanB (G33.checked g26_9 l26_9) 640 128 = true := by decide +kernel

theorem s26_9_768 : G33.spanB (G33.checked g26_9 l26_9) 768 128 = true := by decide +kernel

theorem s26_9_896 : G33.spanB (G33.checked g26_9 l26_9) 896 128 = true := by decide +kernel

theorem s26_9_1024 : G33.spanB (G33.checked g26_9 l26_9) 1024 128 = true := by decide +kernel

theorem s26_9_1152 : G33.spanB (G33.checked g26_9 l26_9) 1152 128 = true := by decide +kernel

theorem s26_9_1280 : G33.spanB (G33.checked g26_9 l26_9) 1280 128 = true := by decide +kernel

theorem s26_9_1408 : G33.spanB (G33.checked g26_9 l26_9) 1408 128 = true := by decide +kernel

theorem s26_9_1536 : G33.spanB (G33.checked g26_9 l26_9) 1536 128 = true := by decide +kernel

theorem e26_9 : ∀ j, j < 1664 → G33.checked g26_9 l26_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_9_1408 (by omega) (by omega)
  exact G33.readSpan s26_9_1536 (by omega) (by omega)

theorem shut26_9 : G33.Shut 11 (26, 9) :=
  G33.finish (G33.packCert g26_9 a26_9 e26_9) (by
    intro t ht
    simp [l26_9] at ht)

def g26_10 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 1276035479590248621⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 93833281100068227480159357735⟩,
  ⟨97, 75, 9, 79886915695334382210901610755⟩,
  ⟨109, 33, 8, 630657412181985197278546755240300⟩,
  ⟨109, 76, 8, 412522483768480279127951012797665⟩,
  ⟨157, 28, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨157, 129, 8, 158800645465641717055162248972309573468575369860⟩,
  ⟨181, 19, 8, 438929910161461234736584722358454858744915428611461399⟩,
  ⟨181, 162, 8, 229096410593973492201390493024547128480176407599424588⟩,
  ⟨193, 81, 8, 2767210364333881292417140506874658624354834343935264961889⟩,
  ⟨193, 112, 8, 886069970556479719227245109326580424816140559423462554688⟩,
  ⟨229, 107, 7, 17850641100039850303531372246594655985677760673299440707435862475266⟩,
  ⟨229, 122, 7, 707922595629754247599733646345655640896294017118907120037393280901197⟩,
  ⟨241, 64, 7, 499342135449172626604123638846604447992914745894540771589511332039300809⟩,
  ⟨241, 177, 7, 28580309611848974196067848143171595711016782204537083237190603506116906⟩]

def l26_10 : List (Nat × Nat) := []

theorem a26_10 : (g26_10).all (G33.approved 26 10 11) = true := by decide +kernel

theorem s26_10_0 : G33.spanB (G33.checked g26_10 l26_10) 0 128 = true := by decide +kernel

theorem s26_10_128 : G33.spanB (G33.checked g26_10 l26_10) 128 128 = true := by decide +kernel

theorem s26_10_256 : G33.spanB (G33.checked g26_10 l26_10) 256 128 = true := by decide +kernel

theorem s26_10_384 : G33.spanB (G33.checked g26_10 l26_10) 384 128 = true := by decide +kernel

theorem s26_10_512 : G33.spanB (G33.checked g26_10 l26_10) 512 128 = true := by decide +kernel

theorem s26_10_640 : G33.spanB (G33.checked g26_10 l26_10) 640 128 = true := by decide +kernel

theorem s26_10_768 : G33.spanB (G33.checked g26_10 l26_10) 768 128 = true := by decide +kernel

theorem s26_10_896 : G33.spanB (G33.checked g26_10 l26_10) 896 128 = true := by decide +kernel

theorem s26_10_1024 : G33.spanB (G33.checked g26_10 l26_10) 1024 128 = true := by decide +kernel

theorem s26_10_1152 : G33.spanB (G33.checked g26_10 l26_10) 1152 128 = true := by decide +kernel

theorem s26_10_1280 : G33.spanB (G33.checked g26_10 l26_10) 1280 128 = true := by decide +kernel

theorem s26_10_1408 : G33.spanB (G33.checked g26_10 l26_10) 1408 128 = true := by decide +kernel

theorem s26_10_1536 : G33.spanB (G33.checked g26_10 l26_10) 1536 128 = true := by decide +kernel

theorem e26_10 : ∀ j, j < 1664 → G33.checked g26_10 l26_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_10_1408 (by omega) (by omega)
  exact G33.readSpan s26_10_1536 (by omega) (by omega)

theorem shut26_10 : G33.Shut 11 (26, 10) :=
  G33.finish (G33.packCert g26_10 a26_10 e26_10) (by
    intro t ht
    simp [l26_10] at ht)

end QEG
