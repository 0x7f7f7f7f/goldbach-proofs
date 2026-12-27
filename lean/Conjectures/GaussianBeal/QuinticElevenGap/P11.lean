import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 14+7i, 14+8i, 14+9i, 14+10i, 14+11i, 14+12i, 14+13i, 14+14i, 15+0i, 15+1i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g14_7 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 2405575522276334126092⟩,
  ⟨97, 22, 9, 54481471383953123584844139558⟩,
  ⟨97, 75, 9, 95143076018432509207541579824⟩,
  ⟨109, 33, 8, 490633186908719840535977849264373⟩,
  ⟨109, 76, 8, 496981439532638650077817075168259⟩,
  ⟨157, 28, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨157, 129, 8, 46484916998943597132005559233816440122684507802⟩,
  ⟨181, 19, 8, 808497592943986612962760419347855823932221679981303904⟩,
  ⟨181, 162, 8, 246246025593207103913848564552318578873979138553772842⟩,
  ⟨193, 81, 8, 9474251144575297587598664326130297487277766940696680614186⟩,
  ⟨193, 112, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨229, 107, 7, 10786386548609643424964226250674818635788894265936495025013611657840⟩]

def l14_7 : List (Nat × Nat) := []

theorem a14_7 : (g14_7).all (G33.approved 14 7 11) = true := by decide +kernel

theorem s14_7_0 : G33.spanB (G33.checked g14_7 l14_7) 0 128 = true := by decide +kernel

theorem s14_7_128 : G33.spanB (G33.checked g14_7 l14_7) 128 128 = true := by decide +kernel

theorem s14_7_256 : G33.spanB (G33.checked g14_7 l14_7) 256 128 = true := by decide +kernel

theorem s14_7_384 : G33.spanB (G33.checked g14_7 l14_7) 384 128 = true := by decide +kernel

theorem s14_7_512 : G33.spanB (G33.checked g14_7 l14_7) 512 128 = true := by decide +kernel

theorem s14_7_640 : G33.spanB (G33.checked g14_7 l14_7) 640 128 = true := by decide +kernel

theorem s14_7_768 : G33.spanB (G33.checked g14_7 l14_7) 768 128 = true := by decide +kernel

theorem s14_7_896 : G33.spanB (G33.checked g14_7 l14_7) 896 128 = true := by decide +kernel

theorem s14_7_1024 : G33.spanB (G33.checked g14_7 l14_7) 1024 128 = true := by decide +kernel

theorem s14_7_1152 : G33.spanB (G33.checked g14_7 l14_7) 1152 128 = true := by decide +kernel

theorem s14_7_1280 : G33.spanB (G33.checked g14_7 l14_7) 1280 128 = true := by decide +kernel

theorem s14_7_1408 : G33.spanB (G33.checked g14_7 l14_7) 1408 128 = true := by decide +kernel

theorem s14_7_1536 : G33.spanB (G33.checked g14_7 l14_7) 1536 128 = true := by decide +kernel

theorem e14_7 : ∀ j, j < 1664 → G33.checked g14_7 l14_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_7_1408 (by omega) (by omega)
  exact G33.readSpan s14_7_1536 (by omega) (by omega)

theorem shut14_7 : G33.Shut 11 (14, 7) :=
  G33.finish (G33.packCert g14_7 a14_7 e14_7) (by
    intro t ht
    simp [l14_7] at ht)

def g14_8 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 52634241268127122303295240880⟩,
  ⟨97, 75, 9, 56964747322276977756544207374⟩,
  ⟨109, 33, 8, 123499867617806487766967459545154⟩,
  ⟨109, 76, 8, 310666085778756597465528624240059⟩,
  ⟨157, 28, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨157, 129, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨181, 19, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨181, 162, 8, 2318270811853987115747444463242098646214987756261610564⟩,
  ⟨193, 81, 8, 9962757134960067718114412333052320216940012003506800648⟩,
  ⟨193, 112, 8, 1668696576852378742209238356601309890810645221358058161542⟩,
  ⟨229, 107, 7, 225249844535098168494849096879573151548167622488919926099825161980812⟩]

def l14_8 : List (Nat × Nat) := []

theorem a14_8 : (g14_8).all (G33.approved 14 8 11) = true := by decide +kernel

theorem s14_8_0 : G33.spanB (G33.checked g14_8 l14_8) 0 128 = true := by decide +kernel

theorem s14_8_128 : G33.spanB (G33.checked g14_8 l14_8) 128 128 = true := by decide +kernel

theorem s14_8_256 : G33.spanB (G33.checked g14_8 l14_8) 256 128 = true := by decide +kernel

theorem s14_8_384 : G33.spanB (G33.checked g14_8 l14_8) 384 128 = true := by decide +kernel

theorem s14_8_512 : G33.spanB (G33.checked g14_8 l14_8) 512 128 = true := by decide +kernel

theorem s14_8_640 : G33.spanB (G33.checked g14_8 l14_8) 640 128 = true := by decide +kernel

theorem s14_8_768 : G33.spanB (G33.checked g14_8 l14_8) 768 128 = true := by decide +kernel

theorem s14_8_896 : G33.spanB (G33.checked g14_8 l14_8) 896 128 = true := by decide +kernel

theorem s14_8_1024 : G33.spanB (G33.checked g14_8 l14_8) 1024 128 = true := by decide +kernel

theorem s14_8_1152 : G33.spanB (G33.checked g14_8 l14_8) 1152 128 = true := by decide +kernel

theorem s14_8_1280 : G33.spanB (G33.checked g14_8 l14_8) 1280 128 = true := by decide +kernel

theorem s14_8_1408 : G33.spanB (G33.checked g14_8 l14_8) 1408 128 = true := by decide +kernel

theorem s14_8_1536 : G33.spanB (G33.checked g14_8 l14_8) 1536 128 = true := by decide +kernel

theorem e14_8 : ∀ j, j < 1664 → G33.checked g14_8 l14_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_8_1408 (by omega) (by omega)
  exact G33.readSpan s14_8_1536 (by omega) (by omega)

theorem shut14_8 : G33.Shut 11 (14, 8) :=
  G33.finish (G33.packCert g14_8 a14_8 e14_8) (by
    intro t ht
    simp [l14_8] at ht)

def g14_9 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 6450925638230548794⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 50373750854901302928747594337⟩,
  ⟨97, 75, 9, 333780288764204729065763844⟩,
  ⟨109, 33, 8, 15312124179297113903858483540073⟩,
  ⟨109, 76, 8, 8659239162015379701595123092510⟩,
  ⟨157, 28, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨157, 129, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨181, 19, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨181, 162, 8, 289612817228668217978422486522393428274382363141940874⟩,
  ⟨193, 81, 8, 4321972798947543746466043137445943169284789573485821703189⟩,
  ⟨193, 112, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨229, 107, 7, 40657153920533590015072657051390273986769409273098562350308957332011⟩,
  ⟨229, 122, 7, 249460586564370602997122988851978875685660950350276676724521268421528⟩,
  ⟨241, 64, 7, 442389202230508655600634048046288629395746363592416770289804168370061312⟩,
  ⟨241, 177, 7, 402162268899363589244067565965665818856830370394713839472241690624726146⟩]

def l14_9 : List (Nat × Nat) := []

theorem a14_9 : (g14_9).all (G33.approved 14 9 11) = true := by decide +kernel

theorem s14_9_0 : G33.spanB (G33.checked g14_9 l14_9) 0 128 = true := by decide +kernel

theorem s14_9_128 : G33.spanB (G33.checked g14_9 l14_9) 128 128 = true := by decide +kernel

theorem s14_9_256 : G33.spanB (G33.checked g14_9 l14_9) 256 128 = true := by decide +kernel

theorem s14_9_384 : G33.spanB (G33.checked g14_9 l14_9) 384 128 = true := by decide +kernel

theorem s14_9_512 : G33.spanB (G33.checked g14_9 l14_9) 512 128 = true := by decide +kernel

theorem s14_9_640 : G33.spanB (G33.checked g14_9 l14_9) 640 128 = true := by decide +kernel

theorem s14_9_768 : G33.spanB (G33.checked g14_9 l14_9) 768 128 = true := by decide +kernel

theorem s14_9_896 : G33.spanB (G33.checked g14_9 l14_9) 896 128 = true := by decide +kernel

theorem s14_9_1024 : G33.spanB (G33.checked g14_9 l14_9) 1024 128 = true := by decide +kernel

theorem s14_9_1152 : G33.spanB (G33.checked g14_9 l14_9) 1152 128 = true := by decide +kernel

theorem s14_9_1280 : G33.spanB (G33.checked g14_9 l14_9) 1280 128 = true := by decide +kernel

theorem s14_9_1408 : G33.spanB (G33.checked g14_9 l14_9) 1408 128 = true := by decide +kernel

theorem s14_9_1536 : G33.spanB (G33.checked g14_9 l14_9) 1536 128 = true := by decide +kernel

theorem e14_9 : ∀ j, j < 1664 → G33.checked g14_9 l14_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_9_1408 (by omega) (by omega)
  exact G33.readSpan s14_9_1536 (by omega) (by omega)

theorem shut14_9 : G33.Shut 11 (14, 9) :=
  G33.finish (G33.packCert g14_9 a14_9 e14_9) (by
    intro t ht
    simp [l14_9] at ht)

def g14_10 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 4792717408779564237459⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 49894846123303265566216842754⟩,
  ⟨97, 75, 9, 1551065606736047658585067855⟩,
  ⟨109, 33, 8, 35835295885945669938381756179591⟩,
  ⟨109, 76, 8, 355542975715965405222310497751744⟩,
  ⟨157, 28, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨157, 129, 8, 139525372363633062742953753221887330083244627012⟩,
  ⟨181, 19, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨181, 162, 8, 48662501067352160436090355212018296692052883270864641⟩,
  ⟨193, 81, 8, 8632681410538878233086087946632491372984657378172722087622⟩,
  ⟨193, 112, 8, 9503005234841652925206396039005429293475045920480661450825⟩,
  ⟨229, 107, 7, 567995803460018332302109459604019876440154199008726559794298148229217⟩,
  ⟨229, 122, 7, 539463046919940341877736909236024145852756375453152102450956021269192⟩,
  ⟨241, 64, 7, 427943765965554463664376603942364298349647200296756970152426947405318730⟩,
  ⟨241, 177, 7, 2782404060657106416216564483561782908320378749762344423448480552675665252⟩,
  ⟨277, 60, 7, 121595186311758771581311787223355638259447208106151628051487808125174751320212910763⟩]

def l14_10 : List (Nat × Nat) := []

theorem a14_10 : (g14_10).all (G33.approved 14 10 11) = true := by decide +kernel

theorem s14_10_0 : G33.spanB (G33.checked g14_10 l14_10) 0 128 = true := by decide +kernel

theorem s14_10_128 : G33.spanB (G33.checked g14_10 l14_10) 128 128 = true := by decide +kernel

theorem s14_10_256 : G33.spanB (G33.checked g14_10 l14_10) 256 128 = true := by decide +kernel

theorem s14_10_384 : G33.spanB (G33.checked g14_10 l14_10) 384 128 = true := by decide +kernel

theorem s14_10_512 : G33.spanB (G33.checked g14_10 l14_10) 512 128 = true := by decide +kernel

theorem s14_10_640 : G33.spanB (G33.checked g14_10 l14_10) 640 128 = true := by decide +kernel

theorem s14_10_768 : G33.spanB (G33.checked g14_10 l14_10) 768 128 = true := by decide +kernel

theorem s14_10_896 : G33.spanB (G33.checked g14_10 l14_10) 896 128 = true := by decide +kernel

theorem s14_10_1024 : G33.spanB (G33.checked g14_10 l14_10) 1024 128 = true := by decide +kernel

theorem s14_10_1152 : G33.spanB (G33.checked g14_10 l14_10) 1152 128 = true := by decide +kernel

theorem s14_10_1280 : G33.spanB (G33.checked g14_10 l14_10) 1280 128 = true := by decide +kernel

theorem s14_10_1408 : G33.spanB (G33.checked g14_10 l14_10) 1408 128 = true := by decide +kernel

theorem s14_10_1536 : G33.spanB (G33.checked g14_10 l14_10) 1536 128 = true := by decide +kernel

theorem e14_10 : ∀ j, j < 1664 → G33.checked g14_10 l14_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_10_1408 (by omega) (by omega)
  exact G33.readSpan s14_10_1536 (by omega) (by omega)

theorem shut14_10 : G33.Shut 11 (14, 10) :=
  G33.finish (G33.packCert g14_10 a14_10 e14_10) (by
    intro t ht
    simp [l14_10] at ht)

def g14_11 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 537558683001046698596⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 23329864984186832636912943184⟩,
  ⟨97, 75, 9, 19885357562818159289841123689⟩,
  ⟨109, 33, 8, 357485093366153538551667189002404⟩,
  ⟨109, 76, 8, 147124087283907972610722881629394⟩,
  ⟨157, 28, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨157, 129, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨181, 19, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨181, 162, 8, 12092844741756913115213456356567457679268430352534754⟩,
  ⟨193, 81, 8, 8049229855567584621566459975318840743902224382968324989093⟩,
  ⟨193, 112, 8, 3336046388590345915398137971758386185881250336862378734609⟩,
  ⟨229, 107, 7, 335815603323982104558761137845682172754978119632202523406589984102020⟩,
  ⟨229, 122, 7, 297667661463054452760952140929686375124248550514049547668258669675398⟩]

def l14_11 : List (Nat × Nat) := []

theorem a14_11 : (g14_11).all (G33.approved 14 11 11) = true := by decide +kernel

theorem s14_11_0 : G33.spanB (G33.checked g14_11 l14_11) 0 128 = true := by decide +kernel

theorem s14_11_128 : G33.spanB (G33.checked g14_11 l14_11) 128 128 = true := by decide +kernel

theorem s14_11_256 : G33.spanB (G33.checked g14_11 l14_11) 256 128 = true := by decide +kernel

theorem s14_11_384 : G33.spanB (G33.checked g14_11 l14_11) 384 128 = true := by decide +kernel

theorem s14_11_512 : G33.spanB (G33.checked g14_11 l14_11) 512 128 = true := by decide +kernel

theorem s14_11_640 : G33.spanB (G33.checked g14_11 l14_11) 640 128 = true := by decide +kernel

theorem s14_11_768 : G33.spanB (G33.checked g14_11 l14_11) 768 128 = true := by decide +kernel

theorem s14_11_896 : G33.spanB (G33.checked g14_11 l14_11) 896 128 = true := by decide +kernel

theorem s14_11_1024 : G33.spanB (G33.checked g14_11 l14_11) 1024 128 = true := by decide +kernel

theorem s14_11_1152 : G33.spanB (G33.checked g14_11 l14_11) 1152 128 = true := by decide +kernel

theorem s14_11_1280 : G33.spanB (G33.checked g14_11 l14_11) 1280 128 = true := by decide +kernel

theorem s14_11_1408 : G33.spanB (G33.checked g14_11 l14_11) 1408 128 = true := by decide +kernel

theorem s14_11_1536 : G33.spanB (G33.checked g14_11 l14_11) 1536 128 = true := by decide +kernel

theorem e14_11 : ∀ j, j < 1664 → G33.checked g14_11 l14_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_11_1408 (by omega) (by omega)
  exact G33.readSpan s14_11_1536 (by omega) (by omega)

theorem shut14_11 : G33.Shut 11 (14, 11) :=
  G33.finish (G33.packCert g14_11 a14_11 e14_11) (by
    intro t ht
    simp [l14_11] at ht)

def g14_12 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 1337727298461317206153⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 50143388594986066453230805764⟩,
  ⟨97, 75, 9, 69614881227398585202097788232⟩,
  ⟨109, 33, 8, 498361488248156074004048370613252⟩,
  ⟨109, 76, 8, 21391924433254921290867094802593⟩,
  ⟨157, 28, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨157, 129, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨181, 19, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨181, 162, 8, 682916611129769319596486826499229154234765346908709082⟩,
  ⟨193, 81, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨193, 112, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨229, 107, 7, 96847946694670317710575256739340160267867982257023054997726943877504⟩,
  ⟨229, 122, 7, 64510662997231620292879950488629528283803947356620009173500663687169⟩,
  ⟨241, 64, 7, 1352855459563270822600329232491971520897369984883842433199427801263508050⟩]

def l14_12 : List (Nat × Nat) := []

theorem a14_12 : (g14_12).all (G33.approved 14 12 11) = true := by decide +kernel

theorem s14_12_0 : G33.spanB (G33.checked g14_12 l14_12) 0 128 = true := by decide +kernel

theorem s14_12_128 : G33.spanB (G33.checked g14_12 l14_12) 128 128 = true := by decide +kernel

theorem s14_12_256 : G33.spanB (G33.checked g14_12 l14_12) 256 128 = true := by decide +kernel

theorem s14_12_384 : G33.spanB (G33.checked g14_12 l14_12) 384 128 = true := by decide +kernel

theorem s14_12_512 : G33.spanB (G33.checked g14_12 l14_12) 512 128 = true := by decide +kernel

theorem s14_12_640 : G33.spanB (G33.checked g14_12 l14_12) 640 128 = true := by decide +kernel

theorem s14_12_768 : G33.spanB (G33.checked g14_12 l14_12) 768 128 = true := by decide +kernel

theorem s14_12_896 : G33.spanB (G33.checked g14_12 l14_12) 896 128 = true := by decide +kernel

theorem s14_12_1024 : G33.spanB (G33.checked g14_12 l14_12) 1024 128 = true := by decide +kernel

theorem s14_12_1152 : G33.spanB (G33.checked g14_12 l14_12) 1152 128 = true := by decide +kernel

theorem s14_12_1280 : G33.spanB (G33.checked g14_12 l14_12) 1280 128 = true := by decide +kernel

theorem s14_12_1408 : G33.spanB (G33.checked g14_12 l14_12) 1408 128 = true := by decide +kernel

theorem s14_12_1536 : G33.spanB (G33.checked g14_12 l14_12) 1536 128 = true := by decide +kernel

theorem e14_12 : ∀ j, j < 1664 → G33.checked g14_12 l14_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_12_1408 (by omega) (by omega)
  exact G33.readSpan s14_12_1536 (by omega) (by omega)

theorem shut14_12 : G33.Shut 11 (14, 12) :=
  G33.finish (G33.packCert g14_12 a14_12 e14_12) (by
    intro t ht
    simp [l14_12] at ht)

def g14_13 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 56075434448839902036503301730⟩,
  ⟨97, 75, 9, 7583064110334916469439283667⟩,
  ⟨109, 33, 8, 21234563475427803035440133499762⟩,
  ⟨109, 76, 8, 409055011240080379586510135369760⟩,
  ⟨157, 28, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨157, 129, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨181, 19, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨181, 162, 8, 2895015815181179545172378364644196132035365170318341208⟩,
  ⟨193, 81, 8, 3931623597726959089833654126670713331494736167509509080230⟩,
  ⟨193, 112, 8, 7813238521456217994402900524608272584040907996893599505633⟩,
  ⟨229, 107, 7, 541736484016901904151273000914484704592097320753747232434941666525840⟩,
  ⟨229, 122, 7, 58412019963438138701831449843478078229036172150286995365644302263360⟩,
  ⟨241, 64, 7, 1553565268972073268281804941017286569899584694792863959885070221793494832⟩]

def l14_13 : List (Nat × Nat) := []

theorem a14_13 : (g14_13).all (G33.approved 14 13 11) = true := by decide +kernel

theorem s14_13_0 : G33.spanB (G33.checked g14_13 l14_13) 0 128 = true := by decide +kernel

theorem s14_13_128 : G33.spanB (G33.checked g14_13 l14_13) 128 128 = true := by decide +kernel

theorem s14_13_256 : G33.spanB (G33.checked g14_13 l14_13) 256 128 = true := by decide +kernel

theorem s14_13_384 : G33.spanB (G33.checked g14_13 l14_13) 384 128 = true := by decide +kernel

theorem s14_13_512 : G33.spanB (G33.checked g14_13 l14_13) 512 128 = true := by decide +kernel

theorem s14_13_640 : G33.spanB (G33.checked g14_13 l14_13) 640 128 = true := by decide +kernel

theorem s14_13_768 : G33.spanB (G33.checked g14_13 l14_13) 768 128 = true := by decide +kernel

theorem s14_13_896 : G33.spanB (G33.checked g14_13 l14_13) 896 128 = true := by decide +kernel

theorem s14_13_1024 : G33.spanB (G33.checked g14_13 l14_13) 1024 128 = true := by decide +kernel

theorem s14_13_1152 : G33.spanB (G33.checked g14_13 l14_13) 1152 128 = true := by decide +kernel

theorem s14_13_1280 : G33.spanB (G33.checked g14_13 l14_13) 1280 128 = true := by decide +kernel

theorem s14_13_1408 : G33.spanB (G33.checked g14_13 l14_13) 1408 128 = true := by decide +kernel

theorem s14_13_1536 : G33.spanB (G33.checked g14_13 l14_13) 1536 128 = true := by decide +kernel

theorem e14_13 : ∀ j, j < 1664 → G33.checked g14_13 l14_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_13_1408 (by omega) (by omega)
  exact G33.readSpan s14_13_1536 (by omega) (by omega)

theorem shut14_13 : G33.Shut 11 (14, 13) :=
  G33.finish (G33.packCert g14_13 a14_13 e14_13) (by
    intro t ht
    simp [l14_13] at ht)

def g14_14 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 50238520734370324090439862790⟩,
  ⟨97, 75, 9, 1245755740652270699663333040⟩,
  ⟨109, 33, 8, 46220039428172553364249499969042⟩,
  ⟨109, 76, 8, 49557337521901917381752095116168⟩,
  ⟨157, 28, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨157, 129, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨181, 19, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨181, 162, 8, 1248613468729825846373099453609319224995710911156733969⟩,
  ⟨193, 81, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
  ⟨193, 112, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
  ⟨229, 107, 7, 35889106836388635711018563966705903900062203699857550230118727458896⟩,
  ⟨229, 122, 7, 338054414611422788311890752505170416447840760219001028415649354224604⟩]

def l14_14 : List (Nat × Nat) := []

theorem a14_14 : (g14_14).all (G33.approved 14 14 11) = true := by decide +kernel

theorem s14_14_0 : G33.spanB (G33.checked g14_14 l14_14) 0 128 = true := by decide +kernel

theorem s14_14_128 : G33.spanB (G33.checked g14_14 l14_14) 128 128 = true := by decide +kernel

theorem s14_14_256 : G33.spanB (G33.checked g14_14 l14_14) 256 128 = true := by decide +kernel

theorem s14_14_384 : G33.spanB (G33.checked g14_14 l14_14) 384 128 = true := by decide +kernel

theorem s14_14_512 : G33.spanB (G33.checked g14_14 l14_14) 512 128 = true := by decide +kernel

theorem s14_14_640 : G33.spanB (G33.checked g14_14 l14_14) 640 128 = true := by decide +kernel

theorem s14_14_768 : G33.spanB (G33.checked g14_14 l14_14) 768 128 = true := by decide +kernel

theorem s14_14_896 : G33.spanB (G33.checked g14_14 l14_14) 896 128 = true := by decide +kernel

theorem s14_14_1024 : G33.spanB (G33.checked g14_14 l14_14) 1024 128 = true := by decide +kernel

theorem s14_14_1152 : G33.spanB (G33.checked g14_14 l14_14) 1152 128 = true := by decide +kernel

theorem s14_14_1280 : G33.spanB (G33.checked g14_14 l14_14) 1280 128 = true := by decide +kernel

theorem s14_14_1408 : G33.spanB (G33.checked g14_14 l14_14) 1408 128 = true := by decide +kernel

theorem s14_14_1536 : G33.spanB (G33.checked g14_14 l14_14) 1536 128 = true := by decide +kernel

theorem e14_14 : ∀ j, j < 1664 → G33.checked g14_14 l14_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s14_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s14_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s14_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s14_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s14_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s14_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s14_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s14_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s14_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s14_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s14_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s14_14_1408 (by omega) (by omega)
  exact G33.readSpan s14_14_1536 (by omega) (by omega)

theorem shut14_14 : G33.Shut 11 (14, 14) :=
  G33.finish (G33.packCert g14_14 a14_14 e14_14) (by
    intro t ht
    simp [l14_14] at ht)

def g15_0 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 1435640605801000896612⟩,
  ⟨73, 46, 9, 1435640605801000896612⟩,
  ⟨97, 22, 9, 107866702104070013240786084138⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 1836796260603988185217880916624⟩,
  ⟨109, 76, 8, 1836796260603988185217880916624⟩,
  ⟨157, 28, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨157, 129, 8, 27230030319517976393334176325392836987331832840⟩,
  ⟨181, 19, 8, 2115926995065249098295765641697218757269489653850387000⟩,
  ⟨181, 162, 8, 2115926995065249098295765641697218757269489653850387000⟩,
  ⟨193, 81, 8, 1582014490120227497338225325732374581429654938680126149496⟩,
  ⟨193, 112, 8, 1582014490120227497338225325732374581429654938680126149496⟩,
  ⟨229, 107, 7, 664165448846947337718026343516279272451482112021113025245018474750641⟩,
  ⟨229, 122, 7, 664165448846947337718026343516279272451482112021113025245018474750641⟩,
  ⟨241, 64, 7, 305402414264039864889643739129067264245622850230843036750567413146295734⟩,
  ⟨241, 177, 7, 305402414264039864889643739129067264245622850230843036750567413146295734⟩,
  ⟨277, 60, 7, 46502734951367102355621342778212788439035928649324452103767394577304435415574713383⟩]

def l15_0 : List (Nat × Nat) := []

theorem a15_0 : (g15_0).all (G33.approved 15 0 11) = true := by decide +kernel

theorem s15_0_0 : G33.spanB (G33.checked g15_0 l15_0) 0 128 = true := by decide +kernel

theorem s15_0_128 : G33.spanB (G33.checked g15_0 l15_0) 128 128 = true := by decide +kernel

theorem s15_0_256 : G33.spanB (G33.checked g15_0 l15_0) 256 128 = true := by decide +kernel

theorem s15_0_384 : G33.spanB (G33.checked g15_0 l15_0) 384 128 = true := by decide +kernel

theorem s15_0_512 : G33.spanB (G33.checked g15_0 l15_0) 512 128 = true := by decide +kernel

theorem s15_0_640 : G33.spanB (G33.checked g15_0 l15_0) 640 128 = true := by decide +kernel

theorem s15_0_768 : G33.spanB (G33.checked g15_0 l15_0) 768 128 = true := by decide +kernel

theorem s15_0_896 : G33.spanB (G33.checked g15_0 l15_0) 896 128 = true := by decide +kernel

theorem s15_0_1024 : G33.spanB (G33.checked g15_0 l15_0) 1024 128 = true := by decide +kernel

theorem s15_0_1152 : G33.spanB (G33.checked g15_0 l15_0) 1152 128 = true := by decide +kernel

theorem s15_0_1280 : G33.spanB (G33.checked g15_0 l15_0) 1280 128 = true := by decide +kernel

theorem s15_0_1408 : G33.spanB (G33.checked g15_0 l15_0) 1408 128 = true := by decide +kernel

theorem s15_0_1536 : G33.spanB (G33.checked g15_0 l15_0) 1536 128 = true := by decide +kernel

theorem e15_0 : ∀ j, j < 1664 → G33.checked g15_0 l15_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_0_1408 (by omega) (by omega)
  exact G33.readSpan s15_0_1536 (by omega) (by omega)

theorem shut15_0 : G33.Shut 11 (15, 0) :=
  G33.finish (G33.packCert g15_0 a15_0 e15_0) (by
    intro t ht
    simp [l15_0] at ht)

def g15_1 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 1492383756749522590⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 4178775910927485927952⟩,
  ⟨97, 22, 9, 2482094992818802343865876802⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 174959542040213265832536644378660⟩,
  ⟨109, 76, 8, 164993530962488505303767445948224⟩,
  ⟨157, 28, 8, 23204014623795759141099959413844691119387971728⟩,
  ⟨157, 129, 8, 23272583777922335097446305992266140955360460960⟩,
  ⟨181, 19, 8, 145919483778019400857418615950246479238925972935656324⟩,
  ⟨181, 162, 8, 385186558245375114224795697241008497363952789169948818⟩,
  ⟨193, 81, 8, 3230704570291488601768335761619211888451203048303881093964⟩,
  ⟨193, 112, 8, 11389621291224863913093583352823996747248811578244497214528⟩,
  ⟨229, 107, 7, 577322986899561593823012123883422733627530419738699421594586660276635⟩,
  ⟨229, 122, 7, 215689450809487007173148761984842101849970898017887396892627304528418⟩,
  ⟨241, 64, 7, 1767710637192011487378967021499778972065684613840770111773139530938380805⟩]

def l15_1 : List (Nat × Nat) := []

theorem a15_1 : (g15_1).all (G33.approved 15 1 11) = true := by decide +kernel

theorem s15_1_0 : G33.spanB (G33.checked g15_1 l15_1) 0 128 = true := by decide +kernel

theorem s15_1_128 : G33.spanB (G33.checked g15_1 l15_1) 128 128 = true := by decide +kernel

theorem s15_1_256 : G33.spanB (G33.checked g15_1 l15_1) 256 128 = true := by decide +kernel

theorem s15_1_384 : G33.spanB (G33.checked g15_1 l15_1) 384 128 = true := by decide +kernel

theorem s15_1_512 : G33.spanB (G33.checked g15_1 l15_1) 512 128 = true := by decide +kernel

theorem s15_1_640 : G33.spanB (G33.checked g15_1 l15_1) 640 128 = true := by decide +kernel

theorem s15_1_768 : G33.spanB (G33.checked g15_1 l15_1) 768 128 = true := by decide +kernel

theorem s15_1_896 : G33.spanB (G33.checked g15_1 l15_1) 896 128 = true := by decide +kernel

theorem s15_1_1024 : G33.spanB (G33.checked g15_1 l15_1) 1024 128 = true := by decide +kernel

theorem s15_1_1152 : G33.spanB (G33.checked g15_1 l15_1) 1152 128 = true := by decide +kernel

theorem s15_1_1280 : G33.spanB (G33.checked g15_1 l15_1) 1280 128 = true := by decide +kernel

theorem s15_1_1408 : G33.spanB (G33.checked g15_1 l15_1) 1408 128 = true := by decide +kernel

theorem s15_1_1536 : G33.spanB (G33.checked g15_1 l15_1) 1536 128 = true := by decide +kernel

theorem e15_1 : ∀ j, j < 1664 → G33.checked g15_1 l15_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s15_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s15_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s15_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s15_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s15_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s15_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s15_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s15_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s15_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s15_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s15_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s15_1_1408 (by omega) (by omega)
  exact G33.readSpan s15_1_1536 (by omega) (by omega)

theorem shut15_1 : G33.Shut 11 (15, 1) :=
  G33.finish (G33.packCert g15_1 a15_1 e15_1) (by
    intro t ht
    simp [l15_1] at ht)

end QEG
