import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 30+19i, 30+20i, 30+21i, 30+22i, 31+0i, 31+1i, 31+2i, 31+3i, 31+4i, 31+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g30_19 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1752474268973154392⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 4769709749097488486942⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 82324330750202977733311627328⟩,
  ⟨97, 75, 9, 79886915695334382210901610755⟩,
  ⟨109, 33, 8, 494393338786247387250052802699648⟩,
  ⟨109, 76, 8, 289392024436859661586592447023136⟩,
  ⟨157, 28, 8, 2857656105944822636613012456492066598721195426⟩,
  ⟨157, 129, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨181, 19, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨181, 162, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨193, 81, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨193, 112, 8, 7077172787770423005847598405861501507827649626137527477347⟩,
  ⟨229, 107, 7, 112296104323874483825463285509736531114067416259151594638789075617081⟩,
  ⟨229, 122, 7, 232712274684007068374886618028574032371484700313256052243715068921228⟩,
  ⟨241, 64, 7, 2071172384275522624043771471399532044944851139431445370154784189897308703⟩,
  ⟨241, 177, 7, 1803236566242555732463017154461882682760726104298732652275186491519146402⟩]

def l30_19 : List (Nat × Nat) := []

theorem a30_19 : (g30_19).all (G33.approved 30 19 11) = true := by decide +kernel

theorem s30_19_0 : G33.spanB (G33.checked g30_19 l30_19) 0 128 = true := by decide +kernel

theorem s30_19_128 : G33.spanB (G33.checked g30_19 l30_19) 128 128 = true := by decide +kernel

theorem s30_19_256 : G33.spanB (G33.checked g30_19 l30_19) 256 128 = true := by decide +kernel

theorem s30_19_384 : G33.spanB (G33.checked g30_19 l30_19) 384 128 = true := by decide +kernel

theorem s30_19_512 : G33.spanB (G33.checked g30_19 l30_19) 512 128 = true := by decide +kernel

theorem s30_19_640 : G33.spanB (G33.checked g30_19 l30_19) 640 128 = true := by decide +kernel

theorem s30_19_768 : G33.spanB (G33.checked g30_19 l30_19) 768 128 = true := by decide +kernel

theorem s30_19_896 : G33.spanB (G33.checked g30_19 l30_19) 896 128 = true := by decide +kernel

theorem s30_19_1024 : G33.spanB (G33.checked g30_19 l30_19) 1024 128 = true := by decide +kernel

theorem s30_19_1152 : G33.spanB (G33.checked g30_19 l30_19) 1152 128 = true := by decide +kernel

theorem s30_19_1280 : G33.spanB (G33.checked g30_19 l30_19) 1280 128 = true := by decide +kernel

theorem s30_19_1408 : G33.spanB (G33.checked g30_19 l30_19) 1408 128 = true := by decide +kernel

theorem s30_19_1536 : G33.spanB (G33.checked g30_19 l30_19) 1536 128 = true := by decide +kernel

theorem e30_19 : ∀ j, j < 1664 → G33.checked g30_19 l30_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_19_1408 (by omega) (by omega)
  exact G33.readSpan s30_19_1536 (by omega) (by omega)

theorem shut30_19 : G33.Shut 11 (30, 19) :=
  G33.finish (G33.packCert g30_19 a30_19 e30_19) (by
    intro t ht
    simp [l30_19] at ht)

def g30_20 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 72058043671751936⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 2836197050213879858262⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 104639783245430526952011351274⟩,
  ⟨97, 75, 9, 32211455536192159187886633⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 83051777655338168035330327123236⟩,
  ⟨157, 28, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨157, 129, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨181, 19, 8, 1694272864339598908521883454053228298020294385798238529⟩,
  ⟨181, 162, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨193, 81, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨193, 112, 8, 9317784859275729231352399089305123684860254845392790956548⟩,
  ⟨229, 107, 7, 617157650419157636199702730760204008392519892843857430361368615201541⟩]

def l30_20 : List (Nat × Nat) := []

theorem a30_20 : (g30_20).all (G33.approved 30 20 11) = true := by decide +kernel

theorem s30_20_0 : G33.spanB (G33.checked g30_20 l30_20) 0 128 = true := by decide +kernel

theorem s30_20_128 : G33.spanB (G33.checked g30_20 l30_20) 128 128 = true := by decide +kernel

theorem s30_20_256 : G33.spanB (G33.checked g30_20 l30_20) 256 128 = true := by decide +kernel

theorem s30_20_384 : G33.spanB (G33.checked g30_20 l30_20) 384 128 = true := by decide +kernel

theorem s30_20_512 : G33.spanB (G33.checked g30_20 l30_20) 512 128 = true := by decide +kernel

theorem s30_20_640 : G33.spanB (G33.checked g30_20 l30_20) 640 128 = true := by decide +kernel

theorem s30_20_768 : G33.spanB (G33.checked g30_20 l30_20) 768 128 = true := by decide +kernel

theorem s30_20_896 : G33.spanB (G33.checked g30_20 l30_20) 896 128 = true := by decide +kernel

theorem s30_20_1024 : G33.spanB (G33.checked g30_20 l30_20) 1024 128 = true := by decide +kernel

theorem s30_20_1152 : G33.spanB (G33.checked g30_20 l30_20) 1152 128 = true := by decide +kernel

theorem s30_20_1280 : G33.spanB (G33.checked g30_20 l30_20) 1280 128 = true := by decide +kernel

theorem s30_20_1408 : G33.spanB (G33.checked g30_20 l30_20) 1408 128 = true := by decide +kernel

theorem s30_20_1536 : G33.spanB (G33.checked g30_20 l30_20) 1536 128 = true := by decide +kernel

theorem e30_20 : ∀ j, j < 1664 → G33.checked g30_20 l30_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_20_1408 (by omega) (by omega)
  exact G33.readSpan s30_20_1536 (by omega) (by omega)

theorem shut30_20 : G33.Shut 11 (30, 20) :=
  G33.finish (G33.packCert g30_20 a30_20 e30_20) (by
    intro t ht
    simp [l30_20] at ht)

def g30_21 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 1603271122103063098⟩,
  ⟨73, 27, 9, 1125416351094983473172⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 114356197494416779239247005882⟩,
  ⟨97, 75, 9, 27971407857486238550571828394⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 250539849349475083259616227119616⟩,
  ⟨157, 28, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨157, 129, 8, 92081356032988624942651039804139593374809743760⟩,
  ⟨181, 19, 8, 792656869650801159014918406788535405735651126255093379⟩,
  ⟨181, 162, 8, 2790025087203899434557699859245838994283148373899101427⟩,
  ⟨193, 81, 8, 6510299407303118122357612304660779763599682284988173392976⟩,
  ⟨193, 112, 8, 214762172195263951072718368293061436734757097853062087726⟩,
  ⟨229, 107, 7, 113487804348719186337422395731404748037038247453612439564219672830081⟩,
  ⟨229, 122, 7, 404512155439429411519766813441095181241479194618359761987218251467080⟩]

def l30_21 : List (Nat × Nat) := []

theorem a30_21 : (g30_21).all (G33.approved 30 21 11) = true := by decide +kernel

theorem s30_21_0 : G33.spanB (G33.checked g30_21 l30_21) 0 128 = true := by decide +kernel

theorem s30_21_128 : G33.spanB (G33.checked g30_21 l30_21) 128 128 = true := by decide +kernel

theorem s30_21_256 : G33.spanB (G33.checked g30_21 l30_21) 256 128 = true := by decide +kernel

theorem s30_21_384 : G33.spanB (G33.checked g30_21 l30_21) 384 128 = true := by decide +kernel

theorem s30_21_512 : G33.spanB (G33.checked g30_21 l30_21) 512 128 = true := by decide +kernel

theorem s30_21_640 : G33.spanB (G33.checked g30_21 l30_21) 640 128 = true := by decide +kernel

theorem s30_21_768 : G33.spanB (G33.checked g30_21 l30_21) 768 128 = true := by decide +kernel

theorem s30_21_896 : G33.spanB (G33.checked g30_21 l30_21) 896 128 = true := by decide +kernel

theorem s30_21_1024 : G33.spanB (G33.checked g30_21 l30_21) 1024 128 = true := by decide +kernel

theorem s30_21_1152 : G33.spanB (G33.checked g30_21 l30_21) 1152 128 = true := by decide +kernel

theorem s30_21_1280 : G33.spanB (G33.checked g30_21 l30_21) 1280 128 = true := by decide +kernel

theorem s30_21_1408 : G33.spanB (G33.checked g30_21 l30_21) 1408 128 = true := by decide +kernel

theorem s30_21_1536 : G33.spanB (G33.checked g30_21 l30_21) 1536 128 = true := by decide +kernel

theorem e30_21 : ∀ j, j < 1664 → G33.checked g30_21 l30_21 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_21_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_21_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_21_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_21_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_21_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_21_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_21_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_21_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_21_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_21_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_21_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_21_1408 (by omega) (by omega)
  exact G33.readSpan s30_21_1536 (by omega) (by omega)

theorem shut30_21 : G33.Shut 11 (30, 21) :=
  G33.finish (G33.packCert g30_21 a30_21 e30_21) (by
    intro t ht
    simp [l30_21] at ht)

def g30_22 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 1063567616133453526⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 5539471731418081267142199360⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 103005873014161969412406165913864⟩,
  ⟨157, 28, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨157, 129, 8, 116612002691435887632469696966771805399630351220⟩,
  ⟨181, 19, 8, 506970078174406243482909144799931333489398697341207061⟩,
  ⟨181, 162, 8, 2318269090281113765809446067068832677035085237244662979⟩,
  ⟨193, 81, 8, 3141898553476556515127198247949534283623563914411191968104⟩,
  ⟨193, 112, 8, 3019234997952893257560997378512209472269065289282716075016⟩,
  ⟨229, 107, 7, 83750808500770651957246053593494369528055417694772547794195112842392⟩,
  ⟨229, 122, 7, 552762664778441350433006199874741471605688427214146415921940610032929⟩]

def l30_22 : List (Nat × Nat) := []

theorem a30_22 : (g30_22).all (G33.approved 30 22 11) = true := by decide +kernel

theorem s30_22_0 : G33.spanB (G33.checked g30_22 l30_22) 0 128 = true := by decide +kernel

theorem s30_22_128 : G33.spanB (G33.checked g30_22 l30_22) 128 128 = true := by decide +kernel

theorem s30_22_256 : G33.spanB (G33.checked g30_22 l30_22) 256 128 = true := by decide +kernel

theorem s30_22_384 : G33.spanB (G33.checked g30_22 l30_22) 384 128 = true := by decide +kernel

theorem s30_22_512 : G33.spanB (G33.checked g30_22 l30_22) 512 128 = true := by decide +kernel

theorem s30_22_640 : G33.spanB (G33.checked g30_22 l30_22) 640 128 = true := by decide +kernel

theorem s30_22_768 : G33.spanB (G33.checked g30_22 l30_22) 768 128 = true := by decide +kernel

theorem s30_22_896 : G33.spanB (G33.checked g30_22 l30_22) 896 128 = true := by decide +kernel

theorem s30_22_1024 : G33.spanB (G33.checked g30_22 l30_22) 1024 128 = true := by decide +kernel

theorem s30_22_1152 : G33.spanB (G33.checked g30_22 l30_22) 1152 128 = true := by decide +kernel

theorem s30_22_1280 : G33.spanB (G33.checked g30_22 l30_22) 1280 128 = true := by decide +kernel

theorem s30_22_1408 : G33.spanB (G33.checked g30_22 l30_22) 1408 128 = true := by decide +kernel

theorem s30_22_1536 : G33.spanB (G33.checked g30_22 l30_22) 1536 128 = true := by decide +kernel

theorem e30_22 : ∀ j, j < 1664 → G33.checked g30_22 l30_22 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s30_22_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s30_22_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s30_22_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s30_22_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s30_22_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s30_22_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s30_22_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s30_22_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s30_22_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s30_22_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s30_22_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s30_22_1408 (by omega) (by omega)
  exact G33.readSpan s30_22_1536 (by omega) (by omega)

theorem shut30_22 : G33.Shut 11 (30, 22) :=
  G33.finish (G33.packCert g30_22 a30_22 e30_22) (by
    intro t ht
    simp [l30_22] at ht)

def g31_0 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 1921965336199653982274⟩,
  ⟨97, 22, 9, 50238520734370324090439862790⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 63125421453005259892399314375718⟩,
  ⟨109, 76, 8, 63125421453005259892399314375718⟩,
  ⟨157, 28, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨157, 129, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨181, 19, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨181, 162, 8, 2683270617914571770011691911698453784635576326133189265⟩,
  ⟨193, 81, 8, 5596682520812991667160552999605373997148301559447587455284⟩,
  ⟨193, 112, 8, 5596682520812991667160552999605373997148301559447587455284⟩,
  ⟨229, 107, 7, 541736484016901904151273000914484704592097320753747232434941666525840⟩,
  ⟨229, 122, 7, 541736484016901904151273000914484704592097320753747232434941666525840⟩,
  ⟨241, 64, 7, 2680278282095748259517851777601450071781216363043153645643776888319077576⟩,
  ⟨241, 177, 7, 2680278282095748259517851777601450071781216363043153645643776888319077576⟩,
  ⟨277, 60, 7, 220127897020054436427979659194427534517876716566518341548368479663371008112529836224⟩,
  ⟨277, 217, 7, 220127897020054436427979659194427534517876716566518341548368479663371008112529836224⟩,
  ⟨313, 25, 7, 1589975725597493268121509079484318131364769611064585768398845185997349787319373337983498348004⟩]

def l31_0 : List (Nat × Nat) := []

theorem a31_0 : (g31_0).all (G33.approved 31 0 11) = true := by decide +kernel

theorem s31_0_0 : G33.spanB (G33.checked g31_0 l31_0) 0 128 = true := by decide +kernel

theorem s31_0_128 : G33.spanB (G33.checked g31_0 l31_0) 128 128 = true := by decide +kernel

theorem s31_0_256 : G33.spanB (G33.checked g31_0 l31_0) 256 128 = true := by decide +kernel

theorem s31_0_384 : G33.spanB (G33.checked g31_0 l31_0) 384 128 = true := by decide +kernel

theorem s31_0_512 : G33.spanB (G33.checked g31_0 l31_0) 512 128 = true := by decide +kernel

theorem s31_0_640 : G33.spanB (G33.checked g31_0 l31_0) 640 128 = true := by decide +kernel

theorem s31_0_768 : G33.spanB (G33.checked g31_0 l31_0) 768 128 = true := by decide +kernel

theorem s31_0_896 : G33.spanB (G33.checked g31_0 l31_0) 896 128 = true := by decide +kernel

theorem s31_0_1024 : G33.spanB (G33.checked g31_0 l31_0) 1024 128 = true := by decide +kernel

theorem s31_0_1152 : G33.spanB (G33.checked g31_0 l31_0) 1152 128 = true := by decide +kernel

theorem s31_0_1280 : G33.spanB (G33.checked g31_0 l31_0) 1280 128 = true := by decide +kernel

theorem s31_0_1408 : G33.spanB (G33.checked g31_0 l31_0) 1408 128 = true := by decide +kernel

theorem s31_0_1536 : G33.spanB (G33.checked g31_0 l31_0) 1536 128 = true := by decide +kernel

theorem e31_0 : ∀ j, j < 1664 → G33.checked g31_0 l31_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_0_1408 (by omega) (by omega)
  exact G33.readSpan s31_0_1536 (by omega) (by omega)

theorem shut31_0 : G33.Shut 11 (31, 0) :=
  G33.finish (G33.packCert g31_0 a31_0 e31_0) (by
    intro t ht
    simp [l31_0] at ht)

def g31_1 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 46006609920⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 27971407857486238550571828394⟩,
  ⟨97, 75, 9, 56075434448839902036503301730⟩,
  ⟨109, 33, 8, 83072026981828461281936474768931⟩,
  ⟨109, 76, 8, 203040119791100419818609037750665⟩,
  ⟨157, 28, 8, 547849892942427098039444807881941350937497603⟩,
  ⟨157, 129, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨181, 19, 8, 149713120750778638662306166306292272724945635540734338⟩,
  ⟨181, 162, 8, 1689739288775007466487891138980118830098459078352210372⟩,
  ⟨193, 81, 8, 82613944866327670186869862724916278133351046618231801857⟩,
  ⟨193, 112, 8, 2209858760807146672541178691947083562315935896834978566145⟩,
  ⟨229, 107, 7, 35889106836388635711018563966705903900062203699857550230118727458896⟩,
  ⟨229, 122, 7, 96847946694670317710575256739340160267867982257023054997726943877504⟩]

def l31_1 : List (Nat × Nat) := []

theorem a31_1 : (g31_1).all (G33.approved 31 1 11) = true := by decide +kernel

theorem s31_1_0 : G33.spanB (G33.checked g31_1 l31_1) 0 128 = true := by decide +kernel

theorem s31_1_128 : G33.spanB (G33.checked g31_1 l31_1) 128 128 = true := by decide +kernel

theorem s31_1_256 : G33.spanB (G33.checked g31_1 l31_1) 256 128 = true := by decide +kernel

theorem s31_1_384 : G33.spanB (G33.checked g31_1 l31_1) 384 128 = true := by decide +kernel

theorem s31_1_512 : G33.spanB (G33.checked g31_1 l31_1) 512 128 = true := by decide +kernel

theorem s31_1_640 : G33.spanB (G33.checked g31_1 l31_1) 640 128 = true := by decide +kernel

theorem s31_1_768 : G33.spanB (G33.checked g31_1 l31_1) 768 128 = true := by decide +kernel

theorem s31_1_896 : G33.spanB (G33.checked g31_1 l31_1) 896 128 = true := by decide +kernel

theorem s31_1_1024 : G33.spanB (G33.checked g31_1 l31_1) 1024 128 = true := by decide +kernel

theorem s31_1_1152 : G33.spanB (G33.checked g31_1 l31_1) 1152 128 = true := by decide +kernel

theorem s31_1_1280 : G33.spanB (G33.checked g31_1 l31_1) 1280 128 = true := by decide +kernel

theorem s31_1_1408 : G33.spanB (G33.checked g31_1 l31_1) 1408 128 = true := by decide +kernel

theorem s31_1_1536 : G33.spanB (G33.checked g31_1 l31_1) 1536 128 = true := by decide +kernel

theorem e31_1 : ∀ j, j < 1664 → G33.checked g31_1 l31_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_1_1408 (by omega) (by omega)
  exact G33.readSpan s31_1_1536 (by omega) (by omega)

theorem shut31_1 : G33.Shut 11 (31, 1) :=
  G33.finish (G33.packCert g31_1 a31_1 e31_1) (by
    intro t ht
    simp [l31_1] at ht)

def g31_2 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 16743794376⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 32211455536192159187886633⟩,
  ⟨97, 75, 9, 50143388594986066453230805764⟩,
  ⟨109, 33, 8, 49557337521901917381752095116168⟩,
  ⟨109, 76, 8, 93274004336369293244742506709192⟩,
  ⟨157, 28, 8, 13592991575306041339354076717518345069799809282⟩,
  ⟨157, 129, 8, 46484916998943597132005559233816440122684507802⟩,
  ⟨181, 19, 8, 1704918087480684512088231073406245839062543577289737472⟩,
  ⟨181, 162, 8, 2790025087203899434557699859245838994283148373899101427⟩,
  ⟨193, 81, 8, 7928380016931740865137656718749585307208898980914647821067⟩,
  ⟨193, 112, 8, 1374702530254548827674180347155331018587541706143649244864⟩,
  ⟨229, 107, 7, 307169686507824000391353552216064286873260799239962826425549812013169⟩]

def l31_2 : List (Nat × Nat) := []

theorem a31_2 : (g31_2).all (G33.approved 31 2 11) = true := by decide +kernel

theorem s31_2_0 : G33.spanB (G33.checked g31_2 l31_2) 0 128 = true := by decide +kernel

theorem s31_2_128 : G33.spanB (G33.checked g31_2 l31_2) 128 128 = true := by decide +kernel

theorem s31_2_256 : G33.spanB (G33.checked g31_2 l31_2) 256 128 = true := by decide +kernel

theorem s31_2_384 : G33.spanB (G33.checked g31_2 l31_2) 384 128 = true := by decide +kernel

theorem s31_2_512 : G33.spanB (G33.checked g31_2 l31_2) 512 128 = true := by decide +kernel

theorem s31_2_640 : G33.spanB (G33.checked g31_2 l31_2) 640 128 = true := by decide +kernel

theorem s31_2_768 : G33.spanB (G33.checked g31_2 l31_2) 768 128 = true := by decide +kernel

theorem s31_2_896 : G33.spanB (G33.checked g31_2 l31_2) 896 128 = true := by decide +kernel

theorem s31_2_1024 : G33.spanB (G33.checked g31_2 l31_2) 1024 128 = true := by decide +kernel

theorem s31_2_1152 : G33.spanB (G33.checked g31_2 l31_2) 1152 128 = true := by decide +kernel

theorem s31_2_1280 : G33.spanB (G33.checked g31_2 l31_2) 1280 128 = true := by decide +kernel

theorem s31_2_1408 : G33.spanB (G33.checked g31_2 l31_2) 1408 128 = true := by decide +kernel

theorem s31_2_1536 : G33.spanB (G33.checked g31_2 l31_2) 1536 128 = true := by decide +kernel

theorem e31_2 : ∀ j, j < 1664 → G33.checked g31_2 l31_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_2_1408 (by omega) (by omega)
  exact G33.readSpan s31_2_1536 (by omega) (by omega)

theorem shut31_2 : G33.Shut 11 (31, 2) :=
  G33.finish (G33.packCert g31_2 a31_2 e31_2) (by
    intro t ht
    simp [l31_2] at ht)

def g31_3 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 52078859674⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 1939225320601191276686⟩,
  ⟨97, 22, 9, 79886915695334382210901610755⟩,
  ⟨97, 75, 9, 23329864984186832636912943184⟩,
  ⟨109, 33, 8, 409055011240080379586510135369760⟩,
  ⟨109, 76, 8, 94768049934157039347237984145417⟩,
  ⟨157, 28, 8, 66814778479341241717239957080096506416845696394⟩,
  ⟨157, 129, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨181, 19, 8, 768522976431734922755032553984910986803782823046106656⟩,
  ⟨181, 162, 8, 2318269090281113765809446067068832677035085237244662979⟩,
  ⟨193, 81, 8, 6417334404670056486789171743722706641352014380723989249⟩,
  ⟨193, 112, 8, 6280645635734246272703049821441382404311180190876548881068⟩,
  ⟨229, 107, 7, 221159386965475402983039845055376383985224576735831243567617072989543⟩,
  ⟨229, 122, 7, 567995803460018332302109459604019876440154199008726559794298148229217⟩,
  ⟨241, 64, 7, 1958465485133680474482780335312171436355352630242523769508376713904592068⟩]

def l31_3 : List (Nat × Nat) := []

theorem a31_3 : (g31_3).all (G33.approved 31 3 11) = true := by decide +kernel

theorem s31_3_0 : G33.spanB (G33.checked g31_3 l31_3) 0 128 = true := by decide +kernel

theorem s31_3_128 : G33.spanB (G33.checked g31_3 l31_3) 128 128 = true := by decide +kernel

theorem s31_3_256 : G33.spanB (G33.checked g31_3 l31_3) 256 128 = true := by decide +kernel

theorem s31_3_384 : G33.spanB (G33.checked g31_3 l31_3) 384 128 = true := by decide +kernel

theorem s31_3_512 : G33.spanB (G33.checked g31_3 l31_3) 512 128 = true := by decide +kernel

theorem s31_3_640 : G33.spanB (G33.checked g31_3 l31_3) 640 128 = true := by decide +kernel

theorem s31_3_768 : G33.spanB (G33.checked g31_3 l31_3) 768 128 = true := by decide +kernel

theorem s31_3_896 : G33.spanB (G33.checked g31_3 l31_3) 896 128 = true := by decide +kernel

theorem s31_3_1024 : G33.spanB (G33.checked g31_3 l31_3) 1024 128 = true := by decide +kernel

theorem s31_3_1152 : G33.spanB (G33.checked g31_3 l31_3) 1152 128 = true := by decide +kernel

theorem s31_3_1280 : G33.spanB (G33.checked g31_3 l31_3) 1280 128 = true := by decide +kernel

theorem s31_3_1408 : G33.spanB (G33.checked g31_3 l31_3) 1408 128 = true := by decide +kernel

theorem s31_3_1536 : G33.spanB (G33.checked g31_3 l31_3) 1536 128 = true := by decide +kernel

theorem e31_3 : ∀ j, j < 1664 → G33.checked g31_3 l31_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_3_1408 (by omega) (by omega)
  exact G33.readSpan s31_3_1536 (by omega) (by omega)

theorem shut31_3 : G33.Shut 11 (31, 3) :=
  G33.finish (G33.packCert g31_3 a31_3 e31_3) (by
    intro t ht
    simp [l31_3] at ht)

def g31_4 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 1721965954347017982722⟩,
  ⟨97, 22, 9, 25099004005659299691764211713⟩,
  ⟨97, 75, 9, 49894846123303265566216842754⟩,
  ⟨109, 33, 8, 21391924433254921290867094802593⟩,
  ⟨109, 76, 8, 83670597992894213152881155074425⟩,
  ⟨157, 28, 8, 23675519729265248195728420868109047428322173405⟩,
  ⟨157, 129, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨181, 19, 8, 178984607986240860841433400562558272608413539779468069⟩,
  ⟨181, 162, 8, 708278892258645789961021094138207763677572660319497434⟩,
  ⟨193, 81, 8, 4364810775177051316890511348363686187590220237425250142364⟩,
  ⟨193, 112, 8, 6444645209893645278234295038383054372316310397404535873600⟩,
  ⟨229, 107, 7, 598173817294769150589913994626835989183169840910447603827186570953307⟩,
  ⟨229, 122, 7, 40657153920533590015072657051390273986769409273098562350308957332011⟩,
  ⟨241, 64, 7, 1823593224146372528728041521067826352888329532517700380612739314502500422⟩]

def l31_4 : List (Nat × Nat) := []

theorem a31_4 : (g31_4).all (G33.approved 31 4 11) = true := by decide +kernel

theorem s31_4_0 : G33.spanB (G33.checked g31_4 l31_4) 0 128 = true := by decide +kernel

theorem s31_4_128 : G33.spanB (G33.checked g31_4 l31_4) 128 128 = true := by decide +kernel

theorem s31_4_256 : G33.spanB (G33.checked g31_4 l31_4) 256 128 = true := by decide +kernel

theorem s31_4_384 : G33.spanB (G33.checked g31_4 l31_4) 384 128 = true := by decide +kernel

theorem s31_4_512 : G33.spanB (G33.checked g31_4 l31_4) 512 128 = true := by decide +kernel

theorem s31_4_640 : G33.spanB (G33.checked g31_4 l31_4) 640 128 = true := by decide +kernel

theorem s31_4_768 : G33.spanB (G33.checked g31_4 l31_4) 768 128 = true := by decide +kernel

theorem s31_4_896 : G33.spanB (G33.checked g31_4 l31_4) 896 128 = true := by decide +kernel

theorem s31_4_1024 : G33.spanB (G33.checked g31_4 l31_4) 1024 128 = true := by decide +kernel

theorem s31_4_1152 : G33.spanB (G33.checked g31_4 l31_4) 1152 128 = true := by decide +kernel

theorem s31_4_1280 : G33.spanB (G33.checked g31_4 l31_4) 1280 128 = true := by decide +kernel

theorem s31_4_1408 : G33.spanB (G33.checked g31_4 l31_4) 1408 128 = true := by decide +kernel

theorem s31_4_1536 : G33.spanB (G33.checked g31_4 l31_4) 1536 128 = true := by decide +kernel

theorem e31_4 : ∀ j, j < 1664 → G33.checked g31_4 l31_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_4_1408 (by omega) (by omega)
  exact G33.readSpan s31_4_1536 (by omega) (by omega)

theorem shut31_4 : G33.Shut 11 (31, 4) :=
  G33.finish (G33.packCert g31_4 a31_4 e31_4) (by
    intro t ht
    simp [l31_4] at ht)

def g31_5 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 4870491368889959854168⟩,
  ⟨97, 22, 9, 105393097838348297599987620200⟩,
  ⟨97, 75, 9, 50373750854901302928747594337⟩,
  ⟨109, 33, 8, 147124087283907972610722881629394⟩,
  ⟨109, 76, 8, 336244874813032752188755113214258⟩,
  ⟨157, 28, 8, 84943676130053509047824630074375896013963094281⟩,
  ⟨157, 129, 8, 139525372363633062742953753221887330083244627012⟩,
  ⟨181, 19, 8, 354837681673794951600918664946613326939187006104156488⟩,
  ⟨181, 162, 8, 1922039806349895503282060232601409460467972087683764373⟩,
  ⟨193, 81, 8, 4156896676767008071043589015755370354732020229126230377⟩,
  ⟨193, 112, 8, 219734475749293117151774021906523430239138036861538341008⟩,
  ⟨229, 107, 7, 664338091026608389931437429501937001597058268471795193690283715906827⟩,
  ⟨229, 122, 7, 225249844535098168494849096879573151548167622488919926099825161980812⟩]

def l31_5 : List (Nat × Nat) := []

theorem a31_5 : (g31_5).all (G33.approved 31 5 11) = true := by decide +kernel

theorem s31_5_0 : G33.spanB (G33.checked g31_5 l31_5) 0 128 = true := by decide +kernel

theorem s31_5_128 : G33.spanB (G33.checked g31_5 l31_5) 128 128 = true := by decide +kernel

theorem s31_5_256 : G33.spanB (G33.checked g31_5 l31_5) 256 128 = true := by decide +kernel

theorem s31_5_384 : G33.spanB (G33.checked g31_5 l31_5) 384 128 = true := by decide +kernel

theorem s31_5_512 : G33.spanB (G33.checked g31_5 l31_5) 512 128 = true := by decide +kernel

theorem s31_5_640 : G33.spanB (G33.checked g31_5 l31_5) 640 128 = true := by decide +kernel

theorem s31_5_768 : G33.spanB (G33.checked g31_5 l31_5) 768 128 = true := by decide +kernel

theorem s31_5_896 : G33.spanB (G33.checked g31_5 l31_5) 896 128 = true := by decide +kernel

theorem s31_5_1024 : G33.spanB (G33.checked g31_5 l31_5) 1024 128 = true := by decide +kernel

theorem s31_5_1152 : G33.spanB (G33.checked g31_5 l31_5) 1152 128 = true := by decide +kernel

theorem s31_5_1280 : G33.spanB (G33.checked g31_5 l31_5) 1280 128 = true := by decide +kernel

theorem s31_5_1408 : G33.spanB (G33.checked g31_5 l31_5) 1408 128 = true := by decide +kernel

theorem s31_5_1536 : G33.spanB (G33.checked g31_5 l31_5) 1536 128 = true := by decide +kernel

theorem e31_5 : ∀ j, j < 1664 → G33.checked g31_5 l31_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s31_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s31_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s31_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s31_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s31_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s31_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s31_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s31_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s31_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s31_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s31_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s31_5_1408 (by omega) (by omega)
  exact G33.readSpan s31_5_1536 (by omega) (by omega)

theorem shut31_5 : G33.Shut 11 (31, 5) :=
  G33.finish (G33.packCert g31_5 a31_5 e31_5) (by
    intro t ht
    simp [l31_5] at ht)

end QEG
