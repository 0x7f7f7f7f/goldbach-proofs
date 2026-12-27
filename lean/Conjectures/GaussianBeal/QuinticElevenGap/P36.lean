import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 26+11i, 26+12i, 26+13i, 26+14i, 26+15i, 26+16i, 26+17i, 26+18i, 26+19i, 26+20i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g26_11 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 1239618005210603529⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 85622268134334961732016779416⟩,
  ⟨97, 75, 9, 32211455536192159187886633⟩,
  ⟨109, 33, 8, 1592051782192587488153697042544⟩,
  ⟨109, 76, 8, 348736702265949089667020365324992⟩,
  ⟨157, 28, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨157, 129, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨181, 19, 8, 2701033820680725213173070037645703134111514740801525332⟩,
  ⟨181, 162, 8, 2733150253202620955920103674914141116207831041890731408⟩,
  ⟨193, 81, 8, 865191853125358718720332845658273369979214237774643019068⟩,
  ⟨193, 112, 8, 198460160230098384491853512105580275451547989475601853826⟩,
  ⟨229, 107, 7, 232712274684007068374886618028574032371484700313256052243715068921228⟩,
  ⟨229, 122, 7, 605128143206739973698281226436356990920251989690310708120620544950834⟩,
  ⟨241, 64, 7, 27634816232358772152456843264832521963836354575100989188497712613452596⟩]

def l26_11 : List (Nat × Nat) := []

theorem a26_11 : (g26_11).all (G33.approved 26 11 11) = true := by decide +kernel

theorem s26_11_0 : G33.spanB (G33.checked g26_11 l26_11) 0 128 = true := by decide +kernel

theorem s26_11_128 : G33.spanB (G33.checked g26_11 l26_11) 128 128 = true := by decide +kernel

theorem s26_11_256 : G33.spanB (G33.checked g26_11 l26_11) 256 128 = true := by decide +kernel

theorem s26_11_384 : G33.spanB (G33.checked g26_11 l26_11) 384 128 = true := by decide +kernel

theorem s26_11_512 : G33.spanB (G33.checked g26_11 l26_11) 512 128 = true := by decide +kernel

theorem s26_11_640 : G33.spanB (G33.checked g26_11 l26_11) 640 128 = true := by decide +kernel

theorem s26_11_768 : G33.spanB (G33.checked g26_11 l26_11) 768 128 = true := by decide +kernel

theorem s26_11_896 : G33.spanB (G33.checked g26_11 l26_11) 896 128 = true := by decide +kernel

theorem s26_11_1024 : G33.spanB (G33.checked g26_11 l26_11) 1024 128 = true := by decide +kernel

theorem s26_11_1152 : G33.spanB (G33.checked g26_11 l26_11) 1152 128 = true := by decide +kernel

theorem s26_11_1280 : G33.spanB (G33.checked g26_11 l26_11) 1280 128 = true := by decide +kernel

theorem s26_11_1408 : G33.spanB (G33.checked g26_11 l26_11) 1408 128 = true := by decide +kernel

theorem s26_11_1536 : G33.spanB (G33.checked g26_11 l26_11) 1536 128 = true := by decide +kernel

theorem e26_11 : ∀ j, j < 1664 → G33.checked g26_11 l26_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_11_1408 (by omega) (by omega)
  exact G33.readSpan s26_11_1536 (by omega) (by omega)

theorem shut26_11 : G33.Shut 11 (26, 11) :=
  G33.finish (G33.packCert g26_11 a26_11 e26_11) (by
    intro t ht
    simp [l26_11] at ht)

def g26_12 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 289180989854859826⟩,
  ⟨73, 27, 9, 2808880319038849756872⟩,
  ⟨73, 46, 9, 5018602448409779529758⟩,
  ⟨97, 22, 9, 85041967743663665161590943933⟩,
  ⟨97, 75, 9, 27971407857486238550571828394⟩,
  ⟨109, 33, 8, 332293011063157393407025756703258⟩,
  ⟨109, 76, 8, 20158884132999307469591362609249⟩,
  ⟨157, 28, 8, 139525372363633062742953753221887330083244627012⟩,
  ⟨157, 129, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨181, 19, 8, 44874908871917779898845184727203950565108505428996⟩,
  ⟨181, 162, 8, 2423710967019794327378733053950065675967141739105583616⟩,
  ⟨193, 81, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨193, 112, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨229, 107, 7, 505578524964175845276559281919682521257897925730457360488414128081671⟩]

def l26_12 : List (Nat × Nat) := []

theorem a26_12 : (g26_12).all (G33.approved 26 12 11) = true := by decide +kernel

theorem s26_12_0 : G33.spanB (G33.checked g26_12 l26_12) 0 128 = true := by decide +kernel

theorem s26_12_128 : G33.spanB (G33.checked g26_12 l26_12) 128 128 = true := by decide +kernel

theorem s26_12_256 : G33.spanB (G33.checked g26_12 l26_12) 256 128 = true := by decide +kernel

theorem s26_12_384 : G33.spanB (G33.checked g26_12 l26_12) 384 128 = true := by decide +kernel

theorem s26_12_512 : G33.spanB (G33.checked g26_12 l26_12) 512 128 = true := by decide +kernel

theorem s26_12_640 : G33.spanB (G33.checked g26_12 l26_12) 640 128 = true := by decide +kernel

theorem s26_12_768 : G33.spanB (G33.checked g26_12 l26_12) 768 128 = true := by decide +kernel

theorem s26_12_896 : G33.spanB (G33.checked g26_12 l26_12) 896 128 = true := by decide +kernel

theorem s26_12_1024 : G33.spanB (G33.checked g26_12 l26_12) 1024 128 = true := by decide +kernel

theorem s26_12_1152 : G33.spanB (G33.checked g26_12 l26_12) 1152 128 = true := by decide +kernel

theorem s26_12_1280 : G33.spanB (G33.checked g26_12 l26_12) 1280 128 = true := by decide +kernel

theorem s26_12_1408 : G33.spanB (G33.checked g26_12 l26_12) 1408 128 = true := by decide +kernel

theorem s26_12_1536 : G33.spanB (G33.checked g26_12 l26_12) 1536 128 = true := by decide +kernel

theorem e26_12 : ∀ j, j < 1664 → G33.checked g26_12 l26_12 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_12_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_12_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_12_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_12_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_12_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_12_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_12_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_12_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_12_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_12_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_12_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_12_1408 (by omega) (by omega)
  exact G33.readSpan s26_12_1536 (by omega) (by omega)

theorem shut26_12 : G33.Shut 11 (26, 12) :=
  G33.finish (G33.packCert g26_12 a26_12 e26_12) (by
    intro t ht
    simp [l26_12] at ht)

def g26_13 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 229108037791757344⟩,
  ⟨61, 50, 9, 468520613507764870⟩,
  ⟨73, 27, 9, 609089407597419709724⟩,
  ⟨73, 46, 9, 526495861070182812448⟩,
  ⟨97, 22, 9, 45058142330897661074510271752⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 548204495640257580901981669031973⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨157, 129, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨181, 19, 8, 591555591662007534316778881664065914796494231034832124⟩,
  ⟨181, 162, 8, 205805920331595352734530302209281873043354504688674377⟩,
  ⟨193, 81, 8, 501893122701326454585189632716867539750576317621450633554⟩,
  ⟨193, 112, 8, 332585480859667782587200886657650396281003204464527810672⟩,
  ⟨229, 107, 7, 117723628843936330756241702345125419659619772245222542594023437303857⟩,
  ⟨229, 122, 7, 114655480093357356727714033339183368916396034310552043373305504761480⟩,
  ⟨241, 64, 7, 1038767591146845896079286092186521765625652108989313835777080574463207939⟩,
  ⟨241, 177, 7, 887698673506894491734879370519345654395823211440731780513313724401058090⟩,
  ⟨277, 60, 7, 34861760703945954841290424462244370264452666335673884174166087245438670329161687114⟩]

def l26_13 : List (Nat × Nat) := []

theorem a26_13 : (g26_13).all (G33.approved 26 13 11) = true := by decide +kernel

theorem s26_13_0 : G33.spanB (G33.checked g26_13 l26_13) 0 128 = true := by decide +kernel

theorem s26_13_128 : G33.spanB (G33.checked g26_13 l26_13) 128 128 = true := by decide +kernel

theorem s26_13_256 : G33.spanB (G33.checked g26_13 l26_13) 256 128 = true := by decide +kernel

theorem s26_13_384 : G33.spanB (G33.checked g26_13 l26_13) 384 128 = true := by decide +kernel

theorem s26_13_512 : G33.spanB (G33.checked g26_13 l26_13) 512 128 = true := by decide +kernel

theorem s26_13_640 : G33.spanB (G33.checked g26_13 l26_13) 640 128 = true := by decide +kernel

theorem s26_13_768 : G33.spanB (G33.checked g26_13 l26_13) 768 128 = true := by decide +kernel

theorem s26_13_896 : G33.spanB (G33.checked g26_13 l26_13) 896 128 = true := by decide +kernel

theorem s26_13_1024 : G33.spanB (G33.checked g26_13 l26_13) 1024 128 = true := by decide +kernel

theorem s26_13_1152 : G33.spanB (G33.checked g26_13 l26_13) 1152 128 = true := by decide +kernel

theorem s26_13_1280 : G33.spanB (G33.checked g26_13 l26_13) 1280 128 = true := by decide +kernel

theorem s26_13_1408 : G33.spanB (G33.checked g26_13 l26_13) 1408 128 = true := by decide +kernel

theorem s26_13_1536 : G33.spanB (G33.checked g26_13 l26_13) 1536 128 = true := by decide +kernel

theorem e26_13 : ∀ j, j < 1664 → G33.checked g26_13 l26_13 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_13_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_13_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_13_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_13_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_13_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_13_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_13_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_13_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_13_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_13_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_13_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_13_1408 (by omega) (by omega)
  exact G33.readSpan s26_13_1536 (by omega) (by omega)

theorem shut26_13 : G33.Shut 11 (26, 13) :=
  G33.finish (G33.packCert g26_13 a26_13 e26_13) (by
    intro t ht
    simp [l26_13] at ht)

def g26_14 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 82190738863137793⟩,
  ⟨61, 50, 9, 12790083061022752⟩,
  ⟨73, 27, 9, 4983071160895038410896⟩,
  ⟨73, 46, 9, 1125416351094983473172⟩,
  ⟨97, 22, 9, 14856575004485752871897586482⟩,
  ⟨97, 75, 9, 56075434448839902036503301730⟩,
  ⟨109, 33, 8, 20653804141633892945455143798940⟩,
  ⟨109, 76, 8, 529894126590076699003748065411351⟩,
  ⟨157, 28, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨157, 129, 8, 161828368952207117777248865154734591293585371138⟩,
  ⟨181, 19, 8, 2324196827408494127623643795919244029299721612342329472⟩,
  ⟨181, 162, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨193, 81, 8, 9474251144575297587598664326130297487277766940696680614186⟩,
  ⟨193, 112, 8, 4156896676767008071043589015755370354732020229126230377⟩,
  ⟨229, 107, 7, 347125382849879959449895556597169934922446982621097389404495682765648⟩]

def l26_14 : List (Nat × Nat) := []

theorem a26_14 : (g26_14).all (G33.approved 26 14 11) = true := by decide +kernel

theorem s26_14_0 : G33.spanB (G33.checked g26_14 l26_14) 0 128 = true := by decide +kernel

theorem s26_14_128 : G33.spanB (G33.checked g26_14 l26_14) 128 128 = true := by decide +kernel

theorem s26_14_256 : G33.spanB (G33.checked g26_14 l26_14) 256 128 = true := by decide +kernel

theorem s26_14_384 : G33.spanB (G33.checked g26_14 l26_14) 384 128 = true := by decide +kernel

theorem s26_14_512 : G33.spanB (G33.checked g26_14 l26_14) 512 128 = true := by decide +kernel

theorem s26_14_640 : G33.spanB (G33.checked g26_14 l26_14) 640 128 = true := by decide +kernel

theorem s26_14_768 : G33.spanB (G33.checked g26_14 l26_14) 768 128 = true := by decide +kernel

theorem s26_14_896 : G33.spanB (G33.checked g26_14 l26_14) 896 128 = true := by decide +kernel

theorem s26_14_1024 : G33.spanB (G33.checked g26_14 l26_14) 1024 128 = true := by decide +kernel

theorem s26_14_1152 : G33.spanB (G33.checked g26_14 l26_14) 1152 128 = true := by decide +kernel

theorem s26_14_1280 : G33.spanB (G33.checked g26_14 l26_14) 1280 128 = true := by decide +kernel

theorem s26_14_1408 : G33.spanB (G33.checked g26_14 l26_14) 1408 128 = true := by decide +kernel

theorem s26_14_1536 : G33.spanB (G33.checked g26_14 l26_14) 1536 128 = true := by decide +kernel

theorem e26_14 : ∀ j, j < 1664 → G33.checked g26_14 l26_14 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_14_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_14_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_14_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_14_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_14_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_14_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_14_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_14_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_14_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_14_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_14_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_14_1408 (by omega) (by omega)
  exact G33.readSpan s26_14_1536 (by omega) (by omega)

theorem shut26_14 : G33.Shut 11 (26, 14) :=
  G33.finish (G33.packCert g26_14 a26_14 e26_14) (by
    intro t ht
    simp [l26_14] at ht)

def g26_15 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 669198516234592352⟩,
  ⟨73, 27, 9, 5017531991240971229513⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 139041359011524716689617854580⟩,
  ⟨97, 75, 9, 50143388594986066453230805764⟩,
  ⟨109, 33, 8, 185881820950257193734588691678728⟩,
  ⟨109, 76, 8, 373959421163346260502149380177999⟩,
  ⟨157, 28, 8, 46484916998943597132005559233816440122684507802⟩,
  ⟨157, 129, 8, 54336119923456775618721436165909693437307404390⟩,
  ⟨181, 19, 8, 1620190820173968168989003136534925580073680034087937⟩,
  ⟨181, 162, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨193, 81, 8, 9962757134960067718114412333052320216940012003506800648⟩,
  ⟨193, 112, 8, 4364810775177051316890511348363686187590220237425250142364⟩,
  ⟨229, 107, 7, 34229273941417541010437875013068886331549743590904490770792097837652⟩]

def l26_15 : List (Nat × Nat) := []

theorem a26_15 : (g26_15).all (G33.approved 26 15 11) = true := by decide +kernel

theorem s26_15_0 : G33.spanB (G33.checked g26_15 l26_15) 0 128 = true := by decide +kernel

theorem s26_15_128 : G33.spanB (G33.checked g26_15 l26_15) 128 128 = true := by decide +kernel

theorem s26_15_256 : G33.spanB (G33.checked g26_15 l26_15) 256 128 = true := by decide +kernel

theorem s26_15_384 : G33.spanB (G33.checked g26_15 l26_15) 384 128 = true := by decide +kernel

theorem s26_15_512 : G33.spanB (G33.checked g26_15 l26_15) 512 128 = true := by decide +kernel

theorem s26_15_640 : G33.spanB (G33.checked g26_15 l26_15) 640 128 = true := by decide +kernel

theorem s26_15_768 : G33.spanB (G33.checked g26_15 l26_15) 768 128 = true := by decide +kernel

theorem s26_15_896 : G33.spanB (G33.checked g26_15 l26_15) 896 128 = true := by decide +kernel

theorem s26_15_1024 : G33.spanB (G33.checked g26_15 l26_15) 1024 128 = true := by decide +kernel

theorem s26_15_1152 : G33.spanB (G33.checked g26_15 l26_15) 1152 128 = true := by decide +kernel

theorem s26_15_1280 : G33.spanB (G33.checked g26_15 l26_15) 1280 128 = true := by decide +kernel

theorem s26_15_1408 : G33.spanB (G33.checked g26_15 l26_15) 1408 128 = true := by decide +kernel

theorem s26_15_1536 : G33.spanB (G33.checked g26_15 l26_15) 1536 128 = true := by decide +kernel

theorem e26_15 : ∀ j, j < 1664 → G33.checked g26_15 l26_15 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_15_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_15_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_15_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_15_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_15_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_15_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_15_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_15_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_15_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_15_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_15_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_15_1408 (by omega) (by omega)
  exact G33.readSpan s26_15_1536 (by omega) (by omega)

theorem shut26_15 : G33.Shut 11 (26, 15) :=
  G33.finish (G33.packCert g26_15 a26_15 e26_15) (by
    intro t ht
    simp [l26_15] at ht)

def g26_16 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 883277358914093651⟩,
  ⟨73, 27, 9, 3579957647053561934384⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 39840244833388869272299676160⟩,
  ⟨97, 75, 9, 23329864984186832636912943184⟩,
  ⟨109, 33, 8, 1473192199461777888997328066188⟩,
  ⟨109, 76, 8, 30518026716214544694303372058561⟩,
  ⟨157, 28, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨157, 129, 8, 140574293957344065062580285532957594383249622793⟩,
  ⟨181, 19, 8, 629942441599400733289910077188632575567708579203987224⟩,
  ⟨181, 162, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨193, 81, 8, 4321972798947543746466043137445943169284789573485821703189⟩,
  ⟨193, 112, 8, 6417334404670056486789171743722706641352014380723989249⟩]

def l26_16 : List (Nat × Nat) := []

theorem a26_16 : (g26_16).all (G33.approved 26 16 11) = true := by decide +kernel

theorem s26_16_0 : G33.spanB (G33.checked g26_16 l26_16) 0 128 = true := by decide +kernel

theorem s26_16_128 : G33.spanB (G33.checked g26_16 l26_16) 128 128 = true := by decide +kernel

theorem s26_16_256 : G33.spanB (G33.checked g26_16 l26_16) 256 128 = true := by decide +kernel

theorem s26_16_384 : G33.spanB (G33.checked g26_16 l26_16) 384 128 = true := by decide +kernel

theorem s26_16_512 : G33.spanB (G33.checked g26_16 l26_16) 512 128 = true := by decide +kernel

theorem s26_16_640 : G33.spanB (G33.checked g26_16 l26_16) 640 128 = true := by decide +kernel

theorem s26_16_768 : G33.spanB (G33.checked g26_16 l26_16) 768 128 = true := by decide +kernel

theorem s26_16_896 : G33.spanB (G33.checked g26_16 l26_16) 896 128 = true := by decide +kernel

theorem s26_16_1024 : G33.spanB (G33.checked g26_16 l26_16) 1024 128 = true := by decide +kernel

theorem s26_16_1152 : G33.spanB (G33.checked g26_16 l26_16) 1152 128 = true := by decide +kernel

theorem s26_16_1280 : G33.spanB (G33.checked g26_16 l26_16) 1280 128 = true := by decide +kernel

theorem s26_16_1408 : G33.spanB (G33.checked g26_16 l26_16) 1408 128 = true := by decide +kernel

theorem s26_16_1536 : G33.spanB (G33.checked g26_16 l26_16) 1536 128 = true := by decide +kernel

theorem e26_16 : ∀ j, j < 1664 → G33.checked g26_16 l26_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_16_1408 (by omega) (by omega)
  exact G33.readSpan s26_16_1536 (by omega) (by omega)

theorem shut26_16 : G33.Shut 11 (26, 16) :=
  G33.finish (G33.packCert g26_16 a26_16 e26_16) (by
    intro t ht
    simp [l26_16] at ht)

def g26_17 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 298751078958105122⟩,
  ⟨73, 27, 9, 87929357781159085078⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 141787807687589006809764135553⟩,
  ⟨97, 75, 9, 49894846123303265566216842754⟩,
  ⟨109, 33, 8, 83707049769393075452886712715816⟩,
  ⟨109, 76, 8, 16610839447268358468131596624674⟩,
  ⟨157, 28, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨157, 129, 8, 11428544632575941582303417037531671619786917362⟩,
  ⟨181, 19, 8, 414319820551454278409494391636969083190307394575733300⟩,
  ⟨181, 162, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨193, 81, 8, 8632681410538878233086087946632491372984657378172722087622⟩,
  ⟨193, 112, 8, 7928380016931740865137656718749585307208898980914647821067⟩]

def l26_17 : List (Nat × Nat) := []

theorem a26_17 : (g26_17).all (G33.approved 26 17 11) = true := by decide +kernel

theorem s26_17_0 : G33.spanB (G33.checked g26_17 l26_17) 0 128 = true := by decide +kernel

theorem s26_17_128 : G33.spanB (G33.checked g26_17 l26_17) 128 128 = true := by decide +kernel

theorem s26_17_256 : G33.spanB (G33.checked g26_17 l26_17) 256 128 = true := by decide +kernel

theorem s26_17_384 : G33.spanB (G33.checked g26_17 l26_17) 384 128 = true := by decide +kernel

theorem s26_17_512 : G33.spanB (G33.checked g26_17 l26_17) 512 128 = true := by decide +kernel

theorem s26_17_640 : G33.spanB (G33.checked g26_17 l26_17) 640 128 = true := by decide +kernel

theorem s26_17_768 : G33.spanB (G33.checked g26_17 l26_17) 768 128 = true := by decide +kernel

theorem s26_17_896 : G33.spanB (G33.checked g26_17 l26_17) 896 128 = true := by decide +kernel

theorem s26_17_1024 : G33.spanB (G33.checked g26_17 l26_17) 1024 128 = true := by decide +kernel

theorem s26_17_1152 : G33.spanB (G33.checked g26_17 l26_17) 1152 128 = true := by decide +kernel

theorem s26_17_1280 : G33.spanB (G33.checked g26_17 l26_17) 1280 128 = true := by decide +kernel

theorem s26_17_1408 : G33.spanB (G33.checked g26_17 l26_17) 1408 128 = true := by decide +kernel

theorem s26_17_1536 : G33.spanB (G33.checked g26_17 l26_17) 1536 128 = true := by decide +kernel

theorem e26_17 : ∀ j, j < 1664 → G33.checked g26_17 l26_17 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_17_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_17_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_17_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_17_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_17_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_17_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_17_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_17_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_17_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_17_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_17_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_17_1408 (by omega) (by omega)
  exact G33.readSpan s26_17_1536 (by omega) (by omega)

theorem shut26_17 : G33.Shut 11 (26, 17) :=
  G33.finish (G33.packCert g26_17 a26_17 e26_17) (by
    intro t ht
    simp [l26_17] at ht)

def g26_18 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 10742514593⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 226451025463193601⟩,
  ⟨73, 27, 9, 657538356078578828051⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 27859888209735410785096304649⟩,
  ⟨97, 75, 9, 50373750854901302928747594337⟩,
  ⟨109, 33, 8, 41298085917313206044390311734685⟩,
  ⟨109, 76, 8, 36603541804409774878313322961547⟩,
  ⟨157, 28, 8, 547849892942427098039444807881941350937497603⟩,
  ⟨157, 129, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨181, 19, 8, 2881551553454205597513931913110331792572468116584430745⟩,
  ⟨181, 162, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨193, 81, 8, 8049229855567584621566459975318840743902224382968324989093⟩,
  ⟨193, 112, 8, 82613944866327670186869862724916278133351046618231801857⟩,
  ⟨229, 107, 7, 221261125939727842371273514976392224477928079072184081697911960799707⟩,
  ⟨229, 122, 7, 487610990848484050473335851950144569248103542940328443340213543983163⟩,
  ⟨241, 64, 7, 1823073640198639856520689686031854600105258253604659094192749845216355709⟩]

def l26_18 : List (Nat × Nat) := [(13307, 13307)]

theorem a26_18 : (g26_18).all (G33.approved 26 18 11) = true := by decide +kernel

theorem s26_18_0 : G33.spanB (G33.checked g26_18 l26_18) 0 128 = true := by decide +kernel

theorem s26_18_128 : G33.spanB (G33.checked g26_18 l26_18) 128 128 = true := by decide +kernel

theorem s26_18_256 : G33.spanB (G33.checked g26_18 l26_18) 256 128 = true := by decide +kernel

theorem s26_18_384 : G33.spanB (G33.checked g26_18 l26_18) 384 128 = true := by decide +kernel

theorem s26_18_512 : G33.spanB (G33.checked g26_18 l26_18) 512 128 = true := by decide +kernel

theorem s26_18_640 : G33.spanB (G33.checked g26_18 l26_18) 640 128 = true := by decide +kernel

theorem s26_18_768 : G33.spanB (G33.checked g26_18 l26_18) 768 128 = true := by decide +kernel

theorem s26_18_896 : G33.spanB (G33.checked g26_18 l26_18) 896 128 = true := by decide +kernel

theorem s26_18_1024 : G33.spanB (G33.checked g26_18 l26_18) 1024 128 = true := by decide +kernel

theorem s26_18_1152 : G33.spanB (G33.checked g26_18 l26_18) 1152 128 = true := by decide +kernel

theorem s26_18_1280 : G33.spanB (G33.checked g26_18 l26_18) 1280 128 = true := by decide +kernel

theorem s26_18_1408 : G33.spanB (G33.checked g26_18 l26_18) 1408 128 = true := by decide +kernel

theorem s26_18_1536 : G33.spanB (G33.checked g26_18 l26_18) 1536 128 = true := by decide +kernel

theorem e26_18 : ∀ j, j < 1664 → G33.checked g26_18 l26_18 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_18_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_18_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_18_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_18_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_18_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_18_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_18_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_18_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_18_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_18_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_18_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_18_1408 (by omega) (by omega)
  exact G33.readSpan s26_18_1536 (by omega) (by omega)

theorem shut26_18 : G33.Shut 11 (26, 18) :=
  G33.finish (G33.packCert g26_18 a26_18 e26_18) (by
    intro t ht
    simp only [l26_18, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨0, 0, by norm_num, by norm_num⟩)

def g26_19 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 1393975625⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 1455791217086302987⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 23095471614564292570321533980⟩,
  ⟨97, 75, 9, 52634241268127122303295240880⟩,
  ⟨109, 33, 8, 325431805614663872524353641168967⟩,
  ⟨109, 76, 8, 355160432422227890847272169507146⟩,
  ⟨157, 28, 8, 13592991575306041339354076717518345069799809282⟩,
  ⟨157, 129, 8, 166458534156960149998875200009099958704739764248⟩,
  ⟨181, 19, 8, 1294394507526691082372975998181775337795730309643044631⟩,
  ⟨181, 162, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨193, 81, 8, 6303938407732546630472748420024394841893163928525901416156⟩,
  ⟨193, 112, 8, 5596682520812991667160552999605373997148301559447587455284⟩,
  ⟨229, 107, 7, 192998560010227821823303526920818918951246585136809947778537043957001⟩,
  ⟨229, 122, 7, 330285676404087387182155880443797679104546522121844685260713320120595⟩]

def l26_19 : List (Nat × Nat) := []

theorem a26_19 : (g26_19).all (G33.approved 26 19 11) = true := by decide +kernel

theorem s26_19_0 : G33.spanB (G33.checked g26_19 l26_19) 0 128 = true := by decide +kernel

theorem s26_19_128 : G33.spanB (G33.checked g26_19 l26_19) 128 128 = true := by decide +kernel

theorem s26_19_256 : G33.spanB (G33.checked g26_19 l26_19) 256 128 = true := by decide +kernel

theorem s26_19_384 : G33.spanB (G33.checked g26_19 l26_19) 384 128 = true := by decide +kernel

theorem s26_19_512 : G33.spanB (G33.checked g26_19 l26_19) 512 128 = true := by decide +kernel

theorem s26_19_640 : G33.spanB (G33.checked g26_19 l26_19) 640 128 = true := by decide +kernel

theorem s26_19_768 : G33.spanB (G33.checked g26_19 l26_19) 768 128 = true := by decide +kernel

theorem s26_19_896 : G33.spanB (G33.checked g26_19 l26_19) 896 128 = true := by decide +kernel

theorem s26_19_1024 : G33.spanB (G33.checked g26_19 l26_19) 1024 128 = true := by decide +kernel

theorem s26_19_1152 : G33.spanB (G33.checked g26_19 l26_19) 1152 128 = true := by decide +kernel

theorem s26_19_1280 : G33.spanB (G33.checked g26_19 l26_19) 1280 128 = true := by decide +kernel

theorem s26_19_1408 : G33.spanB (G33.checked g26_19 l26_19) 1408 128 = true := by decide +kernel

theorem s26_19_1536 : G33.spanB (G33.checked g26_19 l26_19) 1536 128 = true := by decide +kernel

theorem e26_19 : ∀ j, j < 1664 → G33.checked g26_19 l26_19 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_19_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_19_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_19_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_19_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_19_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_19_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_19_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_19_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_19_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_19_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_19_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_19_1408 (by omega) (by omega)
  exact G33.readSpan s26_19_1536 (by omega) (by omega)

theorem shut26_19 : G33.Shut 11 (26, 19) :=
  G33.finish (G33.packCert g26_19 a26_19 e26_19) (by
    intro t ht
    simp [l26_19] at ht)

def g26_20 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 951009107527985⟩,
  ⟨73, 27, 9, 3793690925656793210940⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 93477966942722785361774511201⟩,
  ⟨97, 75, 9, 54481471383953123584844139558⟩,
  ⟨109, 33, 8, 474933490997117932069542332539581⟩,
  ⟨109, 76, 8, 96351141808699941631406766622232⟩,
  ⟨157, 28, 8, 66814778479341241717239957080096506416845696394⟩,
  ⟨157, 129, 8, 116730313436370813723855881243002038201592070272⟩,
  ⟨181, 19, 8, 247933682855075169183889267918197221838970172706763564⟩,
  ⟨181, 162, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨193, 81, 8, 3931623597726959089833654126670713331494736167509509080230⟩,
  ⟨193, 112, 8, 2209858760807146672541178691947083562315935896834978566145⟩,
  ⟨229, 107, 7, 27026134284436281312839819836705862092970322874016438547524907971880⟩]

def l26_20 : List (Nat × Nat) := []

theorem a26_20 : (g26_20).all (G33.approved 26 20 11) = true := by decide +kernel

theorem s26_20_0 : G33.spanB (G33.checked g26_20 l26_20) 0 128 = true := by decide +kernel

theorem s26_20_128 : G33.spanB (G33.checked g26_20 l26_20) 128 128 = true := by decide +kernel

theorem s26_20_256 : G33.spanB (G33.checked g26_20 l26_20) 256 128 = true := by decide +kernel

theorem s26_20_384 : G33.spanB (G33.checked g26_20 l26_20) 384 128 = true := by decide +kernel

theorem s26_20_512 : G33.spanB (G33.checked g26_20 l26_20) 512 128 = true := by decide +kernel

theorem s26_20_640 : G33.spanB (G33.checked g26_20 l26_20) 640 128 = true := by decide +kernel

theorem s26_20_768 : G33.spanB (G33.checked g26_20 l26_20) 768 128 = true := by decide +kernel

theorem s26_20_896 : G33.spanB (G33.checked g26_20 l26_20) 896 128 = true := by decide +kernel

theorem s26_20_1024 : G33.spanB (G33.checked g26_20 l26_20) 1024 128 = true := by decide +kernel

theorem s26_20_1152 : G33.spanB (G33.checked g26_20 l26_20) 1152 128 = true := by decide +kernel

theorem s26_20_1280 : G33.spanB (G33.checked g26_20 l26_20) 1280 128 = true := by decide +kernel

theorem s26_20_1408 : G33.spanB (G33.checked g26_20 l26_20) 1408 128 = true := by decide +kernel

theorem s26_20_1536 : G33.spanB (G33.checked g26_20 l26_20) 1536 128 = true := by decide +kernel

theorem e26_20 : ∀ j, j < 1664 → G33.checked g26_20 l26_20 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s26_20_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s26_20_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s26_20_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s26_20_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s26_20_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s26_20_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s26_20_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s26_20_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s26_20_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s26_20_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s26_20_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s26_20_1408 (by omega) (by omega)
  exact G33.readSpan s26_20_1536 (by omega) (by omega)

theorem shut26_20 : G33.Shut 11 (26, 20) :=
  G33.finish (G33.packCert g26_20 a26_20 e26_20) (by
    intro t ht
    simp [l26_20] at ht)

end QEG
