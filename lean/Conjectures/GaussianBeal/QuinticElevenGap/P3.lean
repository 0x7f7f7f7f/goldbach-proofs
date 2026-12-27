import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 7+4i, 7+5i, 7+6i, 7+7i, 8+0i, 8+1i, 8+2i, 8+3i, 8+4i, 8+5i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g7_4 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 1899391567901773945⟩,
  ⟨73, 27, 9, 4870491368889959854168⟩,
  ⟨73, 46, 9, 3394617775697303962242⟩,
  ⟨97, 22, 9, 261142373214653776867551298⟩,
  ⟨97, 75, 9, 1559541798184799316178179944⟩,
  ⟨109, 33, 8, 206205250904079884900161323837448⟩,
  ⟨109, 76, 8, 15312124179297113903858483540073⟩,
  ⟨157, 28, 8, 114363099789032209097706909210143519880860738646⟩,
  ⟨157, 129, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨181, 19, 8, 1563266729340935691395186893626964416383093639095621152⟩,
  ⟨181, 162, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨193, 81, 8, 1668696576852378742209238356601309890810645221358058161542⟩,
  ⟨193, 112, 8, 12166413537113645790306663030150432681721630748055660208725⟩,
  ⟨229, 107, 7, 135780701627544485477695091879538976739305656409734179351390666728962⟩]

def l7_4 : List (Nat × Nat) := []

theorem a7_4 : (g7_4).all (G33.approved 7 4 11) = true := by decide +kernel

theorem s7_4_0 : G33.spanB (G33.checked g7_4 l7_4) 0 128 = true := by decide +kernel

theorem s7_4_128 : G33.spanB (G33.checked g7_4 l7_4) 128 128 = true := by decide +kernel

theorem s7_4_256 : G33.spanB (G33.checked g7_4 l7_4) 256 128 = true := by decide +kernel

theorem s7_4_384 : G33.spanB (G33.checked g7_4 l7_4) 384 128 = true := by decide +kernel

theorem s7_4_512 : G33.spanB (G33.checked g7_4 l7_4) 512 128 = true := by decide +kernel

theorem s7_4_640 : G33.spanB (G33.checked g7_4 l7_4) 640 128 = true := by decide +kernel

theorem s7_4_768 : G33.spanB (G33.checked g7_4 l7_4) 768 128 = true := by decide +kernel

theorem s7_4_896 : G33.spanB (G33.checked g7_4 l7_4) 896 128 = true := by decide +kernel

theorem s7_4_1024 : G33.spanB (G33.checked g7_4 l7_4) 1024 128 = true := by decide +kernel

theorem s7_4_1152 : G33.spanB (G33.checked g7_4 l7_4) 1152 128 = true := by decide +kernel

theorem s7_4_1280 : G33.spanB (G33.checked g7_4 l7_4) 1280 128 = true := by decide +kernel

theorem s7_4_1408 : G33.spanB (G33.checked g7_4 l7_4) 1408 128 = true := by decide +kernel

theorem s7_4_1536 : G33.spanB (G33.checked g7_4 l7_4) 1536 128 = true := by decide +kernel

theorem e7_4 : ∀ j, j < 1664 → G33.checked g7_4 l7_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_4_1408 (by omega) (by omega)
  exact G33.readSpan s7_4_1536 (by omega) (by omega)

theorem shut7_4 : G33.Shut 11 (7, 4) :=
  G33.finish (G33.packCert g7_4 a7_4 e7_4) (by
    intro t ht
    simp [l7_4] at ht)

def g7_5 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 227401621985423408⟩,
  ⟨73, 27, 9, 1721965954347017982722⟩,
  ⟨73, 46, 9, 4429236336294633690828⟩,
  ⟨97, 22, 9, 9904172331765665814202315313⟩,
  ⟨97, 75, 9, 11535575195864282903063429448⟩,
  ⟨109, 33, 8, 506501370916866443328265730147665⟩,
  ⟨109, 76, 8, 123499867617806487766967459545154⟩,
  ⟨157, 28, 8, 48978600160710572202871745935884836333014025288⟩,
  ⟨157, 129, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨181, 19, 8, 59956689066190398027682362798980437434721620227785024⟩,
  ⟨181, 162, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨193, 81, 8, 5106660620221257237799452669156556293884470431333336933416⟩,
  ⟨193, 112, 8, 886069970556479719227245109326580424816140559423462554688⟩,
  ⟨229, 107, 7, 277089961599483759254538234760798377007260484966812560886937806587777⟩,
  ⟨229, 122, 7, 7626280668543138436376631321712689842443552200961788134460961686276⟩,
  ⟨241, 64, 7, 1988574161916759726600749704885854755766934771320354480094515559056737288⟩,
  ⟨241, 177, 7, 864015312932085515098321423173363804527542888407559968949662193906978⟩,
  ⟨277, 60, 7, 70307342736347731267181962710637962499999166565042479695166516399813703329312167939⟩,
  ⟨277, 217, 7, 64267161092983594264643918544024712193539956338655560026777738290939001388373397649⟩]

def l7_5 : List (Nat × Nat) := []

theorem a7_5 : (g7_5).all (G33.approved 7 5 11) = true := by decide +kernel

theorem s7_5_0 : G33.spanB (G33.checked g7_5 l7_5) 0 128 = true := by decide +kernel

theorem s7_5_128 : G33.spanB (G33.checked g7_5 l7_5) 128 128 = true := by decide +kernel

theorem s7_5_256 : G33.spanB (G33.checked g7_5 l7_5) 256 128 = true := by decide +kernel

theorem s7_5_384 : G33.spanB (G33.checked g7_5 l7_5) 384 128 = true := by decide +kernel

theorem s7_5_512 : G33.spanB (G33.checked g7_5 l7_5) 512 128 = true := by decide +kernel

theorem s7_5_640 : G33.spanB (G33.checked g7_5 l7_5) 640 128 = true := by decide +kernel

theorem s7_5_768 : G33.spanB (G33.checked g7_5 l7_5) 768 128 = true := by decide +kernel

theorem s7_5_896 : G33.spanB (G33.checked g7_5 l7_5) 896 128 = true := by decide +kernel

theorem s7_5_1024 : G33.spanB (G33.checked g7_5 l7_5) 1024 128 = true := by decide +kernel

theorem s7_5_1152 : G33.spanB (G33.checked g7_5 l7_5) 1152 128 = true := by decide +kernel

theorem s7_5_1280 : G33.spanB (G33.checked g7_5 l7_5) 1280 128 = true := by decide +kernel

theorem s7_5_1408 : G33.spanB (G33.checked g7_5 l7_5) 1408 128 = true := by decide +kernel

theorem s7_5_1536 : G33.spanB (G33.checked g7_5 l7_5) 1536 128 = true := by decide +kernel

theorem e7_5 : ∀ j, j < 1664 → G33.checked g7_5 l7_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_5_1408 (by omega) (by omega)
  exact G33.readSpan s7_5_1536 (by omega) (by omega)

theorem shut7_5 : G33.Shut 11 (7, 5) :=
  G33.finish (G33.packCert g7_5 a7_5 e7_5) (by
    intro t ht
    simp [l7_5] at ht)

def g7_6 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 1939225320601191276686⟩,
  ⟨73, 46, 9, 5522498513125297529319⟩,
  ⟨97, 22, 9, 119483039480790704982183647105⟩,
  ⟨97, 75, 9, 120985367535822317944806848523⟩,
  ⟨109, 33, 8, 451284697686327999375553054408742⟩,
  ⟨109, 76, 8, 490633186908719840535977849264373⟩,
  ⟨157, 28, 8, 140058439947936422738521178468008900379749561344⟩,
  ⟨157, 129, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨181, 19, 8, 297892224377877365782636171597641836014993507527603338⟩,
  ⟨181, 162, 8, 882597925665756157401270043335688130208053063649959649⟩,
  ⟨193, 81, 8, 3163271484009365306446924230304209830292824460343594213024⟩,
  ⟨193, 112, 8, 198460160230098384491853512105580275451547989475601853826⟩,
  ⟨229, 107, 7, 109980254030335746864345198126879981609700336771396898499437556937792⟩]

def l7_6 : List (Nat × Nat) := []

theorem a7_6 : (g7_6).all (G33.approved 7 6 11) = true := by decide +kernel

theorem s7_6_0 : G33.spanB (G33.checked g7_6 l7_6) 0 128 = true := by decide +kernel

theorem s7_6_128 : G33.spanB (G33.checked g7_6 l7_6) 128 128 = true := by decide +kernel

theorem s7_6_256 : G33.spanB (G33.checked g7_6 l7_6) 256 128 = true := by decide +kernel

theorem s7_6_384 : G33.spanB (G33.checked g7_6 l7_6) 384 128 = true := by decide +kernel

theorem s7_6_512 : G33.spanB (G33.checked g7_6 l7_6) 512 128 = true := by decide +kernel

theorem s7_6_640 : G33.spanB (G33.checked g7_6 l7_6) 640 128 = true := by decide +kernel

theorem s7_6_768 : G33.spanB (G33.checked g7_6 l7_6) 768 128 = true := by decide +kernel

theorem s7_6_896 : G33.spanB (G33.checked g7_6 l7_6) 896 128 = true := by decide +kernel

theorem s7_6_1024 : G33.spanB (G33.checked g7_6 l7_6) 1024 128 = true := by decide +kernel

theorem s7_6_1152 : G33.spanB (G33.checked g7_6 l7_6) 1152 128 = true := by decide +kernel

theorem s7_6_1280 : G33.spanB (G33.checked g7_6 l7_6) 1280 128 = true := by decide +kernel

theorem s7_6_1408 : G33.spanB (G33.checked g7_6 l7_6) 1408 128 = true := by decide +kernel

theorem s7_6_1536 : G33.spanB (G33.checked g7_6 l7_6) 1536 128 = true := by decide +kernel

theorem e7_6 : ∀ j, j < 1664 → G33.checked g7_6 l7_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_6_1408 (by omega) (by omega)
  exact G33.readSpan s7_6_1536 (by omega) (by omega)

theorem shut7_6 : G33.Shut 11 (7, 6) :=
  G33.finish (G33.packCert g7_6 a7_6 e7_6) (by
    intro t ht
    simp [l7_6] at ht)

def g7_7 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 955159924716972899⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 8339802586311690293848⟩,
  ⟨73, 46, 9, 4836514934569817429824⟩,
  ⟨97, 22, 9, 79291575337552059552771213389⟩,
  ⟨97, 75, 9, 79315319644837829467618476325⟩,
  ⟨109, 33, 8, 96351141808699941631406766622232⟩,
  ⟨109, 76, 8, 397979161447889630890724368319836⟩,
  ⟨157, 28, 8, 84432191300529050790456142222058619865245346273⟩,
  ⟨157, 129, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨181, 19, 8, 1641958194210281611418570084624750604671535269286251618⟩,
  ⟨181, 162, 8, 445617388482345993162100218745657487781657439812291440⟩,
  ⟨193, 81, 8, 6423122731881392399074541863562251672266461538075624884868⟩,
  ⟨193, 112, 8, 5232823652585093364371265604761155913190632262439113232386⟩,
  ⟨229, 107, 7, 449955897708028545197946526179766626000536177872874131374747040918912⟩,
  ⟨229, 122, 7, 597333945698064759760169899353636903089620030845610239827200272982044⟩,
  ⟨241, 64, 7, 1823073640198639856520689686031854600105258253604659094192749845216355709⟩]

def l7_7 : List (Nat × Nat) := []

theorem a7_7 : (g7_7).all (G33.approved 7 7 11) = true := by decide +kernel

theorem s7_7_0 : G33.spanB (G33.checked g7_7 l7_7) 0 128 = true := by decide +kernel

theorem s7_7_128 : G33.spanB (G33.checked g7_7 l7_7) 128 128 = true := by decide +kernel

theorem s7_7_256 : G33.spanB (G33.checked g7_7 l7_7) 256 128 = true := by decide +kernel

theorem s7_7_384 : G33.spanB (G33.checked g7_7 l7_7) 384 128 = true := by decide +kernel

theorem s7_7_512 : G33.spanB (G33.checked g7_7 l7_7) 512 128 = true := by decide +kernel

theorem s7_7_640 : G33.spanB (G33.checked g7_7 l7_7) 640 128 = true := by decide +kernel

theorem s7_7_768 : G33.spanB (G33.checked g7_7 l7_7) 768 128 = true := by decide +kernel

theorem s7_7_896 : G33.spanB (G33.checked g7_7 l7_7) 896 128 = true := by decide +kernel

theorem s7_7_1024 : G33.spanB (G33.checked g7_7 l7_7) 1024 128 = true := by decide +kernel

theorem s7_7_1152 : G33.spanB (G33.checked g7_7 l7_7) 1152 128 = true := by decide +kernel

theorem s7_7_1280 : G33.spanB (G33.checked g7_7 l7_7) 1280 128 = true := by decide +kernel

theorem s7_7_1408 : G33.spanB (G33.checked g7_7 l7_7) 1408 128 = true := by decide +kernel

theorem s7_7_1536 : G33.spanB (G33.checked g7_7 l7_7) 1536 128 = true := by decide +kernel

theorem e7_7 : ∀ j, j < 1664 → G33.checked g7_7 l7_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s7_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s7_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s7_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s7_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s7_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s7_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s7_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s7_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s7_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s7_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s7_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s7_7_1408 (by omega) (by omega)
  exact G33.readSpan s7_7_1536 (by omega) (by omega)

theorem shut7_7 : G33.Shut 11 (7, 7) :=
  G33.finish (G33.packCert g7_7 a7_7 e7_7) (by
    intro t ht
    simp [l7_7] at ht)

def g8_0 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 892847448017338947⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 5405527654548002844419⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 32090653283933203044476453891⟩,
  ⟨109, 33, 8, 83670597992894213152881155074425⟩,
  ⟨109, 76, 8, 83670597992894213152881155074425⟩,
  ⟨157, 28, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨157, 129, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨181, 19, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨181, 162, 8, 1532607465554217686073203018310197479170397791448989827⟩,
  ⟨193, 81, 8, 6798226737879856583107142665791855306391293814414346683501⟩,
  ⟨193, 112, 8, 6798226737879856583107142665791855306391293814414346683501⟩]

def l8_0 : List (Nat × Nat) := [(13307, 13307)]

theorem a8_0 : (g8_0).all (G33.approved 8 0 11) = true := by decide +kernel

theorem s8_0_0 : G33.spanB (G33.checked g8_0 l8_0) 0 128 = true := by decide +kernel

theorem s8_0_128 : G33.spanB (G33.checked g8_0 l8_0) 128 128 = true := by decide +kernel

theorem s8_0_256 : G33.spanB (G33.checked g8_0 l8_0) 256 128 = true := by decide +kernel

theorem s8_0_384 : G33.spanB (G33.checked g8_0 l8_0) 384 128 = true := by decide +kernel

theorem s8_0_512 : G33.spanB (G33.checked g8_0 l8_0) 512 128 = true := by decide +kernel

theorem s8_0_640 : G33.spanB (G33.checked g8_0 l8_0) 640 128 = true := by decide +kernel

theorem s8_0_768 : G33.spanB (G33.checked g8_0 l8_0) 768 128 = true := by decide +kernel

theorem s8_0_896 : G33.spanB (G33.checked g8_0 l8_0) 896 128 = true := by decide +kernel

theorem s8_0_1024 : G33.spanB (G33.checked g8_0 l8_0) 1024 128 = true := by decide +kernel

theorem s8_0_1152 : G33.spanB (G33.checked g8_0 l8_0) 1152 128 = true := by decide +kernel

theorem s8_0_1280 : G33.spanB (G33.checked g8_0 l8_0) 1280 128 = true := by decide +kernel

theorem s8_0_1408 : G33.spanB (G33.checked g8_0 l8_0) 1408 128 = true := by decide +kernel

theorem s8_0_1536 : G33.spanB (G33.checked g8_0 l8_0) 1536 128 = true := by decide +kernel

theorem e8_0 : ∀ j, j < 1664 → G33.checked g8_0 l8_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_0_1408 (by omega) (by omega)
  exact G33.readSpan s8_0_1536 (by omega) (by omega)

theorem shut8_0 : G33.Shut 11 (8, 0) :=
  G33.finish (G33.packCert g8_0 a8_0 e8_0) (by
    intro t ht
    simp only [l8_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨0, 0, by norm_num, by norm_num⟩)

def g8_1 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 373253923845827346⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 2827013329070809191136⟩,
  ⟨97, 22, 9, 19849721686398993864824550211⟩,
  ⟨97, 75, 9, 41671175102827201287595016456⟩,
  ⟨109, 33, 8, 94768049934157039347237984145417⟩,
  ⟨109, 76, 8, 336244874813032752188755113214258⟩,
  ⟨157, 28, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨157, 129, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨181, 19, 8, 1595386196118606507400497930032303108720876493180407137⟩,
  ⟨181, 162, 8, 342310225503285388941857261554363593192032877315226376⟩,
  ⟨193, 81, 8, 3139191445568182875794792503400358782743539342811933350283⟩,
  ⟨193, 112, 8, 9852249250361331741695091817234262580356694437206512806880⟩]

def l8_1 : List (Nat × Nat) := []

theorem a8_1 : (g8_1).all (G33.approved 8 1 11) = true := by decide +kernel

theorem s8_1_0 : G33.spanB (G33.checked g8_1 l8_1) 0 128 = true := by decide +kernel

theorem s8_1_128 : G33.spanB (G33.checked g8_1 l8_1) 128 128 = true := by decide +kernel

theorem s8_1_256 : G33.spanB (G33.checked g8_1 l8_1) 256 128 = true := by decide +kernel

theorem s8_1_384 : G33.spanB (G33.checked g8_1 l8_1) 384 128 = true := by decide +kernel

theorem s8_1_512 : G33.spanB (G33.checked g8_1 l8_1) 512 128 = true := by decide +kernel

theorem s8_1_640 : G33.spanB (G33.checked g8_1 l8_1) 640 128 = true := by decide +kernel

theorem s8_1_768 : G33.spanB (G33.checked g8_1 l8_1) 768 128 = true := by decide +kernel

theorem s8_1_896 : G33.spanB (G33.checked g8_1 l8_1) 896 128 = true := by decide +kernel

theorem s8_1_1024 : G33.spanB (G33.checked g8_1 l8_1) 1024 128 = true := by decide +kernel

theorem s8_1_1152 : G33.spanB (G33.checked g8_1 l8_1) 1152 128 = true := by decide +kernel

theorem s8_1_1280 : G33.spanB (G33.checked g8_1 l8_1) 1280 128 = true := by decide +kernel

theorem s8_1_1408 : G33.spanB (G33.checked g8_1 l8_1) 1408 128 = true := by decide +kernel

theorem s8_1_1536 : G33.spanB (G33.checked g8_1 l8_1) 1536 128 = true := by decide +kernel

theorem e8_1 : ∀ j, j < 1664 → G33.checked g8_1 l8_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_1_1408 (by omega) (by omega)
  exact G33.readSpan s8_1_1536 (by omega) (by omega)

theorem shut8_1 : G33.Shut 11 (8, 1) :=
  G33.finish (G33.packCert g8_1 a8_1 e8_1) (by
    intro t ht
    simp [l8_1] at ht)

def g8_2 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 123621212740⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 432490754021135874⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 1256724517122068481097⟩,
  ⟨97, 22, 9, 93833281100068227480159357735⟩,
  ⟨97, 75, 9, 52167569383636682353371124818⟩,
  ⟨109, 33, 8, 93274004336369293244742506709192⟩,
  ⟨109, 76, 8, 208081685603178895503005664149520⟩,
  ⟨157, 28, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨157, 129, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨181, 19, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨181, 162, 8, 1647031066376601586481561332022558236661581743269943909⟩,
  ⟨193, 81, 8, 6494800004831506968033750453559156985278536602319003425641⟩,
  ⟨193, 112, 8, 3360798639498861229389052622210197221800860386018638043969⟩,
  ⟨229, 107, 7, 566475352458703140904054201846183126045429155404920673077286028781204⟩,
  ⟨229, 122, 7, 434031500828921230760096163719204974922958075769795232191939222873128⟩]

def l8_2 : List (Nat × Nat) := []

theorem a8_2 : (g8_2).all (G33.approved 8 2 11) = true := by decide +kernel

theorem s8_2_0 : G33.spanB (G33.checked g8_2 l8_2) 0 128 = true := by decide +kernel

theorem s8_2_128 : G33.spanB (G33.checked g8_2 l8_2) 128 128 = true := by decide +kernel

theorem s8_2_256 : G33.spanB (G33.checked g8_2 l8_2) 256 128 = true := by decide +kernel

theorem s8_2_384 : G33.spanB (G33.checked g8_2 l8_2) 384 128 = true := by decide +kernel

theorem s8_2_512 : G33.spanB (G33.checked g8_2 l8_2) 512 128 = true := by decide +kernel

theorem s8_2_640 : G33.spanB (G33.checked g8_2 l8_2) 640 128 = true := by decide +kernel

theorem s8_2_768 : G33.spanB (G33.checked g8_2 l8_2) 768 128 = true := by decide +kernel

theorem s8_2_896 : G33.spanB (G33.checked g8_2 l8_2) 896 128 = true := by decide +kernel

theorem s8_2_1024 : G33.spanB (G33.checked g8_2 l8_2) 1024 128 = true := by decide +kernel

theorem s8_2_1152 : G33.spanB (G33.checked g8_2 l8_2) 1152 128 = true := by decide +kernel

theorem s8_2_1280 : G33.spanB (G33.checked g8_2 l8_2) 1280 128 = true := by decide +kernel

theorem s8_2_1408 : G33.spanB (G33.checked g8_2 l8_2) 1408 128 = true := by decide +kernel

theorem s8_2_1536 : G33.spanB (G33.checked g8_2 l8_2) 1536 128 = true := by decide +kernel

theorem e8_2 : ∀ j, j < 1664 → G33.checked g8_2 l8_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_2_1408 (by omega) (by omega)
  exact G33.readSpan s8_2_1536 (by omega) (by omega)

theorem shut8_2 : G33.Shut 11 (8, 2) :=
  G33.finish (G33.packCert g8_2 a8_2 e8_2) (by
    intro t ht
    simp [l8_2] at ht)

def g8_3 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 90415661193⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 6041388139249378920331⟩,
  ⟨97, 22, 9, 85622268134334961732016779416⟩,
  ⟨97, 75, 9, 80653543111842362554224910376⟩,
  ⟨109, 33, 8, 203040119791100419818609037750665⟩,
  ⟨109, 76, 8, 14619146703561740464892956135684⟩,
  ⟨157, 28, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨157, 129, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨181, 19, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨181, 162, 8, 1940717558308754276076055025450811572816259999962056369⟩,
  ⟨193, 81, 8, 7895515830508997807818709571966378424963373891595595844416⟩,
  ⟨193, 112, 8, 6891280263122027524609778384270328079231314425802434809865⟩,
  ⟨229, 107, 7, 101546095738236439636701625525489081130234700508739660543568026021908⟩]

def l8_3 : List (Nat × Nat) := []

theorem a8_3 : (g8_3).all (G33.approved 8 3 11) = true := by decide +kernel

theorem s8_3_0 : G33.spanB (G33.checked g8_3 l8_3) 0 128 = true := by decide +kernel

theorem s8_3_128 : G33.spanB (G33.checked g8_3 l8_3) 128 128 = true := by decide +kernel

theorem s8_3_256 : G33.spanB (G33.checked g8_3 l8_3) 256 128 = true := by decide +kernel

theorem s8_3_384 : G33.spanB (G33.checked g8_3 l8_3) 384 128 = true := by decide +kernel

theorem s8_3_512 : G33.spanB (G33.checked g8_3 l8_3) 512 128 = true := by decide +kernel

theorem s8_3_640 : G33.spanB (G33.checked g8_3 l8_3) 640 128 = true := by decide +kernel

theorem s8_3_768 : G33.spanB (G33.checked g8_3 l8_3) 768 128 = true := by decide +kernel

theorem s8_3_896 : G33.spanB (G33.checked g8_3 l8_3) 896 128 = true := by decide +kernel

theorem s8_3_1024 : G33.spanB (G33.checked g8_3 l8_3) 1024 128 = true := by decide +kernel

theorem s8_3_1152 : G33.spanB (G33.checked g8_3 l8_3) 1152 128 = true := by decide +kernel

theorem s8_3_1280 : G33.spanB (G33.checked g8_3 l8_3) 1280 128 = true := by decide +kernel

theorem s8_3_1408 : G33.spanB (G33.checked g8_3 l8_3) 1408 128 = true := by decide +kernel

theorem s8_3_1536 : G33.spanB (G33.checked g8_3 l8_3) 1536 128 = true := by decide +kernel

theorem e8_3 : ∀ j, j < 1664 → G33.checked g8_3 l8_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_3_1408 (by omega) (by omega)
  exact G33.readSpan s8_3_1536 (by omega) (by omega)

theorem shut8_3 : G33.Shut 11 (8, 3) :=
  G33.finish (G33.packCert g8_3 a8_3 e8_3) (by
    intro t ht
    simp [l8_3] at ht)

def g8_4 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 77319957208⟩,
  ⟨37, 31, 10, 996165284⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 1337727298461317206153⟩,
  ⟨97, 22, 9, 85041967743663665161590943933⟩,
  ⟨97, 75, 9, 41554334370764415599890547904⟩,
  ⟨109, 33, 8, 63125421453005259892399314375718⟩,
  ⟨109, 76, 8, 46933154005087037193667078863360⟩,
  ⟨157, 28, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨157, 129, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨181, 19, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨181, 162, 8, 2161605545153936234349178269309810540449399303205614911⟩,
  ⟨193, 81, 8, 10038810034455471119810079875965810777545487795758385262932⟩,
  ⟨193, 112, 8, 394120182721641693261075600677018428623534076619035128086⟩,
  ⟨229, 107, 7, 714781430150231772068106953767562170868924359283352793646909793518189⟩]

def l8_4 : List (Nat × Nat) := []

theorem a8_4 : (g8_4).all (G33.approved 8 4 11) = true := by decide +kernel

theorem s8_4_0 : G33.spanB (G33.checked g8_4 l8_4) 0 128 = true := by decide +kernel

theorem s8_4_128 : G33.spanB (G33.checked g8_4 l8_4) 128 128 = true := by decide +kernel

theorem s8_4_256 : G33.spanB (G33.checked g8_4 l8_4) 256 128 = true := by decide +kernel

theorem s8_4_384 : G33.spanB (G33.checked g8_4 l8_4) 384 128 = true := by decide +kernel

theorem s8_4_512 : G33.spanB (G33.checked g8_4 l8_4) 512 128 = true := by decide +kernel

theorem s8_4_640 : G33.spanB (G33.checked g8_4 l8_4) 640 128 = true := by decide +kernel

theorem s8_4_768 : G33.spanB (G33.checked g8_4 l8_4) 768 128 = true := by decide +kernel

theorem s8_4_896 : G33.spanB (G33.checked g8_4 l8_4) 896 128 = true := by decide +kernel

theorem s8_4_1024 : G33.spanB (G33.checked g8_4 l8_4) 1024 128 = true := by decide +kernel

theorem s8_4_1152 : G33.spanB (G33.checked g8_4 l8_4) 1152 128 = true := by decide +kernel

theorem s8_4_1280 : G33.spanB (G33.checked g8_4 l8_4) 1280 128 = true := by decide +kernel

theorem s8_4_1408 : G33.spanB (G33.checked g8_4 l8_4) 1408 128 = true := by decide +kernel

theorem s8_4_1536 : G33.spanB (G33.checked g8_4 l8_4) 1536 128 = true := by decide +kernel

theorem e8_4 : ∀ j, j < 1664 → G33.checked g8_4 l8_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_4_1408 (by omega) (by omega)
  exact G33.readSpan s8_4_1536 (by omega) (by omega)

theorem shut8_4 : G33.Shut 11 (8, 4) :=
  G33.finish (G33.packCert g8_4 a8_4 e8_4) (by
    intro t ht
    simp [l8_4] at ht)

def g8_5 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 38836324496⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 537558683001046698596⟩,
  ⟨97, 22, 9, 45058142330897661074510271752⟩,
  ⟨97, 75, 9, 108479940831253760641556534928⟩,
  ⟨109, 33, 8, 83072026981828461281936474768931⟩,
  ⟨109, 76, 8, 182690666163166435055457536868676⟩,
  ⟨157, 28, 8, 12335908458045321267815582980605774743510452242⟩,
  ⟨157, 129, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨181, 19, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨181, 162, 8, 54235642428971553298404485607279390686091494160358656⟩,
  ⟨193, 81, 8, 3200642567499071051159648242524581474345761425140964926597⟩,
  ⟨193, 112, 8, 7169235657102846044463373358438802592960436708141817172131⟩,
  ⟨229, 107, 7, 497157127820414616854137028833673992280080929174101825646648214193382⟩]

def l8_5 : List (Nat × Nat) := []

theorem a8_5 : (g8_5).all (G33.approved 8 5 11) = true := by decide +kernel

theorem s8_5_0 : G33.spanB (G33.checked g8_5 l8_5) 0 128 = true := by decide +kernel

theorem s8_5_128 : G33.spanB (G33.checked g8_5 l8_5) 128 128 = true := by decide +kernel

theorem s8_5_256 : G33.spanB (G33.checked g8_5 l8_5) 256 128 = true := by decide +kernel

theorem s8_5_384 : G33.spanB (G33.checked g8_5 l8_5) 384 128 = true := by decide +kernel

theorem s8_5_512 : G33.spanB (G33.checked g8_5 l8_5) 512 128 = true := by decide +kernel

theorem s8_5_640 : G33.spanB (G33.checked g8_5 l8_5) 640 128 = true := by decide +kernel

theorem s8_5_768 : G33.spanB (G33.checked g8_5 l8_5) 768 128 = true := by decide +kernel

theorem s8_5_896 : G33.spanB (G33.checked g8_5 l8_5) 896 128 = true := by decide +kernel

theorem s8_5_1024 : G33.spanB (G33.checked g8_5 l8_5) 1024 128 = true := by decide +kernel

theorem s8_5_1152 : G33.spanB (G33.checked g8_5 l8_5) 1152 128 = true := by decide +kernel

theorem s8_5_1280 : G33.spanB (G33.checked g8_5 l8_5) 1280 128 = true := by decide +kernel

theorem s8_5_1408 : G33.spanB (G33.checked g8_5 l8_5) 1408 128 = true := by decide +kernel

theorem s8_5_1536 : G33.spanB (G33.checked g8_5 l8_5) 1536 128 = true := by decide +kernel

theorem e8_5 : ∀ j, j < 1664 → G33.checked g8_5 l8_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_5_1408 (by omega) (by omega)
  exact G33.readSpan s8_5_1536 (by omega) (by omega)

theorem shut8_5 : G33.Shut 11 (8, 5) :=
  G33.finish (G33.packCert g8_5 a8_5 e8_5) (by
    intro t ht
    simp [l8_5] at ht)

end QEG
