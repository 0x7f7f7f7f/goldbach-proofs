import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 16+16i, 17+0i, 17+1i, 17+2i, 17+3i, 17+4i, 17+5i, 17+6i, 17+7i, 17+8i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g16_16 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 9848526983⟩,
  ⟨37, 31, 10, 64961474661⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 15233665989302943319289233425⟩,
  ⟨97, 75, 9, 93833281100068227480159357735⟩,
  ⟨109, 33, 8, 325431805614663872524353641168967⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 5981358703418089773193257031228206795587062801⟩,
  ⟨157, 129, 8, 20895802516615146698940338125480190613437690565⟩,
  ⟨181, 19, 8, 188842700046689311123038176198453683974014080605656389⟩,
  ⟨181, 162, 8, 882597925665756157401270043335688130208053063649959649⟩,
  ⟨193, 81, 8, 279012972286883631094957169053542765567984353284623704645⟩,
  ⟨193, 112, 8, 3894130149719934384988764480880185937872142551082232447761⟩,
  ⟨229, 107, 7, 629415332532914402006227834504648439284262341750340936957308324241⟩,
  ⟨229, 122, 7, 331004973792696986262124951196634486463541406175172497916023150818441⟩,
  ⟨241, 64, 7, 11271792145452277786358536610567174697596973105073045357797398764220427⟩,
  ⟨241, 177, 7, 1042810737085895423949262177229712723883469960988791033011919257847794757⟩,
  ⟨277, 60, 7, 21911641163658085048053649570641187044501693302713041901991190949326832289431427361⟩,
  ⟨277, 217, 7, 956296023759251745594799821331437300881268558344873238877342424313261752045671689⟩]

def l16_16 : List (Nat × Nat) := [(12283, 13307), (13307, 13307), (13307, 14331)]

theorem a16_16 : (g16_16).all (G33.approved 16 16 11) = true := by decide +kernel

theorem s16_16_0 : G33.spanB (G33.checked g16_16 l16_16) 0 128 = true := by decide +kernel

theorem s16_16_128 : G33.spanB (G33.checked g16_16 l16_16) 128 128 = true := by decide +kernel

theorem s16_16_256 : G33.spanB (G33.checked g16_16 l16_16) 256 128 = true := by decide +kernel

theorem s16_16_384 : G33.spanB (G33.checked g16_16 l16_16) 384 128 = true := by decide +kernel

theorem s16_16_512 : G33.spanB (G33.checked g16_16 l16_16) 512 128 = true := by decide +kernel

theorem s16_16_640 : G33.spanB (G33.checked g16_16 l16_16) 640 128 = true := by decide +kernel

theorem s16_16_768 : G33.spanB (G33.checked g16_16 l16_16) 768 128 = true := by decide +kernel

theorem s16_16_896 : G33.spanB (G33.checked g16_16 l16_16) 896 128 = true := by decide +kernel

theorem s16_16_1024 : G33.spanB (G33.checked g16_16 l16_16) 1024 128 = true := by decide +kernel

theorem s16_16_1152 : G33.spanB (G33.checked g16_16 l16_16) 1152 128 = true := by decide +kernel

theorem s16_16_1280 : G33.spanB (G33.checked g16_16 l16_16) 1280 128 = true := by decide +kernel

theorem s16_16_1408 : G33.spanB (G33.checked g16_16 l16_16) 1408 128 = true := by decide +kernel

theorem s16_16_1536 : G33.spanB (G33.checked g16_16 l16_16) 1536 128 = true := by decide +kernel

theorem e16_16 : ∀ j, j < 1664 → G33.checked g16_16 l16_16 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s16_16_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s16_16_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s16_16_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s16_16_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s16_16_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s16_16_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s16_16_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s16_16_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s16_16_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s16_16_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s16_16_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s16_16_1408 (by omega) (by omega)
  exact G33.readSpan s16_16_1536 (by omega) (by omega)

theorem shut16_16 : G33.Shut 11 (16, 16) :=
  G33.finish (G33.packCert g16_16 a16_16 e16_16) (by
    intro t ht
    simp only [l16_16, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · unfold G33.Costs; exact ⟨-32, 32, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, 0, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨32, 32, by norm_num, by norm_num⟩)

def g17_0 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 36777329870⟩,
  ⟨37, 31, 10, 36777329870⟩,
  ⟨61, 11, 9, 108475105466098852⟩,
  ⟨61, 50, 9, 108475105466098852⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 60571629494693054529⟩,
  ⟨97, 22, 9, 41554334370764415599890547904⟩,
  ⟨97, 75, 9, 41554334370764415599890547904⟩,
  ⟨109, 33, 8, 35835295885945669938381756179591⟩,
  ⟨109, 76, 8, 35835295885945669938381756179591⟩,
  ⟨157, 28, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨157, 129, 8, 115609167266492756478052353559248697174685704330⟩,
  ⟨181, 19, 8, 229096410593973492201390493024547128480176407599424588⟩,
  ⟨181, 162, 8, 229096410593973492201390493024547128480176407599424588⟩,
  ⟨193, 81, 8, 245991774386361312126891803171606780078417923834562268176⟩,
  ⟨193, 112, 8, 245991774386361312126891803171606780078417923834562268176⟩,
  ⟨229, 107, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩,
  ⟨229, 122, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩,
  ⟨241, 64, 7, 2419903297784990632869860648986318491445523926442199383433891622019799049⟩]

def l17_0 : List (Nat × Nat) := []

theorem a17_0 : (g17_0).all (G33.approved 17 0 11) = true := by decide +kernel

theorem s17_0_0 : G33.spanB (G33.checked g17_0 l17_0) 0 128 = true := by decide +kernel

theorem s17_0_128 : G33.spanB (G33.checked g17_0 l17_0) 128 128 = true := by decide +kernel

theorem s17_0_256 : G33.spanB (G33.checked g17_0 l17_0) 256 128 = true := by decide +kernel

theorem s17_0_384 : G33.spanB (G33.checked g17_0 l17_0) 384 128 = true := by decide +kernel

theorem s17_0_512 : G33.spanB (G33.checked g17_0 l17_0) 512 128 = true := by decide +kernel

theorem s17_0_640 : G33.spanB (G33.checked g17_0 l17_0) 640 128 = true := by decide +kernel

theorem s17_0_768 : G33.spanB (G33.checked g17_0 l17_0) 768 128 = true := by decide +kernel

theorem s17_0_896 : G33.spanB (G33.checked g17_0 l17_0) 896 128 = true := by decide +kernel

theorem s17_0_1024 : G33.spanB (G33.checked g17_0 l17_0) 1024 128 = true := by decide +kernel

theorem s17_0_1152 : G33.spanB (G33.checked g17_0 l17_0) 1152 128 = true := by decide +kernel

theorem s17_0_1280 : G33.spanB (G33.checked g17_0 l17_0) 1280 128 = true := by decide +kernel

theorem s17_0_1408 : G33.spanB (G33.checked g17_0 l17_0) 1408 128 = true := by decide +kernel

theorem s17_0_1536 : G33.spanB (G33.checked g17_0 l17_0) 1536 128 = true := by decide +kernel

theorem e17_0 : ∀ j, j < 1664 → G33.checked g17_0 l17_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_0_1408 (by omega) (by omega)
  exact G33.readSpan s17_0_1536 (by omega) (by omega)

theorem shut17_0 : G33.Shut 11 (17, 0) :=
  G33.finish (G33.packCert g17_0 a17_0 e17_0) (by
    intro t ht
    simp [l17_0] at ht)

def g17_1 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 1393975625⟩,
  ⟨37, 31, 10, 18260110379⟩,
  ⟨61, 11, 9, 1337717523566825613⟩,
  ⟨61, 50, 9, 72058043671751936⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 2068636702444840593927⟩,
  ⟨97, 22, 9, 80653543111842362554224910376⟩,
  ⟨97, 75, 9, 108479940831253760641556534928⟩,
  ⟨109, 33, 8, 357485093366153538551667189002404⟩,
  ⟨109, 76, 8, 15312124179297113903858483540073⟩,
  ⟨157, 28, 8, 40026373914453883264181223530767422951972779905⟩,
  ⟨157, 129, 8, 5780515678649011860430789085476189247039213840⟩,
  ⟨181, 19, 8, 3756439569478444777224411865973049870985052851258021⟩,
  ⟨181, 162, 8, 2733150253202620955920103674914141116207831041890731408⟩,
  ⟨193, 81, 8, 11003707437482022211095715454161347508715364961474752070664⟩,
  ⟨193, 112, 8, 654379147541578283835278772468322960160241981367716637753⟩,
  ⟨229, 107, 7, 139331829512739107185423432415632116861512109807338400032732922069024⟩,
  ⟨229, 122, 7, 482083515254383136651038824451114776858748206373295339354768389196946⟩]

def l17_1 : List (Nat × Nat) := []

theorem a17_1 : (g17_1).all (G33.approved 17 1 11) = true := by decide +kernel

theorem s17_1_0 : G33.spanB (G33.checked g17_1 l17_1) 0 128 = true := by decide +kernel

theorem s17_1_128 : G33.spanB (G33.checked g17_1 l17_1) 128 128 = true := by decide +kernel

theorem s17_1_256 : G33.spanB (G33.checked g17_1 l17_1) 256 128 = true := by decide +kernel

theorem s17_1_384 : G33.spanB (G33.checked g17_1 l17_1) 384 128 = true := by decide +kernel

theorem s17_1_512 : G33.spanB (G33.checked g17_1 l17_1) 512 128 = true := by decide +kernel

theorem s17_1_640 : G33.spanB (G33.checked g17_1 l17_1) 640 128 = true := by decide +kernel

theorem s17_1_768 : G33.spanB (G33.checked g17_1 l17_1) 768 128 = true := by decide +kernel

theorem s17_1_896 : G33.spanB (G33.checked g17_1 l17_1) 896 128 = true := by decide +kernel

theorem s17_1_1024 : G33.spanB (G33.checked g17_1 l17_1) 1024 128 = true := by decide +kernel

theorem s17_1_1152 : G33.spanB (G33.checked g17_1 l17_1) 1152 128 = true := by decide +kernel

theorem s17_1_1280 : G33.spanB (G33.checked g17_1 l17_1) 1280 128 = true := by decide +kernel

theorem s17_1_1408 : G33.spanB (G33.checked g17_1 l17_1) 1408 128 = true := by decide +kernel

theorem s17_1_1536 : G33.spanB (G33.checked g17_1 l17_1) 1536 128 = true := by decide +kernel

theorem e17_1 : ∀ j, j < 1664 → G33.checked g17_1 l17_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_1_1408 (by omega) (by omega)
  exact G33.readSpan s17_1_1536 (by omega) (by omega)

theorem shut17_1 : G33.Shut 11 (17, 1) :=
  G33.finish (G33.packCert g17_1 a17_1 e17_1) (by
    intro t ht
    simp [l17_1] at ht)

def g17_2 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 10742514593⟩,
  ⟨37, 31, 10, 29356015634⟩,
  ⟨61, 11, 9, 1229485310019217672⟩,
  ⟨61, 50, 9, 1752474268973154392⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 215192750293779493250⟩,
  ⟨97, 22, 9, 52167569383636682353371124818⟩,
  ⟨97, 75, 9, 13661774442040416696836605057⟩,
  ⟨109, 33, 8, 498361488248156074004048370613252⟩,
  ⟨109, 76, 8, 123499867617806487766967459545154⟩,
  ⟨157, 28, 8, 124661799055870817995557045583525344538945436306⟩,
  ⟨157, 129, 8, 50378809963565630851629452921562456146900428145⟩,
  ⟨181, 19, 8, 445617388482345993162100218745657487781657439812291440⟩,
  ⟨181, 162, 8, 2423710967019794327378733053950065675967141739105583616⟩,
  ⟨193, 81, 8, 4807869625545983342390723997555647839594174782314836394547⟩,
  ⟨193, 112, 8, 5957085549353350051637729943252402521389494722635526982416⟩,
  ⟨229, 107, 7, 112296104323874483825463285509736531114067416259151594638789075617081⟩,
  ⟨229, 122, 7, 242962148488581112649932265351083020580414396715014303639126547784705⟩]

def l17_2 : List (Nat × Nat) := []

theorem a17_2 : (g17_2).all (G33.approved 17 2 11) = true := by decide +kernel

theorem s17_2_0 : G33.spanB (G33.checked g17_2 l17_2) 0 128 = true := by decide +kernel

theorem s17_2_128 : G33.spanB (G33.checked g17_2 l17_2) 128 128 = true := by decide +kernel

theorem s17_2_256 : G33.spanB (G33.checked g17_2 l17_2) 256 128 = true := by decide +kernel

theorem s17_2_384 : G33.spanB (G33.checked g17_2 l17_2) 384 128 = true := by decide +kernel

theorem s17_2_512 : G33.spanB (G33.checked g17_2 l17_2) 512 128 = true := by decide +kernel

theorem s17_2_640 : G33.spanB (G33.checked g17_2 l17_2) 640 128 = true := by decide +kernel

theorem s17_2_768 : G33.spanB (G33.checked g17_2 l17_2) 768 128 = true := by decide +kernel

theorem s17_2_896 : G33.spanB (G33.checked g17_2 l17_2) 896 128 = true := by decide +kernel

theorem s17_2_1024 : G33.spanB (G33.checked g17_2 l17_2) 1024 128 = true := by decide +kernel

theorem s17_2_1152 : G33.spanB (G33.checked g17_2 l17_2) 1152 128 = true := by decide +kernel

theorem s17_2_1280 : G33.spanB (G33.checked g17_2 l17_2) 1280 128 = true := by decide +kernel

theorem s17_2_1408 : G33.spanB (G33.checked g17_2 l17_2) 1408 128 = true := by decide +kernel

theorem s17_2_1536 : G33.spanB (G33.checked g17_2 l17_2) 1536 128 = true := by decide +kernel

theorem e17_2 : ∀ j, j < 1664 → G33.checked g17_2 l17_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_2_1408 (by omega) (by omega)
  exact G33.readSpan s17_2_1536 (by omega) (by omega)

theorem shut17_2 : G33.Shut 11 (17, 2) :=
  G33.finish (G33.packCert g17_2 a17_2 e17_2) (by
    intro t ht
    simp [l17_2] at ht)

def g17_3 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 17822688022⟩,
  ⟨37, 31, 10, 104258352273⟩,
  ⟨61, 11, 9, 951009107527985⟩,
  ⟨61, 50, 9, 1373745221078200328⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 41671175102827201287595016456⟩,
  ⟨97, 75, 9, 90759506429972815969912382660⟩,
  ⟨109, 33, 8, 21234563475427803035440133499762⟩,
  ⟨109, 76, 8, 490633186908719840535977849264373⟩,
  ⟨157, 28, 8, 23305237660184675610889387409380218455604723749⟩,
  ⟨157, 129, 8, 137158370432113892182059965268290756688712509513⟩,
  ⟨181, 19, 8, 882597925665756157401270043335688130208053063649959649⟩,
  ⟨181, 162, 8, 205805920331595352734530302209281873043354504688674377⟩,
  ⟨193, 81, 8, 5253999476249732731112787942378375291058394512908539429587⟩,
  ⟨193, 112, 8, 883349053876602583646793227288405675150306135932491409969⟩]

def l17_3 : List (Nat × Nat) := []

theorem a17_3 : (g17_3).all (G33.approved 17 3 11) = true := by decide +kernel

theorem s17_3_0 : G33.spanB (G33.checked g17_3 l17_3) 0 128 = true := by decide +kernel

theorem s17_3_128 : G33.spanB (G33.checked g17_3 l17_3) 128 128 = true := by decide +kernel

theorem s17_3_256 : G33.spanB (G33.checked g17_3 l17_3) 256 128 = true := by decide +kernel

theorem s17_3_384 : G33.spanB (G33.checked g17_3 l17_3) 384 128 = true := by decide +kernel

theorem s17_3_512 : G33.spanB (G33.checked g17_3 l17_3) 512 128 = true := by decide +kernel

theorem s17_3_640 : G33.spanB (G33.checked g17_3 l17_3) 640 128 = true := by decide +kernel

theorem s17_3_768 : G33.spanB (G33.checked g17_3 l17_3) 768 128 = true := by decide +kernel

theorem s17_3_896 : G33.spanB (G33.checked g17_3 l17_3) 896 128 = true := by decide +kernel

theorem s17_3_1024 : G33.spanB (G33.checked g17_3 l17_3) 1024 128 = true := by decide +kernel

theorem s17_3_1152 : G33.spanB (G33.checked g17_3 l17_3) 1152 128 = true := by decide +kernel

theorem s17_3_1280 : G33.spanB (G33.checked g17_3 l17_3) 1280 128 = true := by decide +kernel

theorem s17_3_1408 : G33.spanB (G33.checked g17_3 l17_3) 1408 128 = true := by decide +kernel

theorem s17_3_1536 : G33.spanB (G33.checked g17_3 l17_3) 1536 128 = true := by decide +kernel

theorem e17_3 : ∀ j, j < 1664 → G33.checked g17_3 l17_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_3_1408 (by omega) (by omega)
  exact G33.readSpan s17_3_1536 (by omega) (by omega)

theorem shut17_3 : G33.Shut 11 (17, 3) :=
  G33.finish (G33.packCert g17_3 a17_3 e17_3) (by
    intro t ht
    simp [l17_3] at ht)

def g17_4 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 71555327024⟩,
  ⟨61, 11, 9, 1455791217086302987⟩,
  ⟨61, 50, 9, 288618383766719267⟩,
  ⟨73, 27, 9, 5710465953238689752233⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 32090653283933203044476453891⟩,
  ⟨97, 75, 9, 124032571703676795661244776500⟩,
  ⟨109, 33, 8, 46220039428172553364249499969042⟩,
  ⟨109, 76, 8, 397979161447889630890724368319836⟩,
  ⟨157, 28, 8, 94582535533885958144116809533468999156961253407⟩,
  ⟨157, 129, 8, 931431159247462068624610321092498711672893632⟩,
  ⟨181, 19, 8, 106492322909228365795699316441324784288033326055954436⟩,
  ⟨181, 162, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨193, 81, 8, 11801772900886955882023848948425137396746428377867830493218⟩,
  ⟨193, 112, 8, 7312752382738812707783086532245837719235098453054689671328⟩]

def l17_4 : List (Nat × Nat) := []

theorem a17_4 : (g17_4).all (G33.approved 17 4 11) = true := by decide +kernel

theorem s17_4_0 : G33.spanB (G33.checked g17_4 l17_4) 0 128 = true := by decide +kernel

theorem s17_4_128 : G33.spanB (G33.checked g17_4 l17_4) 128 128 = true := by decide +kernel

theorem s17_4_256 : G33.spanB (G33.checked g17_4 l17_4) 256 128 = true := by decide +kernel

theorem s17_4_384 : G33.spanB (G33.checked g17_4 l17_4) 384 128 = true := by decide +kernel

theorem s17_4_512 : G33.spanB (G33.checked g17_4 l17_4) 512 128 = true := by decide +kernel

theorem s17_4_640 : G33.spanB (G33.checked g17_4 l17_4) 640 128 = true := by decide +kernel

theorem s17_4_768 : G33.spanB (G33.checked g17_4 l17_4) 768 128 = true := by decide +kernel

theorem s17_4_896 : G33.spanB (G33.checked g17_4 l17_4) 896 128 = true := by decide +kernel

theorem s17_4_1024 : G33.spanB (G33.checked g17_4 l17_4) 1024 128 = true := by decide +kernel

theorem s17_4_1152 : G33.spanB (G33.checked g17_4 l17_4) 1152 128 = true := by decide +kernel

theorem s17_4_1280 : G33.spanB (G33.checked g17_4 l17_4) 1280 128 = true := by decide +kernel

theorem s17_4_1408 : G33.spanB (G33.checked g17_4 l17_4) 1408 128 = true := by decide +kernel

theorem s17_4_1536 : G33.spanB (G33.checked g17_4 l17_4) 1536 128 = true := by decide +kernel

theorem e17_4 : ∀ j, j < 1664 → G33.checked g17_4 l17_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_4_1408 (by omega) (by omega)
  exact G33.readSpan s17_4_1536 (by omega) (by omega)

theorem shut17_4 : G33.Shut 11 (17, 4) :=
  G33.finish (G33.packCert g17_4 a17_4 e17_4) (by
    intro t ht
    simp [l17_4] at ht)

def g17_5 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 96276644108⟩,
  ⟨61, 11, 9, 226451025463193601⟩,
  ⟨61, 50, 9, 955159924716972899⟩,
  ⟨73, 27, 9, 8860788656999711883298⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 19849721686398993864824550211⟩,
  ⟨97, 75, 9, 16540569887190709953213047124⟩,
  ⟨109, 33, 8, 387026203330745492358455927798⟩,
  ⟨109, 76, 8, 270488834809631834163268087287172⟩,
  ⟨157, 28, 8, 150588593749234706698728043656433775603576029591⟩,
  ⟨157, 129, 8, 26552001849158782845212990322110844904469252232⟩,
  ⟨181, 19, 8, 15180803062035735668481170667796272001950285958663394⟩,
  ⟨181, 162, 8, 431507125514672134076520193170112223949184272864396598⟩,
  ⟨193, 81, 8, 4386591195813432583129894793085434089243968672980326679568⟩,
  ⟨193, 112, 8, 8294680119785103068956489649290137098925028446906723801350⟩,
  ⟨229, 107, 7, 83750808500770651957246053593494369528055417694772547794195112842392⟩,
  ⟨229, 122, 7, 95442977972096460423816345561154966124573409849823224735707014273301⟩]

def l17_5 : List (Nat × Nat) := []

theorem a17_5 : (g17_5).all (G33.approved 17 5 11) = true := by decide +kernel

theorem s17_5_0 : G33.spanB (G33.checked g17_5 l17_5) 0 128 = true := by decide +kernel

theorem s17_5_128 : G33.spanB (G33.checked g17_5 l17_5) 128 128 = true := by decide +kernel

theorem s17_5_256 : G33.spanB (G33.checked g17_5 l17_5) 256 128 = true := by decide +kernel

theorem s17_5_384 : G33.spanB (G33.checked g17_5 l17_5) 384 128 = true := by decide +kernel

theorem s17_5_512 : G33.spanB (G33.checked g17_5 l17_5) 512 128 = true := by decide +kernel

theorem s17_5_640 : G33.spanB (G33.checked g17_5 l17_5) 640 128 = true := by decide +kernel

theorem s17_5_768 : G33.spanB (G33.checked g17_5 l17_5) 768 128 = true := by decide +kernel

theorem s17_5_896 : G33.spanB (G33.checked g17_5 l17_5) 896 128 = true := by decide +kernel

theorem s17_5_1024 : G33.spanB (G33.checked g17_5 l17_5) 1024 128 = true := by decide +kernel

theorem s17_5_1152 : G33.spanB (G33.checked g17_5 l17_5) 1152 128 = true := by decide +kernel

theorem s17_5_1280 : G33.spanB (G33.checked g17_5 l17_5) 1280 128 = true := by decide +kernel

theorem s17_5_1408 : G33.spanB (G33.checked g17_5 l17_5) 1408 128 = true := by decide +kernel

theorem s17_5_1536 : G33.spanB (G33.checked g17_5 l17_5) 1536 128 = true := by decide +kernel

theorem e17_5 : ∀ j, j < 1664 → G33.checked g17_5 l17_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_5_1408 (by omega) (by omega)
  exact G33.readSpan s17_5_1536 (by omega) (by omega)

theorem shut17_5 : G33.Shut 11 (17, 5) :=
  G33.finish (G33.packCert g17_5 a17_5 e17_5) (by
    intro t ht
    simp [l17_5] at ht)

def g17_6 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 40139601664⟩,
  ⟨37, 31, 10, 20804803056⟩,
  ⟨61, 11, 9, 298751078958105122⟩,
  ⟨61, 50, 9, 950596522229808⟩,
  ⟨73, 27, 9, 355268182360602264800⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 93833281100068227480159357735⟩,
  ⟨97, 75, 9, 7740642303652554564063759637⟩,
  ⟨109, 33, 8, 7731163579137463670203572158854⟩,
  ⟨109, 76, 8, 81867544214124593263320411220676⟩,
  ⟨157, 28, 8, 171405937571804520844006007399288474281696502339⟩,
  ⟨157, 129, 8, 86353536751783019907322077148383065491361517616⟩,
  ⟨181, 19, 8, 1569163646467588354322701462828113542158809339175436896⟩,
  ⟨181, 162, 8, 1544667226939457698503195839408395316871161199612133602⟩,
  ⟨193, 81, 8, 4708465565306330144720990574748698375522480980429436432413⟩,
  ⟨193, 112, 8, 1576172103420878848821837724725813251081237255117873371136⟩,
  ⟨229, 107, 7, 285159398100053656190231188124620727924600662255546773365558538152096⟩]

def l17_6 : List (Nat × Nat) := []

theorem a17_6 : (g17_6).all (G33.approved 17 6 11) = true := by decide +kernel

theorem s17_6_0 : G33.spanB (G33.checked g17_6 l17_6) 0 128 = true := by decide +kernel

theorem s17_6_128 : G33.spanB (G33.checked g17_6 l17_6) 128 128 = true := by decide +kernel

theorem s17_6_256 : G33.spanB (G33.checked g17_6 l17_6) 256 128 = true := by decide +kernel

theorem s17_6_384 : G33.spanB (G33.checked g17_6 l17_6) 384 128 = true := by decide +kernel

theorem s17_6_512 : G33.spanB (G33.checked g17_6 l17_6) 512 128 = true := by decide +kernel

theorem s17_6_640 : G33.spanB (G33.checked g17_6 l17_6) 640 128 = true := by decide +kernel

theorem s17_6_768 : G33.spanB (G33.checked g17_6 l17_6) 768 128 = true := by decide +kernel

theorem s17_6_896 : G33.spanB (G33.checked g17_6 l17_6) 896 128 = true := by decide +kernel

theorem s17_6_1024 : G33.spanB (G33.checked g17_6 l17_6) 1024 128 = true := by decide +kernel

theorem s17_6_1152 : G33.spanB (G33.checked g17_6 l17_6) 1152 128 = true := by decide +kernel

theorem s17_6_1280 : G33.spanB (G33.checked g17_6 l17_6) 1280 128 = true := by decide +kernel

theorem s17_6_1408 : G33.spanB (G33.checked g17_6 l17_6) 1408 128 = true := by decide +kernel

theorem s17_6_1536 : G33.spanB (G33.checked g17_6 l17_6) 1536 128 = true := by decide +kernel

theorem e17_6 : ∀ j, j < 1664 → G33.checked g17_6 l17_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_6_1408 (by omega) (by omega)
  exact G33.readSpan s17_6_1536 (by omega) (by omega)

theorem shut17_6 : G33.Shut 11 (17, 6) :=
  G33.finish (G33.packCert g17_6 a17_6 e17_6) (by
    intro t ht
    simp [l17_6] at ht)

def g17_7 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 9742504996⟩,
  ⟨37, 31, 10, 86711124⟩,
  ⟨61, 11, 9, 883277358914093651⟩,
  ⟨61, 50, 9, 882714377284879939⟩,
  ⟨73, 27, 9, 2960003311336788919024⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 85622268134334961732016779416⟩,
  ⟨97, 75, 9, 79800046049467778137407386132⟩,
  ⟨109, 33, 8, 206205250904079884900161323837448⟩,
  ⟨109, 76, 8, 204211217647823240795691923567627⟩,
  ⟨157, 28, 8, 51382327640960987214045143356923483062908758537⟩,
  ⟨157, 129, 8, 108662843486399713077484472414128347424741377668⟩,
  ⟨181, 19, 8, 223041226405414997767700491542988542748794115550408719⟩,
  ⟨181, 162, 8, 315240062879009645791644426631454663392789808873154060⟩,
  ⟨193, 81, 8, 3268087421155552635273902008966981111267324150845737844354⟩,
  ⟨193, 112, 8, 3940070286545516874588271057858201045778519806259726059573⟩,
  ⟨229, 107, 7, 72481618909376434689134528053407612188130485602827940378897183998412⟩]

def l17_7 : List (Nat × Nat) := []

theorem a17_7 : (g17_7).all (G33.approved 17 7 11) = true := by decide +kernel

theorem s17_7_0 : G33.spanB (G33.checked g17_7 l17_7) 0 128 = true := by decide +kernel

theorem s17_7_128 : G33.spanB (G33.checked g17_7 l17_7) 128 128 = true := by decide +kernel

theorem s17_7_256 : G33.spanB (G33.checked g17_7 l17_7) 256 128 = true := by decide +kernel

theorem s17_7_384 : G33.spanB (G33.checked g17_7 l17_7) 384 128 = true := by decide +kernel

theorem s17_7_512 : G33.spanB (G33.checked g17_7 l17_7) 512 128 = true := by decide +kernel

theorem s17_7_640 : G33.spanB (G33.checked g17_7 l17_7) 640 128 = true := by decide +kernel

theorem s17_7_768 : G33.spanB (G33.checked g17_7 l17_7) 768 128 = true := by decide +kernel

theorem s17_7_896 : G33.spanB (G33.checked g17_7 l17_7) 896 128 = true := by decide +kernel

theorem s17_7_1024 : G33.spanB (G33.checked g17_7 l17_7) 1024 128 = true := by decide +kernel

theorem s17_7_1152 : G33.spanB (G33.checked g17_7 l17_7) 1152 128 = true := by decide +kernel

theorem s17_7_1280 : G33.spanB (G33.checked g17_7 l17_7) 1280 128 = true := by decide +kernel

theorem s17_7_1408 : G33.spanB (G33.checked g17_7 l17_7) 1408 128 = true := by decide +kernel

theorem s17_7_1536 : G33.spanB (G33.checked g17_7 l17_7) 1536 128 = true := by decide +kernel

theorem e17_7 : ∀ j, j < 1664 → G33.checked g17_7 l17_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_7_1408 (by omega) (by omega)
  exact G33.readSpan s17_7_1536 (by omega) (by omega)

theorem shut17_7 : G33.Shut 11 (17, 7) :=
  G33.finish (G33.packCert g17_7 a17_7 e17_7) (by
    intro t ht
    simp [l17_7] at ht)

def g17_8 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 92646592514⟩,
  ⟨37, 31, 10, 40863007037⟩,
  ⟨61, 11, 9, 669198516234592352⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 7831382018530307214948⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 85041967743663665161590943933⟩,
  ⟨97, 75, 9, 12392103946405933399121402696⟩,
  ⟨109, 33, 8, 506501370916866443328265730147665⟩,
  ⟨109, 76, 8, 276413441998823216785268488537662⟩,
  ⟨157, 28, 8, 104708401716193878040304185780138787284675205866⟩,
  ⟨157, 129, 8, 24985381199872894198717935913135973498011910958⟩,
  ⟨181, 19, 8, 851649317164035586777671328980552788710755550396713314⟩,
  ⟨181, 162, 8, 1532031646654902593147148521239227841220269230801921⟩,
  ⟨193, 81, 8, 537194342145209735184636368959082173073885575612029010436⟩,
  ⟨193, 112, 8, 9746779490142104295258355084694100984089053304021805834266⟩,
  ⟨229, 107, 7, 80900429787474056268128495229475382072407414678405987560150311300745⟩]

def l17_8 : List (Nat × Nat) := []

theorem a17_8 : (g17_8).all (G33.approved 17 8 11) = true := by decide +kernel

theorem s17_8_0 : G33.spanB (G33.checked g17_8 l17_8) 0 128 = true := by decide +kernel

theorem s17_8_128 : G33.spanB (G33.checked g17_8 l17_8) 128 128 = true := by decide +kernel

theorem s17_8_256 : G33.spanB (G33.checked g17_8 l17_8) 256 128 = true := by decide +kernel

theorem s17_8_384 : G33.spanB (G33.checked g17_8 l17_8) 384 128 = true := by decide +kernel

theorem s17_8_512 : G33.spanB (G33.checked g17_8 l17_8) 512 128 = true := by decide +kernel

theorem s17_8_640 : G33.spanB (G33.checked g17_8 l17_8) 640 128 = true := by decide +kernel

theorem s17_8_768 : G33.spanB (G33.checked g17_8 l17_8) 768 128 = true := by decide +kernel

theorem s17_8_896 : G33.spanB (G33.checked g17_8 l17_8) 896 128 = true := by decide +kernel

theorem s17_8_1024 : G33.spanB (G33.checked g17_8 l17_8) 1024 128 = true := by decide +kernel

theorem s17_8_1152 : G33.spanB (G33.checked g17_8 l17_8) 1152 128 = true := by decide +kernel

theorem s17_8_1280 : G33.spanB (G33.checked g17_8 l17_8) 1280 128 = true := by decide +kernel

theorem s17_8_1408 : G33.spanB (G33.checked g17_8 l17_8) 1408 128 = true := by decide +kernel

theorem s17_8_1536 : G33.spanB (G33.checked g17_8 l17_8) 1536 128 = true := by decide +kernel

theorem e17_8 : ∀ j, j < 1664 → G33.checked g17_8 l17_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s17_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s17_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s17_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s17_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s17_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s17_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s17_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s17_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s17_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s17_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s17_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s17_8_1408 (by omega) (by omega)
  exact G33.readSpan s17_8_1536 (by omega) (by omega)

theorem shut17_8 : G33.Shut 11 (17, 8) :=
  G33.finish (G33.packCert g17_8 a17_8 e17_8) (by
    intro t ht
    simp [l17_8] at ht)

end QEG
