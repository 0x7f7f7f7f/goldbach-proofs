import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 1+1i, 2+0i, 2+1i, 2+2i, 3+0i, 3+1i, 3+2i, 3+3i, 4+0i, 4+1i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g1_1 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 950596522229808⟩,
  ⟨61, 50, 9, 38299293966401668⟩,
  ⟨73, 27, 9, 4814652127975501103220⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 20631850488791403607442564644⟩,
  ⟨109, 33, 8, 292595148110175388870228618290193⟩,
  ⟨109, 76, 8, 310666085778756597465528624240059⟩,
  ⟨157, 28, 8, 85664187336782294103337352207290614644667453515⟩,
  ⟨157, 129, 8, 51447827469401498658749399391664859596070526241⟩,
  ⟨181, 19, 8, 660458484692645411163809668856069966826165820250415580⟩,
  ⟨181, 162, 8, 670841626175555533562299014446590562446965996597289144⟩]

def l1_1 : List (Nat × Nat) := [(13322, 10256), (13391, 13223), (16358, 13292), (5305, 21309), (1320, 25294)]

theorem a1_1 : (g1_1).all (G33.approved 1 1 11) = true := by decide +kernel

theorem s1_1_0 : G33.spanB (G33.checked g1_1 l1_1) 0 128 = true := by decide +kernel

theorem s1_1_128 : G33.spanB (G33.checked g1_1 l1_1) 128 128 = true := by decide +kernel

theorem s1_1_256 : G33.spanB (G33.checked g1_1 l1_1) 256 128 = true := by decide +kernel

theorem s1_1_384 : G33.spanB (G33.checked g1_1 l1_1) 384 128 = true := by decide +kernel

theorem s1_1_512 : G33.spanB (G33.checked g1_1 l1_1) 512 128 = true := by decide +kernel

theorem s1_1_640 : G33.spanB (G33.checked g1_1 l1_1) 640 128 = true := by decide +kernel

theorem s1_1_768 : G33.spanB (G33.checked g1_1 l1_1) 768 128 = true := by decide +kernel

theorem s1_1_896 : G33.spanB (G33.checked g1_1 l1_1) 896 128 = true := by decide +kernel

theorem s1_1_1024 : G33.spanB (G33.checked g1_1 l1_1) 1024 128 = true := by decide +kernel

theorem s1_1_1152 : G33.spanB (G33.checked g1_1 l1_1) 1152 128 = true := by decide +kernel

theorem s1_1_1280 : G33.spanB (G33.checked g1_1 l1_1) 1280 128 = true := by decide +kernel

theorem s1_1_1408 : G33.spanB (G33.checked g1_1 l1_1) 1408 128 = true := by decide +kernel

theorem s1_1_1536 : G33.spanB (G33.checked g1_1 l1_1) 1536 128 = true := by decide +kernel

theorem e1_1 : ∀ j, j < 1664 → G33.checked g1_1 l1_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s1_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s1_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s1_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s1_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s1_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s1_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s1_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s1_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s1_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s1_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s1_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s1_1_1408 (by omega) (by omega)
  exact G33.readSpan s1_1_1536 (by omega) (by omega)

theorem shut1_1 : G33.Shut 11 (1, 1) :=
  G33.finish (G33.packCert g1_1 a1_1 e1_1) (by
    intro t ht
    simp only [l1_1, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · unfold G33.Costs; exact ⟨-1518, -1533, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, -84, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨1518, -1533, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, 8002, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, 11987, by norm_num, by norm_num⟩)

def g2_0 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 376007390538536519682⟩,
  ⟨97, 22, 9, 81817274408584801207200017408⟩,
  ⟨97, 75, 9, 81817274408584801207200017408⟩,
  ⟨109, 33, 8, 88990250625258916038749604761621⟩,
  ⟨109, 76, 8, 88990250625258916038749604761621⟩,
  ⟨157, 28, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨157, 129, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨181, 19, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨181, 162, 8, 230685371282242289093911900229268861721979977616991310⟩,
  ⟨193, 81, 8, 9474251144575297587598664326130297487277766940696680614186⟩,
  ⟨193, 112, 8, 9474251144575297587598664326130297487277766940696680614186⟩]

def l2_0 : List (Nat × Nat) := [(3061, 13307)]

theorem a2_0 : (g2_0).all (G33.approved 2 0 11) = true := by decide +kernel

theorem s2_0_0 : G33.spanB (G33.checked g2_0 l2_0) 0 128 = true := by decide +kernel

theorem s2_0_128 : G33.spanB (G33.checked g2_0 l2_0) 128 128 = true := by decide +kernel

theorem s2_0_256 : G33.spanB (G33.checked g2_0 l2_0) 256 128 = true := by decide +kernel

theorem s2_0_384 : G33.spanB (G33.checked g2_0 l2_0) 384 128 = true := by decide +kernel

theorem s2_0_512 : G33.spanB (G33.checked g2_0 l2_0) 512 128 = true := by decide +kernel

theorem s2_0_640 : G33.spanB (G33.checked g2_0 l2_0) 640 128 = true := by decide +kernel

theorem s2_0_768 : G33.spanB (G33.checked g2_0 l2_0) 768 128 = true := by decide +kernel

theorem s2_0_896 : G33.spanB (G33.checked g2_0 l2_0) 896 128 = true := by decide +kernel

theorem s2_0_1024 : G33.spanB (G33.checked g2_0 l2_0) 1024 128 = true := by decide +kernel

theorem s2_0_1152 : G33.spanB (G33.checked g2_0 l2_0) 1152 128 = true := by decide +kernel

theorem s2_0_1280 : G33.spanB (G33.checked g2_0 l2_0) 1280 128 = true := by decide +kernel

theorem s2_0_1408 : G33.spanB (G33.checked g2_0 l2_0) 1408 128 = true := by decide +kernel

theorem s2_0_1536 : G33.spanB (G33.checked g2_0 l2_0) 1536 128 = true := by decide +kernel

theorem e2_0 : ∀ j, j < 1664 → G33.checked g2_0 l2_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s2_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s2_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s2_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s2_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s2_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s2_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s2_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s2_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s2_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s2_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s2_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s2_0_1408 (by omega) (by omega)
  exact G33.readSpan s2_0_1536 (by omega) (by omega)

theorem shut2_0 : G33.Shut 11 (2, 0) :=
  G33.finish (G33.packCert g2_0 a2_0 e2_0) (by
    intro t ht
    simp only [l2_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨-5123, 0, by norm_num, by norm_num⟩)

def g2_1 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 643240874749110788352⟩,
  ⟨97, 22, 9, 4048090183411913345354361820⟩,
  ⟨97, 75, 9, 15233665989302943319289233425⟩,
  ⟨109, 33, 8, 96351449870478498583225934587464⟩,
  ⟨109, 76, 8, 507863664736394783188921520016944⟩,
  ⟨157, 28, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨157, 129, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨181, 19, 8, 6151463832858578950041964164737853888053313348312230⟩,
  ⟨181, 162, 8, 1200744334068912174268369241493704485735438863477934480⟩,
  ⟨193, 81, 8, 9962757134960067718114412333052320216940012003506800648⟩,
  ⟨193, 112, 8, 501893122701326454585189632716867539750576317621450633554⟩,
  ⟨229, 107, 7, 617157650419157636199702730760204008392519892843857430361368615201541⟩,
  ⟨229, 122, 7, 139331829512739107185423432415632116861512109807338400032732922069024⟩,
  ⟨241, 64, 7, 353742332789094415034356411717290485825508032610365599779096957435602352⟩]

def l2_1 : List (Nat × Nat) := []

theorem a2_1 : (g2_1).all (G33.approved 2 1 11) = true := by decide +kernel

theorem s2_1_0 : G33.spanB (G33.checked g2_1 l2_1) 0 128 = true := by decide +kernel

theorem s2_1_128 : G33.spanB (G33.checked g2_1 l2_1) 128 128 = true := by decide +kernel

theorem s2_1_256 : G33.spanB (G33.checked g2_1 l2_1) 256 128 = true := by decide +kernel

theorem s2_1_384 : G33.spanB (G33.checked g2_1 l2_1) 384 128 = true := by decide +kernel

theorem s2_1_512 : G33.spanB (G33.checked g2_1 l2_1) 512 128 = true := by decide +kernel

theorem s2_1_640 : G33.spanB (G33.checked g2_1 l2_1) 640 128 = true := by decide +kernel

theorem s2_1_768 : G33.spanB (G33.checked g2_1 l2_1) 768 128 = true := by decide +kernel

theorem s2_1_896 : G33.spanB (G33.checked g2_1 l2_1) 896 128 = true := by decide +kernel

theorem s2_1_1024 : G33.spanB (G33.checked g2_1 l2_1) 1024 128 = true := by decide +kernel

theorem s2_1_1152 : G33.spanB (G33.checked g2_1 l2_1) 1152 128 = true := by decide +kernel

theorem s2_1_1280 : G33.spanB (G33.checked g2_1 l2_1) 1280 128 = true := by decide +kernel

theorem s2_1_1408 : G33.spanB (G33.checked g2_1 l2_1) 1408 128 = true := by decide +kernel

theorem s2_1_1536 : G33.spanB (G33.checked g2_1 l2_1) 1536 128 = true := by decide +kernel

theorem e2_1 : ∀ j, j < 1664 → G33.checked g2_1 l2_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s2_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s2_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s2_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s2_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s2_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s2_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s2_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s2_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s2_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s2_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s2_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s2_1_1408 (by omega) (by omega)
  exact G33.readSpan s2_1_1536 (by omega) (by omega)

theorem shut2_1 : G33.Shut 11 (2, 1) :=
  G33.finish (G33.packCert g2_1 a2_1 e2_1) (by
    intro t ht
    simp [l2_1] at ht)

def g2_2 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 19891106433⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 1560408641527979714227⟩,
  ⟨97, 22, 9, 60780976050897307662650967095⟩,
  ⟨97, 75, 9, 2359979832649184347942887687⟩,
  ⟨109, 33, 8, 81290585001997024088047758150985⟩,
  ⟨109, 76, 8, 346708517641909149893976400610825⟩,
  ⟨157, 28, 8, 21766796057116226870033928946267383021224100441⟩,
  ⟨157, 129, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨181, 19, 8, 440520138624274294130209803831965941829581617350449425⟩,
  ⟨181, 162, 8, 892312705749142591806833340563600405193515026905043969⟩,
  ⟨193, 81, 8, 4321972798947543746466043137445943169284789573485821703189⟩,
  ⟨193, 112, 8, 1209272911564747753401781541896854638298145213629405167761⟩,
  ⟨229, 107, 7, 113487804348719186337422395731404748037038247453612439564219672830081⟩,
  ⟨229, 122, 7, 15753303972547362058222728405750674079891380309504048710061845528699⟩,
  ⟨241, 64, 7, 1774619139884513034542282616992435199858448941425901295931872253722026789⟩,
  ⟨241, 177, 7, 281300195553039438352030766881904546604383687140221287884146377205290117⟩,
  ⟨277, 60, 7, 74243126832142178907408312831186565596924280551969938541330940158367700169119113229⟩]

def l2_2 : List (Nat × Nat) := [(13315, 13299), (13307, 13307)]

theorem a2_2 : (g2_2).all (G33.approved 2 2 11) = true := by decide +kernel

theorem s2_2_0 : G33.spanB (G33.checked g2_2 l2_2) 0 128 = true := by decide +kernel

theorem s2_2_128 : G33.spanB (G33.checked g2_2 l2_2) 128 128 = true := by decide +kernel

theorem s2_2_256 : G33.spanB (G33.checked g2_2 l2_2) 256 128 = true := by decide +kernel

theorem s2_2_384 : G33.spanB (G33.checked g2_2 l2_2) 384 128 = true := by decide +kernel

theorem s2_2_512 : G33.spanB (G33.checked g2_2 l2_2) 512 128 = true := by decide +kernel

theorem s2_2_640 : G33.spanB (G33.checked g2_2 l2_2) 640 128 = true := by decide +kernel

theorem s2_2_768 : G33.spanB (G33.checked g2_2 l2_2) 768 128 = true := by decide +kernel

theorem s2_2_896 : G33.spanB (G33.checked g2_2 l2_2) 896 128 = true := by decide +kernel

theorem s2_2_1024 : G33.spanB (G33.checked g2_2 l2_2) 1024 128 = true := by decide +kernel

theorem s2_2_1152 : G33.spanB (G33.checked g2_2 l2_2) 1152 128 = true := by decide +kernel

theorem s2_2_1280 : G33.spanB (G33.checked g2_2 l2_2) 1280 128 = true := by decide +kernel

theorem s2_2_1408 : G33.spanB (G33.checked g2_2 l2_2) 1408 128 = true := by decide +kernel

theorem s2_2_1536 : G33.spanB (G33.checked g2_2 l2_2) 1536 128 = true := by decide +kernel

theorem e2_2 : ∀ j, j < 1664 → G33.checked g2_2 l2_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s2_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s2_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s2_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s2_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s2_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s2_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s2_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s2_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s2_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s2_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s2_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s2_2_1408 (by omega) (by omega)
  exact G33.readSpan s2_2_1536 (by omega) (by omega)

theorem shut2_2 : G33.Shut 11 (2, 2) :=
  G33.finish (G33.packCert g2_2 a2_2 e2_2) (by
    intro t ht
    simp only [l2_2, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · unfold G33.Costs; exact ⟨0, -4, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨0, 0, by norm_num, by norm_num⟩)

def g3_0 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 109003164194⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 4209976859513008951333⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 16596799681247298847411634304⟩,
  ⟨97, 75, 9, 16596799681247298847411634304⟩,
  ⟨109, 33, 8, 494393338786247387250052802699648⟩,
  ⟨109, 76, 8, 494393338786247387250052802699648⟩,
  ⟨157, 28, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨157, 129, 8, 4317068197956019883187370582238211855790708800⟩,
  ⟨181, 19, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨181, 162, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨193, 81, 8, 1925937394173726483720256809021443214458253014349284901025⟩,
  ⟨193, 112, 8, 1925937394173726483720256809021443214458253014349284901025⟩,
  ⟨229, 107, 7, 14476893883318961303402045863464989215882643572002659028970740733200⟩]

def l3_0 : List (Nat × Nat) := []

theorem a3_0 : (g3_0).all (G33.approved 3 0 11) = true := by decide +kernel

theorem s3_0_0 : G33.spanB (G33.checked g3_0 l3_0) 0 128 = true := by decide +kernel

theorem s3_0_128 : G33.spanB (G33.checked g3_0 l3_0) 128 128 = true := by decide +kernel

theorem s3_0_256 : G33.spanB (G33.checked g3_0 l3_0) 256 128 = true := by decide +kernel

theorem s3_0_384 : G33.spanB (G33.checked g3_0 l3_0) 384 128 = true := by decide +kernel

theorem s3_0_512 : G33.spanB (G33.checked g3_0 l3_0) 512 128 = true := by decide +kernel

theorem s3_0_640 : G33.spanB (G33.checked g3_0 l3_0) 640 128 = true := by decide +kernel

theorem s3_0_768 : G33.spanB (G33.checked g3_0 l3_0) 768 128 = true := by decide +kernel

theorem s3_0_896 : G33.spanB (G33.checked g3_0 l3_0) 896 128 = true := by decide +kernel

theorem s3_0_1024 : G33.spanB (G33.checked g3_0 l3_0) 1024 128 = true := by decide +kernel

theorem s3_0_1152 : G33.spanB (G33.checked g3_0 l3_0) 1152 128 = true := by decide +kernel

theorem s3_0_1280 : G33.spanB (G33.checked g3_0 l3_0) 1280 128 = true := by decide +kernel

theorem s3_0_1408 : G33.spanB (G33.checked g3_0 l3_0) 1408 128 = true := by decide +kernel

theorem s3_0_1536 : G33.spanB (G33.checked g3_0 l3_0) 1536 128 = true := by decide +kernel

theorem e3_0 : ∀ j, j < 1664 → G33.checked g3_0 l3_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s3_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s3_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s3_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s3_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s3_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s3_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s3_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s3_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s3_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s3_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s3_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s3_0_1408 (by omega) (by omega)
  exact G33.readSpan s3_0_1536 (by omega) (by omega)

theorem shut3_0 : G33.Shut 11 (3, 0) :=
  G33.finish (G33.packCert g3_0 a3_0 e3_0) (by
    intro t ht
    simp [l3_0] at ht)

def g3_1 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 2728316738730371187913⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 35049380573128481008218290248⟩,
  ⟨97, 75, 9, 93477966942722785361774511201⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 81545745394770704942985676412180⟩,
  ⟨157, 28, 8, 31817634521110829614450408412600515248522403906⟩,
  ⟨157, 129, 8, 46484916998943597132005559233816440122684507802⟩,
  ⟨181, 19, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨181, 162, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨193, 81, 8, 1889712616071394938121755784916347566676028445424447652644⟩,
  ⟨193, 112, 8, 6832647878849133666969383099724143535726181598607845426978⟩,
  ⟨229, 107, 7, 402935523718972399989633778703226650681374604145712792893550093669452⟩,
  ⟨229, 122, 7, 629415332532914402006227834504648439284262341750340936957308324241⟩]

def l3_1 : List (Nat × Nat) := []

theorem a3_1 : (g3_1).all (G33.approved 3 1 11) = true := by decide +kernel

theorem s3_1_0 : G33.spanB (G33.checked g3_1 l3_1) 0 128 = true := by decide +kernel

theorem s3_1_128 : G33.spanB (G33.checked g3_1 l3_1) 128 128 = true := by decide +kernel

theorem s3_1_256 : G33.spanB (G33.checked g3_1 l3_1) 256 128 = true := by decide +kernel

theorem s3_1_384 : G33.spanB (G33.checked g3_1 l3_1) 384 128 = true := by decide +kernel

theorem s3_1_512 : G33.spanB (G33.checked g3_1 l3_1) 512 128 = true := by decide +kernel

theorem s3_1_640 : G33.spanB (G33.checked g3_1 l3_1) 640 128 = true := by decide +kernel

theorem s3_1_768 : G33.spanB (G33.checked g3_1 l3_1) 768 128 = true := by decide +kernel

theorem s3_1_896 : G33.spanB (G33.checked g3_1 l3_1) 896 128 = true := by decide +kernel

theorem s3_1_1024 : G33.spanB (G33.checked g3_1 l3_1) 1024 128 = true := by decide +kernel

theorem s3_1_1152 : G33.spanB (G33.checked g3_1 l3_1) 1152 128 = true := by decide +kernel

theorem s3_1_1280 : G33.spanB (G33.checked g3_1 l3_1) 1280 128 = true := by decide +kernel

theorem s3_1_1408 : G33.spanB (G33.checked g3_1 l3_1) 1408 128 = true := by decide +kernel

theorem s3_1_1536 : G33.spanB (G33.checked g3_1 l3_1) 1536 128 = true := by decide +kernel

theorem e3_1 : ∀ j, j < 1664 → G33.checked g3_1 l3_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s3_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s3_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s3_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s3_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s3_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s3_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s3_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s3_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s3_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s3_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s3_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s3_1_1408 (by omega) (by omega)
  exact G33.readSpan s3_1_1536 (by omega) (by omega)

theorem shut3_1 : G33.Shut 11 (3, 1) :=
  G33.finish (G33.packCert g3_1 a3_1 e3_1) (by
    intro t ht
    simp [l3_1] at ht)

def g3_2 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 156662828856512512⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 485785401994503840768⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 79315319644837829467618476325⟩,
  ⟨97, 75, 9, 23095471614564292570321533980⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 53917327995385081034756955817927⟩,
  ⟨157, 28, 8, 547849892942427098039444807881941350937497603⟩,
  ⟨157, 129, 8, 55072561901212140906689924749499523144318287888⟩,
  ⟨181, 19, 8, 1680670313279076411459997071601791683145914818706426146⟩,
  ⟨181, 162, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨193, 81, 8, 296386081035412344909184935864035571621544139273053495842⟩,
  ⟨193, 112, 8, 7261733682842092321758120642296596182007519362013271720314⟩]

def l3_2 : List (Nat × Nat) := [(4455, 3887), (13478, 11588)]

theorem a3_2 : (g3_2).all (G33.approved 3 2 11) = true := by decide +kernel

theorem s3_2_0 : G33.spanB (G33.checked g3_2 l3_2) 0 128 = true := by decide +kernel

theorem s3_2_128 : G33.spanB (G33.checked g3_2 l3_2) 128 128 = true := by decide +kernel

theorem s3_2_256 : G33.spanB (G33.checked g3_2 l3_2) 256 128 = true := by decide +kernel

theorem s3_2_384 : G33.spanB (G33.checked g3_2 l3_2) 384 128 = true := by decide +kernel

theorem s3_2_512 : G33.spanB (G33.checked g3_2 l3_2) 512 128 = true := by decide +kernel

theorem s3_2_640 : G33.spanB (G33.checked g3_2 l3_2) 640 128 = true := by decide +kernel

theorem s3_2_768 : G33.spanB (G33.checked g3_2 l3_2) 768 128 = true := by decide +kernel

theorem s3_2_896 : G33.spanB (G33.checked g3_2 l3_2) 896 128 = true := by decide +kernel

theorem s3_2_1024 : G33.spanB (G33.checked g3_2 l3_2) 1024 128 = true := by decide +kernel

theorem s3_2_1152 : G33.spanB (G33.checked g3_2 l3_2) 1152 128 = true := by decide +kernel

theorem s3_2_1280 : G33.spanB (G33.checked g3_2 l3_2) 1280 128 = true := by decide +kernel

theorem s3_2_1408 : G33.spanB (G33.checked g3_2 l3_2) 1408 128 = true := by decide +kernel

theorem s3_2_1536 : G33.spanB (G33.checked g3_2 l3_2) 1536 128 = true := by decide +kernel

theorem e3_2 : ∀ j, j < 1664 → G33.checked g3_2 l3_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s3_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s3_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s3_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s3_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s3_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s3_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s3_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s3_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s3_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s3_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s3_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s3_2_1408 (by omega) (by omega)
  exact G33.readSpan s3_2_1536 (by omega) (by omega)

theorem shut3_2 : G33.Shut 11 (3, 2) :=
  G33.finish (G33.packCert g3_2 a3_2 e3_2) (by
    intro t ht
    simp only [l3_2, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · unfold G33.Costs; exact ⟨-3492, -812, by norm_num, by norm_num⟩
    · unfold G33.Costs; exact ⟨-225, -423, by norm_num, by norm_num⟩)

def g3_3 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 563468302961936⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 2595568738776138860936⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 120985367535822317944806848523⟩,
  ⟨97, 75, 9, 27859888209735410785096304649⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 507080199585290615445975003562138⟩,
  ⟨157, 28, 8, 13592991575306041339354076717518345069799809282⟩,
  ⟨157, 129, 8, 46757184767295398557402697608646787370013700284⟩,
  ⟨181, 19, 8, 1943815449202443791439829315764316838833342713766809136⟩,
  ⟨181, 162, 8, 1015763598323292723856672349682899186243488488468460302⟩,
  ⟨193, 81, 8, 2835572833062584309435180868051715023206695026813871403146⟩,
  ⟨193, 112, 8, 2499047138420535103958519616552729109809136961446730796280⟩,
  ⟨229, 107, 7, 479186358618494073149132428986434720426463541427272141620623824127864⟩,
  ⟨229, 122, 7, 129749697030043873392006418505513825911323235099478220105931440541706⟩,
  ⟨241, 64, 7, 2705634502052408607801876946883640724476814038365324769709232209923960898⟩]

def l3_3 : List (Nat × Nat) := []

theorem a3_3 : (g3_3).all (G33.approved 3 3 11) = true := by decide +kernel

theorem s3_3_0 : G33.spanB (G33.checked g3_3 l3_3) 0 128 = true := by decide +kernel

theorem s3_3_128 : G33.spanB (G33.checked g3_3 l3_3) 128 128 = true := by decide +kernel

theorem s3_3_256 : G33.spanB (G33.checked g3_3 l3_3) 256 128 = true := by decide +kernel

theorem s3_3_384 : G33.spanB (G33.checked g3_3 l3_3) 384 128 = true := by decide +kernel

theorem s3_3_512 : G33.spanB (G33.checked g3_3 l3_3) 512 128 = true := by decide +kernel

theorem s3_3_640 : G33.spanB (G33.checked g3_3 l3_3) 640 128 = true := by decide +kernel

theorem s3_3_768 : G33.spanB (G33.checked g3_3 l3_3) 768 128 = true := by decide +kernel

theorem s3_3_896 : G33.spanB (G33.checked g3_3 l3_3) 896 128 = true := by decide +kernel

theorem s3_3_1024 : G33.spanB (G33.checked g3_3 l3_3) 1024 128 = true := by decide +kernel

theorem s3_3_1152 : G33.spanB (G33.checked g3_3 l3_3) 1152 128 = true := by decide +kernel

theorem s3_3_1280 : G33.spanB (G33.checked g3_3 l3_3) 1280 128 = true := by decide +kernel

theorem s3_3_1408 : G33.spanB (G33.checked g3_3 l3_3) 1408 128 = true := by decide +kernel

theorem s3_3_1536 : G33.spanB (G33.checked g3_3 l3_3) 1536 128 = true := by decide +kernel

theorem e3_3 : ∀ j, j < 1664 → G33.checked g3_3 l3_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s3_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s3_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s3_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s3_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s3_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s3_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s3_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s3_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s3_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s3_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s3_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s3_3_1408 (by omega) (by omega)
  exact G33.readSpan s3_3_1536 (by omega) (by omega)

theorem shut3_3 : G33.Shut 11 (3, 3) :=
  G33.finish (G33.packCert g3_3 a3_3 e3_3) (by
    intro t ht
    simp [l3_3] at ht)

def g4_0 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 6648789004⟩,
  ⟨37, 31, 10, 6648789004⟩,
  ⟨61, 11, 9, 775161744931950820⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 4780626548345253554920⟩,
  ⟨73, 46, 9, 4780626548345253554920⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 16540569887190709953213047124⟩,
  ⟨109, 33, 8, 204211217647823240795691923567627⟩,
  ⟨109, 76, 8, 204211217647823240795691923567627⟩,
  ⟨157, 28, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨157, 129, 8, 715585660375764471200303730591360885969651361⟩,
  ⟨181, 19, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨181, 162, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨193, 81, 8, 10258011838641101270876565592996926824643557295053442002978⟩,
  ⟨193, 112, 8, 10258011838641101270876565592996926824643557295053442002978⟩,
  ⟨229, 107, 7, 35807026099279107653658742723273617929945888987068604011846985319987⟩,
  ⟨229, 122, 7, 35807026099279107653658742723273617929945888987068604011846985319987⟩]

def l4_0 : List (Nat × Nat) := []

theorem a4_0 : (g4_0).all (G33.approved 4 0 11) = true := by decide +kernel

theorem s4_0_0 : G33.spanB (G33.checked g4_0 l4_0) 0 128 = true := by decide +kernel

theorem s4_0_128 : G33.spanB (G33.checked g4_0 l4_0) 128 128 = true := by decide +kernel

theorem s4_0_256 : G33.spanB (G33.checked g4_0 l4_0) 256 128 = true := by decide +kernel

theorem s4_0_384 : G33.spanB (G33.checked g4_0 l4_0) 384 128 = true := by decide +kernel

theorem s4_0_512 : G33.spanB (G33.checked g4_0 l4_0) 512 128 = true := by decide +kernel

theorem s4_0_640 : G33.spanB (G33.checked g4_0 l4_0) 640 128 = true := by decide +kernel

theorem s4_0_768 : G33.spanB (G33.checked g4_0 l4_0) 768 128 = true := by decide +kernel

theorem s4_0_896 : G33.spanB (G33.checked g4_0 l4_0) 896 128 = true := by decide +kernel

theorem s4_0_1024 : G33.spanB (G33.checked g4_0 l4_0) 1024 128 = true := by decide +kernel

theorem s4_0_1152 : G33.spanB (G33.checked g4_0 l4_0) 1152 128 = true := by decide +kernel

theorem s4_0_1280 : G33.spanB (G33.checked g4_0 l4_0) 1280 128 = true := by decide +kernel

theorem s4_0_1408 : G33.spanB (G33.checked g4_0 l4_0) 1408 128 = true := by decide +kernel

theorem s4_0_1536 : G33.spanB (G33.checked g4_0 l4_0) 1536 128 = true := by decide +kernel

theorem e4_0 : ∀ j, j < 1664 → G33.checked g4_0 l4_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s4_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s4_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s4_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s4_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s4_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s4_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s4_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s4_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s4_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s4_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s4_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s4_0_1408 (by omega) (by omega)
  exact G33.readSpan s4_0_1536 (by omega) (by omega)

theorem shut4_0 : G33.Shut 11 (4, 0) :=
  G33.finish (G33.packCert g4_0 a4_0 e4_0) (by
    intro t ht
    simp [l4_0] at ht)

def g4_1 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 99053997589⟩,
  ⟨37, 31, 10, 17822688022⟩,
  ⟨61, 11, 9, 480923568349519750⟩,
  ⟨61, 50, 9, 604617091728933952⟩,
  ⟨73, 27, 9, 1921965336199653982274⟩,
  ⟨73, 46, 9, 8339802586311690293848⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 7740642303652554564063759637⟩,
  ⟨109, 33, 8, 81867544214124593263320411220676⟩,
  ⟨109, 76, 8, 276413441998823216785268488537662⟩,
  ⟨157, 28, 8, 18844130049329796208924371711686891894447933675⟩,
  ⟨157, 129, 8, 105508707492464279575094680499621129011051749446⟩,
  ⟨181, 19, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨181, 162, 8, 677631818506780910068673105407840271305851514321484314⟩,
  ⟨193, 81, 8, 151393844935268358995283470807033075396559343646140533040⟩,
  ⟨193, 112, 8, 7987591059514284575424437908179196090123173530081025468752⟩,
  ⟨229, 107, 7, 28381906963683236323168223688131311647715011965832448204486658497296⟩,
  ⟨229, 122, 7, 168927634908834341071323425342505266262094254577017918235436613635078⟩]

def l4_1 : List (Nat × Nat) := []

theorem a4_1 : (g4_1).all (G33.approved 4 1 11) = true := by decide +kernel

theorem s4_1_0 : G33.spanB (G33.checked g4_1 l4_1) 0 128 = true := by decide +kernel

theorem s4_1_128 : G33.spanB (G33.checked g4_1 l4_1) 128 128 = true := by decide +kernel

theorem s4_1_256 : G33.spanB (G33.checked g4_1 l4_1) 256 128 = true := by decide +kernel

theorem s4_1_384 : G33.spanB (G33.checked g4_1 l4_1) 384 128 = true := by decide +kernel

theorem s4_1_512 : G33.spanB (G33.checked g4_1 l4_1) 512 128 = true := by decide +kernel

theorem s4_1_640 : G33.spanB (G33.checked g4_1 l4_1) 640 128 = true := by decide +kernel

theorem s4_1_768 : G33.spanB (G33.checked g4_1 l4_1) 768 128 = true := by decide +kernel

theorem s4_1_896 : G33.spanB (G33.checked g4_1 l4_1) 896 128 = true := by decide +kernel

theorem s4_1_1024 : G33.spanB (G33.checked g4_1 l4_1) 1024 128 = true := by decide +kernel

theorem s4_1_1152 : G33.spanB (G33.checked g4_1 l4_1) 1152 128 = true := by decide +kernel

theorem s4_1_1280 : G33.spanB (G33.checked g4_1 l4_1) 1280 128 = true := by decide +kernel

theorem s4_1_1408 : G33.spanB (G33.checked g4_1 l4_1) 1408 128 = true := by decide +kernel

theorem s4_1_1536 : G33.spanB (G33.checked g4_1 l4_1) 1536 128 = true := by decide +kernel

theorem e4_1 : ∀ j, j < 1664 → G33.checked g4_1 l4_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s4_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s4_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s4_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s4_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s4_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s4_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s4_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s4_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s4_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s4_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s4_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s4_1_1408 (by omega) (by omega)
  exact G33.readSpan s4_1_1536 (by omega) (by omega)

theorem shut4_1 : G33.Shut 11 (4, 1) :=
  G33.finish (G33.packCert g4_1 a4_1 e4_1) (by
    intro t ht
    simp [l4_1] at ht)

end QEG
