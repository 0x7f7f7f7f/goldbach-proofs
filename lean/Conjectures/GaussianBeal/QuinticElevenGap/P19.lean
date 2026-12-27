import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 19+2i, 19+3i, 19+4i, 19+5i, 19+6i, 19+7i, 19+8i, 19+9i, 19+10i, 19+11i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g19_2 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 193080340280382629⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 6041388139249378920331⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 19885357562818159289841123689⟩,
  ⟨97, 75, 9, 22418490548846215025273080376⟩,
  ⟨109, 33, 8, 185881820950257193734588691678728⟩,
  ⟨109, 76, 8, 1592051782192587488153697042544⟩,
  ⟨157, 28, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨157, 129, 8, 23577898658192290303371751937575595535014934064⟩,
  ⟨181, 19, 8, 384456957443903258405822388134468997973234874999180854⟩,
  ⟨181, 162, 8, 901034879407239590086979665993215722649419920197681249⟩,
  ⟨193, 81, 8, 886069970556479719227245109326580424816140559423462554688⟩,
  ⟨193, 112, 8, 4156896676767008071043589015755370354732020229126230377⟩,
  ⟨229, 107, 7, 35807026099279107653658742723273617929945888987068604011846985319987⟩,
  ⟨229, 122, 7, 31284744271897134952788693012340739601571025189942641288443600355403⟩,
  ⟨241, 64, 7, 31785780874491164321133017665721095184068601302177980629513780525599814⟩,
  ⟨241, 177, 7, 2335314608804065881309927699356141855839675044160683948697195403123134592⟩]

def l19_2 : List (Nat × Nat) := []

theorem a19_2 : (g19_2).all (G33.approved 19 2 11) = true := by decide +kernel

theorem s19_2_0 : G33.spanB (G33.checked g19_2 l19_2) 0 128 = true := by decide +kernel

theorem s19_2_128 : G33.spanB (G33.checked g19_2 l19_2) 128 128 = true := by decide +kernel

theorem s19_2_256 : G33.spanB (G33.checked g19_2 l19_2) 256 128 = true := by decide +kernel

theorem s19_2_384 : G33.spanB (G33.checked g19_2 l19_2) 384 128 = true := by decide +kernel

theorem s19_2_512 : G33.spanB (G33.checked g19_2 l19_2) 512 128 = true := by decide +kernel

theorem s19_2_640 : G33.spanB (G33.checked g19_2 l19_2) 640 128 = true := by decide +kernel

theorem s19_2_768 : G33.spanB (G33.checked g19_2 l19_2) 768 128 = true := by decide +kernel

theorem s19_2_896 : G33.spanB (G33.checked g19_2 l19_2) 896 128 = true := by decide +kernel

theorem s19_2_1024 : G33.spanB (G33.checked g19_2 l19_2) 1024 128 = true := by decide +kernel

theorem s19_2_1152 : G33.spanB (G33.checked g19_2 l19_2) 1152 128 = true := by decide +kernel

theorem s19_2_1280 : G33.spanB (G33.checked g19_2 l19_2) 1280 128 = true := by decide +kernel

theorem s19_2_1408 : G33.spanB (G33.checked g19_2 l19_2) 1408 128 = true := by decide +kernel

theorem s19_2_1536 : G33.spanB (G33.checked g19_2 l19_2) 1536 128 = true := by decide +kernel

theorem e19_2 : ∀ j, j < 1664 → G33.checked g19_2 l19_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_2_1408 (by omega) (by omega)
  exact G33.readSpan s19_2_1536 (by omega) (by omega)

theorem shut19_2 : G33.Shut 11 (19, 2) :=
  G33.finish (G33.packCert g19_2 a19_2 e19_2) (by
    intro t ht
    simp [l19_2] at ht)

def g19_3 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 1788329137264658925⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 1256724517122068481097⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 1551065606736047658585067855⟩,
  ⟨97, 75, 9, 45187490644878707223118759939⟩,
  ⟨109, 33, 8, 1473192199461777888997328066188⟩,
  ⟨109, 76, 8, 630657412181985197278546755240300⟩,
  ⟨157, 28, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨157, 129, 8, 91369028157276952060221222706845946505831828481⟩,
  ⟨181, 19, 8, 791703236163664543256656357486876113395961156621305860⟩,
  ⟨181, 162, 8, 1181968988600877976559224135538290773363286860607593012⟩,
  ⟨193, 81, 8, 12166413537113645790306663030150432681721630748055660208725⟩,
  ⟨193, 112, 8, 4364810775177051316890511348363686187590220237425250142364⟩,
  ⟨229, 107, 7, 28381906963683236323168223688131311647715011965832448204486658497296⟩,
  ⟨229, 122, 7, 125163967230514343237895171543536456602978624719344083644952358297660⟩]

def l19_3 : List (Nat × Nat) := []

theorem a19_3 : (g19_3).all (G33.approved 19 3 11) = true := by decide +kernel

theorem s19_3_0 : G33.spanB (G33.checked g19_3 l19_3) 0 128 = true := by decide +kernel

theorem s19_3_128 : G33.spanB (G33.checked g19_3 l19_3) 128 128 = true := by decide +kernel

theorem s19_3_256 : G33.spanB (G33.checked g19_3 l19_3) 256 128 = true := by decide +kernel

theorem s19_3_384 : G33.spanB (G33.checked g19_3 l19_3) 384 128 = true := by decide +kernel

theorem s19_3_512 : G33.spanB (G33.checked g19_3 l19_3) 512 128 = true := by decide +kernel

theorem s19_3_640 : G33.spanB (G33.checked g19_3 l19_3) 640 128 = true := by decide +kernel

theorem s19_3_768 : G33.spanB (G33.checked g19_3 l19_3) 768 128 = true := by decide +kernel

theorem s19_3_896 : G33.spanB (G33.checked g19_3 l19_3) 896 128 = true := by decide +kernel

theorem s19_3_1024 : G33.spanB (G33.checked g19_3 l19_3) 1024 128 = true := by decide +kernel

theorem s19_3_1152 : G33.spanB (G33.checked g19_3 l19_3) 1152 128 = true := by decide +kernel

theorem s19_3_1280 : G33.spanB (G33.checked g19_3 l19_3) 1280 128 = true := by decide +kernel

theorem s19_3_1408 : G33.spanB (G33.checked g19_3 l19_3) 1408 128 = true := by decide +kernel

theorem s19_3_1536 : G33.spanB (G33.checked g19_3 l19_3) 1536 128 = true := by decide +kernel

theorem e19_3 : ∀ j, j < 1664 → G33.checked g19_3 l19_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_3_1408 (by omega) (by omega)
  exact G33.readSpan s19_3_1536 (by omega) (by omega)

theorem shut19_3 : G33.Shut 11 (19, 3) :=
  G33.finish (G33.packCert g19_3 a19_3 e19_3) (by
    intro t ht
    simp [l19_3] at ht)

def g19_4 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 324260702448782214⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 2827013329070809191136⟩,
  ⟨73, 46, 9, 485785401994503840768⟩,
  ⟨97, 22, 9, 333780288764204729065763844⟩,
  ⟨97, 75, 9, 99170617689733078878650162567⟩,
  ⟨109, 33, 8, 83707049769393075452886712715816⟩,
  ⟨109, 76, 8, 406561044132988341075257007825429⟩,
  ⟨157, 28, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨157, 129, 8, 7151518743067414080748117942457207133752035137⟩,
  ⟨181, 19, 8, 964147163972607382523551841860551337029334153500308649⟩,
  ⟨181, 162, 8, 2596627427917926126191489938616430316064709771383697416⟩,
  ⟨193, 81, 8, 874013916070497299686127097317494339694391712641632747543⟩,
  ⟨193, 112, 8, 6417334404670056486789171743722706641352014380723989249⟩,
  ⟨229, 107, 7, 55548795411446567733151430744434159663800756791745150153176893497353⟩,
  ⟨229, 122, 7, 433123859579500488221513634282950758533822737580860426168661327242560⟩,
  ⟨241, 64, 7, 127771198094872770726981390616898331976939267190955690791164592934416384⟩,
  ⟨241, 177, 7, 1105042093950921252415148150899282516455405542624062572918046467943887426⟩]

def l19_4 : List (Nat × Nat) := []

theorem a19_4 : (g19_4).all (G33.approved 19 4 11) = true := by decide +kernel

theorem s19_4_0 : G33.spanB (G33.checked g19_4 l19_4) 0 128 = true := by decide +kernel

theorem s19_4_128 : G33.spanB (G33.checked g19_4 l19_4) 128 128 = true := by decide +kernel

theorem s19_4_256 : G33.spanB (G33.checked g19_4 l19_4) 256 128 = true := by decide +kernel

theorem s19_4_384 : G33.spanB (G33.checked g19_4 l19_4) 384 128 = true := by decide +kernel

theorem s19_4_512 : G33.spanB (G33.checked g19_4 l19_4) 512 128 = true := by decide +kernel

theorem s19_4_640 : G33.spanB (G33.checked g19_4 l19_4) 640 128 = true := by decide +kernel

theorem s19_4_768 : G33.spanB (G33.checked g19_4 l19_4) 768 128 = true := by decide +kernel

theorem s19_4_896 : G33.spanB (G33.checked g19_4 l19_4) 896 128 = true := by decide +kernel

theorem s19_4_1024 : G33.spanB (G33.checked g19_4 l19_4) 1024 128 = true := by decide +kernel

theorem s19_4_1152 : G33.spanB (G33.checked g19_4 l19_4) 1152 128 = true := by decide +kernel

theorem s19_4_1280 : G33.spanB (G33.checked g19_4 l19_4) 1280 128 = true := by decide +kernel

theorem s19_4_1408 : G33.spanB (G33.checked g19_4 l19_4) 1408 128 = true := by decide +kernel

theorem s19_4_1536 : G33.spanB (G33.checked g19_4 l19_4) 1536 128 = true := by decide +kernel

theorem e19_4 : ∀ j, j < 1664 → G33.checked g19_4 l19_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_4_1408 (by omega) (by omega)
  exact G33.readSpan s19_4_1536 (by omega) (by omega)

theorem shut19_4 : G33.Shut 11 (19, 4) :=
  G33.finish (G33.packCert g19_4 a19_4 e19_4) (by
    intro t ht
    simp [l19_4] at ht)

def g19_5 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 5405527654548002844419⟩,
  ⟨73, 46, 9, 2728316738730371187913⟩,
  ⟨97, 22, 9, 56964747322276977756544207374⟩,
  ⟨97, 75, 9, 22903857121004596615316605584⟩,
  ⟨109, 33, 8, 41298085917313206044390311734685⟩,
  ⟨109, 76, 8, 179145523669573597535401557533704⟩,
  ⟨157, 28, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨157, 129, 8, 1438421915385816786854579323326114206690306116⟩,
  ⟨181, 19, 8, 1565468859365490920407620876496074161536594313602553989⟩,
  ⟨181, 162, 8, 767752950287523663504341754798947719317612423532513412⟩,
  ⟨193, 81, 8, 3237021565730437736294411654008868824397020590106368291210⟩,
  ⟨193, 112, 8, 7928380016931740865137656718749585307208898980914647821067⟩,
  ⟨229, 107, 7, 328170926365449331647577228589553186837722364283800674182055311363072⟩]

def l19_5 : List (Nat × Nat) := []

theorem a19_5 : (g19_5).all (G33.approved 19 5 11) = true := by decide +kernel

theorem s19_5_0 : G33.spanB (G33.checked g19_5 l19_5) 0 128 = true := by decide +kernel

theorem s19_5_128 : G33.spanB (G33.checked g19_5 l19_5) 128 128 = true := by decide +kernel

theorem s19_5_256 : G33.spanB (G33.checked g19_5 l19_5) 256 128 = true := by decide +kernel

theorem s19_5_384 : G33.spanB (G33.checked g19_5 l19_5) 384 128 = true := by decide +kernel

theorem s19_5_512 : G33.spanB (G33.checked g19_5 l19_5) 512 128 = true := by decide +kernel

theorem s19_5_640 : G33.spanB (G33.checked g19_5 l19_5) 640 128 = true := by decide +kernel

theorem s19_5_768 : G33.spanB (G33.checked g19_5 l19_5) 768 128 = true := by decide +kernel

theorem s19_5_896 : G33.spanB (G33.checked g19_5 l19_5) 896 128 = true := by decide +kernel

theorem s19_5_1024 : G33.spanB (G33.checked g19_5 l19_5) 1024 128 = true := by decide +kernel

theorem s19_5_1152 : G33.spanB (G33.checked g19_5 l19_5) 1152 128 = true := by decide +kernel

theorem s19_5_1280 : G33.spanB (G33.checked g19_5 l19_5) 1280 128 = true := by decide +kernel

theorem s19_5_1408 : G33.spanB (G33.checked g19_5 l19_5) 1408 128 = true := by decide +kernel

theorem s19_5_1536 : G33.spanB (G33.checked g19_5 l19_5) 1536 128 = true := by decide +kernel

theorem e19_5 : ∀ j, j < 1664 → G33.checked g19_5 l19_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_5_1408 (by omega) (by omega)
  exact G33.readSpan s19_5_1536 (by omega) (by omega)

theorem shut19_5 : G33.Shut 11 (19, 5) :=
  G33.finish (G33.packCert g19_5 a19_5 e19_5) (by
    intro t ht
    simp [l19_5] at ht)

def g19_6 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 75278037629529392⟩,
  ⟨73, 27, 9, 6826606703815942367232⟩,
  ⟨73, 46, 9, 4209976859513008951333⟩,
  ⟨97, 22, 9, 95143076018432509207541579824⟩,
  ⟨97, 75, 9, 28359098631189663360118506112⟩,
  ⟨109, 33, 8, 325431805614663872524353641168967⟩,
  ⟨109, 76, 8, 170845938579744570213554092513964⟩,
  ⟨157, 28, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨157, 129, 8, 21199671787134511890660792121362349910261309507⟩,
  ⟨181, 19, 8, 60808129254669842343521512656496508911682882443510627⟩,
  ⟨181, 162, 8, 506970078174406243482909144799931333489398697341207061⟩,
  ⟨193, 81, 8, 7813238521456217994402900524608272584040907996893599505633⟩,
  ⟨193, 112, 8, 82613944866327670186869862724916278133351046618231801857⟩,
  ⟨229, 107, 7, 270339551695438631328287649694550652222957335426754522353341475979267⟩,
  ⟨229, 122, 7, 652561142664258942525936397870573070269125505822641369826371712368851⟩,
  ⟨241, 64, 7, 891943094544448500247480753352237561349881027681020028247847543886581763⟩]

def l19_6 : List (Nat × Nat) := []

theorem a19_6 : (g19_6).all (G33.approved 19 6 11) = true := by decide +kernel

theorem s19_6_0 : G33.spanB (G33.checked g19_6 l19_6) 0 128 = true := by decide +kernel

theorem s19_6_128 : G33.spanB (G33.checked g19_6 l19_6) 128 128 = true := by decide +kernel

theorem s19_6_256 : G33.spanB (G33.checked g19_6 l19_6) 256 128 = true := by decide +kernel

theorem s19_6_384 : G33.spanB (G33.checked g19_6 l19_6) 384 128 = true := by decide +kernel

theorem s19_6_512 : G33.spanB (G33.checked g19_6 l19_6) 512 128 = true := by decide +kernel

theorem s19_6_640 : G33.spanB (G33.checked g19_6 l19_6) 640 128 = true := by decide +kernel

theorem s19_6_768 : G33.spanB (G33.checked g19_6 l19_6) 768 128 = true := by decide +kernel

theorem s19_6_896 : G33.spanB (G33.checked g19_6 l19_6) 896 128 = true := by decide +kernel

theorem s19_6_1024 : G33.spanB (G33.checked g19_6 l19_6) 1024 128 = true := by decide +kernel

theorem s19_6_1152 : G33.spanB (G33.checked g19_6 l19_6) 1152 128 = true := by decide +kernel

theorem s19_6_1280 : G33.spanB (G33.checked g19_6 l19_6) 1280 128 = true := by decide +kernel

theorem s19_6_1408 : G33.spanB (G33.checked g19_6 l19_6) 1408 128 = true := by decide +kernel

theorem s19_6_1536 : G33.spanB (G33.checked g19_6 l19_6) 1536 128 = true := by decide +kernel

theorem e19_6 : ∀ j, j < 1664 → G33.checked g19_6 l19_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_6_1408 (by omega) (by omega)
  exact G33.readSpan s19_6_1536 (by omega) (by omega)

theorem shut19_6 : G33.Shut 11 (19, 6) :=
  G33.finish (G33.packCert g19_6 a19_6 e19_6) (by
    intro t ht
    simp [l19_6] at ht)

def g19_7 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 1296701423000696435908⟩,
  ⟨73, 46, 9, 1192342709014253619257⟩,
  ⟨97, 22, 9, 20631850488791403607442564644⟩,
  ⟨97, 75, 9, 61987166462953948351398789252⟩,
  ⟨109, 33, 8, 474933490997117932069542332539581⟩,
  ⟨109, 76, 8, 297267572869758349733689570311794⟩,
  ⟨157, 28, 8, 21766796057116226870033928946267383021224100441⟩,
  ⟨157, 129, 8, 60571786287861061140077015304447702812923560256⟩,
  ⟨181, 19, 8, 2682449610048085728150312426207310911075775347956416661⟩,
  ⟨181, 162, 8, 792656869650801159014918406788535405735651126255093379⟩,
  ⟨193, 81, 8, 4867304916300217775996877432342718656806087771386265630404⟩,
  ⟨193, 112, 8, 5596682520812991667160552999605373997148301559447587455284⟩,
  ⟨229, 107, 7, 35437843692042776627825716739213816131086001157692480889400163993394⟩,
  ⟨229, 122, 7, 80900429787474056268128495229475382072407414678405987560150311300745⟩,
  ⟨241, 64, 7, 3029166319540032919054777527054470963442379989641155432435591265600407760⟩,
  ⟨241, 177, 7, 2220485751661027224693777048328055031386322924119663162904321364026458982⟩,
  ⟨277, 60, 7, 107478002750096171542777657366183844931674215936846141853961214138441586634876264704⟩,
  ⟨277, 217, 7, 72142226704428639424821500993541031261377625871301803736823181148037283626720737040⟩]

def l19_7 : List (Nat × Nat) := []

theorem a19_7 : (g19_7).all (G33.approved 19 7 11) = true := by decide +kernel

theorem s19_7_0 : G33.spanB (G33.checked g19_7 l19_7) 0 128 = true := by decide +kernel

theorem s19_7_128 : G33.spanB (G33.checked g19_7 l19_7) 128 128 = true := by decide +kernel

theorem s19_7_256 : G33.spanB (G33.checked g19_7 l19_7) 256 128 = true := by decide +kernel

theorem s19_7_384 : G33.spanB (G33.checked g19_7 l19_7) 384 128 = true := by decide +kernel

theorem s19_7_512 : G33.spanB (G33.checked g19_7 l19_7) 512 128 = true := by decide +kernel

theorem s19_7_640 : G33.spanB (G33.checked g19_7 l19_7) 640 128 = true := by decide +kernel

theorem s19_7_768 : G33.spanB (G33.checked g19_7 l19_7) 768 128 = true := by decide +kernel

theorem s19_7_896 : G33.spanB (G33.checked g19_7 l19_7) 896 128 = true := by decide +kernel

theorem s19_7_1024 : G33.spanB (G33.checked g19_7 l19_7) 1024 128 = true := by decide +kernel

theorem s19_7_1152 : G33.spanB (G33.checked g19_7 l19_7) 1152 128 = true := by decide +kernel

theorem s19_7_1280 : G33.spanB (G33.checked g19_7 l19_7) 1280 128 = true := by decide +kernel

theorem s19_7_1408 : G33.spanB (G33.checked g19_7 l19_7) 1408 128 = true := by decide +kernel

theorem s19_7_1536 : G33.spanB (G33.checked g19_7 l19_7) 1536 128 = true := by decide +kernel

theorem e19_7 : ∀ j, j < 1664 → G33.checked g19_7 l19_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_7_1408 (by omega) (by omega)
  exact G33.readSpan s19_7_1536 (by omega) (by omega)

theorem shut19_7 : G33.Shut 11 (19, 7) :=
  G33.finish (G33.packCert g19_7 a19_7 e19_7) (by
    intro t ht
    simp [l19_7] at ht)

def g19_8 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 11309735114307971424⟩,
  ⟨73, 46, 9, 8047464833799917815169⟩,
  ⟨97, 22, 9, 75573892214834200191837556003⟩,
  ⟨97, 75, 9, 2482094992818802343865876802⟩,
  ⟨109, 33, 8, 609428635648191612111003468475776⟩,
  ⟨109, 76, 8, 238793683348706957236184988074759⟩,
  ⟨157, 28, 8, 14831407133415125868589184956769871822154898048⟩,
  ⟨157, 129, 8, 48761332088786966511012828653811639152250471302⟩,
  ⟨181, 19, 8, 1550501241044121270893324381071000015156426768841185346⟩,
  ⟨181, 162, 8, 1694272864339598908521883454053228298020294385798238529⟩,
  ⟨193, 81, 8, 3336046388590345915398137971758386185881250336862378734609⟩,
  ⟨193, 112, 8, 2209858760807146672541178691947083562315935896834978566145⟩,
  ⟨229, 107, 7, 326284650729678827510401267122899707648255402938693562718097642375808⟩]

def l19_8 : List (Nat × Nat) := []

theorem a19_8 : (g19_8).all (G33.approved 19 8 11) = true := by decide +kernel

theorem s19_8_0 : G33.spanB (G33.checked g19_8 l19_8) 0 128 = true := by decide +kernel

theorem s19_8_128 : G33.spanB (G33.checked g19_8 l19_8) 128 128 = true := by decide +kernel

theorem s19_8_256 : G33.spanB (G33.checked g19_8 l19_8) 256 128 = true := by decide +kernel

theorem s19_8_384 : G33.spanB (G33.checked g19_8 l19_8) 384 128 = true := by decide +kernel

theorem s19_8_512 : G33.spanB (G33.checked g19_8 l19_8) 512 128 = true := by decide +kernel

theorem s19_8_640 : G33.spanB (G33.checked g19_8 l19_8) 640 128 = true := by decide +kernel

theorem s19_8_768 : G33.spanB (G33.checked g19_8 l19_8) 768 128 = true := by decide +kernel

theorem s19_8_896 : G33.spanB (G33.checked g19_8 l19_8) 896 128 = true := by decide +kernel

theorem s19_8_1024 : G33.spanB (G33.checked g19_8 l19_8) 1024 128 = true := by decide +kernel

theorem s19_8_1152 : G33.spanB (G33.checked g19_8 l19_8) 1152 128 = true := by decide +kernel

theorem s19_8_1280 : G33.spanB (G33.checked g19_8 l19_8) 1280 128 = true := by decide +kernel

theorem s19_8_1408 : G33.spanB (G33.checked g19_8 l19_8) 1408 128 = true := by decide +kernel

theorem s19_8_1536 : G33.spanB (G33.checked g19_8 l19_8) 1536 128 = true := by decide +kernel

theorem e19_8 : ∀ j, j < 1664 → G33.checked g19_8 l19_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_8_1408 (by omega) (by omega)
  exact G33.readSpan s19_8_1536 (by omega) (by omega)

theorem shut19_8 : G33.Shut 11 (19, 8) :=
  G33.finish (G33.packCert g19_8 a19_8 e19_8) (by
    intro t ht
    simp [l19_8] at ht)

def g19_9 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 4387⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 1411248103568632422181⟩,
  ⟨73, 46, 9, 8414237359592412046628⟩,
  ⟨97, 22, 9, 31014698012442837261041685666⟩,
  ⟨97, 75, 9, 107866702104070013240786084138⟩,
  ⟨109, 33, 8, 16642257227175271927845246105698⟩,
  ⟨109, 76, 8, 334680199941382779427446386383384⟩,
  ⟨157, 28, 8, 12889899778167960375314899983007821988957798920⟩,
  ⟨157, 129, 8, 87129015453934372932865577479251519151399060228⟩,
  ⟨181, 19, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨181, 162, 8, 981855367294587464806774143557531510494671926783139855⟩,
  ⟨193, 81, 8, 9503005234841652925206396039005429293475045920480661450825⟩,
  ⟨193, 112, 8, 1374702530254548827674180347155331018587541706143649244864⟩]

def l19_9 : List (Nat × Nat) := []

theorem a19_9 : (g19_9).all (G33.approved 19 9 11) = true := by decide +kernel

theorem s19_9_0 : G33.spanB (G33.checked g19_9 l19_9) 0 128 = true := by decide +kernel

theorem s19_9_128 : G33.spanB (G33.checked g19_9 l19_9) 128 128 = true := by decide +kernel

theorem s19_9_256 : G33.spanB (G33.checked g19_9 l19_9) 256 128 = true := by decide +kernel

theorem s19_9_384 : G33.spanB (G33.checked g19_9 l19_9) 384 128 = true := by decide +kernel

theorem s19_9_512 : G33.spanB (G33.checked g19_9 l19_9) 512 128 = true := by decide +kernel

theorem s19_9_640 : G33.spanB (G33.checked g19_9 l19_9) 640 128 = true := by decide +kernel

theorem s19_9_768 : G33.spanB (G33.checked g19_9 l19_9) 768 128 = true := by decide +kernel

theorem s19_9_896 : G33.spanB (G33.checked g19_9 l19_9) 896 128 = true := by decide +kernel

theorem s19_9_1024 : G33.spanB (G33.checked g19_9 l19_9) 1024 128 = true := by decide +kernel

theorem s19_9_1152 : G33.spanB (G33.checked g19_9 l19_9) 1152 128 = true := by decide +kernel

theorem s19_9_1280 : G33.spanB (G33.checked g19_9 l19_9) 1280 128 = true := by decide +kernel

theorem s19_9_1408 : G33.spanB (G33.checked g19_9 l19_9) 1408 128 = true := by decide +kernel

theorem s19_9_1536 : G33.spanB (G33.checked g19_9 l19_9) 1536 128 = true := by decide +kernel

theorem e19_9 : ∀ j, j < 1664 → G33.checked g19_9 l19_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_9_1408 (by omega) (by omega)
  exact G33.readSpan s19_9_1536 (by omega) (by omega)

theorem shut19_9 : G33.Shut 11 (19, 9) :=
  G33.finish (G33.packCert g19_9 a19_9 e19_9) (by
    intro t ht
    simp [l19_9] at ht)

def g19_10 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 29356015634⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 1160259719500677144⟩,
  ⟨73, 27, 9, 2658639180022775181469⟩,
  ⟨73, 46, 9, 8875507814470579791106⟩,
  ⟨97, 22, 9, 124807103836035010787583079379⟩,
  ⟨97, 75, 9, 115219480978931831999397234234⟩,
  ⟨109, 33, 8, 381367450436453319373476274618552⟩,
  ⟨109, 76, 8, 111802857565338404018058686931137⟩,
  ⟨157, 28, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨157, 129, 8, 11426388526916884067964526383619942423681329508⟩,
  ⟨181, 19, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨181, 162, 8, 1582630938729250064586407286402909128971770998454027010⟩,
  ⟨193, 81, 8, 8804546169922016683987454925988457904446071700232991844400⟩,
  ⟨193, 112, 8, 6280645635734246272703049821441382404311180190876548881068⟩]

def l19_10 : List (Nat × Nat) := []

theorem a19_10 : (g19_10).all (G33.approved 19 10 11) = true := by decide +kernel

theorem s19_10_0 : G33.spanB (G33.checked g19_10 l19_10) 0 128 = true := by decide +kernel

theorem s19_10_128 : G33.spanB (G33.checked g19_10 l19_10) 128 128 = true := by decide +kernel

theorem s19_10_256 : G33.spanB (G33.checked g19_10 l19_10) 256 128 = true := by decide +kernel

theorem s19_10_384 : G33.spanB (G33.checked g19_10 l19_10) 384 128 = true := by decide +kernel

theorem s19_10_512 : G33.spanB (G33.checked g19_10 l19_10) 512 128 = true := by decide +kernel

theorem s19_10_640 : G33.spanB (G33.checked g19_10 l19_10) 640 128 = true := by decide +kernel

theorem s19_10_768 : G33.spanB (G33.checked g19_10 l19_10) 768 128 = true := by decide +kernel

theorem s19_10_896 : G33.spanB (G33.checked g19_10 l19_10) 896 128 = true := by decide +kernel

theorem s19_10_1024 : G33.spanB (G33.checked g19_10 l19_10) 1024 128 = true := by decide +kernel

theorem s19_10_1152 : G33.spanB (G33.checked g19_10 l19_10) 1152 128 = true := by decide +kernel

theorem s19_10_1280 : G33.spanB (G33.checked g19_10 l19_10) 1280 128 = true := by decide +kernel

theorem s19_10_1408 : G33.spanB (G33.checked g19_10 l19_10) 1408 128 = true := by decide +kernel

theorem s19_10_1536 : G33.spanB (G33.checked g19_10 l19_10) 1536 128 = true := by decide +kernel

theorem e19_10 : ∀ j, j < 1664 → G33.checked g19_10 l19_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_10_1408 (by omega) (by omega)
  exact G33.readSpan s19_10_1536 (by omega) (by omega)

theorem shut19_10 : G33.Shut 11 (19, 10) :=
  G33.finish (G33.packCert g19_10 a19_10 e19_10) (by
    intro t ht
    simp [l19_10] at ht)

def g19_11 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 18260110379⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 669374406688763217⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 7831382018530307214948⟩,
  ⟨97, 22, 9, 82703222778294630267965083657⟩,
  ⟨97, 75, 9, 2561500789462583126999014944⟩,
  ⟨109, 33, 8, 25569310481363634206547344628769⟩,
  ⟨109, 76, 8, 492571086474707018172565221574881⟩,
  ⟨157, 28, 8, 7144806690456148772326990073539263760498848264⟩,
  ⟨157, 129, 8, 127565984992402549878171801575978043229512370436⟩,
  ⟨181, 19, 8, 1700126005797885147025764994007280941141257028996170016⟩,
  ⟨181, 162, 8, 290343030041830032984423472806100675930592654721163272⟩,
  ⟨193, 81, 8, 1668696576852378742209238356601309890810645221358058161542⟩,
  ⟨193, 112, 8, 6444645209893645278234295038383054372316310397404535873600⟩,
  ⟨229, 107, 7, 690858660898264648160853244457279491938466585666376315906291115529472⟩,
  ⟨229, 122, 7, 113487804348719186337422395731404748037038247453612439564219672830081⟩]

def l19_11 : List (Nat × Nat) := []

theorem a19_11 : (g19_11).all (G33.approved 19 11 11) = true := by decide +kernel

theorem s19_11_0 : G33.spanB (G33.checked g19_11 l19_11) 0 128 = true := by decide +kernel

theorem s19_11_128 : G33.spanB (G33.checked g19_11 l19_11) 128 128 = true := by decide +kernel

theorem s19_11_256 : G33.spanB (G33.checked g19_11 l19_11) 256 128 = true := by decide +kernel

theorem s19_11_384 : G33.spanB (G33.checked g19_11 l19_11) 384 128 = true := by decide +kernel

theorem s19_11_512 : G33.spanB (G33.checked g19_11 l19_11) 512 128 = true := by decide +kernel

theorem s19_11_640 : G33.spanB (G33.checked g19_11 l19_11) 640 128 = true := by decide +kernel

theorem s19_11_768 : G33.spanB (G33.checked g19_11 l19_11) 768 128 = true := by decide +kernel

theorem s19_11_896 : G33.spanB (G33.checked g19_11 l19_11) 896 128 = true := by decide +kernel

theorem s19_11_1024 : G33.spanB (G33.checked g19_11 l19_11) 1024 128 = true := by decide +kernel

theorem s19_11_1152 : G33.spanB (G33.checked g19_11 l19_11) 1152 128 = true := by decide +kernel

theorem s19_11_1280 : G33.spanB (G33.checked g19_11 l19_11) 1280 128 = true := by decide +kernel

theorem s19_11_1408 : G33.spanB (G33.checked g19_11 l19_11) 1408 128 = true := by decide +kernel

theorem s19_11_1536 : G33.spanB (G33.checked g19_11 l19_11) 1536 128 = true := by decide +kernel

theorem e19_11 : ∀ j, j < 1664 → G33.checked g19_11 l19_11 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s19_11_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s19_11_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s19_11_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s19_11_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s19_11_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s19_11_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s19_11_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s19_11_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s19_11_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s19_11_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s19_11_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s19_11_1408 (by omega) (by omega)
  exact G33.readSpan s19_11_1536 (by omega) (by omega)

theorem shut19_11 : G33.Shut 11 (19, 11) :=
  G33.finish (G33.packCert g19_11 a19_11 e19_11) (by
    intro t ht
    simp [l19_11] at ht)

end QEG
