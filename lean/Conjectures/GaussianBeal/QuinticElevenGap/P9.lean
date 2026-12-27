import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 13+1i, 13+2i, 13+3i, 13+4i, 13+5i, 13+6i, 13+7i, 13+8i, 13+9i, 13+10i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g13_1 : List G33.Gate := [
  ⟨13, 5, 12, 2825⟩,
  ⟨13, 8, 12, 1077⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 13043770690⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 324260702448782214⟩,
  ⟨73, 27, 9, 526495861070182812448⟩,
  ⟨73, 46, 9, 2836197050213879858262⟩,
  ⟨97, 22, 9, 12392103946405933399121402696⟩,
  ⟨97, 75, 9, 87197789986168170004896559796⟩,
  ⟨109, 33, 8, 53917327995385081034756955817927⟩,
  ⟨109, 76, 8, 123608119730747906220096810254536⟩,
  ⟨157, 28, 8, 6035187755523084791321832058165895662304514521⟩,
  ⟨157, 129, 8, 23137050940460325282018507298678830075119675592⟩,
  ⟨181, 19, 8, 596807117014708474637159070276292373413537809942409816⟩,
  ⟨181, 162, 8, 604430800202401544610578411248333578307009499301112351⟩,
  ⟨193, 81, 8, 705905946316164083428787575371781402005755797163927945737⟩,
  ⟨193, 112, 8, 5153803457675287447737321137112176257509481340622493240729⟩,
  ⟨229, 107, 7, 221261125939727842371273514976392224477928079072184081697911960799707⟩]

def l13_1 : List (Nat × Nat) := []

theorem a13_1 : (g13_1).all (G33.approved 13 1 11) = true := by decide +kernel

theorem s13_1_0 : G33.spanB (G33.checked g13_1 l13_1) 0 128 = true := by decide +kernel

theorem s13_1_128 : G33.spanB (G33.checked g13_1 l13_1) 128 128 = true := by decide +kernel

theorem s13_1_256 : G33.spanB (G33.checked g13_1 l13_1) 256 128 = true := by decide +kernel

theorem s13_1_384 : G33.spanB (G33.checked g13_1 l13_1) 384 128 = true := by decide +kernel

theorem s13_1_512 : G33.spanB (G33.checked g13_1 l13_1) 512 128 = true := by decide +kernel

theorem s13_1_640 : G33.spanB (G33.checked g13_1 l13_1) 640 128 = true := by decide +kernel

theorem s13_1_768 : G33.spanB (G33.checked g13_1 l13_1) 768 128 = true := by decide +kernel

theorem s13_1_896 : G33.spanB (G33.checked g13_1 l13_1) 896 128 = true := by decide +kernel

theorem s13_1_1024 : G33.spanB (G33.checked g13_1 l13_1) 1024 128 = true := by decide +kernel

theorem s13_1_1152 : G33.spanB (G33.checked g13_1 l13_1) 1152 128 = true := by decide +kernel

theorem s13_1_1280 : G33.spanB (G33.checked g13_1 l13_1) 1280 128 = true := by decide +kernel

theorem s13_1_1408 : G33.spanB (G33.checked g13_1 l13_1) 1408 128 = true := by decide +kernel

theorem s13_1_1536 : G33.spanB (G33.checked g13_1 l13_1) 1536 128 = true := by decide +kernel

theorem e13_1 : ∀ j, j < 1664 → G33.checked g13_1 l13_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_1_1408 (by omega) (by omega)
  exact G33.readSpan s13_1_1536 (by omega) (by omega)

theorem shut13_1 : G33.Shut 11 (13, 1) :=
  G33.finish (G33.packCert g13_1 a13_1 e13_1) (by
    intro t ht
    simp [l13_1] at ht)

def g13_2 : List G33.Gate := [
  ⟨13, 5, 12, 5672⟩,
  ⟨13, 8, 12, 1306⟩,
  ⟨37, 6, 10, 46006609920⟩,
  ⟨37, 31, 10, 9848526983⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 1788329137264658925⟩,
  ⟨73, 27, 9, 5018602448409779529758⟩,
  ⟨73, 46, 9, 4769709749097488486942⟩,
  ⟨97, 22, 9, 79800046049467778137407386132⟩,
  ⟨97, 75, 9, 119229484815911279796104505620⟩,
  ⟨109, 33, 8, 81545745394770704942985676412180⟩,
  ⟨109, 76, 8, 418649968486022692532834208370786⟩,
  ⟨157, 28, 8, 418149559493080136083926237945378691818199680⟩,
  ⟨157, 129, 8, 12889899778167960375314899983007821988957798920⟩,
  ⟨181, 19, 8, 3183150622141695949739475565360435169587541700151297⟩,
  ⟨181, 162, 8, 2511322563139503457401283041431687444063460456475291757⟩,
  ⟨193, 81, 8, 5052331525824761502431710072222470276184719866200903129172⟩,
  ⟨193, 112, 8, 4660031997586570448239803460767579618078884057451796530448⟩,
  ⟨229, 107, 7, 192998560010227821823303526920818918951246585136809947778537043957001⟩,
  ⟨229, 122, 7, 34229273941417541010437875013068886331549743590904490770792097837652⟩]

def l13_2 : List (Nat × Nat) := []

theorem a13_2 : (g13_2).all (G33.approved 13 2 11) = true := by decide +kernel

theorem s13_2_0 : G33.spanB (G33.checked g13_2 l13_2) 0 128 = true := by decide +kernel

theorem s13_2_128 : G33.spanB (G33.checked g13_2 l13_2) 128 128 = true := by decide +kernel

theorem s13_2_256 : G33.spanB (G33.checked g13_2 l13_2) 256 128 = true := by decide +kernel

theorem s13_2_384 : G33.spanB (G33.checked g13_2 l13_2) 384 128 = true := by decide +kernel

theorem s13_2_512 : G33.spanB (G33.checked g13_2 l13_2) 512 128 = true := by decide +kernel

theorem s13_2_640 : G33.spanB (G33.checked g13_2 l13_2) 640 128 = true := by decide +kernel

theorem s13_2_768 : G33.spanB (G33.checked g13_2 l13_2) 768 128 = true := by decide +kernel

theorem s13_2_896 : G33.spanB (G33.checked g13_2 l13_2) 896 128 = true := by decide +kernel

theorem s13_2_1024 : G33.spanB (G33.checked g13_2 l13_2) 1024 128 = true := by decide +kernel

theorem s13_2_1152 : G33.spanB (G33.checked g13_2 l13_2) 1152 128 = true := by decide +kernel

theorem s13_2_1280 : G33.spanB (G33.checked g13_2 l13_2) 1280 128 = true := by decide +kernel

theorem s13_2_1408 : G33.spanB (G33.checked g13_2 l13_2) 1408 128 = true := by decide +kernel

theorem s13_2_1536 : G33.spanB (G33.checked g13_2 l13_2) 1536 128 = true := by decide +kernel

theorem e13_2 : ∀ j, j < 1664 → G33.checked g13_2 l13_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_2_1408 (by omega) (by omega)
  exact G33.readSpan s13_2_1536 (by omega) (by omega)

theorem shut13_2 : G33.Shut 11 (13, 2) :=
  G33.finish (G33.packCert g13_2 a13_2 e13_2) (by
    intro t ht
    simp [l13_2] at ht)

def g13_3 : List G33.Gate := [
  ⟨13, 5, 12, 6468⟩,
  ⟨13, 8, 12, 2214⟩,
  ⟨37, 6, 10, 64961474661⟩,
  ⟨37, 31, 10, 77319957208⟩,
  ⟨61, 11, 9, 1764877223814909272⟩,
  ⟨61, 50, 9, 193080340280382629⟩,
  ⟨73, 27, 9, 1560408641527979714227⟩,
  ⟨73, 46, 9, 2704211633350644011086⟩,
  ⟨97, 22, 9, 7740642303652554564063759637⟩,
  ⟨97, 75, 9, 105393097838348297599987620200⟩,
  ⟨109, 33, 8, 494393338786247387250052802699648⟩,
  ⟨109, 76, 8, 412522483768480279127951012797665⟩,
  ⟨157, 28, 8, 47546601979283158576221620361872195378455954166⟩,
  ⟨157, 129, 8, 14831407133415125868589184956769871822154898048⟩,
  ⟨181, 19, 8, 23945428371062118487277975908315623664705116288845958⟩,
  ⟨181, 162, 8, 1264381440180550711638915245860957497648655743233382992⟩,
  ⟨193, 81, 8, 1681734267813186770218520544460664325822488282206545907790⟩,
  ⟨193, 112, 8, 6338912787600592972544766439704584156109605215977970110988⟩,
  ⟨229, 107, 7, 27026134284436281312839819836705862092970322874016438547524907971880⟩,
  ⟨229, 122, 7, 347125382849879959449895556597169934922446982621097389404495682765648⟩]

def l13_3 : List (Nat × Nat) := []

theorem a13_3 : (g13_3).all (G33.approved 13 3 11) = true := by decide +kernel

theorem s13_3_0 : G33.spanB (G33.checked g13_3 l13_3) 0 128 = true := by decide +kernel

theorem s13_3_128 : G33.spanB (G33.checked g13_3 l13_3) 128 128 = true := by decide +kernel

theorem s13_3_256 : G33.spanB (G33.checked g13_3 l13_3) 256 128 = true := by decide +kernel

theorem s13_3_384 : G33.spanB (G33.checked g13_3 l13_3) 384 128 = true := by decide +kernel

theorem s13_3_512 : G33.spanB (G33.checked g13_3 l13_3) 512 128 = true := by decide +kernel

theorem s13_3_640 : G33.spanB (G33.checked g13_3 l13_3) 640 128 = true := by decide +kernel

theorem s13_3_768 : G33.spanB (G33.checked g13_3 l13_3) 768 128 = true := by decide +kernel

theorem s13_3_896 : G33.spanB (G33.checked g13_3 l13_3) 896 128 = true := by decide +kernel

theorem s13_3_1024 : G33.spanB (G33.checked g13_3 l13_3) 1024 128 = true := by decide +kernel

theorem s13_3_1152 : G33.spanB (G33.checked g13_3 l13_3) 1152 128 = true := by decide +kernel

theorem s13_3_1280 : G33.spanB (G33.checked g13_3 l13_3) 1280 128 = true := by decide +kernel

theorem s13_3_1408 : G33.spanB (G33.checked g13_3 l13_3) 1408 128 = true := by decide +kernel

theorem s13_3_1536 : G33.spanB (G33.checked g13_3 l13_3) 1536 128 = true := by decide +kernel

theorem e13_3 : ∀ j, j < 1664 → G33.checked g13_3 l13_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_3_1408 (by omega) (by omega)
  exact G33.readSpan s13_3_1536 (by omega) (by omega)

theorem shut13_3 : G33.Shut 11 (13, 3) :=
  G33.finish (G33.packCert g13_3 a13_3 e13_3) (by
    intro t ht
    simp [l13_3] at ht)

def g13_4 : List G33.Gate := [
  ⟨13, 5, 12, 2642⟩,
  ⟨13, 8, 12, 4756⟩,
  ⟨37, 6, 10, 71613566275⟩,
  ⟨37, 31, 10, 90415661193⟩,
  ⟨61, 11, 9, 703134456154546388⟩,
  ⟨61, 50, 9, 432490754021135874⟩,
  ⟨73, 27, 9, 643240874749110788352⟩,
  ⟨73, 46, 9, 120606546741086521527⟩,
  ⟨97, 22, 9, 16540569887190709953213047124⟩,
  ⟨97, 75, 9, 25099004005659299691764211713⟩,
  ⟨109, 33, 8, 566739651453469154718096764815360⟩,
  ⟨109, 76, 8, 348736702265949089667020365324992⟩,
  ⟨157, 28, 8, 124261890590452669514548366519491846494010485937⟩,
  ⟨157, 129, 8, 21766796057116226870033928946267383021224100441⟩,
  ⟨181, 19, 8, 1512036031007378957380625570760439415781803323029073176⟩,
  ⟨181, 162, 8, 4499086151711960991283161666622328419803562803200⟩,
  ⟨193, 81, 8, 7271692053549842062725951341514963035555916926533989339912⟩,
  ⟨193, 112, 8, 3141898553476556515127198247949534283623563914411191968104⟩]

def l13_4 : List (Nat × Nat) := []

theorem a13_4 : (g13_4).all (G33.approved 13 4 11) = true := by decide +kernel

theorem s13_4_0 : G33.spanB (G33.checked g13_4 l13_4) 0 128 = true := by decide +kernel

theorem s13_4_128 : G33.spanB (G33.checked g13_4 l13_4) 128 128 = true := by decide +kernel

theorem s13_4_256 : G33.spanB (G33.checked g13_4 l13_4) 256 128 = true := by decide +kernel

theorem s13_4_384 : G33.spanB (G33.checked g13_4 l13_4) 384 128 = true := by decide +kernel

theorem s13_4_512 : G33.spanB (G33.checked g13_4 l13_4) 512 128 = true := by decide +kernel

theorem s13_4_640 : G33.spanB (G33.checked g13_4 l13_4) 640 128 = true := by decide +kernel

theorem s13_4_768 : G33.spanB (G33.checked g13_4 l13_4) 768 128 = true := by decide +kernel

theorem s13_4_896 : G33.spanB (G33.checked g13_4 l13_4) 896 128 = true := by decide +kernel

theorem s13_4_1024 : G33.spanB (G33.checked g13_4 l13_4) 1024 128 = true := by decide +kernel

theorem s13_4_1152 : G33.spanB (G33.checked g13_4 l13_4) 1152 128 = true := by decide +kernel

theorem s13_4_1280 : G33.spanB (G33.checked g13_4 l13_4) 1280 128 = true := by decide +kernel

theorem s13_4_1408 : G33.spanB (G33.checked g13_4 l13_4) 1408 128 = true := by decide +kernel

theorem s13_4_1536 : G33.spanB (G33.checked g13_4 l13_4) 1536 128 = true := by decide +kernel

theorem e13_4 : ∀ j, j < 1664 → G33.checked g13_4 l13_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_4_1408 (by omega) (by omega)
  exact G33.readSpan s13_4_1536 (by omega) (by omega)

theorem shut13_4 : G33.Shut 11 (13, 4) :=
  G33.finish (G33.packCert g13_4 a13_4 e13_4) (by
    intro t ht
    simp [l13_4] at ht)

def g13_5 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 79⟩,
  ⟨37, 6, 10, 40863007037⟩,
  ⟨37, 31, 10, 123621212740⟩,
  ⟨61, 11, 9, 38299706551699844⟩,
  ⟨61, 50, 9, 373253923845827346⟩,
  ⟨73, 27, 9, 376007390538536519682⟩,
  ⟨73, 46, 9, 2071387388616267469833⟩,
  ⟨97, 22, 9, 124032571703676795661244776500⟩,
  ⟨97, 75, 9, 79886915695334382210901610755⟩,
  ⟨109, 33, 8, 367085213334742642329431117510800⟩,
  ⟨109, 76, 8, 20158884132999307469591362609249⟩,
  ⟨157, 28, 8, 7671697683772651953031208211191619991277011201⟩,
  ⟨157, 129, 8, 18592810757260305444886592994398907786356660040⟩,
  ⟨181, 19, 8, 769533410094924320745765851738650681084404411251163136⟩,
  ⟨181, 162, 8, 1006460603080448808958751861107683001144582321903575819⟩,
  ⟨193, 81, 8, 1134251090606268201717482735286153570940106722058940198470⟩,
  ⟨193, 112, 8, 6510299407303118122357612304660779763599682284988173392976⟩,
  ⟨229, 107, 7, 493337086307718424152160507653063146912770798086608952696339937190370⟩]

def l13_5 : List (Nat × Nat) := []

theorem a13_5 : (g13_5).all (G33.approved 13 5 11) = true := by decide +kernel

theorem s13_5_0 : G33.spanB (G33.checked g13_5 l13_5) 0 128 = true := by decide +kernel

theorem s13_5_128 : G33.spanB (G33.checked g13_5 l13_5) 128 128 = true := by decide +kernel

theorem s13_5_256 : G33.spanB (G33.checked g13_5 l13_5) 256 128 = true := by decide +kernel

theorem s13_5_384 : G33.spanB (G33.checked g13_5 l13_5) 384 128 = true := by decide +kernel

theorem s13_5_512 : G33.spanB (G33.checked g13_5 l13_5) 512 128 = true := by decide +kernel

theorem s13_5_640 : G33.spanB (G33.checked g13_5 l13_5) 640 128 = true := by decide +kernel

theorem s13_5_768 : G33.spanB (G33.checked g13_5 l13_5) 768 128 = true := by decide +kernel

theorem s13_5_896 : G33.spanB (G33.checked g13_5 l13_5) 896 128 = true := by decide +kernel

theorem s13_5_1024 : G33.spanB (G33.checked g13_5 l13_5) 1024 128 = true := by decide +kernel

theorem s13_5_1152 : G33.spanB (G33.checked g13_5 l13_5) 1152 128 = true := by decide +kernel

theorem s13_5_1280 : G33.spanB (G33.checked g13_5 l13_5) 1280 128 = true := by decide +kernel

theorem s13_5_1408 : G33.spanB (G33.checked g13_5 l13_5) 1408 128 = true := by decide +kernel

theorem s13_5_1536 : G33.spanB (G33.checked g13_5 l13_5) 1536 128 = true := by decide +kernel

theorem e13_5 : ∀ j, j < 1664 → G33.checked g13_5 l13_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_5_1408 (by omega) (by omega)
  exact G33.readSpan s13_5_1536 (by omega) (by omega)

theorem shut13_5 : G33.Shut 11 (13, 5) :=
  G33.finish (G33.packCert g13_5 a13_5 e13_5) (by
    intro t ht
    simp [l13_5] at ht)

def g13_6 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 86711124⟩,
  ⟨37, 31, 10, 19891106433⟩,
  ⟨61, 11, 9, 1662539082713792282⟩,
  ⟨61, 50, 9, 892847448017338947⟩,
  ⟨73, 27, 9, 3551635395061923993860⟩,
  ⟨73, 46, 9, 2658639180022775181469⟩,
  ⟨97, 22, 9, 90759506429972815969912382660⟩,
  ⟨97, 75, 9, 32211455536192159187886633⟩,
  ⟨109, 33, 8, 399766045253557673627454167059488⟩,
  ⟨109, 76, 8, 578049364083911042617880516756371⟩,
  ⟨157, 28, 8, 139912662195107962910052855300657285858180544402⟩,
  ⟨157, 129, 8, 168599651255192377810703250106842277824866993305⟩,
  ⟨181, 19, 8, 1015763598323292723856672349682899186243488488468460302⟩,
  ⟨181, 162, 8, 98132911268077969671666835421135156374143831973118466⟩,
  ⟨193, 81, 8, 140254877008495243538408836411763580913535589627177449984⟩,
  ⟨193, 112, 8, 221377582233239195958522558684862802766285733752278833681⟩,
  ⟨229, 107, 7, 1007491637152092479233686984895699265356038786862221683178321621029⟩]

def l13_6 : List (Nat × Nat) := []

theorem a13_6 : (g13_6).all (G33.approved 13 6 11) = true := by decide +kernel

theorem s13_6_0 : G33.spanB (G33.checked g13_6 l13_6) 0 128 = true := by decide +kernel

theorem s13_6_128 : G33.spanB (G33.checked g13_6 l13_6) 128 128 = true := by decide +kernel

theorem s13_6_256 : G33.spanB (G33.checked g13_6 l13_6) 256 128 = true := by decide +kernel

theorem s13_6_384 : G33.spanB (G33.checked g13_6 l13_6) 384 128 = true := by decide +kernel

theorem s13_6_512 : G33.spanB (G33.checked g13_6 l13_6) 512 128 = true := by decide +kernel

theorem s13_6_640 : G33.spanB (G33.checked g13_6 l13_6) 640 128 = true := by decide +kernel

theorem s13_6_768 : G33.spanB (G33.checked g13_6 l13_6) 768 128 = true := by decide +kernel

theorem s13_6_896 : G33.spanB (G33.checked g13_6 l13_6) 896 128 = true := by decide +kernel

theorem s13_6_1024 : G33.spanB (G33.checked g13_6 l13_6) 1024 128 = true := by decide +kernel

theorem s13_6_1152 : G33.spanB (G33.checked g13_6 l13_6) 1152 128 = true := by decide +kernel

theorem s13_6_1280 : G33.spanB (G33.checked g13_6 l13_6) 1280 128 = true := by decide +kernel

theorem s13_6_1408 : G33.spanB (G33.checked g13_6 l13_6) 1408 128 = true := by decide +kernel

theorem s13_6_1536 : G33.spanB (G33.checked g13_6 l13_6) 1536 128 = true := by decide +kernel

theorem e13_6 : ∀ j, j < 1664 → G33.checked g13_6 l13_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_6_1408 (by omega) (by omega)
  exact G33.readSpan s13_6_1536 (by omega) (by omega)

theorem shut13_6 : G33.Shut 11 (13, 6) :=
  G33.finish (G33.packCert g13_6 a13_6 e13_6) (by
    intro t ht
    simp [l13_6] at ht)

def g13_7 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 20804803056⟩,
  ⟨37, 31, 10, 6189514833⟩,
  ⟨61, 11, 9, 1935033886583836892⟩,
  ⟨61, 50, 9, 82190738863137793⟩,
  ⟨73, 27, 9, 153054368656534031105⟩,
  ⟨73, 46, 9, 1411248103568632422181⟩,
  ⟨97, 22, 9, 13661774442040416696836605057⟩,
  ⟨97, 75, 9, 27971407857486238550571828394⟩,
  ⟨109, 33, 8, 163452713362502187848955859767878⟩,
  ⟨109, 76, 8, 529894126590076699003748065411351⟩,
  ⟨157, 28, 8, 91411108505647680689564044722291894762435856014⟩,
  ⟨157, 129, 8, 48348716319575886385916301087668516671618385784⟩,
  ⟨181, 19, 8, 2503026347203611832617653667375370606087828681519344201⟩,
  ⟨181, 162, 8, 24988756246849090777736397533163361998864852236485126⟩,
  ⟨193, 81, 8, 3960312188184808484958376995345268527532291179759804664067⟩,
  ⟨193, 112, 8, 208708309276123155921713909514593961223915169765197718048⟩,
  ⟨229, 107, 7, 1059811841241491484434486011727204101441413020625012227786316206184⟩,
  ⟨229, 122, 7, 17850641100039850303531372246594655985677760673299440707435862475266⟩,
  ⟨241, 64, 7, 1700455768612999099558535380338627706863229751359101009535182885993085349⟩,
  ⟨241, 177, 7, 2710526211836920813683922851526653280214113990622909244586888333967229219⟩]

def l13_7 : List (Nat × Nat) := []

theorem a13_7 : (g13_7).all (G33.approved 13 7 11) = true := by decide +kernel

theorem s13_7_0 : G33.spanB (G33.checked g13_7 l13_7) 0 128 = true := by decide +kernel

theorem s13_7_128 : G33.spanB (G33.checked g13_7 l13_7) 128 128 = true := by decide +kernel

theorem s13_7_256 : G33.spanB (G33.checked g13_7 l13_7) 256 128 = true := by decide +kernel

theorem s13_7_384 : G33.spanB (G33.checked g13_7 l13_7) 384 128 = true := by decide +kernel

theorem s13_7_512 : G33.spanB (G33.checked g13_7 l13_7) 512 128 = true := by decide +kernel

theorem s13_7_640 : G33.spanB (G33.checked g13_7 l13_7) 640 128 = true := by decide +kernel

theorem s13_7_768 : G33.spanB (G33.checked g13_7 l13_7) 768 128 = true := by decide +kernel

theorem s13_7_896 : G33.spanB (G33.checked g13_7 l13_7) 896 128 = true := by decide +kernel

theorem s13_7_1024 : G33.spanB (G33.checked g13_7 l13_7) 1024 128 = true := by decide +kernel

theorem s13_7_1152 : G33.spanB (G33.checked g13_7 l13_7) 1152 128 = true := by decide +kernel

theorem s13_7_1280 : G33.spanB (G33.checked g13_7 l13_7) 1280 128 = true := by decide +kernel

theorem s13_7_1408 : G33.spanB (G33.checked g13_7 l13_7) 1408 128 = true := by decide +kernel

theorem s13_7_1536 : G33.spanB (G33.checked g13_7 l13_7) 1536 128 = true := by decide +kernel

theorem e13_7 : ∀ j, j < 1664 → G33.checked g13_7 l13_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_7_1408 (by omega) (by omega)
  exact G33.readSpan s13_7_1536 (by omega) (by omega)

theorem shut13_7 : G33.Shut 11 (13, 7) :=
  G33.finish (G33.packCert g13_7 a13_7 e13_7) (by
    intro t ht
    simp [l13_7] at ht)

def g13_8 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 96276644108⟩,
  ⟨37, 31, 10, 112495597832⟩,
  ⟨61, 11, 9, 921013671251281606⟩,
  ⟨61, 50, 9, 229108037791757344⟩,
  ⟨73, 27, 9, 7108071833674472001593⟩,
  ⟨73, 46, 9, 11309735114307971424⟩,
  ⟨97, 22, 9, 108479940831253760641556534928⟩,
  ⟨97, 75, 9, 50238520734370324090439862790⟩,
  ⟨109, 33, 8, 187874816465361356768785197302114⟩,
  ⟨109, 76, 8, 373959421163346260502149380177999⟩,
  ⟨157, 28, 8, 145592253497575138398861965976457089051588577380⟩,
  ⟨157, 129, 8, 171365647387128615516524860307622982867351198097⟩,
  ⟨181, 19, 8, 1188939004195210274922554640054197216632584362630727766⟩,
  ⟨181, 162, 8, 829983118426033496467124721666344907769751850217588705⟩,
  ⟨193, 81, 8, 567407912678942012096987674719314212002048256311026516666⟩,
  ⟨193, 112, 8, 6289510280054445992654495963646191129692885550983907683344⟩,
  ⟨229, 107, 7, 14336153608325984597537103450524413296481797427723987070121943529654⟩,
  ⟨229, 122, 7, 404512155439429411519766813441095181241479194618359761987218251467080⟩]

def l13_8 : List (Nat × Nat) := []

theorem a13_8 : (g13_8).all (G33.approved 13 8 11) = true := by decide +kernel

theorem s13_8_0 : G33.spanB (G33.checked g13_8 l13_8) 0 128 = true := by decide +kernel

theorem s13_8_128 : G33.spanB (G33.checked g13_8 l13_8) 128 128 = true := by decide +kernel

theorem s13_8_256 : G33.spanB (G33.checked g13_8 l13_8) 256 128 = true := by decide +kernel

theorem s13_8_384 : G33.spanB (G33.checked g13_8 l13_8) 384 128 = true := by decide +kernel

theorem s13_8_512 : G33.spanB (G33.checked g13_8 l13_8) 512 128 = true := by decide +kernel

theorem s13_8_640 : G33.spanB (G33.checked g13_8 l13_8) 640 128 = true := by decide +kernel

theorem s13_8_768 : G33.spanB (G33.checked g13_8 l13_8) 768 128 = true := by decide +kernel

theorem s13_8_896 : G33.spanB (G33.checked g13_8 l13_8) 896 128 = true := by decide +kernel

theorem s13_8_1024 : G33.spanB (G33.checked g13_8 l13_8) 1024 128 = true := by decide +kernel

theorem s13_8_1152 : G33.spanB (G33.checked g13_8 l13_8) 1152 128 = true := by decide +kernel

theorem s13_8_1280 : G33.spanB (G33.checked g13_8 l13_8) 1280 128 = true := by decide +kernel

theorem s13_8_1408 : G33.spanB (G33.checked g13_8 l13_8) 1408 128 = true := by decide +kernel

theorem s13_8_1536 : G33.spanB (G33.checked g13_8 l13_8) 1536 128 = true := by decide +kernel

theorem e13_8 : ∀ j, j < 1664 → G33.checked g13_8 l13_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_8_1408 (by omega) (by omega)
  exact G33.readSpan s13_8_1536 (by omega) (by omega)

theorem shut13_8 : G33.Shut 11 (13, 8) :=
  G33.finish (G33.packCert g13_8 a13_8 e13_8) (by
    intro t ht
    simp [l13_8] at ht)

def g13_9 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 71555327024⟩,
  ⟨37, 31, 10, 51666259040⟩,
  ⟨61, 11, 9, 38299293966401668⟩,
  ⟨61, 50, 9, 563468302961936⟩,
  ⟨73, 27, 9, 4836514934569817429824⟩,
  ⟨73, 46, 9, 1296701423000696435908⟩,
  ⟨97, 22, 9, 41554334370764415599890547904⟩,
  ⟨97, 75, 9, 56075434448839902036503301730⟩,
  ⟨109, 33, 8, 492571086474707018172565221574881⟩,
  ⟨109, 76, 8, 30518026716214544694303372058561⟩,
  ⟨157, 28, 8, 24101838073648755631836070427167038994877939271⟩,
  ⟨157, 129, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨181, 19, 8, 1775693846708009850335206940223356619543133887476261768⟩,
  ⟨181, 162, 8, 1538644023625034627948257590240039737542708164906225670⟩,
  ⟨193, 81, 8, 2480349367389681202485897854472609757436309102024687501456⟩,
  ⟨193, 112, 8, 804946750368579222070544099566061379721744791463375799298⟩,
  ⟨229, 107, 7, 273635954532355648089272093681459069884666147462217535174097334735985⟩]

def l13_9 : List (Nat × Nat) := []

theorem a13_9 : (g13_9).all (G33.approved 13 9 11) = true := by decide +kernel

theorem s13_9_0 : G33.spanB (G33.checked g13_9 l13_9) 0 128 = true := by decide +kernel

theorem s13_9_128 : G33.spanB (G33.checked g13_9 l13_9) 128 128 = true := by decide +kernel

theorem s13_9_256 : G33.spanB (G33.checked g13_9 l13_9) 256 128 = true := by decide +kernel

theorem s13_9_384 : G33.spanB (G33.checked g13_9 l13_9) 384 128 = true := by decide +kernel

theorem s13_9_512 : G33.spanB (G33.checked g13_9 l13_9) 512 128 = true := by decide +kernel

theorem s13_9_640 : G33.spanB (G33.checked g13_9 l13_9) 640 128 = true := by decide +kernel

theorem s13_9_768 : G33.spanB (G33.checked g13_9 l13_9) 768 128 = true := by decide +kernel

theorem s13_9_896 : G33.spanB (G33.checked g13_9 l13_9) 896 128 = true := by decide +kernel

theorem s13_9_1024 : G33.spanB (G33.checked g13_9 l13_9) 1024 128 = true := by decide +kernel

theorem s13_9_1152 : G33.spanB (G33.checked g13_9 l13_9) 1152 128 = true := by decide +kernel

theorem s13_9_1280 : G33.spanB (G33.checked g13_9 l13_9) 1280 128 = true := by decide +kernel

theorem s13_9_1408 : G33.spanB (G33.checked g13_9 l13_9) 1408 128 = true := by decide +kernel

theorem s13_9_1536 : G33.spanB (G33.checked g13_9 l13_9) 1536 128 = true := by decide +kernel

theorem e13_9 : ∀ j, j < 1664 → G33.checked g13_9 l13_9 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_9_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_9_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_9_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_9_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_9_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_9_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_9_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_9_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_9_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_9_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_9_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_9_1408 (by omega) (by omega)
  exact G33.readSpan s13_9_1536 (by omega) (by omega)

theorem shut13_9 : G33.Shut 11 (13, 9) :=
  G33.finish (G33.packCert g13_9 a13_9 e13_9) (by
    intro t ht
    simp [l13_9] at ht)

def g13_10 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 104258352273⟩,
  ⟨37, 31, 10, 43420090939⟩,
  ⟨61, 11, 9, 882714377284879939⟩,
  ⟨61, 50, 9, 156662828856512512⟩,
  ⟨73, 27, 9, 5522498513125297529319⟩,
  ⟨73, 46, 9, 6826606703815942367232⟩,
  ⟨97, 22, 9, 80653543111842362554224910376⟩,
  ⟨97, 75, 9, 50143388594986066453230805764⟩,
  ⟨109, 33, 8, 111802857565338404018058686931137⟩,
  ⟨109, 76, 8, 16610839447268358468131596624674⟩,
  ⟨157, 28, 8, 113657264293258176742296143962929966058993844240⟩,
  ⟨157, 129, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨181, 19, 8, 551326812763817752401778793027630919338410323520537873⟩,
  ⟨181, 162, 8, 1749781751203194839966020213955963375300006446606870536⟩,
  ⟨193, 81, 8, 3191467609915316690725336060831179122674188331918928257696⟩,
  ⟨193, 112, 8, 418996478049347796411907387220043108370208443974161728576⟩,
  ⟨229, 107, 7, 547842017242601622325865660540999152068922918111747105829007284144234⟩]

def l13_10 : List (Nat × Nat) := []

theorem a13_10 : (g13_10).all (G33.approved 13 10 11) = true := by decide +kernel

theorem s13_10_0 : G33.spanB (G33.checked g13_10 l13_10) 0 128 = true := by decide +kernel

theorem s13_10_128 : G33.spanB (G33.checked g13_10 l13_10) 128 128 = true := by decide +kernel

theorem s13_10_256 : G33.spanB (G33.checked g13_10 l13_10) 256 128 = true := by decide +kernel

theorem s13_10_384 : G33.spanB (G33.checked g13_10 l13_10) 384 128 = true := by decide +kernel

theorem s13_10_512 : G33.spanB (G33.checked g13_10 l13_10) 512 128 = true := by decide +kernel

theorem s13_10_640 : G33.spanB (G33.checked g13_10 l13_10) 640 128 = true := by decide +kernel

theorem s13_10_768 : G33.spanB (G33.checked g13_10 l13_10) 768 128 = true := by decide +kernel

theorem s13_10_896 : G33.spanB (G33.checked g13_10 l13_10) 896 128 = true := by decide +kernel

theorem s13_10_1024 : G33.spanB (G33.checked g13_10 l13_10) 1024 128 = true := by decide +kernel

theorem s13_10_1152 : G33.spanB (G33.checked g13_10 l13_10) 1152 128 = true := by decide +kernel

theorem s13_10_1280 : G33.spanB (G33.checked g13_10 l13_10) 1280 128 = true := by decide +kernel

theorem s13_10_1408 : G33.spanB (G33.checked g13_10 l13_10) 1408 128 = true := by decide +kernel

theorem s13_10_1536 : G33.spanB (G33.checked g13_10 l13_10) 1536 128 = true := by decide +kernel

theorem e13_10 : ∀ j, j < 1664 → G33.checked g13_10 l13_10 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s13_10_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s13_10_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s13_10_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s13_10_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s13_10_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s13_10_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s13_10_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s13_10_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s13_10_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s13_10_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s13_10_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s13_10_1408 (by omega) (by omega)
  exact G33.readSpan s13_10_1536 (by omega) (by omega)

theorem shut13_10 : G33.Shut 11 (13, 10) :=
  G33.finish (G33.packCert g13_10 a13_10 e13_10) (by
    intro t ht
    simp [l13_10] at ht)

end QEG
