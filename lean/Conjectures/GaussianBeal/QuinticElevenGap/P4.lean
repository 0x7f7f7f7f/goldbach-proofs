import Conjectures.GaussianBeal.ResidualNineteen.Packed
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep

/-!
# (3,5,11) residual sieve, sector points 8+6i, 8+7i, 8+8i, 9+0i, 9+1i, 9+2i, 9+3i, 9+4i, 9+5i, 9+6i

Own kernel sieve (gates and survivor lists from our script); gate semantics and the
final reduction come from the merged generic library ResidualNineteen.Base/Packed/FinalStep.
-/

namespace QEG

def g8_6 : List G33.Gate := [
  ⟨13, 5, 12, 7297⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 13043770690⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 227401621985423408⟩,
  ⟨61, 50, 9, 2657387869636897⟩,
  ⟨73, 27, 9, 2071387388616267469833⟩,
  ⟨73, 46, 9, 4792717408779564237459⟩,
  ⟨97, 22, 9, 14856575004485752871897586482⟩,
  ⟨97, 75, 9, 13661774442040416696836605057⟩,
  ⟨109, 33, 8, 49557337521901917381752095116168⟩,
  ⟨109, 76, 8, 163247189732901579739091899412482⟩,
  ⟨157, 28, 8, 2677516908446715109978901400375893145193358808⟩,
  ⟨157, 129, 8, 2991492519301274278415580819357284378662822080⟩,
  ⟨181, 19, 8, 769251888576280607373766043299348430727568924023636001⟩,
  ⟨181, 162, 8, 1944543462224120279229943634319303714696395027375882384⟩,
  ⟨193, 81, 8, 1232180427019142599926752727194498273762498456306379444608⟩,
  ⟨193, 112, 8, 6811176506374782928637776781975183337634960630330212155426⟩,
  ⟨229, 107, 7, 100783864943102446250606041955292497300151646119051387627672136068670⟩,
  ⟨229, 122, 7, 548506770220907941066318437348400008414381700888455578911981118173263⟩,
  ⟨241, 64, 7, 1110184917864231112208730414919909683471203502906257446836192463111352472⟩]

def l8_6 : List (Nat × Nat) := []

theorem a8_6 : (g8_6).all (G33.approved 8 6 11) = true := by decide +kernel

theorem s8_6_0 : G33.spanB (G33.checked g8_6 l8_6) 0 128 = true := by decide +kernel

theorem s8_6_128 : G33.spanB (G33.checked g8_6 l8_6) 128 128 = true := by decide +kernel

theorem s8_6_256 : G33.spanB (G33.checked g8_6 l8_6) 256 128 = true := by decide +kernel

theorem s8_6_384 : G33.spanB (G33.checked g8_6 l8_6) 384 128 = true := by decide +kernel

theorem s8_6_512 : G33.spanB (G33.checked g8_6 l8_6) 512 128 = true := by decide +kernel

theorem s8_6_640 : G33.spanB (G33.checked g8_6 l8_6) 640 128 = true := by decide +kernel

theorem s8_6_768 : G33.spanB (G33.checked g8_6 l8_6) 768 128 = true := by decide +kernel

theorem s8_6_896 : G33.spanB (G33.checked g8_6 l8_6) 896 128 = true := by decide +kernel

theorem s8_6_1024 : G33.spanB (G33.checked g8_6 l8_6) 1024 128 = true := by decide +kernel

theorem s8_6_1152 : G33.spanB (G33.checked g8_6 l8_6) 1152 128 = true := by decide +kernel

theorem s8_6_1280 : G33.spanB (G33.checked g8_6 l8_6) 1280 128 = true := by decide +kernel

theorem s8_6_1408 : G33.spanB (G33.checked g8_6 l8_6) 1408 128 = true := by decide +kernel

theorem s8_6_1536 : G33.spanB (G33.checked g8_6 l8_6) 1536 128 = true := by decide +kernel

theorem e8_6 : ∀ j, j < 1664 → G33.checked g8_6 l8_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_6_1408 (by omega) (by omega)
  exact G33.readSpan s8_6_1536 (by omega) (by omega)

theorem shut8_6 : G33.Shut 11 (8, 6) :=
  G33.finish (G33.packCert g8_6 a8_6 e8_6) (by
    intro t ht
    simp [l8_6] at ht)

def g8_7 : List G33.Gate := [
  ⟨13, 5, 12, 248⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 52078859674⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 1899391567901773945⟩,
  ⟨61, 50, 9, 1193457612507842957⟩,
  ⟨73, 27, 9, 120606546741086521527⟩,
  ⟨73, 46, 9, 6450925638230548794⟩,
  ⟨97, 22, 9, 139041359011524716689617854580⟩,
  ⟨97, 75, 9, 90759506429972815969912382660⟩,
  ⟨109, 33, 8, 409055011240080379586510135369760⟩,
  ⟨109, 76, 8, 165609965215303046218118834755920⟩,
  ⟨157, 28, 8, 9038510245344620851761653413970217874957164842⟩,
  ⟨157, 129, 8, 94222265252988750906292634897054978858224243304⟩,
  ⟨181, 19, 8, 205805920331595352734530302209281873043354504688674377⟩,
  ⟨181, 162, 8, 269430912559847375175267000478038098439732366306982313⟩,
  ⟨193, 81, 8, 6674145292680743567220549664748869080793366556001518840086⟩,
  ⟨193, 112, 8, 3433288755310700582451327878940558926126939936247639187977⟩,
  ⟨229, 107, 7, 220774261992078465547643152572924666202818778563517462509503322096768⟩,
  ⟨229, 122, 7, 488657532441541426639926580283777698284047569272104191724312751800461⟩]

def l8_7 : List (Nat × Nat) := []

theorem a8_7 : (g8_7).all (G33.approved 8 7 11) = true := by decide +kernel

theorem s8_7_0 : G33.spanB (G33.checked g8_7 l8_7) 0 128 = true := by decide +kernel

theorem s8_7_128 : G33.spanB (G33.checked g8_7 l8_7) 128 128 = true := by decide +kernel

theorem s8_7_256 : G33.spanB (G33.checked g8_7 l8_7) 256 128 = true := by decide +kernel

theorem s8_7_384 : G33.spanB (G33.checked g8_7 l8_7) 384 128 = true := by decide +kernel

theorem s8_7_512 : G33.spanB (G33.checked g8_7 l8_7) 512 128 = true := by decide +kernel

theorem s8_7_640 : G33.spanB (G33.checked g8_7 l8_7) 640 128 = true := by decide +kernel

theorem s8_7_768 : G33.spanB (G33.checked g8_7 l8_7) 768 128 = true := by decide +kernel

theorem s8_7_896 : G33.spanB (G33.checked g8_7 l8_7) 896 128 = true := by decide +kernel

theorem s8_7_1024 : G33.spanB (G33.checked g8_7 l8_7) 1024 128 = true := by decide +kernel

theorem s8_7_1152 : G33.spanB (G33.checked g8_7 l8_7) 1152 128 = true := by decide +kernel

theorem s8_7_1280 : G33.spanB (G33.checked g8_7 l8_7) 1280 128 = true := by decide +kernel

theorem s8_7_1408 : G33.spanB (G33.checked g8_7 l8_7) 1408 128 = true := by decide +kernel

theorem s8_7_1536 : G33.spanB (G33.checked g8_7 l8_7) 1536 128 = true := by decide +kernel

theorem e8_7 : ∀ j, j < 1664 → G33.checked g8_7 l8_7 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_7_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_7_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_7_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_7_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_7_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_7_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_7_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_7_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_7_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_7_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_7_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_7_1408 (by omega) (by omega)
  exact G33.readSpan s8_7_1536 (by omega) (by omega)

theorem shut8_7 : G33.Shut 11 (8, 7) :=
  G33.finish (G33.packCert g8_7 a8_7 e8_7) (by
    intro t ht
    simp [l8_7] at ht)

def g8_8 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 16743794376⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 2186671777297472330⟩,
  ⟨61, 50, 9, 1312208762290969896⟩,
  ⟨73, 27, 9, 2704211633350644011086⟩,
  ⟨73, 46, 9, 2595568738776138860936⟩,
  ⟨97, 22, 9, 39840244833388869272299676160⟩,
  ⟨97, 75, 9, 124032571703676795661244776500⟩,
  ⟨109, 33, 8, 21391924433254921290867094802593⟩,
  ⟨109, 76, 8, 144536968535114454138942629995073⟩,
  ⟨157, 28, 8, 52813857261836032503677703905384050680340676651⟩,
  ⟨157, 129, 8, 91399083060172274306631395310571152585934390785⟩,
  ⟨181, 19, 8, 2423710967019794327378733053950065675967141739105583616⟩,
  ⟨181, 162, 8, 428647848055086819141298695359707265553218988117465172⟩,
  ⟨193, 81, 8, 1037627094374281382588857057801224379815805964908916969098⟩,
  ⟨193, 112, 8, 3534618845606636358367404294962689549844913594803430703456⟩,
  ⟨229, 107, 7, 88426153906322296035524366084510376846969192808546273061510491410459⟩,
  ⟨229, 122, 7, 620788097804829667170138267871890807618113853038498047764328010553875⟩,
  ⟨241, 64, 7, 887076821341124330242529613616890421819192076440640279330892047926984708⟩,
  ⟨241, 177, 7, 697942926043169978914171374419242738282713310648851266425974862864455992⟩]

def l8_8 : List (Nat × Nat) := [(13435, 13179)]

theorem a8_8 : (g8_8).all (G33.approved 8 8 11) = true := by decide +kernel

theorem s8_8_0 : G33.spanB (G33.checked g8_8 l8_8) 0 128 = true := by decide +kernel

theorem s8_8_128 : G33.spanB (G33.checked g8_8 l8_8) 128 128 = true := by decide +kernel

theorem s8_8_256 : G33.spanB (G33.checked g8_8 l8_8) 256 128 = true := by decide +kernel

theorem s8_8_384 : G33.spanB (G33.checked g8_8 l8_8) 384 128 = true := by decide +kernel

theorem s8_8_512 : G33.spanB (G33.checked g8_8 l8_8) 512 128 = true := by decide +kernel

theorem s8_8_640 : G33.spanB (G33.checked g8_8 l8_8) 640 128 = true := by decide +kernel

theorem s8_8_768 : G33.spanB (G33.checked g8_8 l8_8) 768 128 = true := by decide +kernel

theorem s8_8_896 : G33.spanB (G33.checked g8_8 l8_8) 896 128 = true := by decide +kernel

theorem s8_8_1024 : G33.spanB (G33.checked g8_8 l8_8) 1024 128 = true := by decide +kernel

theorem s8_8_1152 : G33.spanB (G33.checked g8_8 l8_8) 1152 128 = true := by decide +kernel

theorem s8_8_1280 : G33.spanB (G33.checked g8_8 l8_8) 1280 128 = true := by decide +kernel

theorem s8_8_1408 : G33.spanB (G33.checked g8_8 l8_8) 1408 128 = true := by decide +kernel

theorem s8_8_1536 : G33.spanB (G33.checked g8_8 l8_8) 1536 128 = true := by decide +kernel

theorem e8_8 : ∀ j, j < 1664 → G33.checked g8_8 l8_8 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s8_8_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s8_8_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s8_8_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s8_8_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s8_8_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s8_8_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s8_8_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s8_8_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s8_8_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s8_8_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s8_8_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s8_8_1408 (by omega) (by omega)
  exact G33.readSpan s8_8_1536 (by omega) (by omega)

theorem shut8_8 : G33.Shut 11 (8, 8) :=
  G33.finish (G33.packCert g8_8 a8_8 e8_8) (by
    intro t ht
    simp only [l8_8, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨0, -16, by norm_num, by norm_num⟩)

def g9_0 : List G33.Gate := [
  ⟨13, 5, 12, 1984⟩,
  ⟨13, 8, 12, 1984⟩,
  ⟨37, 6, 10, 68766995050⟩,
  ⟨37, 31, 10, 68766995050⟩,
  ⟨61, 11, 9, 1000934938590421703⟩,
  ⟨61, 50, 9, 1000934938590421703⟩,
  ⟨73, 27, 9, 7638467513223500274515⟩,
  ⟨73, 46, 9, 7638467513223500274515⟩,
  ⟨97, 22, 9, 56075434448839902036503301730⟩,
  ⟨97, 75, 9, 56075434448839902036503301730⟩,
  ⟨109, 33, 8, 1473192199461777888997328066188⟩,
  ⟨109, 76, 8, 1473192199461777888997328066188⟩,
  ⟨157, 28, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨157, 129, 8, 102851521791614191776200667606446033834162332944⟩,
  ⟨181, 19, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨181, 162, 8, 383529453437636107331999876918521381668900747275142192⟩,
  ⟨193, 81, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨193, 112, 8, 9709988527614225947550211776647866922985171082538433856833⟩,
  ⟨229, 107, 7, 114655480093357356727714033339183368916396034310552043373305504761480⟩]

def l9_0 : List (Nat × Nat) := [(4190, 13307)]

theorem a9_0 : (g9_0).all (G33.approved 9 0 11) = true := by decide +kernel

theorem s9_0_0 : G33.spanB (G33.checked g9_0 l9_0) 0 128 = true := by decide +kernel

theorem s9_0_128 : G33.spanB (G33.checked g9_0 l9_0) 128 128 = true := by decide +kernel

theorem s9_0_256 : G33.spanB (G33.checked g9_0 l9_0) 256 128 = true := by decide +kernel

theorem s9_0_384 : G33.spanB (G33.checked g9_0 l9_0) 384 128 = true := by decide +kernel

theorem s9_0_512 : G33.spanB (G33.checked g9_0 l9_0) 512 128 = true := by decide +kernel

theorem s9_0_640 : G33.spanB (G33.checked g9_0 l9_0) 640 128 = true := by decide +kernel

theorem s9_0_768 : G33.spanB (G33.checked g9_0 l9_0) 768 128 = true := by decide +kernel

theorem s9_0_896 : G33.spanB (G33.checked g9_0 l9_0) 896 128 = true := by decide +kernel

theorem s9_0_1024 : G33.spanB (G33.checked g9_0 l9_0) 1024 128 = true := by decide +kernel

theorem s9_0_1152 : G33.spanB (G33.checked g9_0 l9_0) 1152 128 = true := by decide +kernel

theorem s9_0_1280 : G33.spanB (G33.checked g9_0 l9_0) 1280 128 = true := by decide +kernel

theorem s9_0_1408 : G33.spanB (G33.checked g9_0 l9_0) 1408 128 = true := by decide +kernel

theorem s9_0_1536 : G33.spanB (G33.checked g9_0 l9_0) 1536 128 = true := by decide +kernel

theorem e9_0 : ∀ j, j < 1664 → G33.checked g9_0 l9_0 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_0_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_0_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_0_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_0_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_0_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_0_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_0_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_0_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_0_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_0_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_0_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_0_1408 (by omega) (by omega)
  exact G33.readSpan s9_0_1536 (by omega) (by omega)

theorem shut9_0 : G33.Shut 11 (9, 0) :=
  G33.finish (G33.packCert g9_0 a9_0 e9_0) (by
    intro t ht
    simp only [l9_0, List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    · unfold G33.Costs; exact ⟨-1013, 0, by norm_num, by norm_num⟩)

def g9_1 : List G33.Gate := [
  ⟨13, 5, 12, 79⟩,
  ⟨13, 8, 12, 248⟩,
  ⟨37, 6, 10, 38836324496⟩,
  ⟨37, 31, 10, 109003164194⟩,
  ⟨61, 11, 9, 669374406688763217⟩,
  ⟨61, 50, 9, 1762044358076399688⟩,
  ⟨73, 27, 9, 215192750293779493250⟩,
  ⟨73, 46, 9, 3793690925656793210940⟩,
  ⟨97, 22, 9, 50238520734370324090439862790⟩,
  ⟨97, 75, 9, 50143388594986066453230805764⟩,
  ⟨109, 33, 8, 83707049769393075452886712715816⟩,
  ⟨109, 76, 8, 185881820950257193734588691678728⟩,
  ⟨157, 28, 8, 17737507640275085443154918531622904214325862664⟩,
  ⟨157, 129, 8, 39452893448190953179229805500480066347646191488⟩,
  ⟨181, 19, 8, 110879936862629263717183030121928103345502406481183936⟩,
  ⟨181, 162, 8, 1550501241044121270893324381071000015156426768841185346⟩,
  ⟨193, 81, 8, 59052954849275801756840971563748900797098919514243400474⟩,
  ⟨193, 112, 8, 1582472690790838842535505875244893180201631818021903696567⟩,
  ⟨229, 107, 7, 329286853792736927590046841991018614726536646744763900306962524962886⟩,
  ⟨229, 122, 7, 7459583637595488855558793386108152852975434018669442400042455439056⟩]

def l9_1 : List (Nat × Nat) := []

theorem a9_1 : (g9_1).all (G33.approved 9 1 11) = true := by decide +kernel

theorem s9_1_0 : G33.spanB (G33.checked g9_1 l9_1) 0 128 = true := by decide +kernel

theorem s9_1_128 : G33.spanB (G33.checked g9_1 l9_1) 128 128 = true := by decide +kernel

theorem s9_1_256 : G33.spanB (G33.checked g9_1 l9_1) 256 128 = true := by decide +kernel

theorem s9_1_384 : G33.spanB (G33.checked g9_1 l9_1) 384 128 = true := by decide +kernel

theorem s9_1_512 : G33.spanB (G33.checked g9_1 l9_1) 512 128 = true := by decide +kernel

theorem s9_1_640 : G33.spanB (G33.checked g9_1 l9_1) 640 128 = true := by decide +kernel

theorem s9_1_768 : G33.spanB (G33.checked g9_1 l9_1) 768 128 = true := by decide +kernel

theorem s9_1_896 : G33.spanB (G33.checked g9_1 l9_1) 896 128 = true := by decide +kernel

theorem s9_1_1024 : G33.spanB (G33.checked g9_1 l9_1) 1024 128 = true := by decide +kernel

theorem s9_1_1152 : G33.spanB (G33.checked g9_1 l9_1) 1152 128 = true := by decide +kernel

theorem s9_1_1280 : G33.spanB (G33.checked g9_1 l9_1) 1280 128 = true := by decide +kernel

theorem s9_1_1408 : G33.spanB (G33.checked g9_1 l9_1) 1408 128 = true := by decide +kernel

theorem s9_1_1536 : G33.spanB (G33.checked g9_1 l9_1) 1536 128 = true := by decide +kernel

theorem e9_1 : ∀ j, j < 1664 → G33.checked g9_1 l9_1 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_1_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_1_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_1_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_1_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_1_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_1_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_1_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_1_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_1_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_1_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_1_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_1_1408 (by omega) (by omega)
  exact G33.readSpan s9_1_1536 (by omega) (by omega)

theorem shut9_1 : G33.Shut 11 (9, 1) :=
  G33.finish (G33.packCert g9_1 a9_1 e9_1) (by
    intro t ht
    simp [l9_1] at ht)

def g9_2 : List G33.Gate := [
  ⟨13, 5, 12, 4756⟩,
  ⟨13, 8, 12, 7297⟩,
  ⟨37, 6, 10, 996165284⟩,
  ⟨37, 31, 10, 73358778790⟩,
  ⟨61, 11, 9, 1160259719500677144⟩,
  ⟨61, 50, 9, 217268926794037552⟩,
  ⟨73, 27, 9, 2068636702444840593927⟩,
  ⟨73, 46, 9, 4814652127975501103220⟩,
  ⟨97, 22, 9, 27971407857486238550571828394⟩,
  ⟨97, 75, 9, 23329864984186832636912943184⟩,
  ⟨109, 33, 8, 41298085917313206044390311734685⟩,
  ⟨109, 76, 8, 20653804141633892945455143798940⟩,
  ⟨157, 28, 8, 286969738518145824185845020107450112542842883⟩,
  ⟨157, 129, 8, 120637292643061621030984932017296727439257152096⟩,
  ⟨181, 19, 8, 1700126005797885147025764994007280941141257028996170016⟩,
  ⟨181, 162, 8, 2682449610048085728150312426207310911075775347956416661⟩,
  ⟨193, 81, 8, 8082002886470803547121043621421860540645525651833672712224⟩,
  ⟨193, 112, 8, 1778080162545594493067004857521277551402449373045442732432⟩]

def l9_2 : List (Nat × Nat) := []

theorem a9_2 : (g9_2).all (G33.approved 9 2 11) = true := by decide +kernel

theorem s9_2_0 : G33.spanB (G33.checked g9_2 l9_2) 0 128 = true := by decide +kernel

theorem s9_2_128 : G33.spanB (G33.checked g9_2 l9_2) 128 128 = true := by decide +kernel

theorem s9_2_256 : G33.spanB (G33.checked g9_2 l9_2) 256 128 = true := by decide +kernel

theorem s9_2_384 : G33.spanB (G33.checked g9_2 l9_2) 384 128 = true := by decide +kernel

theorem s9_2_512 : G33.spanB (G33.checked g9_2 l9_2) 512 128 = true := by decide +kernel

theorem s9_2_640 : G33.spanB (G33.checked g9_2 l9_2) 640 128 = true := by decide +kernel

theorem s9_2_768 : G33.spanB (G33.checked g9_2 l9_2) 768 128 = true := by decide +kernel

theorem s9_2_896 : G33.spanB (G33.checked g9_2 l9_2) 896 128 = true := by decide +kernel

theorem s9_2_1024 : G33.spanB (G33.checked g9_2 l9_2) 1024 128 = true := by decide +kernel

theorem s9_2_1152 : G33.spanB (G33.checked g9_2 l9_2) 1152 128 = true := by decide +kernel

theorem s9_2_1280 : G33.spanB (G33.checked g9_2 l9_2) 1280 128 = true := by decide +kernel

theorem s9_2_1408 : G33.spanB (G33.checked g9_2 l9_2) 1408 128 = true := by decide +kernel

theorem s9_2_1536 : G33.spanB (G33.checked g9_2 l9_2) 1536 128 = true := by decide +kernel

theorem e9_2 : ∀ j, j < 1664 → G33.checked g9_2 l9_2 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_2_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_2_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_2_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_2_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_2_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_2_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_2_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_2_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_2_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_2_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_2_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_2_1408 (by omega) (by omega)
  exact G33.readSpan s9_2_1536 (by omega) (by omega)

theorem shut9_2 : G33.Shut 11 (9, 2) :=
  G33.finish (G33.packCert g9_2 a9_2 e9_2) (by
    intro t ht
    simp [l9_2] at ht)

def g9_3 : List G33.Gate := [
  ⟨13, 5, 12, 2214⟩,
  ⟨13, 8, 12, 2642⟩,
  ⟨37, 6, 10, 43420090939⟩,
  ⟨37, 31, 10, 92646592514⟩,
  ⟨61, 11, 9, 1312208762290969896⟩,
  ⟨61, 50, 9, 541141263267657367⟩,
  ⟨73, 27, 9, 60571629494693054529⟩,
  ⟨73, 46, 9, 657538356078578828051⟩,
  ⟨97, 22, 9, 32211455536192159187886633⟩,
  ⟨97, 75, 9, 49894846123303265566216842754⟩,
  ⟨109, 33, 8, 325431805614663872524353641168967⟩,
  ⟨109, 76, 8, 548204495640257580901981669031973⟩,
  ⟨157, 28, 8, 4109360979752849092444928892710450074568442017⟩,
  ⟨157, 129, 8, 119889373393730603455691822239548194457439469733⟩,
  ⟨181, 19, 8, 1584902295362757877618483939999803131719461637202543876⟩,
  ⟨181, 162, 8, 60808129254669842343521512656496508911682882443510627⟩,
  ⟨193, 81, 8, 11189748600263523873091570292330454651697919943566253494280⟩,
  ⟨193, 112, 8, 787420065760734481059375863032784158131516323961670474056⟩,
  ⟨229, 107, 7, 707922595629754247599733646345655640896294017118907120037393280901197⟩,
  ⟨229, 122, 7, 14325365111663368159642040107555214245232677778546514097859540035622⟩,
  ⟨241, 64, 7, 1807253377232988279198229000081617203072636399180463176524613666166279077⟩,
  ⟨241, 177, 7, 1947158252023112542675100759358183291674854113229368609655265637959955988⟩]

def l9_3 : List (Nat × Nat) := []

theorem a9_3 : (g9_3).all (G33.approved 9 3 11) = true := by decide +kernel

theorem s9_3_0 : G33.spanB (G33.checked g9_3 l9_3) 0 128 = true := by decide +kernel

theorem s9_3_128 : G33.spanB (G33.checked g9_3 l9_3) 128 128 = true := by decide +kernel

theorem s9_3_256 : G33.spanB (G33.checked g9_3 l9_3) 256 128 = true := by decide +kernel

theorem s9_3_384 : G33.spanB (G33.checked g9_3 l9_3) 384 128 = true := by decide +kernel

theorem s9_3_512 : G33.spanB (G33.checked g9_3 l9_3) 512 128 = true := by decide +kernel

theorem s9_3_640 : G33.spanB (G33.checked g9_3 l9_3) 640 128 = true := by decide +kernel

theorem s9_3_768 : G33.spanB (G33.checked g9_3 l9_3) 768 128 = true := by decide +kernel

theorem s9_3_896 : G33.spanB (G33.checked g9_3 l9_3) 896 128 = true := by decide +kernel

theorem s9_3_1024 : G33.spanB (G33.checked g9_3 l9_3) 1024 128 = true := by decide +kernel

theorem s9_3_1152 : G33.spanB (G33.checked g9_3 l9_3) 1152 128 = true := by decide +kernel

theorem s9_3_1280 : G33.spanB (G33.checked g9_3 l9_3) 1280 128 = true := by decide +kernel

theorem s9_3_1408 : G33.spanB (G33.checked g9_3 l9_3) 1408 128 = true := by decide +kernel

theorem s9_3_1536 : G33.spanB (G33.checked g9_3 l9_3) 1536 128 = true := by decide +kernel

theorem e9_3 : ∀ j, j < 1664 → G33.checked g9_3 l9_3 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_3_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_3_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_3_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_3_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_3_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_3_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_3_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_3_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_3_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_3_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_3_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_3_1408 (by omega) (by omega)
  exact G33.readSpan s9_3_1536 (by omega) (by omega)

theorem shut9_3 : G33.Shut 11 (9, 3) :=
  G33.finish (G33.packCert g9_3 a9_3 e9_3) (by
    intro t ht
    simp [l9_3] at ht)

def g9_4 : List G33.Gate := [
  ⟨13, 5, 12, 1306⟩,
  ⟨13, 8, 12, 6468⟩,
  ⟨37, 6, 10, 51666259040⟩,
  ⟨37, 31, 10, 9742504996⟩,
  ⟨61, 11, 9, 1193457612507842957⟩,
  ⟨61, 50, 9, 1492383756749522590⟩,
  ⟨73, 27, 9, 2405575522276334126092⟩,
  ⟨73, 46, 9, 87929357781159085078⟩,
  ⟨97, 22, 9, 79886915695334382210901610755⟩,
  ⟨97, 75, 9, 50373750854901302928747594337⟩,
  ⟨109, 33, 8, 474933490997117932069542332539581⟩,
  ⟨109, 76, 8, 332293011063157393407025756703258⟩,
  ⟨157, 28, 8, 48659545729127077580830555680716880219604009088⟩,
  ⟨157, 129, 8, 13708339211575646836353676147853172734421665823⟩,
  ⟨181, 19, 8, 815087113900808669885368699561313249892028171818978084⟩,
  ⟨181, 162, 8, 1565468859365490920407620876496074161536594313602553989⟩,
  ⟨193, 81, 8, 7949294010574167536357582301273723965318008118465440552760⟩,
  ⟨193, 112, 8, 3894130149719934384988764480880185937872142551082232447761⟩,
  ⟨229, 107, 7, 661478139363519580455892603853664373135332214568791510840561054528513⟩,
  ⟨229, 122, 7, 7372787630547178313752339078515036875683567534526781092832270134836⟩]

def l9_4 : List (Nat × Nat) := []

theorem a9_4 : (g9_4).all (G33.approved 9 4 11) = true := by decide +kernel

theorem s9_4_0 : G33.spanB (G33.checked g9_4 l9_4) 0 128 = true := by decide +kernel

theorem s9_4_128 : G33.spanB (G33.checked g9_4 l9_4) 128 128 = true := by decide +kernel

theorem s9_4_256 : G33.spanB (G33.checked g9_4 l9_4) 256 128 = true := by decide +kernel

theorem s9_4_384 : G33.spanB (G33.checked g9_4 l9_4) 384 128 = true := by decide +kernel

theorem s9_4_512 : G33.spanB (G33.checked g9_4 l9_4) 512 128 = true := by decide +kernel

theorem s9_4_640 : G33.spanB (G33.checked g9_4 l9_4) 640 128 = true := by decide +kernel

theorem s9_4_768 : G33.spanB (G33.checked g9_4 l9_4) 768 128 = true := by decide +kernel

theorem s9_4_896 : G33.spanB (G33.checked g9_4 l9_4) 896 128 = true := by decide +kernel

theorem s9_4_1024 : G33.spanB (G33.checked g9_4 l9_4) 1024 128 = true := by decide +kernel

theorem s9_4_1152 : G33.spanB (G33.checked g9_4 l9_4) 1152 128 = true := by decide +kernel

theorem s9_4_1280 : G33.spanB (G33.checked g9_4 l9_4) 1280 128 = true := by decide +kernel

theorem s9_4_1408 : G33.spanB (G33.checked g9_4 l9_4) 1408 128 = true := by decide +kernel

theorem s9_4_1536 : G33.spanB (G33.checked g9_4 l9_4) 1536 128 = true := by decide +kernel

theorem e9_4 : ∀ j, j < 1664 → G33.checked g9_4 l9_4 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_4_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_4_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_4_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_4_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_4_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_4_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_4_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_4_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_4_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_4_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_4_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_4_1408 (by omega) (by omega)
  exact G33.readSpan s9_4_1536 (by omega) (by omega)

theorem shut9_4 : G33.Shut 11 (9, 4) :=
  G33.finish (G33.packCert g9_4 a9_4 e9_4) (by
    intro t ht
    simp [l9_4] at ht)

def g9_5 : List G33.Gate := [
  ⟨13, 5, 12, 1077⟩,
  ⟨13, 8, 12, 5672⟩,
  ⟨37, 6, 10, 112495597832⟩,
  ⟨37, 31, 10, 40139601664⟩,
  ⟨61, 11, 9, 2657387869636897⟩,
  ⟨61, 50, 9, 480923568349519750⟩,
  ⟨73, 27, 9, 4727213260444483524768⟩,
  ⟨73, 46, 9, 3579957647053561934384⟩,
  ⟨97, 22, 9, 25099004005659299691764211713⟩,
  ⟨97, 75, 9, 52634241268127122303295240880⟩,
  ⟨109, 33, 8, 609428635648191612111003468475776⟩,
  ⟨109, 76, 8, 1592051782192587488153697042544⟩,
  ⟨157, 28, 8, 94223858736210832302234038351833786870132726641⟩,
  ⟨157, 129, 8, 44075218538486492831127608421144692735441373060⟩,
  ⟨181, 19, 8, 1356310057699442766838507228322282509197662717093749854⟩,
  ⟨181, 162, 8, 964147163972607382523551841860551337029334153500308649⟩,
  ⟨193, 81, 8, 6696485368473851703868100613309855019953996879962780049600⟩,
  ⟨193, 112, 8, 3264988233593659811793653599903177587901908548783238682672⟩,
  ⟨229, 107, 7, 233296345443554189543127084351977083425603678356932899235896228152261⟩]

def l9_5 : List (Nat × Nat) := []

theorem a9_5 : (g9_5).all (G33.approved 9 5 11) = true := by decide +kernel

theorem s9_5_0 : G33.spanB (G33.checked g9_5 l9_5) 0 128 = true := by decide +kernel

theorem s9_5_128 : G33.spanB (G33.checked g9_5 l9_5) 128 128 = true := by decide +kernel

theorem s9_5_256 : G33.spanB (G33.checked g9_5 l9_5) 256 128 = true := by decide +kernel

theorem s9_5_384 : G33.spanB (G33.checked g9_5 l9_5) 384 128 = true := by decide +kernel

theorem s9_5_512 : G33.spanB (G33.checked g9_5 l9_5) 512 128 = true := by decide +kernel

theorem s9_5_640 : G33.spanB (G33.checked g9_5 l9_5) 640 128 = true := by decide +kernel

theorem s9_5_768 : G33.spanB (G33.checked g9_5 l9_5) 768 128 = true := by decide +kernel

theorem s9_5_896 : G33.spanB (G33.checked g9_5 l9_5) 896 128 = true := by decide +kernel

theorem s9_5_1024 : G33.spanB (G33.checked g9_5 l9_5) 1024 128 = true := by decide +kernel

theorem s9_5_1152 : G33.spanB (G33.checked g9_5 l9_5) 1152 128 = true := by decide +kernel

theorem s9_5_1280 : G33.spanB (G33.checked g9_5 l9_5) 1280 128 = true := by decide +kernel

theorem s9_5_1408 : G33.spanB (G33.checked g9_5 l9_5) 1408 128 = true := by decide +kernel

theorem s9_5_1536 : G33.spanB (G33.checked g9_5 l9_5) 1536 128 = true := by decide +kernel

theorem e9_5 : ∀ j, j < 1664 → G33.checked g9_5 l9_5 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_5_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_5_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_5_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_5_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_5_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_5_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_5_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_5_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_5_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_5_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_5_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_5_1408 (by omega) (by omega)
  exact G33.readSpan s9_5_1536 (by omega) (by omega)

theorem shut9_5 : G33.Shut 11 (9, 5) :=
  G33.finish (G33.packCert g9_5 a9_5 e9_5) (by
    intro t ht
    simp [l9_5] at ht)

def g9_6 : List G33.Gate := [
  ⟨13, 5, 12, 4387⟩,
  ⟨13, 8, 12, 2825⟩,
  ⟨37, 6, 10, 6189514833⟩,
  ⟨37, 31, 10, 99053997589⟩,
  ⟨61, 11, 9, 75278037629529392⟩,
  ⟨61, 50, 9, 775161744931950820⟩,
  ⟨73, 27, 9, 38066720688013438224⟩,
  ⟨73, 46, 9, 5017531991240971229513⟩,
  ⟨97, 22, 9, 105393097838348297599987620200⟩,
  ⟨97, 75, 9, 54481471383953123584844139558⟩,
  ⟨109, 33, 8, 16642257227175271927845246105698⟩,
  ⟨109, 76, 8, 630657412181985197278546755240300⟩,
  ⟨157, 28, 8, 3573827643495117860589795175948182314311290452⟩,
  ⟨157, 129, 8, 35878066275309242984075811041163973697554908271⟩,
  ⟨181, 19, 8, 1181222343964627519038317696283618805249520893348810800⟩,
  ⟨181, 162, 8, 791703236163664543256656357486876113395961156621305860⟩,
  ⟨193, 81, 8, 3604431055693074207269334129938356347931145637975088833224⟩,
  ⟨193, 112, 8, 3931623597726959089833654126670713331494736167509509080230⟩,
  ⟨229, 107, 7, 580152412203516146423559148975893611161628123046948198534118085232222⟩,
  ⟨229, 122, 7, 330285676404087387182155880443797679104546522121844685260713320120595⟩,
  ⟨241, 64, 7, 527233251395671795022064494057289778510683471679600582161703933879381122⟩]

def l9_6 : List (Nat × Nat) := []

theorem a9_6 : (g9_6).all (G33.approved 9 6 11) = true := by decide +kernel

theorem s9_6_0 : G33.spanB (G33.checked g9_6 l9_6) 0 128 = true := by decide +kernel

theorem s9_6_128 : G33.spanB (G33.checked g9_6 l9_6) 128 128 = true := by decide +kernel

theorem s9_6_256 : G33.spanB (G33.checked g9_6 l9_6) 256 128 = true := by decide +kernel

theorem s9_6_384 : G33.spanB (G33.checked g9_6 l9_6) 384 128 = true := by decide +kernel

theorem s9_6_512 : G33.spanB (G33.checked g9_6 l9_6) 512 128 = true := by decide +kernel

theorem s9_6_640 : G33.spanB (G33.checked g9_6 l9_6) 640 128 = true := by decide +kernel

theorem s9_6_768 : G33.spanB (G33.checked g9_6 l9_6) 768 128 = true := by decide +kernel

theorem s9_6_896 : G33.spanB (G33.checked g9_6 l9_6) 896 128 = true := by decide +kernel

theorem s9_6_1024 : G33.spanB (G33.checked g9_6 l9_6) 1024 128 = true := by decide +kernel

theorem s9_6_1152 : G33.spanB (G33.checked g9_6 l9_6) 1152 128 = true := by decide +kernel

theorem s9_6_1280 : G33.spanB (G33.checked g9_6 l9_6) 1280 128 = true := by decide +kernel

theorem s9_6_1408 : G33.spanB (G33.checked g9_6 l9_6) 1408 128 = true := by decide +kernel

theorem s9_6_1536 : G33.spanB (G33.checked g9_6 l9_6) 1536 128 = true := by decide +kernel

theorem e9_6 : ∀ j, j < 1664 → G33.checked g9_6 l9_6 j = true := by
  intro j hj
  by_cases h0 : j < 128
  · exact G33.readSpan s9_6_0 (by omega) (by omega)
  by_cases h128 : j < 256
  · exact G33.readSpan s9_6_128 (by omega) (by omega)
  by_cases h256 : j < 384
  · exact G33.readSpan s9_6_256 (by omega) (by omega)
  by_cases h384 : j < 512
  · exact G33.readSpan s9_6_384 (by omega) (by omega)
  by_cases h512 : j < 640
  · exact G33.readSpan s9_6_512 (by omega) (by omega)
  by_cases h640 : j < 768
  · exact G33.readSpan s9_6_640 (by omega) (by omega)
  by_cases h768 : j < 896
  · exact G33.readSpan s9_6_768 (by omega) (by omega)
  by_cases h896 : j < 1024
  · exact G33.readSpan s9_6_896 (by omega) (by omega)
  by_cases h1024 : j < 1152
  · exact G33.readSpan s9_6_1024 (by omega) (by omega)
  by_cases h1152 : j < 1280
  · exact G33.readSpan s9_6_1152 (by omega) (by omega)
  by_cases h1280 : j < 1408
  · exact G33.readSpan s9_6_1280 (by omega) (by omega)
  by_cases h1408 : j < 1536
  · exact G33.readSpan s9_6_1408 (by omega) (by omega)
  exact G33.readSpan s9_6_1536 (by omega) (by omega)

theorem shut9_6 : G33.Shut 11 (9, 6) :=
  G33.finish (G33.packCert g9_6 a9_6 e9_6) (by
    intro t ht
    simp [l9_6] at ht)

end QEG
