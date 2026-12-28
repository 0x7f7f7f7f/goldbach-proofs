import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part34
import Conjectures.ArxivProblems.FourHomogeneous.Part37
import Conjectures.ArxivProblems.FourHomogeneous.Part40
import Conjectures.ArxivProblems.FourHomogeneous.Part41
import Conjectures.ArxivProblems.FourHomogeneous.Part42
import Conjectures.ArxivProblems.FourHomogeneous.Part43

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctErase -/
section
namespace Chroma.Oct
open Finset

/-- Old index of a vertex after removing row y. -/
def skipRow (y i : ℕ) : ℕ := if i < y then i else i+1

def eraseRow (s : Table) (y : ℕ) : Table :=
  (s.eraseIdx y).map fun r => (r.filter (· != y)).map fun j => if j < y then j else j-1

theorem eraseRow_length {s : Table} {y : ℕ} (hy : y < s.length) :
    (eraseRow s y).length = s.length - 1 := by
  rw [eraseRow, List.length_map, List.length_eraseIdx, ite_eq_left hy]

theorem eraseRow_range {s : Table} {y : ℕ} (hy : y < s.length) :
    (range (eraseRow s y).length).image (skipRow y) = (range s.length).erase y := by
  rw [eraseRow_length hy]
  ext j
  simp only [mem_image, mem_range, mem_erase, skipRow]
  constructor
  · rintro ⟨i,hi,rfl⟩
    split <;> omega
  · rintro ⟨hne,hj⟩
    by_cases h : j < y
    · exact ⟨j,by omega,ite_eq_left h⟩
    · exact ⟨j-1,by omega,by split <;> omega⟩

theorem eraseRow_typed (s : Table) (y i : ℕ) :
    (typed (eraseRow s y) i).image (skipRow y) = (typed s (skipRow y i)).erase y := by
  let g (r : List ℕ) := (r.filter (· != y)).map fun j => if j < y then j else j-1
  have he : (s.eraseIdx y)[i]? = s[skipRow y i]? := by
    rw [List.getElem?_eraseIdx, skipRow]
    split <;> rfl
  have hd : ((s[skipRow y i]?).map g).getD [] = g (s[skipRow y i]?.getD []) :=
    Option.getD_map g [] _
  unfold typed eraseRow
  rw [List.getElem?_map, he, hd]
  ext j
  simp only [g, mem_image, List.mem_toFinset, List.mem_map, List.mem_filter,
    bne_iff_ne, mem_erase]
  have inv : ∀ a : ℕ, a ≠ y → skipRow y (if a < y then a else a-1) = a := by
    intro a hn
    unfold skipRow
    split_ifs <;> omega
  constructor
  · rintro ⟨b,⟨a,⟨ha,hn⟩,rfl⟩,rfl⟩
    rw [inv a hn]
    exact ⟨hn,ha⟩
  · rintro ⟨hn,hj⟩
    exact ⟨_,⟨j,⟨hj,hn⟩,rfl⟩,inv j hn⟩

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {s : Table} {f : ℕ → V} {y : ℕ}

/-- Deleting one vertex induces precisely the table with that row and
all references to it removed, with the surviving indices kept in order. -/
theorem chartErase (m : (G.restrict S).Models s f) (hw : WellFormed s)
    (hy : y < s.length) :
    (G.restrict (S.erase (f y))).Models (eraseRow s y) (fun i => f (skipRow y i)) := by
  have tr : ∀ R ⊆ range s.length, (R.image f).erase (f y) = (R.erase y).image f := by
    intro R hr
    ext x
    constructor
    · intro hx
      obtain ⟨hn,hm⟩ := mem_erase.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem f (mem_erase.mpr ⟨fun e => hn (congrArg f e),hj⟩)
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨fun e => hn (m.inj (hr hj) (mem_range.mpr hy) e),
        mem_image_of_mem f hj⟩
  have hu : ∀ i ∈ range (eraseRow s y).length, skipRow y i ∈ range s.length := by
    intro i hi
    have h := mem_image_of_mem (skipRow y) hi
    rw [eraseRow_range hy] at h
    exact (mem_erase.mp h).2
  have hv : (G.restrict (S.erase (f y))).verts =
      (range (eraseRow s y).length).image (f ∘ skipRow y) := by
    change G.verts ∩ S.erase (f y) = _
    rw [inter_erase, ← image_image, eraseRow_range hy, ← tr _ (Subset.refl _), ← m.verts]
    rfl
  refine ⟨hv,?_,?_⟩
  · intro i hi j hj e
    have h := m.inj (hu i hi) (hu j hj) e
    unfold skipRow at h
    split_ifs at h <;> omega
  · intro i hi
    have h := mem_range.mp (hu i (mem_range.mpr hi))
    have hx : f (skipRow y i) ∈ S.erase (f y) := by
      have hp : f (skipRow y i) ∈ (G.restrict (S.erase (f y))).verts := by
        rw [hv]
        exact mem_image_of_mem (f ∘ skipRow y) (mem_range.mpr hi)
      exact (mem_inter.mp hp).2
    change _ = (typed (eraseRow s y) i).image (f ∘ skipRow y)
    rw [G.restrict_nb hx, inter_erase, ← G.restrict_nb (mem_erase.mp hx).2, m.nb _ h,
      tr _ (hw _ h), ← image_image, eraseRow_typed]

end Chroma.Oct
end

/- OpenWord -/
section
namespace Chroma.Short
namespace Opened

theorem ready9 : Ready false openBook9 := by
  refine join 8 checked9x0 ?_
  refine join 8 checked9x8 ?_
  rw [List.drop_drop]
  refine join 8 checked9x16 ?_
  rw [List.drop_drop]
  refine join 8 checked9x24 ?_
  rw [List.drop_drop]
  refine join 8 checked9x32 ?_
  rw [List.drop_drop]
  refine join 8 checked9x40 ?_
  rw [List.drop_drop]
  refine join 8 checked9x48 ?_
  rw [List.drop_drop]
  refine join 8 checked9x56 ?_
  rw [List.drop_drop]
  refine join 8 checked9x64 ?_
  rw [List.drop_drop]
  refine join 8 checked9x72 ?_
  rw [List.drop_drop]
  refine join 8 checked9x80 ?_
  rw [List.drop_drop]
  refine join 8 checked9x88 ?_
  rw [List.drop_drop]
  refine join 8 checked9x96 ?_
  rw [List.drop_drop]
  refine join 8 checked9x104 ?_
  rw [List.drop_drop]
  refine join 8 checked9x112 ?_
  rw [List.drop_drop]
  exact checked9x120

theorem ready10 : Ready true openBook10 := by
  refine join 8 checked10x0 ?_
  refine join 8 checked10x8 ?_
  rw [List.drop_drop]
  refine join 8 checked10x16 ?_
  rw [List.drop_drop]
  refine join 8 checked10x24 ?_
  rw [List.drop_drop]
  refine join 8 checked10x32 ?_
  rw [List.drop_drop]
  refine join 8 checked10x40 ?_
  rw [List.drop_drop]
  refine join 8 checked10x48 ?_
  rw [List.drop_drop]
  refine join 8 checked10x56 ?_
  rw [List.drop_drop]
  refine join 8 checked10x64 ?_
  rw [List.drop_drop]
  refine join 8 checked10x72 ?_
  rw [List.drop_drop]
  refine join 8 checked10x80 ?_
  rw [List.drop_drop]
  refine join 8 checked10x88 ?_
  rw [List.drop_drop]
  refine join 8 checked10x96 ?_
  rw [List.drop_drop]
  refine join 8 checked10x104 ?_
  rw [List.drop_drop]
  refine join 8 checked10x112 ?_
  rw [List.drop_drop]
  refine join 8 checked10x120 ?_
  rw [List.drop_drop]
  refine join 8 checked10x128 ?_
  rw [List.drop_drop]
  refine join 8 checked10x136 ?_
  rw [List.drop_drop]
  refine join 8 checked10x144 ?_
  rw [List.drop_drop]
  refine join 8 checked10x152 ?_
  rw [List.drop_drop]
  refine join 8 checked10x160 ?_
  rw [List.drop_drop]
  refine join 8 checked10x168 ?_
  rw [List.drop_drop]
  refine join 8 checked10x176 ?_
  rw [List.drop_drop]
  refine join 8 checked10x184 ?_
  rw [List.drop_drop]
  refine join 8 checked10x192 ?_
  rw [List.drop_drop]
  refine join 8 checked10x200 ?_
  rw [List.drop_drop]
  refine join 8 checked10x208 ?_
  rw [List.drop_drop]
  refine join 8 checked10x216 ?_
  rw [List.drop_drop]
  refine join 8 checked10x224 ?_
  rw [List.drop_drop]
  refine join 8 checked10x232 ?_
  rw [List.drop_drop]
  refine join 8 checked10x240 ?_
  rw [List.drop_drop]
  exact checked10x248

end Opened

theorem openNineOK : ∀ W m, (W,m) ∈ openBook9 →
    ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true →
    Resp9 4 W a b ∧ (W ≠ Forest.w9_0 → Resp9 6 W a b) :=
  Opened.ready9

theorem openTenOK : ∀ W m, (W,m) ∈ openBook10 →
    ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp10 W a b :=
  Opened.ready10

end Chroma.Short
end

/- OctPlan -/
section
namespace Chroma.Oct

/-- The leaf removed in the one-root case, when present. -/
def planY : ℕ → Option ℕ
  | 7 => some 14
  | 10 => some 13
  | 11 => some 10
  | 15 => some 14
  | 18 => some 12
  | 20 => some 13
  | 25 => some 11
  | 30 => some 13
  | 31 => some 13
  | 35 => some 8
  | 36 => some 10
  | 40 => some 15
  | 42 => some 15
  | 43 => some 16
  | 45 => some 12
  | 53 => some 16
  | 56 => some 13
  | 57 => some 12
  | 59 => some 11
  | 61 => some 13
  | 63 => some 11
  | 64 => some 12
  | 65 => some 11
  | 67 => some 14
  | 69 => some 15
  | 70 => some 13
  | 71 => some 9
  | 72 => some 14
  | 73 => some 14
  | 74 => some 12
  | 77 => some 14
  | 78 => some 12
  | 79 => some 14
  | 80 => some 13
  | 81 => some 15
  | 82 => some 14
  | _ => none

end Chroma.Oct
end

/- OctDualTable -/
section
namespace Chroma.Oct

/-- One distinguished boundary vertex. Every remaining boundary
vertex has mode zero, and each interior vertex has mode three. -/
def rootPacket (R : Table) (u r : ℕ) : Packet :=
  ⟨R, (List.range R.length).map fun i =>
    if i = u then r else if (R[i]?.getD []).length = 3 then 3 else 0⟩

private theorem rootPacket_mode (R : Table) (u r i : ℕ) (hi : i < R.length) :
    (rootPacket R u r).mode i =
      if i = u then r else if (R[i]?.getD []).length = 3 then 3 else 0 := by
  simp only [Packet.mode,rootPacket]
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

theorem rootPacket_root {R : Table} {u r : ℕ} (hu : u < R.length) :
    (rootPacket R u r).mode u = r := by
  rw [rootPacket_mode _ _ _ _ hu,ite_eq_left rfl]

theorem rootPacket_others {R : Table} {u r : ℕ} (i : ℕ) (hi : i < R.length) (hne : i ≠ u) :
    (rootPacket R u r).mode i ∈ [0,3] := by
  rw [rootPacket_mode _ _ _ _ hi,ite_eq_right hne]
  split <;> decide

private def dualColors : ℕ → ℕ × OrbitData
  | 1 => (9,⟨8,7,20,2239744742177804209635850263317619316984844186118021828914964917593024726802347634629277176791746037025,2239744742177804208622386023456650116986290474903823893213393020779448416191786093622086200232786347297⟩)
  | 2 => (9,⟨8,7,20,2239744742175896618517889291762236982985470721692333882264053419487524353696059796449817810032304062463,2239744742176022830723710705345740392438820572803410279242154893869218226405889090656701349215588048382⟩)
  | 3 => (6,⟨6,8,22,9173994463960286046443283572964708895715419145480463600253810791468040496948952750181269060889103431515883,9173994463960286046443283559809211343097015544266127179734255057959977174585671029252744529781899504138377⟩)
  | 4 => (8,⟨8,6,10,1427246532289919560744440586671648391820287642,1427246386074840023330330415280428049586646016⟩)
  | 5 => (12,⟨9,6,9,22300699595560870289342141324366977711927427,22300705677687602955427588999051364767893576⟩)
  | 6 => (9,⟨8,7,16,7588550360256754183279141895944064236411972781480453166268235399163816527370590849,7588550360256727223743852224323015647179208203359915552613400028949989175725003393⟩)
  | 8 => (8,⟨8,7,18,130370302485407109521154321728159315267900413070267312111099996454858987496782697360871179488,130370302483509979168098063928383659470155769822242863675614103438734406529164255903470190600⟩)
  | 9 => (8,⟨8,7,17,994646472798839775717356330081947991411868581318515980462509671609991946863853354812160,994646472767706605300662622254781865501310878525892579424495361941697392257196400443392⟩)
  | 12 => (4,⟨4,6,10,1329227995145434254442444432481717247,1329227994547680646815196834797978623⟩)
  | 13 => (4,⟨4,7,12,22300745198279311393375239502005296298979714,22300745198454960243321725834911867367059456⟩)
  | 14 => (8,⟨8,7,20,2239744742175777690247820486002788044432747291576565004542628591832615133576730455792624591205861163007,2239744742177375912289440313634246785280161630037439919759877829910943916332809108903303627437023991470⟩)
  | 16 => (13,⟨8,7,20,2239744742175791050004564457793511086347288580042085488000038558440293817179437116664516140937307590605,2239744742175772287690510221736480149137777622615380798170201981822515492680982947636502073347943591986⟩)
  | 17 => (8,⟨8,7,20,2239744742177804210557442280568444277289874443087957114519203178749508171936949916583951758320572244424,2239744742177804210557442280568444277017679097002553245975237068063280504042644438909138442486138030101⟩)
  | 19 => (6,⟨6,6,10,1360732256974075939359252306148298063403,1360196152323432217586534369741419576468⟩)
  | 21 => (6,⟨6,8,26,169230328010303641331689793587106560754208275648859696950446873366469621159845247163606311154679605590986017987096018476427821,169230328010303641331690283911816696216523038009731546530469732161479098218600931680154927817924396947698001050175323570344064⟩)
  | 22 => (8,⟨8,7,20,2239744742177804208662913388891462796794542439501508633310627182481082283673112720600679151843685695487,2239744742177804209715124306622278193197199108215936629409897479014005105427968290579172059002151370751⟩)
  | 23 => (8,⟨8,7,20,2239744742177804210557442280568444278121643957837016491282116784132045992948734280451686909426338376720,2239744742175767176523776686707904903352697054034152082435542607409232443546307293076438211282100175492⟩)
  | 24 => (10,⟨10,7,17,17087896286458551753466532351906936054149492124237081492342511708078208410773278977850969583214299,17087896287278942344411282807238593061102416762627429734600331371341184945529578465750192624323219⟩)
  | 26 => (7,⟨6,7,12,91321954482305336131667047175178063303225110528,91341963085480287258172328965430386702860414976⟩)
  | 27 => (10,⟨6,7,20,2135987035920910082395020148403857290645020089242241873212608325950662366297545899790570762534911,2135987035920910082395021493204142610811948260381786232096424921494703954078994414399170736572432⟩)
  | 28 => (6,⟨6,7,18,1897137590064188545819501483168523561655422067636491588655336659590836540307144703,1897137590064188545819614202176784901576436316310944159985870783048174333145120767⟩)
  | 29 => (8,⟨8,7,18,497323236409786642155382247772608416449470292022723004512234498968810939642191752183791,497323236409786642155382248012381136281257954015562281852663271138737403110786188088765⟩)
  | 32 => (8,⟨8,7,20,2348542582773833227889480596789337025611009294525054717561339236269826878629021369194516696141080193444872191,2348542582773833227889478654122297473626047298210697005787974520230555064308536168573282255171129884458632264⟩)
  | 33 => (8,⟨8,7,19,8958978968711216806259947901526746578227573764204257886742680513740391398148205050653558203238975534679,8958978968711216781035700199282941150890237936135690861675022665946373693078146850578623218993634735723⟩)
  | 34 => (10,⟨10,7,21,1291124939043215861439617694692833120302232278447497517907913098166994618764735317929738484218225143454527983050914970473,1291124939043172200194008694985625271366207613038790289210020388101892738359693737562137674686977332289480653347629739740⟩)
  | 37 => (10,⟨8,7,19,32592575621235312928008395792830446337819044945807763806408336784345335906110589689501571055,32592575621237030359894466455325419571070013108496934835063668197933159562506112933276111855⟩)
  | 38 => (6,⟨6,7,18,1897137590057679403696336834464147708903998804286930332231596472011990687215932185,1897137590041363686285002275902365680822955768172328372103779423062103041261799618⟩)
  | 39 => (10,⟨10,7,19,8958969103981538678930012983107063200651728820745120808453449971575474462584164965874992100246655590899,8958961881108262655541275958522783935199938051731933452020150221368079591908363218236440622359637557320⟩)
  | 41 => (8,⟨8,7,20,2239744742175781101574396160732234932935353177705472092913744502277603688086879462094907101649967258624,2239744742176611169024004154701510010287478292492437038554495684803221280894069629403608667366359474450⟩)
  | 44 => (13,⟨10,7,18,8958978968681777793250491795240708337479030759817848002052565043950987806841688925250836893755116649983,8958978968589390055622645735669843536221210422488904333205923418625212492171577726321078579647670877566⟩)
  | 46 => (6,⟨6,7,21,139984046386112763159840140231619581743146543088437564226790473257855729537739171097916899239834206720,139984046386112763159840135310581269805393498884143142370773306373106876017729448658078886994137849858⟩)
  | 47 => (10,⟨8,6,10,1426550794417984794687307226412824427958896127,1425855257259569930565358749785370902976405871⟩)
  | 48 => (7,⟨7,7,19,32592575621351777155258083708339223819046742072195580838396489610832423481044303136734576487,32592575621351777354346721545597261398698389946511920493177363764312551467144551832205299730⟩)
  | 49 => (8,⟨8,7,19,17087896287367280557555761426607634363072346118840576664109975972480217967274866656634252531597311,17087896287367280540625263502257537602956980483967678389537049732461098990848474368189387903120925⟩)
  | 50 => (6,⟨6,7,20,2135987035920910082395020871114529741901032522887909274037892880644247482152953018987070169216943,2135987035920910082395020657775683888014334531339716534682536885567692727999051445663771349844224⟩)
  | 51 => (5,⟨5,7,20,2037035976334486086268445688407881195460209502495951043258078973751547121734198952780626935,2037035976334486086268445688408627526345607252413041510330625797191506038368734052259970039⟩)
  | 52 => (6,⟨6,7,21,139984046386112763159840139379894044796028484199270947279659855957697843031380999091557063159332206487,139984046386112763159840136287997956871782284213899930639280417426253419109958495069218871156373733674⟩)
  | 54 => (10,⟨8,7,20,2348542582773833226682560636785150553214617738877609901490968788900652639351776927229152987812993261433257983,2348542582773833226871996108474610745534985497171756281708211369038055861744889991418213884298277372394258103⟩)
  | 55 => (14,⟨11,7,20,2462625387272850799997482685430451700859692972034331914167760753425677722387485053258005595716781930810309337972738,2462625387274130636437693386023255380137669980256404312992843920297227420923188293196703177786255402131590992638720⟩)
  | 60 => (10,⟨2,7,20,2135987035920910082192324621445164948841768555377194492314577431476595218828663190143554134278208,2135987035920910082306052408261801205129829214271001395470717166299244223094263438852019554615296⟩)
  | 62 => (10,⟨1,7,19,118570909127628784191396607785031418400054215604431662796628146861325085753457847,118570891178774690300495545537949006379146764715783061991813484002132667047363400⟩)
  | 66 => (1,⟨1,8,23,71671823472774600155847994408412530153377450887172378288430523774196969200087529903695279527018136354881,71671823347717906014709992355512041784796909478749269076643588798795884798220118534634774848015471641994⟩)
  | 68 => (10,⟨1,8,33,7547924849402878909031742812468771809113427249935995517113155743245328658851561791481040186829947861312033232673073298042875433383728350169301482265378853132577844232192,7547924848767406520062370680524252787033743629287631603465551860731052204590030470165126135721153036316141776018677664472621785651139684229332467174829910132633217531904⟩)
  | 75 => (15,⟨1,7,16,497316767107131779722620356607955869258092797866298080520452481266531738739556124459007,497316362151962945381838832065483166140917642801405765675725843581587612525450846208000⟩)
  | 76 => (13,⟨1,8,32,57586096570152913696853174448014041155095844931078143871585119853829670608039555995513757692182117637599781518462440977157738372544087936181467958166146029075227629,57586096570152913699194043843673612597069413854645688345748109125037108952154580219270817312308129172772298529531652860143529150749461785855913831087801244592373760⟩)
  | _ => (0,⟨0,0,0,0,0⟩)

private def dualCheck (k : ℕ) : Bool :=
  if planY k = none ∧ k ≠ 0 ∧ k ≠ 58 ∧ k ≠ 83 then
    let d := dualColors k
    let R := (sheet k).rows
    decide (d.1 < R.length) && d.2.fits (rootPacket R d.1 4)
  else true

private theorem dualCheck21 : everyIndex dualCheck 21 = true :=
  by decide +kernel
private theorem dualCheck42 : everyIndex dualCheck 42 = true :=
  moreInkChecks (b := 21) dualCheck21 (by decide +kernel)
private theorem dualCheck63 : everyIndex dualCheck 63 = true :=
  moreInkChecks (b := 21) dualCheck42 (by decide +kernel)
private theorem dualCheck84 : everyIndex dualCheck 84 = true :=
  moreInkChecks (b := 21) dualCheck63 (by decide +kernel)

theorem dual_table (k : ℕ) (hk : k < 84) (hn : planY k = none)
    (h0 : k ≠ 0) (h58 : k ≠ 58) (h83 : k ≠ 83) :
    ∃ H : Packet, H.rows = (sheet k).rows ∧ H.Sound ∧ H.Wins ∧
      ∃ u, Focus H u ∧ ∀ i < H.rows.length, i ≠ u → H.mode i ∈ [0,3] := by
  have h := (everyIndex_iff _ _).mp dualCheck84 k hk
  rw [dualCheck,ite_eq_left ⟨hn,h0,h58,h83⟩] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  let u := (dualColors k).1
  let H := rootPacket (sheet k).rows u 4
  have hm : H.mode u = 4 := rootPacket_root h.1
  obtain ⟨hs,hw⟩ := OrbitData.valid h.2
  refine ⟨H,rfl,hs,hw,u,?_,rootPacket_others⟩
  refine ⟨⟨h.1,by simp [hm],by simp [hm]⟩,by simp [hm],?_⟩
  intro i hi hne
  have hi' : H.mode i ∈ [0,3] := rootPacket_others i hi hne
  simp at hi' ⊢
  tauto

end Chroma.Oct
end

/- OctCoat -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V]

def Coat (G : Frame V) (S : Finset V) (c : V → Hue) : Prop :=
  ∀ x ∈ G.verts \ S, c x ∉ (G.nb x).image c ∧ ((G.nb x).image c).card = 2

def Repaint (G : Frame V) (_S : Finset V) (c : V → Hue) (i x : V) (m : ℕ) : Prop :=
  ∃ b : Hue, admits m (c x) b ∧ ∀ u : Hue, u ≠ c x → u ≠ b →
    (insert u (((G.nb x).erase i).image c)).card = 2

structure Ready (G : Frame V) (H : Packet) (S : Finset V)
    (f : ℕ → V) (c : V → Hue) : Prop where
  coat : Coat G S c
  fixed : ∀ i < H.rows.length, H.mode i = 0 → c (f i) = topHue
  change : ∀ i, H.Moves i → ∀ x ∈ G.nb (f i) \ S, Repaint G S c (f i) x (H.mode i)

end Chroma.Oct
end

/- OctIn -/
section
/-! A packet assigns the inside colours and the original coat keeps all
outside colours. A moved port certifies a single change at its outside
neighbour. Fixed ports can share any of the outside neighbours. -/
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {H : Packet}
  {S : Finset V} {f : ℕ → V} {c g : V → Hue} {i : ℕ}

namespace OctIn

private def Good (G : Frame V) (g : V → Hue) (v : V) : Prop :=
  g v ∉ (G.nb v).image g ∧ ((G.nb v).image g).card = 2

private def Safe (G : Frame V) (H : Packet) (S : Finset V)
    (f : ℕ → V) (c g : V → Hue) (i : ℕ) : Prop :=
  g (f i) ≠ c (f i) → ∀ x ∈ G.nb (f i) \ S,
    H.Moves i ∧ g (f i) ≠ c x ∧
      (insert (g (f i)) (((G.nb x).erase (f i)).image c)).card = 2

private def Respond (G : Frame V) (H : Packet) (S : Finset V)
    (f : ℕ → V) (c : V → Hue) (i : ℕ) (a b : Hue) : Prop :=
  ∀ g : V → Hue, (∀ x ∉ S, g x = c x) →
    g (f i) ∉ (G.nb (f i) ∩ S).image g →
    (if H.mode i = 0 then g (f i) = topHue else g (f i) ≠ a ∧ g (f i) ≠ b) →
    (if (typed H.rows i).card = 1 then a ∉ (G.nb (f i) ∩ S).image g
     else (insert a ((G.nb (f i) ∩ S).image g)).card = 2) →
    Good G g (f i) ∧ Safe G H S f c g i

private theorem fixed_finite (h : Ready G H S f c) (hi : i < H.rows.length)
    (h0 : H.mode i = 0) {x : V} (hx : x ∈ G.nb (f i) \ S) : c x ≠ topHue := by
  obtain ⟨he,ho⟩ := mem_sdiff.mp hx
  exact fun e => (h.coat x (mem_sdiff.mpr ⟨G.sub he,ho⟩)).1
    (mem_image.mpr ⟨f i,G.symm he,(h.fixed i hi h0).trans e.symm⟩)

private theorem leaf (h : Ready G H S f c) (hc : G.Cubic)
    (hi : i < H.rows.length) (h0 : H.mode i = 0)
    (h1 : (typed H.rows i).card = 1) (hn : (G.nb (f i) ∩ S).card = 1) :
    ∃ a b : Hue, admits (H.mode i) a b ∧ Respond G H S f c i a b := by
  obtain ⟨y,hy⟩ := card_eq_one.mp hn
  have hy' : y ∈ G.nb (f i) := (mem_inter.mp (show y ∈ G.nb (f i) ∩ S by
    rw [hy]; exact mem_singleton_self _)).1
  have far (v : V) (hv : v ∈ G.nb (f i)) (hne : v ≠ y) : v ∉ S :=
    fun hs => hne (mem_singleton.mp (hy ▸ (mem_inter.mpr ⟨hv,hs⟩ : v ∈ G.nb (f i) ∩ S)))
  have finite (v : V) (hv : v ∈ G.nb (f i)) (hne : v ≠ y) : c v ≠ topHue :=
    fixed_finite h hi h0 (mem_sdiff.mpr ⟨hv,far v hv hne⟩)
  obtain ⟨a,ha,ban⟩ := Frame.sight_ban hc hy' c finite
  refine ⟨a,topHue,by rw [h0]; exact ⟨ha,rfl⟩,?_⟩
  intro g ho hp ht hb
  rw [ite_eq_left h0] at ht
  rw [ite_eq_left h1] at hb
  rw [hy,image_singleton] at hp hb
  have hf : g y ≠ topHue := fun e => hp (mem_singleton.mpr (ht.trans e.symm))
  have hne : g y ≠ a := fun e => hb (mem_singleton.mpr e.symm)
  refine ⟨⟨?_,ban g hf hne (fun v hv hn => ho v (far v hv hn))⟩,
    fun d => (d (ht.trans (h.fixed i hi h0).symm)).elim⟩
  intro e
  obtain ⟨v,hv,eq⟩ := mem_image.mp e
  by_cases he : v = y
  · exact hf ((congrArg g he.symm).trans (eq.trans ht))
  exact finite v hv he ((ho v (far v hv he)).symm.trans (eq.trans ht))

private theorem port (h : Ready G H S f c) (hi : i < H.rows.length)
    (h3 : H.mode i ≠ 3) (h2 : (typed H.rows i).card = 2)
    (hn : (G.nb (f i) \ S).card = 1) :
    ∃ a b : Hue, admits (H.mode i) a b ∧ Respond G H S f c i a b := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hn
  have hx' : x ∈ G.nb (f i) \ S := by rw [hx]; exact mem_singleton_self _
  have rep : ∃ b : Hue, admits (H.mode i) (c x) b ∧
      (H.mode i ≠ 0 → ∀ u : Hue, u ≠ c x → u ≠ b →
        (insert u (((G.nb x).erase (f i)).image c)).card = 2) := by
    by_cases h0 : H.mode i = 0
    · refine ⟨topHue,?_,fun e => (e h0).elim⟩
      rw [h0]
      exact ⟨fixed_finite h hi h0 hx',rfl⟩
    obtain ⟨b,hb,hr⟩ := h.change i ⟨hi,h0,h3⟩ x hx'
    exact ⟨b,hb,fun _ => hr⟩
  obtain ⟨b,hb,hr⟩ := rep
  refine ⟨c x,b,hb,?_⟩
  intro g ho hp ht hv
  rw [ite_eq_right (show (typed H.rows i).card ≠ 1 by omega)] at hv
  have diff : g (f i) ≠ c x := by
    split at ht
    · rename_i h0
      rw [ht]
      exact (fixed_finite h hi h0 hx').symm
    exact ht.1
  constructor
  · have he : G.nb (f i) = insert x (G.nb (f i) ∩ S) := by
      rw [← union_singleton,← hx]
      ext v
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    unfold Good
    rw [he,image_insert,ho x (mem_sdiff.mp hx').2]
    exact ⟨fun e => (mem_insert.mp e).elim diff hp,hv⟩
  intro d v hv'
  have h0 : H.mode i ≠ 0 := by
    intro e
    rw [ite_eq_left e] at ht
    exact d (ht.trans (h.fixed i hi e).symm)
  rw [ite_eq_right h0] at ht
  rw [hx] at hv'
  obtain rfl := mem_singleton.mp hv'
  exact ⟨⟨hi,h0,h3⟩,diff,hr h0 _ ht.1 ht.2⟩

private theorem parameter (h : Ready G H S f c) (hc : G.Cubic)
    (m : (G.restrict S).Models H.rows f) (form : H.Sound)
    (i : ℕ) (hi : i < H.rows.length) (h3 : H.mode i ≠ 3) :
    ∃ a b : Hue, admits (H.mode i) a b ∧ Respond G H S f c i a b := by
  have count := m.far_count hc form.wf hi
  have sizes := form.sizes i hi
  by_cases h1 : (typed H.rows i).card = 1
  · have h0 : H.mode i = 0 := by dsimp only at sizes; omega
    have mem := (mem_inter.mp (m.copy.verts (mem_image_of_mem f (mem_range.mpr hi)))).2
    apply leaf h hc hi h0 h1
    rw [← G.restrict_nb mem,m.nb i hi,m.copy.card hi form.wf,h1]
  have h2 : (typed H.rows i).card = 2 := by dsimp only at sizes; omega
  exact port h hi h3 h2 (by omega)

private theorem outside (h : Ready G H S f c) (sep : Separate G H f S)
    (cover : S = (range H.rows.length).image f) (ho : ∀ v ∉ S, g v = c v)
    (safe : ∀ i < H.rows.length, Safe G H S f c g i)
    {x : V} (hx : x ∈ G.verts \ S) : Good G g x := by
  have old := h.coat x hx
  have out := (mem_sdiff.mp hx).2
  have changed (v : V) (hv : v ∈ G.nb x) (d : g v ≠ c v) :
      ∃ i, f i = v ∧ H.Moves i ∧ g v ≠ c x ∧
        (insert (g v) (((G.nb x).erase v).image c)).card = 2 := by
    have hs : v ∈ S := by_contra fun e => d (ho v e)
    rw [cover] at hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact ⟨i,rfl,safe i (mem_range.mp hi) d x (mem_sdiff.mpr ⟨G.symm hv,out⟩)⟩
  unfold Good
  rw [ho x out]
  by_cases same : ∀ v ∈ G.nb x, g v = c v
  · rw [image_congr same]
    exact old
  push Not at same
  obtain ⟨v,hv,d⟩ := same
  obtain ⟨i,rfl,hi,ne,rep⟩ := changed v hv d
  have rest (w : V) (hw : w ∈ (G.nb x).erase (f i)) : g w = c w := by
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    by_contra hdiff
    obtain ⟨j,rfl,hj,_⟩ := changed w hw hdiff
    exact hne (congrArg f (sep j hj i hi x (mem_sdiff.mpr ⟨G.symm hw,out⟩) (G.symm hv)))
  rw [← insert_erase hv,image_insert,image_congr rest]
  exact ⟨fun e => (mem_insert.mp e).elim ne.symm
    (fun u => old.1 (image_subset_image (erase_subset _ _) u)),rep⟩

end OctIn
open OctIn

theorem Ready.fill (h : Ready G H S f c) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models H.rows f) (form : H.Sound) (sep : Separate G H f S)
    (win : H.Wins) : G.Filled := by
  classical
  choose! a b hab play using parameter h hc m form
  obtain ⟨d,legal,reply⟩ := win a b hab
  let g (v : V) := if v ∈ S then d (Function.invFunOn f (↑(range H.rows.length) : Set ℕ) v)
    else c v
  have cover : S = (range H.rows.length).image f := (G.restrict_verts hs).symm.trans m.verts
  have mem (i : ℕ) (hi : i < H.rows.length) : f i ∈ S := by
    rw [cover]
    exact mem_image_of_mem _ (mem_range.mpr hi)
  have ho (v : V) (hv : v ∉ S) : g v = c v := ite_eq_right hv
  have hin (i : ℕ) (hi : i < H.rows.length) : g (f i) = d i :=
    (ite_eq_left (mem i hi)).trans (congrArg d (m.inj.leftInvOn_invFunOn (mem_range.mpr hi)))
  have inside (i : ℕ) (hi : i < H.rows.length) :
      Good G g (f i) ∧ Safe G H S f c g i := by
    have seen : (G.nb (f i) ∩ S).image g = (typed H.rows i).image d := by
      rw [← G.restrict_nb (mem i hi),m.nb i hi,image_image]
      exact image_congr fun j hj => hin j (mem_range.mp (form.wf i hi hj))
    by_cases h3 : H.mode i = 3
    · have sizes := form.sizes i hi
      have n3 : (typed H.rows i).card = 3 := by dsimp only at sizes; omega
      have all : G.nb (f i) ∩ S = G.nb (f i) := by
        rw [← G.restrict_nb (mem i hi)]
        exact G.restrict_full (by rw [m.nb i hi,m.copy.card hi form.wf,n3])
      rw [all] at seen
      constructor
      · unfold Good
        rw [hin i hi,seen]
        exact ⟨(legal i hi).1,(legal i hi).2 n3⟩
      intro _ x hx
      exact ((mem_sdiff.mp hx).2 (inter_eq_left.mp all (mem_sdiff.mp hx).1)).elim
    apply play i hi h3 g ho
    · rw [hin i hi,seen]
      exact (legal i hi).1
    · rw [hin i hi]
      exact (reply i hi h3).1
    rw [seen]
    exact (reply i hi h3).2
  have ok (v : V) (hv : v ∈ G.verts) : Good G g v := by
    by_cases hvs : v ∈ S
    · rw [cover] at hvs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hvs
      exact (inside i (mem_range.mp hi)).1
    exact outside h sep cover ho (fun i hi => (inside i hi).2) (mem_sdiff.mpr ⟨hv,hvs⟩)
  refine ⟨g,fun x y e he => (ok x (G.src e)).1 (mem_image.mpr ⟨y,e,he.symm⟩),?_⟩
  intro v hv
  rw [ite_eq_left (hc v hv)]
  exact (ok v hv).2

end Chroma.Oct
end

/- OctOut -/
section
/-! Exterior colourings for the octagon packets.  The repeated marks at a
vertex can all be represented by one infinite hue.  At a chosen exit of
an unfilled complement, keep the colour of the parent separate. -/

namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S D : Finset V}
    {x y : V} {q c : V → Hue} {H : Packet} {f : ℕ → V} {i k : ℕ}

/-- Count marks among a specified set of neighbours.  This covers both
the entire neighbourhood and what remains after deleting a parent. -/
private theorem oct_out_image (hx : x ∈ G.verts \ S)
    (lo : (G.restrict (G.verts \ S)).nb x ⊆ D) (hi : D ⊆ G.nb x)
    (out : ∀ v ∉ S, c v = q v) (top : ∀ v ∈ D, v ∈ S → c v = topHue) :
    D.image c = if ((G.restrict (G.verts \ S)).nb x).card = D.card then
      ((G.restrict (G.verts \ S)).nb x).image q
    else insert topHue (((G.restrict (G.verts \ S)).nb x).image q) := by
  let T := (G.restrict (G.verts \ S)).nb x
  have keep (v : V) (hv : v ∈ T) : c v = q v :=
    out v (mem_sdiff.mp (G.restrict_mem.mp hv).2.2).2
  have lost (v : V) (hv : v ∈ D) (hn : v ∉ T) : c v = topHue := by
    apply top v hv
    by_contra h
    exact hn (G.restrict_mem.mpr ⟨hx,hi hv,mem_sdiff.mpr ⟨G.sub (hi hv),h⟩⟩)
  split
  · rename_i he
    have eq := eq_of_subset_of_card_le lo he.ge
    exact (congrArg (fun A : Finset V => A.image c) eq.symm).trans (image_congr keep)
  rename_i he
  obtain ⟨w,hw,hn⟩ := not_subset.mp (show ¬ D ⊆ T from
    fun e => he ((card_le_card lo).antisymm (card_le_card e)))
  ext a
  rw [mem_image,mem_insert,mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    by_cases h : v ∈ T
    · exact .inr ⟨v,h,(keep v h).symm⟩
    exact .inl (lost v hv h)
  rintro (rfl | ⟨v,hv,rfl⟩)
  · exact ⟨w,hw,lost w hw hn⟩
  exact ⟨v,lo hv,keep v hv⟩

private theorem oct_out_local (hc : G.Cubic) (hx : x ∈ G.verts \ S)
    (hp : (G.restrict (G.verts \ S)).Proper q)
    (hl : (G.restrict (G.verts \ S)).Local q x)
    (out : ∀ v ∉ S, c v = q v) (top : ∀ v ∈ G.nb x, v ∈ S → c v = topHue) :
    c x ∉ (G.nb x).image c ∧ ((G.nb x).image c).card = 2 := by
  rw [out x (mem_sdiff.mp hx).2,oct_out_image hx (G.restrict_sub _ x)
    (Subset.refl _) out top,hc x (mem_sdiff.mp hx).1]
  unfold Frame.Local at hl
  split at hl
  · rename_i h
    rw [ite_eq_left h]
    exact ⟨hp.notMem_image x,hl⟩
  rename_i h
  rw [ite_eq_right h]
  exact ⟨fun e => (mem_insert.mp e).elim hl.1 (hp.notMem_image x),hl.2⟩

private theorem oct_parent_sub (hy : y ∈ S) :
    (G.restrict (G.verts \ S)).nb x ⊆ (G.nb x).erase y := by
  intro v hv
  obtain ⟨_,h,hv⟩ := G.restrict_mem.mp hv
  exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hy),h⟩

/-- The parent colour can be varied without altering any other mark. -/
private theorem oct_out_front (hc : G.Cubic) (hx : x ∈ G.verts \ S)
    (hy : y ∈ S) (he : y ∈ G.nb x) (hp : (G.restrict (G.verts \ S)).Proper q)
    (out : ∀ v ∉ S, c v = q v)
    (top : ∀ v ∈ (G.nb x).erase y, v ∈ S → c v = topHue) (u : Hue) :
    (G.restrict (G.verts \ S)).Front q x u ↔
      c x ∉ insert u (((G.nb x).erase y).image c) ∧
      (insert u (((G.nb x).erase y).image c)).card = 2 := by
  have hd : ((G.nb x).erase y).card = 2 := by
    rw [card_erase_of_mem he,hc x (G.src he)]
  rw [out x (mem_sdiff.mp hx).2,oct_out_image hx (oct_parent_sub hy)
    (erase_subset _ _) out top,hd]
  by_cases h : ((G.restrict (G.verts \ S)).nb x).card = 2 <;>
    simp [Frame.Front,h,hp.notMem_image x,and_assoc]

private theorem oct_two_colours : ∀ a p q : Hue, a ≠ p → a ≠ q →
    ∃ b : Hue, a ≠ b ∧ ∀ u : Hue, u ≠ a →
      (({u,p,q} : Finset Hue).card = 2 ↔ u ≠ b) := by decide

/-- Besides the present hue at x there is one further forbidden hue
for y. Neither is the current hue at y. -/
private theorem oct_out_ban (hc : G.Cubic) (coat : Coat G S c) (hx : x ∈ G.nb y \ S) :
    ∃ b : Hue, c x ≠ b ∧ c x ≠ c y ∧ c y ≠ b ∧
      ∀ u : Hue, u ≠ c x → u ≠ b → (insert u (((G.nb x).erase y).image c)).card = 2 := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp hx
  have hy := G.symm he
  obtain ⟨proper,hues⟩ := coat x (mem_sdiff.mpr ⟨G.sub he,hn⟩)
  have neq (v : V) (hv : v ∈ G.nb x) : c x ≠ c v :=
    fun e => proper (mem_image.mpr ⟨v,hv,e.symm⟩)
  have hd : ((G.nb x).erase y).card = 2 := by
    rw [card_erase_of_mem hy,hc x (G.sub he)]
  obtain ⟨v,w,_,hvw⟩ := card_eq_two.mp hd
  have hv := mem_of_mem_erase (show v ∈ (G.nb x).erase y by rw [hvw]; simp)
  have hw := mem_of_mem_erase (show w ∈ (G.nb x).erase y by rw [hvw]; simp)
  obtain ⟨b,hb,hu⟩ := oct_two_colours _ _ _ (neq v hv) (neq w hw)
  rw [← insert_erase hy,hvw,image_insert,image_insert,image_singleton] at hues
  rw [hvw,image_insert,image_singleton]
  exact ⟨b,hb,neq y hy,(hu _ (neq y hy).symm).mp hues,fun u h => (hu u h).mpr⟩

private theorem oct_out_move (hc : G.Cubic) (coat : Coat G S c)
    (hi : H.Moves i) (hm : H.mode i ∈ [0,1,2,3]) (ht : c (f i) = topHue)
    (hx : x ∈ G.nb (f i) \ S) : Repaint G S c (f i) x (H.mode i) := by
  obtain ⟨b,hb,ha,htb,hu⟩ := oct_out_ban hc coat hx
  rw [ht] at ha htb
  refine ⟨b,?_,hu⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h
  · exact (hi.2.1 h).elim
  · rw [h]
    exact ⟨hb,ha,htb.symm⟩
  · rw [h]
    exact hb
  exact (hi.2.2 h).elim

/-- With a marked exterior we can initially paint the entire packet
infinite. The two unused assumptions keep the same interface as the
focused construction. -/
theorem ready_calm (z : G.LongStage) (_hs : S ⊆ G.verts)
    (m : (G.restrict S).Models H.rows f) (_form : H.Sound)
    (ok : Calm H) (he : (G.restrict (G.verts \ S)).Filled) :
    ∃ c, Ready G H S f c := by
  obtain ⟨q,hq⟩ := he
  let c (v : V) := if v ∈ S then topHue else q v
  have ht (i : ℕ) (hi : i < H.rows.length) : c (f i) = topHue :=
    ite_eq_left (m.on_shore hi)
  have coat : Coat G S c := by
    intro x hx
    exact oct_out_local z.cubic hx hq.1 (hq.2 x (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hx⟩))
      (fun _ h => ite_eq_right h) (fun _ _ h => ite_eq_left h)
  exact ⟨c,coat,fun i hi _ => ht i hi,fun i hi _ hx =>
    oct_out_move z.cubic coat hi (ok i hi.1) (ht i hi.1) hx⟩

/-- Use the only exterior neighbour of the focused port as a root.
If both forbidden hues at this root were finite, changing its parent
to the infinite hue would fill the exterior. -/
theorem ready_focus (z : G.LongStage) (hs : S ⊆ G.verts)
    (m : (G.restrict S).Models H.rows f) (form : H.Sound)
    (hk : Focus H k) (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) : ∃ c, Ready G H S f c := by
  have hks := m.on_shore hk.1.1
  have hd : (typed H.rows k).card = 2 := by
    rcases form.sizes k hk.1.1 with h|h|h
    · exact (hk.1.2.2 h.1).elim
    · exact (hk.1.2.1 h.1).elim
    exact h.2.2
  have hn := m.far_count z.cubic form.wf hk.1.1
  obtain ⟨r,hr⟩ := card_eq_one.mp (show (G.nb (f k) \ S).card = 1 by omega)
  have er : r ∈ G.nb (f k) \ S := by rw [hr]; exact mem_singleton_self _
  obtain ⟨e,ns⟩ := mem_sdiff.mp er
  have tr : r ∈ G.verts \ S := mem_sdiff.mpr ⟨G.sub e,ns⟩
  have dr : ((G.restrict (G.verts \ S)).nb r).card ≤ 2 := by
    apply (card_le_card (oct_parent_sub hks)).trans
    rw [card_erase_of_mem (G.symm e),z.cubic _ (G.sub e)]
  have small : G.verts \ S ⊂ G.verts :=
    ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hs hks))).2 hks⟩
  obtain ⟨q,t,_,hq⟩ := hl.liveAll_of_blocks (z.shade small).live r
    (mem_inter.mpr ⟨G.sub e,tr⟩) dr
  let c (v : V) := if v ∈ S then if v = f k then t else topHue else q v
  have out (v : V) (hv : v ∉ S) : c v = q v := ite_eq_right hv
  have top (v : V) (hv : v ∈ S) (hne : v ≠ f k) : c v = topHue := by
    simp [c,hv,hne]
  have ht (i : ℕ) (hi : i < H.rows.length) (hne : i ≠ k) : c (f i) = topHue :=
    top _ (m.on_shore hi) (fun e => hne (m.inj (mem_range.mpr hi) (mem_range.mpr hk.1.1) e))
  have front := oct_out_front z.cubic tr hks (G.symm e) hq.1 out
    (fun v hv h => top v h (mem_erase.mp hv).1)
  have coat : Coat G S c := by
    intro x hx
    by_cases he : x = r
    · subst x
      have eq : (G.nb r).image c = insert t (((G.nb r).erase (f k)).image c) := by
        have hck : c (f k) = t := by simp [c,hks]
        rw [← hck,← image_insert,insert_erase (G.symm e)]
      rw [eq]
      exact (front t).mp hq.2.1
    refine oct_out_local z.cubic hx hq.1
      (hq.2.2 x (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hx⟩) he) out ?_
    intro v hv h
    apply top v h
    rintro rfl
    have hm : x ∈ G.nb (f k) \ S := mem_sdiff.mpr ⟨G.symm hv,(mem_sdiff.mp hx).2⟩
    exact he (mem_singleton.mp (hr ▸ hm))
  refine ⟨c,coat,fun i hi h => ht i hi (fun e => hk.1.2.1 (e ▸ h)),?_⟩
  intro i hi x hx
  by_cases h : i = k
  · subst i
    have he : x = r := mem_singleton.mp (hr ▸ hx)
    subst x
    obtain ⟨b,hab,_,_,work⟩ := oct_out_ban z.cubic coat er
    refine ⟨b,?_,work⟩
    have mode := hk.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mode
    rcases mode with h|h
    · rw [h]
      exact hab
    rw [h]
    refine ⟨hab,?_⟩
    by_contra hf
    have ha : c r ≠ topHue := fun eq => hf (.inl eq)
    have hf' : b ≠ topHue := fun eq => hf (.inr eq)
    have fr : (G.restrict (G.verts \ S)).Front q r topHue := by
      refine (front topHue).mpr ⟨?_,work _ ha.symm hf'.symm⟩
      intro hmem
      rcases mem_insert.mp hmem with h|h
      · exact ha h
      exact (coat r tr).1 (image_mono c (erase_subset _ _) h)
    have rooted : (G.restrict (G.verts \ S)).Rooted q r topHue := ⟨hq.1,fr,hq.2.2⟩
    exact hb ⟨q,rooted.marked_top dr⟩
  exact oct_out_move z.cubic coat hi (hk.2.2 i hi.1 h) (ht i hi.1 h) hx

end Chroma.Oct
end

/- BandEnds -/
section
namespace Chroma.Frame
open Finset Space
variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {d : ℕ → ℕ} {v : ℕ → V} {k n : ℕ}

theorem InBand.reached (h : G.InBand ((range n).image v) S) (c : G.Circuit n v)
    (sub : (range n).image v ⊆ S) (hf : G.NoEvenBelow n) (hs : B ⊆ G.verts \ S) :
    G.Reached S B n := by
  obtain ⟨a,q⟩ := h.ascent c sub
  refine ⟨a,q.bounds,?_⟩
  intro u _ x hx w _ y hy ne t p
  obtain ⟨hu,xs⟩ := mem_inter.mp hx
  obtain ⟨hw,ys⟩ := mem_inter.mp hy
  have sep : ∀ z ∈ B, z ∉ S := fun _ hz => (mem_sdiff.mp (hs hz)).2
  exact q.spaced c sub hf p xs ys (G.symm hu) (G.symm hw) ne
    (fun e => sep _ e xs) (fun e => sep _ e ys) (fun _ hz ht => (sep _ hz ht).elim)

private theorem two_ranks {a b : Tag} (hn : 14 ≤ n) (he : n % 2 = 0) (ha : RangeOK n a)
    (hb : RangeOK n b) (hs : Spaced n a b 0) :
    (a.root + a.height) % 2 ≠ (b.root + b.height) % 2 := by
  have hc := arcGap_mod he ha.1 hb.1
  have hmax : 2*arcGap n a.root b.root ≤ n := by unfold arcGap; omega
  unfold RangeOK at ha hb
  unfold Spaced at hs
  omega

theorem EndShore.not_one (h : G.EndShore S B k) (hc : G.Cubic) (hr : G.Reached S B n)
    (hn : 14 ≤ n) (he : n % 2 = 0) : (G.restrict B).verts.card ≠ 1 := by
  intro h1
  rw [G.restrict_verts (h.sub.trans sdiff_subset)] at h1
  obtain ⟨u,hu⟩ := card_eq_one.mp h1
  have ub : u ∈ B := by rw [hu]; simp
  have out (z : V) (hz : z ∈ G.nb u) : z ∈ S :=
    h.outside _ ub z hz (by rw [hu,mem_singleton]; exact (G.ne hz).symm)
  obtain ⟨a,bounds,step⟩ := hr
  have h0 : G.TrailIn B u u 0 :=
    ⟨fun _ => u,rfl,rfl,fun _ _ => ub,by intro i hi j hj; omega,fun _ hi => by omega⟩
  have pair (x : V) (hx : x ∈ G.nb u) (y : V) (hy : y ∈ G.nb u) (ne : x ≠ y) :=
    two_ranks hn he (bounds x (out x hx)) (bounds y (out y hy))
      (step u ub x (mem_inter.mpr ⟨hx,out x hx⟩) u ub y (mem_inter.mpr ⟨hy,out y hy⟩) (.inr ne) 0 h0)
  obtain ⟨x,y,z,hxy,hxz,hyz,e⟩ := card_eq_three.mp (hc u (mem_sdiff.mp (h.sub ub)).1)
  have hx : x ∈ G.nb u := by rw [e]; simp
  have hy : y ∈ G.nb u := by rw [e]; simp
  have hz : z ∈ G.nb u := by rw [e]; simp
  have := pair x hx y hy hxy
  have := pair x hx z hz hxz
  have := pair y hy z hz hyz
  omega

theorem EndShore.not_ring (h : G.EndShore S B 5) (hc : G.Cubic) (hr : G.Reached S B n)
    (hn : 14 ≤ n) (he : n % 2 = 0) (ht : ¬ G.HasCircuit 3) (hk : k ≤ 1)
    (p : (G.restrict B).CoveredRing T 5 k) : False := by
  obtain ⟨m,u,w,ho,hs,cm,_,hm⟩ := p
  have size := cm.size
  have h3 : m ≠ 3 := by
    intro eq
    subst m
    exact ht (HasCircuit.lift_restrict (show (G.restrict B).HasCircuit 3 from ⟨u,cm⟩))
  obtain ⟨_,rfl⟩ := ho
  have h5 : (G.restrict B).Circuit 5 u := (by convert cm using 1; omega)
  obtain ⟨_,_,tr,ha⟩ := h.trace_ring hc hr h5 (hm.trim (by omega))
  exact tr.no_ring hn he ha

theorem EndShore.impossible_far (h : G.EndShore S B 5) (hc : G.Cubic) (hr : G.Reached S B n)
    (hn : 14 ≤ n) (he : n % 2 = 0) (ht : ¬ G.HasCircuit 3) : False := by
  rcases h.shape with h1|hm|⟨_,hu⟩|⟨_,_,hu,_,_⟩
  · exact h.not_one hc hr hn he h1
  · obtain ⟨_,_,tr⟩ := h.trace_window hc hr hm
    exact tr.no_five hn he
  · exact h.not_ring hc hr hn he ht (by decide) hu
  exact h.not_ring hc hr hn he ht (by decide) hu

theorem LongStage.far (h : G.LongStage) (hn : 14 ≤ n) (he : n % 2 = 0)
    (ht : ¬ G.HasCircuit 3) (hf : G.NoEvenBelow n)
    (c : G.Circuit n v) (hd : Tiled n d) (hp : G.FitsEars n v d) : False := by
  obtain ⟨S,T,t⟩ := h.tile_spec ht (by omega) he c hd hp
  obtain ⟨B,hb⟩ := h.lamp_end t.patch t.linked t.contains hf (by omega : 5 ≤ n - 2)
  exact hb.impossible_far h.cubic (t.band.reached c t.cycle hf hb.sub) hn he ht

end Chroma.Frame
end

/- BandBound -/
section
namespace Chroma.Frame
open Finset Space

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}

theorem LongStage.not_over_twenty (h : G.LongStage) (ht : ¬ G.HasCircuit 3)
    (hn : 22 ≤ n) (he : n % 2 = 0) (hc : G.HasCircuit n) (hf : G.NoEvenBelow n) : False := by
  obtain ⟨v,c⟩ := hc
  obtain ⟨d,hd,hp⟩ := (c.ear_rules h (by omega) he ht hf).large_tiling hn he
  exact h.far (by omega) he ht hf c hd (fun i j t hl u => hp i j t ⟨hl,u⟩)

theorem LongStage.first_range (h : G.LongStage) (ht : ¬ G.HasCircuit 3) :
    ∃ n, 8 ≤ n ∧ n ≤ 20 ∧ n % 2 = 0 ∧ G.HasCircuit n ∧ G.NoEvenBelow n := by
  obtain ⟨n,hn,he,hc,hf⟩ := h.shortest
  have hle : n ≤ 20 := by
    by_contra! hb
    exact h.not_over_twenty ht (by omega) he hc hf
  exact ⟨n,hn,hle,he,hc,hf⟩

theorem LongStage.template (h : G.LongStage) (ht : ¬ G.HasCircuit 3)
    (hn : 12 ≤ n) (he : n % 2 = 0) (hc : G.HasCircuit n) (hf : G.NoEvenBelow n) :
    ∃ z, G.Circuit n z ∧ EarRules n (G.ears n z) ∧ (n = 12 → GoodTwelve (G.ears n z)) ∧
      ∀ d, Tiled n d → Works (G.ears n z) d → n = 12 := by
  obtain ⟨_,c⟩ := hc
  obtain ⟨z,cz,hz,h12⟩ := c.choose_ears h hn he ht hf
  refine ⟨z,cz,hz,h12,?_⟩
  intro d hd hp
  by_contra hne
  exact h.far (by omega) he ht hf cz hd (fun i j t hl u => hp i j t ⟨hl,u⟩)

end Chroma.Frame
end
