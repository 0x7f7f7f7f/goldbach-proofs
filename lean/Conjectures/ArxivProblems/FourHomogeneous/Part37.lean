import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part09
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part34

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OpenColumns -/
section
/-! A column packs one incidence vector per label. The sweep checks that
every reordering of the labels occurs at some bit position. -/
namespace Chroma.Short.Opened

def full (d : ℕ) := (1 <<< d) - 1

theorem full_bit (d j : ℕ) : (full d).testBit j = true ↔ j < d := by
  simp only [full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private def others (d c r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (bif k == r then 0 else c >>> (d*k)) ||| others d c r k

private def select (d c r : ℕ) :=
  (c >>> (d*r)) &&& (full d ^^^ others d c r 4)

private theorem other_bit {d c r n j k : ℕ} (hk : k < n) (hr : k ≠ r)
    (hb : c.testBit (d*k+j) = true) : (others d c r n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [others,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h | h
    · subst n
      left
      simpa [hr,Nat.testBit_shiftRight] using hb
    exact .inr (ih h)

private theorem select_bit {d c r j k : ℕ} (hj : j < d) (hk : k < 4)
    (h : (select d c r).testBit j = true) : c.testBit (d*k+j) = true ↔ k = r := by
  rw [select,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,Nat.testBit_xor,
    (full_bit _ _).mpr hj,Bool.true_xor,Bool.not_eq_true'] at h
  constructor
  · intro hb
    by_contra hn
    exact Bool.false_ne_true (h.2.symm.trans (other_bit hk hn hb))
  rintro rfl
  exact h.1

def sweep (d : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], l, m => l.isEmpty && (m &&& full d) != 0
  | c :: cs, l, m => !l.isEmpty && l.eraseDups.all fun r =>
      sweep d cs (l.erase r) (m &&& select d c r)

def hueMask (f : ℕ → ℕ) (v : ℕ) : List ℕ → List ℕ → ℕ
  | c :: cs, i :: is => (bif f i == v then c else 0) ||| hueMask f v cs is
  | _, _ => 0

def Index (d j : ℕ) (C R : List ℕ) (A : List (ℕ × ℕ)) : Prop :=
  ∀ (f : ℕ → ℕ) (v k : ℕ), k < 4 →
    ((hueMask f v C R).testBit (d*k+j) = true ↔ ∃ i, (i,k) ∈ A ∧ f i = v)

theorem sweep_ok {d : ℕ} {C R l : List ℕ} {m : ℕ} {A : List (ℕ × ℕ)}
    (h : sweep d C l m = true) (hr : (A.map Prod.fst).Perm R)
    (hl : (A.map Prod.snd).Perm l) :
    ∃ j < d, m.testBit j = true ∧ Index d j C R A := by
  induction C generalizing R l m A with
  | nil =>
    simp only [sweep,Bool.and_eq_true,List.isEmpty_iff,bne_iff_ne] at h
    obtain ⟨rfl,hm⟩ := h
    have he : A = [] := by simpa using hl.length_eq
    subst A
    have he : R = [] := by simpa using hr.length_eq.symm
    subst R
    obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero hm
    rw [Nat.testBit_and,Bool.and_eq_true,full_bit] at hj
    exact ⟨j,hj.2,hj.1,by simp [Index,hueMask]⟩
  | cons c cs ih =>
    rw [sweep,Bool.and_eq_true] at h
    cases R with
    | nil =>
      have he : A = [] := by simpa using hr.length_eq
      have hh : l = [] := by simpa [he] using hl.length_eq.symm
      simp [hh] at h
    | cons i is =>
      obtain ⟨⟨x,r⟩,hx,rfl⟩ := List.mem_map.mp (hr.symm.subset List.mem_cons_self)
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hx
      have hp : (s ++ (x,r) :: t).Perm ((x,r) :: (s ++ t)) := List.perm_middle
      have h₁ := ((hp.map Prod.fst).symm.trans hr).cons_inv
      have h₂ : (r :: (s ++ t).map Prod.snd).Perm l := (hp.map Prod.snd).symm.trans hl
      have h₃ := List.all_eq_true.mp h.2 r
        (List.mem_eraseDups.mpr (h₂.subset List.mem_cons_self))
      obtain ⟨j,hj,hm,ht⟩ := ih h₃ h₁ (by simpa using h₂.erase r)
      rw [Nat.testBit_and,Bool.and_eq_true] at hm
      refine ⟨j,hj,hm.1,?_⟩
      intro f v k hk
      rw [hueMask,Nat.testBit_or,Bool.or_eq_true,ht _ _ _ hk]
      have hc := select_bit hj hk hm.2
      by_cases he : f x = v
      · simp [he,hc,hp.mem_iff,or_and_right,exists_or]
      simp [he,hp.mem_iff,or_and_right,exists_or]

theorem index_of_sweep {d : ℕ} {C R l : List ℕ} {A : List (ℕ × ℕ)}
    (h : sweep d C l (full d) = true) (hr : (A.map Prod.fst).Perm R)
    (hl : A.map Prod.snd = l) : ∃ j < d, Index d j C R A := by
  obtain ⟨j,hj,_,hi⟩ := sweep_ok h hr (hl ▸ List.Perm.refl _)
  exact ⟨j,hj,hi⟩

end Chroma.Short.Opened
end

/- OpenMatrix -/
section
namespace Chroma.Short.Opened

def col9 : List ℕ := [
394084245522141626953485431836389151728191722497516426296069573016147538607780371237044459997577475999661288929083133413836876706277425552079989554635077950136066568238361154696796501181151023490305596772165018419446997327941039536285871370051740751610240146123147534721998408260073411399860226833803863752376407984722924633140036301329700311935118751519632564796090514521455776914978266897890274988612991821314723672574922983534105645620362460022831274931999667155346051810986317175990534907560103946161511552533901519860640359367520993810604068815816714896691124225303579084375471806217428830360242521098361738575811488907957621127944258982007374073815623679608258651110040943494699692178221836927396053594217062160329314671713415623173016771743109584257023,
394084245155122072798406131364355539450470526337617450482972458817827634199442145838984864002560181518569680300314804169178744568077788865140224009339213673428083429304071921445020747147039392890304312927895756733210297104405793534904107709580697781316743159439357956468707267698072966235406974434360766736132683322318856375260167843544204451366862257451298201959000973750290442558720245914585527281499200867341810580479658790991031934701814959992116276776790229409626841397881056348055083670623380986694010545352320445348614800523939096294954935596545323689897377821556609121360497899985951774478451920360815831213368509269822158407154305398405334239417764273967406300938425987466009362518673757224129316424479497443758459763417940509273236393379087058468864,
366929949771740658382952806150613300528301446843765140125401939889589262574917161215408681133551992835918321621396443104363930715067894564516340562551098334676737975225141816533829887939451704008006134406996792981405380025554815641444782917868244409403071684679694192171856010727500821580511974987829655372609105987496225181778709489131811468761939931647383121808636679078189072294646284431686515025528062235581213329516551283716571772781265306369227588706499566485283426295602292431929294633445992884089718854824621114054480421934797494932251444687312413247456663407614181271778841852442094631959649595348850345069820395186386758769477348170698625213432120474823620181461977518365421479207395026368728555395866116239580038087856214212277309127262208,
78425369679007958277694504317787267341372900027382195511323385113526853804433081917692159250071158197889570756445476658692058837675207410262611228945387805574127949806238670388316777036617794139441424813579718184942451309338656469044783134888469542519761612022767130989987657988454607635433031543174853976358405189330745292474028138905395463737382877341476616014841793145097798881237712484052703958155163156021994947565632292135913308466178862199429447000949942222391811875290034684218320632548056095628962255467840037628912402785764539663946729331620472676081109910387269443867653560418571961421606967340896192969937201705887040567696346736292946096955630504563057976720209441116368939228028187622883296378931110296452650298428189889045043609600,
8488175647111744239763474472637174882352651586712135975322580745157997367361038426175737791580579593663862241178356291992427920095874105910292526822754014025145414721409712757174756118419001636758795710955769031743692760087235857370043349182742859265078707608982992508816186760556699297089005855524503304985654787961743165452582751179522242648004330318016689478431619441829463745924594099471430431379670560442400529617731323270804751949872128025458618383636038708309590877286919426239111885765592028034643982773209326656755463029797899378991876477349745680856856141647308543058602018208823892710649069051513854308233622173391789980726939583885114987740800518609503678916547554183953858034854353319534116078207608913338045715787334364517208424448,
1793892008348257708898765544980792915869288014544904081984436620931800096306252534342102061008276320760845810141759985113805976618762097586803236070710274212915686093940811439333487163939889728278771393321041881951281464892456586516830315796750102388731867937984881613353768949361901389116627359499368452611987532722290904495982169067484680970901406616692636099991414194030817498259034567479177144361127540425461956650086642681546189065371932213261905734043327766485533356476976302621021023349001987012016759767855338857683688907399479641707009875295520440596514286201587942067858592627827444848614415512736105216152862344441502086370589295926284157880524162777385196032178634147470644178909484488211830543738925571939265919075155493391349841920,
896946004174128854449382772490396457934644007272452040992218310525828914371689215452061227154594905497600928187919148884475449930748908407517355318858015748898361546749410305219964607013799485170767190575024166981831285920715242491202168645515541558407490690013239398458764470117693754388415174930566191478733631174169660709514679709487465288510389142125419465377493686411567212060957095604135595974806875175314353717053721604125488485256103910171994615204897320451729803180215617437982688275727660887101572801050067773240674904414849595478944848744207415896010442145916389857513828741932845649317244376650156258836055312054330546504743015002881144926965988182990045659143356043809646273389571990323044916683708093959460637000987365897366667264]

theorem col9_ok : sweep 630 col9 [0, 1, 1, 2, 2, 3, 3] (full 630) = true := by decide +kernel

def col10 : List ℕ := [
72057559678189695,
72055428837547905,
71989389152215170,
70999793794294020,
64101388074107400,
43760283449590800,
24470172350875680,
12911547817005120]

theorem col10_ok : sweep 28 col10 [0, 0, 1, 1, 1, 1, 1, 1] (full 28) = true := by decide +kernel

end Chroma.Short.Opened
end

/- OpenCheck -/
section
namespace Chroma.Short.Opened
open Finset OS

def rest (W : Table) (a b : ℕ) :=
  (((List.range W.length).flatMap fun i => List.replicate
    (3 - (W[i]?.getD []).length) i).erase a).erase b

theorem rest_eq {W : Table} (h : checksTable W = true) (a b : ℕ) :
    rest W a b = openRest W a b := by
  simp only [rest,openRest,slots,typed,List.toFinset_card_of_nodup ((table_ok h).2 _)]

private def chip (c x y z : ℕ) : Bool :=
  c != x && c != y && c != z && mixB x y z

private def socket (a b i : ℕ) := bif i == a || i == b then 0 else 3

private def row (a b w i : ℕ) : List ℕ → Bool
  | [x] => chip (bitPair w i) (bitPair w x) (socket a b i) 3
  | [x,y] => chip (bitPair w i) (bitPair w x) (bitPair w y) (socket a b i)
  | [x,y,z] => i != a && i != b &&
      chip (bitPair w i) (bitPair w x) (bitPair w y) (bitPair w z)
  | _ => false

def word (W : Table) (a b w : ℕ) : Bool :=
  bitPair w a != 0 && bitPair w b != 0 && mixB 1 (bitPair w a) (bitPair w b) &&
    (rest W a b).all (fun v => bitPair w v != 3) && PaintTest.rows (row a b w) 0 W

private theorem chip_ok {c x y z : Hue} (h : chip c.val x.val y.val z.val = true) :
    c ∉ ({x,y,z} : Finset Hue) ∧ ({x,y,z} : Finset Hue).card = 2 := by
  simp only [chip,Bool.and_eq_true,bne_iff_ne,mixB_iff] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  exact ⟨by simp [show c ≠ x from fun e => h₁ (e ▸ rfl),
    show c ≠ y from fun e => h₂ (e ▸ rfl),show c ≠ z from fun e => h₃ (e ▸ rfl)],h₄⟩

private theorem row_ok {a b w i : ℕ} {r : List ℕ} (hd : r.Nodup)
    (h : row a b w i r = true) :
    let E := (if i = a ∨ i = b then ({0} : Finset Hue) else ∅) ∪
      (if r.toFinset.card + (if i = a ∨ i = b then 1 else 0) < 3
       then {topHue} else ∅)
    let F := r.toFinset.image (pickHue w)
    pickHue w i ∉ F ∪ E ∧ (F ∪ E).card = 2 := by
  dsimp
  rw [List.toFinset_card_of_nodup hd]
  match r with
  | [x] =>
    by_cases he : i = a ∨ i = b
    · have hs : socket a b i = 0 := by simp [socket,he]
      rw [row,hs] at h
      have ht := chip_ok (c := pickHue w i) (x := pickHue w x)
        (y := 0) (z := topHue) h
      rw [insert_comm] at ht
      simpa [he] using ht
    have hs : socket a b i = 3 := by simp [socket,he]
    rw [row,hs] at h
    simpa [he] using chip_ok (c := pickHue w i) (x := pickHue w x)
      (y := topHue) (z := topHue) h
  | [x,y] =>
    by_cases he : i = a ∨ i = b
    · have hs : socket a b i = 0 := by simp [socket,he]
      rw [row,hs] at h
      simpa [he] using chip_ok (c := pickHue w i) (x := pickHue w x)
        (y := pickHue w y) (z := 0) h
    have hs : socket a b i = 3 := by simp [socket,he]
    rw [row,hs] at h
    simpa [he] using chip_ok (c := pickHue w i) (x := pickHue w x)
      (y := pickHue w y) (z := topHue) h
  | [x,y,z] =>
    simp only [row,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨ha,hb⟩,hc⟩ := h
    simpa [ha,hb] using chip_ok (c := pickHue w i) (x := pickHue w x)
      (y := pickHue w y) (z := pickHue w z) hc
  | [] => simp [row] at h
  | _ :: _ :: _ :: _ :: _ => simp [row] at h

theorem word_ok {W : Table} {a b w : ℕ} (hw : checksTable W = true)
    (h : word W a b w = true) : WLit W a b (pickHue w) := by
  simp only [word,Bool.and_eq_true,bne_iff_ne,rest_eq hw,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hr⟩,hp⟩,hf⟩,ha⟩ := h
  have marks (i : ℕ) (hi : i < W.length) :
      pickHue w i ∉ (typed W i).image (pickHue w) ∪ openHues W a b i ∧
      ((typed W i).image (pickHue w) ∪ openHues W a b i).card = 2 := by
    have hs := PaintTest.rows_sound ha i hi
    rw [Nat.zero_add] at hs
    exact row_ok ((table_ok hw).2 i) hs
  refine ⟨fun i hi => ⟨fun hm => (marks i hi).1 (mem_union_left _ hm),?_⟩,
    fun i hi => ⟨fun hm => (marks i hi).1 (mem_union_right _ hm),(marks i hi).2⟩,
    (mixB_iff 1 _ _).mp hp,fun e => hl (congrArg Fin.val e),
    fun e => hr (congrArg Fin.val e),fun i hi e => hf i hi (congrArg Fin.val e)⟩
  intro h3
  have hn : ¬ (i = a ∨ i = b) := by
    have hs := PaintTest.rows_sound ha i hi
    rw [Nat.zero_add] at hs
    rw [typed,List.toFinset_card_of_nodup ((table_ok hw).2 _)] at h3
    generalize (W[i]?.getD []) = r at h3 hs
    match r with
    | [_,_,_] =>
      simp only [row,Bool.and_eq_true,bne_iff_ne] at hs
      exact not_or.mpr hs.1
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at h3
  simpa [openHues,hn,h3] using (marks i hi).2

end Chroma.Short.Opened
end

/- OpenInk -/
section
namespace Chroma.Short.Opened

/-- The three coordinates record the presence of the three finite colours. -/
structure Ink (α : Type) where
  z : α
  o : α
  t : α
  deriving DecidableEq

def Ink.read (I : Ink ℕ) (j : ℕ) : Ink Bool :=
  ⟨I.z.testBit j,I.o.testBit j,I.t.testBit j⟩

def single (x : ℕ) : Ink Bool := ⟨x == 0,x == 1,x == 2⟩

def double (x y : ℕ) : Ink Bool :=
  ⟨x == 0 || y == 0,x == 1 || y == 1,x == 2 || y == 2⟩

/-- Two different colours prescribe the negative of the missing colour.
If just one colour occurs, the result is its double. -/
def pair (d : ℕ) (I : Ink ℕ) : Ink ℕ :=
  let only (x y z : ℕ) := (y &&& z) ||| (x &&& (full d ^^^ (y ||| z)))
  ⟨only I.z I.o I.t,only I.t I.z I.o,only I.o I.z I.t⟩

private def pairB (I : Ink Bool) : Ink Bool :=
  let only (x y z : Bool) := (y && z) || (x && !(y || z))
  ⟨only I.z I.o I.t,only I.t I.z I.o,only I.o I.z I.t⟩

private theorem pairB_ok : ∀ x y : Fin 3,
    pairB (double x.val y.val) = single ((x.val + y.val) % 3) := by
  decide +kernel

theorem read_pair {d j x y : ℕ} {I : Ink ℕ} (hj : j < d) (hx : x < 3) (hy : y < 3)
    (h : I.read j = double x y) : (pair d I).read j = single ((x+y) % 3) := by
  have he : (pair d I).read j = pairB (I.read j) := by
    simp only [pair,Ink.read,pairB,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      (full_bit d j).mpr hj,Bool.true_xor]
  rw [he,h]
  exact pairB_ok ⟨x,hx⟩ ⟨y,hy⟩

def seen (d : ℕ) (C R : List ℕ) (f : ℕ → ℕ) (k : ℕ) : Ink ℕ :=
  ⟨hueMask f 0 C R >>> (d*k),hueMask f 1 C R >>> (d*k),hueMask f 2 C R >>> (d*k)⟩

def observed (A : List (ℕ × ℕ)) (f : ℕ → ℕ) (k : ℕ) : Ink Bool :=
  let has (v : ℕ) := A.any (fun p => p.2 == k && f p.1 == v)
  ⟨has 0,has 1,has 2⟩

theorem read_seen {d j k : ℕ} {C R : List ℕ} {A : List (ℕ × ℕ)}
    (h : Index d j C R A) (hk : k < 4) (f : ℕ → ℕ) :
    (seen d C R f k).read j = observed A f k := by
  have eq (x : ℕ) : (hueMask f x C R).testBit (d*k+j) =
      A.any (fun p => p.2 == k && f p.1 == x) := by
    rw [Bool.eq_iff_iff,h _ _ _ hk,List.any_eq_true]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨(i,k),hi,by simp [he]⟩
    rintro ⟨⟨i,s⟩,hi,he⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    exact ⟨i,he.1 ▸ hi,he.2⟩
  simp only [Ink.read,seen,Nat.testBit_shiftRight,eq,observed]

def Ink.get {α : Type} (I : Ink α) (v : ℕ) (fallback : α) : α :=
  match v with
  | 0 => I.z
  | 1 => I.o
  | 2 => I.t
  | _ => fallback

theorem read_get (I : Ink ℕ) (v j : ℕ) :
    (I.get v 0).testBit j = (I.read j).get v false := by
  match v with
  | 0 | 1 | 2 => rfl
  | _+3 => simp [Ink.get]

theorem observed_get {A : List (ℕ × ℕ)} {f : ℕ → ℕ} {k i : ℕ}
    (hi : (i,k) ∈ A) (h : f i < 3) : (observed A f k).get (f i) false = true := by
  have aux (x : ℕ) (hx : f i = x) : A.any (fun p => p.2 == k && f p.1 == x) = true :=
    List.any_eq_true.mpr ⟨(i,k),hi,by simp [hx]⟩
  rcases (show f i = 0 ∨ f i = 1 ∨ f i = 2 by omega) with h' | h' | h' <;>
    rw [h'] <;> exact aux _ h'

end Chroma.Short.Opened
end

/- OpenSigned -/
section
namespace Chroma.Short.Opened

def unite {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: t => f x ||| unite f t

theorem unite_iff {α : Type} {f : α → ℕ} {l : List α} {j : ℕ} :
    (unite f l).testBit j = true ↔ ∃ x ∈ l, (f x).testBit j = true := by
  induction l with
  | nil => simp [unite]
  | cons a t ih => simp [unite,Nat.testBit_or,ih]

theorem hit {α : Type} {f : α → ℕ} {l : List α} {d j : ℕ} (hj : j < d)
    (h : full d &&& unite f l = full d) :
    ∃ x ∈ l, (f x).testBit j = true := by
  have hb : (full d &&& unite f l).testBit j = true := by rw [h,full_bit]; exact hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hb
  exact unite_iff.mp hb.2

theorem finite_bit {W : Table} {a b i u : ℕ} (h : WLit W a b (pickHue u))
    (hi : i ∈ openRest W a b) : bitPair u i < 3 := by
  have he : (pickHue u i).val ≠ 3 := fun e => h.finite i hi (Fin.ext e)
  change (pickHue u i).val < 3
  omega

/-- The selected pair is labelled zero. All six other slots are labelled one. -/
private def awake (R : List ℕ) (u : ℕ) :=
  let I := pair 28 (seen 28 col10 R (bitPair u) 0)
  I.o ||| I.t

private def flat (I : Ink ℕ) : ℕ :=
  full 28 ^^^ ((I.z &&& I.o) ||| (I.t &&& (I.z ||| I.o)))

private def difference (u v i : ℕ) := (bitPair u i + bitPair v i) % 3

private def trial (R : List ℕ) (u v : ℕ) := awake R u &&& awake R v &&&
  flat (seen 28 col10 R (difference u v) 1)

private def labels (f g h i j k l m : ℕ) : List (ℕ × ℕ) :=
  [(f,0),(g,0),(h,1),(i,1),(j,1),(k,1),(l,1),(m,1)]

private theorem flatB : ∀ z o t : Bool, ∀ a b : Fin 3,
    !(z && o || t && (z || o)) = true →
    (Ink.mk z o t).get a.val false = true →
    (Ink.mk z o t).get b.val false = true → a.val = b.val := by
  decide +kernel

variable {W : Table} {a b f g h i j k l m p u v : ℕ}

private theorem awake_ok (hp : p < 28)
    (ind : Index 28 p col10 (openRest W a b) (labels f g h i j k l m))
    (hu : WLit W a b (pickHue u)) (hf : f ∈ openRest W a b) (hg : g ∈ openRest W a b)
    (ha : (awake (openRest W a b) u).testBit p = true) :
    (bitPair u f + bitPair u g) % 3 ≠ 0 := by
  let I := seen 28 col10 (openRest W a b) (bitPair u) 0
  have hs : I.read p = double (bitPair u f) (bitPair u g) := by
    rw [show I = _ from rfl,read_seen ind (by decide : 0 < 4)]
    simp [observed,labels,double]
  have hr := read_pair hp (finite_bit hu hf) (finite_bit hu hg) hs
  intro he
  rw [he] at hr
  change ((pair 28 I).o ||| (pair 28 I).t).testBit p = true at ha
  rw [Nat.testBit_or] at ha
  change ((Ink.read (pair 28 I) p).o || (Ink.read (pair 28 I) p).t) = true at ha
  simp [hr,single] at ha

private theorem flat_ok (hp : p < 28)
    (ind : Index 28 p col10 (openRest W a b) (labels f g h i j k l m))
    (ha : (flat (seen 28 col10 (openRest W a b) (difference u v) 1)).testBit p = true) :
    ∀ x ∈ [h,i,j,k,l,m], difference u v x = difference u v h := by
  let I := seen 28 col10 (openRest W a b) (difference u v) 1
  have ht (x : ℕ) (hx : x ∈ [h,i,j,k,l,m]) : (I.read p).get (difference u v x) false = true := by
    dsimp only [I]
    rw [read_seen ind (by decide : 1 < 4)]
    exact observed_get (by simpa [labels] using hx) (Nat.mod_lt _ (by decide))
  rw [flat,Nat.testBit_xor,(full_bit ..).mpr hp,Bool.true_xor,Nat.testBit_or,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_or] at ha
  intro x hx
  exact flatB (I.read p).z (I.read p).o (I.read p).t
    ⟨difference u v x,Nat.mod_lt _ (by decide)⟩ ⟨difference u v h,Nat.mod_lt _ (by decide)⟩
    ha (ht x hx) (ht h List.mem_cons_self)

def low (z : ℕ) := z % (1 <<< 40)
def high (z : ℕ) := z >>> 40

def ten (W : Table) (a b : ℕ) (L : List ℕ) :=
  L.all (fun z => word W a b (low z) && word W a b (high z)) &&
    (full 28 &&& unite (fun z => trial (rest W a b) (low z) (high z)) L == full 28)

theorem ten_ok {L : List ℕ} (hw : checksTable W = true) (hc : ten W a b L = true) :
    Resp10 W a b := by
  rw [ten,Bool.and_eq_true,beq_iff_eq,rest_eq hw] at hc
  intro f g h i j k l m hr
  obtain ⟨p,hp,ind⟩ := index_of_sweep (A := labels f g h i j k l m)
    (R := openRest W a b) col10_ok hr rfl
  obtain ⟨z,hz,ht⟩ := hit hp hc.2
  have hb := List.all_eq_true.mp hc.1 z hz
  rw [Bool.and_eq_true] at hb
  obtain ⟨hu,hv⟩ := hb
  have eu := word_ok hw hu
  have ev := word_ok hw hv
  have hf : f ∈ openRest W a b := hr.subset (by simp)
  have hg : g ∈ openRest W a b := hr.subset (by simp)
  rw [trial,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at ht
  exact ⟨_,_,_,eu,ev,awake_ok hp ind eu hf hg ht.1.1,awake_ok hp ind ev hf hg ht.1.2,
    flat_ok hp ind ht.2⟩

end Chroma.Short.Opened
end

/- OpenBoxes -/
section
namespace Chroma.Short.Opened

/-- Each coordinate of a box excludes one value. The entry 3 excludes none.
The six unions of boxes are checked directly against the acceptance masks. -/
abbrev Box := ℕ × ℕ × ℕ × ℕ

def choices : ℕ → List Box
  | 0 => [(2,1,3,3),(0,0,3,2),(2,3,0,1),(1,3,1,0),(3,1,0,3)]
  | 1 => [(1,0,3,2),(0,3,0,1),(2,0,1,0)]
  | 2 => [(2,0,1,1),(1,1,0,1),(1,3,1,0),(0,3,0,0)]
  | 3 => [(1,3,2,0),(0,3,1,0)]
  | 4 => [(1,2,1,1),(0,1,2,2),(0,1,1,1)]
  | 5 => [(0,1,2,2),(0,2,1,2),(2,1,1,2)]
  | _ => []

private def avoid (f g h i : ℕ) (b : Box) :=
  f != b.1 && g != b.2.1 && h != b.2.2.1 && i != b.2.2.2

private theorem choices_ok : ∀ r : Fin 6, ∀ f g h i : Fin 3,
    (choices r.val).any (avoid f.val g.val h.val i.val) =
    accept r.val f.val g.val h.val i.val := by decide +kernel

private def miss (F G H I : Ink ℕ) : List Box → ℕ
  | [] => full 630
  | b :: bs => (F.get b.1 0 ||| G.get b.2.1 0 ||| H.get b.2.2.1 0 |||
      I.get b.2.2.2 0) &&& miss F G H I bs

def hits (F G H I : Ink ℕ) (r : ℕ) := full 630 ^^^ miss F G H I (choices r)

private theorem single_get {x : ℕ} (hx : x < 3) (v : ℕ) :
    (single x).get v false = (x == v) := by
  match v with
  | 0 | 1 | 2 => rfl
  | k+3 => simp [Ink.get,show x ≠ k+3 by omega]

theorem hits_iff {r f g h i j : ℕ} {F G H I : Ink ℕ} (hj : j < 630)
    (hr : r < 6) (hf : f < 3) (hg : g < 3) (hh : h < 3) (hi : i < 3)
    (hF : F.read j = single f) (hG : G.read j = single g)
    (hH : H.read j = single h) (hI : I.read j = single i) :
    (hits F G H I r).testBit j = accept r f g h i := by
  have neg (L : List Box) :
      (miss F G H I L).testBit j = !(L.any (avoid f g h i)) := by
    induction L with
    | nil => simpa [miss] using (full_bit _ _).mpr hj
    | cons b bs ih =>
      simp only [miss,Nat.testBit_and,Nat.testBit_or,read_get,hF,hG,hH,hI,
        single_get hf,single_get hg,single_get hh,single_get hi,ih,List.any_cons,avoid]
      simp [bne, Bool.not_or,Bool.not_and]
  rw [hits,Nat.testBit_xor,(full_bit ..).mpr hj,Bool.true_xor,neg,Bool.not_not]
  exact choices_ok ⟨r,hr⟩ ⟨f,hf⟩ ⟨g,hg⟩ ⟨h,hh⟩ ⟨i,hi⟩

end Chroma.Short.Opened
end

/- OpenNine -/
section
namespace Chroma.Short.Opened

private def tally (R : List ℕ) (r u : ℕ) :=
  let M := seen 630 col9 R (bitPair u)
  hits (M 0) (pair 630 (M 1)) (pair 630 (M 2)) (pair 630 (M 3)) r

def nine (roles : ℕ) (W : Table) (a b : ℕ) (L : List ℕ) :=
  L.all (word W a b) && everyIndex (fun r =>
    full 630 &&& unite (tally (rest W a b) r) L == full 630) roles

private def labels9 (f g h i j k l : ℕ) : List (ℕ × ℕ) :=
  [(f,0),(g,1),(h,1),(i,2),(j,2),(k,3),(l,3)]

theorem nine_ok {roles : ℕ} {W : Table} {a b : ℕ} {L : List ℕ}
    (hs : roles ≤ 6) (hw : checksTable W = true) (hc : nine roles W a b L = true) :
    Resp9 roles W a b := by
  rw [nine,Bool.and_eq_true,everyIndex_iff,rest_eq hw] at hc
  intro r hr f g h i j k l hm
  obtain ⟨p,hp,ind⟩ := index_of_sweep (A := labels9 f g h i j k l)
    (R := openRest W a b) col9_ok hm rfl
  obtain ⟨u,hu,ht⟩ := hit hp (beq_iff_eq.mp (hc.2 r hr))
  have hi := word_ok hw (List.all_eq_true.mp hc.1 u hu)
  refine ⟨_,hi,?_⟩
  let M := seen 630 col9 (openRest W a b) (bitPair u)
  have hf (x : ℕ) (hx : x ∈ [f,g,h,i,j,k,l]) := finite_bit hi (hm.subset hx)
  have h₀ : (M 0).read p = single (bitPair u f) := by
    dsimp only [M]
    rw [read_seen ind (by decide)]
    simp [observed,labels9,single]
  have h₁ : (pair 630 (M 1)).read p = single ((bitPair u g + bitPair u h) % 3) := by
    apply read_pair hp (hf g (by simp)) (hf h (by simp))
    dsimp only [M]
    rw [read_seen ind (by decide)]
    simp [observed,labels9,double]
  have h₂ : (pair 630 (M 2)).read p = single ((bitPair u i + bitPair u j) % 3) := by
    apply read_pair hp (hf i (by simp)) (hf j (by simp))
    dsimp only [M]
    rw [read_seen ind (by decide)]
    simp [observed,labels9,double]
  have h₃ : (pair 630 (M 3)).read p = single ((bitPair u k + bitPair u l) % 3) := by
    apply read_pair hp (hf k (by simp)) (hf l (by simp))
    dsimp only [M]
    rw [read_seen ind (by decide)]
    simp [observed,labels9,double]
  have H := hits_iff hp (hr.trans_le hs) (hf f (by simp))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    h₀ h₁ h₂ h₃
  exact H.symm.trans ht

end Chroma.Short.Opened
end

/- OpenCatalog -/
section
namespace Chroma.Short.Opened

/-- Each line starts with the pair index. What follows is either a list
of single words or a list of signed pairs of words. -/
private def test (t : Bool) (W : Table) (L : List ℕ) :=
  let x := L.headD 0
  bif t then ten W (x/16) (x % 16) L.tail
  else nine (if W = Forest.w9_0 then 4 else 6) W (x/16) (x % 16) L.tail

private def key (L : List ℕ) := 1 <<< L.headD 0

def audit (t : Bool) : List (Table × ℕ) → List Table → Bool
  | [], [] => true
  | (W,m) :: B, G :: gs =>
    checksTable W && (unite key G == m) && G.all (test t W) && audit t B gs
  | _, _ => false

def Reply (t : Bool) (W : Table) (a b : ℕ) :=
  if t then Resp10 W a b else Resp9 4 W a b ∧ (W ≠ Forest.w9_0 → Resp9 6 W a b)

def Ready (t : Bool) (B : List (Table × ℕ)) :=
  ∀ W m, (W,m) ∈ B → ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Reply t W a b

private theorem test_ok {t : Bool} {W : Table} {L : List ℕ} (hw : checksTable W = true)
    (ht : test t W L = true) : Reply t W (L.headD 0 / 16) (L.headD 0 % 16) := by
  cases t with
  | true => exact ten_ok hw ht
  | false =>
    have hn := nine_ok (roles := if W = Forest.w9_0 then 4 else 6)
      (a := L.headD 0 / 16) (b := L.headD 0 % 16) (L := L.tail)
      (by split <;> decide) hw ht
    by_cases he : W = Forest.w9_0
    · rw [ite_eq_left he] at hn
      exact ⟨hn,fun h => (h he).elim⟩
    rw [ite_eq_right he] at hn
    exact ⟨fun r hr => hn r (by omega),fun _ => hn⟩

theorem verified {t : Bool} {B : List (Table × ℕ)} (rows : List Table)
    (h : audit t B rows = true) : Ready t B := by
  induction B generalizing rows with
  | nil => simp [Ready]
  | cons v B ih =>
    obtain ⟨W,m⟩ := v
    cases rows with
    | nil => simp [audit] at h
    | cons G rows =>
      rw [audit,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨hw,rfl⟩,ht⟩,hs⟩ := h
      intro X m hm a b hab hb hk
      rcases List.mem_cons.mp hm with he|he
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨L,hL,hk⟩ := unite_iff.mp hk
        have hv : L.headD 0 = a*16+b := by
          simpa [key,Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm] using hk
        have ans := test_ok hw (List.all_eq_true.mp ht L hL)
        rw [show L.headD 0 / 16 = a by omega,show L.headD 0 % 16 = b by omega] at ans
        exact ans
      exact ih rows hs X m he a b hab hb hk

theorem join {t : Bool} {B : List (Table × ℕ)} (n : ℕ) (l : Ready t (B.take n))
    (r : Ready t (B.drop n)) : Ready t B := by
  intro W m h
  rw [← List.take_append_drop n B,List.mem_append] at h
  exact h.elim (l W m) (r W m)

end Chroma.Short.Opened
end

/- OpenRows10x208 -/
section
namespace Chroma.Short.Opened

theorem checked10x208 : Ready true ((openBook10.drop 208).take 8) := by
  exact verified [
    [[7,244304695307276227665,244305117519741293841],[8,91231745317910160522,22951576253652355218],[24,91236355570165421145,91236777782630487321]],
    [[19,1415882707718790882030],[20,1415883129931255948206],[21,1405509580770807819822],[22,1405516336170248878638],[55,2098444863155701205706,2098448240855421739722],[71,2098445285368166271882,2098448663067886805898],[87,2088074902801206144138,2088075113907438677514],[103,2088081658200647202954,2088081869306879736330]],
    [[21,8254163532098128989,8254585744563195165],[22,8264296631259721821,8264718843724787997],[24,35921948678049319065,35925537484002386457],[53,60063880409159716554,222990334748338515168],[54,60074013508321309386,222997090147779573984],[55,143162335906259651013,143165713605980185029],[69,60064302621624782730,222990968067036114720],[70,60074435720786375562,222997723466477173536],[71,143162547012492184389,143165924712212718405]],
    [[19,32452455020906594469102,32452461776306035527918,32452509064102123013358],[20,32452455654225292068654,32452462409624733127470,32452509697420820612910],[21,7024776707941530119310,7024830962243291196942],[22,7024783463340971178126,7024837717642732255758],[23,63231026403950314244253,63231029992756267311645],[24,63231080447145842788509,63231084035951795855901],[35,32452455047294873535738,32452461802694314594554,32452509090490402079994],[36,32452455680613571135290,32452462436013012194106,32452509723809099679546],[37,7024776747523948719282,7024831001825709796914],[38,7024783502923389778098,7024837757225150855730],[39,63231026417144453777589,63231030005950406844981],[40,63231080460339982321845,63231084049145935389237],[53,35937747400099827326409,35937801456489495404001],[54,35937750777799547860425,35937804834189215938017],[55,22789926824894987946186,22789930215788848013538],[56,22790034911286044887242,22790038302179904954594],[69,35937747611206059859785,35937801667595727937377],[70,35937750988905780393801,35937805045295448471393],[71,22789927458213685545738,22789930849107545613090],[72,22790035544604742486794,22790038935498602554146]],
    [[19,2342756162129780312814,2342759539829500846830],[20,2342756584342245378990,2342759962041965913006],[21,2301257321150872071342,2301257532257104604718],[22,2301264076550313130158,2301264287656545663534],[35,2342756188518059379450,2342759566217779913466],[36,2342756610730524445626,2342759988430244979642],[37,2301257347539151137978,2301257558645383671354],[38,2301264102938592196794,2301264314044824730170]],
    [[3,368810052820181813322,368813443714041880674,516239894619895924806],[4,368810475032646879498,368813865926506946850,516240316832360990982],[5,368811108351344477322,368811332651716544034,516240950151058588806],[6,368817863750785536138,368818088051157602850,516247705550499647622]],
    [[5,442614978642477664389,442615189748710197765,442615005030756731025],[6,442618356342198198405,442618567448430731781,442618382730477265041],[53,3624113270344258247877,3624113296732537314513],[54,3624116648043978781893,3624116674432257848529],[69,3624113903662955847429,3624113930051234914065],[70,3624117281362676381445,3624117307750955448081]],
    [[3,1844423413058072496261,1844426790757793030277,368810083606507391058],[4,1844423624164305029637,1844427001864025563653,368810505818972457234],[53,4071158583756162424005,4071158610144441490641],[54,4071161961455882958021,4071161987844162024657],[69,4071159217074860023557,4071159243463139090193],[70,4071162594774580557573,4071162621162859624209]]] (by decide +kernel)

theorem checked10x216 : Ready true ((openBook10.drop 216).take 8) := by
  exact verified [
    [[19,2123773116256131123918,2123776493955851657934],[20,2123773538468596190094,2123776916168316724110],[21,2082274275277222882446,2082274486383455415822],[22,2082281030676663941262,2082281241782896474638],[35,2123773155838549723890,2123776533538270257906],[36,2123773578051014790066,2123776955750735324082],[37,2082274314859641482418,2082274525965874015794],[38,2082281070259082541234,2082281281365315074610]],
    [[3,442616100144337994889,442622855543779053705,442616113338477528225],[4,442616311250570528265,442623066650011587081,442616324444710061601],[5,442615044613175330889,442615466825640397065,442615057807314864225],[6,442618422312895864905,442618844525360931081,442618435507035398241]],
    [[19,8543330408483150449101,8543333786182870983117],[20,8543330619589382982477,8543333997289103516493],[21,15878060959413718527150,15878061170519951060526],[22,15878067714813159585966,15878067925919392119342],[35,8543330448065569049073,8543333825765289583089],[36,8543330659171801582449,8543334036871522116465],[37,15878060985801997593786,15878061196908230127162],[38,15878067741201438652602,15878067952307671185978],[53,9083966709103372446918,9083966735491651513554],[54,9083973464502813505734,9083973490891092572370],[69,9083967342422070046470,9083967368810349113106],[70,9083974097821511105286,9083974124209790171922]],
    [[1,8337731369109246871686,8337734957915199939078],[2,8337731395497525938322,8337734984303479005714],[5,8337732490611107202186,8337732714911479268898],[6,8337739246010548261002,8337739470310920327714],[21,61628458721960719899789,61628458933066952433165],[22,61628462099660440433805,61628462310766672967181],[37,61628458761543138499761,61628458972649371033137],[38,61628462139242859033777,61628462350349091567153]],
    [[21,8517877627994293570734,8517877839100526104110],[22,8517887761093455163566,8517887972199687696942],[37,8517877654382572637370,8517877865488805170746],[38,8517887787481734230202,8517887998587966763578],[53,8507501730277008510666,8507501743471148044002],[54,8507511863376170103498,8507511876570309636834],[69,8507502152489473576842,8507502165683613110178],[70,8507512285588635169674,8507512298782774703010]],
    [[3,1254181710765813041226,1254185101659673108578],[4,1254182132978278107402,1254185523872138174754],[5,1992051474814042277961,1992051897026507344137,442435968253870998690],[6,1992054852513762811977,1992055274726227878153,442442723653312057506],[53,1340945879755671121098,1340945892949810654434],[54,1340952635155112179914,1340952648349251713250],[69,1340946513074368720650,1340946526268508253986],[70,1340953268473809779466,1340953281667949312802]],
    [[3,1254181710765813041226,1254185101659673108578],[4,1254182132978278107402,1254185523872138174754],[53,2226389595294534905034,2226389608488674438370],[54,2226396350693975963850,2226396363888115497186],[69,2226390228613232504586,2226390241807372037922],[70,2226396984012673563402,2226396997206813096738]],
    [[53,4513880441525392989381,4513880467913672056017],[54,4513883819225113523397,4513883845613392590033],[69,4513881074844090588933,4513881101232369655569],[70,4513884452543811122949,4513884478932090189585]]] (by decide +kernel)

theorem checked10x224 : Ready true ((openBook10.drop 224).take 8) := by
  exact verified [
    [[5,368721036358797100170,1918336710044936931873],[6,368727791758238158986,1918340087744657465889],[53,340763956509437988042,3850302082218968112336],[54,340774089608599580874,3850305459918688646352],[69,340764589828135587594,3850302715537665711888],[70,340774722927297180426,3850306093237386245904]],
    [[19,281908691167120492782,278507611431333405390],[20,281909324485818092334,278508033643798471566],[24,143197681906557880494,143197893012790413870],[35,281908717555399559418,278507651013752005362],[36,281909350874097158970,278508073226217071538],[40,143197708294836947130,143197919401069480506],[55,243397539940244054730,243397553134383588066],[71,243397962152709120906,243397975346848654242],[88,91345466706059549829,91345677812292083205],[103,35954634959719887945,35954648153859421281]],
    [[19,2287867715937920173533],[20,2287867927044152706909],[22,2080355144801148564765],[35,2287867729132059706869],[36,2287867940238292240245],[38,2080355157995288098101],[56,2138764112875941437514,2138764126070080970850,2286610532143629739080],[72,2138764535088406503690,2138764548282546037026,2286610954356094805256]],
    [[19,2121470668538822959854],[20,2121471090751288026030],[22,2080066421843787084957,2080066632950019618333],[35,2121470694927102026490],[36,2121471117139567092666],[38,2080066435037926618293,2080066646144159151669]],
    [[19,4445760421827283428078],[20,4445760844039748494254],[21,1010052860352160500846,1010053282564625567022],[22,1010062993451322093678,1010063415663787159854],[35,4445760448215562494714],[36,4445760870428027560890],[37,1010052886740439567482,1010053308952904633658],[38,1010063019839601160314,1010063442052066226490]],
    [[19,2289793812919668083406,1019481233033508952284],[20,2289794235132133149582,1019481866352206551836],[23,533911944790990276746,552290220076648391178],[35,2289793852502086683378,1019481246227648485620],[36,2289794274714551749554,1019481879546346085172],[39,533911957985129810082,552290233270787924514]],
    [[1,1254279594788475719817,1254279805894708253193,442578948745947056262],[2,1254279607982615253153,1254279819088847786529,442578975134226122898],[3,1254279594788475719817,1254279607982615253153,442579014716644722762],[4,1254279805894708253193,1254279819088847786529,442579436929109788938]],
    [[3,1420202407429350000714,1420202420623489534050,571569989343917117514],[4,1420202829641815066890,1420202842835954600226,571570411556382183690],[55,2305375841019873347718,2305375867408152414354,1143162283380228513924],[71,2305376052126105881094,2305376078514384947730,1143162494486461047300]]] (by decide +kernel)

theorem checked10x232 : Ready true ((openBook10.drop 232).take 8) := by
  exact verified [
    [[19,4058375418579561646830],[20,4058375840792026713006],[24,1474681260251095933062,1474681471357328466438,2065249537288014800004],[35,4058375444967840713466],[36,4058375867180305779642],[40,1474681286639374999698,1474681497745607533074,2065249563676293866640]],
    [[19,1388144773730937114846,1827401639352481121742],[20,1388145407049634714398,1827401850458713655118],[35,1388144786925076648182,1827401678934899721714],[36,1388145420243774247734,1827401890041132255090]],
    [[56,2291090840816259926730,2291090854010399460066],[72,2291091263028724992906,2291091276222864526242]],
    [[1,36760782591554819142,36761204804019885318,92110018713504023625],[2,36760808979833885778,36761231192298951954,92110031907643556961],[3,91992928421727196230,91992954810006262866,36722432725489700997],[4,91993350634192262406,91993377022471329042,36722643831722234373],[7,92110018713504023625,92110440925969089801,92110031907643556961],[8,36722432725489700997,36722459113768767633,36722643831722234373],[22,87674017061005194333,87674439273470260509],[38,87674030255144727669,87674452467609793845],[53,22062793725920222661,22062820114199289297],[69,22063004832152756037,22063031220431822673]],
    [[1,110574777185756595273,110575199398221661449,18258799053632346246],[2,110574790379896128609,110575212592361194785,18258825441911412882],[6,146572049007344952393,146572471219810018569,146572062201484485729]],
    [[3,3560029223580157782090,3560029236774297315426],[4,3560029645792622848266,3560029658986762381602],[56,2078957506093053618378,2078957519287193151714],[72,2078958139411751217930,2078958152605890751266]],
    [[6,1420153994832867255369,1420154417045332321545,1420154008027006788705],[54,589298344405907870853,589298370794186937489,1475048302521215456388],[70,589298555512140404229,589298581900419470865,1475048513627447989764]],
    [[19,3598460208314755143117],[20,3598460419420987676493],[22,958173622454336006214,958174044666801072390],[35,3598460247897173743089],[36,3598460459003406276465],[38,958173648842615072850,958174071055080139026]]] (by decide +kernel)

theorem checked10x240 : Ready true ((openBook10.drop 240).take 8) := by
  exact verified [
    [[3,2084285194083497838666,2084285207277637372002,2250224825953691637834],[4,2084285616295962904842,2084285629490102438178,2250225248166156704010],[8,461047150888466882634,461047573100931948810,461047164082606415970],[56,1424363246401409974725,3988771427619838599648],[72,1424363457507642508101,3988771638726071133024]],
    [[19,4427410805312203172590],[20,4427411016418435705774],[24,2080133975838197765277,2080134186944430298653],[35,4427410818506342705914],[36,4427411029612575239098],[40,2080133989032337298613,2080134200138569831989]],
    [[19,1111607995109946250461],[20,1111608628428643850013],[24,2080422698795559245085],[35,1111608008304085783797],[36,1111608641622783383349],[40,2080422711989698778421],[54,1124194314719826454602,1124194327913965987938],[70,1124194736932291520778,1124194750126431054114]],
    [[20,245755536084505282317,221749271993600611164],[24,284954436232597816905,280549638720091493445],[36,245755575666923882289,221749285187740144500],[40,284954449426737350241,280549665108370560081],[104,239062901165181785349,239062927553460851985]],
    [[23,1165699422915013027974,1170972217787439989256],[24,1459838526177221519502,549295721049118933404],[39,1165699449303292094610,1170972230981579522592],[40,1459838565759640119474,549295734243258466740],[55,2346513198859452716613,1170605035879344542793]],
    [[1,3633739783816999635462,3578459009886065665161],[2,3633739810205278702098,3578459023080205198497],[19,4427410805312203172590],[21,3850856092043348979246],[23,1125383221041004996782],[35,4427410818506342705914],[37,3850856118431628045882],[39,1125383247429284063418]],
    [[19,2006527847215560988125],[20,2006528058321793521501],[35,2006527860409700521461],[36,2006528071515933054837],[54,1474610394527662385226,1474610407721801918562,2065337423451446157384],[70,1474610816740127451402,1474610829934266984738,2065337845663911223560]],
    [[1,1129666122296405690502,2296340986848666718470],[2,1129666148684684757138,2296341013236945785106],[4,3909748653919340418633,3909748667113479951969],[6,3854245094743413398154,3854245107937552931490],[8,4536866207093115475281],[24,4536866180704836408645],[40,4536866207093115475281]]] (by decide +kernel)

theorem checked10x248 : Ready true (openBook10.drop 248) := by
  exact verified [
    [[1,1254114090800704694406,1254114301906937227782,516292808616982741065],[2,1254114117188983761042,1254114328295216294418,516292821811122274401],[3,368724484427261814858,368724497621401348194,1401682414990425620613],[4,368724906639726881034,368724919833866414370,1401682626096658153989],[7,1401688044489959843973,1401688070878238910609,1401682626096658153989],[8,516298438116516964425,516298860328982030601,516292821811122274401]],
    [[7,225714363811038532929,248761556894381539689],[8,225768407006567077185,248815600089910083945],[23,129830153787579744942,60732743019150043404],[24,129938240178636685998,60786786214678587660],[55,244545693962438099178,222862246041749088960],[56,244653780353495040234,223024375628334574272],[71,60084634790645656386,129614604428559106920],[72,60192721181702597442,129668647624087651176]],
    [[4,2084289007189822972194,2084289059966381105538,2250219640656855048486],[5,2084290696039683236898,2084290748816241370242,2250221329506715313190],[72,3914404688739345599274,3914404741515903732618],[88,3914406377589205863978,3914406430365763997322]],
    [[8,1494087508540232913426,1383290065955931947589],[72,3637685513234689493802,1775185870632257018640],[88,3637687202084549758506,1775187559482117283344]],
    [[3,91964789720149166178,91968167419869700194,129002401851753990246],[4,91965211932614232354,91968589632334766370,129002824064219056422],[5,36679643031471522954,36679854137704056330,129002402951265618021],[6,36686398430912581770,36686609537145115146,129005780650986152037],[21,114165297277414976622,114165719489880042798],[22,114172052676856035438,114172474889321101614],[35,124661601413546183157,124664979113266717173],[36,124661812519778716533,124665190219499250549],[53,110689147285732863462,28430595526976949960],[54,110695902685173922278,28440728626138542792],[69,110689358391965396838,28431017739442016136],[70,110696113791406455654,28441150838603608968]],
    [[20,515437303908176892438,515464431059057394246],[21,515438148333107025942,515465275483987527750],[22,515433081783526236438,515434876186502767686],[23,515446592582408372502,515448386985384903750],[36,2195169147341898787770,2195182658140780923834],[37,2195170836191759052474,2195184346990641188538],[38,2153689305923918541498,2153690150348848675002],[39,2153716327521682776762,2153717171946612910266],[52,2195169252895015054314,2195182763693897190378],[53,2195170941744875319018,2195184452543757455082],[54,2153689411477034808042,2153690255901964941546],[55,2153716433074799043306,2153717277499729176810]],
    [[4,147434927041126670634,147448490616566940042,516229920949920338469],[5,147436615890986935338,147450179466427204746,516230765374850471973],[6,147439149165777326634,147440046367265593482,516225698825269682469],[7,147466170763541561898,147467067965029828746,516239209624151818533]]] (by decide +kernel)

end Chroma.Short.Opened
end

/- OpenRows10x168 -/
section
namespace Chroma.Short.Opened

theorem checked10x168 : Ready true ((openBook10.drop 168).take 8) := by
  exact verified [
    [[4,138236312707602159365,59743161663426012582],[6,59746165529193093642,64424082829551149217],[7,59773187126957328906,64437593628433285281],[69,229512251795733360546,229525762594615496610],[104,87871145202214484490,32817818445625929888],[120,87898166799978719754,32844840043390165152]],
    [[4,8936928367110523302,9082081494163064070,8940219205408269061],[5,4433241878313191685,8974083064036345254],[6,4436619578033725701,8980838463477404070],[8,4433241878313191685,4436619578033725701,17385198582456551505]],
    [[5,91966043163404830218,92020086358933374474,128859707232701154906],[6,91972798562845889034,92026841758374433290,128866462632142213722],[53,142988660348070964938,143042703543599509194],[54,142995415747512023754,143049458943040568010],[87,239941744107815365794,76799330291824381188],[88,240049830498872306850,76907416682881322244],[103,239948499507256424610,76809463390985974020],[104,240056585898313365666,76917549782042915076]],
    [[1,8972886795385325862,1036264420415476298],[2,8972477777059792986,1036515109066609058],[8,4440639392544870561,4440837304637870601],[21,121190370636881229,6200361573318986796],[22,6247088618476237101,106553671847949645],[37,121229953055481201,6200387961598053432],[38,6246692794290237561,106593254266549617]],
    [[1,225779550556914622758,240695318591154463306],[2,225779141538589089882,240695569279805596066],[8,225801656238191038545,225802052062377038085],[21,129176341292750232909,141380425580836883484],[22,244757848029552734541,141408573078507991068],[37,129176380875168832881,141380438774976416820],[38,244757887611971334513,141408586272647524404]],
    [[5,368667006357408089250,368721247465029633546],[6,368673761756849148066,368728002864470692362],[7,368683894856010713250,368687470467824247306],[8,368791981247067654306,368795556858881188362],[53,2195188938551198789322,2195242981746727333578],[54,2195195693950639848138,2195249737146168392394],[55,2153785095376930523850,2153788473076651057866],[56,2153893181767987464906,2153896559467707998922],[69,2195189373957803388834,2195243417153331933090],[70,2195196129357244447650,2195250172552772991906],[71,2153785530783535123362,2153788908483255657378],[72,2153893617174592064418,2153896994874312598434]],
    [[1,36679084479564614022,91965220728707254566,33227994556905951818],[2,36678899761611147858,91964811710381721690,33228245245557084578],[21,281334605359932804750,277069695413293559436],[22,281344738459094397582,277076450812734618252],[24,124751201715605441166,124754579415325975182],[37,281334644942351404722,277069734995712159408],[38,281344778041512997554,277076490395153218224],[40,124751241298024041138,124754618997744575154]],
    [[21,240109007314191129933,242445704818704542748],[22,240112385013911663949,242452460218145601564],[23,32409676430860011918,89122326762463224108],[37,240109046896609729905,242445718012844076084],[38,240112424596330263921,242452473412285134900],[39,32409504907046079090,89121930938277224568],[53,222684091073188441314,244855579220099272392],[54,222690846472629500130,244865712319260865224],[55,32409526897278634698,32412904596999168714],[69,222684711197746507530,244856014626703871904],[70,222691466597187566346,244866147725865464736],[71,32409962303883234210,32413340003603768226]]] (by decide +kernel)

theorem checked10x176 : Ready true ((openBook10.drop 176).take 8) := by
  exact verified [
    [[1,18250302027772889382,110577525964822897037],[2,18249893009447356506,110577341246869430897],[21,240145036111210110285,242409676021685562396],[22,240148413810930644301,242416431421126621212],[23,106124595131794377102,15407408061528858924],[37,240145075693628710257,242409689215825095732],[38,240148453393349244273,242416444615266154548],[39,106124423607980444274,15407012237342859384]],
    [[21,1457391101254721253006],[22,1457397856654162311822],[37,1457391140837139852978],[38,1457397896236580911794],[53,1457391233196116586186],[54,1457397988595557645002],[69,1457391668602721185698],[70,1457398424002162244514]],
    [[1,59755476193657129254,138249893875213493645],[2,59755067175331596378,138249709157260027505],[22,244901963217628655949,222961426388621015340],[23,87825062470871016078,33922269079635871788],[24,241196502379388963118,226482168173882450316],[38,244902002800047255921,222961030564435015800],[39,87825102053289616050,33922295467914938424],[40,241196106555202963578,226481996650068517488]],
    [[1,92022641623956332838,125459463125757470282],[2,92022232605630799962,125459713814408603042],[21,125100230686726696590,125113741485608832654,34883805192264363036],[22,239840971668106295694,76845250295446745628],[23,239867993265870530958,76872271893210980892],[37,125100270269145296562,125113781068027432626,34883818386403896372],[38,239840800144292362866,76845052383353745588],[39,239867821742056598130,76872073981117980852]],
    [[21,229510620120477738570,229510514567361472026],[24,91230971261724207690,91230865708607941146],[37,229510844420849804706,229510290266989405350],[40,91231195562096273826,91230641408235874470],[53,226053051875305074378,247880464350974051490],[69,226053487281909673890,247880662263067051530],[86,137384648592900318369,137384846504993318409]],
    [[1,77039218440238141830,75953644221856817738,248050976614209657126],[5,59756298628354704906,126571878621995877978],[21,235294306369278226062],[22,235301061768719284878],[23,76228293430380515982,121099864337243203098],[24,228540262626056425773,242358483859807639950]],
    [[21,129320456480826154317],[22,129323834180546688333],[23,243466440836398565709,243469818536119099725],[37,129320496063244754289],[38,129323873762965288305],[39,243466480418817165681,243469858118537699697],[53,222698157125442555333,244859814538889473248],[54,222708290224604148165,244866569938330532064],[55,243466506807096232389,243469884506816766405],[69,222698394619954155345,244860434663447539464],[70,222708527719115748177,244867190062888598280],[71,243466744301607832401,243470122001328366417]],
    [[21,243419153040311135565,243432663839193271629],[22,110732974918727660877,76827622925030207820],[23,110746485717609796941,76868155321676579148],[37,243419192622729735537,243432703421611871601],[38,110733014501146260849,76827662507448807792],[39,110746525300028396913,76868194904095179120],[53,114224169528012709578,114251191125776944842],[54,239840822134524918474,76827403022704653000],[55,239867843732289153738,76867935419351024328],[69,114224604934617309090,114251626532381544354],[70,239841257541129517986,76827838429309252512],[71,239868279138893753250,76868370825955623840]]] (by decide +kernel)

theorem checked10x184 : Ready true ((openBook10.drop 184).take 8) := by
  exact verified [
    [[5,59756100716261704866,64312816650866674185],[6,59762856115702763682,64316194350587208201],[69,235294873717278158754],[70,235301629116719217570],[87,131562619075095088290,32637120306670525860],[103,131572752174256681122,32640498006391059876]],
    [[23,225235515502025689740,247933324471991060526],[24,225343601893082630796,248095454058576545838],[37,69489820970762415792,144136638448401419322],[38,69496576370203474608,144146771547563012154],[55,243394162240523520714,243397539940244054730],[56,243502248631580461770,243505626331300995786],[69,142989095754675564450,143043138950204108706],[70,142995851154116623266,143049894349645167522],[87,281374860679648963746,277983848072325811722],[88,281536990266234449058,278091934463382752778],[103,281381616079090022562,277993981171487404554],[104,281543745665675507874,278102067562544345610]],
    [[3,15857637182382285402,15141560443583140434,14777618796253161689],[5,15859713060335527434,15873223859217663498,15859888982195971674],[6,14778740298113492049,15864392581823338074],[7,14792251096995628113,15891414179587573338],[8,14778740298113492049,14792251096995628113,17371036872690770337]],
    [[4,244149795009643446690,253526298229926105510],[5,244151483859503711394,253527987079786370214],[20,133931192521215530781],[21,133932036946145664285],[36,69271894467601935162],[37,69273583317462199866],[52,226129082004854085585,252508475918046495138],[53,226129926429784219089,252510164767906759842]],
    [[4,91950645602569429410,91964156401451565474,128988257734174253478],[5,91952334452429694114,91965845251311830178,128989946584034518182],[6,36686609537145115146,36687453962075248650,128988258833685881253],[7,36713631134909350410,36714475559839483914,129001769632568017317],[70,222690424260164432802,244867190062888598280],[71,222717445857928668066,244907722459534969608],[86,222692957534954831010,244868878912748862984],[87,222719979132719066274,244909411309395234312]],
    [[4,18235726901635064226,110554827646782243417],[5,18237415751495328930,110555672071712376921],[8,92094568376109834833,92108923599922104401],[70,222708527719115748177,244867190062888598280],[71,222722038517997884241,244907722459534969608],[86,222711060993906146385,244868878912748862984],[87,222724571792788282449,244909411309395234312]],
    [[4,534672503372202647970,1438648343362046689881],[5,534674192222062912674,1438649187786976823385],[6,534676725496853303970,1438635676988094687321],[7,534703747094617539234,1438649187786976823385]],
    [[4,59740901067519304098,138080828569283232345],[5,59742589917379568802,138081672994213365849],[20,87805465875129124701],[21,87806310300059258205],[36,131510515418077995834,32902085016778205040],[37,131513048692868394042,32902929441708338544],[52,87805523049733769169,33872667911083598808],[53,87806367474663902673,33875201185873997016]]] (by decide +kernel)

theorem checked10x192 : Ready true ((openBook10.drop 192).take 8) := by
  exact verified [
    [[4,70117194608990364066,71355320568170512905],[5,70118883458850628770,71356164993100646409],[52,243345198788715359202,229738684120846336968],[53,243346887638575623906,229741217395636735176],[72,132808708796995283874,27027126108733252440],[88,132810397646855548578,27029659383523650648]],
    [[1,64466959384987915353],[2,138252241332541935954,229585805825096620145],[4,64352503523071369482,133487432926775492946],[5,64354192372931634186,133489121776635757650],[7,133640555314106159442,257129649622318356489],[20,239855996494499829597],[21,239856840919429963101]],
    [[6,225766664280637053090,248893973278737901065],[7,225793685878401288354,248907484077620037129],[70,239913231572283865866,141247419858248020824],[71,239940253170048101130,141287952254894392152],[86,239986978016181992970,141322010727076478040],[87,240013999613946228234,141362543123722849368],[104,60199986754538943138,129664267169762621448],[120,60227008352303178402,129691288767526856712]],
    [[4,18235726901635064226,110554827646782243417],[5,18237415751495328930,110555672071712376921],[70,276806803282603457442],[71,276833824880367692706],[86,276808492132463722146],[87,276835513730227957410]],
    [[22,2106491819323460596110,2106493508173320860814],[23,2106518840921224831374,2106520529771085096078],[38,2106491858905879196082,2106493547755739460786],[39,2106518880503643431346,2106520569353503696050],[70,2121481210656310082466],[71,2121508232254074317730],[86,2121482899506170347170],[87,2121509921103934582434]],
    [[20,2117418959394354637710,2117432470193236773774],[21,2117420648244214902414,2117434159043097038478],[22,2107067998600787571342,2107068843025717704846],[23,2107095020198551806606,2107095864623481940110],[36,2117418998976773237682,2117432509775655373746],[37,2117420687826633502386,2117434198625515638450],[38,2107068038183206171314,2107068882608136304818],[39,2107095059780970406578,2107095904205900540082]],
    [[20,2116847002241678318478,2116874023839442553742],[21,2116848691091538583182,2116875712689302818446],[36,2116847041824096918450,2116874063421861153714],[37,2116848730673957183154,2116875752271721418418],[52,2098395886509753510858,2098409397308635646922],[53,2098397575359613775562,2098411086158495911626],[70,2121481210656310082466],[71,2121508232254074317730],[86,2121482899506170347170],[87,2121509921103934582434]],
    [[20,2227636644890089183005],[21,2227637489315019316509],[23,2323614923631013482825,2323616612480873747529],[36,2227636658084228716341],[37,2227637502509158849845],[39,2323596658543852884561,2323597502968783018065],[52,973162525604073090018],[53,973164214453933354722]]] (by decide +kernel)

theorem checked10x200 : Ready true ((openBook10.drop 200).take 8) := by
  exact verified [
    [[23,2212645947337576895049,2212646791762507028553],[39,2212916194101545243217,2212917038526475376721],[71,958172997931731427746,1032621637234555437576],[72,1416028357825099180962],[87,958174686781591692450,1032622481659485571080],[88,1416030046674959445666]],
    [[1,59760542743237927974,64422103708618000013],[2,59758867087517196570,64421285671966935473],[3,138242865796891886241,138243697027682486409],[19,228369916389076666590,249140764161142311630],[23,228405804448607291550,226109496404228626830],[24,87862146799052761614,32787696225071336076],[35,228369085158286066422,249140803743560911602],[39,228404973217816691382,226110380411577358002],[40,87862186381471361586,32787735807489936048]],
    [[3,59759535590586886218,63221981269343507046],[4,83899286990214703386,127850315975982156386],[5,139379268238795704657,228381223766660913702],[52,235292749460813294538],[71,228406688455956024162,249164786291186001690],[72,87862700952913160970,82040122778814858786],[88,89017029832405658634,90100449007996344870]],
    [[23,110812279393904421006,28312455201595643148],[24,110920576891193895438,28474162575716062284],[39,110812318976323020978,28312494784014243120],[40,110920616473612495410,28474202158134662256],[53,110873215427827293381,76853048031910907088],[54,110876619515826894033,76863154742793433284],[69,110873848746524892933,76853681350608506640],[70,110877252834524493585,76863788061491032836],[87,244481570444306083338,130409697570489289890],[88,244643488924659035274,130517995067778764322],[103,244488339037886675490,130419817475511349386],[104,244650257518239627426,130528114972800823818]],
    [[19,5945558549674410477,6350598842137973484],[20,3934463821535077641,15610351519736812332],[35,5945584937953477113,6343869830975981304],[36,3937854715395135777,15603622508574820152],[53,481544311524646341],[54,484948399524246993],[69,13915917239913164682,463598082736103172],[70,13922685833493756834,467002170735703824]],
    [[1,225783772681565278758,240697429653479794186],[2,225777030476263753242,240700846935618918946],[19,129727820041359239886,60647948682415985868],[20,140801574490254410589,129751814683612174092],[35,129727859623777839858,60647988264834585840],[36,140801587684393943925,129751854266030774064]],
    [[3,143846257427504466018,143849635127225000034,146296224420888152166],[4,143846679639969532194,143850057339690066210,146296646633353218342],[53,229511534914152049866,226597735642054286544],[54,229518290313593108682,226601113341774820560],[69,229512168232849649418,226598368960751886096],[70,229518923632290708234,226601746660472420112]],
    [[3,225775741848636000354,248783459166006829209],[4,225776164061101066530,248783670272239362585],[19,222696507858000889053,138928954455546399180],[20,222697141176698488605,138929165561778932556],[35,60394100034865009137,138947008436474513904],[36,60394311141097542513,138947219542707047280],[55,228405901205630535882,240157212102976136928],[71,228406534524328135434,240157634315441203104]]] (by decide +kernel)

end Chroma.Short.Opened
end

/- OpenRows10x120 -/
section
namespace Chroma.Short.Opened

theorem checked10x120 : Ready true ((openBook10.drop 120).take 8) := by
  exact verified [
    [[7,146736610713651417621,146737455138581551125]],
    [[4,1991604953246397571350,1991618464045279707414,1253735216685959029122],[5,1991606642096257836054,1991620152895139972118,1253736905535819293826],[18,1992037295512090452249,1992050806310972588313,1254168093314303010840],[19,1992037401065206718793,1992050911864088854857,1254168198867419277384],[36,1974097640703536932722,1973894982018839775096],[37,1974098485128467066226,1973895826443769908600],[38,3630006136998184925370],[39,3630033158595949160634],[52,1974097693480095066066,1973895034795397908440],[53,1974098537905025199570,1973895879220328041944],[54,3630006242551301191914],[55,3630033264149065427178],[70,3840559218425775373194],[71,3840586240023539608458],[86,3840560907275635637898],[87,3840587928873399873162]],
    [[1,1401020627737759654425,516239789066779658262,516226842317965989002],[6,515865146972289311253,515865991397219444757,515865252525405577797],[7,515878657771171447317,515879502196101580821,515878763324287713861],[20,1401741208076186165781,1401754718875068301845,1401741313629302432325],[21,1401742052501116299285,1401755563299998435349,1401742158054232565829]],
    [[2,3928224564738083987994,3928225409163014121498,3578326659472406577441],[3,3928224670291200254538,3928225514716130388042,3578326712248964710785],[4,3872898107198527471914,3872898159975085605258,3633653117011963093521],[5,3872899796048387736618,3872899848824945869962,3633653961436893227025],[6,4020463052589016224042,4020464741438876488746,4020463105365574357386],[7,3965149578082911470106,3965149683636027736650,3965150422507841603610],[18,3928873083084425929242,3928873927509356062746,3578542838851590521124],[19,3928873188637542195786,3928874033062472329290,3578542891628148654468],[20,3873546625544869413162,3873546678321427546506,3633869296391147037204],[21,3873548314394729677866,3873548367171287811210,3633870140816077170708],[22,4021111570935358165290,4021113259785218429994,4021111623711916298634],[23,3965798096429253411354,3965798201982369677898,3965798940854183544858]],
    [[2,1714615275891931161114,1714616120316861294618,257912726201667387681],[3,1714615381445047427658,1714616225869977561162,257912778978225521025],[18,1715263794238273102362,1715264638663203235866,258128905580851331364],[19,1715263899791389368906,1715264744216319502410,258128958357409464708]],
    [[2,91621540881655087653,91622385306585221157,36538021535767011858],[3,91621593658213220997,91622438083143354501,36538127088883278402],[4,91621540881655087653,91621593658213220997,36538285418557677858],[5,91622385306585221157,91622438083143354501,36539974268417942562]],
    [[4,36254304654847578645,91324356082806264453],[5,36255149079777712149,91325200507736397957],[36,74527665601558973370],[37,74529354451419238074],[38,143571507063908776122],[52,74527771154675239914],[53,74529460004535504618],[54,143571612617025042666]],
    [[2,36290597334657224997,36292286184517489701],[3,36290650111215358341,36292338961075623045],[4,36290333451866558997,36290439004982825541],[5,36291177876796692501,36291283429912959045],[18,36722942898884989221,36724631748745253925],[19,36722995675443122565,36724684525303387269],[20,36722679016094323221,36722784569210589765],[21,36723523441024456725,36723628994140723269]]] (by decide +kernel)

theorem checked10x128 : Ready true ((openBook10.drop 128).take 8) := by
  exact verified [
    [[18,1254113206793355960858,1254114051218286094362],[19,1254113312346472227402,1254114156771402360906],[36,2123705958085906443066],[37,2123707646935766707770],[52,2123706116415580842954],[53,2123707805265441107658]],
    [[18,1254113206793355960858,1254114051218286094362],[19,1254113312346472227402,1254114156771402360906],[20,442438717032940445994,442438769809498579338,1992122584629056995860],[21,442440405882800710698,442440458659358844042,1992123429053987129364],[36,3894689096152468576053],[37,3894689940577398709557],[52,3894689254482142975941],[53,3894690098907073109445]],
    [[20,442438717032940445994,442438769809498579338,1992122584629056995860],[21,442440405882800710698,442440458659358844042,1992123429053987129364],[36,3302015525927193193402],[37,3302016370352123326138],[52,3302015578703751326698],[53,3302016423128681459434]],
    [[4,36290324655773536785,36290430208889803329,91342330898897130009],[5,36291169080703670289,36291274633819936833,91343175323827263513],[36,60286233546133623669],[37,60288766820924021877],[52,60286286322691757013],[53,60288819597482155221]],
    [[2,109753032981481722405,109753877406411855909,91900755262458794529],[3,109753085758039855749,109753930182969989253,91900808039016927873],[36,281336338190258185146],[37,281338871465048583354],[52,281336443743374451690],[53,281338977018164849898]],
    [[20,1254113470676146626858,1254113523452704760202],[21,1254115159526006891562,1254115212302565024906],[36,942537876614045543226],[37,942539565463905807930],[52,942538034943719943114],[53,942539723793580207818]],
    [[36,1237685781794740546362],[37,1237687470644600811066],[52,1237685940124414946250],[53,1237687628974275210954]],
    [[18,1254113206793355960858,1254114051218286094362],[19,1254113312346472227402,1254114156771402360906],[36,3966056578418821049274],[37,3966058267268681313978],[52,3966056683971937315818],[53,3966058372821797580522]]] (by decide +kernel)

theorem checked10x136 : Ready true ((openBook10.drop 136).take 8) := by
  exact verified [
    [[2,2083568171764698817050,2083569016189628950554],[3,2083568277317815083594,2083569121742745217098],[18,2084216690111040758298,2084217534535970891802],[19,2084216795664157024842,2084217640089087158346]],
    [[2,1548594579228394201626,1548595423653324335130,147232261759359746337],[3,1548594684781510468170,1548595529206440601674,147232314535917879681],[4,1327247425025149731114,1327247477801707864458,368579415962604216849],[5,1327249113875009995818,1327249166651568129162,368580260387534350353],[18,1549243097574736142874,1549243941999666276378,147448441138543690020],[19,1549243203127852409418,1549244047552782542922,147448493915101823364],[20,1327895943371491672362,1327895996148049805706,368795595341788160532],[21,1327897632221351937066,1327897684997910070410,368796439766718294036]],
    [[2,2125073345930583056922,949657184717090789409],[3,2125073451483699323466,949657237493648922753],[4,2134607471839289233941,2134607577392405500485],[38,2227784573184490632309],[54,2227784625961048765653]],
    [[2,921423295118883136026,2084131945252329560097],[3,921423400671999402570,2084131998028887693441],[5,2120485010240573757477,2120485063017131890821],[18,285659987346584283162,1461796689316084007460],[19,285660092899700549706,1461796742092642140804],[20,1470884955563145056805,1470885008339703190149],[38,4519484233378263249594],[39,4062955183576419723450],[54,4519484338931379516138],[55,4062955289129535989994]],
    [[18,230301740726895781914,253447132293214668324],[19,230301846280012048458,253447185069772801668],[37,221698340415978385082],[38,142994201886674956986],[53,221698393192536518378],[54,142994307439791223530]],
    [[6,132829489566760276506,132829595119876543050],[22,133478007913102217754,133478113466218484298]],
    [[22,109536854701809603114,27392094699922397322],[38,109536854701809603114,36364333882950308898],[54,109536907478367736458,36364386659508442242],[86,128575874903060031114]],
    [[18,248815463750468239653,225708619962295036197],[19,248815516527026372997,225708672738853169541],[36,143545329891074649018],[37,221770398010016378554],[52,143545435444190915562],[53,221770450786574511850]]] (by decide +kernel)

theorem checked10x144 : Ready true ((openBook10.drop 144).take 8) := by
  exact verified [
    [[2,142325035811471037477,63952839842467629330],[3,142325088588029170821,63952945395583895874],[7,132843000365642375706,132843105918758642250],[37,129464620047346740922],[53,129464672823904874218]],
    [[6,146716608398118888741,146716661174677022085],[22,146500435616004711717,146500488392562845061],[36,221481321009911060340,248169187308335531298],[37,221698331619885604209,247953017824756237608],[52,221481373786469193684,248169240084893664642],[53,221698384396443737553,247953070601314370952]],
    [[2,137740934340765500709,59330739249893577234],[3,137740987117323634053,59330844803009843778],[6,59043639171694696986,59043744724810963530]],
    [[18,18182479752525031962],[19,18182585305641298506],[22,72681934123640597066,72681951715826641450,72682057268942908042],[38,72658020845248096794],[54,72658126398364363338]],
    [[2,575529955238163458586,1470497355724121407521],[3,575530060791279725130,1470497408500679540865],[7,1437730575508782991914,1437730628285341125258],[36,1461924581210096438202],[38,2065054982004014160426],[52,1461924686763212704746],[54,2065055034780572293770]],
    [[2,91342599179734307109,36570391158088747026],[3,91342651956292440453,36570496711205013570],[7,91914269359875777066,91914322136433910410]],
    [[18,64314246015982781733,133550345882605359384],[19,64314298792540915077,133550451435721625928],[22,59778558241259021349,59778611017817154693],[36,253649333581078604730],[52,253649439134194871274]],
    [[2,2295684336514325744154,1129259628449570181138],[3,2295684442067442010698,1129259734002686447682],[5,1018054815708068488842],[18,2130312158197130725914,1019011512870025187352],[19,2130312263750246992458,1019011618423141453896],[20,1128734435725445998986],[36,1128734382948887865642],[37,1018054762931510355498],[52,1128734435725445998986],[53,1018054815708068488842]]] (by decide +kernel)

theorem checked10x152 : Ready true ((openBook10.drop 152).take 8) := by
  exact verified [
    [[2,1110503547774468074010],[3,1110503653327584340554],[5,962930756269003482762],[18,3601462516073864407578],[19,3601462621626980674122],[20,3564569344585777326474],[36,1452981634116318926709],[37,512009379596000710005],[52,1452981686892877060053],[53,512009432372558843349],[69,3563995359933659393826,962788276054718066472]],
    [[2,1419468496611948309018,534613887307813978401],[3,1419468602165064575562,534613940084372111745],[36,2043304466073057249141],[52,2043304518849615382485]],
    [[18,70088001475761187482],[23,70141921525987448085],[87,132683515104521790789,141906212041241306136]],
    [[22,70155537877985813829],[38,146432881621594019109,73094002494429303072],[54,146432934398152152453,73094055270987436416]],
    [[3,14351364526443271557,15798786922016899170],[5,4871000338288830090,1966965828954327074],[18,4434385370406077733,9083870399581462680],[20,2046346170433575210,5625915126315819656],[35,5306069392818590193,1632827543808201972],[37,6925820444835589818],[39,4749672528698594613],[52,6956911335134218197],[54,1493728327778203077],[69,1778659069534691106,4805134094226775944],[71,8127636132020143893,4798871275994965512],[86,15005582741064400197,1758093804048783618]],
    [[3,15569038469834743977,15569173709764960418,15788026001715832233],[6,14349876887210891778,15788026001715832233],[7,14376898484975127042,15801536800597968297],[18,15136696204141863078,15136725890955813032,16004202082364892582],[22,14782225749973539336,16004202082364892582],[23,14809247347737774600,16017712881247028646],[35,14129464388260211442,13913294904680917752],[36,15571847722043712930,14160769683326257686],[37,15140103590676343992,15571848821555340705],[52,15570018134695093218,15139509854397343140],[53,15139505456350832040,13944699155793463881]],
    [[1,14074110574871159430,4347123729579157545,2279975898663854410],[3,14075302445475670602],[5,14350168257792252165,15800897984342230050],[7,14078967117731041605,7174345257085264026],[18,4347421697230285338],[20,4434086303243322885,9084398165162795400],[22,4351626229694896170,7822869100985344149]],
    [[1,8936362118622218409,8291488653326361222,13549248803747355018],[4,3982889612157356322,3986267311877890338,3982880816064334086],[5,3984015512064197922,8900350913788987545],[6,3990770911505256738,8903728613509521561]]] (by decide +kernel)

theorem checked10x160 : Ready true ((openBook10.drop 160).take 8) := by
  exact verified [
    [[1,114366808071972525129,114367230284437591305,36609926297689006185,55057114574096179482],[18,36610998321526089882,36611209427758623258]],
    [[3,142322871972587573397,133128798622073963586],[4,142323083078820106773,133129220834539029762],[7,146736399607418884245,146736610713651417621],[35,140805311730277228794,129454547421392029170],[36,140805945048974828346,129454758527624562546]],
    [[1,87379025787849822294,105790159978504130841,87343420302841090330],[6,87086284115488825425,87086706327953891601,87050259716516356185],[18,91951230542755408026,91951441648987941402]],
    [[18,127980097930479544410,127980520142944610586],[19,225780231154612217928,253354598494132502694],[20,225780653367077284104,253354809600365036070],[21,244300318151486055978]],
    [[19,248742978446406975594,248934381430570308714],[20,248743400658872041770,248934803643035374890],[35,248502032567807267937,248022401406515347560],[36,248502454780272334113,248022823618980413736],[53,221698393192536518378],[69,221698604298769051562]],
    [[1,947212774655531546,974332228954638921],[2,889593967313462438,982243215116489298],[3,889690724336706722,982247613163000410],[4,947731744143841802,974367413326727769],[23,109640000987089482,346878326377865388],[24,238793034832257198,510063444126017580],[39,127566438566382138,347960245819598904],[40,117553186172195409,505867707754416696],[52,330948601914616776,109169410010399718],[56,117557584218706521,506026037428816584],[71,109675185359178330,347709557168464800],[88,242157540413254818,512944164590792100],[103,141024460890372618,357372065353366104]],
    [[1,8936704066738457162,4420873472012363046],[2,8940332455110123938,4423842153407354970],[3,4513910847428450513,4423837755360843858,8944611754365424218],[4,4510928971893925637,4420855879826318598,8938054267017364902],[23,8130155113159387182,3865535437589862936],[24,17661525645726459300,17697486273024517413,17655671845820172872],[39,8130181501438453818,3861933437497271460],[40,17664705433353984600,17700454954419509337,17659300234191839648],[52,15009337573273274322,15016066584435266502],[55,3861924641404249248,3860246786660262309],[56,17700450556372998225,17664705433353984600,13936636437030642084],[71,3865500253217774088,3856671174846728793],[72,17697468680838472965,17661525645726459300,13937243367449168472]],
    [[1,4401473688851851802,8226467933706065286],[5,8226397564961887494,4403857430060870234],[6,8944237920411979938,9091176654348031398],[7,8971259518176215202,9118198252112266662],[22,13939006984096494222,8077850245514405253],[23,13966028581860729486,8091361044396541317],[69,8079265316979355554,3841376968104382368],[70,13939574332096426914,3826379629501490436],[71,13966595929860662178,3839890428383626500]]] (by decide +kernel)

end Chroma.Short.Opened
end

/- OpenRows10x48 -/
section
namespace Chroma.Short.Opened

theorem checked10x48 : Ready true ((openBook10.drop 48).take 8) := by
  exact verified [
    [[2,16288840220988100190907,16288841065413030324411],[3,16288840326541216457451,16288841170966146590955],[4,18018237571994764348203,18018237624771322481547],[5,18018239260844624612907,18018239313621182746251],[6,15712388370330559328811,15712389267532047595659],[7,15712428902727205700139,15712429799928693966987],[18,16288840227585169957566,16288841072010100091070],[19,16288840333138286224110,16288841177563216357614],[20,18018237578591834114862,18018237631368392248206],[21,18018239267441694379566,18018239320218252512910],[22,15712388376927629095470,15712389274129117362318],[23,15712428909324275466798,15712429806525763733646]],
    [[36,71134484309741166824370,71134484313039701707704],[37,71134485998591027089074,71134486001889561972408],[41,32526113878807555162737,32526114723232485296241,32526113885404624929396],[52,71134484415294283090914,71134484418592817974248],[53,71134486104144143355618,71134486107442678238952],[57,32526113931584113296081,32526114776009043429585,32526113938181183062740],[73,27171844340454405319458,27171844396529498336136],[89,27171846029304265584162,27171846085379358600840]],
    [[2,945760767296412459579,278232792898017591987],[3,945760925626086859467,278232898451133858531],[4,3850950120078733039383,3850950225631849305927],[5,3850950964503663172887,3850951070056779439431],[9,365341619201103434007,365343413604079965255],[18,945760773893482226238,278232802793622241980],[19,945760932223156626126,278232908346738508524],[20,3850950123377267922717,3850950228930384189261],[21,3850950967802198056221,3850951073355314322765],[25,365341622499638317341,365343416902614848589],[36,3619645391650642220913,3619645398247711987572],[37,3619646236075572354417,3619646242672642121076],[40,133415394024434909553,133417089471364940916],[52,3619645444427200354257,3619645451024270120916],[53,3619646288852130487761,3619646295449200254420],[56,133415446800993042897,133417142247923074260]],
    [[2,33633103035580763218491,23447271291921495524019],[3,33633103193910437618379,23447271397474611790563],[4,17741539788588338291499,17741539841364896424843],[5,17741542321863128689707,17741542374639686823051],[9,8337446736335140725282,8337447633536628992130],[18,33633103042177832985150,23447271301817100174012],[19,33633103200507507385038,23447271407370216440556],[20,17741539795185408058158,17741539847961966191502],[21,17741542328460198456366,17741542381236756589710],[25,8337446739633675608616,8337447636835163875464],[36,17731163594002913731506,17731163597301448614840],[37,17731166127277704129714,17731166130576239013048],[40,15420780287860716184098,15420781135584181200936],[52,17731163699556029998050,17731163702854564881384],[53,17731166232830820396258,17731166236129355279592],[56,15420780340637274317442,15420781188360739334280]],
    [[2,15112878230316742517307,15112879074741672650811],[3,15112878388646416917195,15112879233071347050699],[4,15085208641971746939691,15085208694748305073035],[5,15085211175246537337899,15085211228023095471243],[9,5681115589718549373474,5681116486920037640322],[18,15112878236913812283966,15112879081338742417470],[19,15112878395243486683854,15112879239668416817358],[20,15085208648568816706350,15085208701345374839694],[21,15085211181843607104558,15085211234620165237902],[25,5681115593017084256808,5681116490218572523656]],
    [[2,17764598605708572403899],[3,17764598711261688670443],[4,60224392569056521792395],[5,60224394257906382057099],[8,8333843863230311277099,8333844707655241410603],[9,22501375657429244486187,22501375710205802619531],[18,17764598612305642170558],[19,17764598717858758437102],[20,60224392575653591559054],[21,60224394264503451823758],[24,8333843869827381043758,8333844714252311177262],[25,22501375664026314252846,22501375716802872386190]],
    [[36,17717713524446513682225,17717713531043583448884],[37,17717714368871443815729,17717714375468513582388],[41,61459746529684033020210,61459748218533893284914,61459746532982567903544],[52,17717713682776188082113,17717713689373257848772],[53,17717714527201118215617,17717714533798187982276],[57,61459746688013707420098,61459748376863567684802,61459746691312242303432],[73,61427464973845637538594,61427465029920730555272],[89,61427467507120427936802,61427467563195520953480]],
    [[2,3597499157086751860923],[3,3597499262639868127467],[9,1455944256102734923299,1416751970616595091751],[18,3597499163683821627582],[19,3597499269236937894126],[25,1455944265998339573292,1416751973915129975085],[36,3545618530505791810488],[40,3619547929840445006514,3619547933138979889848],[52,3545618636058908077032],[56,3619548035393561273058,3619548038692096156392]]] (by decide +kernel)

theorem checked10x56 : Ready true ((openBook10.drop 56).take 8) := by
  exact verified [
    [[36,3619408882301461500849,3863450994441020513073],[37,3619411415576251899057,3863452683290880777777],[41,1406465633618950443633,1406466478043880577137],[52,3619408987854577767393,3863451152770694912961],[53,3619411521129368165601,3863452841620555177665],[57,1406465686395508576977,1406466530820438710481]],
    [[2,282051779411336069691,942663201148402739379],[3,282051937741010469579,942663306701519005923],[5,33892985786453306403,1714001693428048809603],[7,33927888683565442083,33927941460123575427,1748468541820795932711],[18,282051786008405836350,942663211044007389372],[19,282051944338080236238,942663316597123655916],[21,33892995682057956396,1714001703323653459596],[23,33927898579170092076,33927951355728225420,1748468545119330816045],[36,27189129251481101106,2153236059743153625912],[38,27197854975759135026,27197858274294018360,2180368414612189704306],[52,27189287581155500994,2153236218072828025800],[54,27198013305433534914,27198016603968418248,2180368467388747837650],[71,3854349183310191848226,3854349239385284864904],[86,3633179094459484782114,3633179150534577798792]],
    [[2,3602458680205703975991,1108714930428122055027],[3,3602458838535378375879,1108714983204680188371],[5,901192261376560942371,901192314153119075715,1326592712030295497763],[7,901209149875163612451,901209202651721745795,1326066916773799776291],[9,976326658385046831651,976326711161604964995,1253087228304220301331],[18,3602458683504238859325,1108714940323726705020],[19,3602458841833913259213,1108714993100284838364],[21,901192271272165592364,901192324048723725708,1326592721925900147756],[23,901209159770768262444,901209212547326395788,1326066926669404426284],[25,976326668280651481644,976326721057209614988,1253087238199824951324],[36,3550578045928162531122,3550578049226697414456,548395217727429886770],[38,3550582268052813198642,3550582271351348081976,548263768913305956402],[40,3573413829313751099442,3573413832612285982776,530001954998773580337],[52,3550578204257836931010,3550578207556371814344,548395376057104286658],[54,3550582426382487598530,3550582429681022481864,548263927242980356290],[56,3573413987643425499330,3573413990941960382664,530002113328447980225]],
    [[2,2126574194695665359415,4059618365897229552243],[3,2126574353025339759303,4059618418673787685587],[5,1250535947911406378007,1250536053464522644551],[7,955038991769357969451,955039044545916102795],[9,1804040142074281732395,1804040194850839865739,3854001862980138830355],[18,2126574197994200242749,4059618375792834202236],[19,2126574356323874642637,4059618428569392335580],[21,1250535951209941261341,1250536056763057527885],[23,955038998366427736110,955039051142985869454],[25,1804040148671351499054,1804040201447909632398,3854001872875743480348],[36,520734250653082538865,520734257250152305524],[38,3766986774441367351986,3766986777739902235320],[40,1922174234324163053937,1922174240921232820596,2079223338317836388913],[52,520734303429640672209,520734310026710438868],[54,3766986879994483618530,3766986883293018501864],[56,1922174287100721187281,1922174293697790953940,2079223496647510788801]],
    [[2,3597499157086751860923],[3,3676279873302532805319,3676280717727462938823],[4,918492126861601362759,4064051508819500468115],[5,918494660136391760967,4064052353244430601619],[7,3671321212200696865323,3671322056625626998827],[18,3597499163683821627582],[19,3676279876601067688653,3676280721025997822157],[20,918492130160136246093,4064051518715105118108],[21,918494663434926644301,4064052363140035251612],[23,3671321218797766631982,3671322063222696765486]],
    [[4,2299220346118038104931,2287835131910831024919],[5,2299222034967898369635,2287836820760691289623],[6,2133224982202405139043,2121839767995198059031],[7,2133252003800169374307,2121866789592962294295],[20,2299220356013642754924,2287835135209365908253],[21,2299222044863503019628,2287836824059226172957],[22,2133224992098009789036,2121839771293732942365],[23,2133252013695774024300,2121866792891497177629]],
    [[2,2301321807507841254075,2301322651932771387579,2289729608037675602547],[3,2301321913060957520619,2301322757485887654123,2289729660814233735891],[4,3906392787201202596651,3906392839977760729995,3894612492077849667363],[5,3906394476051062861355,3906394528827620994699,3894613336502779800867],[18,2301321814104911020734,2301322658529841154238,2289729617933280252540],[19,2301321919658027287278,2301322764082957420782,2289729670709838385884],[20,3906392793798272363310,3906392846574830496654,3894612501973454317356],[21,3906394482648132628014,3906394535424690761358,3894613346398384450860],[36,967662399006030037938,2087965387045032995634],[37,967664932280820436146,2087967075894893260338],[52,967662504559146304482,2087965545374707395522],[53,967665037833936702690,2087967234224567660226]],
    [[1,1234856934089522555439,1235086617670518868527],[5,1382507495151931300485,1991709407950547470977],[8,3859337471852363325963,3628467645353014011219],[9,3859769817416591090187,3629116163699355952467],[20,1825229300144603732517,1991709361771059104292],[22,3647948363564453115918,3853152240658541589852],[23,3647975385162217351182,3853192773055187961180],[72,1018540653612499676064,3872747394940684866906],[73,1018972999176727440288,3872963567722799043930],[86,585791454268136537760,3651454020050178090330],[87,585818475865900773024,3651467530849060226394],[104,1466765049209980958850,2124199628911173906984],[105,1467413567556322900098,2124631974475401671208],[120,1466792070807745194114,2124240161307820278312],[121,1467440589154087135362,2124672506872048042536]]] (by decide +kernel)

theorem checked10x64 : Ready true ((openBook10.drop 64).take 8) := by
  exact verified [
    [[8,3637976542967446053387,557375714242758121635],[9,3638408888531673817611,557808059806985885859],[22,991617216947861764110,1397516886601290068652],[23,991644238545625999374,1397543908199054303916],[40,3637976592445469303352,3568527774462267067056],[41,3638408938009697067576,3569176292808609008304],[54,991617414859954763970,974522048642076392160],[55,991644436457718999234,974562581038722763488],[72,520478563622090124192,3914691792116079362856],[73,520910909186317888416,3915124137680307127080],[86,1249874240923089682080,2098640343128980634754],[87,1249901262520853917344,2098667364726744870018],[104,3897123580922627864706,2289067404070105068072],[105,3897772099268969805954,2289499749634332832296],[120,3897150602520392099970,2289107936466751439400],[121,3897799120866734041218,2289540282030979203624]],
    [[8,3767104960946237024931,3767118471745119160995],[9,3767537306510464789155,3767550817309346925219],[22,954724097136720525996,954940269918834703020],[23,954751118734484761260,954967291516598938284],[40,912183117046793579184,912196627845675715248,1295247272695171847544],[41,912831635393135520432,912845146192017656496,1295679618259399611768],[54,3630637022476553566944,3630853195258667743968,475182362424021988818],[55,3630677554873199938272,3630893727655314115296,475209384021786224082],[70,364428836533560327072,4002373310045207406996],[71,364455858131324562336,4002386820844089543060],[88,1405923968011619479200,2120333427169521976929],[89,1406356313575847243424,2120549599951636153953],[104,323068711041136571730,1257205349050568357208],[105,323717229387478512978,1257637694614796121432],[120,323095732638900806994,1257245881447214728536],[121,323744250985242748242,1257678227011442492760]],
    [[1,1817247529623237654,1640020548877140297,2752853859535274314],[2,7512392306068325010,7512314240742752805,7512323036835775010],[3,7080099518398693986,7080021453073121925,7080083025724277378],[18,7499729230651205784,7499647866790750245,7499663259953539112],[19,7067436442981574760,7067355079121119365,7067423248842041480]],
    [[2,8877831816140503194,7512586919626440993,4269731305126117922],[3,9094057374812813418,7080294131956810113,4486009640355775106]],
    [[2,3964599236229270057,5222022723991286949,8864603591742784870],[3,4396997577015167625,4789677159763522725,9080829150414898582]],
    [[18,3966169338833472170],[19,4402912949572609413,7125918366951397542,16349642247532373401],[35,8296920240767572074,8953544186829505170,13584445270463907237]],
    [[2,8899505389347226266,4000623635201739297,7543566759247786018],[3,9115730948019536490,4433021975987636865,7111326748136091778],[18,8873328216513124506,3973608634507270692,7557084155199676456],[19,9089553775185434730,4406006975293168260,7124844144087982216]],
    [[1,222107945880726057,345130102889694489,223519718810903850],[3,137476336867529877],[19,533793104076706965],[20,309101305870714137,318071121730114824,525241102635861764],[22,300057822732227850,243306530064273561,300093007104316698],[52,79483695572067729,83986195687806354,77239592339775894],[54,101447539848549525]]] (by decide +kernel)

end Chroma.Short.Opened
end

/- OpenRows9x64 -/
section
namespace Chroma.Short.Opened

theorem checked9x64 : Ready false ((openBook9.drop 64).take 8) := by
  exact verified [
    [[4,45994601,25092502,25092454,4120962,4051521],[5,45996137,25093270,25093222,4121730,4053057],[18,46093862,25143577,25142809,4171800,4150308],[19,46093958,25143625,25142857,4171848,4150404],[36,58791858,46238641,29509490,58870708,54626168,54668145],[37,58793394,46239409,29511026,58871476,54627704,54668913],[52,58791906,46238689,29509586,58870756,54626264,54668241],[53,58793442,46239457,29511122,58871524,54627800,54669009]],
    [],
    [],
    [[18,2058278,2048548,3113240,3118105,2048536],[19,2058374,2048644,3113288,3118153,2048584],[20,2920857,2917672,2917768,1860246,1853972],[36,3282805,3490608],[52,3282901,3490752]],
    [[2,841238,846121,1950241,3064082],[3,841286,846217,1950337,3064130],[18,989465,992806,2050084,3114008],[19,989513,992902,2050180,3114056]],
    [[37,56663477,59797114,36854896],[53,56663525,59797210,36854992]],
    [[4,13428246,13428294,13429290,13429386,13492770]],
    [[18,51320102,53418265,61838373,56584218],[19,51320198,53418313,61838469,56584266],[20,55514725,55514773,59713834,59713930]]] (by decide +kernel)

theorem checked9x72 : Ready false ((openBook9.drop 72).take 8) := by
  exact verified [
    [[3,59565461,52292234,53400130,55368298,52289921],[18,49489253,16214570,16488472,32709274,16213028]],
    [[3,48158806,32367785,47106114,30262401],[4,48158998,32368169,47106306,30262785],[54,5290453,17414336],[70,5290837,17414912]],
    [[19,4154442,37687445,12552280,4167813,8340644],[20,4154634,37687829,12552472,4168197,8341028]],
    [[1,16307542,53417305,16312458,53420586,16050857,52374182],[5,16307542,16050857,62785553],[20,53417305,52374182,50102852]],
    [[1,3103257,1018442,3172397,2073894,2033037],[2,3105957,1024418,3172409,2070618,2036337],[3,1008037,2073762,1807065,1020506,1251537],[4,1002073,2071050,1804197,1017254,1255173]],
    [[22,3421838,3307564,3487772,3814444,3684685],[23,3458702,3332140,3524636,3851308,3721549],[38,3175861,2208432,2208948,1210488,3193466,1208688],[39,3200437,2220720,2221236,1235064,3205754,1233264]],
    [[5,3099045,1017354,3185825,1285721,3189841],[6,3105189,1020426,3191969,1291865,3192913],[21,3300381,3186317,3173710,3255342,3771420,3558444],[22,3306525,3192461,3176782,3258414,3780636,3567660],[53,3169765,3804384],[54,3175909,3813600]],
    [[1,1024294,2074185,3103110,3103322,1004057,2033225],[2,1024090,2074017,3103314,3103142,1003685,2033057],[3,1287621,2317001,1003681,1024082],[4,1288017,2317217,1004041,1024262]]] (by decide +kernel)

theorem checked9x80 : Ready false ((openBook9.drop 80).take 8) := by
  exact verified [
    [[21,15240494,46280076,13913629,29433420],[22,15249710,46283148,13922845,29439564],[37,15240314,46280304,13913269,29433264],[38,15249530,46283376,13922485,29439408]],
    [[22,50091609,16687396,33362504,33335718,16601624],[38,50091429,16687192,33362336,33335898,16601252]],
    [[53,46182090,29384133,6687968],[54,46185162,29390277,6697184],[69,46182306,29384529,6688520],[70,46185378,29390673,6697736]],
    [[21,257973853,261139886,321195340],[22,257979997,261142958,321204556],[37,261119413,257994362,322243952],[38,261125557,257997434,322253168],[69,794976089,662570504],[70,794982233,662573576]],
    [[6,3876441,3348642,1030565,2044165,3351633],[7,3901017,3360930,1042853,2081029,3376209],[38,1847930,1127600,2242672,2896309,1194160],[39,1884794,1164464,2279536,2933173,1231024]],
    [[4,41902757,29331802,29319514,12550410,8339973],[5,41904293,29332570,29320282,12551178,8341509],[6,41887397,29301082,29300314,12523530,8332293],[7,41911973,29313370,29312602,12535818,8356869]],
    [[52,50485209,7362514,11578337,37356504,50441190],[53,50486745,7364050,11579105,37358808,50441958]],
    [[1,49239641,49240409,48169606,31435174,31434406,32440649],[2,49240402,49239634,47153830,47155366,31434401,31435169,31433378]]] (by decide +kernel)

theorem checked9x88 : Ready false ((openBook9.drop 88).take 8) := by
  exact verified [
    [[23,866933081,866932313,330187336,861710758],[36,331372409,599829430,331694900],[37,331373945,599830198,331697204],[71,467851097,199934728],[87,467852633,199937032]],
    [[1,587174489,587176025,618635654,618636422,301949350,418337353],[2,315576997,315578533,567255386,567256154,891225713,891226481],[38,907841954,149829296,959210065,959211601,81607024]],
    [[39,198992290,199116448,132944465,132946001,133007696],[52,57694181,61909978,58016720],[53,57695717,61910746,58019024]],
    [[20,520132445,788556718,860439324],[21,520133981,788557486,860441628],[36,792745909,528526202,64308080],[37,792747445,528526970,64310384],[39,592204453,592205989,601711010,601711778,327983450,334402129]],
    [[39,16556450,30168629,30169397,30237750,16680096]],
    [[1,1020454,2074185,3103110,3106202,1007897,2040905],[2,1017370,2071137,3106194,3103142,1001765,2037857],[19,1091277,2120142,369372,676332],[23,709037,1104398,385628,709036,385630,2155789],[35,1088241,2123250,363252,673272],[39,705977,1107506,379508,705976,379510,2152753]],
    [],
    [[5,452937290,452937122,184485386,184485026,637503877,100600069,100599889],[6,452940362,452940194,184488458,184488098,637510021,100606213,100606033],[53,741125318,741125330,156045016,471620833],[54,741128390,741128402,156054232,471626977],[69,741125894,741125906,156045208,471621409],[70,741128966,741128978,156054424,471627553]]] (by decide +kernel)

theorem checked9x96 : Ready false ((openBook9.drop 96).take 8) := by
  exact verified [
    [[3,452941977,452945061,637510758,285167777,553623634],[4,452942361,452945445,637510950,285168161,553623826]],
    [[5,843012489,843012681,843012513,968819786,826254726,914295301],[6,817849497,817849509,817849881,981405830,813668442,901718113]],
    [[5,595544473,658446473,658446881,457123090,331318682]],
    [],
    [[19,50357725,55910604],[20,50358109,55911180],[22,36730269,36730461,19970158,19970670],[35,50357749,55910640],[36,50358133,55911216],[38,36730293,36730485,19970170,19970682]],
    [[1,331306566,331306374,595569033,595569225,121574537,188688454],[2,331306578,331306386,595569057,595569249,121574561,188688466],[3,331306086,331306074,595568793,595568805,121574537,188688454],[4,331306278,331306266,595569177,595569189,121574921,188688646]],
    [[19,50484957,50440686,59326924],[20,50485149,50441070,59327308],[21,49307037,49307229,24938565,45892746,32550510,32550318],[35,50484981,50440698,59326960],[36,50485173,50441082,59327344],[37,49307061,49307253,24938577,45892770,32550522,32550330]],
    [[19,253798638,252728541,131399884],[20,253799214,252729117,131400460],[21,238855242,222058629,750650888,477956164],[35,253798650,252728565,131399920],[36,253799226,252729141,131400496],[37,238855266,222058641,750650912,477956176]]] (by decide +kernel)

theorem checked9x104 : Ready false ((openBook9.drop 104).take 8) := by
  exact verified [
    [[6,897558938,897559142,977228938,977229346]],
    [],
    [[3,13587865,13609574,31391877]],
    [[23,191944285,456507916],[39,191944309,456507952],[55,127690886,127819928,191665225,191665249,191729764]],
    [[6,809474566,809474578,891267353,976180762,851382434,809461001,830414929]],
    [[4,146741542,896502297,318719521,570394898,75441689,75441701,983516454,983516442]],
    [[23,229693021,477479436],[39,229693045,477479472]],
    [[1,890218566,809456905,960472649,910121350,809478662,974083209],[2,890218578,809456929,960472673,910121362,809478674,974083233],[6,811574553,811574565,253523337,253523361,816798246,816798234]]] (by decide +kernel)

theorem checked9x112 : Ready false ((openBook9.drop 112).take 8) := by
  exact verified [
    [[3,181376393,181376417,332342681,332342693,600775270,600775258],[53,84699721,168596870,632047713,442270866]],
    [[4,54503686,733937946,54482441,54482465,394199589]],
    [[1,779573645,227517574,517966214,240080969,770655817],[2,779573681,227517586,517966226,240080993,770655841],[3,785340809,785340833,248482374,248482386,500147782,231687561]],
    [[5,49026214,49026586,49022470,31205477,31205669,31197449]],
    [[22,753039709,483505838,517026844],[23,199289198,131126301,131126941,199288878],[38,753039733,483505850,517026868],[39,199289210,131126325,131126965,199288890],[55,973916870,973916882,816767204,890029513]],
    [[37,20748441,37512294,29104657,41690402],[53,37508241,24946789,45896858,45876362,24905797],[69,37508625,24946981,45897242,45876746,24905989]],
    [[1,58435654,62890374,116889225,167471430,62346377,58675785],[2,58435666,62890386,116889249,167471442,62346401,58675809],[5,657954470,657954458,390046854,390046866,456878425,456878437]],
    [[7,51357025,51357073,35612710,35612806,51337874,51337826,19895321],[36,50355061,55905072],[52,50355157,55905216]]] (by decide +kernel)

theorem checked9x120 : Ready false (openBook9.drop 120) := by
  exact verified [
    [[1,29317225,29320345,41912358,41918502,29312025]],
    [[1,29136489,29137257,29102729,41689414,41707158],[4,29332073,41902486,41902438,37691778,20910657],[5,29333609,41903254,41903206,37692546,20912193]]] (by decide +kernel)

end Chroma.Short.Opened
end

/- OpenRows10x32 -/
section
namespace Chroma.Short.Opened

theorem checked10x32 : Ready true ((openBook10.drop 32).take 8) := by
  exact verified [
    [[7,221781526167201442179,241159341085393273131],[8,221889612558258383235,241213384280921817387],[23,221781324956573559372,241158925469997973614],[24,221889411347630500428,241212968665526517870],[55,221781383230689831618,241086928349099639016],[56,221889469621746772674,241195014740156580072],[71,221781808741689781128,241087558369262355234],[72,221889895132746722184,241195644760319296290]],
    [[7,3892473123925173327171,1019525256379573519011],[8,3892527167120701871427,1019687385966159004323],[23,3892473133820777977164,1019525266275178169004],[24,3892527177016306521420,1019687395861763654316],[55,3598688192050775124168,3892395223526345468610],[56,3598796278441832065224,3892503309917402409666],[71,3598688822070937840386,3892395649037345418120],[72,3598796908461994781442,3892503735428402359176],[121,1240387113638908848264,1240387321446606498306],[137,1240495200029965789320,1240495407837663439362]],
    [[5,243292688312395935363,77619138256124386659],[7,221781244692224731779,131487819299057353059],[8,221889331083281672835,131649948885642838371],[21,243292698208000585356,77619148151729036652],[23,221781254587829381772,131487829194662003052],[24,221889340978886322828,131649958781247488364],[53,253114903859765206212,77564881755340054242],[55,221781383230689831618,61164727943565469896],[56,221889469621746772674,61326857530150955208],[69,253115530581393039105,77565307266340003752],[71,221781808741689781128,61165357963728186114],[72,221889895132746722184,61327487550313671426]],
    [[6,129233345473092433443,61408910784397325451],[7,129260419847414802051,61449390404485563435],[22,129232510943766952236,61407228531606827406],[23,129259585318089320844,61447708151695065390],[36,129241822707742567218,61430070885673878456],[37,129243514856137715256,61432600861929393330],[52,129228470238534867906,61403154841025909736],[53,129230162386930015944,61405684817281424610],[70,129232780324115757858,61191327328864711560],[71,129259854698438126466,61231806948952949544],[86,129234472472510905896,61193857305120226434],[87,129261546846833274504,61234336925208464418]],
    [[6,221755296217809204771,241012428739736269851],[7,221782370592131573379,241026045091734672459],[22,221754461688483723564,241010746486945771806],[23,221781536062806092172,241024362838944174414],[70,221754731068832529186,240992986075622322984],[71,221781805443154897794,241020060449944691592],[86,221756423217227677224,240995516051877837858],[87,221783497591550045832,241022590426200206466]],
    [[2,99155937985525134271035,99156168513531060717627],[3,99155938143854808670923,99156168671860735117515],[4,311634760126700720366379,311634989863058274812811],[5,311634762659975510764587,311634992396333065211019],[6,316320241869133044658455,316320243557982904923159,255964909004325183910467],[7,316320282401529691029783,316320284090379551294487,255964922515124066046531],[8,117759623767312417628439,117759623872865533894983,935320762820859546773523],[9,117760272285658759569687,117760272391211875836231,935321195166423774537747],[18,99155937992122204037694,99156168520128130484286],[19,99155938150451878437582,99156168678457804884174],[20,311634760133297790133038,311634989869655344579470],[21,311634762666572580531246,311634992402930134977678],[22,316320241872431579541789,316320243561281439806493,255964909014220788560460],[23,316320282404828225913117,316320284093678086177821,255964922525019670696524],[24,117759623770610952511773,117759623876164068778317,935320762830755151423516],[25,117760272288957294453021,117760272394510410719565,935321195176319379187740],[36,319906976596280898360177,319907003617878662595441,135707083319534301554484],[37,319906979129555688758385,319907006151153452993649,135707084163959231687988],[38,318597261636229978534578,318597478656735557728440],[39,318597302168626624905906,318597519189132204099768],[40,128079424232024041529778,128079424235322576413112,984898706044929661698609],[41,128080072750370383471026,128080072753668918354360,984899138390493889462833],[52,319906976649057456493521,319907003670655220728785,135707083477863975954372],[53,319906979182332246891729,319907006203930011126993,135707084322288906087876],[54,318597261741783094801122,318597478762288673994984],[55,318597302274179741172450,318597519294685320366312],[56,128079424337577157796322,128079424340875692679656,984898706203259336098497],[57,128080072855923499737570,128080072859222034620904,984899138548823563862721],[70,369321197753842512575250,369321197757141047458584,532187734225563483157281],[71,369321238286239158946578,369321238289537693829912,532187761247161247392545],[72,133940878463290603416354,133940892030164578569096],[73,133941526981636945357602,133941540548510920510344],[86,369321199442692372839954,369321199445990907723288,532187736758838273555489],[87,369321239975089019211282,369321239978387554094616,532187763780436037790753],[88,133940880152140463681058,133940893719014438833800],[89,133941528670486805622306,133941542237360780775048],[104,250653453550456671547938,250653454450956694698120],[105,250654102068803013489186,250654102969303036639368],[120,250653480572054435783202,250653481472554458933384],[121,250654129090400777724450,250654129990900800874632]],
    [[2,19766272370787366474039,21529811748063672341619],[3,19766272529117040873927,21529811800840230474963],[4,61921402899074801740587,61921416462650242009995],[5,61921404587924662005291,61921418151500102274699],[6,61755407535159168774699,61755408432360657041547],[7,61755434556756933009963,61755435453958421276811],[18,19766272374085901357373,21529811757959276991612],[19,19766272532415575757261,21529811810735835124956],[20,61921402905671871507246,61921416469247311776654],[21,61921404594521731771950,61921418158097172041358],[22,61755407541756238541358,61755408438957726808206],[23,61755434563354002776622,61755435460555491043470],[36,62796254247246932093874,62796267761344349113272],[37,62796255936096792358578,62796269450194209377976],[38,62630258883331299127986,62630259731054764144824],[39,62630285904929063363250,62630286752652528380088],[52,62796254352800048360418,62796267866897465379816],[53,62796256041649908625122,62796269555747325644520],[54,62630258988884415394530,62630259836607880411368],[55,62630286010482179629794,62630286858205644646632]],
    [[2,32743552463787409023351,32743554152637269288055,32743565974586291159415],[3,32743552516563967156695,32743554205413827421399,32743566027362849292759],[4,32702049664566640781079,32702049770119757047623,32702063175365522917143],[5,32702050508991570914583,32702050614544687181127,32702064019790453050647],[18,32743552467085943906685,32743554155935804171389,32743565977884826042749],[19,32743552519862502040029,32743554208712362304733,32743566030661384176093],[20,32702049667865175664413,32702049773418291930957,32702063178664057800477],[21,32702050512290105797917,32702050617843222064461,32702064023088987933981]]] (by decide +kernel)

theorem checked10x40 : Ready true ((openBook10.drop 40).take 8) := by
  exact verified [
    [[2,8541572576362870674039,8541573420787800807543],[3,8541572629139428807383,8541573473564358940887],[4,33292128154258193918763,33292141665057076054827],[5,33292129843108054183467,33292143353906936319531],[6,61460710011932248470039,61460710856357178603543],[7,61460723522731130606103,61460724367156060739607],[18,8541572579661405557373,8541573424086335690877],[19,8541572632437963690717,8541573476862893824221],[20,33292128160855263685422,33292141671654145821486],[21,33292129849705123950126,33292143360504006086190],[22,61460710015230783353373,61460710859655713486877],[23,61460723526029665489437,61460724370454595622941]],
    [[2,20056587627694068998715,20056601982917881268283],[3,20056587786023743398603,20056602141247555668171],[6,58213416500218378236459,58213417397419866503307],[7,58213443521816142471723,58213444419017630738571],[18,20056587634291138765374,20056601989514951034942],[19,20056587792620813165262,20056602147844625434830],[22,58213416506815448003118,58213417404016936269966],[23,58213443528413212238382,58213444425614700505230],[38,28398001728528592843314,28398002576252057860152],[39,28398028750126357078578,28398029597849822095416],[54,28398001886858267243202,28398002734581732260040],[55,28398028908456031478466,28398029756179496495304]],
    [[4,33294434010461548194579,33294447521260430330643,33294434116014664461123],[5,33294435699311408459283,33294449210110290595347,33294435804864524725827],[6,33128438646545915228691,33128439490970845362195,33128438752099031495235],[7,33128465668143679463955,33128466512568609597459,33128465773696795730499],[20,33294434020357152844572,33294447531156034980636,33294434125910269111116],[21,33294435709207013109276,33294449220005895245340,33294435814760129375820],[22,33128438656441519878684,33128439500866450012188,33128438761994636145228],[23,33128465678039284113948,33128466522464214247452,33128465783592400380492]],
    [[4,30635724967636529326875,30635738478435411462939,30635725073189645593419],[5,30635726656486389591579,30635740167285271727643,30635726762039505858123],[6,30469729603720896360987,30469730448145826494491,30469729709274012627531],[7,30469756625318660596251,30469757469743590729755,30469756730871776862795],[20,30635724974233599093534,30635738485032481229598,30635725079786715360078],[21,30635726663083459358238,30635740173882341494302,30635726768636575624782],[22,30469729610317966127646,30469730454742896261150,30469729715871082394190],[23,30469756631915730362910,30469757476340660496414,30469756737468846629454],[36,27083357721627303488433,27083371232426185624497,27083357728224373255092],[37,27083359410477163753137,27083372921276045889201,27083359417074233519796],[38,26917362357711670522545,26917363202136600656049,26917362364308740289204],[39,26917389379309434757809,26917390223734364891313,26917389385906504524468],[52,27083357827180419754977,27083371337979301891041,27083357833777489521636],[53,27083359516030280019681,27083373026829162155745,27083359522627349786340],[54,26917362463264786789089,26917363307689716922593,26917362469861856555748],[55,26917389484862551024353,26917390329287481157857,26917389491459620791012]],
    [[4,3850836382197909433131,1344920972730878413587],[5,3850838071047769697835,1344922661580738678291],[7,1990285092891343241763,1990285145667901375107,1250262618116834578983],[20,3850836388794979199790,1344920982626483063580],[21,3850838077644839464494,1344922671476343328284],[23,1990285102786947891756,1990285155563506025100,1250262621415369462317],[36,3619328942308563913650,1783724715316964563761],[37,3619330631158424178354,1783726404166824828465],[38,1986569656184104694322,1986569659482639577656,1240089151485339136626],[52,3619329047861680180194,1783724873646638963649],[53,3619330736711540444898,1783726562496499228353],[54,1986569814513779094210,1986569817812313977544,1240089204261897269970]],
    [[36,3840748417988637109170,3840748421287171992504],[37,3840750106838497373874,3840750110137032257208],[38,4043669921148954096306,4043670768872419113144],[39,501935591390145331890,501936439113610348728],[52,3840748523541753375714,3840748526840288259048],[53,3840750212391613640418,3840750215690148523752],[54,4043670026702070362850,4043670874425535379688],[55,501935696943261598434,501936544666726615272]],
    [[2,22708320669459850887867,22708321513884781021371],[3,22708320775012967154411,22708321619437897287915],[4,22666817078590710647595,22666817131367268780939],[5,22666818767440570912299,22666818820217129045643],[9,20361638917669030543911,20361639814870518810759],[18,22708320676056920654526,22708321520481850788030],[19,22708320781610036921070,22708321626034967054574],[20,22666817085187780414254,22666817137964338547598],[21,22666818774037640678958,22666818826814198812302],[25,20361638920967565427245,20361639818169053694093]],
    [[2,282051779411336069691,942663201148402739379],[3,282051937741010469579,942663306701519005923],[9,1472173003748275995159,1472173109301392261703,1472173848173206128663],[18,282051786008405836350,942663211044007389372],[19,282051944338080236238,942663316597123655916],[25,1472173007046810878493,1472173112599927145037,1472173851471741011997],[40,2125636450915144110705,2125636457512213877364,2125637295340074244209],[56,2125636503691702244049,2125636510288772010708,2125637348116632377553],[105,1623183174266806678050,1623184074766829828232],[120,1623007533881338872354,1623008434381362022536]]] (by decide +kernel)

end Chroma.Short.Opened
end

/- EarProof -/
section
namespace Chroma.EarGrid

def unpack (n k : ℕ) (f : Func) := f (k/n % n) (k % n) (k/n/n)

def toggle (m k : ℕ) := m ^^^ (1 <<< (k*8+7))

def restrict (n k : ℕ) (s : Bool) :=
  unpack n k (fun a b p => possible n a b p s)

def focus (n k : ℕ) :=
  unpack n k (fun a b p => possible n a b p false &&& priority n b p)

/-- A fork splits on the presence of an ear. A leaf gives the depth word
as a natural number in base four. -/
inductive Tree
  | L (w : ℕ)
  | B (k : ℕ) (yes no : Tree)

def verify (n : ℕ) (s : Bool) : Tree → ℕ → Bool
  | .L w, m => EarBits.check n w && (m &&& EarBits.block n w == 0)
  | .B k y z, m =>
    verify n s y (m &&& restrict n k s) && verify n s z (toggle m k)

/-- Here the ear is known to exist, and the path down the right spine
lists the possible values. The mask r tracks just this distinguished ear. -/
def initial (n : ℕ) : Tree → ℕ → Bool
  | .L _, r => r == 0
  | .B k y z, r =>
    verify n false y (start n false &&& focus n k) && initial n z (toggle r k)

def test (n : ℕ) (c : Tree) := initial n c (start n false &&& short n)
def testLong (c : Tree) := verify 12 true c (start 12 true)

abbrev Solved (n : ℕ) (E : EarFamily) :=
  ∃ d, Tiled n d ∧ Works E d ∧ (n = 12 → PlainTwelve d)

variable {n i j t k m : ℕ} {E : EarFamily} {s : Bool}

theorem unpack_eq (hi : i < n) (hj : j < n) (t : ℕ) (f : Func) :
    unpack n (code n i j t) f = f i j t := by
  have hn : 0 < n := by omega
  have div (q x : ℕ) (hx : x < n) : (q*n+x)/n = q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hx,Nat.zero_add]
  have md (q x : ℕ) (hx : x < n) : (q*n+x) % n = x := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
  rw [unpack,code,div _ _ hj,md _ _ hj,div _ _ hi,md _ _ hi]

theorem toggle_bit (ne : code n i j t ≠ k) (h : m.testBit (pos n i j t) = true) :
    (toggle m k).testBit (pos n i j t) = true := by
  have none : k*8+7 ≠ pos n i j t := by unfold pos; omega
  simp [toggle,Nat.testBit_xor,Nat.one_shiftLeft,h,none]

theorem Covers.inter {x y : ℕ} (hx : Covers n E x) (hy : Covers n E y) :
    Covers n E (x &&& y) := by
  intro a b p ab e
  rw [Nat.testBit_and,hx _ _ _ ab e,hy _ _ _ ab e]
  rfl

theorem finish (h : Rules n E s) (cover : Covers n E m) {w : ℕ}
    (hw : EarBits.check n w = true) (ok : m &&& EarBits.block n w = 0) : Solved n E := by
  obtain ⟨d,hd,pl,fail⟩ := EarBits.sound h.lo h.hi hw
  have good (a b p : ℕ) (ab : a < b) (e : E a b p) : Respects d a b p := by
    obtain ⟨_,hb,_,hp,hu,_⟩ := h.legal e
    by_contra hn
    have bad := fail _ _ _ ab hb hp hu hn
    have both : (m &&& EarBits.block n w).testBit (pos n a b p) = true :=
      by rw [Nat.testBit_and,cover _ _ _ ab e]; exact bad
    simp [ok] at both
  refine ⟨d,hd,?_,pl⟩
  intro a b p e
  rcases lt_or_gt_of_ne (h.legal e).2.2.1 with l|r
  · exact good _ _ _ l e
  simpa only [Respects,Nat.add_comm (d a) (d b)] using good _ _ _ r (h.flip e)

theorem verify_sound (h : Rules n E s) {c : Tree}
    (cover : Covers n E m) (ok : verify n s c m = true) : Solved n E := by
  induction c generalizing m with
  | L w =>
    rw [verify,Bool.and_eq_true,beq_iff_eq] at ok
    exact finish h cover ok.1 ok.2
  | B k y z iy iz =>
    rw [verify,Bool.and_eq_true] at ok
    by_cases hit : ∃ a b p, a < b ∧ E a b p ∧ code n a b p = k
    · obtain ⟨a,b,p,ab,e,rfl⟩ := hit
      apply iy _ ok.1
      apply cover.inter
      rw [restrict,unpack_eq (h.legal e).1 (h.legal e).2.1]
      exact possible_covers h ab e
    apply iz _ ok.2
    intro a b p ab e
    exact toggle_bit (fun eq => hit ⟨a,b,p,ab,e,eq⟩) (cover _ _ _ ab e)

theorem initial_sound (h : Rules n E false) {c : Tree}
    (ij : i < j) (e : E i j t)
    (hr : n ≠ 12 → ∀ a b p, E a b p → t ≤ p ∧ (t=p → arcGap n a b ≤ j))
    (active : m.testBit (pos n i j t) = true)
    (ok : initial n c m = true) : Solved n E := by
  induction c generalizing m with
  | L w =>
    rw [initial,beq_iff_eq] at ok
    simp [ok] at active
  | B k y z _ iz =>
    rw [initial,Bool.and_eq_true] at ok
    by_cases hit : code n i j t = k
    · subst k
      obtain ⟨hi,hj,_,_,ht,_⟩ := h.legal e
      apply verify_sound h _ ok.1
      apply (start_covers h).inter
      rw [focus,unpack_eq hi hj]
      exact (possible_covers h ij e).inter
        (priority_covers h hj (Nat.lt_succ_of_le ht) hr)
    exact iz (toggle_bit hit active) ok.2

theorem test_sound (h : Rules n E false) {c : Tree}
    (ij : i < j) (e : E i j t)
    (hs : if n = 12 then t ≤ 2 else i = 0 ∧ j+j ≤ n)
    (hr : n ≠ 12 → ∀ a b p, E a b p → t ≤ p ∧ (t=p → arcGap n a b ≤ j))
    (ok : test n c = true) : Solved n E := by
  apply initial_sound h ij e hr _ ok
  obtain ⟨hi,hj,_,_,ht,_⟩ := h.legal e
  rw [Nat.testBit_and,start_covers h _ _ _ ij e,
    short_bit h.hi hi hj (Nat.lt_succ_of_le ht) hs]
  rfl

end Chroma.EarGrid
end

/- CompleteMarked -/
section
/-! The marked classification needed in the proof.
There are no assumptions about smaller instances in this theorem. -/
namespace Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem show_all_plans : ShowPlans :=
  by intro l p ws m r d h e; exact h.success e

theorem marked_classification (G : Frame V) : G.KC :=
  classified_if_plans show_all_plans G

theorem two_marks (V : Type) [DecidableEq V] : TwoMark V :=
  twoMark_of_kc marked_classification

theorem Least.level (h : G.Least) : G.Level :=
  level_if_plans show_all_plans h

theorem no_large_marked (R : G.Routes) : ¬ LargeBad R :=
  (kc_induct (marked_cut_step V) (finish_large show_all_plans (bare_available V)) G).2 R

theorem marked_reduction [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.Level := by
  by_contra he
  exact hn (cubic_reduction A h3 eight_impossible (fun H hH => he ⟨H,hH.level⟩) h)

theorem four_of_level [Fintype V] (hl : ∀ H : Frame V, H.Level → False)
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2 :=
  cubic_reduction A h3 eight_impossible (fun H hH => hl H hH.level) h

end Chroma.Frame
end

/- FoldColor -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {x y p q u v : Fin 4 → V}

namespace FoldColor
variable {s : Table} {cs : List (ℕ × ℕ)} {miss : List (Finset ℕ)} {f : ℕ → V}

def Near (H : Frame V) (z : V) : Prop :=
  ∃ c : V → Hue, H.Proper c ∧ ∀ w ∈ H.verts, w ≠ z → ((H.nb w).image c).card = 2

theorem Covered.near (h : Covered s cs miss) (hf : H.Models s f)
    (i : ℕ) (hi : i ∈ cs.map Prod.fst) : Near H (f i) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  let t := PaintTest.unpack e.2
  let c := t ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have hc (j : ℕ) (hj : j < s.length) : c (f j) = t j :=
    congrArg t (hf.inj.leftInvOn_invFunOn (mem_range.mpr hj))
  have valid (w : V) (hw : w ∈ H.verts) :
      c w ∉ (H.nb w).image c ∧ (w ≠ f e.1 → ((H.nb w).image c).card = 2) := by
    rw [hf.verts] at hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have hj' := mem_range.mp hj
    have him : (H.nb (f j)).image c = (typed s j).image t := by
      rw [hf.nb j hj',image_image]
      exact image_congr fun k hk => hc k (h.2.2 j hj' k hk).1
    rw [him,hc j hj']
    obtain ⟨hn,h2⟩ := h.2.1 e he j hj'
    exact ⟨hn,fun he' => h2 (fun heq => he' (congrArg f heq))⟩
  refine ⟨c,?_,fun w hw => (valid w hw).2⟩
  intro z w hw he'
  exact (valid z (H.src hw)).1 (mem_image.mpr ⟨w,hw,he'.symm⟩)

theorem Covered.endpoint (h : Covered s cs miss) (hf : H.Models s f)
    (g : G.FoldGeom H x y p q u v) : ∃ i, Near H (u i) ∨ Near H (v i) := by
  let U := miss.toFinset.image (fun t => t.image f)
  have hU : U.card ≤ 3 := card_image_le.trans ((List.toFinset_card_le miss).trans h.1)
  by_contra! hn
  have hsub : univ.image (fun i => ({u i,v i} : Finset V)) ⊆ U := by
    apply image_subset_iff.mpr
    intro i _
    have hu := g.memU i
    rw [hf.verts] at hu
    obtain ⟨j,hj,he⟩ := mem_image.mp hu
    have hv := g.edge i
    rw [← he,hf.nb j (mem_range.mp hj)] at hv
    obtain ⟨k,hk,he'⟩ := mem_image.mp hv
    rcases (h.2.2 j (mem_range.mp hj) k hk).2 with hl | hr | hm
    · exact ((hn i).1 (he ▸ h.near hf j hl)).elim
    · exact ((hn i).2 (he' ▸ h.near hf k hr)).elim
    · exact mem_image.mpr ⟨{j,k},List.mem_toFinset.mpr hm,
        by simp only [image_insert,image_singleton,he,he']⟩
  have hc := (card_le_card hsub).trans hU
  rw [card_image_of_injective _ g.uniq,card_univ,Fintype.card_fin] at hc
  exact (by decide : ¬ 4 ≤ 3) hc

end FoldColor

namespace FoldGeom
open FoldColor

private theorem covered_paint {s : Table} {cs : List (ℕ × ℕ)} {miss : List (Finset ℕ)}
    (h : G.FoldGeom H x y p q u v) (hc : Covered s cs miss) (hs : H.Has s) : G.Paint := by
  obtain ⟨f,hf⟩ := hs
  obtain ⟨i,⟨c,hp,hb⟩ | ⟨c,hp,hb⟩⟩ := hc.endpoint hf h
  · exact h.one_defect i hp hb
  · exact (h.switch (fun _ => false)).one_defect i hp hb

/-- Undo the four designated edges, either preserving an ordinary colouring
or using one of the certified exceptional colourings. -/
theorem paint (h : G.FoldGeom H x y p q u v)
    (hc : H.Paint ∨ H.Has tenA ∨ H.Has tenB ∨ H.Has petersenSeven) : G.Paint := by
  rcases hc with hp | ha | hb | hg
  · exact h.ordinary_paint hp
  · exact h.covered_paint tenA_cover ha
  · exact h.covered_paint tenB_cover hb
  · exact h.covered_paint gp_cover hg

end FoldGeom
end Chroma.Frame
end
