import Conjectures.TriangleLogSaving.Ow05.Tools
import Conjectures.TriangleLogSaving.Ph05.PH5Axes
import Conjectures.TriangleLogSaving.Ph05.PH5Layout
import Conjectures.TriangleLogSaving.Ph05.PH5Weights

/- PH5AnchorSelect -/
section
/- Common eligibility and activity proof for all four double-anchor exchanges. -/
namespace F.PH5Anchor
open Finset
open scoped Classical
open F.PH5Merge (Rows live act optimum exchanges)

abbrev entry (i a : ℕ) := i ∈ Choices.menu ∧ Choices.mask i = a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem anchors :
    entry 44 a44 ∧ entry 664 a664 ∧ entry 631 a631 ∧ entry 442 a442 ∧
    entry 443 a443 ∧ entry 630 a630 ∧ entry 665 a665 ∧ entry 43 a43 ∧
    entry 408 keep ∧ Choices.mask 667 = m := by
  decide +kernel

theorem from_entry {i a : ℕ} (h : entry i a) :
    paint a ∈ E ∧ live (paint a) := by
  rw [← h.2]
  exact Choices.eligible h.1

theorem paired_active {a b : ℕ} (hp : pair a b) :
    live (paint a) ∧ live (paint b) := by
  obtain ⟨h44,h664,h631,h442,h443,h630,h665,h43,_⟩ := anchors
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(from_entry h44).2,(from_entry h664).2⟩
  · exact ⟨(from_entry h631).2,(from_entry h442).2⟩
  · exact ⟨(from_entry h443).2,(from_entry h630).2⟩
  exact ⟨(from_entry h665).2,(from_entry h43).2⟩

theorem valid_eligible {v : ℕ} (hv : valid v) : paint v ∈ E ∧ live (paint v) := by
  obtain ⟨h44,_,_,h442,h443,_,_,h43,_⟩ := anchors
  rcases hv with rfl|rfl|rfl|rfl
  · exact from_entry h43
  · exact from_entry h44
  · exact from_entry h442
  exact from_entry h443

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem select {H : Rows} {a b v : ℕ} {M : Rows}
    (ho : H ∈ optimum) (hp : pair a b) (ha : paint a ∈ H) (hb : paint b ∈ H)
    (hk : paint keep ∈ H) (hv : valid v) (hm : paint m ∉ H) (hn : paint v ∉ H)
    (hf : free (B ∪ replace H a b v))
    (ne : M.Nonempty) (sub : M ⊆ B ∪ replace H a b v) (hs : safe pos M) :
    exchanges H := by
  obtain ⟨la,lb⟩ := paired_active hp
  obtain ⟨he,hl⟩ := valid_eligible hv
  exact exchange ho hp (mem_filter.mpr ⟨ha,la⟩) (mem_filter.mpr ⟨hb,lb⟩)
    hk hv hm he hn hl hf ne sub hs

end F.PH5Anchor
end

/- PH5Select -/
section
/- Transfer the independent PH04 example and certified candidate rows into
   the PH05 exchange criterion. -/
namespace F.PH5Merge
open Finset
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem existence : ∃ H ∈ optimum, (act H).card = 9 := by
  obtain ⟨H,h,ha,_⟩ := PH4.upper
  refine ⟨H,mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2⟩,?_⟩
  have e : act H = PH4.act H := by
    ext C
    simp only [act,PH4.act,mem_filter,live,PH4.live]
  rw [e,ha]

set_option maxRecDepth 16384 in
theorem paired_active {a b : ℕ} (hp : pair a b) :
    live (paint a) ∧ live (paint b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Choices.four_live
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h₁,h₂⟩
  exact ⟨h₃,h₄⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem select {H : Rows} {a b i : ℕ} {M : Rows} (ho : H ∈ optimum)
    (hp : pair a b) (ha : paint a ∈ H) (hb : paint b ∈ H)
    (hm : paint m ∉ H) (hi : i ∈ Choices.menu)
    (hn : Choices.row i ∉ H) (hf : free (B ∪ replace H a b (Choices.row i)))
    (ne : M.Nonempty) (sub : M ⊆ B ∪ replace H a b (Choices.row i))
    (hs : safe pos M) : exchanges H := by
  obtain ⟨la,lb⟩ := paired_active hp
  obtain ⟨he,hl⟩ := Choices.eligible hi
  exact exchange ho hp (mem_filter.mpr ⟨ha,la⟩) (mem_filter.mpr ⟨hb,lb⟩)
    hm he hn hl hf ne sub hs

end F.PH5Merge
end

/- PH5Transport -/
section
/- SPDX-License-Identifier: Apache-2.0
   Transport the classical instances and the incidence tape as in the
   public OW05.Cast proof, adapted from the PH04 transport. -/
open Finset F F.PH5Merge
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem F.PH5Merge.transport (ans :
    (∃ H ∈ optimum, (act H).card = 9) ∧
    ∀ H ∈ optimum, (act H).card = 9 → exchanges H) :
    (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let ok := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
let small := fun C : Finset ℕ => C ⊆ D ∧ C ∉ B ∧ C.card ≤ 85
let quads := fun M : Finset (Finset ℕ) => (M.powersetCard 4).filter fun F =>
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ C ∈ F, lin C m = 0
let free := fun M : Finset (Finset ℕ) => quads M = ∅
let E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)
let tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
let three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
let four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
let sep := fun M => three M ∧ four M
let live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
let act := fun H : Finset (Finset ℕ) => H.filter live
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let admiss := fun H : Finset (Finset ℕ) => H ⊆ E ∧ free (B ∪ H) ∧ sep (B ∪ H) ∧ safe pos (B ∪ H)
let optimum := (E.powersetCard 15).filter admiss
(∃ H ∈ optimum, (act H).card = 9) ∧
∀ H ∈ optimum, (act H).card = 9 →
∃ C ∈ act H, ∃ U ∈ act H, C ≠ U ∧ Disjoint C U ∧ C ∪ U ∉ H ∧ ¬ live (C ∪ U) ∧
∃ V ∈ E, V ∉ H ∧ live V ∧ insert V (insert (C ∪ U) ((H.erase C).erase U)) ∈ optimum) := by
  intro d ii raw rr le bb lin0 laws0 ok0 sm0 quad0 free0 e0 tests0 hit0 count0 tri0 four0 sep0
    live0 act0 pos0 eqD0 same0 inj0 safe0 adm0 opt0
  have same_filter {α : Type} (s : Finset α) (q p : α → Prop) (dq : DecidablePred q)
      (dp : DecidablePred p) (he : ∀ a ∈ s, q a ↔ p a) :
      @Finset.filter α q dq s = @Finset.filter α p dp s := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (he x)
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have re : rr = r := by
    rw [← old_eq]
    funext i
    unfold rr old
    refine same_filter _ _ _ _ _ ?_
    intro x _
    rfl
  have ll : le = L := by
    unfold le L
    rw [dn]
  have be : bb = B := by
    simp only [bb,B,ll,re,ii,I]
    rw [dn,df]
  have lw : laws0 = laws := by
    unfold laws0 laws
    refine same_filter _ _ _ _ _ ?_
    intro F _
    rw [be,dn]
  have oe0 : ok0 = ok := by
    unfold ok0 ok
    rw [lw,dn]
  have el : lin0 = lin := by
    funext U w
    unfold lin0 lin
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have sm : sm0 = small := by
    unfold sm0 small
    rw [be]
    rfl
  have qu : quad0 = quads := by
    funext M
    unfold quad0 quads
    refine same_filter _ _ _ _ _ ?_
    intro G _
    rw [el]
    rfl
  have fr : free0 = free := by
    unfold free0 free
    rw [qu]
  have ts : tests0 = tests := by
    unfold tests0 tests
    refine same_filter _ _ _ _ _ ?_
    intro t _
    rw [dn]
  have hh : hit0 = hit := by
    funext V t
    obtain ⟨x,y,z,w⟩ := t
    by_cases he : x = z <;> simp only [hit0,hit,he,ite_true,ite_false]
  have cc : count0 = count := by
    funext V t
    unfold count0 count
    apply congrArg Finset.card
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [hh]
  have th : tri0 = three := by
    unfold tri0 three
    rw [ts,cc]
  have fo : four0 = four := by
    unfold four0 four
    rw [ts,cc]
  have se : sep0 = sep := by
    unfold sep0 sep
    rw [th,fo]
  have sh : same0 = same := by
    unfold same0 same
    rw [el]
  have ih : inj0 = inj := by
    unfold inj0 inj
    rw [sh]
    rfl
  have sa : safe0 = safe := by
    unfold safe0 safe
    rw [ih,df]

  have ee : e0 = E := by
    unfold e0 E
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [sm,oe0,fr,be,df]
  have lv : live0 = live := by
    unfold live0 live
    rw [be,el]
  have ac : act0 = act := by
    funext H
    unfold act0 act
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [lv]
  have ad : adm0 = admiss := by
    unfold adm0 admiss
    rw [ee,fr,se,sa,be,df]
    rfl
  have op : opt0 = optimum := by
    unfold opt0 optimum
    rw [ee]
    refine same_filter _ _ _ _ _ ?_
    intro H _
    rw [ad]
  rw [op,ac,lv,ee,df,dn]
  exact ans
end

/- PH5Swap -/
section
/- The two types of exchange share the same operation on row indices.
   No disjointness of the new rows is assumed in the safety argument. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows optimum exchanges)
open F.PH5Reduce (row)
open F.PH5Clean (smallMask candidates p3 p4 p5 p6 js)

def portsAll := p3 ++ p4 ++ p5 ++ p6 ++ js
def table (p : Port) (j i k : ℕ) (R : List ℕ) : Rows :=
  rows ([i,k] ++ R ++ p.tail j)

def clear (i k e v x : ℕ) : Prop :=
  x ∈ candidates ∧ x ≠ i ∧ x ≠ k ∧ x ≠ e ∧ x ≠ v

instance (i k e v x : ℕ) : Decidable (clear i k e v x) := by
  unfold clear
  infer_instance

def swapOK (i k e v : ℕ) (R : List ℕ) : Prop :=
  i ∈ candidates ∧ k ∈ candidates ∧ e ∈ candidates ∧ v ∈ candidates ∧
  i ≠ k ∧ i ≠ e ∧ k ≠ e ∧ i ≠ v ∧ k ≠ v ∧
  (∀ x ∈ portsAll, clear i k e v x) ∧
  (∀ x ∈ R, clear i k e v x) ∧ PH5Clean.ready ([e,v] ++ R) = true

instance (i k e v : ℕ) (R : List ℕ) : Decidable (swapOK i k e v R) := by
  unfold swapOK
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem candidate_masks :
    ∀ i ∈ candidates, ∀ j ∈ candidates,
      smallMask i % 2^171 = smallMask j % 2^171 → i = j := by
  decide +kernel

theorem candidate_ne {i j : ℕ} (hi : i ∈ candidates) (hj : j ∈ candidates)
    (hne : i ≠ j) : row i ≠ row j :=
  fun e => hne (candidate_masks i hi j hj (Twin.same e))

theorem tail_in {p : Port} {j x : ℕ} (hj : j ∈ js) (hx : x ∈ p.tail j) :
    x ∈ portsAll := by
  simp only [Port.tail, List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [portsAll, List.mem_append]
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact .inl (.inl (.inl (.inl p.ha)))
  · exact .inl (.inl (.inl (.inr p.hb)))
  · exact .inl (.inl (.inr p.hc))
  · exact .inl (.inr p.hd)
  exact .inr hj

theorem table_eq (p : Port) (j i k : ℕ) (R : List ℕ) :
    table p j i k R = insert (row i) (insert (row k) (rows (R ++ p.tail j))) := by
  simp only [table, rows, List.cons_append, List.nil_append, List.map_cons,
    List.toFinset_cons]

theorem table_nonempty (p : Port) (j i k : ℕ) (R : List ℕ) :
    (B ∪ table p j i k R).Nonempty := by
  rw [table_eq]
  exact ⟨row i, mem_union_right _ (mem_insert_self _ _)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem prepare {H : Rows} {p : Port} {j i k e v : ℕ} {R : List ℕ}
    (hj : j ∈ js) (old : H = table p j i k R) (ok : swapOK i k e v R) :
    row i ∈ H ∧ row k ∈ H ∧ row e ∉ H ∧ row v ∉ H ∧
    insert (row v) (insert (row e) ((H.erase (row i)).erase (row k))) =
      table p j e v R ∧ free (B ∪ table p j e v R) := by
  obtain ⟨hi,hk,he,hv,hik,hie,hke,hiv,hkv,ports,rest,rd⟩ := ok
  have fresh {x : ℕ} (hx : x ∈ candidates)
      (h : ∀ y, clear i k e v y → y ≠ x) : row x ∉ rows (R ++ p.tail j) := by
    intro hm
    obtain ⟨y,hy,eq⟩ := mem_rows.mp hm
    have hy' := (List.mem_append.mp hy).elim (rest y) (fun t => ports y (tail_in hj t))
    exact candidate_ne hy'.1 hx (h y hy') eq
  have fi := fresh hi (fun _ h => h.2.1)
  have fk := fresh hk (fun _ h => h.2.2.1)
  have fe := fresh he (fun _ h => h.2.2.2.1)
  have fv := fresh hv (fun _ h => h.2.2.2.2)
  have frm : free (B ∪ table p j e v R) :=
    PH5Clean.extend p.ha p.hb p.hc p.hd hj rd (fun _ h => mem_rows.mp h)
  refine ⟨?_,?_,?_,?_,?_,frm⟩
  · rw [old, table_eq]
    exact mem_insert_self _ _
  · rw [old, table_eq]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · rw [old, table_eq, mem_insert, mem_insert]
    exact fun h => fe ((h.resolve_left (candidate_ne hi he hie).symm).resolve_left
      (candidate_ne hk he hke).symm)
  · rw [old, table_eq, mem_insert, mem_insert]
    exact fun h => fv ((h.resolve_left (candidate_ne hi hv hiv).symm).resolve_left
      (candidate_ne hk hv hkv).symm)
  · have no : row i ∉ insert (row k) (rows (R ++ p.tail j)) :=
      fun h => fi ((mem_insert.mp h).resolve_left (candidate_ne hi hk hik))
    rw [old, table_eq, table_eq, erase_insert no, erase_insert fk, insert_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem useMain {H : Rows} {p : Port} {j i k v : ℕ} {R : List ℕ}
    (ho : H ∈ optimum) (hj : j ∈ js) (old : H = table p j i k R)
    (ok : swapOK i k 4690 v R)
    (pair : PH5Merge.pair (smallMask i) (smallMask k))
    (choice : v ∈ Choices.menu)
    (hs : free (B ∪ table p j 4690 v R) → safe pos (B ∪ table p j 4690 v R)) :
    exchanges H := by
  obtain ⟨hi,hk,he,hv,hnew,hfree⟩ := prepare hj old ok
  have hrow : row 4690 = paint PH5Merge.m := by
    exact congrArg paint (show smallMask 4690 = PH5Merge.m by decide +kernel)
  rw [hrow] at he hnew
  change PH5Merge.replace H (smallMask i) (smallMask k) (Choices.row v) =
    table p j 4690 v R at hnew
  exact PH5Merge.select ho pair hi hk he choice hv (hnew.symm ▸ hfree)
    (table_nonempty p j 4690 v R) (by rw [hnew]) (hs hfree)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem useAnchor {H : Rows} {p : Port} {j i k v : ℕ} {R : List ℕ}
    (ho : H ∈ optimum) (hj : j ∈ js) (old : H = table p j i k R)
    (ok : swapOK i k 667 v R)
    (pair : PH5Anchor.pair (smallMask i) (smallMask k))
    (keep : row 408 ∈ H)
    (choice : PH5Anchor.valid (smallMask v))
    (hs : free (B ∪ table p j 667 v R) → safe pos (B ∪ table p j 667 v R)) :
    exchanges H := by
  obtain ⟨hi,hk,he,hv,hnew,hfree⟩ := prepare hj old ok
  have hrow : row 667 = paint PH5Anchor.m := by
    exact congrArg paint (show smallMask 667 = PH5Anchor.m by decide +kernel)
  have hkeep : row 408 = paint PH5Anchor.keep := by
    exact congrArg paint (show smallMask 408 = PH5Anchor.keep by decide +kernel)
  rw [hrow] at he hnew
  rw [hkeep] at keep
  change PH5Anchor.replace H (smallMask i) (smallMask k) (smallMask v) =
    table p j 667 v R at hnew
  exact PH5Anchor.select ho pair hi hk keep choice he hv (hnew.symm ▸ hfree)
    (table_nonempty p j 667 v R) (by rw [hnew]) (hs hfree)

end F.PH5Layout
end
