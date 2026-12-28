import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part43

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FarLegal -/
section
namespace Chroma.Ten
open Survey

private def tipBit (d j : ℕ) : Bool :=
  decide ((d = 0 ∧ j = 0) ∨ (d = 1 ∧ j = 1) ∨ (d = 2 ∧ (j = 2 ∨ j = 3)))

private theorem tipBit_iff {d j : ℕ} : tipBit d j = true ↔ Tip d j := by
  simp only [tipBit,Tip,decide_eq_true_eq]

private def bookLabels (P : Core) (s : ℕ) : Bool :=
  let T := (book P).T
  ((book P).m == minEar s) &&
  (((List.range P.rows.length).all fun x =>
    (List.range 4).all fun j =>
      !tipBit (P.depth x) j ||
      (List.range T.n).any fun i => T.read i == ⟨x,code j⟩) &&
  (List.range T.n).all fun i =>
    let a := T.read i
    decide (a.root < P.rows.length ∧ P.depth a.root < 3) &&
      (tipBit (P.depth a.root) (number a) && a.kind == code (number a)))

private theorem bookLabels_all :
    (stageList.all fun x => bookLabels x.1 x.2) = true := by decide +kernel

variable {P : Core} {s : ℕ}

private theorem bookLabels_ok (h : (P,s) ∈ stageList) : bookLabels P s = true :=
  List.all_eq_true.mp bookLabels_all (P,s) h

theorem book_minEar (h : (P,s) ∈ stageList) : (book P).m = minEar s := by
  have h0 := bookLabels_ok h
  simp only [bookLabels,Bool.and_eq_true,beq_iff_eq] at h0
  exact h0.1

theorem book_legal (h : (P,s) ∈ stageList) :
    ∀ a, P.Known a → ∃ i < (book P).T.n, (book P).T.read i = a := by
  intro a ha
  obtain ⟨hroot,j,ht,hcode⟩ := ha
  have hj : j < 4 := by unfold Tip at ht; omega
  have h0 := bookLabels_ok h
  simp only [bookLabels,Bool.and_eq_true] at h0
  have h1 := List.all_eq_true.mp h0.2.1 a.root (List.mem_range.mpr hroot.1)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [tipBit_iff.mpr ht,Bool.not_true,Bool.false_or,List.any_eq_true,
    List.mem_range,beq_iff_eq,← hcode] at h2
  exact h2

theorem book_known (h : (P,s) ∈ stageList) :
    ∀ i < (book P).T.n, P.Known ((book P).T.read i) := by
  intro i hi
  have h0 := bookLabels_ok h
  simp only [bookLabels,Bool.and_eq_true] at h0
  have h1 := List.all_eq_true.mp h0.2.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,tipBit_iff,beq_iff_eq] at h1
  exact ⟨h1.1,_,h1.2⟩

end Chroma.Ten
end

/- FarProofA -/
section
namespace Chroma.Ten
open Survey

theorem pass_F1 : Far.pass (book F1) = true := by decide +kernel

theorem pass_F2 : Far.pass (book F2) = true := by decide +kernel

theorem pass_F3 : Far.pass (book F3) = true := by decide +kernel

theorem pass_F4 : Far.pass (book F4) = true := by decide +kernel

theorem pass_F5 : Far.pass (book F5) = true := by decide +kernel

end Chroma.Ten
end

/- FarProofB -/
section
namespace Chroma.Ten
open Survey

theorem pass_F6 : Far.pass (book F6) = true := by decide +kernel

theorem pass_F7 : Far.pass (book F7) = true := by decide +kernel

theorem pass_F7plus : Far.pass (book F7plus) = true := by decide +kernel

end Chroma.Ten
end

/- FarPass -/
section
namespace Chroma.Ten
open Survey

theorem book_pass {P : Core} {s : ℕ} (h : (P,s) ∈ stageList) :
    Far.pass (book P) = true := by
  simp only [stageList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact pass_F1
  · exact pass_F2
  · exact pass_F3
  · exact pass_F4
  · exact pass_F5
  · exact pass_F6
  · exact pass_F7
  · exact pass_F7plus
  · exact pass_F8
  · exact pass_F9
  · exact pass_F10
  · exact pass_F10plus

end Chroma.Ten
end

/- OctChart -/
section
namespace Chroma.Oct
open Finset Ten

namespace ChartCheck

/-- First list the core vertices, then the additional cells of each arm. -/
def cellsList (P : Core) : List (ℕ × ℕ) :=
  ((List.range P.rows.length).map fun i => (i,0)) ++
    ((List.range P.rows.length).flatMap fun i =>
      (List.range (P.width i - 1)).map fun j => (i,j+1))

def links (P : Core) (i j : ℕ) : List (ℕ × ℕ) :=
  if j = 0 then ((P.rows[i]?.getD []).map fun k => (k,0)) ++
    (if 1 < P.width i then [(i,1)] else [])
  else if j = 1 then (i,0) :: (if P.depth i = 2 then [(i,2),(i,3)] else [])
  else [(i,1)]

def atCell (d : Sheet) (i : ℕ) := d.chart.getD i (0,0)

def check (d : Sheet) : Bool :=
  d.chart == cellsList d.core && d.rows.length == d.chart.length &&
    (List.range d.rows.length).all fun i =>
      let r := d.rows[i]?.getD []
      (r.all fun j => decide (j < d.rows.length)) &&
        r.map (atCell d) == links d.core (atCell d i).1 (atCell d i).2

theorem verified : (List.range 84).all (fun k => check (sheet k)) = true := by
  decide +kernel


private theorem enumerate (P : Core) : (cellsList P).toFinset = P.cells := by
  ext ⟨i,j⟩
  have hw : 0 < P.width i := by unfold Core.width; split_ifs <;> decide
  cases j <;> simp [cellsList, Core.cells, hw, Nat.lt_sub_iff_add_lt]

private theorem distinct (P : Core) : (cellsList P).Nodup := by
  have hd : (List.range P.rows.length).Nodup := List.nodup_range
  refine List.nodup_append.mpr ⟨hd.map (by intro i j e; exact congrArg Prod.fst e),?_,?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_range.map ?_,?_⟩
    · intro j k h
      exact Nat.succ.inj (congrArg Prod.snd h)
    · apply List.Pairwise.imp _ hd
      intro i j h p hp hp'
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨b,_,e⟩ := List.mem_map.mp hp'
      exact h (congrArg Prod.fst e.symm)
  · intro p hp q hq e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact Nat.succ_ne_zero c (congrArg Prod.snd e.symm)

private theorem links_set (P : Core) (i j : ℕ) :
    (links P i j).toFinset = P.inner i j := by
  ext x
  unfold links Core.inner
  split_ifs <;> simp [typed]

private theorem facts {d : Sheet} (hd : check d = true) :
    d.chart = cellsList d.core ∧ d.rows.length = d.chart.length ∧ WellFormed d.rows ∧
    ∀ i < d.rows.length, (typed d.rows i).image (atCell d) =
      d.core.inner (atCell d i).1 (atCell d i).2 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hd
  obtain ⟨⟨hc,hl⟩,hr⟩ := hd
  refine ⟨hc,hl,?_,?_⟩
  · intro i hi j hj
    exact mem_range.mpr ((hr i hi).1 j (List.mem_toFinset.mp hj))
  · intro i hi
    rw [← links_set, ← (hr i hi).2]
    ext p
    simp [typed]

private theorem cover {d : Sheet} (hc : d.chart = cellsList d.core)
    (hl : d.rows.length = d.chart.length) :
    (range d.rows.length).image (atCell d) = d.core.cells := by
  rw [← enumerate, ← hc, hl]
  ext p
  simp only [mem_image, mem_range, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,List.getD_eq_getElem _ _ hi⟩

private theorem coord {P : Core} {p : ℕ × ℕ} :
    p ∈ P.cells ↔ p.1 < P.rows.length ∧ p.2 < P.width p.1 := by
  cases p
  simp [Core.cells]

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {f : ℕ × ℕ → V}

private theorem transport {d : Sheet} (hd : check d = true) (z : Cage G d.core S f) :
    (G.restrict S).Models d.rows (f ∘ atCell d) := by
  obtain ⟨hc,hl,_,hr⟩ := facts hd
  have ha := cover hc hl
  have hp : ∀ i ∈ range d.rows.length, atCell d i ∈ d.core.cells := by
    intro i hi
    rw [← ha]
    exact mem_image_of_mem _ hi
  refine ⟨?_,?_,?_⟩
  · rw [G.restrict_verts z.sub,z.cover,← image_image,ha]
  · intro i hi j hj h
    have e := z.inj (hp i hi) (hp j hj) h
    have hn : d.chart.Nodup := hc.symm ▸ distinct d.core
    have hi' : i < d.chart.length := hl ▸ mem_range.mp hi
    have hj' : j < d.chart.length := hl ▸ mem_range.mp hj
    unfold atCell at e
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at e
    exact hn.getElem_inj_iff.mp e
  · intro i hi
    have h := hp i (mem_range.mpr hi)
    have hx : f (atCell d i) ∈ S := by rw [z.cover]; exact mem_image_of_mem _ h
    rw [Function.comp_apply, G.restrict_nb hx, ← image_image, hr i hi]
    exact z.adj _ (coord.mp h).1 _ (coord.mp h).2

end ChartCheck

open ChartCheck
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {f : ℕ × ℕ → V} {k : ℕ}

theorem chartWF (hk : k < 84) : WellFormed (sheet k).rows :=
  (facts (List.all_eq_true.mp verified k (List.mem_range.mpr hk))).2.2.1

theorem chart (hk : k < 84) (z : Ten.Cage G (sheet k).core S f) :
    (G.restrict S).Models (sheet k).rows (fun i => f ((sheet k).chart.getD i (0,0))) :=
  transport (List.all_eq_true.mp verified k (List.mem_range.mpr hk)) z

end Chroma.Oct
end

/- AuxRows -/
section
namespace Chroma.Ten
open Survey

/- For each of these cores there are eight ports, in ascending root order.
   The block for i consists of eighteen bytes. The first nine bytes are for
   ordinary paths with r = 0,...,8, then come nine for triangle paths. -/

def auxE9 : Contact.Table where
  n := 8
  read i := ([⟨2,.low⟩, ⟨5,.low⟩, ⟨9,.low⟩, ⟨12,.low⟩, ⟨15,.low⟩, ⟨19,.low⟩, ⟨20,.low⟩, ⟨21,.low⟩] : List Name).getD i ⟨0,.low⟩
  row i r tri := (0x7f7f7f7f77353100007f7f7f7f7735330000bfbfbfbfbd2d090000bfbfbfbfbd2f090000dfdfdfdfddcc840000dfdfdfdfddce840000efefefefef8f8f0000efefefefef8f8f0000f7f7f7f77777560400f7f7f7f77777560400fbfbfbfbfafa3a0800fbfbfbfbfafa3a0800fdfdfdfd9d1c1c0000fdfdfdfd9d7c9d0000fefefefefad8d00000fefefefefad8d20000 >>> (8*(r+9*tri.toNat+18*i))) % 256

def auxT5 : Contact.Table where
  n := 8
  read i := ([⟨2,.mid⟩, ⟨3,.low⟩, ⟨4,.mid⟩, ⟨7,.mid⟩, ⟨8,.mid⟩, ⟨9,.low⟩, ⟨10,.low⟩, ⟨11,.mid⟩] : List Name).getD i ⟨0,.low⟩
  row i r tri := (0x7f7f7f7f7f71410000ffff7fff7ff1414000bfbfbf9f9c8c800000bfbfbf9f9c8c808000dfdfdf8f8784040000dfdfdf9f8f940c1008efefefcfc787070000ffffefffcfb70f3008f7f7f7f7c747010100fffff7fff74f310930fbfbfbf9f978300000fffffbfff97f300700fdfdfdf8b818100000fdfdfdfdb81d100500fefefefcbc98980800fffffeffbc9f980f00 >>> (8*(r+9*tri.toNat+18*i))) % 256

def auxA27 : Contact.Table where
  n := 8
  read i := ([⟨3,.low⟩, ⟨8,.low⟩, ⟨10,.low⟩, ⟨11,.mid⟩, ⟨12,.mid⟩, ⟨13,.low⟩, ⟨14,.mid⟩, ⟨15,.low⟩] : List Name).getD i ⟨0,.low⟩
  row i r tri := (0x7f7f7f3d39393000007f7f7f7f3979300000bfbfbf3f3d3d311010ffffbfff3ffd315010dfdfdfcecec2c00000dfdfdfdfced2c00000efefefcfcecaca4040ffffefffcffaca5040f7f7f7f7f7d4140000fffff7fff7dc140400fbfbfbfb7848080000fbfbfbfb7848080800fdfdfd7d3931100000fdfdfdfd7931100000fefefedecac2400000fefefefedac2400000 >>> (8*(r+9*tri.toNat+18*i))) % 256

def auxTable (P : Core) : Contact.Table :=
  if P.rows.length = 22 then auxE9 else if P.rows.length = 12 then auxT5 else auxA27

namespace AuxRows

def listed (P : Core) (T : Contact.Table) : Bool :=
  (List.range P.rows.length).all fun i =>
    if P.depth i < 3 then
      decide (P.depth i < 2) &&
        (List.range T.n).any fun k => decide (T.read k = ⟨i, code (P.depth i)⟩)
    else true

def named (P : Core) (T : Contact.Table) : Bool :=
  (List.range T.n).all fun i =>
    let a := T.read i
    decide (a.root < P.rows.length ∧ P.depth a.root < 2 ∧ a.kind = code (P.depth a.root))

def neat (P : Core) (T : Contact.Table) : Bool :=
  (List.range T.n).all fun i =>
    (List.range T.n).all fun j =>
      if T.read i = T.read j ∧ (T.read i).kind ≠ .low then
        (List.range 9).all fun r =>
          if (r % 2 = 1 ∨ r = 8) ∧ ¬ ((T.read i).root = 11 ∧ r = 1 ∧ P ≠ E9) then
            (T.row i r false).testBit j
          else true
      else true

theorem desk {P : Core} {T : Contact.Table}
    (h : (listed P T && (named P T && neat P T)) = true) : Desk P T := by
  simp only [Bool.and_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,c⟩ ⟨⟨hi,hd⟩,j,hj,hc⟩
    change i < P.rows.length at hi
    change P.depth i < 3 at hd
    change Tip (P.depth i) j at hj
    change c = code j at hc
    have hs := List.all_eq_true.mp h.1 i (List.mem_range.mpr hi)
    rw [ite_eq_left hd,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hs
    obtain ⟨hl,k,hk,ha⟩ := hs
    have he : j = P.depth i := by unfold Tip at hj; omega
    refine ⟨k,List.mem_range.mp hk,?_⟩
    rw [hc,he]
    exact of_decide_eq_true ha
  · intro i hi
    have hs := List.all_eq_true.mp h.2.1 i (List.mem_range.mpr hi)
    obtain ⟨hl,hd,hk⟩ := of_decide_eq_true hs
    refine ⟨⟨hl,by omega⟩,_,?_,hk⟩
    unfold Tip
    omega
  · rintro i hi j hj r hr tri ⟨he,hk,rfl,ho,hp⟩
    have hs := List.all_eq_true.mp (List.all_eq_true.mp h.2.2 i
      (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    rw [ite_eq_left (And.intro he hk)] at hs
    have hs' := List.all_eq_true.mp hs r (List.mem_range.mpr (by omega))
    rw [ite_eq_left (And.intro ho hp)] at hs'
    exact hs'

end AuxRows

theorem aux_desk {P : Core} {n : ℕ} (h : Aux P n) : Desk P (auxTable P) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    apply AuxRows.desk <;> decide +kernel

theorem aux_checked {P : Core} {n : ℕ} (h : Aux P n) :
    Desk P (auxTable P) ∧ Seven.pass (auxTable P) = true ∧
      FixedCheck.shared (auxTable P) = true := by
  refine ⟨aux_desk h,?_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

end Chroma.Ten
end

/- AuxEmpty -/
section
namespace Chroma.Ten
open Survey

variable {P : Core} {n k q : ℕ} {K : Name → Prop} {A : Accept} {e : ℕ → ℕ} {f : Columns}

namespace AuxRows

def quiet (T : Contact.Table) : Bool :=
  Contact.noFive T && (Contact.checkEcho T &&
    (List.range T.n).all fun i => decide ((T.read i).height ≤ 2))

theorem is_quiet (h : Aux P n) : quiet (auxTable P) = true := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

/-- Five successive positions in a non-triangular scan still satisfy all
the forward constraints for a linear scan on those five positions. -/
theorem line (hk : 5 ≤ k) (hq : q ≠ 3) (hs : Scan K A k q e f) : Scan K A 5 0 e f := by
  refine ⟨fun i hi => hs.width i (by omega),fun i hi => hs.legal i (by omega),
    fun i hi => hs.fork i (by omega),?_⟩
  intro i hi j hj hij u hu v hv
  have ht := (hs.path i (by omega) j (by omega) hij u hu v hv).1
  rw [beq_eq_false_iff_ne.mpr hq] at ht
  exact ⟨ht,fun hn => (hn rfl).elim⟩

/-- The echo forced by a five-position line needs a name of height three. -/
theorem no_line {T : Contact.Table} (hc : Contact.Covers T K A)
    (ht : quiet T = true) (hs : Scan K A 5 0 e f) : False := by
  simp only [quiet,Bool.and_eq_true] at ht
  obtain ⟨_,i,hi,_,_,hh,_⟩ := Contact.echo hc ht.2.1 hs
  obtain ⟨j,hj,he⟩ := hc.legal _ (hs.legal i (by omega) 0 (Nat.zero_le _))
  have hb := of_decide_eq_true (List.all_eq_true.mp ht.2.2 j (List.mem_range.mpr hj))
  rw [he,hh] at hb
  omega

end AuxRows

theorem aux_long (h : Aux P n) (hc : Contact.Covers (auxTable P) K A)
    (hk : 5 ≤ k) (hq : q ≠ 3) : ¬ Scan K A k q e f :=
  fun hs => AuxRows.no_line hc (AuxRows.is_quiet h) (AuxRows.line hk hq hs)

theorem aux_empty (h : Aux P n) (hc : Seven.Covers (auxTable P) K A)
    (hkq : (k = 4 ∧ q = 5) ∨ (k = 6 ∧ q = 7) ∨ (k = 7 ∧ q = 0)) :
    ¬ Scan K A k q e f := by
  rcases hkq with ⟨rfl,rfl⟩ | hl
  · have ht := AuxRows.is_quiet h
    rw [AuxRows.quiet,Bool.and_eq_true] at ht
    exact Contact.five hc.sixth ht.1
  exact aux_long h hc.sixth (by omega) (by omega)

end Chroma.Ten
end

/- Oct58Book -/
section
namespace Chroma.Oct.Twin
open Ten

def P : Core := (sheet 58).core
def R : Table := (sheet 58).rows

def tips : List ℕ := [8,9]
def sides : List ℕ := [2,6]
def singles : List ℕ := [2,6,8,9]
def ports : List ℕ := [2,6,8,9,10,11]

/-- The two pendant vertices of the expanded region are attached at 3 and 7. -/
def root (j : ℕ) : ℕ := if j < 10 then j else if j = 10 then 3 else 7

def lengthTo (j d : ℕ) : ℕ := if j < 10 then d+2 else d+3

/-- A triangle has both a one-step and a two-step route between two
of its points. In these two cases use the longer route. -/
def via (i j : ℕ) : ℕ := if (i = 2 ∧ j = 10) ∨ (i = 6 ∧ j = 11) then 2 else 1

private def proofOf : ℕ → ℕ → ℕ → List ℕ
  | 2,6,0 => [1,0,1,2,10,6,7]
  | 2,6,1 => [3,35,0,8,1,2,10,11,6,7]
  | 2,8,0 => [0,1,2,10,8]
  | 2,8,1 => [1,0,1,2,10,11,8]
  | 2,9,0 => [1,2,3,4,5,9,10]
  | 2,9,1 => [1,2,3,4,9,11,10]
  | 2,10,0 => [0,2,3,11,10]
  | 2,10,2 => [1,2,3,13,12,11,10]
  | 2,11,0 => [1,0,1,2,10,11,7]
  | 2,11,1 => [3,35,0,8,1,2,10,11,12,7]
  | 6,2,0 => [1,0,1,2,10,6,7]
  | 6,2,1 => [3,35,0,8,1,2,11,10,6,7]
  | 6,8,0 => [1,0,1,8,10,6,7]
  | 6,8,1 => [1,0,7,6,10,11,8]
  | 6,9,0 => [0,5,6,10,9]
  | 6,9,1 => [1,4,5,6,10,11,9]
  | 6,10,0 => [1,3,4,5,6,10,11]
  | 6,10,1 => [3,35,4,9,5,6,10,11,12,3]
  | 6,11,0 => [0,6,7,11,10]
  | 6,11,2 => [1,6,7,13,12,11,10]
  | 8,2,0 => [0,1,2,10,8]
  | 8,2,1 => [1,0,1,2,11,10,8]
  | 8,2,2 => [1,1,2,12,11,10,8]
  | 8,6,0 => [1,0,1,8,10,6,7]
  | 8,6,1 => [1,0,7,6,11,10,8]
  | 8,6,2 => [3,35,0,1,8,10,11,12,6,7]
  | 8,9,0 => [3,35,0,1,8,10,9,5,6,7]
  | 8,10,0 => [1,1,2,3,11,10,8]
  | 8,10,1 => [3,35,1,0,8,10,11,12,3,2]
  | 8,11,0 => [1,0,1,8,10,11,7]
  | 8,11,1 => [1,0,7,12,11,10,8]
  | 8,0,0 => [2,8,0,1,10,11,12]
  | 9,2,0 => [1,2,3,4,5,9,10]
  | 9,2,1 => [1,2,3,4,9,10,11]
  | 9,2,2 => [3,35,4,5,9,10,11,12,2,3]
  | 9,6,0 => [0,5,6,10,9]
  | 9,6,1 => [1,4,5,6,11,10,9]
  | 9,6,2 => [1,5,6,12,11,10,9]
  | 9,8,0 => [3,35,0,1,8,10,9,5,6,7]
  | 9,10,0 => [1,3,4,5,9,10,11]
  | 9,10,1 => [1,3,4,9,10,11,12]
  | 9,11,0 => [1,5,6,7,11,10,9]
  | 9,11,1 => [3,35,5,4,9,10,11,12,7,6]
  | 9,0,0 => [2,9,4,5,10,11,12]
  | _,_,_ => []

def ban (i j d : ℕ) : Prop :=
  reject (addEar P.rows i (root j) (lengthTo j d)) 58 (proofOf i j d) = true

theorem zero : ∀ i ∈ singles, ∀ j ∈ ports, i ≠ j → ban i j 0 := by
  unfold ban
  decide +kernel

theorem one : ∀ i ∈ tips, ∀ j ∈ ports, j ∉ tips → ban i j 1 := by
  unfold ban
  decide +kernel

theorem two : ∀ i ∈ tips, ∀ j ∈ sides, ban i j 2 := by
  unfold ban
  decide +kernel

theorem side : ∀ i ∈ sides, ∀ j ∈ ports, i ≠ j → ban i j (via i j) := by
  unfold ban
  decide +kernel

theorem triangle : ∀ i ∈ tips, reject (addTri P.rows i) 58 (proofOf i 0 0) = true := by
  decide +kernel

end Chroma.Oct.Twin
end

/- FarRoutes -/
section
namespace Chroma.Ten.FarRoads

def codes (P : Core) : ℕ :=
  if P = F1 then 0x24a00000250a0002540a0002800954028000a102800a14285400a00000000026000009260000940254098002610980261409800260985400000000060000040014018000610059061401800060059000000000002481802640009926400994265409900000000000290a4002940a4002900a54000000000140000400140050000000000024085000000000 else
  if P = F2 then 0x800000084021408000215008000000080002000000020000900200094000000000000000400144800001504800154048001200400001000490010000000000000002400000025948002549480252009540250094902500000000000000000000900000094025485202149085000000850000000000000000400140520000000551560055400000000002400000000009525600954000000000025000002540960000000000000000400000000 else
  if P = F3 then 0x201000802000084021400800215000800240800002500800254008000200954000000000000000400140480001500480124040001250040125400400010000000000000002400000025094825240954252509400000094002509560000000000000000902548524025595802140958025600850000000000014000000150580015405800160005000000000000000092180009402540860000000000000000400140060000000000024000000000000 else
  if P = F4 then 0x926000981285009800284098000280000000000a4260000a52954098000000098000000000200008100000080018400800018008100000064020000650000008000000008000000000000000400000060020000611854008000000008002400000025006000000000000000a0000000a1285409800000009802640a00026500a0000000000000000902540000025509182464090000000090000000000014000000150518118005000118005000000000000000090254818002550818000000000014000000150000000000000000000900000000 else
  if P = F5 then 0x9000000982800098426140a00261500a0000000a0000000a4026000a502600a54000000000000000818000084021406000215006000000060020000640020006500200000000000000000000400140000001504600154046001000464001000000010000000000000002400000025000002549460250094640250000002500000000000000000000900000094000009540000085000000850000000000000000400000054000000551460055400000000000000940000009524600954000000000000000900000094000000000000000400000000 else
  if P = F6 then 0x90000a14400000a14028400000028000000290000026400000265000026550a140000000000000950000009510184000000180000000000080024000000250000025506140000000000000009026000000261000026150a0002800000002800000029000000000000002000000021000002150600018000000018000000000008000000000000000900000095240000000240000000240000000000000000000501540000014000000014000000000000001400000015000000140000000000000000000900000095000000000000000500000000 else
  if P = F7 then 0x90260000002610000000098500000985026150a0000000a000280000000280000002900000000000000200000002100000000085000000850021506000000060001800000001800000000000800000000000000090250000002500000000000950000095424000000024000000024000000000000001000000010000000000005000000540154518001400000001400000000000000000008002900000294000000000a5400000a5500000a14000000000019000001940000000006540000065500000614000000000000000400140000001500000014000000000000002400000025000002550000000000000000000900000095000000000000000500000000 else
  if P = F7plus then 0x9026000000261000026150a0000000a00028000000028000000290000000000000020000000210000021506000000060001800000001800000000000800000000000000090000009500000954240000000240000000240000000000000000000500000054015451800140000000140000000000000000000400140000001500000014000000000000002400000025000002550000000000000000000900000095000000000000000500000000 else
  if P = F8 then 0x40014000001600000000005840200058502005854000000800000000800240000000000940000000000240000026000000000098426000985260098540000098000000098026400000260000000000000000000a0028400000285860028548600218000000218000002800000000000a0000000000024000000250000025400000000095400000900024000000000009000000000000000090000009402540000025594180000094002500000000000000000000400140000001500000000014000500000000000000024000000250000000009542554000000000000000000090254000000000954000000000014000000000054000000000024000000000000 else
  if P = F9 then 0x2400000000000000000000000000000000000000000000280000000280000002800000000000a000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000020000000000084000000850000085400000000000000000000000000000000000000000024000000250000025400000000095400000900000009000240000000000000000000090000009402540000025500002500000000000940000000000000000400140000001500000154000000000140000000000024000000250000025400000000095400000000000000090000009402540000000000000000000400140000000000000024000000000000 else
  if P = F10 then 0x900000009000000094000000950000095424000000024000000240000000000090000000090000000000000008000000a4000000a500000a5429540000294000002940000000000a50000000a5000000000000006400000065000006541954000019400000194000000000065000000065000000000000000900000094025400000255000021400000000008500000008500000000000000040014000000150000015400000000005000000005000000000024000000250000025400000000095400000954000000000000000900000094025400000254000000000000000000040014000000140000000000000024000000240000000000000000000800000000 else
  if P = F10plus then 0x24000000250000025400000000095400000900000000900000000900000000000000090000009402540000025500000250000000250000000000000000000400140000001500000050000000050000000000000024000000250000025500000205000000000000000000090000009500000954000000000000000500000054000000000000000400000000 else
  0

theorem checked : (stageList.all fun p => test p.1 (book p.1) (codes p.1)) = true := by
  decide +kernel

end Chroma.Ten.FarRoads
end

/- PatchPair -/
section
namespace Chroma.TriWord
open Finset Survey Survey.FixedCheck
variable {V : Type} [DecidableEq V] {G : Frame V} {s : Script}
  {n : ℕ} {v : ℕ → V} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name}
  {u w u' w' : ℕ → V} {g g' : ℕ → ℕ → V}

namespace PatchPair
variable {c i j t : ℕ} {A T : Finset V} {x y : Name} {b d X Y Z : V}

omit [DecidableEq V] in
private theorem widen (p : G.TrailIn A X Y t) (h : A ⊆ T) : G.TrailIn T X Y t := by
  obtain ⟨l,hl,hr,hm,hi,he⟩ := p
  exact ⟨l,hl,hr,fun k hk => h (hm k hk),hi,he⟩

omit [DecidableEq V] in
private theorem still (h : X ∈ T) : G.TrailIn T X X 0 :=
  ⟨fun _ => X,rfl,rfl,fun _ _ => h,by intros; omega,by intros; omega⟩

private theorem one (hx : X ∈ T) (hy : Y ∈ T) (e : Y ∈ G.nb X) :
    G.TrailIn T X Y 1 := by
  have p : G.TrailIn {Y} Y Y 0 := still (mem_singleton_self _)
  exact widen (p.first_out (by simpa only [mem_singleton] using G.ne e) e)
    (insert_subset hx (singleton_subset_iff.mpr hy))

private theorem two (hx : X ∈ T) (hy : Y ∈ T) (hz : Z ∈ T)
    (e : Y ∈ G.nb X) (e' : Z ∈ G.nb Y) (ne : X ≠ Z) : G.TrailIn T X Z 2 := by
  have p : G.TrailIn {Y,Z} Y Z 1 := one (mem_insert_self ..)
    (mem_insert_of_mem (mem_singleton_self _)) e'
  exact widen (p.first_out (by simp only [mem_insert,mem_singleton,G.ne e,ne,or_self,not_false_eq_true]) e)
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))

/-- Each connector uses only the original return paths of its own name. -/
private def onWay (s : Script) (f : ℕ × ℕ → V) (x : Name) (X : V) : Prop :=
  ∃ k j, Port s k j ∧ tag s k j = x ∧ ∃ i < x.height, way s f k j false i = X

private theorem separate (z : Placed G n v s S f) (h : x.root ≠ y.root)
    (p : ∀ r ∈ A, onWay s f x r) (q : ∀ r ∈ T, onWay s f y r) : Disjoint A T := by
  apply disjoint_left.mpr
  intro r hr hr'
  obtain ⟨k,b,p₁,rfl,i,hi,ei⟩ := p r hr
  obtain ⟨l,d,p₂,rfl,j,hj,ej⟩ := q r hr'
  exact z.way_disjoint p₁ p₂ (q := false) h h i hi j hj (ei.trans ej.symm)

private theorem stem_step (p : Part) :
    ∀ j < p.rows.length, p.kind j = .stem → p.wayIndex j false 1 = 2 := by
  cases p <;> decide +kernel

private theorem connector (z : Placed G n v s S f) (H : G.LongStage) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) (bu : b ∈ B) (du : d ∈ B)
    (hx : X ∈ G.nb b ∩ S) (hy : Y ∈ G.nb d ∩ S) (ex : a X = x) (ey : a Y = x) :
    ∃ A ⊆ S, (∀ r ∈ A, onWay s f x r) ∧
      ∃ t ≤ extra x, t % 2 = 0 ∧ G.TrailIn A X Y t := by
  classical
  let U := S.filter (onWay s f x)
  refine ⟨U,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  have mem {k i} (p : Port s k i) (e : tag s k i = x) (r : ℕ) (hr : r < x.height) :
      way s f k i false r ∈ U := by
    refine mem_filter.mpr ⟨(z.way_spec p false).mem _ ?_,k,i,p,e,r,hr,rfl⟩
    rw [e]
    exact hr
  obtain ⟨k,i,p,rfl,ax⟩ := z.port_of_exit H tags (hb bu) hx
  obtain ⟨l,j,q,rfl,ay⟩ := z.port_of_exit H tags (hb du) hy
  have tx := ax.symm.trans ex
  have ty := ay.symm.trans ey
  have rx := z.way_spec p false
  have ry := z.way_spec q false
  have mx : f (k,i) ∈ U := rx.first ▸ mem p tx 0 (by rw [← tx]; exact rx.pos)
  by_cases same : f (k,i) = f (l,j)
  · rw [← same]
    exact ⟨0,Nat.zero_le _,rfl,still mx⟩
  have hs : x.kind = .stem := by
    by_contra h
    exact same (congrArg f (p.same_point q (tx.trans ty.symm) (by rwa [tx])))
  obtain rfl := p.same_block q (congrArg Name.root (tx.trans ty.symm))
  have hi : 1 < x.height := by rw [Name.height,hs]; decide
  have my : f (k,j) ∈ U := ry.first ▸ mem q ty 0 (by rw [← ty]; exact ry.pos)
  have eq : way s f k i false 1 = way s f k j false 1 :=
    congrArg (fun r => f (k,r)) ((stem_step _ _ p.bound (congrArg Name.kind tx |>.trans hs)).trans
      (stem_step _ _ q.bound (congrArg Name.kind ty |>.trans hs)).symm)
  have left := rx.edge 0 (by rw [tx]; exact hi)
  have right := ry.edge 0 (by rw [ty]; exact hi)
  rw [rx.first] at left
  rw [ry.first,← eq] at right
  exact ⟨2,by rw [extra,ite_eq_left hs],rfl,two mx (mem p tx 1 hi) my left (G.symm right) same⟩

private def patch (u w : ℕ → V) := (range 3).image u ∪ (range 2).image w

private theorem patch_sub (C : (G.restrict B).Circuit 3 u) (p : (G.restrict B).Pane 2 u w) :
    patch u w ⊆ B := by
  intro r hr
  rcases mem_union.mp hr with h|h
  · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    exact (G.restrict_mem.mp (C.edge l (mem_range.mp hl))).1
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  exact (mem_inter.mp (p.w_mem (mem_range.mp hl))).2

private theorem tip (r : G.TrailIn T (u i) X t) (p : (G.restrict B).Pane 2 u w)
    (hi : i < 2) (fresh : w i ≠ u i → w i ∉ T) :
    G.TrailIn (insert (w i) T) (w i) X (t + Frame.Pane.extra u w i) := by
  unfold Frame.Pane.extra
  split
  next h =>
    rw [h,Nat.add_zero]
    exact widen r (subset_insert _ _)
  next h =>
    exact r.first_out (fresh h) (G.symm (G.restrict_sub B _ ((p.contact i hi).leaf h).1))

private theorem both_tips (C : (G.restrict B).Circuit 3 u) (p : (G.restrict B).Pane 2 u w)
    (hi : i < 2) (hj : j < 2) (ne : i ≠ j)
    (r : G.TrailIn ((range 3).image u) (u i) (u j) t) :
    G.TrailIn (patch u w) (w i) (w j) (t + Frame.Pane.extra u w i + Frame.Pane.extra u w j) := by
  have outside (k : ℕ) (hk : k < 2) (h : w k ≠ u k) : w k ∉ (range 3).image u := by
    intro hr
    obtain ⟨a,ha,e⟩ := mem_image.mp hr
    exact (p.contact k hk).off_circuit h C (mem_range.mp ha) e.symm
  have diff : w j ≠ w i := fun e => ne.symm (p.w_inj (mem_range.mpr hj) (mem_range.mpr hi) e)
  have left := tip r p hi (outside _ hi)
  have right := tip left.turn p hj (fun h r => outside _ hj h ((mem_insert.mp r).resolve_left diff))
  have mem (a : ℕ) (ha : a < 2) : w a ∈ patch u w :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ha))
  exact widen right.turn (insert_subset (mem j hj) (insert_subset (mem i hi) subset_union_left))

private theorem across (C : (G.restrict B).Circuit 3 u) (p : (G.restrict B).Pane 2 u w)
    (hi : i < 2) (hj : j < 2) (ne : i ≠ j) :
    let r := 1 + Frame.Pane.extra u w i + Frame.Pane.extra u w j
    G.TrailIn (patch u w) (w i) (w j) r ∧ G.TrailIn (patch u w) (w i) (w j) (r+1) := by
  have edge (k l : ℕ) (hk : k < 3) (hl : l < 3) (h : k ≠ l) : u l ∈ G.nb (u k) := by
    rcases show l = OS.roll 3 k ∨ k = OS.roll 3 l by unfold OS.roll; split_ifs <;> omega with e|e
    · rw [e]
      exact G.restrict_sub B _ (C.edge k hk)
    rw [e]
    exact G.symm (G.restrict_sub B _ (C.edge l hl))
  have mi := mem_image_of_mem u (mem_range.mpr (show i < 3 by omega))
  have mj := mem_image_of_mem u (mem_range.mpr (show j < 3 by omega))
  have mz := mem_image_of_mem u (mem_range.mpr (show 2 < 3 by decide))
  have e := edge i j (by omega) (by omega) ne
  have path := two mi mz mj (edge i 2 (by omega) (by decide) hi.ne)
    (edge 2 j (by decide) (by omega) hj.ne') (G.ne e)
  intro r
  refine ⟨both_tips C p hi hj ne (one mi mj e),?_⟩
  rw [show r+1 = 2 + Frame.Pane.extra u w i + Frame.Pane.extra u w j by unfold r; omega]
  exact both_tips C p hi hj ne path

/-- If the contacts differ, we have a second path through the omitted vertex. -/
private theorem passage (C : (G.restrict B).Circuit 3 u) (p : G.Tickets S B 2 u w g)
    (h : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c) :
    ∃ b ∈ B, ∃ d ∈ B, ∃ X ∈ G.nb b ∩ S, ∃ Y ∈ G.nb d ∩ S,
      a X = x ∧ a Y = y ∧ ∃ t, c = t+2 ∧ G.TrailIn (patch u w) b d t ∧
        (0 < t → G.TrailIn (patch u w) b d (t+1)) := by
  obtain ⟨i,hi,j,hj,l,hl,m,hm,ex,ey,ec⟩ := h
  refine ⟨w i,(mem_inter.mp (p.pane.w_mem hi)).2,w j,(mem_inter.mp (p.pane.w_mem hj)).2,
    _,p.hit i hi l hl,_,p.hit j hj m hm,ex,ey,?_⟩
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl] at ec
    exact ⟨0,ec,still (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))),by omega⟩
  rw [ite_eq_right e] at ec
  obtain ⟨r,r'⟩ := across C p.pane hi hj e
  exact ⟨_,by omega,r,fun _ => r'⟩

end PatchPair
open PatchPair

/-- A pair of common names joins the two triangular leaves. In an odd
circuit at least one leaf uses an edge of its triangle, which can be
replaced by the other two edges to get a short even circuit. -/
theorem Placed.no_patch_pair (z : Placed G n v s S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 12) (_hn : 11 ≤ n) (tags : Tags s f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (D : (G.restrict B).Circuit 3 u')
    (p : G.Tickets S B 2 u w g) (q : G.Tickets S B 2 u' w' g')
    (hd : Disjoint ((range 3).image u) ((range 3).image u'))
    (bad : ∃ x y c d, x.root ≠ y.root ∧
      PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c ∧
      PartDistance (Frame.Pane.extra u' w') (Frame.capture a g') x y d ∧
      c+d+extra x+extra y ≤ 8) : False := by
  obtain ⟨x,y,c,d,hne,px,qx,bound⟩ := bad
  obtain ⟨b,bu,e,eu,X,hX,Y,hY,ex,ey,t,ct,r,r'⟩ := passage C p px
  obtain ⟨b',bu',e',eu',X',hX',Y',hY',ex',ey',l,dl,s₁,s₂⟩ := passage D q qx
  obtain ⟨A,ha,pa,i,hi,ie,rx⟩ := connector z H tags hb bu' bu hX' hX ex' ex
  obtain ⟨T,ht,pt,j,hj,je,ry⟩ := connector z H tags hb eu eu' hY hY' ey ey'
  have sep : Disjoint B S := disjoint_left.mpr fun _ m => (mem_sdiff.mp (hb m)).2
  have psub := patch_sub C p.pane
  have qsub := patch_sub D q.pane
  have pq := C.extended_disjoint D hd p.pane q.pane (by decide) (by decide)
  have at' := separate z hne pa pt
  have odd {r₁ r₂ : ℕ} (h₁ : G.TrailIn (patch u w) b e r₁)
      (h₂ : G.TrailIn (patch u' w') b' e' r₂) (h : r₁+r₂ ≤ t+l+1) :
      (r₁+j+r₂+i+4) % 2 = 1 := by
    have cyc := h₁.four ry h₂.turn rx (mem_inter.mp hY).1 (G.symm (mem_inter.mp hY').1)
      (mem_inter.mp hX').1 (G.symm (mem_inter.mp hX).1) (sep.mono psub ht)
      pq (sep.mono psub ha) (sep.mono qsub ht).symm at'.symm (sep.mono qsub ha)
    have : (r₁+j+r₂+i+4) % 2 ≠ 0 := fun h' => hf _ (by omega) h' cyc
    omega
  have o := odd r s₁ (by omega)
  by_cases h : 0 < t
  · have := odd (r' h) s₁ (by omega)
    omega
  have := odd r (s₂ (by omega)) (by omega)
  omega

end Chroma.TriWord
end

/- NoEcho -/
section
namespace Chroma.TriWord.Placed
open Finset Survey Frame.RootLoop
variable {V : Type} [DecidableEq V] {G : Frame V} {n k : ℕ}
  {v u w : ℕ → V} {s : Script} {S B : Finset V} {f : ℕ × ℕ → V}
  {a : V → Name} {g : ℕ → ℕ → V}

/-- Four consecutive direct contacts cannot read A B B A in roots
when the two middle contacts have a single possible attachment point. -/
theorem no_echo_at (z : Placed G n v s S f) (H : G.LongStage)
    (tags : Tags s f a) (hb : B ⊆ G.verts \ S) (t : G.Tickets S B k u w g)
    (i : ℕ) (hi : i+3 < k)
    (hd : ∀ j, i ≤ j → j ≤ i+3 → Frame.Pane.extra u w j = 0)
    (outer : (a (g i 0)).root = (a (g (i+3) 0)).root)
    (inner : (a (g (i+1) 0)).root = (a (g (i+2) 0)).root)
    (small : (a (g (i+1) 0)).height ≤ 2 ∨ Regular s) : False := by
  have mem (j : ℕ) (hj : j < k) : u j ∈ B := (mem_inter.mp (t.pane.mem j hj)).2
  have hit (j : ℕ) (hl : i ≤ j) (hr : j ≤ i+3) : g j 0 ∈ G.nb (u j) ∩ S := by
    have d : w j = u j := by
      by_contra hn
      have h := hd j hl hr
      rw [Frame.Pane.extra,ite_eq_right hn] at h
      contradiction
    rw [← d]
    exact t.hit j (by omega) 0 (Nat.zero_le _)
  have adj (j : ℕ) (hj : j+1 < k) : u (j+1) ∈ G.nb (u j) :=
    G.restrict_sub B _ (t.pane.edge _ hj)
  have tri : G.HasTri (u (i+1)) := by
    have hx := hit (i+1) (by omega) (by omega)
    have hy := hit (i+2) (by omega) (by omega)
    have edge := adj (i+1) (by omega)
    rcases z.root_overlap H tags hb (mem _ (by omega)) hx (mem _ (by omega)) hy
      (.inl (G.ne edge)) inner with ⟨eq,_⟩ | ⟨_,nr,high,_⟩
    · rw [← eq] at hy
      exact ⟨_,edge,_,(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩
    exact (small.elim (fun h => by omega) nr).elim
  have p : PathHit G B (u i) (u (i+3)) 3 True := by
    refine ⟨fun j => u (i+j),rfl,rfl,fun j hj => mem _ (by omega),?_,
      fun j hj => adj (i+j) (by omega),fun _ => ⟨1,by decide,tri⟩⟩
    intro j hj l hl e
    exact Nat.add_left_cancel (t.pane.inj (mem_range.mpr (show i+j < k by omega))
      (mem_range.mpr (show i+l < k by omega)) e)
  have ne : u i ≠ u (i+3) :=
    fun e => (show i ≠ i+3 by omega)
      (t.pane.inj (mem_range.mpr (by omega)) (mem_range.mpr hi) e)
  have hx := hit i le_rfl (by omega)
  have hy := hit (i+3) (by omega) le_rfl
  have hn := z.plan.size
  rcases z.root_overlap H tags hb (mem _ (by omega)) hx (mem _ hi) hy (.inl ne) outer with
    ⟨eq,_⟩ | ⟨hne,_,_,c,hc,cx,cy,_⟩
  · rw [← eq] at hy
    have out : g i 0 ∉ B := fun h => (mem_sdiff.mp (hb h)).2 (mem_inter.mp hx).2
    obtain ⟨q,hq,htri⟩ := via_one p out (G.symm (mem_inter.mp hx).1)
      (G.symm (mem_inter.mp hy).1) ne
    exact z.plan.near.least 5 (by decide) (by omega) q hq (htri (.inl trivial))
  obtain ⟨q,hq,htri⟩ := via_two p hb hx hy hne hc cx cy
  exact z.plan.near.least 7 (by decide) (by omega) q hq (htri (.inl trivial))

theorem no_echo (z : Placed G n v s S f) (H : G.LongStage)
    (tags : Tags s f a) (hb : B ⊆ G.verts \ S) (t : G.Tickets S B 5 u w g) :
    ¬ Echo (Frame.Pane.extra u w) (Frame.capture a g) := by
  rintro ⟨hd,i,hi,outer,inner,_,small⟩
  exact z.no_echo_at H tags hb t i (by omega) (fun j _ hj => hd j (by omega))
    (congrArg Name.root outer) (congrArg Name.root inner) (.inl small.le)

end Chroma.TriWord.Placed
end

/- FarLines -/
section
namespace Chroma.Ten
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {S B : Finset V}
  {x y u v X U : V} {t r m i j h d : ℕ} {w z : ℕ → V}

/-- Join two marked routes at their final tips, reversing the second route.
The statement keeps the vertex positions on both sides. -/
theorem Line.stitch (p : Line G S x y t w) (q : Line G B u v r z)
    (sb : Disjoint S B) (yv : y ∈ G.nb v) :
    ∃ f, Line G (S ∪ B) x u (t+r+1) f ∧
      (∀ a ≤ t, f a = w a) ∧ (∀ a, t < a → f a = z (t+r+1-a)) := by
  obtain ⟨p0,pt,pm,pi,pe⟩ := p
  obtain ⟨q0,qr,qm,qi,qe⟩ := q
  let f (a : ℕ) := if a ≤ t then w a else z (t+r+1-a)
  have L (a : ℕ) (ha : a ≤ t) : f a = w a := ite_eq_left ha
  have R (a : ℕ) (ha : t < a) : f a = z (t+r+1-a) := ite_eq_right ha.not_ge
  have sep (a b : ℕ) (ha : a ≤ t) (hb : b ≤ r) : w a ≠ z b :=
    fun eq => disjoint_left.mp sb (pm a ha) (eq.symm ▸ qm b hb)
  refine ⟨f,⟨(L 0 (Nat.zero_le _)).trans p0,?_,?_,?_,?_⟩,L,R⟩
  · rw [R _ (by omega),Nat.sub_self,q0]
  · intro a ha
    by_cases al : a ≤ t
    · rw [L _ al]
      exact mem_union_left _ (pm _ al)
    rw [R _ (by omega)]
    exact mem_union_right _ (qm _ (by omega))
  · intro a ha b hb eq
    by_cases al : a ≤ t <;> by_cases bl : b ≤ t
    · rw [L _ al,L _ bl] at eq
      exact pi _ al _ bl eq
    · rw [L _ al,R _ (by omega)] at eq
      exact (sep _ _ al (by omega) eq).elim
    · rw [R _ (by omega),L _ bl] at eq
      exact (sep _ _ bl (by omega) eq.symm).elim
    rw [R _ (by omega),R _ (by omega)] at eq
    have := qi _ (by omega) _ (by omega) eq
    omega
  intro a ha
  rcases lt_trichotomy a t with l|rfl|g
  · rw [L _ l,L _ l.le]
    exact pe _ l
  · rw [R (a+1) (by omega),show a+r+1-(a+1) = r by omega,qr,L _ le_rfl,pt]
    exact G.symm yv
  rw [R (a+1) (by omega),R _ g,show t+r+1-a = (t+r+1-(a+1))+1 by omega]
  exact G.symm (qe _ (by omega))

/-- The first and last tips close the two routes to a circuit. -/
theorem Line.enclose (p : Line G S x y t w) (q : Line G B u v r z)
    (sb : Disjoint S B) (xu : x ∈ G.nb u) (yv : y ∈ G.nb v) (len : 1 ≤ t+r) :
    ∃ f, G.Circuit (t+r+2) f ∧
      (∀ a ≤ t, f a = w a) ∧ (∀ b ≤ r, f (t+r+1-b) = z b) := by
  obtain ⟨f,⟨f0,fl,_,fi,fe⟩,L,R⟩ := p.stitch q sb yv
  refine ⟨f,⟨by omega,?_,?_⟩,L,?_⟩
  · intro a ha b hb
    exact fi _ (Nat.le_of_lt_succ (mem_range.mp ha))
      _ (Nat.le_of_lt_succ (mem_range.mp hb))
  · intro a ha
    unfold roll
    split
    · exact fe _ (by omega)
    rw [show a = t+r+1 by omega,f0,fl]
    exact xu
  intro b hb
  rw [R _ (by omega),show t+r+1-(t+r+1-b) = b by omega]

theorem no_touch_bound (sb : Disjoint S B) (p : Line G S x y t w) (q : Line G B u v r z)
    (xu : x ∈ G.nb u) (yv : y ∈ G.nb v) (le : t+r+2 ≤ 10) (lt : 2 ≤ t+r)
    (no : NoTouch G) (tri : G.HasTri x) : False := by
  obtain ⟨f,C,L,_⟩ := p.enclose q sb xu yv (by omega)
  exact no _ (by omega) le f C ⟨0,by omega,by rwa [L _ (Nat.zero_le _),p.1]⟩

omit [DecidableEq V] in
/-- Stop an access path at its first intersection with the marked route,
and read the resulting arm outwards from that intersection. -/
theorem first_arm (hi : i ≤ t) (a : G.TrailIn S X (w i) h) :
    ∃ l ≤ h, ∃ k ≤ t, ∃ f, Line G S (w k) X l f ∧
      ∀ b, 0 < b → b ≤ l → ∀ c ≤ t, f b ≠ w c := by
  classical
  obtain ⟨g,g0,gl,gm,gi,ge⟩ := a
  have ex : ∃ l, l ≤ h ∧ ∃ k ≤ t, g l = w k := ⟨h,le_rfl,i,hi,gl⟩
  let l := Nat.find ex
  obtain ⟨hl,k,hk,eq⟩ : l ≤ h ∧ ∃ k ≤ t, g l = w k := Nat.find_spec ex
  refine ⟨l,hl,k,hk,fun b => g (l-b),⟨eq,by simp only [Nat.sub_self,g0],
    fun b _ => gm _ (by omega),?_,?_⟩,?_⟩
  · intro b hb c hc he
    have := gi _ (by omega) _ (by omega) he
    omega
  · intro b hb
    have e := G.symm (ge (l-(b+1)) (by omega))
    rwa [show l-(b+1)+1 = l-b by omega] at e
  intro b hb hb' c hc e
  exact Nat.find_min ex (show l-b < l by omega) ⟨by omega,c,hc,e⟩

omit [DecidableEq V] in
private theorem cross_fresh (p : Line G S x y t w) (q : Line G B u v r z)
    (ten : t+r+2=10) (dx : X ≠ x ∨ U ≠ u) (dy : X ≠ y ∨ U ≠ v)
    (hi : i ≤ t) (hj : j ≤ r) (ex : X = w i) (eu : U = z j) :
    t+r+1-j ≠ roll 10 i ∧ i ≠ roll 10 (t+r+1-j) := by
  have dl : i ≠ 0 ∨ j ≠ 0 := by
    by_contra! e
    rw [e.1,p.1] at ex
    rw [e.2,q.1] at eu
    exact dx.elim (· ex) (· eu)
  have dr : i ≠ t ∨ j ≠ r := by
    by_contra! e
    rw [e.1,p.2.1] at ex
    rw [e.2,q.2.1] at eu
    exact dy.elim (· ex) (· eu)
  unfold roll
  split_ifs <;> omega

/-- A third marked edge, with access paths to both sides of a ten-cycle,
contains an ear after cutting both paths at their first hits. -/
theorem third_bound (sb : Disjoint S B) (p : Line G S x y t w) (q : Line G B u v r z)
    (xu : x ∈ G.nb u) (yv : y ∈ G.nb v) (ten : t+r+2=10) (slow : Slow G m)
    (cross : X ∈ G.nb U) (dx : X ≠ x ∨ U ≠ u) (dy : X ≠ y ∨ U ≠ v)
    (hi : i ≤ t) (hj : j ≤ r) (a : G.TrailIn S X (w i) h) (b : G.TrailIn B U (z j) d) :
    m ≤ h+1+d := by
  obtain ⟨f,C,L,R⟩ := p.enclose q sb xu yv (by omega)
  rw [ten] at C
  obtain ⟨l,hl,I,hI,g,ga,go⟩ := first_arm hi a
  obtain ⟨s,hs,J,hJ,e,eb,eo⟩ := first_arm hj b
  obtain ⟨F,⟨F0,Fl,_,Fi,Fe⟩,FL,FR⟩ := ga.stitch eb sb cross
  apply Nat.le_trans _ (show l+s+1 ≤ h+1+d by omega)
  apply slow f C I (t+r+1-J)
  refine ⟨F,by omega,by omega,by omega,by omega,F0.trans (L _ hI).symm,
    Fl.trans (R _ hJ).symm,?_,Fe,?_,?_⟩
  · intro k hk c hc
    exact Fi _ (Nat.le_of_lt_succ (mem_range.mp hk))
      _ (Nat.le_of_lt_succ (mem_range.mp hc))
  · intro k hk hk' c hc eq
    have right (gt : t < c) : f c = z (t+r+1-c) := by
      have := R (t+r+1-c) (by omega)
      rwa [show t+r+1-(t+r+1-c) = c by omega] at this
    by_cases kl : k ≤ l
    · rw [FL _ kl] at eq
      by_cases ct : c ≤ t
      · exact go k hk kl c ct (eq.trans (L _ ct))
      have ez := eq.trans (right (by omega))
      exact disjoint_left.mp sb (ga.2.2.1 k kl) (ez.symm ▸ q.2.2.1 _ (by omega))
    rw [FR _ (by omega)] at eq
    by_cases ct : c ≤ t
    · have ew := eq.trans (L _ ct)
      exact disjoint_left.mp sb (p.2.2.1 _ ct) (ew ▸ eb.2.2.1 _ (by omega))
    exact eo _ (by omega) (by omega) _ (by omega) (eq.trans (right (by omega)))
  intro one
  have gx := ga.2.1
  have eu := eb.2.1
  rw [show l = 0 by omega,ga.1] at gx
  rw [show s = 0 by omega,eb.1] at eu
  exact cross_fresh p q ten dx dy hI hJ gx.symm eu.symm

/-- An omitted arc on the second side is itself an ear. -/
theorem arc_bound (sb : Disjoint S B) (p : Line G S x y t w) (q : Line G B u v r z)
    (xu : x ∈ G.nb u) (yv : y ∈ G.nb v) (ten : t+r+2=10) (slow : Slow G m)
    {i j d : ℕ} {o : ℕ → V} (hij : i < j) (hj : j ≤ r)
    (alt : Line G B (z i) (z j) d o)
    (apart : ∀ a, 0 < a → a < d → ∀ b ≤ r, o a ≠ z b)
    (fresh : d = 1 → i+1 < j) : m ≤ d := by
  obtain ⟨f,C,L,R⟩ := p.enclose q sb xu yv (by omega)
  rw [ten] at C
  obtain ⟨f0,fd,fm,fi,fe⟩ := alt
  have hi := hij.le.trans hj
  have pos : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,f0] at fd
    exact hij.ne (q.2.2.2.1 _ hi _ hj fd)
  apply slow f C (t+r+1-i) (t+r+1-j)
  refine ⟨o,by omega,by omega,by omega,pos,f0.trans (R _ hi).symm,
    fd.trans (R _ hj).symm,?_,fe,?_,?_⟩
  · intro a ha b hb
    exact fi _ (Nat.le_of_lt_succ (mem_range.mp ha))
      _ (Nat.le_of_lt_succ (mem_range.mp hb))
  · intro a ha ha' b hb eq
    by_cases bt : b ≤ t
    · have ew := eq.trans (L _ bt)
      exact disjoint_left.mp sb (p.2.2.1 _ bt) (ew ▸ fm _ ha'.le)
    have ez := R (t+r+1-b) (by omega)
    rw [show t+r+1-(t+r+1-b) = b by omega] at ez
    exact apart _ ha ha' _ (by omega) (eq.trans ez)
  intro one
  have := fresh one
  unfold roll
  split_ifs <;> omega

end Chroma.Ten
end

/- FarPane -/
section
namespace Chroma.Ten.FarPane
open Finset Frame.Pane Survey.Far
variable {V : Type} [DecidableEq V] {G : Frame V} {B : Finset V}
  {x y Y : V} {u w z : ℕ → V} {i j k r l d q : ℕ}

/-- If a contact is a leaf, attach it at the end of a path without
changing the indices of the old path. -/
private theorem append_leaf (a : Line G B x y r z)
    (c : (G.restrict B).Contact y Y) (outside : Y ≠ y → ∀ b ≤ r, Y ≠ z b) :
    ∃ p, Line G B x Y (r + if Y = y then 0 else 1) p ∧ ∀ b ≤ r, p b = z b := by
  by_cases e : Y = y
  · rw [ite_eq_left e,e,Nat.add_zero]
    exact ⟨z,a,fun _ _ => rfl⟩
  rw [ite_eq_right e]
  obtain ⟨hz,he,hm,hi,ha⟩ := a
  have contact := (c.leaf e).1
  let p (b : ℕ) := if b ≤ r then z b else Y
  have old (b : ℕ) (hb : b ≤ r) : p b = z b := ite_eq_left hb
  have endp : p (r+1) = Y := ite_eq_right (by omega)
  refine ⟨p,⟨(old 0 (Nat.zero_le _)).trans hz,endp,?_,?_,?_⟩,old⟩
  · intro b hb
    rcases hb.eq_or_lt with h|h
    · rw [h,endp]
      exact (G.restrict_mem.mp contact).2.2
    rw [old b (by omega)]
    exact hm _ (by omega)
  · intro b hb t ht eq
    dsimp only [p] at eq
    split_ifs at eq with h h' h'
    · exact hi _ h _ h' eq
    · exact (outside e b h eq.symm).elim
    · exact (outside e t h' eq).elim
    omega
  intro b hb
  rw [old b (by omega)]
  rcases (show b ≤ r by omega).eq_or_lt with h|h
  · rw [h,endp,he]
    exact G.restrict_sub B _ contact
  rw [old _ h]
  exact ha _ h

omit [DecidableEq V] in
private theorem backwards (a : Line G B x y r z) :
    Line G B y x r (fun b => z (r-b)) := by
  obtain ⟨hz,he,hm,hi,ha⟩ := a
  refine ⟨he,by simpa using hz,fun _ _ => hm _ (Nat.sub_le ..),?_,?_⟩
  · intro b hb t ht eq
    have := hi _ (Nat.sub_le r b) _ (Nat.sub_le r t) eq
    omega
  intro b hb
  have h := G.symm (ha (r-(b+1)) (by omega))
  rw [show r-(b+1)+1 = r-b by omega] at h
  exact h

private theorem prepend_leaf (p : (G.restrict B).Pane k u w)
    (hi : i < k) (a : Line G B (u i) y r z)
    (deg : ∀ b ≤ r, 2 ≤ ((G.restrict B).nb (z b)).card) :
    ∃ s, Line G B (w i) y (r + extra u w i) s ∧
      ∀ b ≤ r, s (b + extra u w i) = z b := by
  have off (h : w i ≠ u i) (b : ℕ) (_ : b ≤ r) : w i ≠ z (r-b) := by
    intro eq
    have hs := ((p.contact _ hi).leaf h).2.2
    rw [eq] at hs
    have := deg _ (Nat.sub_le r b)
    omega
  obtain ⟨s,hs,old⟩ := append_leaf (backwards a) (p.contact i hi) off
  refine ⟨_,backwards hs,?_⟩
  intro b hb
  rw [show r + extra u w i - (b + extra u w i) = r-b by omega,old _ (Nat.sub_le ..)]
  exact congrArg z (show r-(r-b) = b by omega)

theorem width (u w : ℕ → V) (i : ℕ) : extra u w i ≤ 1 := by
  unfold extra
  split <;> decide

/-- Explicit path between the two contacts. Each old index is shifted
by exactly the length of the first leaf edge. -/
private theorem stretch (p : (G.restrict B).Pane k u w)
    (hi : i < k) (hj : j < k) (hij : i < j) (a : Line G B (u i) (u j) r z)
    (deg : ∀ b ≤ r, 2 ≤ ((G.restrict B).nb (z b)).card) :
    ∃ s, Line G B (w i) (w j) (r + extra u w i + extra u w j) s ∧
      ∀ b ≤ r, s (b + extra u w i) = z b := by
  obtain ⟨s,hs,old⟩ := prepend_leaf p hi a deg
  have off (h : w j ≠ u j) (b : ℕ) (hb : b ≤ r + extra u w i) : w j ≠ s b := by
    intro eq
    by_cases h' : b < extra u w i
    · have := width u w i
      rw [show b = 0 by omega,hs.1] at eq
      exact hij.ne' (p.w_inj (mem_range.mpr hj) (mem_range.mpr hi) eq)
    rw [show b = b - extra u w i + extra u w i by omega,old _ (by omega)] at eq
    have hd := ((p.contact j hj).leaf h).2.2
    rw [eq] at hd
    have := deg (b - extra u w i) (by omega)
    omega
  obtain ⟨v,hv,stay⟩ := append_leaf hs (p.contact j hj) off
  exact ⟨v,hv,fun b hb => (stay _ (by omega)).trans (old b hb)⟩

private theorem segment (p : (G.restrict B).Pane k u w) (hj : j < k) (hij : i ≤ j) :
    Line G B (u i) (u j) (j-i) (fun b => u (i+b)) ∧
      ∀ b ≤ j-i, 2 ≤ ((G.restrict B).nb (u (i+b))).card := by
  refine ⟨⟨rfl,congrArg u (by omega),?_,?_,?_⟩,fun b hb => (p.contact _ (by omega)).degree⟩
  · intro b hb
    exact (mem_inter.mp (p.mem _ (by omega))).2
  · intro a ha b hb eq
    have := p.inj (mem_range.mpr (show i+a < k by omega))
      (mem_range.mpr (show i+b < k by omega)) eq
    omega
  intro b hb
  exact G.restrict_sub B _ (p.edge (i+b) (by omega))

private theorem reach (p : (G.restrict B).Pane k u w) (hi : i < k) (hj : j < k) :
    G.TrailIn B (w i) (u j) (j-i + (i-j) + extra u w i) := by
  rcases le_total i j with h|h
  · obtain ⟨a,b⟩ := segment p hj h
    obtain ⟨s,hs,_⟩ := prepend_leaf p hi a b
    rw [Nat.sub_eq_zero_of_le h,Nat.add_zero]
    exact ⟨s,hs⟩
  obtain ⟨a,b⟩ := segment p hi h
  obtain ⟨s,hs,_⟩ := prepend_leaf p hi (backwards a)
    (fun t _ => b _ (Nat.sub_le (i-j) t))
  rw [Nat.sub_eq_zero_of_le h,Nat.zero_add]
  exact ⟨s,hs⟩

private theorem stationary (hx : x ∈ B) : G.TrailIn B x x 0 :=
  ⟨fun _ => x,rfl,rfl,fun _ _ => hx,by intros; omega,by intros; omega⟩

/-- Project the third contact onto the interval of the first two. In
an endpoint column the path already includes the entire leaf edge. -/
theorem straight (p : (G.restrict B).Pane k u w) (hi : i < k) (hj : j < k)
    (hij : i < j) (hl : l < k) :
    ∃ s, Line G B (w i) (w j) (j-i + extra u w i + extra u w j) s ∧
      ∃ b ≤ j-i + extra u w i + extra u w j,
        G.TrailIn B (w l) (s b) (offset (extra u w) i j l) := by
  obtain ⟨a,deg⟩ := segment p hj hij.le
  obtain ⟨s,hs,old⟩ := stretch p hi hj hij a deg
  refine ⟨_,hs,?_⟩
  unfold offset
  split
  next h =>
    rcases h with rfl|rfl
    · refine ⟨0,Nat.zero_le _,?_⟩
      rw [hs.1]
      exact stationary (mem_inter.mp (p.w_mem hl)).2
    refine ⟨_,le_rfl,?_⟩
    rw [hs.2.1]
    exact stationary (mem_inter.mp (p.w_mem hl)).2
  let n := max i (min j l)
  have hn : i ≤ n ∧ n ≤ j := by unfold n; omega
  refine ⟨n-i + extra u w i,by omega,?_⟩
  rw [old _ (by omega),show i+(n-i) = n by omega,
    show i-l+(l-j) = n-l+(l-n) by unfold n; omega]
  exact reach p hl (by omega)

variable {s t : ℕ → ℕ} {A D : ℕ → Prop}

private theorem along (c : (G.restrict B).Circuit q u) (a : WheelArc q i j r A s) :
    Line G B (u i) (u j) r (fun b => u (s b)) := by
  refine ⟨congrArg u a.first,congrArg u a.last,?_,?_,?_⟩
  · intro b hb
    exact (G.restrict_mem.mp (c.edge _ (a.span b hb).1)).1
  · intro b hb d hd eq
    exact a.inj _ hb _ hd
      (c.inj (mem_range.mpr (a.span b hb).1) (mem_range.mpr (a.span d hd).1) eq)
  intro b hb
  exact G.restrict_sub B _ ((c.arc_half a).edge b hb)

/-- Take one arc between the two supporting positions and attach the
contact edges. The interior of the other arc avoids that entire path. -/
theorem opposite (p : (G.restrict B).Pane k u w) (hi : i < k) (hj : j < k)
    (hij : i < j) (c : (G.restrict B).Circuit q u) (a : WheelArc q i j r A s)
    (b : WheelArc q i j d D t) (meet : ∀ n, A n → D n → n = i ∨ n = j) :
    ∃ z o, Line G B (w i) (w j) (r + extra u w i + extra u w j) z ∧
      Line G B (z (0 + extra u w i)) (z (r + extra u w i)) d o ∧
      ∀ n, 0 < n → n < d → ∀ l ≤ r + extra u w i + extra u w j, o n ≠ z l := by
  obtain ⟨v,hv,old⟩ := stretch p hi hj hij (along c a)
    (fun l hl => c.two_nb (a.span _ hl).1)
  refine ⟨v,fun n => u (t n),hv,?_,?_⟩
  · rw [old 0 (Nat.zero_le _),old r le_rfl,a.first,a.last]
    exact along c b
  intro n hn hn' l hl eq
  have tn := (b.span n hn'.le).1
  by_cases left : l < extra u w i
  · have := width u w i
    rw [show l = 0 by omega,hv.1] at eq
    exact (p.contact i hi).off_circuit
      (by intro e; simp [extra,e] at left) c tn eq.symm
  by_cases right : r + extra u w i < l
  · have := width u w j
    rw [show l = r + extra u w i + extra u w j by omega,hv.2.1] at eq
    exact (p.contact j hj).off_circuit
      (by intro e; simp [extra,e] at right hl; omega) c tn eq.symm
  have hm : l - extra u w i ≤ r := by omega
  rw [show l = l - extra u w i + extra u w i by omega,old _ hm] at eq
  have same := c.inj (mem_range.mpr tn) (mem_range.mpr (a.span _ hm).1) eq
  rcases meet (t n) (same.symm ▸ (a.span _ hm).2) (b.span _ hn'.le).2 with h|h
  · exact hn.ne' (b.inj _ hn'.le _ (Nat.zero_le _) (h.trans b.first.symm))
  exact hn'.ne (b.inj _ hn'.le _ le_rfl (h.trans b.last.symm))

end Chroma.Ten.FarPane
end

/- AuxCircuit -/
section
namespace Chroma.Ten.AuxArc
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {n i j k t : ℕ} {v w : ℕ → V} {p : List ℕ} {tri : Bool}

def edge (P : Core) (i j : ℕ) : Bool :=
  (P.rows[i]?.getD []).contains j

theorem edge_iff : edge P i j = true ↔ j ∈ typed P.rows i := by
  simp [edge,typed]

theorem follow (c : G.Copy P.rows v) (hi : i < P.rows.length)
    (h : edge P i j = true) : v j ∈ G.nb (v i) :=
  c.nb _ hi (mem_image_of_mem v (edge_iff.mp h))

/-- Encoded core path from j back to i. -/
def pathOK (P : Core) (i j : ℕ) (p : List ℕ) : Bool :=
  decide (1 < p.length ∧ p.Nodup) && (p.getD 0 0 == j) &&
    (p.getD (p.length-1) 0 == i) && p.all (· < P.rows.length) &&
    (List.range (p.length-1)).all (fun k => edge P (p.getD k 0) (p.getD (k+1) 0))

theorem close (c : G.Copy P.rows v) (e : Extra G P v i j t w)
    (h : pathOK P i j p = true) (hs : 3 ≤ t + (p.length-1)) :
    ∃ u, G.Circuit (t + (p.length-1)) u ∧
      (∀ a ∈ p, ∃ b < t + (p.length-1), u b = v a) ∧
      (∀ a ≤ t, ∃ b < t + (p.length-1), u b = w a) := by
  simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hl,nd⟩,first⟩,last⟩,mem⟩,step⟩ := h
  let f (r : ℕ) := p.getD r 0
  have lt (r : ℕ) (hr : r < p.length) : f r < P.rows.length := by
    unfold f
    rw [List.getD_eq_getElem _ _ hr]
    exact mem _ (List.getElem_mem hr)
  have inj (a : ℕ) (ha : a < p.length) (b : ℕ) (hb : b < p.length)
      (he : v (f a) = v (f b)) : a = b := by
    have eq := c.inj (mem_range.mpr (lt a ha)) (mem_range.mpr (lt b hb)) he
    unfold f at eq
    rw [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb] at eq
    exact nd.getElem_inj_iff.mp eq
  have old : G.HalfStep (p.length-1) (fun r => v (f r)) :=
    ⟨fun a ha b hb => inj a (by omega) b (by omega),
      fun r hr => follow c (lt r (by omega)) (step _ hr)⟩
  have new : G.HalfStep t w :=
    ⟨fun a ha b hb => e.inj (mem_range.mpr (Nat.lt_succ_of_lt ha))
      (mem_range.mpr (Nat.lt_succ_of_lt hb)),e.edge⟩
  have sep : ∀ a < p.length-1, ∀ b < t, v (f a) ≠ w b := by
    intro a ha b hb eq
    rcases Nat.eq_zero_or_pos b with rfl|pos
    · rw [e.first,← last] at eq
      exact ha.ne (inj a (by omega) (p.length-1) (by omega) eq)
    exact e.outside _ pos hb _ (lt _ (by omega)) eq.symm
  obtain ⟨u,m,uold,unew⟩ := old.join new ((congrArg v last).trans e.first.symm) sep
  rw [Nat.add_comm t] at hs ⊢
  have endeq : u (p.length-1+t) = u 0 := by
    rw [unew,e.last,uold _ (Nat.zero_le _)]
    exact congrArg v first.symm
  have ht := e.pos
  refine ⟨u,m.close hs endeq,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨b,by omega,(uold b (by omega)).trans (congrArg v (List.getD_eq_getElem _ _ hb))⟩
  intro a ha
  rcases ha.eq_or_lt with rfl|lt'
  · exact ⟨0,by omega,endeq.symm.trans (unew a)⟩
  exact ⟨_,Nat.add_lt_add_left lt' _,unew a⟩

theorem swap (h : Visit G P v i j t tri)
    (flip : edge P j i = true → edge P i j = true) : Visit G P v j i t tri := by
  obtain ⟨w,e,hit⟩ := h
  refine ⟨fun k => w (t-k),⟨e.right,e.left,e.ne.symm,e.pos,e.last,by simpa using e.first,
    ?_,?_,?_,fun ht hj => e.fresh ht (edge_iff.mp (flip (edge_iff.mpr hj)))⟩,?_⟩
  · intro x hx y hy eq
    have hx' := mem_range.mp hx
    have hy' := mem_range.mp hy
    have := e.inj (mem_range.mpr (show t-x < t+1 by omega))
      (mem_range.mpr (show t-y < t+1 by omega)) eq
    omega
  · intro k hk
    have he := G.symm (e.edge (t-(k+1)) (by omega))
    rw [show t-(k+1)+1=t-k by omega] at he
    exact he
  · intro k hk hk'
    exact e.outside _ (by omega) (by omega)
  intro b
  obtain ⟨k,hk,ht⟩ := hit b
  exact ⟨t-k,Nat.sub_le _ _,by dsimp only; rwa [show t-(t-k) = k by omega]⟩

end Chroma.Ten.AuxArc
end

/- AuxRules -/
section
namespace Chroma.Ten.AuxArc
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {n i j k t : ℕ} {v w : ℕ → V} {p : List ℕ} {tri : Bool}

/-- A triangle already visible at some point of the core path. -/
def touched (P : Core) (p : List ℕ) : Bool :=
  p.any fun a =>
    let ns := P.rows[a]?.getD []
    decide (a < P.rows.length) &&
      ns.any fun b => decide (b < P.rows.length) && ns.any (edge P b)

theorem touch (c : G.Copy P.rows v) (h : touched P p = true) :
    ∃ a ∈ p, G.HasTri (v a) := by
  simp only [touched,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,ha,la,b,hb,lb,d,hd,bd⟩ := h
  exact ⟨a,ha,_,c.nb _ la (mem_image_of_mem v (List.mem_toFinset.mpr hb)),
    _,c.nb _ la (mem_image_of_mem v (List.mem_toFinset.mpr hd)),follow c lb bd⟩

def respects (P : Core) (n t : ℕ) (tri : Bool) (p : List ℕ) : Bool :=
  let q := t + (p.length-1)
  decide (4 ≤ q → (q < 10 → q % 2 ≠ 0) ∧ (q < n → tri = false ∧ touched P p = false))

theorem keeps (hf : G.NoEvenBelow 10) (z : Align G P n v)
    (h : Visit G P v i j t tri) (hp : pathOK P i j p = true) :
    respects P n t tri p = true := by
  obtain ⟨w,e,hit⟩ := h
  apply decide_eq_true
  intro hq
  obtain ⟨u,hu,core,outer⟩ := close z.1 e hp (le_trans (by decide : 3 ≤ 4) hq)
  refine ⟨fun hlt he => hf _ hlt he ⟨u,hu⟩,?_⟩
  intro hlt
  have none := z.2.1.least _ hq hlt u hu
  constructor
  · by_contra! no
    obtain ⟨a,ha,_,b,hb,d,hd,bd⟩ := hit (Bool.eq_true_of_not_eq_false no)
    obtain ⟨r,hr,hr'⟩ := outer a ha
    exact none ⟨r,hr,by rw [hr']; exact ⟨_,(mem_inter.mp hb).1,_,(mem_inter.mp hd).1,bd⟩⟩
  by_contra! no
  obtain ⟨a,ha,ht⟩ := touch z.1 (Bool.eq_true_of_not_eq_false no)
  obtain ⟨r,hr,hr'⟩ := core a ha
  exact none ⟨r,hr,hr'.symm ▸ ht⟩

theorem ten_cases (a : Aux P 10) : P = T5 ∨ P = A27 := by
  rcases a with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩
  · contradiction
  · exact .inl h
  exact .inr h

theorem ten_turns (a : Aux P 10) (z : Align G P 10 v) :
    G.turns 10 v = {0,5} := by
  have card : (G.turns 10 v).card ≤ ({0,5} : Finset ℕ).card := by rw [z.2.2]; decide
  refine (eq_of_subset_of_card_le ?_ card).symm
  apply insert_subset
  · refine Frame.mem_turns.mpr ⟨by decide,v 10,?_,?_⟩ <;>
      apply follow z.1 <;> rcases ten_cases a with rfl|rfl <;> decide
  apply singleton_subset_iff.mpr
  refine Frame.mem_turns.mpr ⟨by decide,v 11,?_,?_⟩ <;>
    apply follow z.1 <;> rcases ten_cases a with rfl|rfl <;> decide

/-- A new two-edge detour along a consecutive pair would be a third turn. -/
theorem third (a : Aux P 10) (z : Align G P 10 v)
    (h : Visit G P v i j 2 tri) (hj : j < 10) (he : j = i+1) :
    i = 0 ∨ i = 5 := by
  obtain ⟨w,e,_⟩ := h
  have left := e.edge 0 (by decide)
  have right := G.symm (e.edge 1 (by decide))
  rw [e.first] at left
  change w 1 ∈ G.nb (w 2) at right
  rw [e.last] at right
  have hjr : OS.roll 10 i = j := by unfold OS.roll; split <;> omega
  have inturn : i ∈ G.turns 10 v :=
    Frame.mem_turns.mpr ⟨by omega,w 1,left,by rwa [hjr]⟩
  rwa [ten_turns a z,mem_insert,mem_singleton] at inturn

/-- Retain one endpoint from each of the known turns. A triangle along the
four-edge exterior path would then increase the count on a ten-cycle. -/
theorem ten_tie (H : G.LongStage) (a : Aux P 10) (z : Align G P 10 v)
    (h : Visit G P v 10 11 4 true) : False := by
  obtain ⟨w,e,hit⟩ := h
  have hp : pathOK P 10 11 [11,6,7,8,9,0,10] = true := by
    rcases ten_cases a with rfl|rfl <;> decide +kernel
  obtain ⟨u,hu,core,outer⟩ := close z.1 e hp (by decide)
  change G.Circuit 10 u at hu
  have guest : G.Guests 10 v 4 w 1 := by
    obtain ⟨b,hb,x⟩ := hit rfl
    have inc : (range 10).image v ⊆ (range P.rows.length).image v :=
      image_mono v (range_mono (by rcases ten_cases a with rfl|rfl <;> decide))
    have sub := sdiff_subset_sdiff (Subset.refl G.verts) inc
    obtain ⟨mem,c,hc,d,hd,cd⟩ := x
    refine ⟨{w b},card_singleton _,?_,?_⟩
    · intro y hy
      rw [mem_singleton.mp hy]
      exact ⟨⟨sub mem,c,inter_subset_inter (Subset.refl _) sub hc,
        d,inter_subset_inter (Subset.refl _) sub hd,cd⟩,b,hb,rfl⟩
    intro y hy y' hy'
    rw [mem_singleton.mp hy,mem_singleton.mp hy']
    exact G.loop _
  have sub : ({0,5} : Finset ℕ) ⊆ G.turns 10 v := (ten_turns a z).symm.subset
  have count := Frame.GuestCut.count H z.2.1 hu guest outer sub
  have seen : ∀ k ∈ ({0,5} : Finset ℕ), ∃ r, (r = k ∨ r = OS.roll 10 k) ∧
      ∃ b < 10, u b = v r := by
    intro k hk
    rw [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨0,.inl rfl,core 0 (by decide)⟩
    exact ⟨6,.inr rfl,core 6 (by decide)⟩
  obtain ⟨ht,lower⟩ := count seen
  have upper := z.2.1.best u hu (ht (by decide))
  rw [z.2.2] at upper
  exact (by decide : ¬ ({0,5} : Finset ℕ).card + 1 ≤ 10-8) (lower.trans upper)

end Chroma.Ten.AuxArc
end

/- FarCriterion -/
section
namespace Chroma.Ten.FarArc
open Survey AuxArc

/-- A core path d, running from position x to position y of p, provides an
ear of length strictly below m. The last inequality allows a single edge
only if it would be a chord of the ten-cycle. -/
def bypass (P : Core) (m : ℕ) (p : List ℕ) (x y : ℕ) (d : List ℕ) : Bool :=
  decide (x < y ∧ y < p.length ∧ d.length ≤ m ∧
    (d.length = 2 → x+1 < y ∧ y+1 < x+10)) &&
  pathOK P (p.getD y 0) (p.getD x 0) d &&
  (List.range (d.length-1)).all (fun a => decide (0 < a → d.getD a 0 ∉ p))

structure Law (P : Core) (s i j t : ℕ) (tri : Bool) : Prop where
  ban : i < 10 → j < 10 → (arcGap 10 i j,t) ∉ banList.take s
  rule : ∀ p, pathOK P i j p = true →
    let q := t + (p.length-1)
    (q = 3 → 10 ≤ i ∧ 10 ≤ j) ∧
    (4 ≤ q → q < 10 → q % 2 ≠ 0) ∧
    (4 ≤ q → q ≤ 10 → tri = false ∧ touched P p = false) ∧
    (q = 10 → ∀ x y d, bypass P (minEar s) p x y d = false)

def Same (P : Core) (a b : Name) (r : ℕ) (tri : Bool) : Prop :=
  tri = false ∧
    (if a = b then a.kind ≠ .low ∧ (r % 2 = 1 ∨ r = 8) ∧
       (r = 1 → touched P [a.root] = false)
     else r % 2 = 1 ∨ 6 ≤ r)

end Chroma.Ten.FarArc
end

/- AuxAudit -/
section
namespace Chroma.Ten.AuxArc
open Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {T : Contact.Table}
  {n i j t : ℕ} {v : ℕ → V} {ps : List (List ℕ)} {tri : Bool}

/-- Necessary constraints on a path whose internal vertices avoid the core. -/
def allowed (P : Core) (n i j : ℕ) (ps : List (List ℕ)) (t : ℕ) (tri : Bool) : Bool :=
  decide (0 < t ∧ (t = 1 → edge P i j = false) ∧
    (n = 10 → t = 2 → j < 10 → j = i+1 → i = 0 ∨ i = 5) ∧
    ¬ (n = 10 ∧ i = 10 ∧ j = 11 ∧ t = 4 ∧ tri = true)) &&
  ps.all (respects P n t tri)

theorem allow (H : G.LongStage) (hf : G.NoEvenBelow 10) (a : Aux P n)
    (z : Align G P n v) (hc : ps.all (pathOK P i j) = true)
    (h : Visit G P v i j t tri) : allowed P n i j ps t tri = true := by
  rw [allowed,Bool.and_eq_true]
  refine ⟨decide_eq_true ?_,List.all_eq_true.mpr
    (fun _ hp => keeps hf z h (List.all_eq_true.mp hc _ hp))⟩
  obtain ⟨w,e,_⟩ := id h
  refine ⟨e.pos,?_,?_,?_⟩
  · intro ht
    exact Bool.eq_false_iff.mpr fun hx => e.fresh ht (edge_iff.mp hx)
  · rintro rfl rfl
    exact third a z h
  rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ten_tie H a z h

/-- Check both directions of one unordered pair, including all short
exterior paths and every bit required for the contact table. -/
def audit (P : Core) (n : ℕ) (T : Contact.Table) (i j : ℕ)
    (ps : List (List ℕ)) : Bool :=
  let x := (T.read i).root
  let y := (T.read j).root
  let d := P.depth x + P.depth y + 2
  let ok := allowed P n x y ps
  (edge P x y == edge P y x) && ps.all (pathOK P x y) &&
    ((List.range d).all fun t =>
      if ok t false then decide (P.rows.length = 12 ∧ x = 2 ∧ y = 4 ∧ t = 3) else true) &&
    ((List.range 9).all fun r =>
      [false,true].all fun b =>
        if ok (d+r) b then (T.row i r b).testBit j && (T.row j r b).testBit i else true)

def Supported (G : Frame V) (P : Core) (v : ℕ → V) (T : Contact.Table) (i j : ℕ) : Prop :=
  let x := (T.read i).root
  let y := (T.read j).root
  let d := P.depth x + P.depth y + 2
  (∀ t < d, Visit G P v x y t false → P = T5 ∧ P.issue G v) ∧
    (∀ r ≤ 8, ∀ b, Visit G P v x y (d+r) b → (T.row i r b).testBit j = true)

theorem both (H : G.LongStage) (hf : G.NoEvenBelow 10) (a : Aux P n)
    (z : Align G P n v) (hc : audit P n T i j ps = true) :
    Supported G P v T i j ∧ Supported G P v T j i := by
  let x := (T.read i).root
  let y := (T.read j).root
  let d := P.depth x + P.depth y + 2
  simp only [audit,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨flip,cert⟩,extra⟩,bits⟩ := hc
  have rev {t : ℕ} {b : Bool} (h : Visit G P v y x t b) : Visit G P v x y t b :=
    swap h (fun he => flip.symm.trans he)
  have early (t : ℕ) (ht : t < d) (h : Visit G P v x y t false) :
      P = T5 ∧ P.issue G v := by
    have ht' := List.all_eq_true.mp extra t (List.mem_range.mpr ht)
    rw [ite_eq_left (allow H hf a z cert h)] at ht'
    obtain ⟨sz,hx,hy,he⟩ := of_decide_eq_true ht'
    constructor
    · rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
      · contradiction
      · rfl
      contradiction
    change x = 2 at hx
    change y = 4 at hy
    rw [hx,hy,he] at h
    obtain ⟨w,e,_⟩ := h
    exact ⟨w,e⟩
  have rows (r : ℕ) (hr : r ≤ 8) (b : Bool) (h : Visit G P v x y (d+r) b) :
      (T.row i r b).testBit j = true ∧ (T.row j r b).testBit i = true := by
    have hb := List.all_eq_true.mp (List.all_eq_true.mp bits r
      (List.mem_range.mpr (show r < 9 by omega))) b (by cases b <;> decide)
    rw [ite_eq_left (allow H hf a z cert h)] at hb
    rwa [Bool.and_eq_true] at hb
  refine ⟨⟨early,fun r hr b h => (rows r hr b h).1⟩,?_⟩
  dsimp only [Supported]
  rw [Nat.add_comm (P.depth (T.read j).root) (P.depth (T.read i).root)]
  exact ⟨fun t ht h => early t ht (rev h),fun r hr b h => (rows r hr b (rev h)).2⟩

abbrev Book := List (List (List ℕ))

def review (P : Core) (n : ℕ) (T : Contact.Table) (book : Book) : Bool :=
  (List.range T.n).all fun j =>
    (List.range j).all fun i => audit P n T i j (book.getD (j*(j-1)/2+i) [])

theorem complete (H : G.LongStage) (hf : G.NoEvenBelow 10) (a : Aux P n)
    (z : Align G P n v) (d : Desk P T) {book : Book} (h : review P n T book = true) :
    Matched G P v ∧ RowsFit G P v T := by
  have inc {i j : ℕ} (hij : i < j) (hj : j < T.n) :
      Supported G P v T i j ∧ Supported G P v T j i :=
    both H hf a z (List.all_eq_true.mp (List.all_eq_true.mp h j
      (List.mem_range.mpr hj)) i (List.mem_range.mpr hij))
  have support {i j : ℕ} (hi : i < T.n) (hj : j < T.n)
      (hne : (T.read i).root ≠ (T.read j).root) : Supported G P v T i j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (inc lt hj).1
    · exact False.elim (hne rfl)
    exact (inc gt hi).2
  constructor
  · have find {k : ℕ} (hk : P.Port k) : ∃ i < T.n, (T.read i).root = k := by
      have hd := hk.2
      have tip : Tip (P.depth k) (P.depth k) := by unfold Tip; omega
      obtain ⟨i,hi,he⟩ := d.1 ⟨k,code (P.depth k)⟩ ⟨hk,_,tip,rfl⟩
      exact ⟨i,hi,congrArg Name.root he⟩
    by_cases issue : P = T5 ∧ P.issue G v
    · exact .inr issue
    left
    intro x y t w e
    obtain ⟨i,hi,hx⟩ := find e.left
    obtain ⟨j,hj,hy⟩ := find e.right
    have early := (support hi hj (by rw [hx,hy]; exact e.ne)).1
    rw [hx,hy] at early
    exact le_of_not_gt fun lt => issue (early t lt ⟨w,e,by simp⟩)
  intro i hi j hj r hr b _ x y ne hxy
  exact (support hi hj ne).2 r hr b hxy

end Chroma.Ten.AuxArc
end

/- TipRoute -/
section
namespace Chroma.Ten
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S B : Finset V}
  {f : ℕ × ℕ → V} {a : V → Name} {x u : V} {i j : Name} {r : ℕ} {tri : Bool}

namespace TipRoute

private theorem coord {k m : ℕ} : (k,m) ∈ P.cells ↔ k < P.rows.length ∧ m < P.width k := by
  simp [Core.cells]

private theorem pos (P : Core) (k : ℕ) : 0 < P.width k := by
  unfold Core.width
  split_ifs <;> decide

private theorem tip_bound {k m : ℕ} (h : Tip (P.depth k) m) : m < P.width k := by
  unfold Tip at h
  unfold Core.width
  split_ifs <;> omega

private theorem decode (k : ℕ) {d m : ℕ} (h : Tip d m) :
    number ⟨k,code m⟩ = m ∧ (Name.mk k (code m)).height = d + 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> exact ⟨rfl,rfl⟩

private theorem data (h : P.Known i) :
    Tip (P.depth i.root) (number i) ∧ i.height = P.depth i.root + 1 := by
  obtain ⟨k,c⟩ := i
  obtain ⟨_,m,ht,hc⟩ := h
  change c = code m at hc
  subst c
  exact ⟨(decode k ht).1.symm ▸ ht,(decode k ht).2⟩

/-- An edge to the complement leaves fewer than three neighbours in the cage.
The only possible locations are the root at depth zero or an outer leaf. -/
private theorem exit (z : Cage G P S f) (hc : G.Cubic) {k m : ℕ}
    (hk : k < P.rows.length) (hm : m < P.width k)
    (hu : u ∉ S) (hx : f (k,m) ∈ G.nb u) : Tip (P.depth k) m := by
  have short : ((P.inner k m).image f).card < 3 := by
    rw [← z.adj k hk m hm,← hc _ (G.sub hx)]
    exact card_lt_card ⟨inter_subset_left,fun e => hu (mem_inter.mp (e (G.symm hx))).2⟩
  by_cases h0 : m = 0
  · subst m
    let T := (typed P.rows k).image fun b => (b,0)
    have hs : T ⊆ P.cells := by
      intro p hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
      exact coord.mpr ⟨mem_range.mp (z.sound.wf _ hk hb),pos _ _⟩
    have ht : T.card = if P.depth k < 3 then 2 else 3 :=
      (card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)).trans (z.sound.sizes _ hk)
    rw [Core.inner,ite_eq_left rfl] at short
    by_cases hw : 1 < P.width k
    · have hs' := insert_subset (coord.mpr ⟨hk,hw⟩) hs
      rw [ite_eq_left hw,union_singleton,card_image_of_injOn (z.inj.mono (coe_subset.mpr hs')),
        card_insert_of_notMem (show (k,1) ∉ T by simp [T]),ht] at short
      split at short <;> omega
    rw [ite_eq_right hw,union_empty,card_image_of_injOn (z.inj.mono (coe_subset.mpr hs)),ht] at short
    refine .inl ⟨?_,rfl⟩
    unfold Core.width at hw
    split_ifs at hw short <;> omega
  by_cases h1 : m = 1
  · subst m
    by_cases hd : P.depth k = 2
    · have hw : P.width k = 4 := by simp [Core.width,hd]
      let A : Finset (ℕ × ℕ) := {(k,0),(k,2),(k,3)}
      have hs : A ⊆ P.cells := by simp [A,insert_subset_iff,coord,hk,hw]
      have he : P.inner k 1 = A := by simp [Core.inner,A,hd]
      rw [he,card_image_of_injOn (z.inj.mono (coe_subset.mpr hs)),show A.card = 3 by simp [A]] at short
      exact (lt_irrefl _ short).elim
    refine .inr (.inl ⟨?_,rfl⟩)
    unfold Core.width at hm
    split_ifs at hm <;> omega
  unfold Core.width at hm
  unfold Tip
  split_ifs at hm <;> omega

end TipRoute
open TipRoute

theorem Cage.labels (z : Cage G P S f) : ∃ a, Labeled P f a := by
  let label (p : ℕ × ℕ) : Name := ⟨p.1,code p.2⟩
  refine ⟨label ∘ Function.invFunOn f (↑P.cells : Set (ℕ × ℕ)),?_⟩
  intro k hk m h
  exact congrArg label (z.inj.leftInvOn_invFunOn (coord.mpr ⟨hk,tip_bound h⟩))

theorem Cage.portname (z : Cage G P S f) (hc : G.Cubic) (lab : Labeled P f a)
    (hb : B ⊆ G.verts \ S) (bu : u ∈ B) (hx : x ∈ G.nb u ∩ S) :
    P.Known (a x) ∧ f ((a x).root,number (a x)) = x := by
  obtain ⟨he,hs⟩ := mem_inter.mp hx
  rw [z.cover] at hs
  obtain ⟨⟨k,m⟩,hkm,rfl⟩ := mem_image.mp hs
  obtain ⟨hk,hm⟩ := coord.mp hkm
  have h := TipRoute.exit z hc hk hm (mem_sdiff.mp (hb bu)).2 he
  rw [lab _ hk _ h]
  refine ⟨⟨⟨hk,?_⟩,m,h,rfl⟩,?_⟩
  · change P.depth k < 3
    unfold Tip at h
    omega
  rw [(decode k h).1]

namespace TipRoute

/-- From a tip, the next vertex is the common stem (at depth two)
or the root (at depth one). Both tips of a fork have the same suffix. -/
private def off (P : Core) (i : Name) (k : ℕ) : ℕ :=
  if k = 0 then number i else P.depth i.root - k

private theorem point (h : P.Known i) (k : ℕ) :
    (i.root,off P i k) ∈ P.cells := by
  have tip := (data h).1
  have hm := tip_bound tip
  refine coord.mpr ⟨h.1.1,?_⟩
  unfold Tip at tip
  unfold off
  split <;> omega

private theorem step (h : P.Known i) {k : ℕ} (hk : k+1 < i.height) :
    (i.root,off P i (k+1)) ∈ P.inner i.root (off P i k) := by
  obtain ⟨tip,ht⟩ := data h
  have small : k = 0 ∨ k = 1 := by have := h.1.2; omega
  rcases small with rfl | rfl <;>
    rcases tip with ⟨hd,hm⟩|⟨hd,hm⟩|⟨hd,hm|hm⟩ <;>
    first | omega | simp [off,Core.inner,hd,hm]

private def route (P : Core) (f : ℕ × ℕ → V) (i : Name) (k : ℕ) : V :=
  f (i.root,off P i k)

private theorem spec (z : Cage G P S f) (h : P.Known i)
    (hx : f (i.root,number i) = x) :
    TriWord.WaySpec G P.rows.length (fun b => f (b,0)) S i false x (route P f i) := by
  obtain ⟨tip,ht⟩ := data h
  unfold Tip at tip
  refine ⟨show 0 < i.height by omega,h.1.1,?_,hx,?_,?_,?_,?_⟩
  · intro k _
    rw [z.cover]
    exact mem_image_of_mem f (point h k)
  · change f (i.root,off P i (i.height - 1)) = f (i.root,0)
    have e : off P i (i.height - 1) = 0 := by unfold off; split <;> omega
    rw [e]
  · intro k hk l hl e
    have he : off P i k = off P i l := congrArg Prod.snd (z.inj (point h k) (point h l) e)
    change k < i.height at hk
    change l < i.height at hl
    unfold off at he
    split_ifs at he <;> omega
  · intro k hk
    have hm := (coord.mp (point h k)).2
    exact (mem_inter.mp ((z.adj _ h.1.1 _ hm).symm ▸ mem_image_of_mem f (step h hk) :
      route P f i (k+1) ∈ G.nb (route P f i k) ∩ S)).1
  intro k hk b hb e
  have he : off P i k = 0 := congrArg Prod.snd (z.inj
    (point h k) (coord.mpr ⟨hb,pos _ _⟩) e)
  change k+1 < i.height at hk
  unfold off at he
  split at he <;> omega

private theorem apart (z : Cage G P S f) (hi : P.Known i) (hj : P.Known j)
    (he : i.root ≠ j.root) :
    ∀ k < i.height, ∀ l < j.height, route P f i k ≠ route P f j l := by
  intro k _ l _ e
  exact he (congrArg Prod.fst (z.inj (point hi k) (point hj l) e))

end TipRoute

/-- Join two different roots through a guided path in the complement.
Any designated triangle remains disjoint from the core. -/
theorem Cage.visit (z : Cage G P S f) (hc : G.Cubic) (lab : Labeled P f a)
    (hb : B ⊆ G.verts \ S) (p : G.PortsAt S B a i j r tri) (he : i.root ≠ j.root) :
    Visit G P (fun k => f (k,0)) i.root j.root (P.depth i.root + P.depth j.root + 2 + r) tri := by
  obtain ⟨u,hu,x,hx,v,hv,y,hy,_,ex,ey,path⟩ := p
  have left := z.portname hc lab hb hu hx
  have right := z.portname hc lab hb hv hy
  rw [ex] at left
  rw [ey] at right
  have base (k : ℕ) (hk : k < P.rows.length) : f (k,0) ∈ S := by
    rw [z.cover]
    exact mem_image_of_mem f (coord.mpr ⟨hk,pos _ _⟩)
  obtain ⟨w,ear,_,_,middle⟩ := (spec z left.1 left.2).ear (spec z right.1 right.2)
    he (apart z left.1 right.1 he) base hb (mem_inter.mp hx).1 (mem_inter.mp hy).1 path
  have len : P.depth i.root + P.depth j.root + 2 + r = i.height + j.height + r := by
    rw [(data left.1).2,(data right.1).2]
    omega
  rw [len]
  refine ⟨w,⟨left.1.1,right.1.1,he,ear.pos,ear.first,ear.last,ear.inj,ear.edge,ear.outside,?_⟩,?_⟩
  · omega
  have sub : B ⊆ G.verts \ (range P.rows.length).image (fun k => f (k,0)) := by
    intro t ht
    obtain ⟨tv,ts⟩ := mem_sdiff.mp (hb ht)
    refine mem_sdiff.mpr ⟨tv,?_⟩
    intro hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact ts (base k (mem_range.mp hk))
  intro ht
  obtain ⟨k,hk,hw,b,hb',c,hc',e⟩ := middle ht
  exact ⟨k,hk,sub hw,b,inter_subset_inter_left sub hb',c,inter_subset_inter_left sub hc',e⟩

end Chroma.Ten
end

/- CageDuo -/
section
namespace Chroma.Ten
open Finset Survey Survey.FixedCheck
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {S B A T : Finset V} {f : ℕ × ℕ → V} {a : V → Name}
  {u w u' w' : ℕ → V} {g g' : ℕ → ℕ → V}
  {c d i j t : ℕ} {x y x' y' : Name} {X Y Z : V}

namespace CageDuo

omit [DecidableEq V] in
theorem widen (p : G.TrailIn A X Y t) (h : A ⊆ T) : G.TrailIn T X Y t := by
  obtain ⟨l,hl,hr,hm,hi,he⟩ := p
  exact ⟨l,hl,hr,fun k hk => h (hm k hk),hi,he⟩

omit [DecidableEq V] in
theorem still (h : X ∈ T) : G.TrailIn T X X 0 :=
  ⟨fun _ => X,rfl,rfl,fun _ _ => h,by intros; omega,by intros; omega⟩

theorem one (hx : X ∈ T) (hy : Y ∈ T) (e : Y ∈ G.nb X) :
    G.TrailIn T X Y 1 := by
  have p : G.TrailIn {Y} Y Y 0 := still (mem_singleton_self _)
  exact widen (p.first_out (by simpa only [mem_singleton] using G.ne e) e)
    (insert_subset hx (singleton_subset_iff.mpr hy))

theorem two (hx : X ∈ T) (hy : Y ∈ T) (hz : Z ∈ T)
    (e : Y ∈ G.nb X) (e' : Z ∈ G.nb Y) (ne : X ≠ Z) : G.TrailIn T X Z 2 := by
  have p : G.TrailIn {Y,Z} Y Z 1 := one (mem_insert_self ..)
    (mem_insert_of_mem (mem_singleton_self _)) e'
  exact widen (p.first_out (by simp only [mem_insert,mem_singleton,G.ne e,ne,or_self,not_false_eq_true]) e)
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))

def patch (u w : ℕ → V) := (range 3).image u ∪ (range 2).image w

theorem patch_sub (C : (G.restrict B).Circuit 3 u) (p : (G.restrict B).Pane 2 u w) :
    patch u w ⊆ B := by
  intro r hr
  rcases mem_union.mp hr with h|h
  · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    exact (G.restrict_mem.mp (C.edge l (mem_range.mp hl))).1
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  exact (mem_inter.mp (p.w_mem (mem_range.mp hl))).2

private theorem tip (r : G.TrailIn T (u i) X t) (p : (G.restrict B).Pane 2 u w)
    (hi : i < 2) (fresh : w i ≠ u i → w i ∉ T) :
    G.TrailIn (insert (w i) T) (w i) X (t + Frame.Pane.extra u w i) := by
  unfold Frame.Pane.extra
  split
  next h =>
    rw [h,Nat.add_zero]
    exact widen r (subset_insert _ _)
  next h =>
    exact r.first_out (fresh h) (G.symm (G.restrict_sub B _ ((p.contact i hi).leaf h).1))

private theorem both_tips (C : (G.restrict B).Circuit 3 u) (p : (G.restrict B).Pane 2 u w)
    (hi : i < 2) (hj : j < 2) (ne : i ≠ j)
    (r : G.TrailIn ((range 3).image u) (u i) (u j) t) :
    G.TrailIn (patch u w) (w i) (w j) (t + Frame.Pane.extra u w i + Frame.Pane.extra u w j) := by
  have outside (k : ℕ) (hk : k < 2) (h : w k ≠ u k) : w k ∉ (range 3).image u := by
    intro hr
    obtain ⟨a,ha,e⟩ := mem_image.mp hr
    exact (p.contact k hk).off_circuit h C (mem_range.mp ha) e.symm
  have diff : w j ≠ w i := fun e => ne.symm (p.w_inj (mem_range.mpr hj) (mem_range.mpr hi) e)
  have left := tip r p hi (outside _ hi)
  have right := tip left.turn p hj (fun h r => outside _ hj h ((mem_insert.mp r).resolve_left diff))
  have mem (a : ℕ) (ha : a < 2) : w a ∈ patch u w :=
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ha))
  exact widen right.turn (insert_subset (mem j hj) (insert_subset (mem i hi) subset_union_left))

private theorem across (C : (G.restrict B).Circuit 3 u) (p : (G.restrict B).Pane 2 u w)
    (hi : i < 2) (hj : j < 2) (ne : i ≠ j) :
    let r := 1 + Frame.Pane.extra u w i + Frame.Pane.extra u w j
    G.TrailIn (patch u w) (w i) (w j) r ∧ G.TrailIn (patch u w) (w i) (w j) (r+1) := by
  have edge (k l : ℕ) (hk : k < 3) (hl : l < 3) (h : k ≠ l) : u l ∈ G.nb (u k) := by
    rcases show l = OS.roll 3 k ∨ k = OS.roll 3 l by unfold OS.roll; split_ifs <;> omega with e|e
    · rw [e]
      exact G.restrict_sub B _ (C.edge k hk)
    rw [e]
    exact G.symm (G.restrict_sub B _ (C.edge l hl))
  have mi := mem_image_of_mem u (mem_range.mpr (show i < 3 by omega))
  have mj := mem_image_of_mem u (mem_range.mpr (show j < 3 by omega))
  have mz := mem_image_of_mem u (mem_range.mpr (show 2 < 3 by decide))
  have e := edge i j (by omega) (by omega) ne
  have path := two mi mz mj (edge i 2 (by omega) (by decide) hi.ne)
    (edge 2 j (by decide) (by omega) hj.ne') (G.ne e)
  intro r
  refine ⟨both_tips C p hi hj ne (one mi mj e),?_⟩
  rw [show r+1 = 2 + Frame.Pane.extra u w i + Frame.Pane.extra u w j by unfold r; omega]
  exact both_tips C p hi hj ne path

/-- Recover the actual tips of the cage addressed by a pair of tickets. -/
theorem tips (z : Cage G P S f) (hc : G.Cubic) (tags : Labeled P f a)
    (hb : B ⊆ G.verts \ S) (p : G.Tickets S B 2 u w g)
    (h : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c) :
    (P.Known x ∧ f (x.root,number x) ∈ S ∧ a (f (x.root,number x)) = x) ∧
    (P.Known y ∧ f (y.root,number y) ∈ S ∧ a (f (y.root,number y)) = y) := by
  obtain ⟨i,hi,j,hj,l,hl,m,hm,rfl,rfl,_⟩ := h
  have tip {i l : ℕ} (hi : i < 2) (hl : l ≤ Frame.Pane.extra u w i) :
      let r := a (g i l)
      P.Known r ∧ f (r.root,number r) ∈ S ∧ a (f (r.root,number r)) = r := by
    have h := p.hit i hi l hl
    obtain ⟨kn,eq⟩ := z.portname hc tags hb (mem_inter.mp (p.pane.w_mem hi)).2 h
    exact ⟨kn,eq.symm ▸ (mem_inter.mp h).2,congrArg a eq⟩
  exact ⟨tip hi hl,tip hj hm⟩

/-- Costs include the two edges leaving the patch. Distinct contact positions
permit a detour through the omitted vertex of the triangle. -/
theorem passage (z : Cage G P S f) (hc : G.Cubic) (tags : Labeled P f a)
    (hb : B ⊆ G.verts \ S) (C : (G.restrict B).Circuit 3 u)
    (p : G.Tickets S B 2 u w g)
    (h : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c) :
    ∃ b e : V, f (x.root,number x) ∈ G.nb b ∧ f (y.root,number y) ∈ G.nb e ∧
      (c = 3 → G.HasTri b) ∧ ∃ t, c = t+2 ∧ G.TrailIn (patch u w) b e t ∧
        (0 < t → G.TrailIn (patch u w) b e (t+1)) := by
  obtain ⟨i,hi,j,hj,l,hl,m,hm,rfl,rfl,ec⟩ := h
  have hit {i l : ℕ} (hi : i < 2) (hl : l ≤ Frame.Pane.extra u w i) :
      let r := a (g i l)
      f (r.root,number r) ∈ G.nb (w i) := by
    have h := p.hit i hi l hl
    have eq := (z.portname hc tags hb (mem_inter.mp (p.pane.w_mem hi)).2 h).2
    dsimp only
    rw [eq]
    exact (mem_inter.mp h).1
  refine ⟨w i,w j,hit hi hl,hit hj hm,?_,?_⟩
  · intro h3
    have eq : w i = u i := by
      unfold Frame.Pane.extra at ec
      split_ifs at ec <;> first | assumption | omega
    have e01 : u 1 ∈ G.nb (u 0) := G.restrict_sub B _ (C.edge 0 (by decide))
    have e12 : u 2 ∈ G.nb (u 1) := G.restrict_sub B _ (C.edge 1 (by decide))
    have e20 : u 0 ∈ G.nb (u 2) := G.restrict_sub B _ (C.edge 2 (by decide))
    rw [eq]
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact ⟨_,e01,_,G.symm e20,e12⟩
    exact ⟨_,e12,_,G.symm e01,e20⟩
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl] at ec
    exact ⟨0,ec,still (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))),by omega⟩
  rw [ite_eq_right e] at ec
  obtain ⟨r,r'⟩ := across C p.pane hi hj e
  exact ⟨_,by omega,r,fun _ => r'⟩

end CageDuo
open CageDuo

/-- Close two patches using disjoint paths in the cage. If both interior paths
are stationary, the connectors must have even total length. -/
theorem Cage.no_pair_linked (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (tags : Labeled P f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (D : (G.restrict B).Circuit 3 u')
    (p : G.Tickets S B 2 u w g) (q : G.Tickets S B 2 u' w' g')
    (hd : Disjoint ((range 3).image u) ((range 3).image u'))
    (px : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c)
    (qx : PartDistance (Frame.Pane.extra u' w') (Frame.capture a g') x' y' d)
    (ha : A ⊆ S) (ht : T ⊆ S) (at' : Disjoint A T)
    (rx : G.TrailIn A (f (x.root,number x)) (f (x'.root,number x')) i)
    (ry : G.TrailIn T (f (y.root,number y)) (f (y'.root,number y')) j)
    (bound : c+d+i+j ≤ 8) (alt : 4 < c+d ∨ (i+j) % 2 = 0) : False := by
  obtain ⟨b,e,hX,hY,_,t,ct,r,r'⟩ := passage z H.cubic tags hb C p px
  obtain ⟨b',e',hX',hY',_,l,dl,s₁,s₂⟩ := passage z H.cubic tags hb D q qx
  have sep : Disjoint B S := disjoint_left.mpr fun _ m => (mem_sdiff.mp (hb m)).2
  have psub := patch_sub C p.pane
  have qsub := patch_sub D q.pane
  have pq := C.extended_disjoint D hd p.pane q.pane (by decide) (by decide)
  have odd {r₁ r₂ : ℕ} (h₁ : G.TrailIn (patch u w) b e r₁)
      (h₂ : G.TrailIn (patch u' w') b' e' r₂) (h : r₁+r₂ ≤ t+l+1) :
      (r₁+j+r₂+i+4) % 2 = 1 := by
    have cyc := h₁.four ry h₂.turn rx.turn hY (G.symm hY') hX' (G.symm hX)
      (sep.mono psub ht) pq (sep.mono psub ha) (sep.mono qsub ht).symm at'.symm
      (sep.mono qsub ha)
    have : (r₁+j+r₂+i+4) % 2 ≠ 0 := fun h' => hf _ (by omega) h' cyc
    omega
  have o := odd r s₁ (by omega)
  by_cases h : 0 < t
  · have := odd (r' h) s₁ (by omega)
    omega
  have := odd r (s₂ (by omega)) (by omega)
  omega

/-- Every cage label specifies a single tip, even at a fork. -/
theorem Cage.no_pair (z : Cage G P S f) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (tags : Labeled P f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (D : (G.restrict B).Circuit 3 u')
    (p : G.Tickets S B 2 u w g) (q : G.Tickets S B 2 u' w' g')
    (hd : Disjoint ((range 3).image u) ((range 3).image u'))
    (bad : ∃ x y c d, x.root ≠ y.root ∧
      PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c ∧
      PartDistance (Frame.Pane.extra u' w') (Frame.capture a g') x y d ∧
      c+d ≤ 8) : False := by
  obtain ⟨x,y,c,d,hne,px,qx,bound⟩ := bad
  obtain ⟨⟨_,hx,ex⟩,⟨_,hy,ey⟩⟩ := tips z H.cubic tags hb p px
  have ne : f (x.root,number x) ≠ f (y.root,number y) :=
    fun he => hne (congrArg Name.root (ex.symm.trans ((congrArg a he).trans ey)))
  exact z.no_pair_linked H hf tags hb C D p q hd px qx
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (disjoint_singleton.mpr ne) (still (mem_singleton_self _)) (still (mem_singleton_self _))
    bound (.inr rfl)

end Chroma.Ten
end

/- CageDuoGood -/
section
namespace Chroma.Ten.CageDuo
open Finset Survey

/-- A connector stays over one root or crosses one core edge. -/
def Close (P : Core) (x y : Name) : Prop :=
  x.root = y.root ∨ y.root ∈ typed P.rows x.root

def cost (P : Core) (x y : Name) : ℕ :=
  if x.root = y.root then (if x = y then 0 else 2)
  else P.depth x.root + P.depth y.root + 1

/-- The two leaves in the exceptional row give ears on disjoint root pairs. -/
def Mirror (P : Core) (x y x' y' : Name) (c d : ℕ) : Prop :=
  P = F9 ∧ c = 3 ∧ d = 3 ∧
    ((x = ⟨5,.mid⟩ ∧ y = ⟨11,.mid⟩ ∧ x' = ⟨6,.mid⟩ ∧ y' = ⟨12,.mid⟩) ∨
     (x' = ⟨5,.mid⟩ ∧ y' = ⟨11,.mid⟩ ∧ x = ⟨6,.mid⟩ ∧ y = ⟨12,.mid⟩))

def Good (P : Core) (x y x' y' : Name) (c d : ℕ) : Prop :=
  Close P x x' ∧ Close P y y' ∧
  x.root ≠ y.root ∧ x.root ≠ y'.root ∧ x'.root ≠ y.root ∧ x'.root ≠ y'.root ∧
    ((c+d+cost P x x'+cost P y y' ≤ 8 ∧ (4 < c+d ∨ (cost P x x'+cost P y y') % 2 = 0)) ∨
     (c+d+cost P x x'+cost P y y' ≤ 10 ∧ (c = 3 ∨ d = 3)) ∨
     Mirror P x y x' y' c d)

instance (P : Core) (x y x' y' : Name) (c d : ℕ) : Decidable (Good P x y x' y' c d) := by
  unfold Good Close Mirror
  infer_instance

variable {V : Type} [DecidableEq V]

def Escape (G : Frame V) (v : ℕ → V) : Prop :=
  ∃ S f, Cage G F9 S f ∧ (∀ i < F9.rows.length, f (i,0) = v i) ∧
    ∃ b ∉ S, ∃ e ∉ S, b ∈ G.nb (f (5,1)) ∧ e ∈ G.nb b ∧
      f (11,1) ∈ G.nb e ∧ G.HasTri b

end Chroma.Ten.CageDuo
end

/- CageDuoClose -/
section
namespace Chroma.Ten
open Finset Survey Survey.FixedCheck
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name}
  {u w u' w' : ℕ → V} {g g' : ℕ → ℕ → V}
  {c d i j : ℕ} {x y x' y' : Name}

namespace CageDuo

/-- All vertices above one root, including the root. -/
private def branch (P : Core) (f : ℕ × ℕ → V) (i : ℕ) :=
  (range (P.width i)).image fun k => f (i,k)

private theorem member (h : j < P.width i) : f (i,j) ∈ branch P f i :=
  mem_image_of_mem (fun k => f (i,k)) (mem_range.mpr h)

private theorem cell (h : i < P.rows.length) (k : j < P.width i) : (i,j) ∈ P.cells := by
  simp [Core.cells,h,k]

private theorem sub (z : Cage G P S f) (hi : i < P.rows.length) : branch P f i ⊆ S := by
  intro r hr
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  rw [z.cover]
  exact mem_image_of_mem _ (cell hi (mem_range.mp hk))

private theorem apart (z : Cage G P S f) (hi : i < P.rows.length) (hj : j < P.rows.length)
    (ne : i ≠ j) : Disjoint (branch P f i) (branch P f j) := by
  apply disjoint_left.mpr
  intro r hr hr'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
  obtain ⟨l,hl,e⟩ := mem_image.mp hr'
  exact ne (congrArg Prod.fst (z.inj (cell hi (mem_range.mp hk)) (cell hj (mem_range.mp hl)) e.symm))

private theorem decoded (h : P.Known x) :
    Tip (P.depth x.root) (number x) ∧ x.kind = code (number x) := by
  obtain ⟨_,j,tip,e⟩ := h
  have n : number x = j := by
    unfold number
    rw [e]
    rcases tip with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> rfl
  rw [n]
  exact ⟨tip,e⟩

private theorem pos (P : Core) (i : ℕ) : 0 < P.width i := by
  unfold Core.width
  split_ifs <;> decide

private theorem legal (h : P.Known x) : number x < P.width x.root := by
  have t := (decoded h).1
  unfold Tip at t
  unfold Core.width
  split_ifs <;> omega

private theorem edge (z : Cage G P S f) (hi : i < P.rows.length) (hj : j < P.width i)
    {p : ℕ × ℕ} (e : p ∈ P.inner i j) : f p ∈ G.nb (f (i,j)) := by
  have m : f p ∈ G.nb (f (i,j)) ∩ S := by
    rw [z.adj _ hi _ hj]
    exact mem_image_of_mem f e
  exact (mem_inter.mp m).1

private theorem first (z : Cage G P S f) (hi : i < P.rows.length) (hw : 1 < P.width i) :
    f (i,0) ∈ G.nb (f (i,1)) := edge z hi hw (by simp [Core.inner])

private theorem second (z : Cage G P S f) (hi : i < P.rows.length)
    (hj : j < P.width i) (large : 1 < j) :
    f (i,1) ∈ G.nb (f (i,j)) :=
  edge z hi hj (by simp [Core.inner,large.ne',show j ≠ 0 by omega])

private theorem down (z : Cage G P S f) (h : P.Known x) :
    G.TrailIn (branch P f x.root) (f (x.root,number x)) (f (x.root,0)) (P.depth x.root) := by
  have tip := (decoded h).1
  have hw := legal h
  have hi := h.1.1
  have m := member (f := f) (pos P x.root)
  rcases tip with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩
  · rw [d,e]
    exact still m
  · rw [d,e]
    rw [e] at hw
    exact one (member hw) m (first z hi hw)
  rw [d]
  have n : 1 < number x := by omega
  have hw' := n.trans hw
  refine two (member hw) (member hw') m (second z hi hw n) (first z hi hw') ?_
  intro eq
  have he : number x = 0 := congrArg Prod.snd (z.inj (cell hi hw) (cell hi (pos P _)) eq)
  omega

private theorem fork (z : Cage G P S f) (hx : P.Known x) (hy : P.Known y)
    (e : x.root = y.root) (ne : x ≠ y) :
    G.TrailIn (branch P f x.root) (f (x.root,number x)) (f (y.root,number y)) 2 := by
  obtain ⟨tx,cx⟩ := decoded hx
  obtain ⟨ty,cy⟩ := decoded hy
  have diff : number x ≠ number y := by
    intro h
    have kind := cx.trans ((congrArg code h).trans cy.symm)
    exact ne (congr (congrArg Name.mk e) kind)
  have hw := legal hx
  have hw' := legal hy
  rw [← e] at hw' ty ⊢
  unfold Tip at tx ty
  have nx : 1 < number x := by omega
  have ny : 1 < number y := by omega
  have hi := hx.1.1
  refine two (member hw) (member (nx.trans hw)) (member hw') (second z hi hw nx)
    (G.symm (second z hi hw' ny)) ?_
  intro eq
  exact diff (congrArg Prod.snd (z.inj (cell hi hw) (cell hi hw') eq))

private theorem connector (z : Cage G P S f) (hx : P.Known x) (hy : P.Known y)
    (h : Close P x y) :
    G.TrailIn (branch P f x.root ∪ branch P f y.root)
      (f (x.root,number x)) (f (y.root,number y)) (cost P x y) := by
  unfold cost
  by_cases e : x.root = y.root
  · rw [ite_eq_left e]
    by_cases ne : x = y
    · rw [ite_eq_left ne,← ne]
      exact still (mem_union_left _ (member (legal hx)))
    rw [ite_eq_right ne]
    exact widen (fork z hx hy e ne) subset_union_left
  rw [ite_eq_right e]
  have adj : f (y.root,0) ∈ G.nb (f (x.root,0)) := by
    apply edge z hx.1.1 (pos P _)
    rw [Core.inner,ite_eq_left rfl]
    exact mem_union_left _ (mem_image_of_mem (fun k => (k,0)) (h.resolve_left e))
  exact (down z hx).link (down z hy).turn adj (apart z hx.1.1 hy.1.1 e)

/-- The two connectors use disjoint collections of whole branches. -/
theorem routes (z : Cage G P S f) (hx : P.Known x) (hy : P.Known y)
    (hx' : P.Known x') (hy' : P.Known y')
    (xx : Close P x x') (yy : Close P y y') (h₁ : x.root ≠ y.root)
    (h₂ : x.root ≠ y'.root) (h₃ : x'.root ≠ y.root) (h₄ : x'.root ≠ y'.root) :
    ∃ A ⊆ S, ∃ T ⊆ S, Disjoint A T ∧
      G.TrailIn A (f (x.root,number x)) (f (x'.root,number x')) (cost P x x') ∧
      G.TrailIn T (f (y.root,number y)) (f (y'.root,number y')) (cost P y y') := by
  refine ⟨_,union_subset (sub z hx.1.1) (sub z hx'.1.1),
    _,union_subset (sub z hy.1.1) (sub z hy'.1.1),?_,connector z hx hx' xx,connector z hy hy' yy⟩
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨apart z hx.1.1 hy.1.1 h₁,apart z hx.1.1 hy'.1.1 h₂⟩,
    apart z hx'.1.1 hy.1.1 h₃,apart z hx'.1.1 hy'.1.1 h₄⟩

end CageDuo
open CageDuo

theorem Cage.no_pair_close (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (tags : Labeled P f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (D : (G.restrict B).Circuit 3 u')
    (p : G.Tickets S B 2 u w g) (q : G.Tickets S B 2 u' w' g')
    (hd : Disjoint ((range 3).image u) ((range 3).image u'))
    (px : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c)
    (qx : PartDistance (Frame.Pane.extra u' w') (Frame.capture a g') x' y' d)
    (xx : Close P x x') (yy : Close P y y') (h₁ : x.root ≠ y.root)
    (h₂ : x.root ≠ y'.root) (h₃ : x'.root ≠ y.root) (h₄ : x'.root ≠ y'.root)
    (bound : c+d+Chroma.Ten.CageDuo.cost P x x'+Chroma.Ten.CageDuo.cost P y y' ≤ 8)
    (alt : 4 < c+d ∨ (Chroma.Ten.CageDuo.cost P x x'+Chroma.Ten.CageDuo.cost P y y') % 2 = 0) : False := by
  obtain ⟨⟨hx,_⟩,⟨hy,_⟩⟩ := tips z H.cubic tags hb p px
  obtain ⟨⟨hx',_⟩,⟨hy',_⟩⟩ := tips z H.cubic tags hb q qx
  obtain ⟨A,ha,T,ht,sep,rx,ry⟩ := routes z hx hy hx' hy' xx yy h₁ h₂ h₃ h₄
  exact z.no_pair_linked H hf tags hb C D p q hd px qx ha ht sep rx ry bound alt

end Chroma.Ten
end

/- CageSame -/
section
namespace Chroma.Ten
open Finset Survey Frame.RootLoop
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S B : Finset V}
  {f : ℕ × ℕ → V} {b : V → Name} {n k r : ℕ} {v : ℕ → V}
  {i j : Name} {tri : Bool} {x u w : V}

namespace CageSame

private theorem positive (P : Core) (k : ℕ) : 0 < P.width k := by
  unfold Core.width
  split_ifs <;> decide

private theorem at_root (h : k < P.rows.length) : (k,0) ∈ P.cells := by
  simp [Core.cells,h,positive]

private theorem in_root (z : Cage G P S f) (h : k < P.rows.length) : f (k,0) ∈ S := by
  rw [z.cover]
  exact mem_image_of_mem _ (at_root h)

private theorem tip (a : P.Known i) : Tip (P.depth i.root) (number i) := by
  obtain ⟨_,m,h,e⟩ := a
  have t : number i = m := by
    rw [number,e]
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> rfl
  exact t.symm ▸ h

end CageSame
open CageSame

theorem Cage.root_copy (z : Cage G P S f) : G.Copy P.rows (fun k => f (k,0)) := by
  constructor
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact z.sub (in_root z (mem_range.mp hk))
  · intro a ha b hb e
    exact congrArg Prod.fst (z.inj (at_root (mem_range.mp ha)) (at_root (mem_range.mp hb)) e)
  intro k hk x hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
  apply inter_subset_left (s₂ := S)
  rw [z.adj k hk 0 (positive _ _),Core.inner,ite_eq_left rfl]
  exact mem_image_of_mem f (mem_union_left _ (mem_image_of_mem _ hl))

namespace CageSame

/-- A root has at least two neighbours in the base of the cage. -/
private theorem one_exit (z : Cage G P S f) (a : P.Port k) :
    (G.nb (f (k,0)) \ S).card ≤ 1 := by
  let t := fun i => f (i,0)
  have h : (typed P.rows k).image t ⊆ G.nb (f (k,0)) ∩ S := by
    intro y hy
    refine mem_inter.mpr ⟨z.root_copy.nb _ a.1 hy,?_⟩
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    exact in_root z (mem_range.mp (z.sound.wf _ a.1 hl))
  have c := card_le_card h
  rw [card_image_of_injOn (z.root_copy.inj.mono (coe_subset.mpr (z.sound.wf _ a.1))),
    z.sound.sizes _ a.1,ite_eq_left a.2] at c
  have := card_sdiff_add_card_inter (G.nb (f (k,0))) S
  have := G.bound (f (k,0))
  omega

/-- The two ends of a one-edge return make a triangle with the port.
No guest triangle can meet that edge or the adjacent cage vertex. -/
private theorem one_edge (H : G.LongStage) (p : G.Guided B u w 1 tri)
    (xn : x ∉ B) (ux : u ∈ G.nb x) (wx : w ∈ G.nb x) :
    tri = false ∧ ∀ c ∉ B, c ∈ G.nb x → ¬ G.HasTri c := by
  obtain ⟨q,l,m,sub,_,e,hit⟩ := p
  have uw : w ∈ G.nb u := by rw [← l,← m]; exact e 0 (by decide)
  have tx : G.HasTri x := ⟨u,ux,w,wx,uw⟩
  constructor
  · by_contra! no
    obtain ⟨s,hs,ts⟩ := hit (Bool.eq_true_of_not_eq_false no)
    have away := Frame.GuestCut.away H ts tx xn
    interval_cases s
    · rw [l] at away
      exact away (G.symm ux)
    rw [m] at away
    exact away (G.symm wx)
  intro c hc he ht
  have tx' : G.InTriangle (insert x B) x :=
    ⟨mem_insert_self _ _,u,mem_inter.mpr ⟨ux,mem_insert_of_mem (l ▸ sub 0 (by decide))⟩,
      w,mem_inter.mpr ⟨wx,mem_insert_of_mem (m ▸ sub 1 le_rfl)⟩,uw⟩
  have cn : c ∉ insert x B := fun hm => (mem_insert.mp hm).elim (G.ne he).symm hc
  exact Frame.GuestCut.away H tx' ht cn he

private theorem one_tip (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (free : ∀ k, 4 ≤ k → k ≤ 8 → ∀ q, G.Circuit k q → ¬ G.Touches k q)
    (hb : B ⊆ G.verts \ S) (hu : u ∈ B) (hw : w ∈ B)
    (hx : x ∈ G.nb u ∩ S) (hy : x ∈ G.nb w ∩ S) (ne : u ≠ w)
    (a : P.Known i) (ex : f (i.root,number i) = x)
    (path : G.Guided B u w r tri) (hr : r ≤ 8) (ht : tri = true → r ≤ 4) :
    tri = false ∧ i.kind ≠ .low ∧ (r % 2 = 1 ∨ r = 8) ∧
      (r = 1 → P.depth i.root ≠ 2 → ¬ G.HasTri (f (i.root,0))) := by
  have away {c : V} (h : c ∈ S) : c ∉ B := fun t => (mem_sdiff.mp (hb t)).2 h
  have xn := away (mem_inter.mp hx).2
  have ux := G.symm (mem_inter.mp hx).1
  have wx := G.symm (mem_inter.mp hy).1
  have low : i.kind ≠ .low := by
    intro h
    have c : 1 < (G.nb x \ S).card := one_lt_card_iff.mpr
      ⟨u,w,mem_sdiff.mpr ⟨ux,(mem_sdiff.mp (hb hu)).2⟩,
        mem_sdiff.mpr ⟨wx,(mem_sdiff.mp (hb hw)).2⟩,ne⟩
    rw [← ex,number,ite_eq_left h] at c
    exact (one_exit z a.1).not_gt c
  obtain ⟨q,hq,hit⟩ := via_one (of_guided path) xn ux wx ne
  have first (h : r = 1) := one_edge H (h ▸ path : G.Guided B u w 1 tri) xn ux wx
  refine ⟨?_,low,?_,?_⟩
  · by_cases h : r = 1
    · exact (first h).1
    by_contra! no
    have tt := Bool.eq_true_of_not_eq_false no
    have := ht tt
    have := hq.size
    exact free _ (by omega) (by omega) _ hq (hit (.inl tt))
  · by_cases h : r = 8
    · exact .inr h
    have : (r+2) % 2 ≠ 0 := fun e => hf _ (by omega) e ⟨_,hq⟩
    omega
  intro h hd
  apply (first h).2 _ (away (in_root z a.1.1))
  have t := tip a
  have pos : number i ≠ 0 := by rw [number,ite_eq_right low]; split_ifs <;> omega
  unfold Tip at t
  have eq : number i = 1 := by omega
  have hw' : 1 < P.width i.root := by simp [Core.width,show P.depth i.root = 1 by omega]
  rw [← ex,eq]
  apply inter_subset_left (s₂ := S)
  rw [z.adj _ a.1.1 _ hw']
  exact mem_image_of_mem f (by simp [Core.inner])

private theorem fork_tip (z : Cage G P S f) (a : P.Known i) (h : P.depth i.root = 2) :
    f (i.root,1) ∈ G.nb (f (i.root,number i)) ∩ S := by
  have t := tip a
  unfold Tip at t
  have hw : P.width i.root = 4 := by simp [Core.width,h]
  rw [z.adj _ a.1.1 _ (by omega)]
  exact mem_image_of_mem f (by simp [Core.inner,show number i ≠ 0 by omega,show number i ≠ 1 by omega])

end CageSame

/-- Return to the same leaf gives a circuit of length r+2. Distinct leaves
at the same root must be at a fork and give a circuit of length r+4. -/
theorem Cage.same_bounds (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (free : ∀ k, 4 ≤ k → k ≤ 8 → ∀ q, G.Circuit k q → ¬ G.Touches k q)
    (lab : Labeled P f b) (hb : B ⊆ G.verts \ S) (p : G.PortsAt S B b i j r tri)
    (he : i.root = j.root) (hr : r ≤ 8) (ht : tri = true → r ≤ 4) :
    P.Port i.root ∧ tri = false ∧
      ((i = j ∧ i.kind ≠ .low ∧ (r % 2 = 1 ∨ r = 8) ∧
        (r = 1 → P.depth i.root ≠ 2 → ¬ G.HasTri (f (i.root,0)))) ∨
       (i ≠ j ∧ P.depth i.root = 2 ∧ (r % 2 = 1 ∨ 6 ≤ r))) := by
  obtain ⟨u,hu,x,hx,w,hw,y,hy,ne,rfl,rfl,path⟩ := p
  obtain ⟨a,ex⟩ := z.portname H.cubic lab hb hu hx
  obtain ⟨d,ey⟩ := z.portname H.cubic lab hb hw hy
  refine ⟨a.1,?_⟩
  by_cases e : x = y
  · subst y
    obtain ⟨off,one⟩ := one_tip z H hf free hb hu hw hx hy
      (ne.resolve_right (not_not.mpr rfl)) a ex path hr ht
    exact ⟨off,.inl ⟨rfl,one⟩⟩
  have diff : number (b x) ≠ number (b y) := by
    intro h
    rw [he,h,ey] at ex
    exact e ex.symm
  have dx := tip a
  have dy := tip d
  rw [← he] at dy
  unfold Tip at dx dy
  have fork : P.depth (b x).root = 2 := by omega
  have cx := fork_tip z a fork
  have cy := fork_tip z d (he ▸ fork)
  rw [ex] at cx
  rw [ey,← he] at cy
  obtain ⟨q,hq,hit⟩ := via_two (of_guided path) hb hx hy e
    (mem_inter.mp cx).2 (mem_inter.mp cx).1 (mem_inter.mp cy).1
  refine ⟨?_,.inr ⟨fun h => diff (congrArg number h),fork,?_⟩⟩
  · by_contra! no
    have tt := Bool.eq_true_of_not_eq_false no
    have := ht tt
    exact free _ (by omega) (by omega) _ hq (hit (.inl tt))
  by_cases h : 6 ≤ r
  · exact .inr h
  have : (r+4) % 2 ≠ 0 := fun e => hf _ (by omega) e ⟨_,hq⟩
  omega

namespace CageSame

private theorem unforked (a : Aux P n) (h : k < P.rows.length) : P.depth k ≠ 2 := by
  have t : ∀ l ∈ List.range P.rows.length, P.depth l ≠ 2 := by
    rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  exact t _ (List.mem_range.mpr h)

private theorem root_eleven (a : Aux P n) (al : Align G P n v) (h : P ≠ E9) :
    G.HasTri (v 11) := by
  have facts : 11 < P.rows.length ∧ 5 ∈ typed P.rows 11 ∧ 6 ∈ typed P.rows 11 ∧
      6 ∈ typed P.rows 5 := by
    rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · contradiction
    · decide +kernel
    decide +kernel
  obtain ⟨hl,h5,h6,h56⟩ := facts
  exact ⟨_,al.1.nb _ hl (mem_image_of_mem v h5),_,al.1.nb _ hl (mem_image_of_mem v h6),
    al.1.nb _ (by omega) (mem_image_of_mem v h56)⟩

end CageSame

theorem Cage.aux_same (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (a : Aux P n) (al : Align G P n v) (base : ∀ i < P.rows.length, f (i,0) = v i)
    (lab : Labeled P f b) (hb : B ⊆ G.verts \ S) (p : G.PortsAt S B b i j r tri)
    (he : i.root = j.root) (hr : r ≤ 8) (ht : tri = true → r ≤ 4) : Neat P i j r tri := by
  have hn : 9 ≤ n := by unfold Aux at a; omega
  obtain ⟨port,off,h⟩ := z.same_bounds H hf (fun k hl hu => al.2.1.least k hl (by omega))
    lab hb p he hr ht
  have nd := unforked a port.1
  obtain ⟨e,low,odd,no⟩ := h.resolve_right (fun bad => nd bad.2.1)
  refine ⟨e,low,off,odd,?_⟩
  rintro ⟨root,one,hp⟩
  apply no one nd
  rw [base _ port.1,root]
  exact root_eleven a al hp

end Chroma.Ten
end

/- CageDuoFar -/
section
namespace Chroma.Ten
open Finset Survey Survey.FixedCheck
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {S B A : Finset V} {f : ℕ × ℕ → V} {a : V → Name}
  {u w u' w' v : ℕ → V} {g g' : ℕ → ℕ → V}
  {c d t : ℕ} {x y x' y' : Name} {X Y : V}

namespace CageDuo

omit [DecidableEq V] in
/-- Closing a path at a triangle vertex remembers where the circuit hits. -/
theorem touched (nt : NoTouch G) (p : G.TrailIn A X Y t)
    (edge : X ∈ G.nb Y) (hit : G.HasTri X) (lo : 4 ≤ t+1) (hi : t+1 ≤ 10) : False := by
  obtain ⟨w,l,r,_,inj,step⟩ := p
  have cyc : G.Circuit (t+1) w := by
    refine ⟨by omega,fun i hi j hj => inj _ (Nat.le_of_lt_succ (mem_range.mp hi))
      _ (Nat.le_of_lt_succ (mem_range.mp hj)),?_⟩
    intro i hi
    rw [OS.roll]
    split
    · exact step i (by omega)
    rw [show i = t by omega,r,l]
    exact edge
  exact nt _ lo hi _ cyc ⟨0,by omega,l.symm ▸ hit⟩

private theorem escapes (z : Cage G F9 S f) (hc : G.Cubic)
    (tags : Labeled F9 f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (p : G.Tickets S B 2 u w g)
    (px : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) ⟨5,.mid⟩ ⟨11,.mid⟩ 3)
    (hv : ∀ i < F9.rows.length, f (i,0) = v i) : Escape G v := by
  obtain ⟨b,e,hX,hY,hit,t,ct,⟨r,r0,rt,rm,_,re⟩,_⟩ := passage z hc tags hb C p px
  obtain rfl : t = 1 := by omega
  have step := re 0 (by decide)
  rw [r0,rt] at step
  have out {i} (hi : i ≤ 1) : r i ∉ S := (mem_sdiff.mp (hb (patch_sub C p.pane (rm i hi)))).2
  exact ⟨S,f,z,hv,b,r0 ▸ out (show 0 ≤ 1 by decide),e,rt ▸ out le_rfl,
    G.symm hX,step,hY,hit rfl⟩

end CageDuo
open CageDuo

/-- In the far case the direct edge of a triangle gives a marked circuit.
It suffices that either leaf uses its two unextended contact positions. -/
theorem Cage.no_pair_touch (z : Cage G P S f) (hc : G.Cubic) (nt : NoTouch G)
    (tags : Labeled P f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (D : (G.restrict B).Circuit 3 u')
    (p : G.Tickets S B 2 u w g) (q : G.Tickets S B 2 u' w' g')
    (hd : Disjoint ((range 3).image u) ((range 3).image u'))
    (px : PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c)
    (qx : PartDistance (Frame.Pane.extra u' w') (Frame.capture a g') x' y' d)
    (xx : Close P x x') (yy : Close P y y') (h₁ : x.root ≠ y.root)
    (h₂ : x.root ≠ y'.root) (h₃ : x'.root ≠ y.root) (h₄ : x'.root ≠ y'.root)
    (bound : c+d+Chroma.Ten.CageDuo.cost P x x'+Chroma.Ten.CageDuo.cost P y y' ≤ 10) (hit : c = 3 ∨ d = 3) : False := by
  obtain ⟨⟨hx,_⟩,⟨hy,_⟩⟩ := tips z hc tags hb p px
  obtain ⟨⟨hx',_⟩,⟨hy',_⟩⟩ := tips z hc tags hb q qx
  obtain ⟨A,ha,T,ht,at',rx,ry⟩ := routes z hx hy hx' hy' xx yy h₁ h₂ h₃ h₄
  obtain ⟨b,e,hX,hY,hb₁,t,ct,r,_⟩ := passage z hc tags hb C p px
  obtain ⟨b',e',hX',hY',hb₂,l,dl,s,_⟩ := passage z hc tags hb D q qx
  have sep : Disjoint B S := disjoint_left.mpr fun _ m => (mem_sdiff.mp (hb m)).2
  have psub := patch_sub C p.pane
  have qsub := patch_sub D q.pane
  have pq := C.extended_disjoint D hd p.pane q.pane (by decide) (by decide)
  rcases hit with h|h
  · have left := r.link ry hY (sep.mono psub ht)
    have right := s.turn.link rx.turn hX' (sep.mono qsub ha)
    have path := left.link right (G.symm hY') (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨pq,sep.mono psub ha⟩,
       disjoint_union_right.mpr ⟨(sep.mono qsub ht).symm,at'.symm⟩⟩)
    exact touched nt path (G.symm hX) (hb₁ h) (by omega) (by omega)
  have left := s.link ry.turn hY' (sep.mono qsub ht)
  have right := r.turn.link rx hX (sep.mono psub ha)
  have path := left.link right (G.symm hY) (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨pq.symm,sep.mono qsub ha⟩,
     disjoint_union_right.mpr ⟨(sep.mono psub ht).symm,at'.symm⟩⟩)
  exact touched nt path (G.symm hX') (hb₂ h) (by omega) (by omega)

/-- The only surviving pair gives a five-edge path between roots 5 and 11. -/
theorem Cage.far_pair (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (nt : NoTouch G) (tags : Labeled P f a) (hb : B ⊆ G.verts \ S)
    (C : (G.restrict B).Circuit 3 u) (D : (G.restrict B).Circuit 3 u')
    (p : G.Tickets S B 2 u w g) (q : G.Tickets S B 2 u' w' g')
    (hd : Disjoint ((range 3).image u) ((range 3).image u'))
    (bad : ∃ x y x' y' c d,
      PartDistance (Frame.Pane.extra u w) (Frame.capture a g) x y c ∧
      PartDistance (Frame.Pane.extra u' w') (Frame.capture a g') x' y' d ∧
      Good P x y x' y' c d)
    (hv : ∀ i < P.rows.length, f (i,0) = v i) : P = F9 ∧ Escape G v := by
  obtain ⟨x,y,x',y',c,d,px,qx,xx,yy,h₁,h₂,h₃,h₄,cond⟩ := bad
  rcases cond with ⟨bound,alt⟩|⟨bound,hit⟩|⟨rfl,rfl,rfl,m⟩
  · exact (z.no_pair_close H hf tags hb C D p q hd px qx xx yy h₁ h₂ h₃ h₄ bound alt).elim
  · exact (z.no_pair_touch H.cubic nt tags hb C D p q hd px qx xx yy h₁ h₂ h₃ h₄ bound hit).elim
  refine ⟨rfl,?_⟩
  rcases m with ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩
  · exact escapes z H.cubic tags hb C p px hv
  exact escapes z H.cubic tags hb D q qx hv

end Chroma.Ten
end

/- FarEdges -/
section
namespace Chroma.Ten
open Survey Survey.Contact Survey.FixedCheck

namespace BookPairs

abbrev Trip := ℕ × ℕ × ℕ

/-- From a fixed first column, take either an across-column path or
a path through the two marks of that first column. -/
def trips (p q : Mark) : List Trip :=
  let c := 3+p.w+q.w
  [(p.a,q.a,c),(p.b,q.a,c),(p.a,q.b,c),(p.a,p.b,2),(p.b,p.a,2)]

def options (p : Mark × Mark) := trips p.1 p.2 ++ trips p.2 p.1

def possible (P : Core) (p q : Mark × Mark) : Bool :=
  let T := (book P).T
  (options p).any fun x => (options q).any fun y =>
    decide (CageDuo.Good P (T.read x.1) (T.read x.2.1) (T.read y.1) (T.read y.2.1)
      x.2.2 y.2.2)

def paired (P : Core) : Bool :=
  let L := edges (book P).T
  L.all fun p => L.all fun q => possible P p q

theorem all_paired : (stageList.all fun x => paired x.1) = true := by decide +kernel

variable {T : Contact.Table} {e : ℕ → ℕ} {f : Columns} {x : Trip}

private theorem from_trips {i j : ℕ} {p q : Mark} (hi : i < 2) (hj : j < 2)
    (hne : i ≠ j) (hp : Shows T p e f i) (hq : Shows T q e f j) (hx : x ∈ trips p q) :
    PartDistance e f (T.read x.1) (T.read x.2.1) x.2.2 := by
  have eq : 3+p.w+q.w = (if i = j then 2 else 3+e i+e j) := by
    rw [ite_eq_right hne,hp.1,hq.1]
  simp only [trips,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨i,hi,j,hj,0,Nat.zero_le _,0,Nat.zero_le _,hp.2.1.symm,hq.2.1.symm,eq⟩
  · exact ⟨i,hi,j,hj,e i,le_rfl,0,Nat.zero_le _,hp.2.2.symm,hq.2.1.symm,eq⟩
  · exact ⟨i,hi,j,hj,0,Nat.zero_le _,e j,le_rfl,hp.2.1.symm,hq.2.2.symm,eq⟩
  · exact ⟨i,hi,i,hi,0,Nat.zero_le _,e i,le_rfl,hp.2.1.symm,hp.2.2.symm,(ite_eq_left rfl).symm⟩
  · exact ⟨i,hi,i,hi,e i,le_rfl,0,Nat.zero_le _,hp.2.2.symm,hp.2.1.symm,(ite_eq_left rfl).symm⟩

theorem from_options {p : Mark × Mark} (hp : Shows T p.1 e f 0) (hq : Shows T p.2 e f 1)
    (hx : x ∈ options p) : PartDistance e f (T.read x.1) (T.read x.2.1) x.2.2 := by
  rcases List.mem_append.mp hx with h|h
  · exact from_trips (by decide) (by decide) (by decide) hp hq h
  · exact from_trips (by decide) (by decide) (by decide) hq hp h

end BookPairs
open BookPairs

/-- For two triangle leaves, localize a pair of paths with compatible
connectors, or the reflected configuration of the ninth case. -/
theorem book_edges {P : Core} {s : ℕ} {K : Name → Prop} {A : Accept}
    {e d : ℕ → ℕ} {f g : Columns} (h : (P,s) ∈ stageList)
    (hc : Seven.Covers (book P).T K A) (hp : Scan K A 2 3 e f) (hq : Scan K A 2 3 d g) :
    ∃ x y x' y' c c', PartDistance e f x y c ∧ PartDistance d g x' y' c' ∧
      CageDuo.Good P x y x' y' c c' := by
  obtain ⟨p,ip,p0,p1⟩ := Seven.mem_edges hc hp
  obtain ⟨q,iq,q0,q1⟩ := Seven.mem_edges hc hq
  have hl : paired P = true := List.all_eq_true.mp all_paired (P,s) h
  have hx := List.all_eq_true.mp (List.all_eq_true.mp hl p ip) q iq
  simp only [possible,List.any_eq_true,decide_eq_true_eq] at hx
  obtain ⟨x,hx,y,hy,good⟩ := hx
  exact ⟨_,_,_,_,_,_,from_options p0 p1 hx,from_options q0 q1 hy,good⟩

end Chroma.Ten
end
