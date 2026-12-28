import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part61
import Conjectures.ArxivProblems.FourHomogeneous.Part64
import Conjectures.ArxivProblems.FourHomogeneous.Part65
import Conjectures.ArxivProblems.FourHomogeneous.Part68
import Conjectures.ArxivProblems.FourHomogeneous.Part69

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- DivideAuto -/
section
namespace Chroma.Divide.Draw
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {k s : ℕ}
    {f : ℕ → V} {A : Finset V} {I : List ℕ}

namespace Symmetry

private theorem pull_range (I : List ℕ) : pull I (List.range I.length) = I := by
  apply List.ext_getElem (by simp [pull])
  intro i _ hi
  simp only [pull, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]

private theorem pull_perm {q : List ℕ} (h : q.Perm (List.range I.length)) :
    (pull I q).Perm I := by
  have e : (pull I q).Perm (pull I (List.range I.length)) := h.map _
  rwa [pull_range] at e

private theorem pull_get {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    (pull I q).getD i 0 = I.getD (label q i) 0 := by
  unfold pull label
  rw [List.getD_eq_getElem _ _ (show i < (q.map fun j => I.getD j 0).length by simpa),
      List.getElem_map, List.getD_eq_getElem _ _ hi]

private theorem bound {p : List ℕ} {i n : ℕ} (h : p.Perm (List.range n)) (hi : i < n) :
    label p i < n := by
  have len : p.length = n := h.length_eq.trans List.length_range
  unfold label
  rw [List.getD_eq_getElem _ _ (len.symm ▸ hi)]
  exact List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))

private theorem perm_image {p L M : List ℕ} (h : (L.map (label p)).Perm M) :
    L.toFinset.image (label p) = M.toFinset := by
  ext x
  simp only [mem_image, List.mem_toFinset, ← h.mem_iff, List.mem_map]

private theorem relabel {p : List ℕ} {S : Table} (m : G.Models S f)
    (hp : p.Perm (List.range S.length))
    (he : ∀ i < S.length, ((S.getD i []).map (label p)).Perm (S.getD (label p i) [])) :
    G.Models S (f ∘ label p) := by
  have len : p.length = S.length := hp.length_eq.trans List.length_range
  constructor
  · have eq : ((List.range S.length).map (label p)).Perm (List.range S.length) := by
      have a := pull_range p
      rw [len] at a
      exact (List.Perm.of_eq a).trans hp
    have en := perm_image eq
    rw [List.toFinset_range] at en
    rw [m.verts, ← image_image, en]
  · apply m.inj.comp
    · intro i hi j hj h
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have nd := hp.nodup_iff.mpr List.nodup_range
      unfold label at h
      rw [List.getD_eq_getElem _ _ (len.symm ▸ hi'),
          List.getD_eq_getElem _ _ (len.symm ▸ hj')] at h
      exact nd.getElem_inj_iff.mp h
    · intro i hi
      exact mem_range.mpr (bound hp (mem_range.mp hi))
  · intro i hi
    have eq : (typed S i).image (label p) = typed S (label p i) := perm_image (he _ hi)
    rw [Function.comp_apply, m.nb _ (bound hp hi), ← image_image, eq]

private theorem reorder (w : Wiring G k f A s I) {q p : List ℕ}
    (c : compatible (shape s) (ports s) q p = true) :
    Wiring G k f A s (pull I q) := by
  simp only [compatible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at c
  obtain ⟨⟨⟨hq, hp⟩, he⟩, hs⟩ := c
  have per := pull_perm (I := I) (w.len.symm ▸ hq)
  have len := per.length_eq.trans w.len
  have qlen : q.length = (ports s).length := hq.length_eq.trans List.length_range
  refine ⟨w.sid, w.size, len, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => w.valid i (per.mem_iff.mp hi)
  · exact fun i hi => (per.count_eq i).trans (w.count i hi)
  · intro a b hab hb e
    have hb' := hb.trans_eq len
    have ha' := hab.trans hb'
    rw [pull_get (qlen.symm ▸ ha'), pull_get (qlen.symm ▸ hb')]
    have h := (hs b hb').2 a hab
    have lt : label q a < label q b := by rw [e] at h; simpa using h
    apply w.ordered _ _ lt ((bound hq hb').trans_eq w.len.symm)
    rw [(hs a ha').1, (hs b hb').1, e]
  · obtain ⟨v,m,h⟩ := w.graph
    refine ⟨v ∘ label p, relabel m hp he, ?_⟩
    intro a ha
    have ha' := ha.trans_eq len
    rw [pull_get (qlen.symm ▸ ha'), Function.comp_apply, ← (hs a ha').1]
    exact h _ ((bound hq ha').trans_eq w.len.symm)

/-- The nonempty family can be arbitrary. Minimize one coordinate and
then the tail, without requiring any closure or completeness of the list
of symmetries. -/
private theorem choose_first (n : ℕ) (P : List ℕ → Prop)
    (h : ∃ I, I.length = n ∧ P I) :
    ∃ I, I.length = n ∧ P I ∧ ∀ J, J.length = n → P J → before I J = true := by
  classical
  induction n generalizing P with
  | zero =>
    obtain ⟨I, hI, p⟩ := h
    have eq : I = [] := List.length_eq_zero_iff.mp hI
    subst I
    exact ⟨[],rfl,p,fun _ _ _ => by simp [before]⟩
  | succ n ih =>
    have ex : ∃ a : ℕ, ∃ L : List ℕ, L.length = n ∧ P (a :: L) := by
      obtain ⟨I,hI,p⟩ := h
      cases I with
      | nil => simp at hI
      | cons a I => exact ⟨a,I, Nat.succ.inj hI, p⟩
    obtain ⟨L,hl,p,minL⟩ := ih (fun L => P (Nat.find ex :: L)) (Nat.find_spec ex)
    refine ⟨Nat.find ex :: L, by simp [hl], p, ?_⟩
    intro J hj pj
    cases J with
    | nil => simp at hj
    | cons b J =>
      have hj' : J.length = n := Nat.succ.inj hj
      have lb : Nat.find ex ≤ b := Nat.find_min' ex ⟨J,hj',pj⟩
      rcases lb.eq_or_lt with e | lt
      · subst b
        simpa [before] using minL J hj' pj
      · simp [before, lt.ne, lt]

end Symmetry

open Symmetry in
theorem Wiring.normalize (w : Wiring G k f A s I) :
    ∃ J, Wiring G k f A s J ∧ canonical s J = true := by
  obtain ⟨J,_,u,h⟩ := choose_first (ports s).length (Wiring G k f A s) ⟨I,w.len,w⟩
  refine ⟨J, u, List.all_eq_true.mpr ?_⟩
  intro t ht
  have hs := List.all_eq_true.mp audited s (List.mem_range.mpr w.sid)
  have c : compatible (shape s) (ports s) t.1 t.2 = true :=
    List.all_eq_true.mp hs t ht
  have a := reorder u c
  exact h _ a.len a

end Chroma.Divide.Draw
end

/- HighScanDef -/
section
namespace Chroma.HighMark
namespace Seek

/-- Blocks of 128 bits give the prohibited marks in successive slots.
A parented piece omits slot zero. -/
def pairIndex (x d y : ℕ) := 512*x + 128*(d-1) + y

def pairCodes : List (ℕ × ℕ) → List ℕ
  | [(0,x),(d,y)] => if x < 128 ∧ y < 128 ∧ 0 < d ∧ d ≤ 4
      then [pairIndex x d y, pairIndex y d x] else []
  | _ => []

def tripleIndex (x y z : ℕ) := 1024*x + 32*y + z

def tripleCodes : List (ℕ × ℕ) → List ℕ
  | [(0,x),(1,y),(2,z)] => if x < 32 ∧ y < 32 ∧ z < 32
      then [tripleIndex x y z, tripleIndex z y x] else []
  | _ => []

def pairBits (k q : ℕ) := Oct.Reject.mark ((hits k q).flatMap pairCodes)
def tripleBits (k q : ℕ) := Oct.Reject.mark ((hits k q).flatMap tripleCodes)

def force (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => f (n+1)

def strip (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => strip f n ||| (f n <<< (128*n))

def singles (k q i : ℕ) :=
  if q = 1 ∧ (child k i).q = 0 then 1 <<< i else 0

def span (k q i : ℕ) :=
  strip (fun n =>
    let d := min (n+1) (slotN q - (n+1))
    ((pairBits k q >>> pairIndex i d 0) % (1 <<< 128)) ||| singles k q i) (slotN q - 1)

def near (k q : ℕ) : List ℕ → ℕ
  | y::x::_ => if x < 32 ∧ y < 32 then (tripleBits k q >>> tripleIndex x y 0) % (1 <<< 32) else 0
  | _ => 0

def menu (k q w : ℕ) := Oct.Reject.mark ((List.range (book k).length).filter fun i =>
  decide ((child k i).weight ≤ w ∧ (q = 1 ∨ q = 3 → (child k i).q ≠ q)))

def fee (k i : ℕ) := (child k i).weight

def bits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, b => if b = 0 then [] else b.log2 :: bits n (b % (1 <<< b.log2))

def raiseTop (c : Bool) (r : List ℕ) (top i : ℕ) :=
  if c && r.isEmpty then (1 <<< (i+1)) - 1 else top

def options (k q top budget n blocked : ℕ) (r : List ℕ) :=
  bits 128 (force (menu k q) (budget-n) &&& (top ^^^ (top &&& (blocked ||| near k q r))))

def walk (k q : ℕ) (c : Bool) (done : List ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, r => done r.reverse
  | n+1, top, budget, blocked, r =>
    (options k q top budget n blocked r).all fun x =>
      walk k q c done n (raiseTop c r top x) (budget - force (fee k) x)
        ((blocked >>> 128) ||| force (span k q) x) (x::r)

def beginAt (k q : ℕ) (c : Bool) (done : List ℕ → Bool) (x : ℕ) : Bool :=
  walk k q c done (arity q c - 1) (raiseTop c [] ((1 <<< 128)-1) x)
    ((if c then cap k else cap k / 2) - fee k x) (span k q x) [x]

def startIds (k q : ℕ) (c : Bool) : List ℕ :=
  options k q ((1 <<< 128)-1) (if c then cap k else cap k/2) (arity q c - 1) 0 []

end Seek
end Chroma.HighMark
end

/- HighLate -/
section
namespace Chroma.HighMark.Seek

/-- A deferred window is identified by its row index, anchor and orientation.
All three are verified on the actual candidate. -/
def extras : ℕ → ℕ → List (List ℕ × ℕ)
  | 79, 7 => [
    ([6,5,0,4,3,1,2],35844),
    ([7,2,5,6,4,3,1],36589),
    ([7,3,1,2,6,4,0],33260),
    ([7,3,1,2,6,5,0],33260),
    ([7,3,4,0,5,6,2],35911),
    ([7,3,4,2,6,5,0],33260),
    ([7,3,4,6,5,0,2],33066),
    ([7,3,5,0,4,6,2],36039),
    ([7,3,5,2,6,4,0],33260),
    ([7,3,5,6,4,2,1],36461),
    ([7,4,0,5,3,6,2],36004),
    ([7,4,0,5,6,2,1],33868),
    ([7,4,0,5,6,3,1],33868),
    ([7,4,2,5,6,3,1],33868),
    ([7,4,2,6,3,5,0],36013),
    ([7,4,3,5,6,2,1],33868),
    ([7,4,3,6,5,0,2],33066),
    ([7,4,6,3,5,0,2],33066),
    ([7,5,0,4,3,1,2],35844),
    ([7,5,0,4,3,6,2],35876),
    ([7,5,2,6,3,4,0],35885),
    ([7,5,6,2,1,3,4],36616),
    ([7,5,6,3,1,2,4],36488),
    ([7,5,6,4,2,1,3],36459),
    ([7,5,6,4,3,1,2],36587),
    ([8,6,4,7,5,0,2],33098),
    ([8,7,4,6,5,0,2],33098),
    ([10,6,3,7,2,1,5],33706),
    ([10,7,3,6,2,1,5],33706),
    ([11,7,0,5,6,3,1],36068),
    ([13,7,1,2,6,4,0],35949),
    ([15,4,0,5,3,7,1],36652),
    ([15,4,0,5,7,3,1],36652),
    ([15,4,0,7,12,3,1],37033),
    ([15,5,0,7,11,1,3],36937),
    ([15,7,1,3,4,0,5],36516),
    ([15,7,5,0,4,3,1],36525),
    ([15,12,4,0,13,7,1],34028),
    ([15,13,0,4,12,7,1],35817),
    ([16,4,0,5,7,2,1],36100),
    ([16,4,0,5,15,7,1],36716),
    ([16,4,0,13,7,1,2],36844),
    ([16,4,0,13,15,7,1],37257),
    ([16,7,0,4,15,1,5],33802),
    ([16,7,1,15,4,0,5],36644),
    ([16,7,1,15,13,0,4],37254),
    ([16,12,4,0,13,7,1],35810),
    ([17,3,1,2,7,5,0],36109),
    ([17,3,1,15,7,5,0],36236),
    ([17,3,7,15,11,5,0],35618),
    ([17,5,0,7,11,1,3],36867),
    ([17,5,0,7,16,1,2],36165),
    ([17,7,1,2,16,5,0],36141),
    ([17,7,1,15,3,5,0],36268),
    ([17,7,1,16,11,5,0],36300),
    ([17,12,3,1,11,7,0],35785),
    ([17,13,2,1,16,7,0],36774),
    ([17,15,3,1,11,7,0],33388),
    ([17,15,3,1,11,7,5],35495),
    ([17,15,3,5,11,7,0],33388),
    ([17,15,3,7,11,5,0],33388),
    ([18,3,1,2,4,7,0],36332),
    ([18,3,1,2,7,4,0],36332),
    ([18,3,1,2,17,7,0],36332),
    ([18,3,1,7,12,4,0],37065),
    ([18,3,1,7,17,0,2],33226),
    ([18,3,1,15,4,7,0],36364),
    ([18,3,1,15,7,4,0],36364),
    ([18,3,7,1,15,4,0],36678),
    ([18,3,7,15,12,4,0],35650),
    ([18,4,0,13,7,1,2],37126),
    ([18,4,2,1,16,7,0],36806),
    ([18,7,0,4,3,1,2],35844),
    ([18,7,0,17,3,1,2],36196),
    ([18,7,2,1,3,4,0],35853),
    ([18,7,2,1,16,4,0],36742),
    ([18,7,3,1,15,4,0],36678),
    ([18,11,1,3,12,7,0],35778),
    ([18,11,1,3,17,0,7],37321),
    ([18,11,1,3,17,7,0],37321),
    ([18,12,3,1,11,7,0],33420),
    ([18,12,3,1,15,4,0],33420),
    ([18,12,3,1,15,4,7],35431),
    ([18,12,3,1,15,7,4],35431),
    ([18,12,3,4,15,1,7],33898),
    ([18,12,3,7,15,4,0],33420),
    ([18,13,2,1,16,4,0],33452),
    ([18,13,2,1,16,4,7],35399),
    ([18,13,2,1,16,7,0],33452),
    ([18,13,2,1,16,7,4],35399),
    ([18,13,2,4,16,1,7],33898),
    ([18,13,2,4,16,7,0],33452),
    ([18,13,2,7,16,4,0],33452),
    ([18,15,3,1,11,7,0],33484),
    ([18,15,3,4,12,7,0],33484),
    ([18,15,3,7,12,4,0],33484),
    ([18,16,2,4,13,0,7],35372),
    ([18,16,2,4,13,7,0],33516),
    ([18,16,2,7,13,0,4],35751),
    ([18,16,2,7,13,4,0],33516),
    ([19,4,0,5,6,3,1],36068),
    ([19,4,0,5,15,3,1],37193),
    ([19,5,0,4,15,1,3],36651),
    ([19,6,5,0,4,3,1],36525),
    ([19,12,4,0,18,3,1],34156),
    ([19,17,0,5,11,3,1],36905),
    ([19,17,0,5,15,3,1],37225),
    ([19,18,0,4,12,3,1],37001),
    ([19,18,0,4,15,1,3],36683),
    ([19,18,0,4,15,3,1],37161),
    ([20,3,1,2,6,4,0],35949),
    ([20,3,1,2,18,4,0],37353),
    ([20,3,1,19,6,4,0],35981),
    ([20,3,1,19,18,4,0],37449),
    ([20,3,6,19,12,4,0],35586),
    ([20,4,0,18,3,1,2],36324),
    ([20,4,0,18,19,1,3],37446),
    ([20,6,2,1,3,4,0],35853),
    ([20,6,3,1,19,4,0],36396),
    ([20,12,3,1,15,4,0],33548),
    ([20,12,3,1,19,4,0],33548),
    ([20,12,3,1,19,4,6],35463),
    ([20,12,3,1,19,6,4],35463),
    ([20,12,3,6,19,4,0],33548),
    ([20,15,1,3,12,4,0],36969),
    ([20,15,1,3,18,0,4],36363),
    ([20,15,1,3,18,4,0],37417),
    ([20,15,1,3,19,4,0],37283),
    ([20,15,3,1,19,4,0],37283),
    ([20,16,1,2,13,4,0],37097),
    ([20,16,1,2,18,4,0],37385),
    ([45,5,1,2,4,7,0],35689),
    ([45,7,1,3,4,0,5],36516),
    ([50,2,0,5,3,7,1],35522),
    ([50,7,0,4,3,1,2],35844),
    ([54,4,2,6,3,5,0],36013),
    ([54,4,2,7,3,5,0],36045),
    ([57,7,0,4,3,1,2],35844),
    ([58,7,1,3,4,0,5],36516),
    ([65,4,2,6,3,5,0],36013),
    ([65,4,2,7,3,5,0],36045),
    ([67,4,0,5,7,2,1],36100),
    ([68,3,1,2,7,5,0],36109)]
  | 79, 9 => [
    ([8,7,0,4,3,6,5,0,2],4718),
    ([8,7,0,4,3,6,5,2,2],5774),
    ([8,7,0,4,6,3,5,0,2],4718),
    ([8,7,0,4,6,3,5,2,2],5774),
    ([10,7,1,3,4,6,2,5,5],8142),
    ([10,7,1,3,6,4,2,5,5],8142),
    ([11,3,5,0,7,4,6,2,1],5582),
    ([11,3,5,7,0,4,6,2,1],5582),
    ([11,3,6,5,0,4,7,2,1],5582),
    ([11,3,7,5,0,4,6,2,1],5582),
    ([11,6,3,1,2,4,7,0,5],10379),
    ([11,6,3,5,0,4,7,2,1],5582),
    ([11,6,5,0,4,3,7,2,1],5582),
    ([11,7,0,5,3,4,6,2,1],5582),
    ([11,7,3,5,0,4,6,2,1],5582),
    ([11,7,5,0,4,3,1,2,6],6062),
    ([11,7,5,0,4,3,6,2,1],5582),
    ([13,4,2,1,7,3,6,5,0],7790),
    ([13,4,2,7,1,3,6,5,0],7790),
    ([13,4,6,2,1,3,7,5,0],7790),
    ([13,4,7,2,1,3,6,5,0],7790),
    ([13,6,2,1,3,4,7,5,0],7790),
    ([13,6,4,0,5,3,7,1,2],10219),
    ([13,6,4,2,1,3,7,5,0],7790),
    ([13,7,1,2,4,3,6,5,0],7790),
    ([13,7,2,1,3,4,0,5,6],8302),
    ([13,7,2,1,3,4,6,5,0],7790),
    ([13,7,4,2,1,3,6,5,0],7790),
    ([15,4,0,5,6,2,1,7,3],9988),
    ([15,4,0,5,6,2,7,1,3],10155),
    ([15,4,0,5,6,2,7,3,1],10155),
    ([15,4,0,5,6,3,7,2,1],5614),
    ([15,5,0,4,6,2,1,7,3],10123),
    ([15,5,0,4,6,2,7,1,3],10123),
    ([15,7,3,1,2,6,4,0,5],10120),
    ([15,7,3,1,2,6,5,0,4],9999),
    ([16,4,0,5,3,6,2,7,1],10571),
    ([16,4,0,5,6,2,7,3,1],6318),
    ([16,4,0,5,6,3,1,7,2],10315),
    ([16,4,0,5,6,3,7,1,2],10315),
    ([16,4,0,5,6,3,7,2,1],10315),
    ([16,5,0,4,6,3,1,7,2],10283),
    ([16,5,0,4,6,3,7,1,2],10283),
    ([16,7,0,4,3,1,2,6,5],8814),
    ([16,7,0,4,3,6,2,1,5],5326),
    ([16,7,0,4,3,6,2,5,5],10058),
    ([16,7,0,4,3,6,5,0,2],4782),
    ([16,7,0,4,3,6,5,2,2],5838),
    ([16,7,0,4,6,3,5,0,2],4782),
    ([16,7,0,4,6,3,5,2,2],5838),
    ([16,7,0,5,3,6,4,2,1],10603),
    ([16,7,0,5,6,2,1,3,4],6798),
    ([16,7,0,5,6,2,4,3,1],6318),
    ([16,7,0,5,6,3,1,2,4],10347),
    ([16,7,0,5,6,3,4,2,1],10347),
    ([16,7,1,2,6,3,4,0,5],10251),
    ([16,7,1,2,6,3,5,0,4],10251),
    ([16,7,2,1,3,6,4,0,5],10280),
    ([16,7,2,1,3,6,5,0,4],10312),
    ([17,3,1,2,4,6,5,7,0],10699),
    ([17,3,1,2,6,4,7,5,0],10411),
    ([17,3,1,2,6,5,7,4,0],7118),
    ([17,5,0,7,4,6,2,1,3],10408),
    ([17,5,0,7,4,6,3,1,2],10021),
    ([17,5,7,0,4,6,2,1,3],10408),
    ([17,5,7,0,4,6,3,1,2],10667),
    ([17,7,0,5,6,4,2,1,3],10475),
    ([17,7,0,5,6,4,3,1,2],10475),
    ([17,7,1,2,4,6,3,5,0],10731),
    ([17,7,1,2,6,4,0,5,3],10443),
    ([17,7,1,2,6,4,3,5,0],10443),
    ([17,7,1,2,6,5,0,4,3],7246),
    ([17,7,1,2,6,5,3,4,0],7118),
    ([17,7,1,3,4,0,5,6,2],8526),
    ([17,7,1,3,4,6,2,5,5],8206),
    ([17,7,1,3,4,6,5,0,2],4814),
    ([17,7,1,3,4,6,5,2,2],10090),
    ([17,7,1,3,6,4,2,5,5],8206),
    ([17,7,5,0,4,6,2,1,3],10408),
    ([17,7,5,0,4,6,3,1,2],10635),
    ([18,3,1,2,6,4,7,5,0],7822),
    ([18,3,1,2,6,5,7,4,0],10507),
    ([18,4,0,7,5,6,2,1,3],10504),
    ([18,4,0,7,5,6,3,1,2],10827),
    ([18,4,7,0,5,6,2,1,3],9990),
    ([18,4,7,0,5,6,3,1,2],10795),
    ([18,7,4,0,5,6,2,1,3],9990),
    ([18,7,4,0,5,6,3,1,2],10763),
    ([19,3,4,0,7,5,6,2,1],5646),
    ([19,3,5,0,7,4,6,2,1],5646),
    ([19,3,6,5,0,7,4,2,1],5646),
    ([19,4,0,5,6,2,1,7,3],9102),
    ([19,4,0,5,7,2,6,3,1],10187),
    ([19,4,0,5,7,3,6,2,1],5646),
    ([19,5,0,4,6,2,1,7,3],9102),
    ([19,6,3,1,2,7,4,0,5],10859),
    ([19,6,3,1,2,7,5,0,4],10184),
    ([19,6,3,5,0,7,4,2,1],5646),
    ([20,3,1,2,7,4,6,5,0],7854),
    ([20,3,1,2,7,5,6,4,0],10539),
    ([20,4,2,1,7,3,6,5,0],7854),
    ([20,4,3,1,7,2,6,5,0],7854),
    ([20,4,6,2,1,7,3,5,0],7854),
    ([20,6,4,0,5,7,2,1,3],10536),
    ([20,6,4,0,5,7,3,1,2],10891),
    ([20,6,4,2,1,7,3,5,0],7854)]
  | 80, 7 => [
    ([10,9,7,6,5,4,8],7210)]
  | 81, 7 => [
    ([17,8,4,5,6,7,1],7145),
    ([19,8,4,5,6,7,1],7145)]
  | 81, 9 => [
    ([8,7,6,5,5,8,7,6,4],1934)]
  | 82, 7 => [
    ([10,7,5,1,8,2,4],31911),
    ([45,2,8,4,7,5,1],31853),
    ([45,8,4,6,7,5,1],31885),
    ([45,8,6,4,7,5,1],31853),
    ([46,2,8,4,7,5,1],31853),
    ([47,2,8,4,7,5,1],31853),
    ([47,8,4,6,7,5,1],31885),
    ([47,8,6,4,7,5,1],31853),
    ([48,2,8,4,7,5,1],31853),
    ([57,8,3,6,7,5,0],32809),
    ([62,6,8,4,7,5,1],31853)]
  | 82, 9 => [
    ([14,6,8,1,5,7,6,4,4],9798),
    ([14,6,8,3,5,7,6,4,4],10599),
    ([14,6,8,8,5,7,6,4,4],11499),
    ([16,4,4,6,7,5,1,8,2],9230)]
  | _, _ => []

def track (k q : ℕ) (ids : List ℕ) (code : ℕ) : Bool :=
  let ps := (hits k q).getD (code / 32) []
  let j := (code / 2) % 16
  let rev := (code % 2 == 1)
  decide (code / 32 < (hits k q).length ∧ (ps.map Prod.fst).Nodup ∧ j < slotN q) &&
    ps.all fun p =>
      let i := shift q j rev p.1
      decide (p.1 < slotN q ∧ i < ids.length ∧ ids.getD i 0 = p.2)

def late (k q : ℕ) (ids : List ℕ) : Bool :=
  (extras k q).any fun e => (e.1 == ids) && track k q ids e.2

def eligible (k : ℕ) (c : Bool) (ids : List ℕ) : Prop :=
  if c then
    (∀ i ∈ ids, 2 * (child k i).weight ≤ mass k ids) ∧
    ∀ j < ids.length, ids.rotate j ≤ ids ∧ (ids.rotate j).reverse ≤ ids
  else ids.reverse ≤ ids

instance (k : ℕ) (c : Bool) (ids : List ℕ) : Decidable (eligible k c ids) := by
  unfold eligible
  split <;> infer_instance

def output (k : ℕ) (c : Bool) := if c then mainBook k else book k

def finalTest (k q : ℕ) (c : Bool) (ids : List ℕ) : Bool :=
  !decide (eligible k c ids) || (c && late k q ids) ||
    decide (result k q c ids ∈ output k c)

def stage (k q : ℕ) (c : Bool) : Bool :=
  (startIds k q c).all (beginAt k q c (finalTest k q c))

end Chroma.HighMark.Seek
end

/- HighStages -/
section
namespace Chroma.HighMark.Seek

private theorem v79_1_false : stage 79 1 false = true := by decide +kernel
private theorem v79_3_false : stage 79 3 false = true := by decide +kernel
private theorem v79_5_false : stage 79 5 false = true := by decide +kernel
private theorem v79_1_true : stage 79 1 true = true := by decide +kernel
private theorem v79_3_true : stage 79 3 true = true := by decide +kernel
private theorem v79_5_true : stage 79 5 true = true := by decide +kernel
private theorem v79_7_true : stage 79 7 true = true := by decide +kernel
private theorem v79_9_true : stage 79 9 true = true := by decide +kernel
private theorem v80_1_false : stage 80 1 false = true := by decide +kernel
private theorem v80_3_false : stage 80 3 false = true := by decide +kernel
private theorem v80_5_false : stage 80 5 false = true := by decide +kernel
private theorem v80_1_true : stage 80 1 true = true := by decide +kernel
private theorem v80_3_true : stage 80 3 true = true := by decide +kernel
private theorem v80_5_true : stage 80 5 true = true := by decide +kernel
private theorem v80_7_true : stage 80 7 true = true := by decide +kernel
private theorem v80_9_true : stage 80 9 true = true := by decide +kernel
private theorem v81_1_false : stage 81 1 false = true := by decide +kernel
private theorem v81_3_false : stage 81 3 false = true := by decide +kernel
private theorem v81_5_false : stage 81 5 false = true := by decide +kernel
private theorem v81_1_true : stage 81 1 true = true := by decide +kernel
private theorem v81_3_true : stage 81 3 true = true := by decide +kernel
private theorem v81_5_true : stage 81 5 true = true := by decide +kernel
private theorem v81_7_true : stage 81 7 true = true := by decide +kernel
private theorem v81_9_true : stage 81 9 true = true := by decide +kernel
private theorem v82_1_false : stage 82 1 false = true := by decide +kernel
private theorem v82_3_false : stage 82 3 false = true := by decide +kernel
private theorem v82_5_false : stage 82 5 false = true := by decide +kernel
private theorem v82_1_true : stage 82 1 true = true := by decide +kernel
private theorem v82_3_true : stage 82 3 true = true := by decide +kernel
private theorem v82_5_true : stage 82 5 true = true := by decide +kernel
private theorem v82_7_true : stage 82 7 true = true := by decide +kernel
private theorem v82_9_true : stage 82 9 true = true := by decide +kernel

theorem staged_false {k q : ℕ} (a : 79 ≤ k) (b : k < 83) (o : q % 2 = 1) (r : q ≤ 5) :
    stage k q false = true := by
  have u : q = 1 ∨ q = 3 ∨ q = 5 := by omega
  interval_cases k
  · rcases u with rfl|rfl|rfl
    · exact v79_1_false
    · exact v79_3_false
    · exact v79_5_false
  · rcases u with rfl|rfl|rfl
    · exact v80_1_false
    · exact v80_3_false
    · exact v80_5_false
  · rcases u with rfl|rfl|rfl
    · exact v81_1_false
    · exact v81_3_false
    · exact v81_5_false
  · rcases u with rfl|rfl|rfl
    · exact v82_1_false
    · exact v82_3_false
    · exact v82_5_false

theorem staged_true {k q : ℕ} (a : 79 ≤ k) (b : k < 83) (o : q % 2 = 1) (r : q ≤ 9) :
    stage k q true = true := by
  have u : q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 := by omega
  interval_cases k
  · rcases u with rfl|rfl|rfl|rfl|rfl
    · exact v79_1_true
    · exact v79_3_true
    · exact v79_5_true
    · exact v79_7_true
    · exact v79_9_true
  · rcases u with rfl|rfl|rfl|rfl|rfl
    · exact v80_1_true
    · exact v80_3_true
    · exact v80_5_true
    · exact v80_7_true
    · exact v80_9_true
  · rcases u with rfl|rfl|rfl|rfl|rfl
    · exact v81_1_true
    · exact v81_3_true
    · exact v81_5_true
    · exact v81_7_true
    · exact v81_9_true
  · rcases u with rfl|rfl|rfl|rfl|rfl
    · exact v82_1_true
    · exact v82_3_true
    · exact v82_5_true
    · exact v82_7_true
    · exact v82_9_true

end Chroma.HighMark.Seek
end

/- HighScanRules -/
section
namespace Chroma.HighMark.Seek

structure Ready (k q : ℕ) (c : Bool) (ids : List ℕ) : Prop where
  odd : q % 2 = 1
  size : ids.length = arity q c
  bounds : ∀ i ∈ ids, i < (book k).length
  avoid : ∀ i ∈ ids, q = 1 ∨ q = 3 → (child k i).q ≠ q
  direct : q = 1 → (ids.filter fun i => (child k i).q == 0).Nodup
  budget : mass k ids ≤ if c then cap k else cap k / 2
  best : eligible k c ids
  free : ∀ p ∈ hits k q, ¬ FitsSlots q c ids p

variable {k q i j d x y z : ℕ} {ids : List ℕ} {c : Bool}

theorem Ready.slots (h : Ready k q c ids) :
    ids.length + (if c then 0 else 1) = slotN q := by
  have ho := h.odd
  rw [h.size,arity,slotN]
  split_ifs <;> omega

theorem mass_lower (k : ℕ) {ds : List ℕ} (hd : ∀ i ∈ ds, i < (book k).length) :
    ds.length ≤ mass k ds := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have hx := book_pos (hd x List.mem_cons_self)
    have hj := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons,mass,List.map_cons,List.sum_cons]
    unfold mass at hj
    omega

theorem Ready.bound (h : Ready k q c ids) : q ≤ if c then 9 else 5 := by
  have s := h.slots
  have t := mass_lower k h.bounds
  have ho := h.odd
  have b := h.budget
  have hc : cap k ≤ 10 := by unfold cap; split <;> omega
  have hn : q ≤ slotN q := by unfold slotN; split <;> omega
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at s b ⊢ <;> omega

theorem Ready.nine (h : Ready k q c ids) : slotN q ≤ 9 := by
  have t := h.bound
  unfold slotN
  split_ifs at * <;> omega

theorem Ready.positive (h : Ready k q c ids) : 2 ≤ ids.length := by
  have s := h.slots
  have ho := h.odd
  unfold slotN at s
  split_ifs at * <;> omega

theorem Ready.no_late (h : Ready k q true ids) : late k q ids = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hl
  obtain ⟨e,_,he⟩ := List.any_eq_true.mp hl
  have ht := (Bool.and_eq_true_iff.mp he).2
  simp only [track,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨hb,hn,hj⟩,hw⟩ := ht
  let ps := (hits k q).getD (e.2/32) []
  have hp : ps ∈ hits k q := by
    rw [show ps = _ from List.getD_eq_getElem _ [] hb]
    exact List.getElem_mem _
  apply h.free ps hp
  refine ⟨hn,_,hj,e.2 % 2 == 1,?_⟩
  intro p hmem
  obtain ⟨ha,hi,heq⟩ := hw p hmem
  exact ⟨ha,_,hi,(Nat.add_zero _).symm,heq⟩

theorem Ready.finish (h : Ready k q c ids) (ht : finalTest k q c ids = true) :
    result k q c ids ∈ output k c := by
  rw [finalTest,decide_eq_true h.best] at ht
  cases c
  · exact of_decide_eq_true ht
  rw [h.no_late] at ht
  exact of_decide_eq_true ht

theorem packed_pair (_hx : x < 128) (hd : 0 < d) (hd' : d ≤ 4) (hy : y < 128)
    (hs : (pairBits k q).testBit (pairIndex x d y) = true) :
    [(0,x),(d,y)] ∈ hits k q ∨ [(0,y),(d,x)] ∈ hits k q := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp (Oct.Reject.mark_spec.mp hs)
  unfold pairCodes at h
  split at h
  · split at h
    · rename_i a b e h₀
      simp only [List.mem_cons,List.not_mem_nil,or_false,pairIndex] at h
      rcases h with h | h
      · left
        have ha : x = a := by omega
        have hb : d = b := by omega
        have he : y = e := by omega
        rwa [ha,hb,he]
      · right
        have ha : y = a := by omega
        have hb : d = b := by omega
        have he : x = e := by omega
        rwa [ha,hb,he]
    · contradiction
  · contradiction

theorem packed_triple (_hx : x < 32) (hy : y < 32) (hz : z < 32)
    (hs : (tripleBits k q).testBit (tripleIndex x y z) = true) :
    [(0,x),(1,y),(2,z)] ∈ hits k q ∨ [(0,z),(1,y),(2,x)] ∈ hits k q := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp (Oct.Reject.mark_spec.mp hs)
  unfold tripleCodes at h
  split at h
  · split at h
    · rename_i a b e h₀
      simp only [List.mem_cons,List.not_mem_nil,or_false,tripleIndex] at h
      rcases h with h | h
      · left
        have ha : x = a := by omega
        have hb : y = b := by omega
        have he : z = e := by omega
        rwa [ha,hb,he]
      · right
        have ha : z = a := by omega
        have hb : y = b := by omega
        have he : x = e := by omega
        rwa [ha,hb,he]
    · contradiction
  · contradiction

end Chroma.HighMark.Seek
end

/- HighSync -/
section
namespace Chroma.HighMark.Seek

variable {k q i j d x y z : ℕ} {ids : List ℕ} {c : Bool}

theorem shift_start (h : i < slotN q) (b : Bool) : shift q i b 0 = i := by
  cases b <;> simp [shift,Nat.mod_eq_of_lt h]

theorem shift_forward (h : j < slotN q) (e : i+d = j) : shift q i false d = j := by
  simp [shift,e,Nat.mod_eq_of_lt h]

theorem shift_back (h : j < slotN q) (e : j+d = i) : shift q i true d = j := by
  have s : i+slotN q-d = j+slotN q := by omega
  simp [shift,s,Nat.mod_eq_of_lt h]

theorem shift_wrap (h : j < slotN q) (e : i+d = j+slotN q) : shift q i false d = j := by
  simp [shift,e,Nat.mod_eq_of_lt h]

theorem shift_cross (h : j < slotN q) (e : j+d = i+slotN q) : shift q i true d = j := by
  have s : i+slotN q-d = j := by omega
  simp [shift,s,Nat.mod_eq_of_lt h]

theorem Ready.position (h : Ready k q c ids) (hi : i < ids.length) :
    i + (if c then 0 else 1) < slotN q := by
  rw [← h.slots]
  omega

theorem Ready.place2 (h : Ready k q c ids) (hi : i < ids.length) (hj : j < ids.length)
    (hd : 0 < d) (hu : d < slotN q) (b : Bool)
    (e : shift q (i + (if c then 0 else 1)) b d = j + (if c then 0 else 1)) :
    FitsSlots q c ids [(0,ids.getD i 0),(d,ids.getD j 0)] := by
  refine ⟨by simp [show 0 ≠ d from by omega],_,h.position hi,b,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact ⟨by dsimp; omega,i,hi,shift_start (h.position hi) b,rfl⟩
  · exact ⟨hu,j,hj,e,rfl⟩

theorem Ready.no_pair (h : Ready k q c ids) (hi : i < ids.length) (hj : j < ids.length)
    (hij : i < j) (hx : ids.getD i 0 < 128) (hy : ids.getD j 0 < 128)
    (eq : d = min (j-i) (slotN q - (j-i))) :
    (pairBits k q).testBit (pairIndex (ids.getD i 0) d (ids.getD j 0)) = false := by
  have u := h.nine
  have vi := h.position hi
  have vj := h.position hj
  have hd : 0 < d := by omega
  have hu : d < slotN q := by omega
  apply Bool.eq_false_of_not_eq_true
  intro hb
  rcases packed_pair hx hd (by omega) hy hb with hp|hp
  · apply h.free _ hp
    rcases min_choice (j-i) (slotN q - (j-i)) with ha|ha
    · exact h.place2 hi hj hd hu false (shift_forward vj (by omega))
    · exact h.place2 hi hj hd hu true (shift_cross vj (by omega))
  · apply h.free _ hp
    rcases min_choice (j-i) (slotN q - (j-i)) with ha|ha
    · exact h.place2 hj hi hd hu true (shift_back vi (by omega))
    · exact h.place2 hj hi hd hu false (shift_wrap vi (by omega))

theorem Ready.place3 (h : Ready k q c ids) (hi : i < ids.length) (hj : j < ids.length)
    (hz : z < ids.length) (hu : 2 < slotN q) (b : Bool)
    (e₁ : shift q (i + (if c then 0 else 1)) b 1 = j + (if c then 0 else 1))
    (e₂ : shift q (i + (if c then 0 else 1)) b 2 = z + (if c then 0 else 1)) :
    FitsSlots q c ids [(0,ids.getD i 0),(1,ids.getD j 0),(2,ids.getD z 0)] := by
  refine ⟨by simp,_,h.position hi,b,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨by dsimp; omega,i,hi,shift_start (h.position hi) b,rfl⟩
  · exact ⟨by dsimp; omega,j,hj,e₁,rfl⟩
  · exact ⟨hu,z,hz,e₂,rfl⟩

theorem Ready.no_triple (h : Ready k q c ids) (hi : i+2 < ids.length)
    (hx : ids.getD i 0 < 32) (hy : ids.getD (i+1) 0 < 32) (hz : ids.getD (i+2) 0 < 32) :
    (tripleBits k q).testBit
      (tripleIndex (ids.getD i 0) (ids.getD (i+1) 0) (ids.getD (i+2) 0)) = false := by
  have hi₀ : i < ids.length := by omega
  have hi₁ : i+1 < ids.length := by omega
  have a := h.position hi₀
  have b := h.position hi₁
  have r := h.position hi
  apply Bool.eq_false_of_not_eq_true
  intro hb
  rcases packed_triple hx hy hz hb with hp|hp
  · exact h.free _ hp (h.place3 hi₀ hi₁ hi (by omega) false
      (shift_forward b (by omega)) (shift_forward r (by omega)))
  · exact h.free _ hp (h.place3 hi hi₁ hi₀ (by omega) true
      (shift_back b (by omega)) (shift_back a (by omega)))

theorem Ready.unique (h : Ready k q c ids) (hi : i < ids.length) (hj : j < ids.length)
    (hij : i < j) (hq : q = 1) (ha : (child k (ids.getD i 0)).q = 0) :
    ids.getD i 0 ≠ ids.getD j 0 := by
  have f := List.pairwise_filter.mp (List.nodup_iff_pairwise_ne.mp (h.direct hq))
  rw [List.getD_eq_getElem _ _ hi] at ha ⊢
  rw [List.getD_eq_getElem _ _ hj]
  intro he
  exact List.pairwise_iff_getElem.mp f i j hi hj hij (beq_iff_eq.mpr ha)
    (beq_iff_eq.mpr (he ▸ ha)) he

end Chroma.HighMark.Seek
end

/- HighMask -/
section
namespace Chroma.HighMark.Seek

variable {k q i j d x y z : ℕ} {ids : List ℕ} {c : Bool}

theorem force_val (f : ℕ → ℕ) (a : ℕ) : force f a = f a := by
  cases a <;> rfl

theorem index_short (hi : i < (book k).length) : i < 128 := by
  suffices h : (book k).length ≤ 128 from hi.trans_le h
  unfold book
  split <;> decide +kernel

theorem Ready.short (h : Ready k q c ids) (hi : i < ids.length) : ids.getD i 0 < 128 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact index_short (h.bounds _ (List.getElem_mem hi))

theorem bits_mem {n b i : ℕ} (hb : b < 2^n) (ht : b.testBit i = true) : i ∈ bits n b := by
  induction n generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [this] at ht
  | succ n ih =>
    have hn : b ≠ 0 := by intro e; simp [e] at ht
    rw [bits,ite_eq_right hn,List.mem_cons]
    have hu : i ≤ b.log2 := by
      by_contra! hl
      rw [Nat.testBit_lt_two_pow ((Nat.log2_lt hn).mp hl)] at ht
      contradiction
    rcases hu.eq_or_lt with he|hl
    · exact .inl he
    have hu' : b.log2 ≤ n := Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr hb)
    rw [Nat.one_shiftLeft]
    right
    apply ih (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) hu'))
    simp [Nat.testBit_mod_two_pow,hl,ht]

theorem strip_empty {f : ℕ → ℕ} {n t : ℕ}
    (hf : ∀ a b, 128 ≤ b → (f a).testBit b = false) (hy : y < 128)
    (ok : (f t).testBit y = false) : (strip f n).testBit (128*t+y) = false := by
  induction n with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip,Nat.testBit_or,ih,Bool.false_or,Nat.testBit_shiftLeft]
    by_cases le : 128*t+y ≥ 128*n
    · rw [decide_eq_true le,Bool.true_and]
      by_cases ht : t = n
      · subst n
        simpa only [Nat.add_sub_cancel_left] using ok
      · exact hf _ _ (by omega)
    · simp [le]

theorem Ready.span_free (h : Ready k q c ids) (hi : i < ids.length)
    (hj : j < ids.length) (hij : i < j) :
    (span k q (ids.getD i 0)).testBit (128*(j-(i+1)) + ids.getD j 0) = false := by
  have hx := h.short hi
  have hy := h.short hj
  unfold span
  apply strip_empty _ hy
  · simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,
      decide_eq_true hy,Bool.true_and,Nat.testBit_shiftRight]
    have hp := h.no_pair hi hj hij hx hy (d := min (j-(i+1)+1) (slotN q - (j-(i+1)+1)))
      (by rw [show j-(i+1)+1 = j-i by omega])
    rw [show ∀ a b t, pairIndex a b 0 + t = pairIndex a b t from by
      intro a b t; simp [pairIndex],hp,Bool.false_or]
    unfold singles
    split
    · next ha =>
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
      exact decide_eq_false (h.unique hi hj hij ha.1 ha.2)
    · simp
  intro a b hb
  simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,
    decide_eq_false (not_lt.mpr hb),Bool.false_and,Bool.false_or]
  unfold singles
  split
  · rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
    exact decide_eq_false (by omega)
  · simp

theorem Ready.near_free (h : Ready k q c ids) (hi : i+2 < ids.length) (r : List ℕ) :
    (near k q (ids.getD (i+1) 0 :: ids.getD i 0 :: r)).testBit (ids.getD (i+2) 0) = false := by
  rw [near]
  split
  · next ha =>
    rw [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases hz : ids.getD (i+2) 0 < 32
    · rw [decide_eq_true hz,Bool.true_and,
        show ∀ a b t, tripleIndex a b 0 + t = tripleIndex a b t from by
          intro a b t; simp [tripleIndex]]
      exact h.no_triple hi ha.1 ha.2 hz
    · rw [decide_eq_false hz,Bool.false_and]
  · simp

end Chroma.HighMark.Seek
end

/- HighLive -/
section
namespace Chroma.HighMark.Seek

variable {k q i j d x y z : ℕ} {ids r xs : List ℕ} {c : Bool}

private theorem head_le {l l' : List ℕ} (hl : 0 < l.length) (h : l ≤ l') :
    l.getD 0 0 ≤ l'.getD 0 0 := by
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l' with
    | nil => exact (h.not_gt List.Lex.nil).elim
    | cons b l' =>
      change a ≤ b
      by_contra! hb
      exact h.not_gt (List.Lex.rel hb)

theorem Ready.head (h : Ready k q true ids) (hj : j < ids.length) :
    ids.getD j 0 ≤ ids.getD 0 0 := by
  have hr : 0 < (ids.rotate j).length := by rw [List.length_rotate]; omega
  have hs := head_le hr (h.best.2 j hj).1
  simp only [List.getD_eq_getElem _ _ hr,List.getElem_rotate,Nat.zero_add,Nat.mod_eq_of_lt hj] at hs
  rw [List.getD_eq_getElem _ _ hj]
  exact hs

theorem Ready.near_at (h : Ready k q c ids) (he : ids = r.reverse ++ x :: xs) :
    (near k q r).testBit x = false := by
  match r with
  | [] => simp [near]
  | [_] => simp [near]
  | b::a::t =>
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc] at he
    simp only [List.singleton_append] at he
    have m := h.near_free (i := t.reverse.length) (by rw [he]; simp) t
    simp only [he,List.getD_append_right _ _ _ _ le_rfl,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      Nat.sub_self,List.getD_cons_zero,List.getD_cons_succ] at m
    exact m

def Live (ids : List ℕ) (t top blocked : ℕ) : Prop :=
  ∀ j < ids.length, t ≤ j →
    top.testBit (ids.getD j 0) = true ∧
    blocked.testBit (128*(j-t) + ids.getD j 0) = false

theorem Ready.advance (h : Ready k q c ids) {top blocked : ℕ}
    (hv : Live ids r.length top blocked)
    (hi : r.length < ids.length) (hx : ids.getD r.length 0 = x) :
    Live ids (x::r).length (raiseTop c r top x)
      ((blocked >>> 128) ||| force (span k q) x) := by
  intro j hj ht
  rw [List.length_cons] at ht
  obtain ⟨htop,hbit⟩ := hv j hj (by omega)
  constructor
  · unfold raiseTop
    split
    · next ha =>
      obtain ⟨rfl,hz⟩ := Bool.and_eq_true_iff.mp ha
      have : r = [] := List.isEmpty_iff.mp hz
      subst r
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,← hx]
      exact Nat.lt_succ_of_le (h.head hj)
    · exact htop
  rw [Nat.testBit_or,Nat.testBit_shiftRight,List.length_cons,
    show 128 + (128*(j-(r.length+1)) + ids.getD j 0) =
      128*(j-r.length) + ids.getD j 0 by omega,hbit,Bool.false_or,force_val,← hx]
  exact h.span_free hi hj ht

private theorem lt_code {b : ℕ} (h : ∀ j, 128 ≤ j → b.testBit j = false) : b < 2^128 := by
  have he : b % 2^128 = b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : i < 128
    · simp [ht]
    · simp [ht,h i (by omega)]
  rw [← he]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem Ready.choose (h : Ready k q c ids) {top blocked b : ℕ}
    (he : ids = r.reverse ++ x :: xs) (hv : Live ids r.length top blocked)
    (hb : mass k (x::xs) ≤ b) :
    x ∈ options k q top b xs.length blocked r := by
  have hx : x ∈ ids := by rw [he]; simp
  have hi : r.length < ids.length := by rw [he]; simp
  have heq : ids.getD r.length 0 = x := by
    rw [he,List.getD_append_right _ _ _ _ (by rw [List.length_reverse]),
      List.length_reverse,Nat.sub_self,List.getD_cons_zero]
  obtain ⟨ht,hw⟩ := hv _ hi le_rfl
  rw [heq] at ht hw
  simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add] at hw
  have hmore : xs.length ≤ mass k xs :=
    mass_lower k (fun y hy => h.bounds y (by rw [he]; simp [hy]))
  have hfee : (child k x).weight ≤ b - xs.length := by
    rw [mass,List.map_cons,List.sum_cons] at hb
    unfold mass at hmore
    omega
  have hm : (menu k q (b-xs.length)).testBit x = true :=
    Oct.Reject.mark_spec.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (h.bounds _ hx),decide_eq_true ⟨hfee,h.avoid _ hx⟩⟩)
  unfold options
  rw [force_val]
  apply bits_mem
  · apply lt_of_le_of_lt Nat.and_le_left
    apply lt_code
    intro j hj
    apply Bool.eq_false_of_not_eq_true
    intro hh
    exact hj.not_gt (index_short (List.mem_range.mp
      (List.mem_filter.mp (Oct.Reject.mark_spec.mp hh)).1))
  · simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,hm,ht,hw,h.near_at he]
    rfl

theorem Ready.walks (h : Ready k q c ids) {top b blocked : ℕ}
    (he : ids = r.reverse ++ xs) (hv : Live ids r.length top blocked)
    (hb : mass k xs ≤ b)
    (hw : walk k q c (finalTest k q c) xs.length top b blocked r = true) :
    result k q c ids ∈ output k c := by
  induction xs generalizing r top b blocked with
  | nil =>
    rw [List.append_nil] at he
    have ht : finalTest k q c ids = true := by rw [he]; exact hw
    exact h.finish ht
  | cons x xs ih =>
    rw [List.length_cons,walk,List.all_eq_true] at hw
    have hc := hw _ (h.choose he hv hb)
    have hi : r.length < ids.length := by rw [he]; simp
    have hx : ids.getD r.length 0 = x := by
      rw [he,List.getD_append_right _ _ _ _ (by rw [List.length_reverse]),
        List.length_reverse,Nat.sub_self,List.getD_cons_zero]
    refine ih (r := x::r) ?_ (h.advance hv hi hx) ?_ hc
    · rw [he,List.reverse_cons,List.append_assoc,List.singleton_append]
    · rw [mass,List.map_cons,List.sum_cons] at hb
      rw [force_val,fee,mass]
      omega

theorem Ready.done (h : Ready k q c ids) (hh : stage k q c = true) :
    result k q c ids ∈ output k c := by
  have hcap : Live ids 0 ((1 <<< 128)-1) 0 := by
    intro j hj _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true (h.short hj)]
    exact ⟨rfl, by simp⟩
  apply h.walks (r := []) (xs := ids) rfl hcap h.budget
  rw [h.size]
  have hp := h.positive
  rw [h.size] at hp
  unfold stage beginAt startIds at hh
  cases he : arity q c with
  | zero => omega
  | succ n =>
    rw [walk]
    simp only [he,Nat.succ_sub_one] at hh
    simpa only [force_val,Nat.zero_shiftRight,Nat.zero_or] using hh

end Chroma.HighMark.Seek
end

/- DivideTsSide -/
section
namespace Chroma.Divide.TS
open Finset Oct Short.Forest

variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {f g : ℕ → V} {k i j a b : ℕ} {x y : V}

/-- One real attachment from a pin of the region. -/
structure Exit (G : Frame V) (k : ℕ) (f : ℕ → V) (i : ℕ) (x : V) : Prop where
  idx : i < (pins (sheet k).rows).length
  edge : f ((pins (sheet k).rows).getD i 0) ∈ G.nb x

theorem Exit.separate (d : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hb : Bad G A) (hm : G.cross A = 4) (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) (l : Exit G k f i x) (r : Exit G k f j y) : i ≠ j := by
  rintro rfl
  exact ne (card_le_one.mp (d.take_four p hk hb hm (Route.pin_index l.idx))
    _ (mem_inter.mpr ⟨G.symm l.edge,hx⟩) _ (mem_inter.mpr ⟨G.symm r.edge,hy⟩))

theorem Exit.digit (d : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hb : Bad G A) (hm : G.cross A = 4) (hx : x ∈ A) (l : Exit G k f i x) :
    Fiber.val (code G (sheet k).rows f A) i = 1 := by
  rw [d.digit_code p hk l.idx]
  exact Nat.le_antisymm (d.take_four p hk hb hm (Route.pin_index l.idx))
    (card_pos.mpr ⟨x,mem_inter.mpr ⟨G.symm l.edge,hx⟩⟩)

structure Display (G : Frame V) (k : ℕ) (f : ℕ → V) (A : Finset V)
    (g : ℕ → V) (i j a b : ℕ) : Prop where
  model : (G.restrict A).Copy w4_0 g
  order₀ : i < j
  order₁ : a < b
  first : Exit G k f i (g 0)
  second : Exit G k f j (g 0)
  left : Exit G k f a (g 1)
  right : Exit G k f b (g 2)

theorem inside (m : (G.restrict A).Copy w4_0 g) (ht : i < 4) : g i ∈ A :=
  (mem_inter.mp (m.verts (mem_image_of_mem _ (mem_range.mpr ht)))).2

theorem different (m : (G.restrict A).Copy w4_0 g) (hi : i < 4) (hj : j < 4)
    (hne : i ≠ j) : g i ≠ g j :=
  fun e => hne (m.inj (mem_range.mpr hi) (mem_range.mpr hj) e)

private theorem model (d : Part G S A) (p : Region G k S f)
    (hb : Bad G A) (hm : G.cross A = 4) : ∃ g, (G.restrict A).Models w4_0 g := by
  have proper : A ⊂ G.verts := by
    have := d.card_four p hb hm
    have := p.stage.many
    exact ⟨d.sub.trans sdiff_subset,fun h => by have := card_le_card h; omega⟩
  have count : (G.restrict A).holes = 4 := by
    rw [G.holes_restrict proper.1,p.stage.cubic.boundary proper.1,hm]
  obtain ⟨W,hW,g,m⟩ := p.stage.toHigh.forests (no4 := true) proper hb.1 hb.2
    (by rw [count]; decide) (fun _ => p.stage.four_free)
  rw [count] at hW
  change W ∈ [w4_0] at hW
  rw [List.mem_singleton.mp hW] at m
  exact ⟨g,m⟩

private theorem slot (d : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hx : x ∈ A) (hy : y ∈ G.nb x \ A) :
    ∃ i < (pins (sheet k).rows).length, f ((pins (sheet k).rows).getD i 0) = y := by
  obtain ⟨h,e⟩ := mem_sdiff.mp hy
  obtain ⟨r,hr,rfl⟩ := d.pin_exit p hk hx h e
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨i,hi,congrArg f (List.getD_eq_getElem _ _ hi)⟩

private theorem pair (d : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hx : x ∈ A) (size : (G.nb x \ A).card = 2) :
    ∃ i j, i < j ∧ Exit G k f i x ∧ Exit G k f j x := by
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp size
  have hy : y ∈ G.nb x \ A := by rw [e]; exact mem_insert_self ..
  have hz : z ∈ G.nb x \ A := by rw [e]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨i,hi,ey⟩ := slot d p hk hx hy
  obtain ⟨j,hj,ez⟩ := slot d p hk hx hz
  have yi : Exit G k f i x := ⟨hi,ey.symm ▸ (mem_sdiff.mp hy).1⟩
  have zj : Exit G k f j x := ⟨hj,ez.symm ▸ (mem_sdiff.mp hz).1⟩
  have nij : i ≠ j := by rintro rfl; exact ne (ey.symm.trans ez)
  exact (lt_or_gt_of_ne nij).elim (fun h => ⟨i,j,h,yi,zj⟩) (fun h => ⟨j,i,h,zj,yi⟩)

private theorem single (d : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hx : x ∈ A) (size : (G.nb x \ A).card = 1) : ∃ i, Exit G k f i x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb x \ A).card by omega)
  obtain ⟨i,hi,ey⟩ := slot d p hk hx hy
  exact ⟨i,hi,ey.symm ▸ (mem_sdiff.mp hy).1⟩

theorem display (d : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hb : Bad G A) (hm : G.cross A = 4) :
    ∃ g i j a b, Display G k f A g i j a b := by
  obtain ⟨g,m⟩ := model d p hb hm
  have wf : WellFormed w4_0 := by unfold WellFormed; decide
  have out := fun i hi => OS.outside_card p.stage.cubic m wf (i := i) hi
  obtain ⟨i,j,ij,e₁,e₂⟩ := pair d p hk (m.on_shore (i := 0) (by decide))
    ((out 0 (by decide)).trans (by decide))
  obtain ⟨a,e₃⟩ := single d p hk (m.on_shore (i := 1) (by decide))
    ((out 1 (by decide)).trans (by decide))
  obtain ⟨b,e₄⟩ := single d p hk (m.on_shore (i := 2) (by decide))
    ((out 2 (by decide)).trans (by decide))
  have ne := Exit.separate d p hk hb hm (m.on_shore (by decide : 1 < w4_0.length))
    (m.on_shore (by decide : 2 < w4_0.length))
    (different m.copy (by decide) (by decide) (by decide)) e₃ e₄
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨g,i,j,a,b,m.copy,ij,lt,e₁,e₂,e₃,e₄⟩
  have swapped := Reject.fits_sound (S := w4_0) (w := [0,2,1,3]) m.copy (by decide)
  exact ⟨_,i,j,b,a,swapped,ij,gt,e₁,e₂,e₄,e₃⟩

end Chroma.Divide.TS
end

/- DivideTs -/
section
namespace Chroma.Divide
open Finset Oct

namespace TS

theorem obstruction {k i j a b x : ℕ} (hk : k < 79)
    (hi : i < j) (hj : j < (pins (sheet k).rows).length)
    (ha : a < b) (hb : b < (pins (sheet k).rows).length)
    (hs : SplitPath k i j 2 = true) (hp : possible k i j a b = true)
    (h : x ∈ tsBan k) (hx : occupied i j a b x = true) :
    ∃ w, reject (target (sheet k).rows i j a b) k w = true := by
  have ht := List.all_eq_true.mp tests k (List.mem_range.mpr hk)
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨he,ht⟩ := ht
  have h₁ := (everyIndex_iff _ _).mp ((everyIndex_iff _ _).mp ht j hj) i hi
  rw [ite_eq_left hs] at h₁
  have h₂ := (everyIndex_iff _ _).mp ((everyIndex_iff _ _).mp h₁ b hb) a ha
  have used := List.any_eq_true.mpr (show ∃ t ∈ tsBan k, occupied i j a b t = true from
    ⟨x,h,hx⟩)
  rw [ite_eq_left hp,used,Bool.not_true,Bool.or_false] at h₂
  obtain ⟨z,hz,m⟩ := List.any_eq_true.mp h₂
  have good := List.all_eq_true.mp he z hz
  simp only [stands,Bool.and_eq_true,beq_iff_eq] at m
  rw [valid,m.1.1.1,m.1.1.2,m.1.2,m.2] at good
  exact ⟨_,good⟩

variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {f g : ℕ → V} {k i j a b : ℕ}

namespace Display
open Short.Forest

theorem copy (h : Display G k f A g i j a b) (d : Part G S A) (p : Region G k S f) :
    ∃ v, G.Copy (target (sheet k).rows i j a b) v := by
  refine ⟨_,copy_joinRows (chartWF p.index) p.chart.copy.lift_restrict
    h.model.lift_restrict ?_ ?_⟩
  · intro x hx y hy eq
    exact (mem_sdiff.mp (d.sub (inside h.model hy))).2 (eq ▸ p.chart.on_shore hx)
  intro l hl
  simp only [ties,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact ⟨pin_lt (Route.pin_index h.first.idx),G.symm h.first.edge⟩
  · exact ⟨pin_lt (Route.pin_index h.second.idx),G.symm h.second.edge⟩
  · exact ⟨pin_lt (Route.pin_index h.left.idx),G.symm h.left.edge⟩
  exact ⟨pin_lt (Route.pin_index h.right.idx),G.symm h.right.edge⟩

theorem loads (h : Display G k f A g i j a b) (d : Part G S A) (p : Region G k S f)
    (hk : k < 79) (hb : Bad G A) (hm : G.cross A = 4) :
    occupied i j a b (code G (sheet k).rows f A) = true := by
  simp only [occupied,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨Exit.digit d p hk hb hm (inside h.model (by decide : 0 < 4)) h.first,
      Exit.digit d p hk hb hm (inside h.model (by decide : 0 < 4)) h.second⟩,
      Exit.digit d p hk hb hm (inside h.model (by decide : 1 < 4)) h.left⟩,
      Exit.digit d p hk hb hm (inside h.model (by decide : 2 < 4)) h.right⟩

theorem geometry (h : Display G k f A g i j a b) (d : Part G S A) (p : Region G k S f)
    (hk : k < 79) (hb : Bad G A) (hm : G.cross A = 4) :
    SplitPath k i j 2 = true ∧ possible k i j a b = true := by
  have step {r s x y n : ℕ} (l : Exit G k f r (g x)) (m : Exit G k f s (g y))
      (q : List ℕ) (ht : track w4_0 x y n q = true) :
      SplitPath k r s (n+2) = true :=
    split_path p hk l.idx m.idx l.edge m.edge (track_sound d h.model ht)
  have cross {r : ℕ} (l : Exit G k f r (g 0)) :
      across k r a = true ∧ across k r b = true := by
    have sep {x s : ℕ} (hx : x < 4) (nx : 0 ≠ x) (m : Exit G k f s (g x)) : r ≠ s :=
      Exit.separate d p hk hb hm (inside h.model (by decide : 0 < 4)) (inside h.model hx)
        (different h.model (by decide) hx nx) l m
    simp only [across,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨⟨sep (by decide : 1 < 4) (by decide) h.left,
        step (n := 2) l h.left [0,3,1] (by decide)⟩,
        step (n := 3) l h.left [0,3,2,1] (by decide)⟩,
      ⟨⟨sep (by decide : 2 < 4) (by decide) h.right,
        step (n := 2) l h.right [0,3,2] (by decide)⟩,
        step (n := 3) l h.right [0,3,1,2] (by decide)⟩⟩
  simp only [possible,Bool.and_eq_true]
  exact ⟨step (n := 0) h.first h.second [0] (by decide),
    ⟨⟨⟨⟨⟨step (n := 1) h.left h.right [1,2] (by decide),
      step (n := 2) h.left h.right [1,3,2] (by decide)⟩,
    (cross h.first).1⟩,(cross h.first).2⟩,(cross h.second).1⟩,(cross h.second).2⟩⟩

end Display
end TS

/-- A four-mark bad side must realize a triangle and a singleton.
All choices of the two pins at the singleton have been tested. -/
theorem Part.not_tsBan {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {f : ℕ → V} {k : ℕ} (p : Region G k S f) (hk : k < 79)
    (d : Part G S A) (hb : Bad G A) (hm : G.cross A = 4) :
    code G (sheet k).rows f A ∉ tsBan k := by
  intro bad
  obtain ⟨g,i,j,a,b,h⟩ := TS.display d p hk hb hm
  obtain ⟨hs,hp⟩ := h.geometry d p hk hb hm
  obtain ⟨w,hw⟩ := TS.obstruction hk h.order₀ h.second.idx h.order₁ h.right.idx hs hp
    bad (h.loads d p hk hb hm)
  obtain ⟨v,c⟩ := h.copy d p
  exact reject_sound p.stage p.prior hw v c

end Chroma.Divide
end

/- HighClosedDef -/
section
/-! The two finite closure statements for rooted branches and central blocks. -/
namespace Chroma.HighMark

def SubClosed (k : ℕ) : Prop :=
  ∀ {q : ℕ} {ids : List ℕ}, q % 2 = 1 →
    ids.length = arity q false →
    (∀ i ∈ ids, i < (book k).length) →
    (∀ i ∈ ids, q = 1 ∨ q = 3 → (child k i).q ≠ q) →
    (q = 1 → (ids.filter (fun i => (child k i).q == 0)).Nodup) →
    2 * mass k ids ≤ cap k →
    ids.reverse ≤ ids →
    CleanSlots k q false ids →
    result k q false ids ∈ book k

def CenterClosed (k : ℕ) : Prop :=
  ∀ {q : ℕ} {ids : List ℕ}, q % 2 = 1 →
    ids.length = arity q true →
    (∀ i ∈ ids, i < (book k).length) →
    (∀ i ∈ ids, q = 1 ∨ q = 3 → (child k i).q ≠ q) →
    (q = 1 → (ids.filter (fun i => (child k i).q == 0)).Nodup) →
    mass k ids ≤ cap k →
    (∀ i ∈ ids, 2 * (child k i).weight ≤ mass k ids) →
    (∀ j < ids.length, ids.rotate j ≤ ids ∧ (ids.rotate j).reverse ≤ ids) →
    CleanSlots k q true ids →
    result k q true ids ∈ mainBook k

end Chroma.HighMark
end
