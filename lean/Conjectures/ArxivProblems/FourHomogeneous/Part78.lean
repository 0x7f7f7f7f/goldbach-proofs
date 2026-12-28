import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part57
import Conjectures.ArxivProblems.FourHomogeneous.Part58
import Conjectures.ArxivProblems.FourHomogeneous.Part64
import Conjectures.ArxivProblems.FourHomogeneous.Part65
import Conjectures.ArxivProblems.FourHomogeneous.Part68
import Conjectures.ArxivProblems.FourHomogeneous.Part70
import Conjectures.ArxivProblems.FourHomogeneous.Part71
import Conjectures.ArxivProblems.FourHomogeneous.Part72
import Conjectures.ArxivProblems.FourHomogeneous.Part73
import Conjectures.ArxivProblems.FourHomogeneous.Part74
import Conjectures.ArxivProblems.FourHomogeneous.Part75

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- DivideDrawLate -/
section
namespace Chroma.Divide.Draw

theorem checked_57 : (List.range' 57 10).all check = true := by decide +kernel

theorem checked_67 : (List.range' 67 4).all check = true := by decide +kernel

theorem checked_71 : (List.range' 71 8).all check = true := by decide +kernel

end Chroma.Divide.Draw
end

/- DivideDrawEarly -/
section
namespace Chroma.Divide.Draw

theorem checked_0 : (List.range' 0 35).all check = true := by decide +kernel

theorem checked_35 : (List.range' 35 13).all check = true := by decide +kernel

end Chroma.Divide.Draw
end

/- DivideDrawSound -/
section
namespace Chroma.Divide.Draw
open Oct Oct.Coarse

private theorem each_sound {m i : ℕ} {F : ℕ → Bool}
    (hi : i < 8) (hm : m.testBit i = true) (ok : each m F = true) : F i = true := by
  have nz (n j : ℕ) (hj : j < 4) (h : n.testBit j = true) : n % 16 ≠ 0 := by
    intro hz
    have e : (n % (2^4)).testBit j = true := by
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hj,h⟩
    rw [show 2^4 = (16:ℕ) by decide,hz,Nat.zero_testBit] at e
    contradiction
  simp only [each,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  by_cases low : i < 4
  · have h := ok.1.resolve_left (nz _ _ low hm)
    interval_cases i <;> simp only [hm,Bool.true_eq_false,false_or] at h <;>
      first | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2 | exact h.2
  have l : i-4 < 4 := by omega
  have hit : (m >>> 4).testBit (i-4) = true := by
    rw [Nat.testBit_shiftRight,show 4+(i-4)=i by omega,hm]
  have h := ok.2.resolve_left (nz _ _ l hit)
  have h4 : 4 ≤ i := by omega
  interval_cases i <;> simp only [hm,Bool.true_eq_false,false_or] at h <;>
      first | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2 | exact h.2

variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V} {f : ℕ → V}
    {k s x : ℕ} {I : List ℕ} {bad : Bool}

private theorem visit_sound (w : Wiring G k f A s I)
    (pn : (pins (sheet k).rows).length ≤ 8) {ban : ℕ → ℕ → ℕ}
    (kept : ∀ a b, a < b → b < I.length →
      (ban a (I.getD a 0)).testBit (8*b+I.getD b 0) = false)
    {accept : List ℕ → Bool} {acc rest : List ℕ} {c : Free} {mask : ℕ}
    (eq : I = acc.reverse ++ rest) (fr : FreeFor c rest)
    (allowed : ∀ b, acc.length ≤ b → b < I.length →
      mask.testBit (8*b + I.getD b 0) = false)
    (ok : visitBy ban accept rest.length acc.length acc c mask = true) :
    accept I = true := by
  induction rest generalizing acc c mask with
  | nil =>
    rw [List.append_nil] at eq
    rw [eq]
    exact ok
  | cons i rest ih =>
    have ha : acc.length < I.length := by
      simp only [eq,List.length_append,List.length_reverse,List.length_cons]
      omega
    have u : I.getD acc.length 0 = i := by
      rw [eq,List.getD_append_right _ _ _ _ (by simp),List.length_reverse,Nat.sub_self]
      rfl
    have hi : i < 8 := u ▸ (w.pin ha).trans_le pn
    have cap := (fr i).2.1 (Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_cons_self ..)))
    have clear := allowed acc.length le_rfl ha
    rw [u] at clear
    have live : (c.1 &&& ((mask >>> (8*acc.length)) ^^^ 255)).testBit i = true := by
      have bit : Nat.testBit 255 i = true := by interval_cases i <;> decide
      rw [Nat.testBit_and,cap,Nat.testBit_xor,Nat.testBit_shiftRight,clear,bit]
      rfl
    rw [List.length_cons,visitBy] at ok
    have now := each_sound hi live ok
    have spend_ok := (spend_for fr (l := [i]) (t := rest) (List.Perm.refl _) (by simp)).2
    refine ih (acc := i::acc) ?_ spend_ok ?_ now
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using eq
    intro b hab hb
    rw [List.length_cons] at hab
    rw [Nat.testBit_or,allowed _ (by omega) hb,← u,
      kept _ _ (Nat.lt_of_succ_le hab) hb]
    rfl

theorem Wiring.visit_sound (w : Wiring G k f A s I) (p : Region G k S f)
    (hk : k < 79) (ap : Part G S A) (pn : (pins (sheet k).rows).length ≤ 8)
    {c : Free} {accept : List ℕ → Bool} (fr : FreeFor c I)
    (ok : visit k s accept I.length 0 [] c 0 = true) : accept I = true :=
  Draw.visit_sound w pn (ban := block k s)
    (fun _ _ hab hb => w.unblocked p hk ap hab hb ((w.pin hb).trans_le pn))
    (acc := []) (rest := I) rfl fr
    (fun _ _ _ => Nat.zero_testBit _) ok

private theorem load_count (k x i : ℕ) :
    (load k x).count i = if i < (pins (sheet k).rows).length then Fiber.val x i else 0 := by
  unfold load
  generalize (pins (sheet k).rows).length = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.count_append,ih]
    by_cases h : i = n
    · subst i; simp
    have e : (List.replicate (Fiber.val x n) n).count i = 0 :=
      List.count_eq_zero_of_not_mem (by simp [h])
    rw [e,Nat.add_zero]
    split <;> split <;> omega

theorem load_size (p : Region G k S f) (hk : k < 79) (ap : Part G S A) :
    (load k (code G (sheet k).rows f A)).length = G.cross A := by
  rw [← ap.sum_code p hk,load,List.length_flatMap]
  simp only [List.length_replicate]
  have h := List.map_congr_left (l := List.range (pins (sheet k).rows).length)
    (f := fun i => Fiber.val (code G (sheet k).rows f A) i)
    (g := fun i => take G f A ((pins (sheet k).rows).getD i 0))
    (fun _ hi => ap.digit_code p hk (List.mem_range.mp hi))
  rw [h]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getD_eq_getElem _ _
    (by simpa using hi')]

theorem Wiring.close_of_job (w : Wiring G k f A s I)
    (p : Region G k S f) (hk : k < 79) (ap : Part G S A)
    (pn : (pins (sheet k).rows).length ≤ 8)
    (c : canonical s I = true)
    (ok : job k (code G (sheet k).rows f A) bad = true) : close k s I bad = true := by
  let L := load k (code G (sheet k).rows f A)
  have perm : L.Perm I := by
    apply List.perm_iff_count.mpr
    intro i
    unfold L
    rw [load_count]
    split
    · rename_i hi
      rw [w.count i hi,ap.digit_code p hk hi]
    rename_i he
    exact (List.count_eq_zero_of_not_mem (fun hm => he (w.valid i hm))).symm
  have cc := initial_for L (fun j => by
    unfold L
    rw [load_count]
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega)
  have eq : (ports s).length = L.length := w.len.symm.trans perm.length_eq.symm
  have mem := in_catalog w.sid
  rw [eq] at mem
  rw [job,Bool.and_eq_true] at ok
  have yes := List.all_eq_true.mp ok.2 _ mem
  change visitBy (fast k s) (fun J => close k s J bad) L.length 0 [] (initial L) 0 = true at yes
  rw [perm.length_eq] at yes
  exact Draw.visit_sound w pn (ban := fast k s)
    (fun _ _ hab hb => w.fast_clear p hk ap pn c hab hb)
    (acc := []) (rest := I) rfl (freeFor_perm perm cc) (fun _ _ _ => Nat.zero_testBit _) yes

end Chroma.Divide.Draw
end

/- OctSatelliteSound -/
section
/-! Transfer the checked one- and two-component instructions to induced
subgraphs. No claim of exhaustiveness of any supplied symmetry list is
needed. At each component we normalize one actual wiring. -/
namespace Chroma.Divide.Satellite
open Oct Oct.Coarse Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S A B T : Finset V}
    {k m : ℕ} {f v : ℕ → V} {x y : Label} {g pool : List Label} {allow : Bool}

abbrev Installed (G : Frame V) (k : ℕ) (f : ℕ → V) (A : Finset V) (x : Label) :=
  Draw.Wiring G k f A x.1 x.2

abbrev Status (G : Frame V) (T : Finset V) :=
  Good G (G.verts \ T) ∨ Bad G (G.verts \ T)

private theorem test_out (p : Region G k S f) (ht : T ⊆ G.verts)
    (e : (G.restrict T).Models (DPacket.rows k g) v) (h : test k g allow = true)
    (status : allow = true → Status G T) : False := by
  simp only [test] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rcases status h.1.1 with good|bad
    · exact DPacket.out (bad := false) p.stage ht h.1.2 e good
    exact DPacket.out (bad := true) p.stage ht h.2 e bad
  exact reject_sound p.stage p.prior h _ e.copy.lift_restrict

theorem one (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    (w : Installed G k f A x) (h : test k [x] allow = true)
    (status : allow = true → Status G (S ∪ A)) : False := by
  obtain ⟨v,e⟩ := w.models p hk a
  exact test_out (g := [x]) p (union_subset p.sub (a.sub.trans sdiff_subset)) e h status

theorem two (p : Region G k S f) (hk : k < 79) (a : Part G S A) (b : Part G S B)
    (hd : Disjoint A B) (w : Installed G k f A x) (z : Installed G k f B y)
    (h : test k [x,y] allow = true)
    (status : allow = true → Status G (S ∪ (A ∪ B))) : False := by
  obtain ⟨v,e⟩ := w.models₂ p hk a b hd z
  refine test_out (g := [x,y]) p (union_subset (union_subset p.sub (a.sub.trans sdiff_subset))
    (b.sub.trans sdiff_subset)) e h ?_
  rw [union_assoc]
  exact status

theorem fits (p : Region G k S f) (hk : k < 79) (a : Part G S A) (b : Part G S B)
    (hd : Disjoint A B) (w : Installed G k f A x) (z : Installed G k f B y) :
    compatible k x y = true := by
  apply List.all_eq_true.mpr
  intro i hi
  by_cases hj : i ∈ y.2
  · have he := w.valid i hi
    have cap := w.cap z p a b hd i he
    have hl := pin_lt (Route.pin_index he)
    rw [(row_degree hk hl).2] at cap
    have := List.count_pos_iff.mpr hi
    have := List.count_pos_iff.mpr hj
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_eq,List.getD_eq_getElem?_getD]
    omega
  simp [hj]

/-- For a bad component with at most five exits, each receiving pin is
used at most once. This puts a wiring into the one-copy search. -/
theorem scan_sound {goal : Label → Bool}
    (p : Region G k S f) (hk : k < 79) (pn : (pins (sheet k).rows).length ≤ 8)
    (a : Part G S A) (bad : Bad G A) (hm : G.cross A = m) (lim : m ≤ 5)
    (h : scan k m goal = true) : ∃ x, Installed G k f A x ∧ goal x = true := by
  obtain ⟨s,sid,v,n⟩ := Draw.model_shape p a bad (a.lower p hk) (by omega)
  obtain ⟨I,w⟩ := Draw.wired_from_model p hk a sid n
  obtain ⟨J,u,can⟩ := w.normalize
  have nd := u.nodup_small p hk a bad (by omega)
  have fr : FreeFor (available k) J := by
    intro j
    have h1 := List.nodup_iff_count_le_one.mp nd j
    refine ⟨by omega,fun h2 => Reject.mark_spec.mpr ?_,by omega⟩
    exact List.mem_range.mpr (u.valid _ (List.count_pos_iff.mp h2))
  have len : (Draw.ports s).length = m := u.size.trans hm
  have hs : s ∈ Draw.catalog m := by rw [← len]; exact Draw.in_catalog sid
  have ok := List.all_eq_true.mp h s hs
  have jl := u.len.trans len
  rw [← jl] at ok
  have pass := u.visit_sound p hk a pn fr ok
  refine ⟨(s,J),u,?_⟩
  simpa only [can,Bool.not_true,Bool.false_or] using pass

theorem cover_sound (p : Region G k S f) (hk : k < 79) (pn : (pins (sheet k).rows).length ≤ 8)
    (a : Part G S A) (bad : Bad G A) (hm : G.cross A = m) (lim : m ≤ 5)
    (h : cover k m pool = true) : ∃ x ∈ pool, Installed G k f A x := by
  obtain ⟨x,w,hx⟩ := scan_sound p hk pn a bad hm lim h
  rw [Bool.or_eq_true] at hx
  rcases hx with hu|hu
  · exact ⟨x,List.contains_iff_mem.mp hu,w⟩
  exact (one p hk a w hu (by simp)).elim

theorem pairs_out (p : Region G k S f) (hk : k < 79) (a : Part G S A) (b : Part G S B)
    (hd : Disjoint A B) (w : Installed G k f A x) (z : Installed G k f B y)
    (hx : x ∈ pool) (hy : y ∈ pool) (h : pairs k pool allow = true)
    (status : allow = true → Status G (S ∪ (A ∪ B))) : False := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
  simp only [fits p hk a b hd w z,Bool.not_true,Bool.false_or,Bool.or_eq_true] at e
  rcases e with h|h
  · exact two p hk a b hd w z h status
  exact two p hk b a hd.symm z w h (by rw [union_comm B A]; exact status)

theorem mixed_out (p : Region G k S f) (hk : k < 79) (pn : (pins (sheet k).rows).length ≤ 8)
    (a : Part G S A) (b : Part G S B) (hd : Disjoint A B)
    (w : Installed G k f A x) (hx : x ∈ triples k) (bad : Bad G B)
    (hm : G.cross B = m) (lim : m ≤ 5) (h : mixed k m = true) : False := by
  obtain ⟨y,z,hy⟩ := scan_sound p hk pn b bad hm lim h
  have e := List.all_eq_true.mp hy _ hx
  simp only [fits p hk a b hd w z,Bool.not_true,Bool.false_or] at e
  exact two p hk a b hd w z e (by simp)

end Chroma.Divide.Satellite
end

/- DivideDrawTests -/
section
namespace Chroma.Divide.Draw

theorem check_all : (List.range 79).all check = true := by
  have parts : List.range 79 =
      List.range' 0 35 ++
      List.range' 35 13 ++
      List.range' 48 7 ++
      List.range' 55 2 ++
      List.range' 57 10 ++
      List.range' 67 4 ++
      List.range' 71 8 := by decide +kernel
  rw [parts]
  simp only [List.all_append,checked_0,checked_35,checked_48,checked_55,checked_57,checked_67,checked_71,Bool.and_true]

end Chroma.Divide.Draw
end

/- DivideAttach -/
section
namespace Chroma.Divide
open Oct Finset Draw

variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
  {k : ℕ} {f : ℕ → V} {bad : Bool}

private theorem rest_eq (p : Sides G k S f A B) : G.verts \ (S ∪ A) = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    have h : x ∈ G.verts \ S :=
      mem_sdiff.mpr ⟨hx,fun h => he (mem_union_left _ h)⟩
    rw [← p.cover] at h
    exact (mem_union.mp h).resolve_left (fun h => he (mem_union_right _ h))
  intro hx
  obtain ⟨v,hs⟩ := mem_sdiff.mp (p.right.sub hx)
  exact mem_sdiff.mpr ⟨v,fun h => (mem_union.mp h).elim hs
    (fun ha => disjoint_left.mp p.apart ha hx)⟩

private theorem checked_load {x : ℕ} (hk : k < 79) (hit : (x,bad) ∈ drawn k) :
    (pins (sheet k).rows).length ≤ 8 ∧ job k x bad = true ∧
      (load k x).length ≤ 8 := by
  have table := List.all_eq_true.mp Draw.check_all k (List.mem_range.mpr hk)
  rw [Draw.check,Bool.and_eq_true,decide_eq_true_eq] at table
  have ok : job k x bad = true := List.all_eq_true.mp table.2 (x,bad) hit
  refine ⟨table.1,ok,?_⟩
  rw [job,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1

private theorem finish_choice {s : ℕ} {I : List ℕ} (y : ℕ)
    (canon : canonical s I = true)
    (fin : (!canonical s I ||
      if y % 256 == 0 then reject (Draw.rows k s I) k (Draw.decode 17 (y >>> 8))
      else dpacketHit (y-1) k s I bad) = true) :
    (∃ z, reject (Draw.rows k s I) k z = true) ∨
      ∃ id, dpacketHit id k s I bad = true := by
  rw [canon,Bool.not_true,Bool.false_or] at fin
  by_cases h : y % 256 == 0
  · rw [ite_eq_left h] at fin
    exact .inl ⟨Draw.decode 17 (y >>> 8),fin⟩
  rw [ite_eq_right h] at fin
  exact .inr ⟨y - 1,fin⟩

/-- Each remaining load of a bad group forces a small model. After
normalization its actual wiring either exhibits a forbidden subgraph or
admits a packet for the specified status of the entire complement. -/
theorem Sides.not_drawn (p : Sides G k S f A B) (hk : k < 79)
    (status : if bad then Bad G B else Good G B) :
    (code G (sheet k).rows f A,bad) ∉ drawn k := by
  intro hit
  obtain ⟨pn,ok,hn⟩ := checked_load hk hit
  have bound := (load_size p.toRegion hk p.left).symm.le.trans hn
  obtain ⟨s,I,w⟩ := wired p.toRegion hk p.left p.badA p.sizeA bound
  obtain ⟨J,u,canon⟩ := w.normalize
  have fin := u.close_of_job (bad := bad) p.toRegion hk p.left pn canon ok
  obtain ⟨v,m⟩ := u.models p.toRegion hk p.left
  rcases finish_choice (k := k) (bad := bad) (Draw.hint k s J) canon fin with
    ⟨y,hy⟩|⟨id,hid⟩
  · exact reject_sound (R := Draw.rows k s J) (w := y) p.stage p.prior hy v
      m.copy.lift_restrict
  have st : if bad then Bad G (G.verts \ (S ∪ A)) else Good G (G.verts \ (S ∪ A)) := by
    rwa [rest_eq p]
  exact dpacket_out (id := id) (k := k) (s := s) (I := J) (bad := bad)
    p.stage (union_subset p.sub (p.left.sub.trans sdiff_subset)) hid m st

end Chroma.Divide
end

/- DivideCommon -/
section
namespace Chroma.Divide
open Finset Oct Oct.Fiber

variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V} {f : ℕ → V}
    {k r t M : ℕ}

theorem within_profile (p : Region G k S f) (hr : r ∈ pins (sheet k).rows)
    (h : profileMask k r t = some M) :
    Within (slots (sheet k).rows r).length M (Fail G S (sheet k).rows f r t) := by
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨Coarse.tones_bound _ _ _ _ _ _,
    profile_mem_mask p.index h _ (hc.blocked p (pin_lt hr))⟩

def clash (k r : ℕ) : Prop :=
  let R := (sheet k).rows
  ∀ i < (slots R r).length,
    (sameMask k r (slots R r).length).testBit i = true ∨
    ∃ x < (pins R).length, ∃ y < (pins R).length,
      (pins R).getD x 0 = r ∧ (pins R).getD y 0 = (slots R r).getD i 0 ∧
      SplitPath k x y 2 = false

private theorem clash_all (k r : ℕ) : clash k r := by
  by_cases p : k = 70 ∧ r = 4 ∨ k = 72 ∧ r = 1 ∨ k = 73 ∧ r = 10
  · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold clash <;> dsimp only <;> decide +kernel
  intro i hi
  left
  simp only [sameMask,ite_eq_right (show ¬(k=70 ∧ r=4) from fun h => p (.inl h)),
    ite_eq_right (show ¬(k=72 ∧ r=1) from fun h => p (.inr (.inl h))),
    ite_eq_right (show ¬(k=73 ∧ r=10) from fun h => p (.inr (.inr h))),
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hi

theorem Sides.allowed (s : Sides G k S f A B) (hk : k < 79) (r : ℕ) :
    ∀ i < (slots (sheet k).rows r).length, ∀ z ∈ G.nb (f r) ∩ A,
      z ∈ G.nb (Coarse.face (sheet k).rows r f i) →
      (sameMask k r (slots (sheet k).rows r).length).testBit i = true := by
  intro i hi z hz e
  rcases clash_all k r i hi with h|⟨l,hl,m,hm,h₁,h₂,no⟩
  · exact h
  have path : G.TrailIn (G.verts \ S) z z 0 :=
    ⟨fun _ => z,rfl,rfl,fun _ _ => s.left.sub (mem_inter.mp hz).2,
      by intros;omega,by intros;omega⟩
  have edge := G.symm (mem_inter.mp hz).1
  have edge' := G.symm e
  have yes := split_path s.toRegion hk hl hm (u := z) (v := z) (by rw [h₁]; exact edge)
    (by rw [h₂]; exact edge') path
  exact Bool.noConfusion (no.symm.trans yes)

end Chroma.Divide
end

/- DivideGate -/
section
namespace Chroma.Divide
open Finset Oct Oct.Fiber

variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V} {f : ℕ → V}
    {k r : ℕ} {bad : Bool}

def CanLeaf (G : Frame V) (k : ℕ) (S : Finset V) (f : ℕ → V) (A B : Finset V) : Prop :=
  ∀ r ∈ pins (sheet k).rows, (typed (sheet k).rows r).card = 1 → Good G B →
    take G f A r = 2 → take G f B r = 0 →
      (∃ c, Choice G S f r 2 c) ∨ (¬forceT k (G.cross A) ∧ ∃ c, Choice G S f r 3 c)

theorem Sides.numeric (s : Sides G k S f A B) (hk : k < 79)
    (status : (bad = false ∧ Good G B) ∨ (bad = true ∧ Bad G B))
    (leaf : CanLeaf G k S f A B) :
    NumericRoots k (take G f A) (take G f B) bad := by
  have good (hb : bad = false) := (status.resolve_right fun h => by simp [hb] at h).2
  constructor
  · intro r hr _ hb one off Y Z ey ez
    exact s.viable_edge hk hr one off (good hb) (s.allowed hk r)
      (within_profile s.toRegion hr ey) (within_profile s.toRegion hr ez)
  · intro r hr deg hb two off T H et eh J u b hn
    rcases leaf r hr deg (good hb) two off with ⟨c,hc⟩|⟨notF,c,hc⟩
    · left
      exact viable_t ⟨_,c,hc,rfl⟩ (within_profile s.toRegion hr et) (s.flat off)
    refine .inr ⟨?_,viable_h ⟨_,c,hc,rfl⟩ (within_profile s.toRegion hr eh) (s.flat off) hn⟩
    rwa [s.left.sum_code s.toRegion hk]
  intro r hr _ one two H et eh
  exact s.viable_cross hk hr one two status
    (within_profile s.toRegion hr et) (within_profile s.toRegion hr eh)

theorem Sides.contra (s : Sides G k S f A B) (hk : k < 79)
    (status : (bad = false ∧ Good G B) ∨ (bad = true ∧ Bad G B))
    (leaf : CanLeaf G k S f A B)
    (left : (code G (sheet k).rows f A,bad) ∉ drawn k)
    (right : Bad G B → (code G (sheet k).rows f B,true) ∉ drawn k) : False := by
  have isbad (hb : bad = true) : Bad G B :=
    (status.resolve_left fun h => by simp [hb] at h).2
  obtain ⟨ht,ha,hb⟩ := s.load_bounds hk bad isbad
    (s.left.not_tsBan s.toRegion hk s.badA) (s.right.not_tsBan s.toRegion hk) left right
  exact impossible hk ⟨ht,ha,hb,s.numeric hk status leaf⟩

end Chroma.Divide
end

/- HighJoinTags -/
section
/-! Label the actual branches of a flower by entries of the finite child table.
The first block survives the recursion as a witness for the two adjacency rules. -/
namespace Chroma.HighMark
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {x p : V} {k q a : ℕ} {f v z : ℕ → V} {c : Bool} {U : ℕ → Finset V}
  {e : Entry} {ids : List ℕ}

/-- The recursive claim includes the position and order of the first block. -/
def FirstBlock (G : Frame V) (B T : Finset V) (x : V) (q : ℕ) : Prop :=
  ∃ D, (G.restrict B).Block D ∧ D ⊆ T ∧ x ∈ D ∧ D.card = q

structure TwigWitness (G : Frame V) (k : ℕ) (f : ℕ → V) (B T : Finset V)
    (x : V) (e : Entry) : Prop where
  listed : e ∈ book k
  weight : e.weight = load (G.restrict B) T
  lives : Lives G k f T x e.form
  first : FirstBlock G B T x e.q

structure BranchTag (G : Frame V) (k : ℕ) (f : ℕ → V) (B T : Finset V)
    (x : V) (a : ℕ) : Prop where
  index : a < (book k).length
  weight : (child k a).weight = childCost (G.restrict B) T
  lives : Lives G k f T x (child k a).form
  direct : (child k a).q = 0 → f (child k a).form.pin = x
  first : (child k a).q ≠ 0 → FirstBlock G B T x (child k a).q

private theorem TwigWitness.tag (w : TwigWitness G k f B T x e) :
    ∃ a, BranchTag G k f B T x a := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp w.listed
  have h : child k i = e := (List.getD_eq_getElem _ _ hi).trans eq
  obtain ⟨D, _, sub, hx, n⟩ := w.first
  have ne : T ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,sub hx⟩
  have nz : e.q ≠ 0 := n ▸ (card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)).ne'
  refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
  · rw [h, childCost, ite_eq_right ne, w.weight]
  · rw [h]
    exact w.lives
  · rw [h]
    exact fun z => (nz z).elim
  · rw [h]
    exact fun _ => w.first

theorem Flower.core_card (d : Flower G S B T x p c q v z U) :
    ((range q).image v).card = q := by
  rcases d.circle with one | circ
  · rw [one, range_one, image_singleton, card_singleton]
  · rw [card_image_of_injOn circ.inj, card_range]

private theorem Flower.direct_tag (d : Flower G S B T x p c q v z U) (s : Site G k S f B)
    {i : ℕ} (hi : i < arity q c) (empty : U i = ∅) (on : z i ∈ S) :
    ∃ a, BranchTag G k f B (U i) (z i) a := by
  have pos := mem_image_of_mem v (mem_range.mpr (site_lt d.size hi))
  have inside := (mem_inter.mp (d.core.2.1 pos)).2
  obtain ⟨a, ha, j, _, eq, hit⟩ := s.board_book inside on (d.contact i hi)
  refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
  · rw [eq, childCost, ite_eq_left empty]
  · rw [eq]
    exact ⟨f, fun _ _ => rfl, s.chart.inj, fun _ h => (Nat.not_lt_zero _ h).elim, hit,
      fun _ h => (List.not_mem_nil h).elim⟩
  · rw [eq]
    exact fun _ => hit
  · rw [eq]
    exact fun h => (h rfl).elim

/-- A tag is attached to the actual outer endpoint. Relabelling only
permutes these endpoints and their domains. -/
structure Labelled (G : Frame V) (k : ℕ) (f : ℕ → V) (B : Finset V) (q : ℕ)
    (c : Bool) (z : ℕ → V) (U : ℕ → Finset V) (ids : List ℕ) : Prop where
  length : ids.length = arity q c
  letter : ∀ i < arity q c, BranchTag G k f B (U i) (z i) (ids.getD i 0)
  branch : c = false → ids.reverse ≤ ids
  center : c = true → ∀ j < ids.length, ids.rotate j ≤ ids ∧ (ids.rotate j).reverse ≤ ids

theorem Flower.label (d : Flower G S B T x p c q v z U) (s : Site G k S f B)
    (ih : ∀ D ⊂ T, ∀ r t, Little (G.restrict B) D r t → ∃ e, TwigWitness G k f B D r e) :
    ∃ v' z' U' ids, Flower G S B T x p c q v' z' U' ∧ Labelled G k f B q c z' U' ids := by
  have tags : ∀ i < arity q c, ∃ a, BranchTag G k f B (U i) (z i) a := by
    intro i hi
    rcases d.part i hi with ⟨empty, on⟩ | little
    · exact d.direct_tag s hi empty on
    obtain ⟨e, w⟩ := ih _ (d.smaller i hi) _ _ little
    exact w.tag
  choose! letters ok using tags
  let initial := (List.range (arity q c)).map letters
  have len : initial.length = arity q c := by simp [initial]
  obtain ⟨v', pi, ids, d', perm, size, place, left, right⟩ := d.relabel initial len
  have size' := size.trans len
  refine ⟨v', z ∘ pi, U ∘ pi, ids, d', size', ?_, left, right⟩
  intro i hi
  have hpi := mem_range.mp (perm.mapsTo (mem_range.mpr hi))
  rw [place i (by rw [size']; exact hi), List.getD_eq_getElem _ _ (show pi i < initial.length by
    rw [len]; exact hpi)]
  unfold initial
  rw [List.getElem_map, List.getElem_range]
  exact ok _ hpi

theorem Labelled.each (u : Labelled G k f B q c z U ids) (ha : a ∈ ids) :
    ∃ i < arity q c, BranchTag G k f B (U i) (z i) a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have lt := hi.trans_eq u.length
  exact ⟨i, lt, by rw [← List.getD_eq_getElem _ 0 hi]; exact u.letter i lt⟩

theorem Labelled.children (u : Labelled G k f B q c z U ids) (i : ℕ) (hi : i < arity q c) :
    valid (row k).length (child k (ids.getD i 0)).form ∧
      Lives G k f (U i) (z i) (child k (ids.getD i 0)).form :=
  ⟨book_valid (u.letter i hi).index, (u.letter i hi).lives⟩

theorem Labelled.allowed (u : Labelled G k f B q c z U ids) :
    ∀ a ∈ ids, a < (book k).length := by
  intro a ha
  obtain ⟨_, _, tag⟩ := u.each ha
  exact tag.index

theorem Labelled.adjacent (u : Labelled G k f B q c z U ids) (s : Site G k S f B)
    (d : Flower G S B T x p c q v z U) :
    ∀ a ∈ ids, q = 1 ∨ q = 3 → (child k a).q ≠ q := by
  intro a ha small same
  obtain ⟨i, hi, tag⟩ := u.each ha
  obtain ⟨D, block, sub, root, card⟩ :=
    tag.first (by rw [same]; have := d.size; omega)
  have in_core := mem_image_of_mem v (mem_range.mpr (site_lt d.size hi))
  have sep := (d.off i hi).symm.mono (Subset.refl _) sub
  apply s.stage.block_distinct s.strict.1 s.fault.1 s.fault.2 d.core block in_core root sep
    (d.contact i hi) (by rw [d.core_card]; exact small)
  rw [d.core_card, card, same]

end Chroma.HighMark
end

/- HighJoin -/
section
/-! Pass from the two finite closure statements to a complete induced
description of each small bad component of the high rows. -/
namespace Chroma.HighMark
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S B T : Finset V}
  {x p : V} {k q : ℕ} {f v z : ℕ → V} {c : Bool} {U : ℕ → Finset V}
  {ids : List ℕ}

namespace Labelled

private theorem expand (u : Labelled G k f B q c z U ids) :
    ids = (List.range (arity q c)).map (fun i => ids.getD i 0) := by
  apply List.ext_getElem (by simp [u.length])
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]

/-- Only the empty branches at a singleton have to be distinct as table entries.
This follows from the distinct outer endpoints of those incidences. -/
theorem direct_unique (u : Labelled G k f B q c z U ids)
    (d : Flower G S B T x p c q v z U) (one : q = 1) :
    (ids.filter (fun i => (child k i).q == 0)).Nodup := by
  rw [u.expand, List.filter_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj eq
  obtain ⟨hi, zi⟩ := List.mem_filter.mp hi
  obtain ⟨hj, zj⟩ := List.mem_filter.mp hj
  have li := List.mem_range.mp hi
  have lj := List.mem_range.mp hj
  have a := (u.letter i li).direct (beq_iff_eq.mp zi)
  have b := (u.letter j lj).direct (beq_iff_eq.mp zj)
  rw [eq] at a
  exact d.distinct one (mem_range.mpr li) (mem_range.mpr lj) (a.symm.trans b)

theorem mass_eq (u : Labelled G k f B q c z U ids) (d : Flower G S B T x p c q v z U) :
    mass k ids = load (G.restrict B) T := by
  rw [mass, u.expand, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, ← d.weight]
  exact sum_congr rfl fun i hi => (u.letter i (mem_range.mp hi)).weight

theorem lives (u : Labelled G k f B q c z U ids) (s : Site G k S f B)
    (d : Flower G S B T x p c q v z U) (sub : T ⊆ B) :
    Lives G k f T (v 0) (drawn k q c ids) := by
  rw [drawn, u.expand, List.map_map]
  exact d.grow s sub _ u.children

theorem half (u : Labelled G k f B q true z U ids) (s : Site G k S f B)
    (d : Flower G S B B x p true q v z U) :
    ∀ i ∈ ids, 2 * (child k i).weight ≤ mass k ids := by
  intro i hi
  obtain ⟨j, hj, tag⟩ := u.each hi
  rw [tag.weight, u.mass_eq d, s.load_eq, ← s.holes_eq]
  exact (d.cost_bounds s j hj).2

private theorem witness (u : Labelled G k f B q false z U ids)
    (s : Site G k S f B) (d : Flower G S B T x p false q v z U)
    (closed : SubClosed k) (h : Little (G.restrict B) T x p) :
    TwigWitness G k f B T x (result k q false ids) := by
  have sub : T ⊆ B := h.1.sub.trans inter_subset_right
  have weight := u.mass_eq d
  have bound : 2 * mass k ids ≤ cap k := by
    rw [weight]
    exact h.2.trans s.load_le
  have listed := closed d.odd u.length u.allowed (u.adjacent s d) (u.direct_unique d)
    bound (u.branch rfl) (d.clean_crop s sub u.length u.children)
  have live := u.lives s d sub
  have inside := mem_image_of_mem v (mem_range.mpr (show 0 < q from d.size))
  rw [d.root rfl] at live inside
  exact ⟨listed, weight, live, _, d.core, d.inside, inside, d.core_card⟩

end Labelled

/-- Induct on the number of vertices of the oriented shore, keeping the
root block available to check adjacency when this branch is used. -/
theorem Site.twig_witness (s : Site G k S f B) (closed : SubClosed k)
    (h : Little (G.restrict B) T x p) : ∃ e, TwigWitness G k f B T x e := by
  induction n : T.card using Nat.strong_induction_on generalizing T x p with
  | ind n ih =>
    obtain ⟨q, v, z, U, d⟩ := s.twig h
    have recurs : ∀ D ⊂ T, ∀ r t, Little (G.restrict B) D r t →
        ∃ e, TwigWitness G k f B D r e := by
      intro D ss r t child
      exact ih D.card (by rw [← n]; exact card_lt_card ss) child rfl
    obtain ⟨_, _, _, ids, a, u⟩ := d.label s recurs
    exact ⟨_, u.witness s a closed h⟩

/-- The two finite tables suffice. Admissibility of every window comes
from its actual drawing of the branch, also after a rotation or reflection. -/
theorem solved_of_closed (sub : SubClosed k) (center : CenterClosed k) :
    Solved G k S f := by
  intro B s
  obtain ⟨x, p, q, v, z, U, d⟩ := s.center
  obtain ⟨v', z', U', ids, a, u⟩ := d.label s (fun _ _ _ _ h => s.twig_witness sub h)
  have weight := (u.mass_eq a).trans s.load_eq
  have listed := center a.odd u.length u.allowed (u.adjacent s a) (u.direct_unique a)
    (weight.trans_le s.high) (u.half s a) (u.center rfl)
    (a.clean_crop s (Subset.refl B) u.length u.children)
  exact s.realize listed weight (u.lives s a (Subset.refl B))

end Chroma.HighMark
end
