import Conjectures.TriangleLogSaving.Rt01.Matrix
import Conjectures.TriangleLogSaving.Rq10.Geometry

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   Modified for the exchange of paths centered at 49 and 116 and a
   single obstruction involving five rows. The case split and the
   incidence of local solutions used here were computed anew. -/

namespace RTTrace
open RQTenRefine
open RQTenData (xindex yindex rowNo xlist ylist source target scope chosen clash Legal Cover selectY)
def allowed (σ : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, a < 971 → (atoms.get a).testBit i = true → chosen σ a

def merged (l : List ℕ) : ℕ := l.foldr (fun a r => atoms.get a ||| r) 0
def testGroup (idx pool : ℕ → ℕ) (ls : ℕ → List ℕ) (i : ℕ) : Bool :=
  let l := ls i
  merged l == pool i && l.all fun a => decide (a < 971) && idx a == i &&
    l.all fun b => b == a || clash a b && (atoms.get a &&& atoms.get b == 0)
def testAtom (a : ℕ) : Bool :=
  decide (source.get a < 171) && (base &&& atoms.get a == 2^a) &&
  (decide (xindex.get a < 91) && (xlist (xindex.get a)).contains a) &&
  (decide (yindex.get a < 91) && (ylist (yindex.get a)).contains a)
def testScope (r : ℕ) : Bool :=
  (List.range 91).all fun i => (scope r).contains i || rows.get r &&& xgroup.get i == 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testAtoms : (List.range 971).all testAtom = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testX : (List.range 91).all (testGroup xindex.get xgroup.get xlist) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testY : (List.range 91).all (testGroup yindex.get ygroup.get ylist) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testR : (List.range 73).all testScope = true := by decide +kernel

def Woven (σ : ℕ → ℕ) (r : ℕ) :=
  ∃ i, (rows.get r).testBit i = true ∧
    ∀ x ∈ scope r, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma facts {a : ℕ} (ha : a < 971) :
    source.get a < 171 ∧ base &&& atoms.get a = 2 ^ a ∧
    (xindex.get a < 91 ∧ a ∈ xlist (xindex.get a)) ∧
    (yindex.get a < 91 ∧ a ∈ ylist (yindex.get a)) := by
  have h := List.all_eq_true.mp testAtoms a (List.mem_range.mpr ha)
  simpa only [testAtom,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.contains_iff_mem,and_assoc] using h

def Group (idx pool : ℕ → ℕ) (ls : ℕ → List ℕ) : Prop :=
  (List.range 91).all (testGroup idx pool ls) = true

variable {idx pool : ℕ → ℕ} {ls : ℕ → List ℕ} {σ : ℕ → ℕ} {a b i x r : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma gro (hg : Group idx pool ls) (hx : x < 91) :
    merged (ls x) = pool x ∧
      ∀ a ∈ ls x, a < 971 ∧ idx a = x ∧
        ∀ b ∈ ls x, b = a ∨ clash a b = true ∧ atoms.get a &&& atoms.get b = 0 := by
  have h := List.all_eq_true.mp hg x (List.mem_range.mpr hx)
  simpa only [testGroup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,and_assoc] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma onPool (hg : Group idx pool ls) (hx : x < 91) (ha : a ∈ ls x)
    (hh : (atoms.get a).testBit i = true) : (pool x).testBit i = true := by
  rw [← (gro hg hx).1]
  suffices ∀ l, a ∈ l → (merged l).testBit i = true from this _ ha
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.mem_cons]
    change _ → (atoms.get d ||| merged l).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rintro (rfl|h)
    · exact Or.inl hh
    exact Or.inr (ih h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma inPool (hg : Group idx pool ls) (hx : x < 91) (h : (pool x).testBit i = true) :
    ∃ a ∈ ls x, (atoms.get a).testBit i = true := by
  rw [← (gro hg hx).1] at h
  suffices ∀ l, (merged l).testBit i = true → ∃ a ∈ l, (atoms.get a).testBit i = true from this _ h
  intro l
  induction l with
  | nil => simp [merged]
  | cons d l ih =>
    change (atoms.get d ||| merged l).testBit i = true → _
    rw [Nat.testBit_or,Bool.or_eq_true]
    rintro (hh|hh)
    · exact ⟨d,List.mem_cons_self,hh⟩
    obtain ⟨a,ha,hb⟩ := ih hh
    exact ⟨a,List.mem_cons_of_mem d ha,hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma unique (hg : Group idx pool ls) (hp : Legal σ) (hx : x < 91)
    (ha : a ∈ ls x) (hb : b ∈ ls x) (ca : chosen σ a) (cb : chosen σ b) : b = a := by
  have e := (gro hg hx).2
  rcases (e a ha).2.2 b hb with h|⟨h,_⟩
  · exact h
  simp only [clash,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · exact (t (Eq.trans ca.symm ((congrArg σ s).trans cb))).elim
  exact (s (hp _ (facts (e a ha).1).1 _ (facts (e b hb).1).1
    (ca.trans (t.trans cb.symm)))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma mkBase (ha : a < 971) (ca : chosen σ a) :
    allowed σ a ∧ base.testBit a = true ∧ (atoms.get a).testBit a = true := by
  have h : (base &&& atoms.get a).testBit a = true := by
    rw [(facts ha).2.1,Nat.testBit_two_pow]
    simp
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  refine ⟨?_,h⟩
  intro b hb hh
  have h' : (base &&& atoms.get b).testBit a = true := by
    rw [Nat.testBit_and,h.1,hh]; rfl
  rw [(facts hb).2.1,Nat.testBit_two_pow,decide_eq_true_eq] at h'
  subst b; exact ca

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma livePool (hg : Group idx pool ls) (hc : Cover σ ls) (hx : x < 91) :
    ¬free (allowed σ) (base &&& pool x) := by
  obtain ⟨a,ha,ca⟩ := hc x hx
  obtain ⟨pa,he,hh⟩ := mkBase (((gro hg hx).2 a ha).1) ca
  intro hf
  have t := hf a pa
  rw [Nat.testBit_and,he,onPool hg hx ha hh] at t
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma liveElse (hg : Group idx pool ls) (hc : Cover σ ls) (hx : x < 91)
    (ha : a ∈ ls x) (hna : ¬chosen σ a) :
    ¬free (allowed σ) (base &&& (pool x ^^^ atoms.get a)) := by
  obtain ⟨b,hb,cb⟩ := hc x hx
  obtain ⟨pb,he,hh⟩ := mkBase (((gro hg hx).2 b hb).1) cb
  have hv : (atoms.get a).testBit b = false :=
    Bool.eq_false_iff.mpr fun h => hna (pb a (((gro hg hx).2 a ha).1) h)
  intro hf
  have t := hf b pb
  rw [Nat.testBit_and,Nat.testBit_xor,he,onPool hg hx hb hh,hv] at t
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma freeElse (hg : Group idx pool ls) (hp : Legal σ) (hx : x < 91)
    (ha : a ∈ ls x) (ca : chosen σ a) :
    free (allowed σ) (pool x ^^^ atoms.get a) := by
  intro i hi
  rw [Nat.testBit_xor]
  have he : (pool x).testBit i = (atoms.get a).testBit i := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hh
      obtain ⟨b,hb,ht⟩ := inPool hg hx hh
      have cb := hi b (((gro hg hx).2 b hb).1) ht
      rw [unique hg hp hx ha hb ca cb] at ht
      exact ht
    exact onPool hg hx ha
  rw [he]; cases (atoms.get a).testBit i <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma liveRow (hr : r < 73) (hw : Woven σ r) : ¬free (allowed σ) (rows.get r) := by
  obtain ⟨i,hi,hsel⟩ := hw
  intro hf
  suffices hwit : allowed σ i from by
    have he := hf i hwit
    rw [hi] at he
    contradiction
  intro a ha hh
  obtain ⟨hxi,hxm⟩ := (facts ha).2.2.1
  have hot := onPool testX hxi hxm hh
  have hg := List.all_eq_true.mp (List.all_eq_true.mp testR r
    (List.mem_range.mpr hr)) _ (List.mem_range.mpr hxi)
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at hg
  rcases hg with h|h
  · obtain ⟨b,hb,cb,hit⟩ := hsel _ h
    rcases (((gro testX hxi).2 a hxm).2.2 b hb) with h'|⟨_,h'⟩
    · rwa [h'] at cb
    have t := congrArg (fun n : ℕ => n.testBit i) h'
    simp [Nat.testBit_and,hh,hit] at t
  have t := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and,hi,hot] at t



open RQTenData (finishMask)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem consistent (hp : Legal σ) (hx : Cover σ xlist) (z : ℕ)
    (rowsOK : ∀ r, r < 51 → rowNo z r < 73 ∧ Woven σ (rowNo z r)) :
    Consistent (frame z) (allowed σ) := by
  have hy := selectY hp hx
  have xr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.1
  have yr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.2
  let rr := fun r : ℕ => if r < 51 then rows.get (rowNo z r) else 0
  have rowOK (r : ℕ) (hr : rr r ≠ 0) : ¬free (allowed σ) (rr r) := by
    unfold rr at hr ⊢
    split
    · rename_i h
      exact liveRow (rowsOK r h).1 (rowsOK r h).2
    · rename_i h
      exact (hr (ite_eq_right h)).elim
  have unroll (i : ℕ) : (frame z).goal i =
      (if i < 1024 then base &&& xgroup.get (xindex.get (i % 971)) else
        if i < 2048 then base &&& ygroup.get (yindex.get ((i-1024) % 971)) else
        if rr (i-2048) = 0 then base &&& xgroup.get (xindex.get (0 % 971))
        else rr (i-2048)) := rfl
  constructor
  · intro i
    rw [unroll]
    split
    · exact livePool testX hx (xr i).1
    split
    · exact livePool testY hy (yr (i-1024)).1
    split
    · exact livePool testX hx (xr 0).1
    · rename_i h
      exact rowOK (i-2048) h
  intro a
  by_cases ha : chosen σ (a % 971)
  · have hfx := freeElse testX hp (xr a).1 (xr a).2 ha
    have hfy := freeElse testY hp (yr a).1 (yr a).2 ha
    left
    refine ⟨hfx,hfy,?_⟩
    intro r hr hs hh
    apply rowOK r hr
    intro i hi
    have hv : (frame z).row r &&& (frame z).xm a = (frame z).row r := eq_of_beq hs
    exact finishMask (a := (frame z).atom a) hv (hfx i hi) (hh i hi)
  right
  have hfx := liveElse testX hx (xr a).1 (xr a).2 ha
  have hfy := liveElse testY hy (yr a).1 (yr a).2 ha
  refine ⟨?_,hfx,hfy⟩
  intro i hi
  exact Bool.eq_false_iff.mpr fun h => ha (hi _ (Nat.mod_lt a (by decide)) h)


end RTTrace
