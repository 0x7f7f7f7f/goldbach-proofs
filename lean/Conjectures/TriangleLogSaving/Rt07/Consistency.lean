import Conjectures.TriangleLogSaving.Rt07.Matrix
import Conjectures.TriangleLogSaving.Rq10.Geometry

/- SPDX-License-Identifier: Apache-2.0
   RT07. Reuses the consistency argument of Rt01 with the rows of
   each exchange selected from a common pool of local configurations.
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   RT07 uses one incidence relation for all single exchanges and
   checks each local table for the relevant changes of ranks. -/

namespace Crossing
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
  (List.range 91).all fun i => (scope r).contains i || area.get r &&& xgroup.get i == 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testAtomsAt0 : (List.range 180).all (fun j => (testAtom) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testAtomsAt180 : (List.range 180).all (fun j => (testAtom) (180+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testAtomsAt360 : (List.range 180).all (fun j => (testAtom) (360+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testAtomsAt540 : (List.range 180).all (fun j => (testAtom) (540+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testAtomsAt720 : (List.range 180).all (fun j => (testAtom) (720+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testAtomsAt900 : (List.range 71).all (fun j => (testAtom) (900+j)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem testAtoms : (List.range 971).all (testAtom) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 180
  · have he : 0+(i-0) = i := by omega
    have hx : (testAtom) (0+(i-0)) = true := List.all_eq_true.mp testAtomsAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h180 : i < 360
  · have he : 180+(i-180) = i := by omega
    have hx : (testAtom) (180+(i-180)) = true := List.all_eq_true.mp testAtomsAt180 (i-180) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h360 : i < 540
  · have he : 360+(i-360) = i := by omega
    have hx : (testAtom) (360+(i-360)) = true := List.all_eq_true.mp testAtomsAt360 (i-360) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h540 : i < 720
  · have he : 540+(i-540) = i := by omega
    have hx : (testAtom) (540+(i-540)) = true := List.all_eq_true.mp testAtomsAt540 (i-540) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h720 : i < 900
  · have he : 720+(i-720) = i := by omega
    have hx : (testAtom) (720+(i-720)) = true := List.all_eq_true.mp testAtomsAt720 (i-720) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h900 : i < 971
  · have he : 900+(i-900) = i := by omega
    have hx : (testAtom) (900+(i-900)) = true := List.all_eq_true.mp testAtomsAt900 (i-900) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt0 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt8 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (8+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt16 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (16+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt24 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (24+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt32 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (32+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt40 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (40+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt48 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (48+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt56 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (56+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt64 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (64+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt72 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (72+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt80 : (List.range 8).all (fun j => (testGroup xindex.get xgroup.get xlist) (80+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testXAt88 : (List.range 3).all (fun j => (testGroup xindex.get xgroup.get xlist) (88+j)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem testX : (List.range 91).all (testGroup xindex.get xgroup.get xlist) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 8
  · have he : 0+(i-0) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (0+(i-0)) = true := List.all_eq_true.mp testXAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h8 : i < 16
  · have he : 8+(i-8) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (8+(i-8)) = true := List.all_eq_true.mp testXAt8 (i-8) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h16 : i < 24
  · have he : 16+(i-16) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (16+(i-16)) = true := List.all_eq_true.mp testXAt16 (i-16) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h24 : i < 32
  · have he : 24+(i-24) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (24+(i-24)) = true := List.all_eq_true.mp testXAt24 (i-24) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h32 : i < 40
  · have he : 32+(i-32) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (32+(i-32)) = true := List.all_eq_true.mp testXAt32 (i-32) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h40 : i < 48
  · have he : 40+(i-40) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (40+(i-40)) = true := List.all_eq_true.mp testXAt40 (i-40) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h48 : i < 56
  · have he : 48+(i-48) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (48+(i-48)) = true := List.all_eq_true.mp testXAt48 (i-48) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h56 : i < 64
  · have he : 56+(i-56) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (56+(i-56)) = true := List.all_eq_true.mp testXAt56 (i-56) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h64 : i < 72
  · have he : 64+(i-64) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (64+(i-64)) = true := List.all_eq_true.mp testXAt64 (i-64) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h72 : i < 80
  · have he : 72+(i-72) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (72+(i-72)) = true := List.all_eq_true.mp testXAt72 (i-72) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h80 : i < 88
  · have he : 80+(i-80) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (80+(i-80)) = true := List.all_eq_true.mp testXAt80 (i-80) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h88 : i < 91
  · have he : 88+(i-88) = i := by omega
    have hx : (testGroup xindex.get xgroup.get xlist) (88+(i-88)) = true := List.all_eq_true.mp testXAt88 (i-88) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt0 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt8 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (8+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt16 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (16+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt24 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (24+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt32 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (32+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt40 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (40+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt48 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (48+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt56 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (56+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt64 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (64+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt72 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (72+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt80 : (List.range 8).all (fun j => (testGroup yindex.get ygroup.get ylist) (80+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testYAt88 : (List.range 3).all (fun j => (testGroup yindex.get ygroup.get ylist) (88+j)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem testY : (List.range 91).all (testGroup yindex.get ygroup.get ylist) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 8
  · have he : 0+(i-0) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (0+(i-0)) = true := List.all_eq_true.mp testYAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h8 : i < 16
  · have he : 8+(i-8) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (8+(i-8)) = true := List.all_eq_true.mp testYAt8 (i-8) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h16 : i < 24
  · have he : 16+(i-16) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (16+(i-16)) = true := List.all_eq_true.mp testYAt16 (i-16) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h24 : i < 32
  · have he : 24+(i-24) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (24+(i-24)) = true := List.all_eq_true.mp testYAt24 (i-24) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h32 : i < 40
  · have he : 32+(i-32) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (32+(i-32)) = true := List.all_eq_true.mp testYAt32 (i-32) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h40 : i < 48
  · have he : 40+(i-40) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (40+(i-40)) = true := List.all_eq_true.mp testYAt40 (i-40) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h48 : i < 56
  · have he : 48+(i-48) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (48+(i-48)) = true := List.all_eq_true.mp testYAt48 (i-48) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h56 : i < 64
  · have he : 56+(i-56) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (56+(i-56)) = true := List.all_eq_true.mp testYAt56 (i-56) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h64 : i < 72
  · have he : 64+(i-64) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (64+(i-64)) = true := List.all_eq_true.mp testYAt64 (i-64) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h72 : i < 80
  · have he : 72+(i-72) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (72+(i-72)) = true := List.all_eq_true.mp testYAt72 (i-72) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h80 : i < 88
  · have he : 80+(i-80) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (80+(i-80)) = true := List.all_eq_true.mp testYAt80 (i-80) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h88 : i < 91
  · have he : 88+(i-88) = i := by omega
    have hx : (testGroup yindex.get ygroup.get ylist) (88+(i-88)) = true := List.all_eq_true.mp testYAt88 (i-88) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testRAt0 : (List.range 20).all (fun j => (testScope) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testRAt20 : (List.range 20).all (fun j => (testScope) (20+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testRAt40 : (List.range 20).all (fun j => (testScope) (40+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem testRAt60 : (List.range 13).all (fun j => (testScope) (60+j)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem testR : (List.range 73).all (testScope) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 20
  · have he : 0+(i-0) = i := by omega
    have hx : (testScope) (0+(i-0)) = true := List.all_eq_true.mp testRAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h20 : i < 40
  · have he : 20+(i-20) = i := by omega
    have hx : (testScope) (20+(i-20)) = true := List.all_eq_true.mp testRAt20 (i-20) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h40 : i < 60
  · have he : 40+(i-40) = i := by omega
    have hx : (testScope) (40+(i-40)) = true := List.all_eq_true.mp testRAt40 (i-40) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h60 : i < 73
  · have he : 60+(i-60) = i := by omega
    have hx : (testScope) (60+(i-60)) = true := List.all_eq_true.mp testRAt60 (i-60) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega

def Woven (σ : ℕ → ℕ) (e : ℕ) :=
  ∃ i, (region e).testBit i = true ∧ (area.get (nums.get e)).testBit i = true ∧
    ∀ x ∈ scope (nums.get e), ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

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
lemma liveRow (hr : nums.get r < 73) (hw : Woven σ r) : ¬free (allowed σ) (region r) := by
  obtain ⟨i,hi,harea,hsel⟩ := hw
  intro hf
  suffices hwit : allowed σ i from by
    have he := hf i hwit
    rw [hi] at he
    contradiction
  intro a ha hh
  obtain ⟨hxi,hxm⟩ := (facts ha).2.2.1
  have hot := onPool testX hxi hxm hh
  have hg := List.all_eq_true.mp (List.all_eq_true.mp testR (nums.get r)
    (List.mem_range.mpr hr)) _ (List.mem_range.mpr hxi)
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at hg
  rcases hg with h|h
  · obtain ⟨b,hb,cb,hit⟩ := hsel _ h
    rcases (((gro testX hxi).2 a hxm).2.2 b hb) with h'|⟨_,h'⟩
    · rwa [h'] at cb
    have t := congrArg (fun n : ℕ => n.testBit i) h'
    simp [Nat.testBit_and,hh,hit] at t
  have t := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and,harea,hot] at t



open RQTenData (finishMask)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem consistent (hp : Legal σ) (hx : Cover σ xlist) (z : ℕ)
    (rowsOK : ∀ r, r < 51 → nums.get (slot z r) < 73 ∧ Woven σ (slot z r)) :
    Consistent (frame z) (allowed σ) := by
  have hy := selectY hp hx
  have xr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.1
  have yr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.2
  let rr := fun r : ℕ => region (slot z r)
  have rowOK (r : ℕ) : ¬free (allowed σ) (rr r) := by
    have ok := rowsOK (r % 51) (Nat.mod_lt _ (by decide))
    have he : slot z (r % 51) = slot z r := by simp [slot]
    rw [he] at ok
    exact liveRow ok.1 ok.2
  have unroll (i : ℕ) : (frame z).goal i =
      (if i < 1024 then base &&& xgroup.get (xindex.get (i % 971)) else
        if i < 2048 then base &&& ygroup.get (yindex.get ((i-1024) % 971)) else
        rr (i-2048)) := rfl
  constructor
  · intro i
    rw [unroll]
    split
    · exact livePool testX hx (xr i).1
    split
    · exact livePool testY hy (yr (i-1024)).1
    exact rowOK (i-2048)
  intro a
  by_cases ha : chosen σ (a % 971)
  · have hfx := freeElse testX hp (xr a).1 (xr a).2 ha
    have hfy := freeElse testY hp (yr a).1 (yr a).2 ha
    left
    refine ⟨hfx,hfy,?_⟩
    intro r hr hs hh
    apply rowOK r
    intro i hi
    have hv : (frame z).row r &&& (frame z).xm a = (frame z).row r := eq_of_beq hs
    exact finishMask (a := (frame z).atom a) hv (hfx i hi) (hh i hi)
  right
  have hfx := liveElse testX hx (xr a).1 (xr a).2 ha
  have hfy := liveElse testY hy (yr a).1 (yr a).2 ha
  refine ⟨?_,hfx,hfy⟩
  intro i hi
  exact Bool.eq_false_iff.mpr fun h => ha (hi _ (Nat.mod_lt a (by decide)) h)


end Crossing
