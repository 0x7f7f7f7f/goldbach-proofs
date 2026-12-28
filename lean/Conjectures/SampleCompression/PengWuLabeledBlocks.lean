import Mathlib

/-!
# A labelled scheme for Peng and Wu's shared row budget construction

Source of the ten rows and prices: Peng and Wu, v1.0.0, Theorem F.
This table was found independently for the labelled convention.
A sample/key consists of two natural numbers, the domain mask and the
mask of observed ones. The bits of each mask are indexed 0 through 5.
Each of the n blocks has its own six locations, in a fixed order.
-/
namespace SCPengWuBlocks
abbrev Sample := ℕ × ℕ
def rows : List ℕ := [0,6,29,60,17,51,15,43,40,54]
def price (h : ℕ) := if h = 0 then 0 else if h ∈ [6,29,60] then 1 else 2
def width (m : ℕ) :=
  m % 2 + m/2 % 2 + m/4 % 2 + m/8 % 2 + m/16 % 2 + m/32 % 2

def keys : List Sample := [
  (0,0),
  (1,0),
  (1,1),
  (2,0),
  (2,2),
  (4,4),
  (8,8),
  (16,16),
  (32,32),
  (3,3),
  (5,1),
  (5,5),
  (6,2),
  (9,0),
  (9,1),
  (9,8),
  (10,8),
  (10,10),
  (12,4),
  (12,8),
  (17,1),
  (18,2),
  (18,18),
  (20,16),
  (24,8),
  (24,16),
  (33,1),
  (33,33),
  (34,34),
  (36,32),
  (40,32),
  (40,40),
  (48,32),
  (48,48)]

def decode : Sample → ℕ
  | (0,0) => 0
  | (1,0) => 60
  | (1,1) => 29
  | (2,0) => 29
  | (2,2) => 6
  | (4,4) => 6
  | (8,8) => 29
  | (16,16) => 29
  | (32,32) => 60
  | (3,3) => 51
  | (5,1) => 17
  | (5,5) => 15
  | (6,2) => 51
  | (9,0) => 54
  | (9,1) => 17
  | (9,8) => 40
  | (10,8) => 40
  | (10,10) => 15
  | (12,4) => 54
  | (12,8) => 43
  | (17,1) => 43
  | (18,2) => 43
  | (18,18) => 54
  | (20,16) => 17
  | (24,8) => 15
  | (24,16) => 17
  | (33,1) => 15
  | (33,33) => 51
  | (34,34) => 54
  | (36,32) => 40
  | (40,32) => 51
  | (40,40) => 43
  | (48,32) => 40
  | (48,48) => 51
  | _ => 0

def fits (h : ℕ) (s : Sample) : Prop := (h &&& s.1) = s.2
def sub (t s : Sample) : Prop :=
  t.1 < 64 ∧ (t.1 &&& s.1) = t.1 ∧ (s.2 &&& t.1) = t.2

def test (h m : ℕ) (t : Sample) : Bool :=
  (t.1 < 64) && (t.1 &&& m == t.1) && ((h &&& m) &&& t.1 == t.2) &&
  (decode t &&& m == h &&& m) && rows.contains (decode t) &&
  (price (decode t) == width t.1) && (width t.1 ≤ price h)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem coverage : (rows.all fun h => (List.range 64).all fun m =>
    keys.any (test h m)) = true := by decide +kernel

theorem single {h : ℕ} {s : Sample} (hh : h ∈ rows) (hm : s.1 < 64) (hy : fits h s) :
    ∃ t ∈ keys, sub t s ∧ fits (decode t) s ∧ decode t ∈ rows ∧
      price (decode t) = width t.1 ∧ width t.1 ≤ price h := by
  obtain ⟨m,y⟩ := s
  change h &&& m = y at hy
  subst y
  obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp coverage h hh) m (List.mem_range.mpr hm))
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at yes
  exact ⟨t,ht,⟨yes.1.1.1.1.1.1,yes.1.1.1.1.1.2,yes.1.1.1.1.2⟩,yes.1.1.1.2,yes.1.1.2,yes.1.2,yes.2⟩

variable {n : ℕ}
abbrev Obs (n : ℕ) := Fin n → Sample
abbrev Word (n : ℕ) := Fin n → ℕ

/-- The shared-budget class G(n,d) from Theorem F. -/
def InClass (d : ℕ) (h : Word n) : Prop :=
  (∀ i, h i ∈ rows) ∧ ∑ i, price (h i) ≤ d

def Realizable (d : ℕ) (s : Obs n) : Prop :=
  (∀ i, (s i).1 < 64) ∧ ∃ h : Word n, InClass d h ∧ ∀ i, fits (h i) (s i)

def totalWidth (t : Obs n) : ℕ := ∑ i, width (t i).1

def readBlocks (t : Obs n) : Word n := fun i => decode (t i)

theorem smallKey {d : ℕ} {s : Obs n} (hs : Realizable d s) :
    ∃ t : Obs n, (∀ i, sub (t i) (s i)) ∧ totalWidth t ≤ min d (2*n) ∧
      InClass d (readBlocks t) ∧ ∀ i, fits (readBlocks t i) (s i) := by
  obtain ⟨hm,h,⟨hh,hc⟩,hy⟩ := hs
  have localKey (i : Fin n) := single (hh i) (hm i) (hy i)
  choose t _ ht hf hr hp hw using localKey
  have bd : totalWidth t ≤ d := (Finset.sum_le_sum fun i _ => hw i).trans hc
  have two (i : Fin n) : width (t i).1 ≤ 2 := by
    apply (hw i).trans
    unfold price
    split_ifs <;> omega
  have count : totalWidth t ≤ 2*n := by
    calc
      _ ≤ ∑ _i : Fin n, (2 : ℕ) := Finset.sum_le_sum fun i _ => two i
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨t,ht,le_min bd count,⟨hr,?_⟩,hf⟩
  exact (Finset.sum_le_sum (fun i _ => (hp i).le)).trans bd

/-- The decoder takes just the labelled submasks. For arbitrary unused
keys the default is the all-zero word in the class. -/
noncomputable def properDecode (d : ℕ) (t : Obs n) : Word n := by
  classical
  exact if InClass d (readBlocks t) then readBlocks t else fun _ => 0

theorem labelled_scheme (n d : ℕ) :
    ∃ (enc : Obs n → Obs n) (dec : Obs n → Word n),
      (∀ t, InClass d (dec t)) ∧
      ∀ s, Realizable d s →
        (∀ i, sub (enc s i) (s i)) ∧ totalWidth (enc s) ≤ min d (2*n) ∧
        ∀ i, fits (dec (enc s) i) (s i) := by
  classical
  let enc (s : Obs n) := if hs : Realizable d s then (smallKey hs).choose else fun _ => (0,0)
  refine ⟨enc, properDecode d, ?_, ?_⟩
  · intro t
    unfold properDecode
    split
    · assumption
    · simp [InClass,price,rows]
  · intro s hs
    have ok := (smallKey hs).choose_spec
    simp only [enc, dite_eq_left hs, properDecode, ite_eq_left ok.2.2.1]
    exact ⟨ok.1,ok.2.1,ok.2.2.2⟩

end SCPengWuBlocks

theorem Conjectures.SampleCompression.PengWuLabeledBlocks : (by
  classical
  let rows : List ℕ := [0,6,29,60,17,51,15,43,40,54]
  let price (h : ℕ) := if h = 0 then 0 else if h ∈ [6,29,60] then 1 else 2
  let width (m : ℕ) := m % 2 + m/2 % 2 + m/4 % 2 + m/8 % 2 + m/16 % 2 + m/32 % 2
  let fits (h : ℕ) (s : ℕ × ℕ) := (h &&& s.1) = s.2
  let sub (t s : ℕ × ℕ) := t.1 < 64 ∧ (t.1 &&& s.1) = t.1 ∧ (s.2 &&& t.1) = t.2
  let Obs (n : ℕ) := Fin n → ℕ × ℕ
  let Word (n : ℕ) := Fin n → ℕ
  let InClass {n : ℕ} (d : ℕ) (h : Word n) :=
    (∀ i, h i ∈ rows) ∧ ∑ i, price (h i) ≤ d
  let Realizable {n : ℕ} (d : ℕ) (s : Obs n) :=
    (∀ i, (s i).1 < 64) ∧ ∃ h : Word n, InClass d h ∧ ∀ i, fits (h i) (s i)
  let totalWidth {n : ℕ} (t : Obs n) := ∑ i, width (t i).1
  exact ∀ n d : ℕ,
    ∃ (enc : Obs n → Obs n) (dec : Obs n → Word n),
      (∀ t, InClass d (dec t)) ∧
      ∀ s, Realizable d s →
        (∀ i, sub (enc s i) (s i)) ∧ totalWidth (enc s) ≤ min d (2*n) ∧
        ∀ i, fits (dec (enc s) i) (s i)) := by
  exact SCPengWuBlocks.labelled_scheme
