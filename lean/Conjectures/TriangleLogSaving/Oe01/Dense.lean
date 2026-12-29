import Conjectures.TriangleLogSaving.Oe01.Inverse

/- SPDX-License-Identifier: Apache-2.0
Adapted from cyrofan's Jr11.Dense in goldbach-proofs, revision
894fb94fd6fb793737fa43d6aa43ad0fc0ea8688. Here we allow a third
level in the laminar families and use new integer certificates.
Adapted from Conjectures.TriangleLogSaving.Je02.Dense, goldbach-proofs,
SHA256 dcba56cdaffc3832d60fa04e285b63faacf8e6e28e12c59f77a6af94d22b394b,
based in turn on Je01 by carl-joseph-lee. This version changes the
geometry, uses a variable number of children per parent, and adds
extra coordinate equations for nested pairs. All tables are new. -/

namespace OEFrame
open Finset
open Puncture (I V steps heads bias pos width high high_eq upper_bit bil small normal vol)

-- A base 2^128 digit for each possible erasure. Each of the four
-- integer sums is encoded once and shared across all triples.
def lanes (l : Fin 4) : ℤ :=
  (List.range 175).foldr (fun r t => vec r l + 2^128*t) 0

def upper (r : ℕ) (l : Fin 4) : ℤ := (lanes l + high r)/(2*high r)
def tailD (r : ℕ) (l : Fin 4) : ℤ :=
  lanes l - 2*high r * upper r l - width r * vec r l

def digitOK (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 4, |tailD r l| * 2^90 ≤ width r
instance (r : ℕ) : Decidable (digitOK r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ r : Fin 175, digitOK r := by decide +kernel

def both (a : V) : ℕ :=
  (bias + 2*bil a lanes).toNat &&& (bias - 2*bil a lanes).toNat &&& heads
def signedOK (a : V) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a lanes ∧ 0 ≤ bias - 2*bil a lanes
instance (a : V) : Decidable (signedOK a) := by unfold signedOK;infer_instance

lemma no_carry {r : ℕ} (h : digitOK r) {a : V} (ha : small a) :
    |2*bil a (tailD r)| ≤ width r := by
  have he (i) : |a i * tailD r i| * 8 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD r i)]
  have hb (i) := abs_le.mp (show |a i*tailD r i| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<8)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,Int.emod_nonneg (width r) (by decide : (8:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]


-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both high bits are set.
-- Only this implication is required for a certificate of independence.
lemma zero_bit {r : ℕ} (hr : r ∈ I) {a : V} (ha : signedOK a)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨_,mem_range.mp hr⟩
  have eq : bil a lanes = bil a (tailD r) + 2*high r*bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2*high r*bil a (upper r) + width r*bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD r))
      (h:=bias/(2*high r)+2*bil a (upper r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD r))
      (h:=bias/(2*high r)-2*bil a (upper r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


-- Four-dimensional alternating form. The three groups of rows give
-- three vectors. Test their normal on every possible omitted row.
-- The two smaller sets under the same upper set can intersect.
-- Each smaller row still has a linearly ordered list of ancestors.
def branches : List ℕ := [175,175,175,175,175,175,175,175,175,175,0,175,0,175,175,175,0,0,175,175,175,175,175,175,175,175,175,175]
def higher (i : ℕ) := branches.getD i 175
def apart (a b : ℕ) : Prop := a ≠ b ∧ higher a ≠ b ∧ higher b ≠ a
instance (a b : ℕ) : Decidable (apart a b) := by unfold apart; infer_instance
lemma apart.symm {a b : ℕ} (h : apart a b) : apart b a :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

-- A row disjoint from the upper set can carry its contribution
-- with the opposite sign since both rows then contain half the mass.
def lineage : List (List ℕ) :=
  [[],[],[],[],[],[],[],[],[],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[],[],[],[],[],[],[],[],[0,10],[23],[0,12],[22],[0,11],[27],[2],[0,25],[0,18],[0,19],[0,16],[0,16],[0,17],[22],[0,14],[23],[1],[0,14],[0,10],[0,14],[0,18],[24],[0,15],[20],[0,9],[7],[3],[6],[0,13],[0,26],[0,12],[20],[0,19],[0,12],[0,11],[26],[6],[22],[1],[0,27],[0,7],[22],[7],[24],[0,13],[0,11],[0,12],[0,10],[8],[21],[1],[20],[0,9],[0,27],[8],[24],[8],[26],[2],[4],[6],[0,19],[5],[0,13],[0,5],[0,12],[3],[6],[0,9],[0,16],[2],[0,16],[4],[0,17],[0,12],[22],[3],[20],[0,7],[0,19],[1],[0,19],[6],[0,11],[1],[0,15],[0,12],[21],[4],[0,5],[2],[3],[0,9],[4],[8],[7],[6],[5],[4],[2],[3],[3],[6],[7],[3],[5],[2],[0,15],[0,13],[0,10],[0,10],[0,17],[0,10],[0,15],[0,18],[0,17],[0,13],[0,17],[0,10],[0,11],[0,16],[0,10],[0,14],[0,15],[0,14],[0,10],[0,15],[0,18],[24],[22],[23],[21],[26],[21],[23],[24],[21],[0,27],[0,25],[20],[20],[25],[23],[21],[0,26],[25],[27]]
def against (i j : ℕ) : Prop := j < i ∧ rb i &&& rb j = 0
instance (i j : ℕ) : Decidable (against i j) := by unfold against; infer_instance
def coeff (i j : ℕ) : ℤ := if against i j then -1 else 1
def above (i : ℕ) := lineage.getD i []
def choices (i : ℕ) := (above i).sublists
def bundle (i : ℕ) (u : List ℕ) : Finset ℕ := (i :: u).toFinset
def bindVec (F : ℕ → V) (i : ℕ) (u : List ℕ) : V :=
  fun l => ∑ r ∈ bundle i u, F r l * coeff i r
def bv (i : ℕ) (u : List ℕ) := bindVec vec i u

/- If a child and its parent are both balanced then the portion of
the parent outside the child has no mass. The corresponding coordinate
of the left inverse supplies one extra equation in this case. -/
def alt (x : ℕ) (t : Fin 4) (i : ℕ) (l : Fin 4) : ℤ :=
  if l = t then adj x i else vec i l

def band (i : ℕ) (u : List ℕ) (x : ℕ) : Prop :=
  ∃ j ∈ u, x ∈ D ∧ x ∉ R i ∧ (if against i j then x ∉ R j else x ∈ R j)
instance (i : ℕ) (u : List ℕ) (x : ℕ) : Decidable (band i u x) := by
  unfold band
  infer_instance

def nonzero (F : ℕ → V) (i j k : ℕ) (u v w : List ℕ) (r : ℕ) : Prop :=
  vol (bindVec F i u) (bindVec F j v) (bindVec F k w) (F r) ≠ 0

instance (F : ℕ → V) (i j k : ℕ) (u v w : List ℕ) (r : ℕ) :
    Decidable (nonzero F i j k u v w r) := by
  unfold nonzero
  infer_instance

def columnOK (i j k : ℕ) (u v w : List ℕ) (r : ℕ) : Prop :=
  r ∈ bundle i u ∪ bundle j v ∪ bundle k w ∨
    nonzero vec i j k u v w r ∨
      ∃ x : Fin 171, (band i u x ∨ band j v x ∨ band k w x) ∧
        ∃ t : Fin 4, nonzero (alt x t) i j k u v w r
instance (i j k : ℕ) (u v w : List ℕ) (r : ℕ) :
    Decidable (columnOK i j k u v w r) := by
  unfold columnOK
  infer_instance

def useful (i j k : ℕ) (u v w : List ℕ) (F : ℕ → V) : Prop :=
  F = vec ∨ ∃ x : Fin 171, (band i u x ∨ band j v x ∨ band k w x) ∧
    ∃ t : Fin 4, F = alt x t

def tokenList (u : List ℕ) : ℕ :=
  u.foldr (fun j t => 2^pos j ||| t) 0
def token (i : ℕ) (u : List ℕ) : ℕ := tokenList (i :: u)
def lineOK (a : V) (z : ℕ) := decide (signedOK a) && ((both a ||| z) == z)
def tcheck (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w) ||
      decide (∀ r : Fin 175, columnOK i j k u v w r)
def later (i j : ℕ) : Bool := decide (label i < label j) && decide (apart (label i) (label j)) && ((rb i &&& rb j) != 0)
def rootTest (i : ℕ) : Bool :=
  let a := (List.range 175).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck i j k

lemma tokenList_ok (u : List ℕ) (r : ℕ) :
    (tokenList u).testBit (pos r) = true ↔ r ∈ u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  induction u with
  | nil => simp [tokenList]
  | cons i u ih =>
    change (2^pos i ||| tokenList u).testBit (pos r) = true ↔ _
    simp only [Nat.testBit_two_pow, Nat.testBit_or, Bool.or_eq_true, decide_eq_true_eq,
      inj.eq_iff, ih, List.mem_cons]
    simp [eq_comm]

lemma token_ok {i r : ℕ} {u : List ℕ} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  rw [token, tokenList_ok, bundle, List.mem_toFinset]

lemma later_ok {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hs : label i < label j) (ha : apart (label i) (label j)) (hm : ¬ Disjoint (R i) (R j)) : later i j = true := by
  obtain ⟨x,hi',hj'⟩ := not_disjoint_iff.mp hm
  have he : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hi',hj'⟩
  have hn : rb i &&& rb j ≠ 0 := by intro h; simp [h] at he
  simp [later,hs,ha,hn]

lemma nonsing (tested : ∀ {a : ℕ}, a < 175 → rootTest a = true) {i j k r : ℕ} {u v w : List ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (a : apart (label i) (label j)) (b : apart (label i) (label k)) (c : apart (label j) (label k))
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : u ∈ choices i) (hv : v ∈ choices j) (hw : w ∈ choices k)
    (hr : r ∈ I) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    ∃ F, useful i j k u v w F ∧ nonzero F i j k u v w r := by
  have p1 := later_ok hi hj ij a p
  have p2 := later_ok hi hk (ij.trans jk) b q
  have p3 := later_ok hj hk jk c s
  have h : tcheck i j k = true := by
    have ha := tested (mem_range.mp hi)
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u hu) v
    hv) w hw
  rcases Bool.or_eq_true_iff.mp e with e|e
  case inr =>
    have ok : columnOK i j k u v w r := of_decide_eq_true e ⟨r,mem_range.mp hr⟩
    rcases ok with h|h|⟨x,h,t,ok⟩
    · exact (ho h).elim
    · exact ⟨vec,Or.inl rfl,h⟩
    · exact ⟨alt x t,Or.inr ⟨x,h,t,rfl⟩,ok⟩
  refine ⟨vec,Or.inl rfl,?_⟩
  change vol (bv i u) (bv j v) (bv k w) (vec r) ≠ 0
  simp only [lineOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro he
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,token_ok,true_or] at t
  exact ho (by simpa only [mem_union] using (Iff.of_eq t).mp trivial)

end OEFrame
