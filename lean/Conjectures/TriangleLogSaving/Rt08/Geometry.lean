import Conjectures.TriangleLogSaving.Rt08.Engine

/- SPDX-License-Identifier: Apache-2.0
   Extension of the incidence argument from Rq10.Geometry. A bit in the
   supplementary table records one feasible local tuple, and a global
   assignment can use that bit only if it agrees with all its entries. -/
noncomputable section
open RQTenRefine RQTenData
namespace RT8

variable {p : Patch} {σ : ℕ → ℕ} {a b i x r u : ℕ}

def admissible (p : Patch) (σ : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, a < 971 → (lit p a).testBit i = true → chosen σ a

def Found (p : Patch) (σ : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (localBits p a).testBit i = true

def Present (p : Patch) (σ : ℕ → ℕ) (u : ℕ) : Prop :=
  if extra u then support p u = true ∧ Found p σ (zone u) (scope (index u))
  else Woven σ (index u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma atomBound : ∀ a ∈ List.range 971, atoms.get a < 2^45056 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma rowBound : ∀ r ∈ List.range 73, rows.get r < 2^45056 := by decide +kernel

lemma low {m n : ℕ} (h : i < 45056) :
    (joinBits m n).testBit i = m.testBit i := by
  simp [joinBits,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬ i ≥ 45056 by omega]

lemma high (p : Patch) (ha : a < 971) (i : ℕ) :
    (lit p a).testBit (45056+i) = (localBits p a).testBit i := by
  have lt : atoms.get a < 2^(45056+i) :=
    lt_of_lt_of_le (atomBound a (List.mem_range.mpr ha))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  simp [lit,joinBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow lt]

lemma old (hr : r < 73) (hw : Woven σ r) :
    ¬free (admissible p σ) (rows.get r) := by
  intro hf
  apply liveRow hr hw
  intro i hi
  by_cases h : i < 45056
  · apply hf
    intro a ha ht
    exact hi a ha ((low h).symm.trans ht)
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowBound r (List.mem_range.mpr hr))
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))

lemma contains {ls : List ℕ} (ha : a ∈ ls) (hh : (localBits p a).testBit i = true) :
    (merge p ls).testBit i = true := by
  induction ls with
  | nil => simp at ha
  | cons b l ih =>
    change (localBits p b ||| merge p l).testBit i = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ha with h|h
    · exact Or.inl (h ▸ hh)
    exact Or.inr (ih h)

lemma incompatible {ls : List ℕ} (h : separate p ls = true)
    (ha : a ∈ ls) (hb : b ∈ ls)
    (ta : (localBits p a).testBit i = true) (tb : (localBits p b).testBit i = true) : a = b := by
  induction ls with
  | nil => simp at ha
  | cons c l ih =>
    rw [separate,Bool.and_eq_true,beq_iff_eq] at h
    have excl (hc : (localBits p c).testBit i = true)
        (he : (merge p l).testBit i = true) : False := by
      have t := congrArg (fun z : ℕ => z.testBit i) h.1
      simp [Nat.testBit_and,hc,he] at t
    rcases List.mem_cons.mp ha with ea|ea <;> rcases List.mem_cons.mp hb with eb|eb
    · exact ea.trans eb.symm
    · exact (excl (ea ▸ ta) (contains eb tb)).elim
    · exact (excl (eb ▸ tb) (contains ea ta)).elim
    exact ih h.2 ea eb

lemma additional (ht : partition p = true) (hs : support p u = true)
    (hw : Found p σ (zone u) (scope (index u))) :
    ¬free (admissible p σ) (zone u <<< 45056) := by
  obtain ⟨i,hi,hx⟩ := hw
  intro hf
  have ok : admissible p σ (45056+i) := by
    intro a ha hh
    rw [high p ha] at hh
    obtain ⟨hl,hm⟩ := (facts ha).2.2.1
    have hg := List.all_eq_true.mp hs _ (List.mem_range.mpr hl)
    simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at hg
    rcases hg with h|h
    · obtain ⟨b,hb,cb,tb⟩ := hx _ h
      have ep := List.all_eq_true.mp ht _ (List.mem_range.mpr hl)
      rwa [incompatible ep hm hb hh tb]
    have on := contains hm hh
    have he := congrArg (fun z : ℕ => z.testBit i) h
    simp [Nat.testBit_and,hi,on] at he
  have hh := hf _ ok
  simp [Nat.testBit_shiftLeft,hi] at hh

lemma groupBit {ls : List ℕ} (i : ℕ) :
    (joinBits (merged ls) (merge p ls)).testBit i = true ↔
      ∃ a ∈ ls, (lit p a).testBit i = true := by
  induction ls with
  | nil => simp [merged,merge,joinBits]
  | cons a l ih =>
    change (joinBits (atoms.get a ||| merged l) (localBits p a ||| merge p l)).testBit i = true ↔ _
    have eq : (∃ b ∈ a :: l, (lit p b).testBit i = true) ↔
        (lit p a).testBit i = true ∨ ∃ b ∈ l, (lit p b).testBit i = true := by simp
    rw [eq,← ih]
    simp only [lit,joinBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true]
    rw [and_or_left]
    exact or_or_or_comm

variable {idx pool : ℕ → ℕ} {ls : ℕ → List ℕ}

lemma groupHit (h : Group idx pool ls) (hx : x < 91) (i : ℕ) :
    (joinBits (pool x) (merge p (ls x))).testBit i = true ↔
      ∃ a ∈ ls x, (lit p a).testBit i = true := by
  rw [← (gro h hx).1]
  exact groupBit i

lemma atBase (p : Patch) (ha : a < 971) (ca : chosen σ a) :
    admissible p σ a ∧ base.testBit a = true ∧ (lit p a).testBit a = true := by
  obtain ⟨hp,hb,ht⟩ := mkBase ha ca
  have h : a < 45056 := by omega
  exact ⟨fun b hb' hh => hp b hb' ((low h).symm.trans hh),hb,(low h).trans ht⟩

lemma poolLive (h : Group idx pool ls) (hc : Cover σ ls) (hx : x < 91) :
    ¬free (admissible p σ) (base &&& joinBits (pool x) (merge p (ls x))) := by
  obtain ⟨a,ha,ca⟩ := hc x hx
  obtain ⟨pa,he,hh⟩ := atBase p (((gro h hx).2 a ha).1) ca
  have on := (groupHit (p := p) h hx a).mpr ⟨a,ha,hh⟩
  intro hf
  have ht := hf a pa
  simp only [Nat.testBit_and,he,on] at ht
  contradiction

lemma exceptLive (h : Group idx pool ls) (hc : Cover σ ls) (hx : x < 91)
    (ha : a ∈ ls x) (hna : ¬chosen σ a) :
    ¬free (admissible p σ) (base &&& (joinBits (pool x) (merge p (ls x)) ^^^ lit p a)) := by
  obtain ⟨b,hb,cb⟩ := hc x hx
  obtain ⟨pb,he,hh⟩ := atBase p (((gro h hx).2 b hb).1) cb
  have on := (groupHit (p := p) h hx b).mpr ⟨b,hb,hh⟩
  have hv : (lit p a).testBit b = false :=
    Bool.eq_false_iff.mpr fun ht => hna (pb a (((gro h hx).2 a ha).1) ht)
  intro hf
  have ht := hf b pb
  rw [Nat.testBit_and,Nat.testBit_xor,he,on,hv] at ht
  contradiction

lemma exceptFree (h : Group idx pool ls) (hp : Legal σ) (hx : x < 91)
    (ha : a ∈ ls x) (ca : chosen σ a) :
    free (admissible p σ) (joinBits (pool x) (merge p (ls x)) ^^^ lit p a) := by
  intro i hi
  rw [Nat.testBit_xor]
  have he : (joinBits (pool x) (merge p (ls x))).testBit i = (lit p a).testBit i := by
    apply Bool.eq_iff_iff.mpr
    rw [groupHit h hx]
    constructor
    · rintro ⟨b,hb,ht⟩
      have cb := hi b (((gro h hx).2 b hb).1) ht
      rwa [unique h hp hx ha hb ca cb] at ht
    exact fun ht => ⟨a,ha,ht⟩
  rw [he]
  cases (lit p a).testBit i <;> rfl

set_option maxHeartbeats 3000000 in
theorem coherent (hp : Legal σ) (hc : Cover σ xlist) (ht : partition p = true)
    (hw : ∀ j, j < 48 → index (slot p j) < 73 → Present p σ (slot p j)) :
    Consistent (board p) (admissible p σ) := by
  have hy := selectY hp hc
  have xr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.1
  have yr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.2
  have live (r : ℕ) (hr : r < 48 ∧ index (slot p r) < 73) :
      ¬free (admissible p σ) (rowMask p r) := by
    have h := hw r hr.1 hr.2
    rw [rowMask,ite_eq_left hr,req]
    unfold Present at h
    split
    · rename_i he
      rw [ite_eq_left he] at h
      exact additional ht h.1 h.2
    · rename_i he
      rw [ite_eq_right he] at h
      exact old hr.2 h
  have valid (r : ℕ) (h : (board p).row r ≠ 0) :
      ¬free (admissible p σ) ((board p).row r) := by
    apply live
    by_contra hn
    exact h (ite_eq_right hn)
  constructor
  · intro i
    change ¬free (admissible p σ)
      (if i < 1024 then base &&& xpool p (xindex.get (i % 971))
       else if i < 2048 then base &&& ypool p (yindex.get ((i-1024) % 971))
       else if i-2048 < 48 ∧ index (slot p (i-2048)) < 73 then rowMask p (i-2048)
       else base &&& xpool p (xindex.get (0 % 971)))
    split
    · exact poolLive testX hc (xr i).1
    split
    · exact poolLive testY hy (yr (i-1024)).1
    split
    · exact live _ (by assumption)
    exact poolLive testX hc (xr 0).1
  intro a
  by_cases ha : chosen σ (a % 971)
  · have hfx : free (admissible p σ) (otherX (board p) a) :=
      exceptFree testX hp (xr a).1 (xr a).2 ha
    have hfy : free (admissible p σ) (otherY (board p) a) :=
      exceptFree testY hp (yr a).1 (yr a).2 ha
    left
    refine ⟨hfx,hfy,?_⟩
    intro r hr hs hh
    apply valid r hr
    intro i hi
    exact finishMask (a := (board p).atom a) (eq_of_beq hs) (hfx i hi) (hh i hi)
  right
  refine ⟨?_,exceptLive testX hc (xr a).1 (xr a).2 ha,exceptLive testY hy (yr a).1 (yr a).2 ha⟩
  intro i hi
  exact Bool.eq_false_iff.mpr fun h => ha (hi _ (Nat.mod_lt a (by decide)) h)

end RT8
end
