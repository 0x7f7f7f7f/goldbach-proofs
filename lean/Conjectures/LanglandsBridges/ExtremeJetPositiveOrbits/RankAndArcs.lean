import Mathlib
import Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits.PositiveWords

/-!
Finite root enumeration, left inverses and explicit exceptional arcs.

The tables use decimal digits for root coordinates, including implicit
leading zeros. The kernel checks the enumeration against the bilinear
form, the inverse entries against the full tangent matrix, and the action
of each arc by sparse changes of rows.
-/

section

/-! Integer root tables. Decimal digits are simple-root coordinates, left to right. -/
noncomputable section
open scoped Classical
namespace Jet.Lin

abbrev Vec (r : ℕ) := Fin r → ℤ

def vec (r x : ℕ) : Vec r := fun i => ((x / 10^(r-1-i.val) % 10 : ℕ) : ℤ)

def digit {r : ℕ} (v : Vec r) (n : ℕ) : ℤ :=
  if h : n < r then v ⟨n, h⟩ else 0

/-- The same bilinear form, avoiding a double sum in the finite checks. -/
def fm (p : ℕ) {r : ℕ} (v w : Vec r) : ℤ :=
  let x := digit v
  let y := digit w
  if p = 2 then
    2*x 0*(y 0-y 1) + 2*x 1*(y 1-y 2) + x 2*(y 2-y 3) + x 3*y 3
  else
    x 0*(y 0-y 1-y 2-y 4) + x 1*y 1 + x 2*(y 2-y 3) + x 3*y 3 +
    x 4*(y 4-y 5) + x 5*(y 5-y 6) + x 6*(y 6-y 7) + x 7*y 7

theorem fm_eq_aux {p r : ℕ} (h : (p = 2 ∧ r = 4) ∨ (p = 3 ∧ (r = 7 ∨ r = 8)))
    (v w : Vec r) : fm p v w = form p v w := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩
  all_goals
    simp [fm, digit, form, lengthAt, edgeAt, Fin.sum_univ_succ]
    ring

variable (D : Jet.Data)

theorem fm_eq (v w : D.V) : fm D.p v w = D.B v w := by
  exact fm_eq_aux (by have h := D.cases; omega) v w

def pos (p : ℕ) {r : ℕ} (v : Vec r) : Bool :=
  ((List.finRange r).all fun i => decide (0 ≤ v i)) &&
    (fm p v v == 1 || (p == 2 && fm p v v == 2))

def isRoot (p : ℕ) {r : ℕ} (v : Vec r) : Bool := pos p v || pos p (-v)

theorem pos_iff (v : D.V) : pos D.p v ↔ v ∈ Set.range D.a := by
  simp [pos, List.all_eq_true, fm_eq, Data.B, D.arr]

theorem isRoot_iff (v : D.V) : isRoot D.p v ↔ D.rt v := by
  simp [isRoot, pos_iff, Data.rt]

def code {r : ℕ} (v : Vec r) : ℕ :=
  ((List.finRange r).map fun i => (v i).toNat * 10^(r-1-i.val)).sum

def checked (p r n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n ∧ xs.Nodup ∧
    (xs.all fun x => code (vec r x) == x && pos p (vec r x)) = true

instance (p r n : ℕ) (xs : List ℕ) : Decidable (checked p r n xs) := by
  unfold checked
  infer_instance

theorem mem {xs : List ℕ} (h : checked D.p D.r D.n xs) (x : ℕ) (hx : x ∈ xs) :
    vec D.r x ∈ Set.range D.a := by
  exact (pos_iff D _).mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2.2 x hx)).2

theorem covers {xs : List ℕ} (h : checked D.p D.r D.n xs) (i : D.I) :
    ∃ x ∈ xs, D.a i = vec D.r x := by
  have hinv : ∀ x ∈ xs, code (vec D.r x) = x := fun x hx =>
    eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2.2 x hx)).1
  have hd : (xs.map (vec D.r)).Nodup := h.2.1.map_on (by
    intro x hx y hy he
    exact (hinv x hx).symm.trans ((congrArg code he).trans (hinv y hy)))
  have hs : (xs.map (vec D.r)).toFinset ⊆ Finset.univ.image D.a := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨a, ha⟩ := mem D h x hx
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [List.toFinset_card_of_nodup hd, List.length_map, h.1,
        Finset.card_image_of_injective _ D.inj]
    simp)
  have hi : D.a i ∈ (xs.map (vec D.r)).toFinset := by
    rw [he]
    exact Finset.mem_image_of_mem D.a (Finset.mem_univ i)
  obtain ⟨x, hx, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact ⟨x, hx, heq.symm⟩

def roots4 : List ℕ :=
  [1, 10, 100, 1000, 11, 110, 1100, 111, 120, 1110, 121, 1111, 1120, 122, 1121,
   1220, 1122, 1221, 1222, 1231, 1232, 1242, 1342, 2342]

set_option maxHeartbeats 20000000 in
theorem checked4 : checked 2 4 24 roots4 := by decide +kernel

theorem checkD4 (hp : D.p = 2) : checked D.p D.r D.n roots4 := by
  have hc := D.cases
  rw [hp, show D.r = 4 by omega, show D.n = 24 by omega]
  exact checked4

theorem covers4 (hp : D.p = 2) (i : D.I) : ∃ x ∈ roots4, D.a i = vec D.r x :=
  covers D (checkD4 D hp) i

theorem mem4 (hp : D.p = 2) (x : ℕ) (hx : x ∈ roots4) : vec D.r x ∈ Set.range D.a :=
  mem D (checkD4 D hp) x hx

end Jet.Lin

end
end

section

/-! Transfer of scalar computations to an abstract ordering of the positive roots. -/
noncomputable section
open scoped Classical
namespace Jet.Lin

def height {r : ℕ} (v : Vec r) : ℤ := ∑ i, v i

def small (p : ℕ) {r : ℕ} (v : Vec r) : Bool :=
  (List.finRange r).all fun i =>
    decide ((if p = 2 then i.val = 0 else 6 ≤ i.val) → v i = 0)

def simple (r j : ℕ) : Vec r := fun i => if j = i.val then 1 else 0

def pair (p : ℕ) {r : ℕ} (v : Vec r) (j : ℕ) : ℤ :=
  (fm p v (simple r j) + fm p (simple r j) v) / (if p = 2 ∧ j < 2 then 2 else 1)

def back (p : ℕ) {r : ℕ} (a w : Vec r) : ℕ :=
  ((Finset.range 3).filter (fun n => isRoot p (w - (n+1) • a))).card

def signZ (p : ℕ) {r : ℕ} (a w : Vec r) : ℤ :=
  if fm p a w % 2 = 0 then 1 else -1

def good (p r x : ℕ) : Bool := code (vec r x) == x && pos p (vec r x)

abbrev Chain := List (ℕ × ℕ × ℤ)
abbrev Support := List (ℕ × ℤ)
abbrev Record := ℕ × ℕ × ℕ × Support

structure Pivots where
  q : ℕ
  l : ℕ
  u : ℤ
  v : ℤ
  A : Chain
  B : Chain

variable (D : Jet.Data) {k : Type} [Field k]

theorem small_iff (v : D.V) : small D.p v ↔ D.lev v := by
  simp only [small, List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_iff, Data.lev]

theorem pair_eq (v : D.V) (j : Fin D.r) : pair D.p v j.val = D.pairing v j := by
  have hs : simple D.r j.val = D.e j := by
    ext i
    simp [simple, Data.e, Fin.val_inj]
  rw [pair, hs, fm_eq, fm_eq]
  rfl

theorem back_eq (a w : D.V) : back D.p a w =
    ((Finset.range 3).filter (fun n => D.rt (w - (n+1) • a))).card := by
  unfold back
  congr 1
  ext n
  simp [isRoot_iff]

theorem sign_eq (a w : D.V) : (signZ D.p a w : k) =
    (if D.B a w % 2 = 0 then (1 : k) else -1) := by
  rw [signZ, fm_eq]
  split <;> simp

theorem cast_test [CharP k D.p] (z : ℤ) :
    (z : k) = 0 ↔ z % D.p = 0 := by
  rw [CharP.intCast_eq_zero_iff k D.p, Int.dvd_iff_emod_eq_zero]

theorem cast_sub_test [CharP k D.p] {x y : ℤ} (h : (x - y) % D.p = 0) :
    (x : k) = (y : k) := by
  rw [← sub_eq_zero, ← Int.cast_sub, cast_test D]
  exact h

def idx (x : ℕ) : D.I :=
  if h : vec D.r x ∈ Set.range D.a then h.choose
  else ⟨0, by have h := D.cases; omega⟩

theorem a_idx {x : ℕ} (h : good D.p D.r x) : D.a (idx D x) = vec D.r x := by
  have hv := (pos_iff D (vec D.r x)).mp (Bool.and_eq_true_iff.mp h).2
  rw [idx, dite_eq_left hv]
  exact hv.choose_spec

theorem idx_eq_iff {x y : ℕ} (hx : good D.p D.r x) (hy : good D.p D.r y) :
    idx D x = idx D y ↔ x = y := by
  constructor
  · intro h
    have hxy : vec D.r x = vec D.r y := by rw [← a_idx D hx, ← a_idx D hy, h]
    exact (eq_of_beq (Bool.and_eq_true_iff.mp hx).1).symm.trans
      ((congrArg code hxy).trans (eq_of_beq (Bool.and_eq_true_iff.mp hy).1))
  · rintro rfl
    rfl

theorem wt_idx {x : ℕ} (h : good D.p D.r x) :
    D.wt (idx D x) = (height (vec D.r x)).toNat := by
  rw [Data.wt, a_idx D h]
  rfl

theorem good_of_mem {xs : List ℕ} (hc : checked D.p D.r D.n xs) {x : ℕ}
    (hx : x ∈ xs) : good D.p D.r x :=
  List.all_eq_true.mp hc.2.2 x hx

def realize (k : Type) [Field k] (L : Chain) : D.Arc k :=
  L.map fun e => (idx D e.1, e.2.1, (e.2.2 : k))

end Jet.Lin

end
end

section

/-! Scalar entries for the modified tangent map in row layers indexed by weight. -/
noncomputable section
open scoped Classical
namespace Jet.Lin

def band (p r : ℕ) (C : Pivots) (x : ℕ) : ℤ :=
  if x = C.q then (↑(p*(p+1)) : ℤ) else if x = C.l then 30 else height (vec r x)

def allowable (p r m z : ℕ) : Bool :=
  if m = 1 then decide (z < r)
  else good p r z && (height (vec r z) == (m : ℤ) - 1)

def rv (r m z : ℕ) : Vec r := if m = 1 then 0 else -vec r z

def col (p r : ℕ) (C : Pivots) (x m z : ℕ) : ℤ :=
  let w := rv r m z
  let a := vec r x
  if x = C.q then
    if small p w ∧ height w = 1 - (↑(p*(p+1)) : ℤ) then C.u else 0
  else if x = C.l then
    if height w = -29 then C.v else 0
  else if m = 1 then
    if height a = 1 then -pair p a z else 0
  else if height (w + a) = 1 ∧ isRoot p (w + a) then
    signZ p a w * (↑(back p a w + 1) : ℤ)
  else 0

theorem allowable_ht {p r m z : ℕ} (h : allowable p r m z) :
    height (rv r m z) = 1 - (m : ℤ) := by
  unfold rv
  split
  · subst m
    simp [height]
  · rename_i hm
    rw [allowable, ite_eq_right hm] at h
    have hh := eq_of_beq (Bool.and_eq_true_iff.mp h).2
    have hn : height (-vec r z) = -height (vec r z) := by simp [height, Finset.sum_neg_distrib]
    rw [hn, hh]
    ring

theorem col_zero {p r m z : ℕ} (C : Pivots) (x : ℕ)
    (hz : allowable p r m z) (h : band p r C x ≠ m) : col p r C x m z = 0 := by
  have hh := allowable_ht hz
  have ha : height (rv r m z + vec r x) = height (rv r m z) + height (vec r x) := by
    simp [height, Finset.sum_add_distrib]
  unfold band at h
  simp only [col]
  split
  · rename_i hq
    rw [ite_eq_left hq] at h
    split
    · rename_i he
      have := he.2
      omega
    · rfl
  · rename_i hq
    rw [ite_eq_right hq] at h
    split
    · rename_i hl
      rw [ite_eq_left hl] at h
      split <;> first | rfl | omega
    · rename_i hl
      rw [ite_eq_right hl] at h
      split
      · split <;> first | rfl | omega
      · split
        · rename_i he
          have := he.1
          omega
        · rfl

variable (D : Jet.Data) {k : Type} [Field k]

def coord (m z : ℕ) : D.J :=
  if m = 1 then .inl (if h : z < D.r then ⟨z,h⟩ else ⟨0, by have := D.cases; omega⟩)
  else .inr (false, idx D z)

theorem root_coord {m z : ℕ} (h : allowable D.p D.r m z) :
    D.root (coord D m z) = rv D.r m z := by
  by_cases hm : m = 1
  · simp [coord, hm, Data.root, rv]
  · rw [allowable, ite_eq_right hm] at h
    have hg := (Bool.and_eq_true_iff.mp h).1
    simp [coord, hm, Data.root, rv, a_idx D hg]

theorem col_cast (C : Pivots) {x m z : ℕ} (hx : good D.p D.r x)
    (hq : good D.p D.r C.q) (hl : good D.p D.r C.l) (hz : allowable D.p D.r m z) :
    (col D.p D.r C x m z : k) =
      D.fixedT (idx D C.q) (idx D C.l) (C.u : k) (C.v : k) (idx D x) (coord D m z) := by
  have hv := root_coord D hz
  have hh : ∀ v : D.V, height v = D.ht v := fun _ => rfl
  simp only [col, Data.fixedT, idx_eq_iff D hx hq, idx_eq_iff D hx hl]
  by_cases hq' : x = C.q
  · simp only [ite_eq_left hq', Data.lowSlot, hv, small_iff, height, Data.ht]
    simp only [Int.cast_ite, Int.cast_zero]
  simp only [ite_eq_right hq']
  by_cases hl' : x = C.l
  · simp only [ite_eq_left hl', Int.cast_ite, Int.cast_zero, Data.highSlot, hv, hh]
  simp only [ite_eq_right hl', Data.tangent, a_idx D hx, hv]
  by_cases hm : m = 1
  · rw [allowable, ite_eq_left hm] at hz
    have hj := of_decide_eq_true hz
    have he : pair D.p (vec D.r x) z = D.pairing (vec D.r x) ⟨z,hj⟩ :=
      pair_eq D _ ⟨z,hj⟩
    simp only [ite_eq_left hm, he, coord, dite_eq_left hj, Int.cast_ite, Int.cast_zero, Int.cast_neg, hh]
  · simp only [ite_eq_right hm, coord, height, Data.ht, isRoot_iff, and_comm,
      back_eq, Int.cast_ite, Int.cast_mul, sign_eq, Int.cast_natCast, Int.cast_zero]

end Jet.Lin

end
end

section

/-!
Each record is a positive root, its modified weight, a nonzero Cartan pairing,
and an integer linear combination of coordinates recovering that variable.
The scalar tests only call col on the matching weight layer.
-/
noncomputable section
open scoped Classical
namespace Jet.Lin

def info (p r : ℕ) (C : Pivots) (e : Record) : Bool :=
  (band p r C e.1 == (e.2.1 : ℤ)) &&
  (decide ((height (vec r e.1)).toNat ≤ 29) &&
  (decide (e.2.2.1 < r) &&
  (decide (pair p (vec r e.1) e.2.2.1 % p ≠ 0) &&
   e.2.2.2.all (fun z => allowable p r e.2.1 z.1))))

def dotZ (p r : ℕ) (C : Pivots) (e f : Record) : ℤ :=
  (e.2.2.2.map fun z => z.2 * col p r C f.1 e.2.1 z.1).sum

def passes (p r : ℕ) (C : Pivots) (e f : Record) : Bool :=
  if e.2.1 = f.2.1 then
    (dotZ p r C e f - (if f.1 = e.1 then (1 : ℤ) else 0)) % p == 0
  else true

structure RankCert (p r n : ℕ) (C : Pivots) (T : List Record) : Prop where
  roots : checked p r n (T.map Prod.fst)
  q : good p r C.q
  l : good p r C.l
  basic : T.all (info p r C)
  rows : T.all fun e => T.all (passes p r C e)

variable (D : Jet.Data) {k : Type} [Field k] [CharP k D.p]
  {C : Pivots} {T : List Record}

theorem info_iff {p r : ℕ} {c : Pivots} {e : Record} :
    info p r c e ↔
      band p r c e.1 = e.2.1 ∧ (height (vec r e.1)).toNat ≤ 29 ∧ e.2.2.1 < r ∧
      pair p (vec r e.1) e.2.2.1 % p ≠ 0 ∧
      ∀ z ∈ e.2.2.2, allowable p r e.2.1 z.1 := by
  simp only [info, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_iff, List.all_eq_true]

theorem RC_good (h : RankCert D.p D.r D.n C T) {e : Record} (he : e ∈ T) :
    good D.p D.r e.1 := good_of_mem D h.roots (List.mem_map_of_mem he)

theorem RC_hit (h : RankCert D.p D.r D.n C T) (i : D.I) :
    ∃ e ∈ T, i = idx D e.1 := by
  obtain ⟨x,hx,hi⟩ := covers D h.roots i
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact ⟨e, he, D.inj (hi.trans (a_idx D (RC_good D h he)).symm)⟩

theorem RC_bottom (h : RankCert D.p D.r D.n C T) (i : D.I) : D.wt i ≤ 29 := by
  obtain ⟨e,he,rfl⟩ := RC_hit D h i
  rw [wt_idx D (RC_good D h he)]
  exact (info_iff.mp (List.all_eq_true.mp h.basic e he)).2.1

theorem RC_reg (h : RankCert D.p D.r D.n C T) (i : D.I) :
    ∃ j : Fin D.r, (D.pairing (D.a i) j : k) ≠ 0 := by
  obtain ⟨e,he,rfl⟩ := RC_hit D h i
  obtain ⟨_, _, hlt, hpair, _⟩ := info_iff.mp (List.all_eq_true.mp h.basic e he)
  refine ⟨⟨e.2.2.1,hlt⟩, ?_⟩
  rw [a_idx D (RC_good D h he), ← pair_eq, Ne, cast_test D]
  exact hpair

theorem RC_dot (h : RankCert D.p D.r D.n C T) {e f : Record} (he : e ∈ T) (hf : f ∈ T) :
    (dotZ D.p D.r C e f : k) = if f.1 = e.1 then 1 else 0 := by
  by_cases hw : e.2.1 = f.2.1
  · have ht := List.all_eq_true.mp (List.all_eq_true.mp h.rows e he) f hf
    rw [passes, ite_eq_left hw] at ht
    have hh := cast_sub_test D (k := k) (eq_of_beq ht)
    simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using hh
  · obtain ⟨ha, _, _, _, hz⟩ := info_iff.mp (List.all_eq_true.mp h.basic e he)
    have hb := (info_iff.mp (List.all_eq_true.mp h.basic f hf)).1
    have hne : band D.p D.r C f.1 ≠ e.2.1 := by omega
    have hx : f.1 ≠ e.1 := by
      intro hfe
      rw [hfe, ha] at hne
      exact hne rfl
    have hzero : dotZ D.p D.r C e f = 0 := by
      unfold dotZ
      apply List.sum_eq_zero
      intro z hz'
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz'
      rw [col_zero C f.1 (hz j hj) hne, mul_zero]
    simp [hzero, hx]

def applyRow (m : ℕ) (L : Support) (F : D.J → k) : k :=
  (L.map fun z => (z.2 : k) * F (coord D m z.1)).sum

def coeffs (k : Type) [Field k] (C : Pivots) : D.I → D.J → k :=
  D.fixedT (idx D C.q) (idx D C.l) (C.u : k) (C.v : k)

theorem RC_row (h : RankCert D.p D.r D.n C T) {e : Record} (he : e ∈ T)
    (i : D.I) : applyRow D e.2.1 e.2.2.2 (coeffs D k C i) =
      if i = idx D e.1 then 1 else 0 := by
  obtain ⟨f,hf,rfl⟩ := RC_hit D h i
  have ha := RC_good D h he
  have hb := RC_good D h hf
  obtain ⟨_, _, _, _, hz⟩ := info_iff.mp (List.all_eq_true.mp h.basic e he)
  simp only [idx_eq_iff D hb ha]
  rw [← RC_dot D h he hf, dotZ, Int.cast_list_sum, List.map_map, applyRow]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hmem
  simp only [Function.comp_apply, Int.cast_mul, col_cast D C hb h.q h.l (hz z hmem), coeffs]

omit [CharP k D.p] in
theorem sum_applyRow (m : ℕ) (L : Support) (F : D.I → D.J → k) (x : D.I → k)
    (hx : ∀ j, ∑ i, x i * F i j = 0) :
    ∑ i, x i * applyRow D m L (F i) = 0 := by
  unfold applyRow
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih, add_zero]
    simp_rw [show ∀ i, x i * ((z.2 : k) * F i (coord D m z.1)) =
        z.2 * (x i * F i (coord D m z.1)) from fun _ => mul_left_comm _ _ _]
    rw [← Finset.mul_sum, hx, mul_zero]

theorem RC_rank (h : RankCert D.p D.r D.n C T) (x : D.I → k)
    (hx : ∀ j, ∑ i, x i * D.fixedT (idx D C.q) (idx D C.l) (C.u : k) (C.v : k) i j = 0) :
    x = 0 := by
  funext i
  obtain ⟨e,he,rfl⟩ := RC_hit D h i
  have hh := sum_applyRow D e.2.1 e.2.2.2 (coeffs D k C) x hx
  simpa only [RC_row D h he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.zero_apply] using hh

end Jet.Lin

end
end

section

/-!
Sparse monomials in a row covector. The exponent is tracked as a natural
number and coefficients stay integral up to the final characteristic test.
-/
noncomputable section
open scoped Classical
namespace Jet.Lin

abbrev Mon (r : ℕ) := Vec r × ℕ × ℤ
abbrev Step := ℕ × ℕ × ℤ

def side (p : ℕ) {r : ℕ} (y : Mon r) (e : Step) (d : ℕ) : List (Mon r) :=
  let a := vec r e.1
  let w := y.1 - d • a
  if isRoot p w then
    [(w, y.2.1 + e.2.1 * d, y.2.2 * signZ p a w *
      (Nat.choose (back p a w + d) d : ℤ) * e.2.2 ^ d)]
  else []

def push (p : ℕ) {r : ℕ} (y : Mon r) (e : Step) : List (Mon r) :=
  y :: (side p y e 1 ++ side p y e 2 ++ side p y e 3)

def move (p : ℕ) {r : ℕ} (ys : List (Mon r)) (e : Step) : List (Mon r) :=
  ys.flatMap fun y => push p y e

def beginRows (r : ℕ) : List (Mon r) :=
  (List.finRange r).map fun i => (simple r i.val, 0, 1)

def expand (p r : ℕ) (A : Chain) : List (Mon r) := A.foldl (move p) (beginRows r)

variable (D : Jet.Data) {k : Type} [Field k]

def atom (t : k) (y : Mon D.r) (j : D.J) : k :=
  if y.1 = D.root j then (y.2.2 : k) * t ^ y.2.1 else 0

def readRows (t : k) (ys : List (Mon D.r)) : D.J → k := (ys.map (atom D t)).sum

theorem read_cons (t : k) (y : Mon D.r) (ys : List (Mon D.r)) :
    readRows D t (y :: ys) = atom D t y + readRows D t ys := by
  simp [readRows]

theorem read_append (t : k) (ys zs : List (Mon D.r)) :
    readRows D t (ys ++ zs) = readRows D t ys + readRows D t zs := by
  simp [readRows]

def shiftEntry (a : D.V) (s : k) (v : D.V) (j : D.J) (d : ℕ) : k :=
  let w := D.root j
  if D.rt w ∧ v = w + d • a then
    (signZ D.p a w : k) * (Nat.choose (back D.p a w + d) d : k) * s ^ d
  else 0

theorem read_side (t : k) (y : Mon D.r) (e : Step) (d : ℕ) (j : D.J) :
    readRows D t (side D.p y e d) j =
      ((y.2.2 : k) * t ^ y.2.1) *
      shiftEntry D (vec D.r e.1) (e.2.2 * t ^ e.2.1) y.1 j d := by
  by_cases h : y.1 = D.root j + d • vec D.r e.1
  · have hw : y.1 - d • vec D.r e.1 = D.root j := sub_eq_iff_eq_add.mpr h
    simp only [side, hw]
    by_cases hr : D.rt (D.root j)
    · rw [ite_eq_left ((isRoot_iff D _).mpr hr)]
      simp only [readRows, List.map_singleton, List.sum_singleton, atom, ite_true,
        shiftEntry, h, hr, and_self, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow, pow_add, pow_mul, mul_pow]
      ring
    · rw [ite_eq_right (mt (isRoot_iff D _).mp hr)]
      simp [hr, readRows, shiftEntry]
  · have hw : y.1 - d • vec D.r e.1 ≠ D.root j := fun he => h (sub_eq_iff_eq_add.mp he)
    simp only [side, shiftEntry, h, and_false, ite_false, mul_zero]
    split <;> simp only [readRows, List.map_singleton, List.sum_singleton,
      atom, ite_eq_right hw, List.map_nil, List.sum_nil, Pi.zero_apply]

theorem ht0 : D.ht 0 = 0 := by simp [Data.ht]

theorem not_root_zero : ¬ D.rt 0 := fun h => D.rt_ht_ne h (ht0 D)

theorem row_uniq {l : Bool × D.I} {j : D.J} :
    D.root (.inr l) = D.root j ↔ (.inr l : D.J) = j := by
  cases j with
  | inl i =>
    have hn : D.root (.inr l) ≠ 0 := fun h => not_root_zero D (h ▸ D.rt_root l)
    simpa only [show D.root (.inl i) = 0 by rfl, Sum.inr_ne_inl, iff_false] using hn
  | inr j =>
    constructor
    · intro h
      exact congrArg Sum.inr (D.root_inr_injective h)
    · exact congrArg D.root

theorem row_entries (a : D.V) (s : k) (l : Bool × D.I) (j : D.J)
    (hl : D.ht (D.root (.inr l)) ≤ 1) (ha : 1 < D.ht a) :
    D.step a s (.inr l) j = (if (.inr l : D.J) = j then (1 : k) else 0) +
      ∑ d ∈ Finset.Icc 1 3, shiftEntry D a s (D.root (.inr l)) j d := by
  have h0 : D.root (.inr l) ≠ 0 := fun h => not_root_zero D (h ▸ D.rt_root l)
  have h1 : D.root (.inr l) ≠ a := by intro h; rw [h] at hl; omega
  have h2 : D.root (.inr l) ≠ a + a := by intro h; rw [h, D.ht_add] at hl; omega
  cases j with
  | inl i =>
    simp [Data.step, h1, shiftEntry, show D.root (.inl i) = 0 by rfl, not_root_zero]
  | inr j =>
    by_cases h : D.root (.inr j) = -a
    · have hi : Finset.Icc (1 : ℕ) 3 = {1,2,3} := by decide
      have e2 : -a + 2*a = a := by ring
      have e3 : -a + 3*a = a+a := by ring
      simp [Data.step, shiftEntry, h, h0, h1, h2, hi, e2, e3]
    · simp [Data.step, shiftEntry, D.rt_root j, h, sign_eq, back_eq]

theorem atom_step (t : k) (y : Mon D.r) (e : Step)
    (hr : D.rt y.1) (hy : D.ht y.1 ≤ 1) (ha : 1 < D.ht (vec D.r e.1)) :
    Matrix.vecMul (atom D t y) (D.step (vec D.r e.1) (e.2.2 * t ^ e.2.1)) =
      readRows D t (push D.p y e) := by
  obtain ⟨l,hl⟩ := D.rt_exists hr
  have he : D.ht (D.root (.inr l)) ≤ 1 := hl.symm ▸ hy
  have hi : Finset.Icc (1 : ℕ) 3 = {1,2,3} := by decide
  funext j
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (.inr l)]
  · simp only [row_entries D _ _ _ _ he ha, push, read_cons, read_append,
      Pi.add_apply, read_side, atom, ← hl, row_uniq, ite_true, hi]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, or_false, Nat.reduceEqDiff, not_false_eq_true]
    split <;> ring
  · intro b _ hb
    simp [atom, ← hl, row_uniq, Ne.symm hb]
  · simp

end Jet.Lin

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Lin

variable (D : Jet.Data) {k : Type} [Field k]

def below (L : List (Mon D.r)) : Prop := ∀ y ∈ L, D.rt y.1 ∧ D.ht y.1 ≤ 1

theorem simple_eq (i : Fin D.r) : simple D.r i.val = D.e i := by
  ext j
  simp [simple, Data.e, Fin.val_inj]

theorem below_initial : below D (beginRows D.r) := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  simp only [simple_eq, D.rt_e, D.ht_e, le_refl, and_self]

theorem below_side (y : Mon D.r) (e : Step) (d : ℕ) (hy : D.ht y.1 ≤ 1)
    (ha : 1 < D.ht (vec D.r e.1)) : below D (side D.p y e d) := by
  intro z hz
  simp only [side] at hz
  split at hz
  · rename_i h
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨(isRoot_iff D _).mp h, ?_⟩
    have hs : D.ht (y.1 - d • vec D.r e.1) =
        D.ht y.1 - (d : ℤ) * D.ht (vec D.r e.1) := by
      simp [Data.ht, Finset.sum_sub_distrib, Finset.mul_sum]
    exact hs.trans_le (sub_le_self _ (mul_nonneg (by omega) (by omega)) |>.trans hy)
  · contradiction

theorem below_move (ys : List (Mon D.r)) (e : Step) (hy : below D ys)
    (ha : 1 < D.ht (vec D.r e.1)) : below D (move D.p ys e) := by
  intro z hz
  obtain ⟨y, hmem, hz⟩ := List.mem_flatMap.mp hz
  have hb := hy y hmem
  simp only [push, List.mem_cons, List.mem_append] at hz
  rcases hz with rfl | ((hz|hz)|hz)
  · exact hb
  · exact below_side D y e 1 hb.2 ha z hz
  · exact below_side D y e 2 hb.2 ha z hz
  · exact below_side D y e 3 hb.2 ha z hz

theorem read_move (t : k) (ys : List (Mon D.r)) (e : Step) (hy : below D ys)
    (ha : 1 < D.ht (vec D.r e.1)) :
    Matrix.vecMul (readRows D t ys) (D.step (vec D.r e.1) (e.2.2 * t ^ e.2.1)) =
      readRows D t (move D.p ys e) := by
  induction ys with
  | nil => simp [move, readRows]
  | cons y ys ih =>
    have hb := hy y List.mem_cons_self
    have hr : below D ys := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    rw [read_cons, Matrix.add_vecMul, atom_step D t y e hb.1 hb.2 ha, ih hr]
    simp only [move, List.flatMap_cons, read_append]

theorem simple_of_one (j : D.J) (h : D.ht (D.root j) = 1) :
    ∃ i : Fin D.r, D.root j = D.e i := by
  have hr : D.rt (D.root j) := by
    cases j with
    | inl i => rw [show D.root (.inl i) = 0 by rfl, ht0] at h; omega
    | inr b => exact D.rt_root b
  have hn := D.rt_pos hr (by omega)
  have hs : ∑ i, D.root j i = 1 := h
  obtain ⟨i,hi,hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, D.root j i ≠ 0 by omega)
  have hnn := hn i
  have hle := Finset.single_le_sum (f := D.root j) (fun a _ => hn a) hi
  have he : D.root j i = 1 := by omega
  have hz : ∑ a ∈ Finset.univ.erase i, D.root j a = 0 := by
    rw [Finset.sum_erase_eq_sub hi, hs, he, sub_self]
  refine ⟨i, funext fun a => ?_⟩
  by_cases ha : i = a
  · subst a
    simpa [Data.e] using he
  · simp only [Data.e, ite_eq_right ha]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hn a)).mp hz a
      (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ _⟩)

theorem read_initial (t : k) : readRows D t (beginRows D.r) = D.ξ := by
  funext j
  rw [readRows, beginRows, List.map_map, ← List.ofFn_eq_map,
      List.sum_ofFn, Finset.sum_apply]
  simp only [Function.comp_apply, atom, simple_eq, pow_zero, Int.cast_one, one_mul, Data.ξ]
  by_cases h : D.ht (D.root j) = 1
  · obtain ⟨i,hi⟩ := simple_of_one D j h
    rw [ite_eq_left h, Finset.sum_eq_single i]
    · simp [hi]
    · intro a _ ha
      have hn : D.e a ≠ D.root j := by
        rw [hi]
        intro he
        have hh := congrFun he i
        simp [Data.e, ha] at hh
      exact ite_eq_right hn
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    have he : D.e i ≠ D.root j := by
      intro hh
      exact h (hh ▸ D.ht_e i)
    exact ite_eq_right he

theorem read_chain (A : Chain) (t : k) (ys : List (Mon D.r)) (hy : below D ys)
    (hA : ∀ e ∈ A, good D.p D.r e.1 ∧ 1 < height (vec D.r e.1)) :
    Matrix.vecMul (readRows D t ys) (D.arc (realize D k A) t) =
      readRows D t (A.foldl (move D.p) ys) := by
  induction A generalizing ys with
  | nil => simp [realize, Data.arc]
  | cons e A ih =>
    obtain ⟨hg, ha⟩ := hA e List.mem_cons_self
    have hr := fun z (hz : z ∈ A) => hA z (List.mem_cons_of_mem _ hz)
    simp only [realize, Data.arc, List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← Matrix.vecMul_vecMul, a_idx D hg, read_move D t ys e hy ha]
    exact ih _ (below_move D ys e hy ha) hr

theorem read_expansion (A : Chain) (t : k)
    (hA : ∀ e ∈ A, good D.p D.r e.1 ∧ 1 < height (vec D.r e.1)) :
    Matrix.vecMul D.ξ (D.arc (realize D k A) t) = readRows D t (expand D.p D.r A) := by
  rw [← read_initial D t]
  exact read_chain D A t _ (below_initial D) hA

end Jet.Lin

end
end

section

/-! Group equal root/degree monomials before reducing their coefficients mod p. -/
noncomputable section
open scoped Classical
namespace Jet.Lin

abbrev Key (r : ℕ) := Vec r × ℕ

def key {r : ℕ} (y : Mon r) : Key r := (y.1, y.2.1)

def eqVec {r : ℕ} (v w : Vec r) : Bool :=
  (List.finRange r).all fun i => v i == w i

def eqKey {r : ℕ} (a b : Key r) : Bool := (a.2 == b.2) && eqVec a.1 b.1

theorem eqVec_iff {r : ℕ} (v w : Vec r) : eqVec v w ↔ v = w := by
  simp [eqVec, List.all_eq_true, funext_iff]

theorem eqKey_iff {r : ℕ} (a b : Key r) : eqKey a b ↔ a = b := by
  simp [eqKey, eqVec_iff, Prod.ext_iff, and_comm]

def coefficient {r : ℕ} (ys : List (Mon r)) (b : Key r) : ℤ :=
  (ys.map fun y => if eqKey (key y) b then y.2.2 else 0).sum

def balanced (p : ℕ) {r : ℕ} (ys : List (Mon r)) : Bool :=
  ys.all fun y => coefficient ys (key y) % p == 0

def opposite {r : ℕ} (y : Mon r) : Mon r := (y.1, y.2.1, -y.2.2)

def residual (p r : ℕ) (A : Chain) (z : ℕ) (c : ℤ) : List (Mon r) :=
  expand p r A ++ (beginRows r).map opposite ++ [(-vec r z, p, -c)]

variable (D : Jet.Data) {k : Type} [Field k]

theorem coefficient_cons (y : Mon D.r) (ys : List (Mon D.r)) (b : Key D.r) :
    coefficient (y :: ys) b = (if key y = b then y.2.2 else 0) + coefficient ys b := by
  simp [coefficient, eqKey_iff]

theorem regroup (t : k) (ys : List (Mon D.r)) (S : Finset (Key D.r))
    (hS : ∀ y ∈ ys, key y ∈ S) :
    readRows D t ys = ∑ b ∈ S, (coefficient ys b : k) • atom D t (b.1, b.2, 1) := by
  induction ys with
  | nil => simp [readRows, coefficient]
  | cons y ys ih =>
    have hk := hS y List.mem_cons_self
    have ht : ∀ z ∈ ys, key z ∈ S := fun z hz => hS z (List.mem_cons_of_mem _ hz)
    rw [read_cons, ih ht]
    simp only [coefficient_cons D, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem (key y) hk]
    · funext j
      simp [key, atom, mul_ite]
    · intro b _ hb
      simp [Ne.symm hb]

theorem balanced_zero [CharP k D.p] (t : k) {ys : List (Mon D.r)} (h : balanced D.p ys) :
    readRows D t ys = 0 := by
  rw [regroup D t ys (ys.map key).toFinset
    (fun y hy => List.mem_toFinset.mpr (List.mem_map_of_mem hy))]
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have hc := (cast_test D (k := k) _).mpr (eq_of_beq (List.all_eq_true.mp h y hy))
  rw [hc, zero_smul]

theorem read_opposite (t : k) (ys : List (Mon D.r)) :
    readRows D t (ys.map opposite) = -readRows D t ys := by
  induction ys with
  | nil => simp [readRows]
  | cons y ys ih =>
    rw [List.map_cons, read_cons, read_cons, ih, neg_add]
    have he : atom D t (opposite y) = -atom D t y := by
      funext j
      simp [atom, opposite, neg_ite]
    rw [he]

theorem read_result [CharP k D.p] (t : k) (A : Chain) (z : ℕ) (c : ℤ)
    (hg : ∀ e ∈ A, good D.p D.r e.1 ∧ 1 < height (vec D.r e.1))
    (hb : balanced D.p (residual D.p D.r A z c)) (j : D.J) :
    Matrix.vecMul D.ξ (D.arc (realize D k A) t) j =
      D.ξ j + if -vec D.r z = D.root j then t ^ D.p * (c : k) else 0 := by
  have h := balanced_zero D t hb
  rw [residual, read_append, read_append, read_opposite, read_initial,
    read_cons, show readRows D t [] = 0 by simp [readRows], add_zero] at h
  have hj := congrFun h j
  rw [read_expansion D A t hg]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, atom, Int.cast_neg] at hj
  split <;> rename_i he
  · rw [ite_eq_left he] at hj
    linear_combination hj
  · rw [ite_eq_right he] at hj
    linear_combination hj

end Jet.Lin

end
end

section

/-! Match the two exceptional rows with the slots in the statement. -/
noncomputable section
open scoped Classical
namespace Jet.Lin

def locations (r : ℕ) (T : List Record) : List (Vec r) :=
  (0 : Vec r) :: (T.map (fun e => vec r e.1) ++ T.map (fun e => -vec r e.1))

def slot (p : ℕ) {r : ℕ} (high : Bool) (v : Vec r) : Bool :=
  if high then height v == -29
  else small p v && (height v == 1 - (↑(p*(p+1)) : ℤ))

def target (p r : ℕ) (T : List Record) (high : Bool) (z : ℕ) : Bool :=
  (locations r T).all fun v => (eqVec (-vec r z) v == slot p high v)

def admissible (p r h : ℕ) (low : Bool) (e : Step) : Bool :=
  good p r e.1 && (decide (1 < height (vec r e.1)) &&
    (((height (vec r e.1)).toNat == h * e.2.1) &&
      (if low then small p (vec r e.1) else true)))

def leading (A : Chain) (q : ℕ) : ℤ :=
  (A.map (fun e => if e.1 = q ∧ e.2.1 = 1 then e.2.2 else 0)).sum

def shape (p r : ℕ) (C : Pivots) : Prop :=
  (height (vec r C.q)).toNat = p + 1 ∧
  (if r = 8 then (height (vec r C.l)).toNat = 10 else C.l = C.q) ∧
  C.u % p ≠ 0 ∧
  (if r = 8 then C.v % p ≠ 0 else C.v = 0) ∧
  C.A.all (admissible p r (p+1) true) ∧
  C.B.all (admissible p r 10 false) ∧
  leading C.A C.q = 1 ∧
  (if r = 8 then leading C.B C.l = 1 else C.B = [])

instance (p r : ℕ) (C : Pivots) : Decidable (shape p r C) := by
  unfold shape
  infer_instance

structure Proof (p r n : ℕ) (C : Pivots) (T : List Record) (z w : ℕ) : Prop where
  rank : RankCert p r n C T
  data : shape p r C
  low : target p r T false z
  high : r = 8 → target p r T true w
  actA : balanced p (residual p r C.A z C.u)
  actB : r = 8 → balanced p (residual p r C.B w C.v)

variable (D : Jet.Data) {k : Type} [Field k]
  {C : Pivots} {T : List Record} {z w : ℕ}

theorem located (h : RankCert D.p D.r D.n C T) (j : D.J) :
    D.root j ∈ locations D.r T := by
  cases j with
  | inl i => exact List.mem_cons_self
  | inr b =>
    rcases b with ⟨b,i⟩
    obtain ⟨e,he,rfl⟩ := RC_hit D h i
    have ha := a_idx D (RC_good D h he)
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    cases b with
    | true => exact Or.inl (List.mem_map.mpr ⟨e, he, ha.symm⟩)
    | false => exact Or.inr (List.mem_map.mpr ⟨e, he, congrArg Neg.neg ha.symm⟩)

theorem locate_iff (h : RankCert D.p D.r D.n C T) {high : Bool}
    (hs : target D.p D.r T high z) (j : D.J) :
    -vec D.r z = D.root j ↔ slot D.p high (D.root j) := by
  have hh := eq_of_beq (List.all_eq_true.mp hs (D.root j) (located D h j))
  rw [← eqVec_iff, hh]

theorem adm_iff {p r m : ℕ} {low : Bool} {e : Step} :
    admissible p r m low e ↔
      good p r e.1 ∧ 1 < height (vec r e.1) ∧ (height (vec r e.1)).toNat = m * e.2.1 ∧
        (if low then small p (vec r e.1) else true) = true := by
  simp only [admissible, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_iff]

theorem adm_chain {A : Chain} {m : ℕ} {low : Bool}
    (h : A.all (admissible D.p D.r m low)) :
    ∀ e ∈ A, good D.p D.r e.1 ∧ 1 < height (vec D.r e.1) := by
  intro e he
  obtain ⟨hg, hh, _⟩ := adm_iff.mp (List.all_eq_true.mp h e he)
  exact ⟨hg,hh⟩

theorem arc_leading {A : Chain} {m x : ℕ} {low : Bool}
    (ha : A.all (admissible D.p D.r m low)) (hx : good D.p D.r x) :
    D.arcLin (realize D k A) (idx D x) = (leading A x : k) := by
  rw [Data.arcLin, realize, List.map_map, leading, Int.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, idx_eq_iff D (adm_chain D ha e he).1 hx,
    Int.cast_ite, Int.cast_zero]

theorem act_low [CharP k D.p] (h : Proof D.p D.r D.n C T z w) (t : k) (j : D.J) :
    Matrix.vecMul D.ξ (D.arc (realize D k C.A) t) j =
      D.ξ j + D.lowSlot (t ^ D.p * (C.u : k)) j := by
  have hg := adm_chain D h.data.2.2.2.2.1
  have hs := locate_iff D h.rank h.low j
  simp only [slot, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff, beq_iff_eq,
    small_iff] at hs
  rw [read_result D t C.A z C.u hg h.actA j]
  change -vec D.r z = D.root j ↔ D.lev (D.root j) ∧
    D.ht (D.root j) = 1 - (↑(D.p*(D.p+1)) : ℤ) at hs
  simp only [Data.lowSlot, hs]

theorem act_high [CharP k D.p] (h : Proof D.p D.r D.n C T z w) (t : k) (j : D.J) :
    Matrix.vecMul D.ξ (D.arc (realize D k C.B) t) j =
      D.ξ j + D.highSlot (t ^ D.p * (C.v : k)) j := by
  obtain ⟨_, _, _, hv, _, hb, _, hl⟩ := h.data
  by_cases h8 : D.r = 8
  · have hs := locate_iff D h.rank (h.high h8) j
    simp only [slot, ite_true, beq_iff_eq] at hs
    rw [read_result D t C.B w C.v (adm_chain D hb) (h.actB h8) j]
    change -vec D.r w = D.root j ↔ D.ht (D.root j) = -29 at hs
    simp only [Data.highSlot, hs]
  · rw [ite_eq_right h8] at hv hl
    simp [realize, Data.arc, Data.highSlot, hv, hl]

end Jet.Lin

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Lin

def specFromProof (D : Jet.Data) (k : Type) [Field k] [CharP k D.p]
    {C : Pivots} {T : List Record} {z w : ℕ} (h : Proof D.p D.r D.n C T z w) :
    D.Spec k where
  q := idx D C.q
  l := idx D C.l
  u := C.u
  v := C.v
  A := realize D k C.A
  B := realize D k C.B
  wq := by
    rw [wt_idx D h.rank.q]
    exact h.data.1
  wl := by
    have hl := h.data.2.1
    by_cases h8 : D.r = 8
    · rw [ite_eq_left h8, wt_idx D h.rank.l]
      rwa [ite_eq_left h8] at hl
    · rw [ite_eq_right h8, idx_eq_iff D h.rank.l h.rank.q]
      rwa [ite_eq_right h8] at hl
  hu := by
    rw [Ne, cast_test D]
    exact h.data.2.2.1
  hv := by
    have hv := h.data.2.2.2.1
    by_cases h8 : D.r = 8
    · rw [ite_eq_left h8, Ne, cast_test D]
      rwa [ite_eq_left h8] at hv
    · rw [ite_eq_right h8] at hv
      rw [ite_eq_right h8, hv, Int.cast_zero]
  reg := RC_reg D h.rank
  rank := RC_rank D h.rank
  Aw := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hg, _, hm, hs⟩ := adm_iff.mp (List.all_eq_true.mp h.data.2.2.2.2.1 e he)
    exact ⟨(wt_idx D hg).trans hm, (a_idx D hg).symm ▸ (small_iff D _).mp hs⟩
  Bw := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hg, _, hm, _⟩ := adm_iff.mp (List.all_eq_true.mp h.data.2.2.2.2.2.1 e he)
    exact (wt_idx D hg).trans hm
  Aq := by
    obtain ⟨_, _, _, _, ha, _, he, _⟩ := h.data
    rw [arc_leading D ha h.rank.q, he, Int.cast_one]
  Bl := by
    obtain ⟨_, _, _, _, _, hb, _, hl⟩ := h.data
    by_cases h8 : D.r = 8
    · rw [ite_eq_left h8] at hl
      rw [ite_eq_left h8, arc_leading D hb h.rank.l, hl, Int.cast_one]
    · rw [ite_eq_right h8] at hl
      simp [h8, realize, hl]
  actA := act_low D h
  actB := act_high D h
  bottom := RC_bottom D h.rank

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

def pivots4 : Pivots where
  q := 111
  l := 111
  u := 1
  v := 0
  A := [(111,1,1), (120,1,1)]
  B := []

def table4 : List Record := [
  (1,1,2,[(2,1)]),
  (10,1,1,[(3,1)]),
  (100,1,0,[(0,1)]),
  (1000,1,1,[(1,1),(3,1)]),
  (11,2,1,[(1,1)]),
  (110,2,0,[(100,1),(1000,1)]),
  (1100,2,0,[(1000,1)]),
  (111,6,0,[(122,1),(1121,1)]),
  (120,3,0,[(110,1)]),
  (1110,3,0,[(1100,1)]),
  (121,4,0,[(111,1)]),
  (1111,4,0,[(111,1),(120,1),(1110,1)]),
  (1120,4,0,[(111,1),(120,1)]),
  (122,5,0,[(121,1)]),
  (1121,5,0,[(1111,1)]),
  (1220,5,1,[(1111,1),(1120,1)]),
  (1122,6,0,[(1121,1)]),
  (1221,6,1,[(1220,1)]),
  (1222,7,1,[(1122,1)]),
  (1231,7,2,[(1122,1),(1221,1)]),
  (1232,8,3,[(1222,1)]),
  (1242,9,1,[(1232,1)]),
  (1342,10,0,[(1242,1)]),
  (2342,11,0,[(1342,1)])]

set_option maxHeartbeats 50000000 in
theorem checked4table : checked 2 4 24 (table4.map Prod.fst) := by
  decide +kernel

set_option maxHeartbeats 50000000 in
theorem basic4 : table4.all (info 2 4 pivots4) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows4 : table4.all fun e => table4.all (passes 2 4 pivots4 e) := by
  decide +kernel

theorem rank4 : RankCert 2 4 24 pivots4 table4 where
  roots := checked4table
  q := by decide +kernel
  l := by decide +kernel
  basic := basic4
  rows := rows4

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

set_option maxHeartbeats 20000000 in
theorem balance4 : balanced 2 (residual 2 4 pivots4.A 122 pivots4.u) := by
  decide +kernel

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

def pivots7 : Pivots where
  q := 1110100
  l := 1110100
  u := 2
  v := 0
  A := [(1010110,1,1), (1011100,1,1), (1100110,1,2), (1110100,1,1), (1111000,1,2), (2111210,2,1), (2121110,2,1)]
  B := []

def table7 : List Record := [
  (1,1,5,[(2,1),(3,2),(4,2),(5,1)]),
  (10,1,4,[(2,2),(3,1),(4,1),(5,2),(6,1)]),
  (100,1,0,[(5,1),(6,2)]),
  (1000,1,2,[(0,2),(1,1),(3,1),(5,1),(6,2)]),
  (10000,1,0,[(0,1),(1,2),(5,2),(6,1)]),
  (100000,1,0,[(1,1),(2,2),(3,1)]),
  (1000000,1,0,[(2,1),(3,2)]),
  (11,2,4,[(1,1)]),
  (110,2,0,[(1,1),(10,1)]),
  (11000,2,0,[(1000,1)]),
  (1000100,2,0,[(1,1),(10,1),(100,1)]),
  (1010000,2,0,[(1000,1),(10000,1)]),
  (1100000,2,0,[(100000,1)]),
  (111,3,0,[(11,1)]),
  (1000110,3,0,[(11,1),(110,1)]),
  (1010100,3,1,[(11,1),(110,1),(11000,1),(1000100,1),(1010000,1),(1100000,2)]),
  (1011000,3,0,[(11000,1)]),
  (1100100,3,1,[(11,1),(110,1),(11000,2),(1000100,1),(1010000,2),(1100000,1)]),
  (1110000,3,1,[(11,2),(110,2),(11000,1),(1000100,2),(1010000,1),(1100000,1)]),
  (1000111,4,0,[(111,1)]),
  (1010110,4,1,[(111,2),(1000110,2),(1100100,1)]),
  (1011100,4,1,[(1011000,2),(1110000,1)]),
  (1100110,4,1,[(1100100,2)]),
  (1110100,12,0,[(2121221,2),(3121211,2),(3221210,2)]),
  (1111000,4,1,[(1110000,2)]),
  (1010111,5,1,[(1000111,1),(1010110,1),(1011100,2),(1100110,2),(1111000,1)]),
  (1011110,5,1,[(1011100,2),(1111000,1)]),
  (1100111,5,1,[(1000111,1),(1010110,2),(1011100,1),(1100110,1),(1111000,2)]),
  (1110110,5,0,[(1000111,2),(1010110,1),(1011100,2),(1100110,1),(1111000,1)]),
  (1111100,5,0,[(1111000,2)]),
  (2110100,5,0,[(1000111,1),(1010110,2),(1011100,1),(1100110,2),(1110100,2)]),
  (1011111,6,1,[(1010111,2),(1100111,1)]),
  (1110111,6,0,[(1100111,2)]),
  (1111110,6,0,[(1010111,1),(1011110,2),(1100111,2)]),
  (2110110,6,0,[(1010111,2),(1011110,1),(1100111,2),(1110110,2)]),
  (2111100,6,0,[(1010111,2),(1011110,1),(1100111,1),(1111100,2)]),
  (1111111,7,0,[(1011111,2)]),
  (2110111,7,0,[(1011111,1),(1110111,2)]),
  (2110210,7,3,[(1011111,1),(1110111,1),(1111110,1),(2110110,2)]),
  (2111110,7,0,[(1011111,1),(1111110,2)]),
  (2121100,7,2,[(1011111,2),(1111110,1),(2111100,2)]),
  (2110211,8,3,[(1111111,1),(2110111,2)]),
  (2111111,8,0,[(1111111,2)]),
  (2111210,8,2,[(1111111,2),(2110111,1),(2110210,2)]),
  (2121110,8,2,[(2121100,2)]),
  (2110221,9,3,[(2110211,2),(2111111,2),(2111210,2),(2121110,1)]),
  (2111211,9,2,[(2111111,1),(2111210,1),(2121110,2)]),
  (2121111,9,2,[(2111111,1),(2111210,2),(2121110,1)]),
  (2121210,9,0,[(2111111,2),(2111210,1),(2121110,1)]),
  (2111221,10,2,[(2110221,2)]),
  (2121211,10,0,[(2121111,2)]),
  (3121210,10,0,[(2121111,2),(2121210,1)]),
  (2121221,11,0,[(2111221,2)]),
  (3121211,11,0,[(2111221,2),(2121211,1)]),
  (3221210,11,1,[(2111221,2),(2121211,1),(3121210,1)]),
  (3121221,12,0,[(2121221,1)]),
  (3221211,12,1,[(2121221,1),(3121211,1)]),
  (3121321,13,1,[(3121221,2),(3221211,2)]),
  (3221221,13,1,[(3221211,2)]),
  (3221321,14,0,[(3121321,1)]),
  (4221321,15,0,[(3221321,2)]),
  (4231321,16,2,[(4221321,1)]),
  (4232321,17,3,[(4231321,1)])]

set_option maxHeartbeats 50000000 in
theorem checked7table : checked 3 7 63 (table7.map Prod.fst) := by
  decide +kernel

set_option maxHeartbeats 50000000 in
theorem basic7 : table7.all (info 3 7 pivots7) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows7 : table7.all fun e => table7.all (passes 3 7 pivots7 e) := by
  decide +kernel

theorem rank7 : RankCert 3 7 63 pivots7 table7 where
  roots := checked7table
  q := by decide +kernel
  l := by decide +kernel
  basic := basic7
  rows := rows7

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

set_option maxHeartbeats 100000000 in
theorem balance7 : balanced 3 (residual 3 7 pivots7.A 3221210 pivots7.u) := by
  decide +kernel

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

def pivots8 : Pivots where
  q := 11101000
  l := 21112111
  u := 2
  v := 1
  A := [(10101100,1,1), (10111000,1,1), (11001100,1,2), (11101000,1,1), (11110000,1,2), (21112100,2,1), (21211100,2,1)]
  B := [(21102211,1,2), (21112111,1,1), (21112210,1,1), (21211111,1,2), (21212110,1,1), (31212100,1,1), (42314321,2,1), (42323321,2,1)]

def table8 : List Record := [
  (1,1,6,[(2,2),(3,1),(4,1),(5,2),(7,1)]),
  (10,1,5,[(2,1),(3,2),(4,2),(5,1)]),
  (100,1,4,[(6,1),(7,2)]),
  (1000,1,0,[(2,2),(3,1),(4,1),(6,2),(7,1)]),
  (10000,1,2,[(0,2),(1,1),(2,2),(3,2),(4,1),(6,2),(7,1)]),
  (100000,1,0,[(0,1),(1,2),(2,1),(3,2),(4,2),(6,1),(7,2)]),
  (1000000,1,0,[(1,1),(2,2),(3,1)]),
  (10000000,1,0,[(2,1),(3,2)]),
  (11,2,5,[(1,1)]),
  (110,2,4,[(1,1),(10,1)]),
  (1100,2,0,[(1,1),(10,1),(100,1)]),
  (110000,2,0,[(10000,1)]),
  (10001000,2,0,[(1,1),(10,1),(100,1),(1000,1)]),
  (10100000,2,0,[(10000,1),(100000,1)]),
  (11000000,2,0,[(1000000,1)]),
  (111,3,4,[(11,1)]),
  (1110,3,0,[(11,1),(110,1)]),
  (10001100,3,0,[(11,1),(110,1),(1100,1)]),
  (10101000,3,1,[(11,1),(110,1),(1100,1),(110000,1),(10001000,1),(10100000,1),(11000000,2)]),
  (10110000,3,0,[(110000,1)]),
  (11001000,3,1,[(11,1),(110,1),(1100,1),(110000,2),(10001000,1),(10100000,2),(11000000,1)]),
  (11100000,3,1,[(11,2),(110,2),(1100,2),(110000,1),(10001000,2),(10100000,1),(11000000,1)]),
  (1111,4,0,[(111,1)]),
  (10001110,4,0,[(111,1),(1110,1)]),
  (10101100,4,1,[(10101000,2),(10110000,1),(11100000,2)]),
  (10111000,4,1,[(10110000,2),(11100000,1)]),
  (11001100,4,1,[(11001000,2)]),
  (11101000,12,0,[(21102221,1),(21112211,2),(21212111,2),(21212210,2),(31212110,2),(32212100,2)]),
  (11110000,4,1,[(11100000,2)]),
  (10001111,5,0,[(1111,1)]),
  (10101110,5,1,[(1111,1),(10001110,1),(10101100,1),(10111000,2),(11001100,2),(11110000,1)]),
  (10111100,5,1,[(10111000,2),(11110000,1)]),
  (11001110,5,1,[(1111,1),(10001110,1),(10101100,2),(10111000,1),(11001100,1),(11110000,2)]),
  (11101100,5,0,[(1111,2),(10001110,2),(10101100,1),(10111000,2),(11001100,1),(11110000,1)]),
  (11111000,5,0,[(11110000,2)]),
  (21101000,5,0,[(1111,1),(10001110,1),(10101100,2),(10111000,1),(11001100,2),(11101000,2)]),
  (10101111,6,1,[(10101110,2),(10111100,1),(11101100,1),(11111000,1),(21101000,2)]),
  (10111110,6,1,[(10001111,2),(10101110,1),(10111100,1),(11001110,1),(11101100,1),(11111000,1),(21101000,2)]),
  (11001111,6,1,[(10001111,2),(10101110,1),(10111100,2),(11101100,2),(11111000,2),(21101000,1)]),
  (11101110,6,0,[(10001111,1),(10101110,2),(10111100,1),(11001110,2),(11101100,1),(11111000,1),(21101000,2)]),
  (11111100,6,0,[(10001111,1),(10101110,2),(10111100,1),(11001110,2),(11101100,2),(11111000,2),(21101000,1)]),
  (21101100,6,0,[(10001111,1),(10101110,2),(10111100,1),(11001110,2),(11101100,2)]),
  (21111000,6,0,[(10001111,2),(10101110,1),(10111100,2),(11001110,1),(11101100,1),(21101000,2)]),
  (10111111,7,1,[(10101111,2),(11001111,1)]),
  (11101111,7,0,[(11001111,2)]),
  (11111110,7,0,[(10101111,1),(10111110,2),(11001111,2)]),
  (21101110,7,0,[(10101111,2),(10111110,1),(11001111,2),(11101110,2)]),
  (21102100,7,3,[(10101111,2),(10111110,1),(11101110,1),(11111100,1),(21101100,2)]),
  (21111100,7,0,[(10101111,2),(10111110,1),(11001111,1),(11111100,2)]),
  (21211000,7,2,[(10101111,1),(10111110,2),(11001111,2),(11111100,1),(21111000,2)]),
  (11111111,8,0,[(10111111,2)]),
  (21101111,8,0,[(10111111,1),(11101111,2)]),
  (21102110,8,3,[(10111111,1),(11101111,1),(11111110,1),(21101110,2)]),
  (21111110,8,0,[(10111111,1),(11111110,2)]),
  (21112100,8,2,[(10111111,2),(11111110,1),(21111100,2),(21211000,1)]),
  (21211100,8,2,[(21211000,2)]),
  (21102111,9,3,[(11111111,1),(21101111,2)]),
  (21102210,9,3,[(21101111,1),(21102110,2),(21111110,2),(21112100,2),(21211100,1)]),
  (21111111,9,0,[(11111111,2)]),
  (21112110,9,2,[(11111111,2),(21111110,1),(21112100,1),(21211100,2)]),
  (21211110,9,2,[(11111111,2),(21111110,1),(21112100,2),(21211100,1)]),
  (21212100,9,0,[(11111111,1),(21111110,2),(21112100,1),(21211100,1)]),
  (21102211,10,3,[(21102111,2)]),
  (21112111,30,2,[(63425432,1)]),
  (21112210,10,2,[(21102111,1),(21102210,2)]),
  (21211111,10,2,[(21111111,2)]),
  (21212110,10,0,[(21111111,1),(21211110,2)]),
  (31212100,10,0,[(21111111,1),(21211110,2),(21212100,1)]),
  (21102221,11,3,[(21102211,2),(21112111,1),(21211111,2)]),
  (21112211,11,2,[(21112111,2),(21211111,1)]),
  (21212111,11,0,[(21211111,2)]),
  (21212210,11,0,[(21112111,1),(21112210,2),(21211111,2)]),
  (31212110,11,0,[(21112111,1),(21112210,2),(21211111,1),(21212110,1)]),
  (32212100,11,1,[(21112111,1),(21112210,2),(21211111,1),(21212110,1),(31212100,1)]),
  (21112221,12,2,[(21102221,2)]),
  (21212211,12,0,[(21102221,1),(21112211,2)]),
  (31212111,12,0,[(21102221,1),(21112211,2),(21212111,1)]),
  (31212210,12,0,[(21102221,1),(21112211,2),(21212210,1)]),
  (32212110,12,1,[(21102221,2),(21112211,1),(21212111,1),(21212210,1),(31212110,1)]),
  (21212221,13,0,[(21112221,2)]),
  (31212211,13,0,[(21112221,2),(21212211,1)]),
  (31213210,13,1,[(21112221,2),(21212211,1),(31212111,2),(31212210,2),(32212110,2)]),
  (32212111,13,1,[(21112221,2),(21212211,1),(31212111,1)]),
  (32212210,13,1,[(21112221,1),(21212211,2),(31212111,2),(32212110,2)]),
  (31212221,14,0,[(21212221,1)]),
  (31213211,14,1,[(21212221,2),(31212211,2),(32212111,2)]),
  (32212211,14,1,[(32212111,2)]),
  (32213210,14,0,[(32212111,1),(32212210,2)]),
  (31213221,15,1,[(31212221,1),(31213211,1),(32212211,1)]),
  (32212221,15,1,[(31212221,2),(31213211,1),(32212211,1)]),
  (32213211,15,0,[(31212221,1),(31213211,2),(32212211,1)]),
  (42213210,15,0,[(31212221,2),(31213211,1),(32212211,2),(32213210,2)]),
  (31213321,16,1,[(31213221,2),(32212221,2)]),
  (32213221,16,0,[(32212221,2)]),
  (42213211,16,0,[(32212221,1),(32213211,2)]),
  (42313210,16,2,[(32212221,1),(32213211,2),(42213210,1)]),
  (32213321,17,0,[(31213321,1)]),
  (42213221,17,0,[(31213321,2),(32213221,2)]),
  (42313211,17,2,[(31213321,2),(32213221,2),(42213211,1)]),
  (42323210,17,3,[(31213321,2),(32213221,2),(42213211,1),(42313210,1)]),
  (42213321,18,0,[(32213321,2)]),
  (42313221,18,2,[(32213321,2),(42213221,1)]),
  (42323211,18,3,[(42323210,2)]),
  (42214321,19,2,[(42213321,2),(42313221,2),(42323211,2)]),
  (42313321,19,2,[(42313221,2),(42323211,2)]),
  (42323221,19,3,[(42323211,2)]),
  (42314321,20,0,[(42214321,1)]),
  (42323321,20,3,[(42323221,2)]),
  (42324321,21,0,[(42323321,2)]),
  (52314321,21,0,[(42314321,1),(42323321,1)]),
  (52324321,22,0,[(42324321,1)]),
  (53314321,22,1,[(42324321,1),(52314321,2)]),
  (52424321,23,1,[(52324321,1),(53314321,1)]),
  (53324321,23,1,[(53314321,1)]),
  (53424321,24,0,[(52424321,2)]),
  (63424321,25,0,[(53424321,2)]),
  (63425321,26,4,[(63424321,1)]),
  (63425421,27,5,[(63425321,1)]),
  (63425431,28,6,[(63425421,1)]),
  (63425432,29,7,[(63425431,1)])]

set_option maxHeartbeats 50000000 in
theorem checked8table : checked 3 8 120 (table8.map Prod.fst) := by
  decide +kernel

set_option maxHeartbeats 50000000 in
theorem basic8 : table8.all (info 3 8 pivots8) := by
  decide +kernel

theorem all_chunks {xs : List Record} {f : Record → Bool} (n : ℕ)
    (a : (xs.take n).all f) (b : (xs.drop n).all f) : xs.all f := by
  have h : ((xs.take n) ++ xs.drop n).all f := by rw [List.all_append, a, b]; rfl
  rwa [List.take_append_drop] at h

set_option maxHeartbeats 100000000 in
theorem rows8_0 : (table8.take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_1 : ((table8.drop 15).take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_2 : (((table8.drop 15).drop 15).take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_3 : ((((table8.drop 15).drop 15).drop 15).take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_4 : (((((table8.drop 15).drop 15).drop 15).drop 15).take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_5 : ((((((table8.drop 15).drop 15).drop 15).drop 15).drop 15).take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_6 : (((((((table8.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).take 15).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

set_option maxHeartbeats 100000000 in
theorem rows8_7 : ((((((((table8.drop 15).drop 15).drop 15).drop 15).drop 15).drop 15).drop 15)).all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  decide +kernel

theorem rows8 : table8.all (fun e => table8.all (passes 3 8 pivots8 e)) := by
  refine all_chunks 15 rows8_0 ?_
  refine all_chunks 15 rows8_1 ?_
  refine all_chunks 15 rows8_2 ?_
  refine all_chunks 15 rows8_3 ?_
  refine all_chunks 15 rows8_4 ?_
  refine all_chunks 15 rows8_5 ?_
  refine all_chunks 15 rows8_6 ?_
  exact rows8_7

theorem rank8 : RankCert 3 8 120 pivots8 table8 where
  roots := checked8table
  q := by decide +kernel
  l := by decide +kernel
  basic := basic8
  rows := rows8

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

set_option maxHeartbeats 100000000 in
theorem balance8 : balanced 3 (residual 3 8 pivots8.A 32212100 pivots8.u) := by
  decide +kernel

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

set_option maxHeartbeats 100000000 in
theorem balanceHigh : balanced 3 (residual 3 8 pivots8.B 63425432 pivots8.v) := by
  decide +kernel

end Jet.Lin

end
end

section

noncomputable section
namespace Jet.Lin

set_option maxHeartbeats 20000000 in
theorem proof4 : Proof 2 4 24 pivots4 table4 122 0 where
  rank := rank4
  data := by decide +kernel
  low := by decide +kernel
  high := by decide +kernel
  actA := balance4
  actB := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem proof7 : Proof 3 7 63 pivots7 table7 3221210 0 where
  rank := rank7
  data := by decide +kernel
  low := by decide +kernel
  high := by decide +kernel
  actA := balance7
  actB := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem proof8 : Proof 3 8 120 pivots8 table8 32212100 63425432 where
  rank := rank8
  data := by decide +kernel
  low := by decide +kernel
  high := by decide +kernel
  actA := balance8
  actB := fun _ => balanceHigh

end Jet.Lin

namespace Jet.Data
open Jet.Lin

theorem spec_exists (D : Jet.Data) (k : Type) [Field k] [CharP k D.p] :
    Nonempty (D.Spec k) := by
  have h : ∃ C T z w, Proof D.p D.r D.n C T z w := by
    rcases D.cases with ⟨hp,hr,hn⟩ | ⟨hp,⟨hr,hn⟩|⟨hr,hn⟩⟩
    · rw [hp, hr, hn]
      exact ⟨_, _, _, _, proof4⟩
    · rw [hp, hr, hn]
      exact ⟨_, _, _, _, proof7⟩
    · rw [hp, hr, hn]
      exact ⟨_, _, _, _, proof8⟩
  obtain ⟨_, _, _, _, hc⟩ := h
  exact ⟨specFromProof D k hc⟩

end Jet.Data

end
end
