import Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.Core

namespace Conjectures.LanglandsBridges.LongShortRootStationaryMaximum

-- ============================================================
-- 1. Fin 52 indexing of J & O(1) sparse representation of step0
-- ============================================================
def toIdx : J → Fin 52
  | Sum.inl j => ⟨j.val, by omega⟩
  | Sum.inr (true, i) => ⟨4 + i.val, by omega⟩
  | Sum.inr (false, i) => ⟨28 + i.val, by omega⟩

def ofIdx (n : Fin 52) : J :=
  if h1 : n.val < 4 then Sum.inl ⟨n.val, h1⟩
  else if h2 : n.val < 28 then Sum.inr (true, ⟨n.val - 4, by omega⟩)
  else Sum.inr (false, ⟨n.val - 28, by omega⟩)

lemma toIdx_ofIdx (n : Fin 52) : toIdx (ofIdx n) = n := by
  unfold ofIdx
  split_ifs with h1 h2
  · ext; simp [toIdx]
  · ext; simp [toIdx]; omega
  · ext; simp [toIdx]; omega

lemma ofIdx_toIdx (x : J) : ofIdx (toIdx x) = x := by
  rcases x with j | ⟨b, i⟩
  · simp [toIdx, ofIdx, j.isLt]
  · cases b
    · simp [toIdx, ofIdx, show ¬ (28 + i.val < 4) by omega, show ¬ (28 + i.val < 28) by omega]
    · simp [toIdx, ofIdx, show ¬ (4 + i.val < 4) by omega, show 4 + i.val < 28 by omega]

def equivIdx : Fin 52 ≃ J where
  toFun := ofIdx
  invFun := toIdx
  left_inv := toIdx_ofIdx
  right_inv := ofIdx_toIdx

def findRoot : R4 → Option (Fin 24)
  | (1, 0, 0, 0) => some 0
  | (1, 1, 0, 0) => some 1
  | (1, 1, 1, 0) => some 2
  | (1, 1, 1, 1) => some 3
  | (1, 1, 2, 0) => some 4
  | (1, 1, 2, 1) => some 5
  | (1, 2, 2, 0) => some 6
  | (1, 1, 2, 2) => some 7
  | (1, 2, 2, 1) => some 8
  | (1, 2, 2, 2) => some 9
  | (1, 2, 3, 1) => some 10
  | (1, 2, 3, 2) => some 11
  | (1, 2, 4, 2) => some 12
  | (1, 3, 4, 2) => some 13
  | (2, 3, 4, 2) => some 14
  | (0, 0, 0, 1) => some 15
  | (0, 0, 1, 0) => some 16
  | (0, 1, 0, 0) => some 17
  | (0, 0, 1, 1) => some 18
  | (0, 1, 1, 0) => some 19
  | (0, 1, 1, 1) => some 20
  | (0, 1, 2, 0) => some 21
  | (0, 1, 2, 1) => some 22
  | (0, 1, 2, 2) => some 23
  | _ => none

def findIdx (r : R4) : Option (Fin 52) :=
  match findRoot r with
  | some k => some ⟨4 + k.val, by omega⟩
  | none =>
    match findRoot (negR4 r) with
    | some k => some ⟨28 + k.val, by omega⟩
    | none => none

def coordR4 (r : R4) (j : I) : ℤ :=
  match j.val with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | _ => r.2.2.2

def c1 (i : Fin 24) (s b : Fin 52) : Bool :=
  let a := posRootsR4 i
  let ws := w0R4 (ofIdx s)
  match ofIdx b with
  | Sum.inl j => (ws == a) && (pairR4 a j % 2 != 0)
  | Sum.inr _ =>
    let v := w0R4 (ofIdx b)
    if v == negR4 a then
      match ofIdx s with
      | Sum.inl j => ((coordR4 a j * QR4 (eR4 j) / QR4 a) % 2 != 0)
      | Sum.inr _ => false
    else (ws == addR4 v a) && !rootR4 (subR4 v a)

def c2 (i : Fin 24) (s b : Fin 52) : Bool :=
  let a := posRootsR4 i
  let ws := w0R4 (ofIdx s)
  match ofIdx b with
  | Sum.inl _ => false
  | Sum.inr _ =>
    let v := w0R4 (ofIdx b)
    if v == negR4 a then
      match ofIdx s with
      | Sum.inl _ => false
      | Sum.inr _ => ws == a
    else (ws == addR4 v (smulR4 2 a))

def adj1 (i : Fin 24) (s : Fin 52) : List (Fin 52) :=
  let a := posRootsR4 i
  match ofIdx s with
  | Sum.inl j =>
    if (coordR4 a j * QR4 (eR4 j) / QR4 a) % 2 != 0 then [⟨28 + i.val, by omega⟩] else []
  | Sum.inr (fb, is) =>
    if fb && is == i then
      (List.finRange 4).filterMap fun j =>
        if pairR4 a j % 2 != 0 then some ⟨j.val, by omega⟩ else none
    else
      let v := subR4 (w0R4 (ofIdx s)) a
      if v == (0, 0, 0, 0) || v == negR4 a || rootR4 (subR4 v a) then []
      else match findIdx v with
        | some b => [b]
        | none => []

def adj2 (i : Fin 24) (s : Fin 52) : List (Fin 52) :=
  let a := posRootsR4 i
  match ofIdx s with
  | Sum.inl _ => []
  | Sum.inr (fb, is) =>
    if fb && is == i then [⟨28 + i.val, by omega⟩]
    else
      let v := subR4 (w0R4 (ofIdx s)) (smulR4 2 a)
      if v == (0, 0, 0, 0) || v == negR4 a then []
      else match findIdx v with
        | some b => [b]
        | none => []

def checkAdjFor (i : Fin 24) : Bool :=
  (List.finRange 52).all fun s =>
    (List.finRange 52).all fun b =>
      !(c1 i s b && c2 i s b) && ((adj1 i s).contains b == c1 i s b) && ((adj2 i s).contains b == c2 i s b)

private lemma adj_for_0 : checkAdjFor 0 = true := by decide
private lemma adj_for_1 : checkAdjFor 1 = true := by decide
private lemma adj_for_2 : checkAdjFor 2 = true := by decide
private lemma adj_for_3 : checkAdjFor 3 = true := by decide
private lemma adj_for_4 : checkAdjFor 4 = true := by decide
private lemma adj_for_5 : checkAdjFor 5 = true := by decide
private lemma adj_for_6 : checkAdjFor 6 = true := by decide
private lemma adj_for_7 : checkAdjFor 7 = true := by decide
private lemma adj_for_8 : checkAdjFor 8 = true := by decide
private lemma adj_for_9 : checkAdjFor 9 = true := by decide
private lemma adj_for_10 : checkAdjFor 10 = true := by decide
private lemma adj_for_11 : checkAdjFor 11 = true := by decide
private lemma adj_for_12 : checkAdjFor 12 = true := by decide
private lemma adj_for_13 : checkAdjFor 13 = true := by decide
private lemma adj_for_14 : checkAdjFor 14 = true := by decide
private lemma adj_for_15 : checkAdjFor 15 = true := by decide
private lemma adj_for_16 : checkAdjFor 16 = true := by decide
private lemma adj_for_17 : checkAdjFor 17 = true := by decide
private lemma adj_for_18 : checkAdjFor 18 = true := by decide
private lemma adj_for_19 : checkAdjFor 19 = true := by decide
private lemma adj_for_20 : checkAdjFor 20 = true := by decide
private lemma adj_for_21 : checkAdjFor 21 = true := by decide
private lemma adj_for_22 : checkAdjFor 22 = true := by decide
private lemma adj_for_23 : checkAdjFor 23 = true := by decide

private lemma checkAdj_all (i : Fin 24) (s b : Fin 52) :
    !(c1 i s b && c2 i s b) = true ∧
    ((adj1 i s).contains b == c1 i s b) = true ∧
    ((adj2 i s).contains b == c2 i s b) = true := by
  have hi : checkAdjFor i = true := by
    fin_cases i
    · exact adj_for_0
    · exact adj_for_1
    · exact adj_for_2
    · exact adj_for_3
    · exact adj_for_4
    · exact adj_for_5
    · exact adj_for_6
    · exact adj_for_7
    · exact adj_for_8
    · exact adj_for_9
    · exact adj_for_10
    · exact adj_for_11
    · exact adj_for_12
    · exact adj_for_13
    · exact adj_for_14
    · exact adj_for_15
    · exact adj_for_16
    · exact adj_for_17
    · exact adj_for_18
    · exact adj_for_19
    · exact adj_for_20
    · exact adj_for_21
    · exact adj_for_22
    · exact adj_for_23
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hi s (List.mem_finRange s)) b (List.mem_finRange b)
  simp only [Bool.and_eq_true] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private lemma c1_c2_disj (i : Fin 24) (s b : Fin 52) : !(c1 i s b && c2 i s b) = true :=
  (checkAdj_all i s b).1

lemma adj1_spec_bool (i : Fin 24) (s b : Fin 52) : ((adj1 i s).contains b == c1 i s b) = true :=
  (checkAdj_all i s b).2.1

lemma adj2_spec_bool (i : Fin 24) (s b : Fin 52) : ((adj2 i s).contains b == c2 i s b) = true :=
  (checkAdj_all i s b).2.2

lemma adj1_nodup : ∀ i : Fin 24, ∀ s : Fin 52, (adj1 i s).Nodup := by
  intro i s
  have h : ∀ i : Fin 24, ∀ s : Fin 52, (adj1 i s).Pairwise (· ≠ ·) := by decide
  exact h i s

lemma adj2_nodup : ∀ i : Fin 24, ∀ s : Fin 52, (adj2 i s).Nodup := by
  intro i s
  have h : ∀ i : Fin 24, ∀ s : Fin 52, (adj2 i s).Pairwise (· ≠ ·) := by decide
  exact h i s

lemma step0_eq_c1_c2 {k : Type*} [Field k] [CharP k 2]
    (i : Fin 24) (z : PowerSeries k) (s b : Fin 52) :
    step0 i z (ofIdx s) (ofIdx b) =
      (if s = b then (1 : PowerSeries k) else 0) +
      (if c1 i s b then z else 0) +
      (if c2 i s b then z ^ 2 else 0) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  classical
  have hsb : (ofIdx s = ofIdx b) ↔ (s = b) :=
    ⟨fun h => by simpa [toIdx_ofIdx] using congrArg toIdx h, fun h => by rw [h]⟩
  simp only [step0, stepOf, Matrix.of_apply, hsb, c1, c2]
  have hws : ∀ x : J, Sum.elim (fun _ => (0 : V)) (fun p => if p.1 then β0 p.2 else -(β0 p.2)) x = w0 x := fun _ => rfl
  simp only [hws]
  have heq_w : ∀ x : J, ∀ r : R4, (w0 x = ofR4 r) ↔ (w0R4 x = r) := fun x r => by
    rw [← toR4_w0 x]; exact ⟨fun h => by rw [h, toR4_ofR4], fun h => toR4_inj (by rwa [toR4_ofR4])⟩
  have hadd_w : ∀ x y : J, ∀ r : R4, (w0 x = w0 y + ofR4 r) ↔ (w0R4 x = addR4 (w0R4 y) r) := fun x y r => by
    rw [← toR4_w0 x, ← toR4_w0 y]
    exact ⟨fun h => by have := congrArg toR4 h; rw [toR4_add, toR4_ofR4] at this; exact this,
           fun h => toR4_inj (by rw [toR4_add, toR4_ofR4]; exact h)⟩
  have hadd2_w : ∀ x y : J, ∀ r : R4, (w0 x = w0 y + (2 : ℕ) • ofR4 r) ↔ (w0R4 x = addR4 (w0R4 y) (smulR4 2 r)) := fun x y r => by
    rw [← toR4_w0 x, ← toR4_w0 y]
    exact ⟨fun h => by have := congrArg toR4 h; rw [toR4_add, toR4_smul2, toR4_ofR4] at this; exact this,
           fun h => toR4_inj (by rw [toR4_add, toR4_smul2, toR4_ofR4]; exact h)⟩
  have hneg_w : ∀ x : J, ∀ r : R4, (w0 x = -ofR4 r) ↔ (w0R4 x = negR4 r) := fun x r => by
    rw [← toR4_w0 x]
    exact ⟨fun h => by have := congrArg toR4 h; rw [toR4_neg, toR4_ofR4] at this; exact this,
           fun h => toR4_inj (by rw [toR4_neg, toR4_ofR4]; exact h)⟩
  have hrt_sub : ∀ y : J, ∀ r : R4, root (w0 y - ofR4 r) ↔ rootR4 (subR4 (w0R4 y) r) = true := fun y r => by
    rw [root_iff_rootR4, toR4_sub, toR4_w0, toR4_ofR4]
  have hdisj_orig := c1_c2_disj i s b
  clear hsb
  have hb_split : (∃ j, ofIdx b = Sum.inl j) ∨ (∃ p, ofIdx b = Sum.inr p) := by
    cases ofIdx b with
    | inl j => exact Or.inl ⟨j, rfl⟩
    | inr p => exact Or.inr ⟨p, rfl⟩
  rcases hb_split with ⟨j, hb⟩ | ⟨p, hb⟩
  · simp only [hb, β0, heq_w, pair_eq_pairR4, toR4_ofR4, intCast_mod_two, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases h1 : w0R4 (ofIdx s) = posRootsR4 i <;> by_cases h2 : pairR4 (posRootsR4 i) j % 2 = 0 <;>
      simp [h1, h2]
  · simp only [hb, β0]
    have hneg_eq : (w0 (Sum.inr p) = -ofR4 (posRootsR4 i)) ↔ (w0R4 (Sum.inr p) = negR4 (posRootsR4 i)) := hneg_w _ _
    by_cases hvn : w0R4 (Sum.inr p) = negR4 (posRootsR4 i)
    · have hvn' : w0 (Sum.inr p) = -ofR4 (posRootsR4 i) := hneg_eq.mpr hvn
      simp only [hvn, hvn', beq_self_eq_true, ↓reduceIte]
      have hs_split : (∃ j, ofIdx s = Sum.inl j) ∨ (∃ ps, ofIdx s = Sum.inr ps) := by
        cases ofIdx s with
        | inl j => exact Or.inl ⟨j, rfl⟩
        | inr ps => exact Or.inr ⟨ps, rfl⟩
      rcases hs_split with ⟨j, hs⟩ | ⟨ps, hs⟩
      · have hcoord : ofR4 (posRootsR4 i) j = coordR4 (posRootsR4 i) j := by fin_cases j <;> rfl
        have hq : Q (ofR4 (posRootsR4 i)) = QR4 (posRootsR4 i) := by rw [Q_eq_QR4, toR4_ofR4]
        have hqe : Q (e j) = QR4 (eR4 j) := by rw [Q_eq_QR4, toR4_e]
        simp only [hs, hcoord, hq, hqe, intCast_mod_two, bne_iff_ne, ne_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases hm : (coordR4 (posRootsR4 i) j * QR4 (eR4 j) / QR4 (posRootsR4 i)) % 2 = 0 <;> simp [hm]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, add_zero, beq_iff_eq, heq_w]
    · have hvn' : ¬ (w0 (Sum.inr p) = -ofR4 (posRootsR4 i)) := mt hneg_eq.mp hvn
      have hvn_b : (w0R4 (Sum.inr p) == negR4 (posRootsR4 i)) = false := beq_false_of_ne hvn
      simp only [hvn', hvn_b, Bool.false_eq_true, ↓reduceIte, hadd_w, hadd2_w, hrt_sub]
      simp only [c1, c2, hb, hvn_b, Bool.false_eq_true, ↓reduceIte] at hdisj_orig
      by_cases h1 : w0R4 (ofIdx s) = addR4 (w0R4 (Sum.inr p)) (posRootsR4 i) ∧
          ¬ rootR4 (subR4 (w0R4 (Sum.inr p)) (posRootsR4 i)) = true
      · have h1b : ((w0R4 (ofIdx s) == addR4 (w0R4 (Sum.inr p)) (posRootsR4 i)) &&
            !rootR4 (subR4 (w0R4 (Sum.inr p)) (posRootsR4 i))) = true := by
          simp [h1.1, Bool.eq_false_iff.mpr h1.2]
        have h2b : (w0R4 (ofIdx s) == addR4 (w0R4 (Sum.inr p)) (smulR4 2 (posRootsR4 i))) = false := by
          rw [Bool.eq_false_iff]; intro h2; rw [h1b, h2] at hdisj_orig; simp at hdisj_orig
        simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, add_zero]
        simp [h1]
      · have h1b : ((w0R4 (ofIdx s) == addR4 (w0R4 (Sum.inr p)) (posRootsR4 i)) &&
            !rootR4 (subR4 (w0R4 (Sum.inr p)) (posRootsR4 i))) = false := by
          rw [Bool.eq_false_iff]; intro h; apply h1
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
          exact ⟨h.1, by simp [h.2]⟩
        simp only [h1, h1b, ↓reduceIte, Bool.false_eq_true, add_zero, beq_iff_eq]

lemma step0_zero {k : Type*} [Field k] [CharP k 2] (i : Fin 24) :
    step0 (k := k) i 0 = 1 := by
  refine Matrix.ext fun s b => ?_
  rw [← ofIdx_toIdx s, ← ofIdx_toIdx b, step0_eq_c1_c2]
  simp only [Matrix.one_apply]
  have : (toIdx s = toIdx b) ↔ (s = b) :=
    ⟨fun h => by simpa [ofIdx_toIdx] using congrArg ofIdx h, fun h => by rw [h]⟩
  simp [this, ofIdx_toIdx]

-- ============================================================
-- 2. Verified bivariate GF(2) sparse row multiplier for step0
-- ============================================================
abbrev BivTerm := Fin 52 × ℕ × ℕ
abbrev BivRow := List BivTerm

def bivLt (a b : BivTerm) : Bool :=
  if a.1.val != b.1.val then a.1.val < b.1.val
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else a.2.2 < b.2.2

def toggleBiv (t : BivTerm) : BivRow → BivRow
  | [] => [t]
  | x :: xs =>
    if t == x then xs
    else if bivLt t x then t :: x :: xs
    else x :: toggleBiv t xs

def addBiv (p q : BivRow) : BivRow :=
  p.foldl (fun acc t => toggleBiv t acc) q

def evalBiv {R : Type*} [CommRing R] (x y : R) (r : BivRow) (b : Fin 52) : R :=
  (r.map fun t => if t.1 = b then x ^ t.2.1 * y ^ t.2.2 else 0).sum

lemma evalBiv_toggleBiv {R : Type*} [CommRing R] [CharP R 2]
    (x y : R) (t : BivTerm) (r : BivRow) (b : Fin 52) :
    evalBiv x y (toggleBiv t r) b =
      (if t.1 = b then x ^ t.2.1 * y ^ t.2.2 else 0) + evalBiv x y r b := by
  induction r with
  | nil => simp [toggleBiv, evalBiv]
  | cons a as ih =>
    simp only [toggleBiv]
    by_cases h1 : (t == a) = true
    · have hteq : t = a := beq_iff_eq.mp h1
      subst hteq
      simp only [h1, ↓reduceIte, evalBiv, List.map_cons, List.sum_cons, ← add_assoc, add_self_char2, zero_add]
    · have h1f : (t == a) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : bivLt t a = true
      · simp only [h2, ↓reduceIte, evalBiv, List.map_cons, List.sum_cons]
      · have h2f : bivLt t a = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte, evalBiv, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring

lemma evalBiv_addBiv {R : Type*} [CommRing R] [CharP R 2]
    (x y : R) (p q : BivRow) (b : Fin 52) :
    evalBiv x y (addBiv p q) b = evalBiv x y p b + evalBiv x y q b := by
  induction p generalizing q with
  | nil => simp [addBiv, evalBiv]
  | cons t ts ih =>
    have hfold : addBiv (t :: ts) q = addBiv ts (toggleBiv t q) := rfl
    rw [hfold, ih (toggleBiv t q), evalBiv_toggleBiv]
    simp only [evalBiv, List.map_cons, List.sum_cons]; ring

def stepRowTerm (i : Fin 24) (px py : ℕ) (t : BivTerm) : BivRow :=
  let (m, ex, ey) := t
  let r0 := toggleBiv (m, ex, ey) []
  let r1 := (adj1 i m).foldl (fun acc b => toggleBiv (b, ex + px, ey + py) acc) r0
  (adj2 i m).foldl (fun acc b => toggleBiv (b, ex + 2 * px, ey + 2 * py) acc) r1

def mulStepRow (row : BivRow) (i : Fin 24) (px py : ℕ) : BivRow :=
  row.foldl (fun acc t => addBiv (stepRowTerm i px py t) acc) []

lemma evalBiv_foldl_toggle {R : Type*} [CommRing R] [CharP R 2]
    (x y : R) (l : List (Fin 52)) (hl : l.Nodup) (ex ey : ℕ) (init : BivRow) (b : Fin 52) :
    evalBiv x y (l.foldl (fun acc c => toggleBiv (c, ex, ey) acc) init) b =
      (if b ∈ l then x ^ ex * y ^ ey else 0) + evalBiv x y init b := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih hl.2 (toggleBiv (a, ex, ey) init), evalBiv_toggleBiv]
    by_cases hba : b = a
    · subst hba
      simp only [hl.1, true_or, ↓reduceIte, zero_add]
    · have hab : a ≠ b := fun h => hba h.symm
      simp only [hba, hab, false_or, ↓reduceIte, zero_add]

lemma evalBiv_stepRowTerm {k : Type*} [Field k] [CharP k 2]
    (x y : PowerSeries k) (i : Fin 24) (px py : ℕ) (t : BivTerm) (b : Fin 52) :
    evalBiv x y (stepRowTerm i px py t) b =
      (x ^ t.2.1 * y ^ t.2.2) * step0 i (x ^ px * y ^ py) (ofIdx t.1) (ofIdx b) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  rcases t with ⟨m, ex, ey⟩
  simp only [stepRowTerm]
  rw [evalBiv_foldl_toggle x y (adj2 i m) (adj2_nodup i m),
      evalBiv_foldl_toggle x y (adj1 i m) (adj1_nodup i m),
      evalBiv_toggleBiv, step0_eq_c1_c2]
  have h1 : (b ∈ adj1 i m) ↔ c1 i m b = true := by
    have ht := beq_iff_eq.mp (adj1_spec_bool i m b)
    rw [List.contains_eq_mem] at ht
    exact ⟨fun hm => by rw [← ht, decide_eq_true hm], fun hc => of_decide_eq_true (ht.trans hc)⟩
  have h2 : (b ∈ adj2 i m) ↔ c2 i m b = true := by
    have ht := beq_iff_eq.mp (adj2_spec_bool i m b)
    rw [List.contains_eq_mem] at ht
    exact ⟨fun hm => by rw [← ht, decide_eq_true hm], fun hc => of_decide_eq_true (ht.trans hc)⟩
  simp only [h1, h2, evalBiv, List.map_nil, List.sum_nil, add_zero]
  by_cases hmb : m = b
  · subst hmb
    by_cases hc1 : c1 i m m = true <;> by_cases hc2 : c2 i m m = true <;>
      simp [hc1, hc2, pow_add, pow_mul, mul_pow] <;> ring
  · by_cases hc1 : c1 i m b = true <;> by_cases hc2 : c2 i m b = true <;>
      simp [hmb, hc1, hc2, pow_add, pow_mul, mul_pow] <;> ring

lemma evalBiv_mulStepRow {k : Type*} [Field k] [CharP k 2]
    (x y : PowerSeries k) (row : BivRow) (i : Fin 24) (px py : ℕ) (b : Fin 52) :
    evalBiv x y (mulStepRow row i px py) b =
      ∑ m : Fin 52, evalBiv x y row m * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hgen : ∀ (l : BivRow) (acc : BivRow),
      evalBiv x y (l.foldl (fun a t => addBiv (stepRowTerm i px py t) a) acc) b =
        evalBiv x y acc b + ∑ m : Fin 52, evalBiv x y l m * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) := by
    intro l
    induction l with
    | nil => intro acc; simp [evalBiv]
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (addBiv (stepRowTerm i px py t) acc), evalBiv_addBiv, evalBiv_stepRowTerm]
      have hsplit : ∑ m : Fin 52, evalBiv x y (t :: ts) m * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) =
          (x ^ t.2.1 * y ^ t.2.2) * step0 i (x ^ px * y ^ py) (ofIdx t.1) (ofIdx b) +
          ∑ m : Fin 52, evalBiv x y ts m * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) := by
        have hsum : ∀ m : Fin 52, evalBiv x y (t :: ts) m * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) =
            (if t.1 = m then (x ^ t.2.1 * y ^ t.2.2) * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) else 0) +
            evalBiv x y ts m * step0 i (x ^ px * y ^ py) (ofIdx m) (ofIdx b) := by
          intro m; simp only [evalBiv, List.map_cons, List.sum_cons, add_mul]; split_ifs <;> simp
        simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit]; ring
  have h := hgen row []
  simpa [mulStepRow, evalBiv] using h

-- ============================================================
-- 3. Homomorphism & Chevalley Commutator Laws (decided cleanly!)
-- ============================================================
lemma step0_mul_self {k : Type*} [Field k] [CharP k 2]
    (i : Fin 24) (x y : PowerSeries k) :
    step0 i x * step0 i y = step0 i (x + y) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hchk : ∀ i : Fin 24, ∀ s : Fin 52,
      mulStepRow (mulStepRow [(s, 0, 0)] i 1 0) i 0 1 ==
      addBiv (mulStepRow [(s, 0, 0)] i 1 0)
        (toggleBiv (s, 0, 0) (mulStepRow [(s, 0, 0)] i 0 1)) := by decide
  refine Matrix.ext fun s0 b0 => ?_
  rw [← ofIdx_toIdx s0, ← ofIdx_toIdx b0]
  set s := toIdx s0; set b := toIdx b0
  have heq := congrArg (fun r => evalBiv x y r b) (beq_iff_eq.mp (hchk i s))
  rw [evalBiv_mulStepRow, evalBiv_addBiv, evalBiv_toggleBiv] at heq
  have hmul : ∀ (z : PowerSeries k) (px py : ℕ), z = x ^ px * y ^ py →
      ∀ m : Fin 52, evalBiv x y (mulStepRow [(s, 0, 0)] i px py) m = step0 i z (ofIdx s) (ofIdx m) := by
    intro z px py hz m
    rw [evalBiv_mulStepRow, hz]
    simp only [evalBiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hx1 : x = x ^ 1 * y ^ 0 := by simp
  have hy1 : y = x ^ 0 * y ^ 1 := by simp
  simp_rw [hmul x 1 0 hx1] at heq
  rw [hmul y 0 1 hy1 b] at heq
  simp only [Matrix.mul_apply, ← equivIdx.sum_comp, equivIdx, Equiv.coe_fn_mk]
  have hy_eq : x ^ 0 * y ^ 1 = y := by simp
  rw [hy_eq] at heq
  rw [heq, step0_eq_c1_c2, step0_eq_c1_c2, step0_eq_c1_c2]
  have hsq : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
    have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    linear_combination (x * y) * h2
  rw [hsq]
  have h2c : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
  by_cases hsb : s = b
  · rw [hsb]
    cases c1 i b b <;> cases c2 i b b <;>
      (simp only [↓reduceIte, Bool.false_eq_true, pow_zero, mul_one]; linear_combination h2c)
  · cases c1 i s b <;> cases c2 i s b <;>
      (simp only [hsb, ↓reduceIte, Bool.false_eq_true]; ring)

def commList (i j : Fin 24) : List (Fin 24 × ℕ × ℕ) :=
  if i == j then []
  else
    let a := posRootsR4 i
    let b := posRootsR4 j
    let ab := addR4 a b
    match findRoot ab with
    | none => []
    | some k1 =>
      if QR4 a == 1 && QR4 b == 1 && QR4 ab == 2 then []
      else
        let l1 := [(k1, 1, 1)]
        let l2 := match findRoot (addR4 (smulR4 2 a) b) with
          | some k2 => l1 ++ [(k2, 2, 1)]
          | none => l1
        match findRoot (addR4 a (smulR4 2 b)) with
        | some k3 => l2 ++ [(k3, 1, 2)]
        | none => l2

noncomputable def commProd {k : Type*} [Field k] (i j : Fin 24) (x y : PowerSeries k) :
    Matrix J J (PowerSeries k) :=
  ((commList i j).map fun t => step0 t.1 (x ^ t.2.1 * y ^ t.2.2)).prod

def ht0 (i : Fin 24) : ℕ := (htR4 (posRootsR4 i)).toNat

lemma ht0_bounds (i : Fin 24) : 1 ≤ ht0 i ∧ ht0 i ≤ 11 := by
  have h : ∀ i : Fin 24, 1 ≤ ht0 i ∧ ht0 i ≤ 11 := by decide
  exact h i

lemma commList_ht (i j : Fin 24) :
    ∀ t ∈ commList i j, ht0 i + ht0 j ≤ ht0 t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 := by
  have h : ∀ i j : Fin 24, (commList i j).all (fun t => decide (ht0 i + ht0 j ≤ ht0 t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2)) = true := by
    decide
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp (h i j) t ht)

def checkCommPair (i j : Fin 24) : Bool :=
  (List.finRange 52).all fun s =>
    let lhs := mulStepRow (mulStepRow [(s, 0, 0)] i 1 0) j 0 1
    let rhs0 := mulStepRow (mulStepRow [(s, 0, 0)] j 0 1) i 1 0
    let rhs := (commList i j).foldl (fun acc t => mulStepRow acc t.1 t.2.1 t.2.2) rhs0
    lhs == rhs

def checkCommFor (i : Fin 24) : Bool :=
  (List.finRange 24).all fun j => checkCommPair i j

private lemma comm_for_0 : checkCommFor 0 = true := by decide
private lemma comm_for_1 : checkCommFor 1 = true := by decide
private lemma comm_for_2 : checkCommFor 2 = true := by decide
private lemma comm_for_3 : checkCommFor 3 = true := by decide
private lemma comm_for_4 : checkCommFor 4 = true := by decide
private lemma comm_for_5 : checkCommFor 5 = true := by decide
private lemma comm_for_6 : checkCommFor 6 = true := by decide
private lemma comm_for_7 : checkCommFor 7 = true := by decide
private lemma comm_for_8 : checkCommFor 8 = true := by decide
private lemma comm_for_9 : checkCommFor 9 = true := by decide
private lemma comm_for_10 : checkCommFor 10 = true := by decide
private lemma comm_for_11 : checkCommFor 11 = true := by decide
private lemma comm_for_12 : checkCommFor 12 = true := by decide
private lemma comm_for_13 : checkCommFor 13 = true := by decide
private lemma comm_for_14 : checkCommFor 14 = true := by decide
private lemma comm_for_15 : checkCommFor 15 = true := by decide
private lemma comm_for_16 : checkCommFor 16 = true := by decide
private lemma comm_for_17 : checkCommFor 17 = true := by decide
private lemma comm_for_18 : checkCommFor 18 = true := by decide
private lemma comm_for_19 : checkCommFor 19 = true := by decide
private lemma comm_for_20 : checkCommFor 20 = true := by decide
private lemma comm_for_21 : checkCommFor 21 = true := by decide
private lemma comm_for_22 : checkCommFor 22 = true := by decide
private lemma comm_for_23 : checkCommFor 23 = true := by decide

private lemma checkCommPair_true (i j : Fin 24) : checkCommPair i j = true := by
  have hi : checkCommFor i = true := by
    fin_cases i
    · exact comm_for_0
    · exact comm_for_1
    · exact comm_for_2
    · exact comm_for_3
    · exact comm_for_4
    · exact comm_for_5
    · exact comm_for_6
    · exact comm_for_7
    · exact comm_for_8
    · exact comm_for_9
    · exact comm_for_10
    · exact comm_for_11
    · exact comm_for_12
    · exact comm_for_13
    · exact comm_for_14
    · exact comm_for_15
    · exact comm_for_16
    · exact comm_for_17
    · exact comm_for_18
    · exact comm_for_19
    · exact comm_for_20
    · exact comm_for_21
    · exact comm_for_22
    · exact comm_for_23
  exact List.all_eq_true.mp hi j (List.mem_finRange j)

private lemma evalBiv_foldl_mulStepRow {k : Type*} [Field k] [CharP k 2]
    (x y : PowerSeries k) (l : List (Fin 24 × ℕ × ℕ)) (row : BivRow) (M : Matrix J J (PowerSeries k))
    (s : Fin 52) (hM : ∀ m : Fin 52, evalBiv x y row m = M (ofIdx s) (ofIdx m)) :
    ∀ b : Fin 52,
      evalBiv x y (l.foldl (fun acc t => mulStepRow acc t.1 t.2.1 t.2.2) row) b =
        (M * (l.map fun t => step0 t.1 (x ^ t.2.1 * y ^ t.2.2)).prod) (ofIdx s) (ofIdx b) := by
  induction l generalizing row M with
  | nil => intro b; simp [hM b]
  | cons t ts ih =>
    intro b
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    apply ih (mulStepRow row t.1 t.2.1 t.2.2) (M * step0 t.1 (x ^ t.2.1 * y ^ t.2.2))
    intro m
    rw [evalBiv_mulStepRow]
    simp only [Matrix.mul_apply, ← equivIdx.sum_comp, equivIdx, Equiv.coe_fn_mk, hM]

lemma step0_comm {k : Type*} [Field k] [CharP k 2]
    (i j : Fin 24) (x y : PowerSeries k) :
    step0 i x * step0 j y = step0 j y * step0 i x * commProd i j x y := by
  refine Matrix.ext fun s0 b0 => ?_
  rw [← ofIdx_toIdx s0, ← ofIdx_toIdx b0]
  set s := toIdx s0; set b := toIdx b0
  have hrow := beq_iff_eq.mp (List.all_eq_true.mp (checkCommPair_true i j) s (List.mem_finRange s))
  have heq := congrArg (fun r => evalBiv x y r b) hrow
  have h1 : ∀ (a : Fin 24) (z : PowerSeries k) (px py : ℕ), z = x ^ px * y ^ py →
      ∀ m : Fin 52, evalBiv x y (mulStepRow [(s, 0, 0)] a px py) m = step0 a z (ofIdx s) (ofIdx m) := by
    intro a z px py hz m
    rw [evalBiv_mulStepRow, hz]
    simp only [evalBiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : ∀ (a1 a2 : Fin 24) (z1 z2 : PowerSeries k) (p1 q1 p2 q2 : ℕ),
      z1 = x ^ p1 * y ^ q1 → z2 = x ^ p2 * y ^ q2 →
      ∀ m : Fin 52, evalBiv x y (mulStepRow (mulStepRow [(s, 0, 0)] a1 p1 q1) a2 p2 q2) m =
        (step0 a1 z1 * step0 a2 z2) (ofIdx s) (ofIdx m) := by
    intro a1 a2 z1 z2 p1 q1 p2 q2 hz1 hz2 m
    rw [evalBiv_mulStepRow, ← hz2]
    simp only [Matrix.mul_apply, ← equivIdx.sum_comp, equivIdx, Equiv.coe_fn_mk, h1 a1 z1 p1 q1 hz1]
  have hx : x = x ^ 1 * y ^ 0 := by simp
  have hy : y = x ^ 0 * y ^ 1 := by simp
  rw [h2 i j x y 1 0 0 1 hx hy b] at heq
  rw [evalBiv_foldl_mulStepRow x y (commList i j) _ (step0 j y * step0 i x) s (h2 j i y x 0 1 1 0 hy hx) b] at heq
  exact heq

-- ============================================================
-- 4. Steinberg/Chevalley Reordering Theorem for ANY permutation π
-- ============================================================
inductive InU {k : Type*} [Field k] (d : ℕ) : Matrix J J (PowerSeries k) → Prop
  | one : InU d 1
  | mul_step {g} (hg : InU d g) (i : Fin 24) (x : PowerSeries k)
      (hht : d ≤ ht0 i) (hx : (PowerSeries.X : PowerSeries k) ∣ x) :
      InU d (g * step0 i x)

lemma InU_mono {k : Type*} [Field k] {d1 d2 : ℕ} {g : Matrix J J (PowerSeries k)}
    (hd : d1 ≤ d2) (hg : InU d2 g) : InU d1 g := by
  induction hg with
  | one => exact InU.one
  | mul_step _ i x hht hx ih => exact InU.mul_step ih i x (le_trans hd hht) hx

lemma InU_step {k : Type*} [Field k] {d : ℕ} (i : Fin 24) (x : PowerSeries k)
    (hht : d ≤ ht0 i) (hx : (PowerSeries.X : PowerSeries k) ∣ x) :
    InU d (step0 i x) := by
  simpa using InU.mul_step InU.one i x hht hx

lemma InU_mul {k : Type*} [Field k] {d : ℕ} {g1 g2 : Matrix J J (PowerSeries k)}
    (h1 : InU d g1) (h2 : InU d g2) : InU d (g1 * g2) := by
  induction h2 with
  | one => simpa using h1
  | mul_step _ i x hht hx ih =>
    rw [← Matrix.mul_assoc]
    exact InU.mul_step ih i x hht hx

lemma InU_inv {k : Type*} [Field k] [CharP k 2] {d : ℕ} {g : Matrix J J (PowerSeries k)}
    (hg : InU d g) : ∃ g', InU d g' ∧ g * g' = 1 ∧ g' * g = 1 := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  induction hg with
  | one => exact ⟨1, InU.one, by simp, by simp⟩
  | @mul_step g0 _ i x hht hx ih =>
    rcases ih with ⟨g0', hg0', h1, h2⟩
    have hsq : step0 i x * step0 i x = 1 := by
      rw [step0_mul_self, add_self_char2, step0_zero]
    refine ⟨step0 i x * g0', InU_mul (InU_step i x hht hx) hg0', ?_, ?_⟩
    · calc g0 * step0 i x * (step0 i x * g0')
          = g0 * (step0 i x * step0 i x) * g0' := by simp only [Matrix.mul_assoc]
        _ = g0 * g0' := by rw [hsq, Matrix.mul_one]
        _ = 1 := h1
    · calc step0 i x * g0' * (g0 * step0 i x)
          = step0 i x * (g0' * g0) * step0 i x := by simp only [Matrix.mul_assoc]
        _ = step0 i x * step0 i x := by rw [h2, Matrix.mul_one]
        _ = 1 := hsq

lemma InU_top {k : Type*} [Field k] {d : ℕ} {g : Matrix J J (PowerSeries k)}
    (hd : 12 ≤ d) (hg : InU d g) : g = 1 := by
  induction hg with
  | one => rfl
  | mul_step _ i _ hht _ _ =>
    have := (ht0_bounds i).2
    omega

lemma commProd_mem {k : Type*} [Field k] {d : ℕ} (i j : Fin 24) (x y : PowerSeries k)
    (hht : d ≤ ht0 i + ht0 j) (hx : (PowerSeries.X : PowerSeries k) ∣ x)
    (_hy : (PowerSeries.X : PowerSeries k) ∣ y) :
    InU d (commProd i j x y) := by
  unfold commProd
  have hgen : ∀ l : List (Fin 24 × ℕ × ℕ),
      (∀ t ∈ l, d ≤ ht0 t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) →
      InU d (l.map fun t => step0 t.1 (x ^ t.2.1 * y ^ t.2.2)).prod := by
    intro l
    induction l with
    | nil => intro _; exact InU.one
    | cons t ts ih =>
      intro hl
      have ht := hl t (by simp)
      simp only [List.map_cons, List.prod_cons]
      apply InU_mul
      · apply InU_step t.1 _ ht.1
        exact dvd_mul_of_dvd_left (dvd_pow hx (by omega)) _
      · exact ih (fun u hu => hl u (by simp [hu]))
  apply hgen
  intro t ht
  have hc := commList_ht i j t ht
  exact ⟨by omega, hc.2.1, hc.2.2⟩

-- Pushing InU m past InU 1 (normal subgroup + centrality mod InU (m + 1))!
lemma InU_push_right_step {k : Type*} [Field k] [CharP k 2] :
    ∀ k_down : ℕ, ∀ m : ℕ, m + k_down = 12 →
    ∀ {r : Matrix J J (PowerSeries k)}, InU m r →
    ∀ (j : Fin 24) (y : PowerSeries k), (PowerSeries.X : PowerSeries k) ∣ y →
    ∃ w, InU (m + 1) w ∧ r * step0 j y = step0 j y * r * w := by
  intro k_down
  induction k_down with
  | zero =>
    intro m hm r hr j y _
    have hr1 : r = 1 := InU_top (by omega) hr
    subst hr1
    exact ⟨1, InU.one, by simp⟩
  | succ kd ih =>
    intro m hm r hr j y hy
    induction hr with
    | one => exact ⟨1, InU.one, by simp⟩
    | @mul_step r0 _ i x hht hx ihr =>
      rcases ihr with ⟨w0, hw0, hcomm0⟩
      -- r0 * step0 i x * step0 j y = r0 * step0 j y * step0 i x * commProd
      --   = step0 j y * r0 * w0 * step0 i x * commProd
      -- Push w0 ∈ InU (m + 1) past step0 i x using ih!
      obtain ⟨w1, hw1, hpush⟩ := ih (m + 1) (by omega) hw0 i x hx
      refine ⟨w0 * w1 * commProd i j x y, ?_, ?_⟩
      · apply InU_mul (InU_mul hw0 (InU_mono (by omega) hw1))
        exact commProd_mem i j x y (by have := (ht0_bounds j).1; omega) hx hy
      · calc r0 * step0 i x * step0 j y
            = r0 * (step0 i x * step0 j y) := by simp only [Matrix.mul_assoc]
          _ = r0 * (step0 j y * step0 i x * commProd i j x y) := by rw [step0_comm]
          _ = (r0 * step0 j y) * step0 i x * commProd i j x y := by simp only [Matrix.mul_assoc]
          _ = (step0 j y * r0 * w0) * step0 i x * commProd i j x y := by rw [hcomm0]
          _ = step0 j y * r0 * (w0 * step0 i x) * commProd i j x y := by simp only [Matrix.mul_assoc]
          _ = step0 j y * r0 * (step0 i x * w0 * w1) * commProd i j x y := by rw [hpush]
          _ = step0 j y * (r0 * step0 i x) * (w0 * w1 * commProd i j x y) := by simp only [Matrix.mul_assoc]

lemma InU_push_right {k : Type*} [Field k] [CharP k 2]
    {m : ℕ} (hm : m ≤ 12) {r h : Matrix J J (PowerSeries k)}
    (hr : InU m r) (hh : InU 1 h) :
    ∃ w, InU (m + 1) w ∧ r * h = h * r * w := by
  induction hh with
  | one => exact ⟨1, InU.one, by simp⟩
  | @mul_step h0 _ j y _ hy ih =>
    rcases ih with ⟨w0, hw0, heq0⟩
    obtain ⟨w1, hw1, heq1⟩ := InU_push_right_step (12 - m) m (by omega) hr j y hy
    have hw0_push : ∃ w2, InU (m + 1) w2 ∧ w0 * step0 j y = step0 j y * w2 := by
      by_cases hm12 : m + 1 ≤ 12
      · obtain ⟨w2, hw2, heq2⟩ := InU_push_right_step (12 - (m + 1)) (m + 1) (by omega) hw0 j y hy
        exact ⟨w0 * w2, InU_mul hw0 (InU_mono (by omega) hw2), by rw [heq2, Matrix.mul_assoc]⟩
      · have hw0_1 : w0 = 1 := InU_top (by omega) hw0
        subst hw0_1; exact ⟨1, InU.one, by simp⟩
    rcases hw0_push with ⟨w2, hw2, heq2⟩
    refine ⟨w1 * w2, InU_mul hw1 hw2, ?_⟩
    calc r * (h0 * step0 j y)
        = (r * h0) * step0 j y := by simp only [Matrix.mul_assoc]
      _ = (h0 * r * w0) * step0 j y := by rw [heq0]
      _ = h0 * r * (w0 * step0 j y) := by simp only [Matrix.mul_assoc]
      _ = h0 * r * (step0 j y * w2) := by rw [heq2]
      _ = h0 * (r * step0 j y) * w2 := by simp only [Matrix.mul_assoc]
      _ = h0 * (step0 j y * r * w1) * w2 := by rw [heq1]
      _ = (h0 * step0 j y) * r * (w1 * w2) := by simp only [Matrix.mul_assoc]

lemma InU_conj_right {k : Type*} [Field k] [CharP k 2]
    {m : ℕ} {r h : Matrix J J (PowerSeries k)}
    (hr : InU m r) (hh : InU 1 h) :
    ∃ r', InU m r' ∧ r * h = h * r' := by
  by_cases hm : m ≤ 12
  · obtain ⟨w, hw, heq⟩ := InU_push_right hm hr hh
    exact ⟨r * w, InU_mul hr (InU_mono (by omega) hw), by rw [heq, Matrix.mul_assoc]⟩
  · have hr1 : r = 1 := InU_top (by omega) hr
    subst hr1; exact ⟨1, InU.one, by simp⟩

-- Inserting/modifying height-d factors inside a fixed-order list product!
lemma prod_insert_step_level {k : Type*} [Field k] [CharP k 2]
    (d : ℕ) (hd : d ≤ 12) (l : List (Fin 24)) (hl : l.Nodup)
    (z : Fin 24 → PowerSeries k) (hz : ∀ i, (PowerSeries.X : PowerSeries k) ∣ z i)
    (i : Fin 24) (hi : i ∈ l) (hht : ht0 i = d) (x : PowerSeries k)
    (hx : (PowerSeries.X : PowerSeries k) ∣ x) :
    ∃ w, InU (d + 1) w ∧
      (l.map fun a => step0 a (if a = i then z a + x else z a)).prod =
        (l.map fun a => step0 a (z a)).prod * step0 i x * w := by
  have hmem_U1 : ∀ (l' : List (Fin 24)) (f : Fin 24 → PowerSeries k),
      (∀ a, (PowerSeries.X : PowerSeries k) ∣ f a) →
      InU 1 (l'.map fun a => step0 a (f a)).prod := by
    intro l' f hf
    induction l' with
    | nil => exact InU.one
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      exact InU_mul (InU_step a (f a) (ht0_bounds a).1 (hf a)) ih
  induction l with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    by_cases hai : a = i
    · subst hai
      have hrest : (as.map fun b => step0 b (if b = a then z b + x else z b)) =
          (as.map fun b => step0 b (z b)) := by
        apply List.map_congr_left
        intro b hb
        have hne : b ≠ a := fun h => hl.1 (h ▸ hb)
        simp [hne]
      rw [hrest]
      simp only [↓reduceIte, ← step0_mul_self]
      have hU1 := hmem_U1 as z hz
      obtain ⟨w, hw, hpush⟩ := InU_push_right hd (InU_step a x (by omega) hx) hU1
      refine ⟨w, hw, ?_⟩
      calc step0 a (z a) * step0 a x * (as.map fun b => step0 b (z b)).prod
          = step0 a (z a) * (step0 a x * (as.map fun b => step0 b (z b)).prod) := by simp only [Matrix.mul_assoc]
        _ = step0 a (z a) * ((as.map fun b => step0 b (z b)).prod * step0 a x * w) := by rw [hpush]
        _ = step0 a (z a) * (as.map fun b => step0 b (z b)).prod * step0 a x * w := by simp only [Matrix.mul_assoc]
    · have hias : i ∈ as := by
        rcases List.mem_cons.mp hi with rfl | h
        · exact (hai rfl).elim
        · exact h
      obtain ⟨w, hw, heq⟩ := ih hl.2 hias
      refine ⟨w, hw, ?_⟩
      simp only [hai, ↓reduceIte, heq, Matrix.mul_assoc]

-- Any g ∈ InU d can be factored as (prod of height-d steps in order l) * r with r ∈ InU (d+1)
lemma factor_level_d {k : Type*} [Field k] [CharP k 2]
    (d : ℕ) (hd : d ≤ 12) (l : List (Fin 24)) (hl : l.Nodup)
    (hcover : ∀ i : Fin 24, ht0 i = d → i ∈ l)
    {g : Matrix J J (PowerSeries k)} (hg : InU d g) :
    ∃ (c : Fin 24 → PowerSeries k) (r : Matrix J J (PowerSeries k)),
      (∀ i, (PowerSeries.X : PowerSeries k) ∣ c i) ∧
      (∀ i, ht0 i ≠ d → c i = 0) ∧
      InU (d + 1) r ∧
      g = (l.map fun a => step0 a (c a)).prod * r := by
  induction hg with
  | one =>
    refine ⟨fun _ => 0, 1, fun _ => dvd_zero _, fun _ _ => rfl, InU.one, ?_⟩
    have h1 : ∀ l' : List (Fin 24), (l'.map fun a => step0 (k := k) a 0).prod = 1 := by
      intro l'; induction l' with
      | nil => rfl
      | cons a as ih => simp [step0_zero]
    rw [h1 l, Matrix.mul_one]
  | @mul_step g0 _ i x hht hx ih =>
    rcases ih with ⟨c, r, hc_dvd, hc_supp, hr, hg0⟩
    by_cases heqd : ht0 i = d
    · -- Push r ∈ InU (d + 1) past step0 i x
      obtain ⟨r', hr', hpush_r⟩ := InU_conj_right hr (InU_step i x (ht0_bounds i).1 hx)
      -- Absorb step0 i x into the height-d product!
      obtain ⟨w, hw, hins⟩ := prod_insert_step_level d hd l hl c hc_dvd i (hcover i heqd) heqd x hx
      obtain ⟨w', hw', hwinv, _⟩ := InU_inv hw
      let c' := fun a => if a = i then c a + x else c a
      refine ⟨c', w' * r', ?_, ?_, InU_mul hw' hr', ?_⟩
      · intro a; dsimp only [c']; split_ifs
        · exact dvd_add (hc_dvd a) hx
        · exact hc_dvd a
      · intro a ha; dsimp only [c']; split_ifs with h
        · subst h; exact (ha heqd).elim
        · exact hc_supp a ha
      · calc g0 * step0 i x
            = (l.map fun a => step0 a (c a)).prod * (r * step0 i x) := by rw [hg0, Matrix.mul_assoc]
          _ = (l.map fun a => step0 a (c a)).prod * (step0 i x * r') := by rw [hpush_r]
          _ = ((l.map fun a => step0 a (c a)).prod * step0 i x) * r' := by simp only [Matrix.mul_assoc]
          _ = ((l.map fun a => step0 a (c a)).prod * step0 i x) * (w * w') * r' := by rw [hwinv, Matrix.mul_one]
          _ = ((l.map fun a => step0 a (c a)).prod * step0 i x * w) * (w' * r') := by simp only [Matrix.mul_assoc]
          _ = (l.map fun a => step0 a (c' a)).prod * (w' * r') := by rw [← hins]
    · -- ht0 i ≥ d + 1: absorb directly into r!
      refine ⟨c, r * step0 i x, hc_dvd, hc_supp, InU.mul_step hr i x (by omega) hx, ?_⟩
      rw [hg0, Matrix.mul_assoc]

-- Insert an entire level-d assignment c into z (which vanishes on ht0 ≥ d)!
lemma prod_add_level_d {k : Type*} [Field k] [CharP k 2]
    (d : ℕ) (hd : d ≤ 12) (l : List (Fin 24)) (hl : l.Nodup)
    (z c : Fin 24 → PowerSeries k)
    (hz : ∀ i, (PowerSeries.X : PowerSeries k) ∣ z i)
    (hc : ∀ i, (PowerSeries.X : PowerSeries k) ∣ c i)
    (hz0 : ∀ i, d ≤ ht0 i → z i = 0)
    (hc_supp : ∀ i, ht0 i ≠ d → c i = 0) :
    ∃ w, InU (d + 1) w ∧
      (l.map fun a => step0 a (z a + c a)).prod =
        (l.map fun a => step0 a (z a)).prod * (l.map fun a => step0 a (c a)).prod * w := by
  have hmem_U1 : ∀ (l' : List (Fin 24)) (f : Fin 24 → PowerSeries k),
      (∀ a, (PowerSeries.X : PowerSeries k) ∣ f a) →
      InU 1 (l'.map fun a => step0 a (f a)).prod := by
    intro l' f hf
    induction l' with
    | nil => exact InU.one
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      exact InU_mul (InU_step a (f a) (ht0_bounds a).1 (hf a)) ih
  induction l with
  | nil => exact ⟨1, InU.one, by simp⟩
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨w0, hw0, heq0⟩ := ih hl.2
    simp only [List.map_cons, List.prod_cons]
    by_cases had : ht0 a = d
    · have hza : z a = 0 := hz0 a (by omega)
      rw [hza, zero_add, step0_zero, Matrix.one_mul, heq0]
      obtain ⟨w1, hw1, hpush1⟩ := InU_push_right hd (InU_step a (c a) (by omega) (hc a)) (hmem_U1 as z hz)
      obtain ⟨w2, hw2, hpush2⟩ := InU_conj_right hw1 (hmem_U1 as c hc)
      refine ⟨w2 * w0, InU_mul hw2 hw0, ?_⟩
      calc step0 a (c a) * ((as.map fun b => step0 b (z b)).prod * (as.map fun b => step0 b (c b)).prod * w0)
          = (step0 a (c a) * (as.map fun b => step0 b (z b)).prod) * (as.map fun b => step0 b (c b)).prod * w0 := by
              simp only [Matrix.mul_assoc]
        _ = ((as.map fun b => step0 b (z b)).prod * step0 a (c a) * w1) * (as.map fun b => step0 b (c b)).prod * w0 := by
              rw [hpush1]
        _ = (as.map fun b => step0 b (z b)).prod * step0 a (c a) * (w1 * (as.map fun b => step0 b (c b)).prod) * w0 := by
              simp only [Matrix.mul_assoc]
        _ = (as.map fun b => step0 b (z b)).prod * step0 a (c a) * ((as.map fun b => step0 b (c b)).prod * w2) * w0 := by
              rw [hpush2]
        _ = (as.map fun b => step0 b (z b)).prod * (step0 a (c a) * (as.map fun b => step0 b (c b)).prod) * (w2 * w0) := by
              simp only [Matrix.mul_assoc]
    · -- c a = 0! So step0 a (z a + c a) = step0 a (z a) and step0 a (c a) = 1!
      have hca : c a = 0 := hc_supp a had
      rw [hca, add_zero, step0_zero, Matrix.one_mul, heq0]
      exact ⟨w0, hw0, by simp only [Matrix.mul_assoc]⟩

-- MAIN REORDERING THEOREM: ANY g ∈ InU 1 can be written in ANY permutation order π!
theorem exists_reordering {k : Type*} [Field k] [CharP k 2]
    (π : Fin 24 ≃ Fin 24) {g : Matrix J J (PowerSeries k)} (hg : InU 1 g) :
    ∃ z : Fin 24 → PowerSeries k,
      (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
      (List.ofFn fun j => step0 (π j) (z j)).prod = g := by
  let l : List (Fin 24) := (List.finRange 24).map π
  have hl_nodup : l.Nodup := (List.nodup_finRange 24).map π.injective
  have hl_mem : ∀ i : Fin 24, i ∈ l := fun i => by
    simp only [l, List.mem_map]
    exact ⟨π.symm i, List.mem_finRange _, π.apply_symm_apply i⟩
  have hstep : ∀ d : ℕ, d ≤ 12 →
      ∃ (f : Fin 24 → PowerSeries k) (r : Matrix J J (PowerSeries k)),
        (∀ i, (PowerSeries.X : PowerSeries k) ∣ f i) ∧
        (∀ i, d ≤ ht0 i → f i = 0) ∧
        InU d r ∧
        g = (l.map fun a => step0 a (f a)).prod * r := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ => 0, g, fun _ => dvd_zero _, fun _ _ => rfl, InU_mono (by omega) hg, ?_⟩
      have h1 : ∀ l' : List (Fin 24), (l'.map fun a => step0 (k := k) a 0).prod = 1 := by
        intro l'; induction l' with
        | nil => rfl
        | cons a as ih => simp [step0_zero]
      rw [h1 l, Matrix.one_mul]
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨f, r, hf_dvd, hf0, hr, hgeq⟩
      rcases factor_level_d d (by omega) l hl_nodup (fun i _ => hl_mem i) hr with
        ⟨c, r1, hc_dvd, hc_supp, hr1, hreq⟩
      obtain ⟨w, hw, hadd⟩ := prod_add_level_d d (by omega) l hl_nodup f c hf_dvd hc_dvd hf0 hc_supp
      obtain ⟨w', hw', hwinv, _⟩ := InU_inv hw
      refine ⟨fun a => f a + c a, w' * r1, fun a => dvd_add (hf_dvd a) (hc_dvd a), ?_, InU_mul hw' hr1, ?_⟩
      · intro a ha
        dsimp only
        rw [hf0 a (by omega), hc_supp a (by omega), add_zero]
      · calc g = (l.map fun a => step0 a (f a)).prod * ((l.map fun a => step0 a (c a)).prod * r1) := by
              rw [hgeq, hreq]
          _ = ((l.map fun a => step0 a (f a)).prod * (l.map fun a => step0 a (c a)).prod) * (w * w') * r1 := by
              rw [hwinv, Matrix.mul_one, Matrix.mul_assoc]
          _ = ((l.map fun a => step0 a (f a)).prod * (l.map fun a => step0 a (c a)).prod * w) * (w' * r1) := by
              simp only [Matrix.mul_assoc]
          _ = (l.map fun a => step0 a (f a + c a)).prod * (w' * r1) := by rw [← hadd]
  rcases hstep 12 (le_refl 12) with ⟨f, r, hf_dvd, _, hr, hgeq⟩
  have hr1 : r = 1 := InU_top (le_refl 12) hr
  rw [hr1, Matrix.mul_one] at hgeq
  refine ⟨fun j => f (π j), fun j => hf_dvd (π j), ?_⟩
  rw [List.ofFn_eq_map]
  simpa [l, List.map_map, Function.comp_def] using hgeq.symm

lemma prod_ofFn_mem_InU1 {k : Type*} [Field k] (π : Fin 24 ≃ Fin 24)
    (z : Fin 24 → PowerSeries k) (hz : ∀ j, (PowerSeries.X : PowerSeries k) ∣ z j) :
    InU 1 (List.ofFn fun j => step0 (π j) (z j)).prod := by
  rw [List.ofFn_eq_map]
  have hgen : ∀ l : List (Fin 24), InU 1 (l.map fun j => step0 (π j) (z j)).prod := by
    intro l
    induction l with
    | nil => exact InU.one
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      exact InU_mul (InU_step (π j) (z j) (ht0_bounds (π j)).1 (hz j)) ih
  exact hgen (List.finRange 24)

theorem reordering_to_canonical {k : Type*} [Field k] [CharP k 2]
    (π : Fin 24 ≃ Fin 24) (z : Fin 24 → PowerSeries k)
    (hz : ∀ j, (PowerSeries.X : PowerSeries k) ∣ z j) :
    ∃ z0 : Fin 24 → PowerSeries k,
      (∀ i, (PowerSeries.X : PowerSeries k) ∣ z0 i) ∧
      (List.ofFn fun j => step0 (π j) (z j)).prod =
        (List.ofFn fun i => step0 i (z0 i)).prod := by
  obtain ⟨z0, hz0, heq⟩ := exists_reordering (Equiv.refl (Fin 24)) (prod_ofFn_mem_InU1 π z hz)
  exact ⟨z0, hz0, heq.symm⟩

theorem reordering_from_canonical {k : Type*} [Field k] [CharP k 2]
    (π : Fin 24 ≃ Fin 24) (z0 : Fin 24 → PowerSeries k)
    (hz0 : ∀ i, (PowerSeries.X : PowerSeries k) ∣ z0 i) :
    ∃ z : Fin 24 → PowerSeries k,
      (∀ j, (PowerSeries.X : PowerSeries k) ∣ z j) ∧
      (List.ofFn fun j => step0 (π j) (z j)).prod =
        (List.ofFn fun i => step0 i (z0 i)).prod :=
  exists_reordering π (prod_ofFn_mem_InU1 (Equiv.refl (Fin 24)) z0 hz0)

end Conjectures.LanglandsBridges.LongShortRootStationaryMaximum
