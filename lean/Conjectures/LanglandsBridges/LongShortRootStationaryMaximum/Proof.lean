import Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.Chevalley

namespace Conjectures.LanglandsBridges.LongShortRootStationaryMaximum

-- ============================================================
-- 1. Verified sparse GF(2) multivariate polynomial vector evaluator
-- ============================================================
abbrev Mon := List ℕ
abbrev Poly2 := List Mon
abbrev VecState := List (Fin 52 × Poly2)

def insertNat (v : ℕ) : Mon → Mon
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertNat v xs

def toggleMon (m : Mon) : Poly2 → Poly2
  | [] => [m]
  | x :: xs => if m == x then xs else x :: toggleMon m xs

def addPoly (p q : Poly2) : Poly2 :=
  p.foldl (fun acc m => toggleMon m acc) q

def mulVar (v : ℕ) (p : Poly2) : Poly2 :=
  p.foldl (fun acc m => toggleMon (insertNat v m) acc) []

def evalMon {R : Type*} [CommRing R] (env : ℕ → R) : Mon → R
  | [] => 1
  | v :: vs => env v * evalMon env vs

def evalPoly {R : Type*} [CommRing R] (env : ℕ → R) : Poly2 → R
  | [] => 0
  | m :: ms => evalMon env m + evalPoly env ms

lemma evalMon_insertNat {R : Type*} [CommRing R] (env : ℕ → R) (v : ℕ) (m : Mon) :
    evalMon env (insertNat v m) = env v * evalMon env m := by
  induction m with
  | nil => simp [insertNat, evalMon]
  | cons x xs ih =>
    simp only [insertNat]
    split_ifs
    · rfl
    · simp only [evalMon, ih]; ring

lemma evalPoly_toggleMon {R : Type*} [CommRing R] [CharP R 2]
    (env : ℕ → R) (m : Mon) (p : Poly2) :
    evalPoly env (toggleMon m p) = evalMon env m + evalPoly env p := by
  induction p with
  | nil => simp [toggleMon, evalPoly]
  | cons x xs ih =>
    simp only [toggleMon]
    split_ifs with h
    · have hmx : m = x := beq_iff_eq.mp h
      subst hmx
      simp only [evalPoly, ← add_assoc, add_self_char2, zero_add]
    · simp only [evalPoly, ih]; ring

lemma evalPoly_addPoly {R : Type*} [CommRing R] [CharP R 2]
    (env : ℕ → R) (p q : Poly2) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly]
  | cons m ms ih =>
    have hfold : addPoly (m :: ms) q = addPoly ms (toggleMon m q) := rfl
    rw [hfold, ih (toggleMon m q), evalPoly_toggleMon]
    simp only [evalPoly]; ring

lemma evalPoly_mulVar {R : Type*} [CommRing R] [CharP R 2]
    (env : ℕ → R) (v : ℕ) (p : Poly2) :
    evalPoly env (mulVar v p) = env v * evalPoly env p := by
  have hgen : ∀ (l : Poly2) (acc : Poly2),
      evalPoly env (l.foldl (fun a m => toggleMon (insertNat v m) a) acc) =
        evalPoly env acc + env v * evalPoly env l := by
    intro l
    induction l with
    | nil => intro acc; simp [evalPoly]
    | cons m ms ih =>
      intro acc
      simp only [List.foldl_cons, evalPoly]
      rw [ih (toggleMon (insertNat v m) acc), evalPoly_toggleMon, evalMon_insertNat]; ring
  simpa [mulVar, evalPoly] using hgen p []

def lookupVec : VecState → Fin 52 → Poly2
  | [], _ => []
  | (k, p) :: rest, b => if b == k then p else lookupVec rest b

def addEntry (st : VecState) (b : Fin 52) (p : Poly2) : VecState :=
  if p.isEmpty then st
  else
    match st with
    | [] => [(b, p)]
    | (k, v) :: rest =>
      if b == k then
        let nv := addPoly p v
        if nv.isEmpty then rest else (k, nv) :: rest
      else if b.val < k.val then (b, p) :: (k, v) :: rest
      else (k, v) :: addEntry rest b p

def evalVec {R : Type*} [CommRing R] (env : ℕ → R) (st : VecState) (b : Fin 52) : R :=
  (st.map fun q => if q.1 = b then evalPoly env q.2 else 0).sum

lemma evalVec_addEntry {R : Type*} [CommRing R] [CharP R 2]
    (env : ℕ → R) (st : VecState) (b : Fin 52) (p : Poly2) (x : Fin 52) :
    evalVec env (addEntry st b p) x =
      (if b = x then evalPoly env p else 0) + evalVec env st x := by
  by_cases hp : p.isEmpty = true
  · have hp0 : p = [] := List.isEmpty_iff.mp hp
    subst hp0
    rw [addEntry.eq_def]
    simp [evalPoly]
  · have hpf : p.isEmpty = false := Bool.eq_false_iff.mpr hp
    induction st with
    | nil => simp [addEntry, hpf, evalVec]
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [addEntry, hpf, Bool.false_eq_true, ↓reduceIte]
      by_cases hbk : b = k
      · subst hbk
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hnv : (addPoly p v).isEmpty = true
        · have hnv0 : addPoly p v = [] := List.isEmpty_iff.mp hnv
          have hsum0 : evalPoly env p + evalPoly env v = 0 := by
            rw [← evalPoly_addPoly, hnv0]; rfl
          simp only [hnv, ↓reduceIte, evalVec, List.map_cons, List.sum_cons]
          by_cases hbx : b = x
          · subst hbx; simp only [↓reduceIte, ← add_assoc, hsum0, zero_add]
          · simp [hbx]
        · have hnvf : (addPoly p v).isEmpty = false := Bool.eq_false_iff.mpr hnv
          simp only [hnvf, Bool.false_eq_true, ↓reduceIte, evalVec, List.map_cons, List.sum_cons,
            evalPoly_addPoly]
          by_cases hbx : b = x
          · subst hbx; simp only [↓reduceIte]; ring
          · simp [hbx]
      · have hbkf : (b == k) = false := beq_false_of_ne hbk
        simp only [hbkf, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : b.val < k.val
        · simp only [hlt, ↓reduceIte, evalVec, List.map_cons, List.sum_cons]
        · simp only [hlt, ↓reduceIte, evalVec, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]; ring

lemma evalVec_eq_lookupVec {R : Type*} [CommRing R]
    (env : ℕ → R) (st : VecState) (hnd : (st.map Prod.fst).Nodup) (b : Fin 52) :
    evalVec env st b = evalPoly env (lookupVec st b) := by
  induction st with
  | nil => simp [evalVec, lookupVec, evalPoly]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [evalVec, List.map_cons, List.sum_cons, lookupVec]
    by_cases hbk : b = k
    · subst hbk
      have hrest0 : evalVec env rest b = 0 := by
        have hgen : ∀ l : VecState, b ∉ l.map Prod.fst → evalVec env l b = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons q qs ihq =>
            simp only [List.map_cons, List.mem_cons, not_or] at hl
            have hne : q.1 ≠ b := fun h => hl.1 h.symm
            simp only [evalVec, List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
            exact ihq hl.2
        exact hgen rest hnd.1
      simp only [beq_self_eq_true, ↓reduceIte]
      simpa [evalVec] using congrArg (evalPoly env v + ·) hrest0
    · have hkb : k ≠ b := fun h => hbk h.symm
      have hbkf : (b == k) = false := beq_false_of_ne hbk
      simp only [hkb, hbkf, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih hnd.2

def applyStepSparse (st : VecState) (i : Fin 24) (v : ℕ) : VecState :=
  st.foldl (fun acc q =>
    let acc0 := addEntry acc q.1 q.2
    let acc1 := (adj1 i q.1).foldl (fun a b => addEntry a b (mulVar v q.2)) acc0
    (adj2 i q.1).foldl (fun a b => addEntry a b (mulVar v (mulVar v q.2))) acc1) []

lemma evalVec_foldl_addEntry {R : Type*} [CommRing R] [CharP R 2]
    (env : ℕ → R) (l : List (Fin 52)) (hl : l.Nodup) (p : Poly2) (acc : VecState) (b : Fin 52) :
    evalVec env (l.foldl (fun a c => addEntry a c p) acc) b =
      (if b ∈ l then evalPoly env p else 0) + evalVec env acc b := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih hl.2 (addEntry acc a p), evalVec_addEntry]
    by_cases hba : b = a
    · subst hba; simp [hl.1]
    · have hab : a ≠ b := fun h => hba h.symm
      simp [hba, hab]

lemma evalVec_applyStepSparse {k : Type*} [Field k] [CharP k 2]
    (env : ℕ → PowerSeries k) (st : VecState) (i : Fin 24) (v : ℕ) (b : Fin 52) :
    evalVec env (applyStepSparse st i v) b =
      Matrix.vecMul (fun x => evalVec env st (toIdx x)) (step0 i (env v)) (ofIdx b) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hgen : ∀ (l : VecState) (acc : VecState),
      evalVec env (l.foldl (fun a q =>
        let a0 := addEntry a q.1 q.2
        let a1 := (adj1 i q.1).foldl (fun r c => addEntry r c (mulVar v q.2)) a0
        (adj2 i q.1).foldl (fun r c => addEntry r c (mulVar v (mulVar v q.2))) a1) acc) b =
      evalVec env acc b +
      ∑ m : Fin 52, evalVec env l m * step0 i (env v) (ofIdx m) (ofIdx b) := by
    intro l
    induction l with
    | nil => intro acc; simp [evalVec]
    | cons q qs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      rw [evalVec_foldl_addEntry env (adj2 i q.1) (adj2_nodup i q.1),
          evalVec_foldl_addEntry env (adj1 i q.1) (adj1_nodup i q.1),
          evalVec_addEntry, evalPoly_mulVar, evalPoly_mulVar]
      have h1 : (b ∈ adj1 i q.1) ↔ c1 i q.1 b = true := by
        have ht := beq_iff_eq.mp (adj1_spec_bool i q.1 b)
        rw [List.contains_eq_mem] at ht
        exact ⟨fun hm => by rw [← ht, decide_eq_true hm], fun hc => of_decide_eq_true (ht.trans hc)⟩
      have h2 : (b ∈ adj2 i q.1) ↔ c2 i q.1 b = true := by
        have ht := beq_iff_eq.mp (adj2_spec_bool i q.1 b)
        rw [List.contains_eq_mem] at ht
        exact ⟨fun hm => by rw [← ht, decide_eq_true hm], fun hc => of_decide_eq_true (ht.trans hc)⟩
      have hq_term : (if b ∈ adj2 i q.1 then env v * (env v * evalPoly env q.2) else 0) +
          ((if b ∈ adj1 i q.1 then env v * evalPoly env q.2 else 0) +
          ((if q.1 = b then evalPoly env q.2 else 0) + evalVec env acc b)) =
          evalVec env acc b + evalPoly env q.2 * step0 i (env v) (ofIdx q.1) (ofIdx b) := by
        rw [step0_eq_c1_c2]
        have hi1 : (if b ∈ adj1 i q.1 then env v * evalPoly env q.2 else 0) =
            (if c1 i q.1 b = true then env v * evalPoly env q.2 else 0) :=
          if_congr h1 rfl rfl
        have hi2 : (if b ∈ adj2 i q.1 then env v * (env v * evalPoly env q.2) else 0) =
            (if c2 i q.1 b = true then env v * (env v * evalPoly env q.2) else 0) :=
          if_congr h2 rfl rfl
        rw [hi1, hi2]
        by_cases hqb : q.1 = b <;> cases hc1 : c1 i q.1 b <;> cases hc2 : c2 i q.1 b <;>
          simp [hqb] <;> ring
      rw [hq_term]
      have hsplit : ∑ m : Fin 52, evalVec env (q :: qs) m * step0 i (env v) (ofIdx m) (ofIdx b) =
          evalPoly env q.2 * step0 i (env v) (ofIdx q.1) (ofIdx b) +
          ∑ m : Fin 52, evalVec env qs m * step0 i (env v) (ofIdx m) (ofIdx b) := by
        have hsum : ∀ m : Fin 52, evalVec env (q :: qs) m * step0 i (env v) (ofIdx m) (ofIdx b) =
            (if q.1 = m then evalPoly env q.2 * step0 i (env v) (ofIdx m) (ofIdx b) else 0) +
            evalVec env qs m * step0 i (env v) (ofIdx m) (ofIdx b) := by
          intro m; simp only [evalVec, List.map_cons, List.sum_cons, add_mul]; split_ifs <;> simp
        simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit]; ring
  rw [applyStepSparse, hgen st []]
  simp only [evalVec, List.map_nil, List.sum_nil, zero_add, Matrix.vecMul, dotProduct]
  rw [← equivIdx.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [equivIdx, Equiv.coe_fn_mk, toIdx_ofIdx]

def initVecSparse : VecState :=
  [(4, [[]]), (19, [[]]), (20, [[]]), (21, [[]]), (51, [[0]])]

private lemma initVec_chk : ∀ m : Fin 52,
    (if (htR4 (w0R4 (ofIdx m)) == 1) then (1 : ℕ)
     else if (w0R4 (ofIdx m) == (0, -1, -2, -2)) then 2 else 0) =
    (if m == 4 || m == 19 || m == 20 || m == 21 then 1 else if m == 51 then 2 else 0) := by
  decide

lemma evalVec_initVecSparse {k : Type*} [Field k] (env : ℕ → PowerSeries k) (c : PowerSeries k)
    (hc : env 0 = c) (x : J) :
    evalVec env initVecSparse (toIdx x) = A0 c x := by
  have hval_all : ∀ m : Fin 52, evalVec env initVecSparse m =
      if m == 4 || m == 19 || m == 20 || m == 21 then 1 else if m == 51 then c else 0 := by
    intro m; fin_cases m <;> simp [initVecSparse, evalVec, evalPoly, evalMon, hc]
  have hA0 : ∀ y : J, A0 c y =
      if (∑ j, w0 y j) = 1 then (1 : PowerSeries k)
      else if w0 y = ![0, -1, -2, -2] then c else 0 := fun _ => rfl
  rw [← ofIdx_toIdx x, toIdx_ofIdx, hA0]
  set m := toIdx x
  have hm := initVec_chk m
  have hsum : (∑ j : I, w0 (ofIdx m) j) = htR4 (w0R4 (ofIdx m)) := by
    rw [Fin.sum_univ_four, ← toR4_w0]; rfl
  have hneg : (w0 (ofIdx m) = ![0, -1, -2, -2]) ↔ (w0R4 (ofIdx m) = (0, -1, -2, -2)) := by
    rw [← toR4_w0]
    exact ⟨fun h => by rw [h]; rfl, fun h => toR4_inj h⟩
  rw [hval_all m, hsum]
  by_cases h1 : htR4 (w0R4 (ofIdx m)) = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte] at hm ⊢
    by_cases h4 : (m == 4 || m == 19 || m == 20 || m == 21) = true
    · simp [h4]
    · exfalso; simp only [h4, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases h51 : (m == 51) = true
      · simp [h51] at hm
      · have h51f : (m == 51) = false := Bool.eq_false_iff.mpr h51
        simp [h51f] at hm
  · have h1f : (htR4 (w0R4 (ofIdx m)) == 1) = false := beq_false_of_ne h1
    simp only [h1, h1f, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    by_cases h2 : w0R4 (ofIdx m) = (0, -1, -2, -2)
    · have h2' : w0 (ofIdx m) = ![0, -1, -2, -2] := hneg.mpr h2
      simp only [h2, h2', beq_self_eq_true, ↓reduceIte] at hm ⊢
      by_cases h4 : (m == 4 || m == 19 || m == 20 || m == 21) = true
      · exfalso; simp [h4] at hm
      · have h51 : (m == 51) = true := by
          by_contra h51f
          have h51f' : (m == 51) = false := Bool.eq_false_iff.mpr h51f
          simp [h4, h51f'] at hm
        simp [h4, h51]
    · have h2' : ¬ (w0 (ofIdx m) = ![0, -1, -2, -2]) := mt hneg.mp h2
      have h2f : (w0R4 (ofIdx m) == (0, -1, -2, -2)) = false := beq_false_of_ne h2
      simp only [h2', h2f, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      by_cases h4 : (m == 4 || m == 19 || m == 20 || m == 21) = true
      · exfalso; simp [h4] at hm
      · by_cases h51 : (m == 51) = true
        · exfalso; simp [h4, h51] at hm
        · simp [h4, h51]

lemma evalVec_foldl_applyStepSparse {k : Type*} [Field k] [CharP k 2]
    (env : ℕ → PowerSeries k) (l : List (Fin 24 × ℕ)) (st : VecState) (b : Fin 52) :
    evalVec env (l.foldl (fun acc p => applyStepSparse acc p.1 p.2) st) b =
      Matrix.vecMul (fun x => evalVec env st (toIdx x))
        (l.map fun p => step0 p.1 (env p.2)).prod (ofIdx b) := by
  induction l generalizing st with
  | nil => simp [Matrix.vecMul_one, toIdx_ofIdx]
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
    rw [ih (applyStepSparse st p.1 p.2)]
    congr 1
    funext x
    rw [evalVec_applyStepSparse, ofIdx_toIdx]

-- ============================================================
-- 2. Backward elimination on M0 (9 roots with a_0 = 0, indices 15..23)
-- ============================================================
lemma H0_char2 {k : Type*} [Field k] [CharP k 2] (F : J → PowerSeries k) :
    H0 F = F (Sum.inl 1) + F (Sum.inl 3) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
  have h3 : (3 : PowerSeries k) = 1 := by linear_combination h2
  simp only [H0, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_ofNat, Nat.cast_one, h2, h3, zero_mul, one_mul, zero_add, add_zero]

private lemma M0_H0_check : ∀ i : Fin 24, 15 ≤ i.val →
    (∀ m : Fin 52, c1 i m 1 == c1 i m 3) ∧
    (∀ m : Fin 52, c2 i m 1 = false ∧ c2 i m 3 = false) := by decide

lemma M0_preserves_H0 {k : Type*} [Field k] [CharP k 2]
    (B : J → PowerSeries k) (i : Fin 24) (hi : 15 ≤ i.val) (z : PowerSeries k) :
    H0 (Matrix.vecMul B (step0 i z)) = H0 B := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  rw [H0_char2, H0_char2]
  obtain ⟨hc1_eq, hc2_false⟩ := M0_H0_check i hi
  have hcol : ∀ j : Fin 52, j = 1 ∨ j = 3 →
      Matrix.vecMul B (step0 i z) (ofIdx j) =
        B (ofIdx j) + ∑ m : Fin 52, B (ofIdx m) * (if c1 i m j then z else 0) := by
    intro j hj
    simp only [Matrix.vecMul, dotProduct]
    rw [← equivIdx.sum_comp]
    have hterm : ∀ m : Fin 52, B (ofIdx m) * step0 i z (ofIdx m) (ofIdx j) =
        (if m = j then B (ofIdx m) else 0) + B (ofIdx m) * (if c1 i m j then z else 0) := by
      intro m
      rw [step0_eq_c1_c2]
      have h2f : c2 i m j = false := by
        rcases hj with rfl | rfl
        · exact (hc2_false m).1
        · exact (hc2_false m).2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte, add_zero, mul_add]
      split_ifs <;> simp
    simp_rw [equivIdx, Equiv.coe_fn_mk, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have h1 := hcol 1 (Or.inl rfl)
  have h3 := hcol 3 (Or.inr rfl)
  change Matrix.vecMul B (step0 i z) (ofIdx 1) + Matrix.vecMul B (step0 i z) (ofIdx 3) =
    B (ofIdx 1) + B (ofIdx 3)
  rw [h1, h3]
  have hsum_eq : (∑ m : Fin 52, B (ofIdx m) * if c1 i m 1 then z else 0) =
      (∑ m : Fin 52, B (ofIdx m) * if c1 i m 3 then z else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [beq_iff_eq.mp (hc1_eq m)]
  rw [hsum_eq]
  have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
  linear_combination (∑ m : Fin 52, B (ofIdx m) * if c1 i m 3 then z else 0) * h2

def a1Nat (k : Fin 24) : ℕ := (posRootsR4 k).2.1.toNat

private lemma M0_edge_check : ∀ i : Fin 24, 15 ≤ i.val → ∀ r : Fin 14, ∀ m : Fin 52,
    (c1 i m ⟨28 + r.val, by omega⟩ = true →
      28 ≤ m.val ∧ m.val - 28 < 14 ∧
      ht0 ⟨m.val - 28, by omega⟩ < ht0 ⟨r.val, by omega⟩ ∧
      a1Nat ⟨r.val, by omega⟩ ≤ a1Nat ⟨m.val - 28, by omega⟩ + 1) ∧
    (c2 i m ⟨28 + r.val, by omega⟩ = true →
      28 ≤ m.val ∧ m.val - 28 < 14 ∧
      ht0 ⟨m.val - 28, by omega⟩ < ht0 ⟨r.val, by omega⟩ ∧
      a1Nat ⟨r.val, by omega⟩ ≤ a1Nat ⟨m.val - 28, by omega⟩ + 2) := by decide

lemma M0_back_step {k : Type*} [Field k] [CharP k 2]
    (B : J → PowerSeries k) (i : Fin 24) (hi : 15 ≤ i.val)
    (z : PowerSeries k) (hz : (PowerSeries.X : PowerSeries k) ∣ z)
    (j b : ℕ) (hb : b ≤ 1)
    (hafter : ∀ r : Fin 14,
      (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣
        Matrix.vecMul B (step0 i z) (Sum.inr (false, ⟨r.val, by omega⟩))) :
    ∀ r : Fin 14,
      (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣
        B (Sum.inr (false, ⟨r.val, by omega⟩)) := by
  have hstrong : ∀ H : ℕ, ∀ r : Fin 14, ht0 ⟨r.val, by omega⟩ ≤ H →
      (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣
        B (Sum.inr (false, ⟨r.val, by omega⟩)) := by
    intro H
    induction H with
    | zero =>
      intro r hr; have := (ht0_bounds ⟨r.val, by omega⟩).1; omega
    | succ H ih =>
      intro r hr
      set br : Fin 52 := ⟨28 + r.val, by omega⟩
      have hbr : ofIdx br = Sum.inr (false, ⟨r.val, by omega⟩) := by
        simp [br, ofIdx, show ¬ (28 + r.val < 4) by omega, show ¬ (28 + r.val < 28) by omega]
      have ha := hafter r
      rw [← hbr] at ha ⊢
      have hexp : Matrix.vecMul B (step0 i z) (ofIdx br) =
          B (ofIdx br) +
          ∑ m : Fin 52, B (ofIdx m) * ((if c1 i m br then z else 0) + (if c2 i m br then z ^ 2 else 0)) := by
        simp only [Matrix.vecMul, dotProduct]
        rw [← equivIdx.sum_comp]
        have hterm : ∀ m : Fin 52, B (ofIdx m) * step0 i z (ofIdx m) (ofIdx br) =
            (if m = br then B (ofIdx m) else 0) +
            B (ofIdx m) * ((if c1 i m br then z else 0) + (if c2 i m br then z ^ 2 else 0)) := by
          intro m; rw [step0_eq_c1_c2]; split_ifs <;> ring
        simp_rw [equivIdx, Equiv.coe_fn_mk, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hsum_dvd : (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣
          ∑ m : Fin 52, B (ofIdx m) * ((if c1 i m br then z else 0) + (if c2 i m br then z ^ 2 else 0)) := by
        apply Finset.dvd_sum
        intro m _
        rw [mul_add]
        apply dvd_add
        · split_ifs with hc1
          · obtain ⟨hm1, hm2, hlt, ha1⟩ := (M0_edge_check i hi r m).1 hc1
            have hBm := ih ⟨m.val - 28, hm2⟩ (by dsimp only; omega)
            have hofm : ofIdx m = Sum.inr (false, ⟨m.val - 28, by omega⟩) := by
              simp [ofIdx, show ¬ (m.val < 4) by omega, show ¬ (m.val < 28) by omega]
            rw [hofm]
            have hz1 : (PowerSeries.X : PowerSeries k) ^ 1 ∣ z := by simpa using hz
            exact X_pow_dvd_mono (by nlinarith) (X_pow_dvd_mul_pow hBm hz1)
          · simp
        · split_ifs with hc2
          · obtain ⟨hm1, hm2, hlt, ha1⟩ := (M0_edge_check i hi r m).2 hc2
            have hBm := ih ⟨m.val - 28, hm2⟩ (by dsimp only; omega)
            have hofm : ofIdx m = Sum.inr (false, ⟨m.val - 28, by omega⟩) := by
              simp [ofIdx, show ¬ (m.val < 4) by omega, show ¬ (m.val < 28) by omega]
            rw [hofm]
            have hz2 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ z ^ 2 := pow_dvd_pow_of_dvd hz 2
            exact X_pow_dvd_mono (by nlinarith) (X_pow_dvd_mul_pow hBm hz2)
          · simp
      rw [hexp] at ha
      have hsub := dvd_sub ha hsum_dvd
      simpa using hsub
  intro r
  exact hstrong 11 r (ht0_bounds ⟨r.val, by omega⟩).2

lemma M0_prod_props {k : Type*} [Field k] [CharP k 2]
    (l : List (Fin 24)) (hl : ∀ i ∈ l, 15 ≤ i.val)
    (z : Fin 24 → PowerSeries k) (hz : ∀ i, (PowerSeries.X : PowerSeries k) ∣ z i)
    (B : J → PowerSeries k) :
    H0 (Matrix.vecMul B (l.map fun i => step0 i (z i)).prod) = H0 B ∧
    ∀ j b : ℕ, b ≤ 1 →
      (∀ r : Fin 14,
        (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣
          Matrix.vecMul B (l.map fun i => step0 i (z i)).prod (Sum.inr (false, ⟨r.val, by omega⟩))) →
      ∀ r : Fin 14,
        (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣
          B (Sum.inr (false, ⟨r.val, by omega⟩)) := by
  induction l generalizing B with
  | nil =>
    exact ⟨by simp [Matrix.vecMul_one], fun _ _ _ h => by simpa [Matrix.vecMul_one] using h⟩
  | cons i is ih =>
    have hi : 15 ≤ i.val := hl i (by simp)
    have his : ∀ a ∈ is, 15 ≤ a.val := fun a ha => hl a (by simp [ha])
    simp only [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
    have hrec := ih his (Matrix.vecMul B (step0 i (z i)))
    refine ⟨hrec.1.trans (M0_preserves_H0 B i hi (z i)), fun j b hb ha => ?_⟩
    exact M0_back_step B i hi (z i) (hz i) j b hb (hrec.2 j b hb ha)

-- ============================================================
-- 3. Part 1 Obstructions via the 4-term Master Identity!
-- ============================================================
def stepsA0_1 : List (Fin 24 × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
def stepsA0_2 : List (Fin 24 × ℕ) := [(5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
def stepsA0_3 : List (Fin 24 × ℕ) := [(10, 11), (11, 12), (12, 13), (13, 14), (14, 15)]

def stepsA0Ge1 : List (Fin 24 × ℕ) :=
  (List.finRange 15).map fun k => (⟨k.val, by omega⟩, k.val + 1)

private lemma stepsA0Ge1_split : stepsA0Ge1 = stepsA0_1 ++ stepsA0_2 ++ stepsA0_3 := by decide

def stateA0_lit1 : VecState :=
  [(1, [[1]]), (4, [[]]), (19, [[]]), (20, [[]]), (21, [[]]),
   (28, [[2], [1, 1]]), (29, [[3], [1, 2]]), (30, [[5], [4]]), (32, [[1, 5]]),
   (34, [[3, 3], [2, 5]]), (35, [[0, 1]]), (37, [[4, 4], [0, 2]]), (40, [[0, 5]]),
   (42, [[4, 4, 5], [0, 2, 5], [0, 3, 3]]), (45, [[2]]), (49, [[5]]), (51, [[0]])]

def stateA0_lit2 : VecState :=
  [(1, [[1]]), (4, [[]]), (19, [[]]), (20, [[]]), (21, [[]]),
   (28, [[2], [1, 1]]), (29, [[3], [1, 2]]), (30, [[5], [4]]), (31, [[6]]),
   (32, [[7], [6], [1, 5]]), (33, [[8]]), (34, [[9], [3, 3], [2, 5]]),
   (35, [[10], [1, 8], [0, 1]]), (36, [[10]]), (37, [[4, 4], [0, 2], [2, 8]]),
   (40, [[6, 6], [0, 5], [5, 8]]), (41, [[0, 7], [5, 10]]),
   (42, [[7, 10], [6, 10], [1, 5, 10], [9, 9], [8, 9], [3, 3, 8], [2, 5, 8], [0, 1, 7],
         [4, 4, 5], [0, 2, 5], [0, 3, 3], [2, 6, 6]]),
   (45, [[2]]), (49, [[5]]), (51, [[8], [0]])]

def stateA0_lit3 : VecState :=
  [(1, [[1]]), (4, [[]]), (19, [[]]), (20, [[]]), (21, [[]]),
   (28, [[2], [1, 1]]), (29, [[3], [1, 2]]), (30, [[5], [4]]), (31, [[6]]),
   (32, [[7], [6], [1, 5]]), (33, [[8]]), (34, [[9], [3, 3], [2, 5]]),
   (35, [[10], [1, 8], [0, 1]]), (36, [[11], [10]]), (37, [[12], [4, 4], [0, 2], [2, 8]]),
   (38, [[12]]), (39, [[13]]), (40, [[14], [6, 6], [0, 5], [5, 8]]),
   (41, [[15], [1, 14], [0, 7], [5, 10], [2, 13]]),
   (42, [[1, 15], [2, 14], [1, 1, 14], [3, 13], [1, 2, 13], [5, 12], [4, 12], [6, 11],
         [7, 10], [6, 10], [1, 5, 10], [9, 9], [8, 9], [3, 3, 8], [2, 5, 8], [0, 1, 7],
         [4, 4, 5], [0, 2, 5], [0, 3, 3], [2, 6, 6]]),
   (45, [[2]]), (49, [[5]]), (51, [[8], [0]])]

private lemma stateA0_step1 :
    stepsA0_1.foldl (fun acc p => applyStepSparse acc p.1 p.2) initVecSparse = stateA0_lit1 := by decide

private lemma stateA0_step2 :
    stepsA0_2.foldl (fun acc p => applyStepSparse acc p.1 p.2) stateA0_lit1 = stateA0_lit2 := by decide

private lemma stateA0_step3 :
    stepsA0_3.foldl (fun acc p => applyStepSparse acc p.1 p.2) stateA0_lit2 = stateA0_lit3 := by decide

private lemma stateA0Ge1_eq :
    stepsA0Ge1.foldl (fun acc p => applyStepSparse acc p.1 p.2) initVecSparse = stateA0_lit3 := by
  rw [stepsA0Ge1_split, List.foldl_append, List.foldl_append, stateA0_step1, stateA0_step2, stateA0_step3]

private lemma stateA0_lit3_nodup : (stateA0_lit3.map Prod.fst).Nodup := by decide

def envCanon {k : Type*} [Field k] (c : PowerSeries k) (z0 : Fin 24 → PowerSeries k) :
    ℕ → PowerSeries k
  | 0 => c
  | i + 1 => if h : i < 24 then z0 ⟨i, h⟩ else 0

lemma split_finRange_24 :
    List.finRange 24 =
      (List.finRange 15).map (fun k => (⟨k.val, by omega⟩ : Fin 24)) ++
      (List.finRange 9).map (fun k => (⟨15 + k.val, by omega⟩ : Fin 24)) := by decide

lemma canonical_G_formulas {k : Type*} [Field k] [CharP k 2]
    (c : PowerSeries k) (z0 : Fin 24 → PowerSeries k) :
    let G := Matrix.vecMul (A0 c) ((List.finRange 15).map fun k => step0 ⟨k.val, by omega⟩ (z0 ⟨k.val, by omega⟩)).prod
    H0 G = z0 0 ∧
    G (Sum.inr (false, 0)) = z0 1 + z0 0 ^ 2 ∧
    G (Sum.inr (false, 5)) = z0 7 ∧
    G (Sum.inr (false, 9)) = z0 11 + z0 3 ^ 2 + c * z0 1 + z0 1 * z0 7 ∧
    G (Sum.inr (false, 10)) = z0 11 := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  set env := envCanon c z0
  have heval : ∀ b : Fin 52,
      evalVec env stateA0_lit3 b =
        Matrix.vecMul (A0 c) ((List.finRange 15).map fun k => step0 ⟨k.val, by omega⟩ (z0 ⟨k.val, by omega⟩)).prod (ofIdx b) := by
    intro b
    rw [← stateA0Ge1_eq, evalVec_foldl_applyStepSparse]
    have hA : (fun x => evalVec env initVecSparse (toIdx x)) = A0 c := funext (evalVec_initVecSparse env c rfl)
    rw [hA]
    congr 2
  have hread : ∀ b : Fin 52,
      Matrix.vecMul (A0 c) ((List.finRange 15).map fun k => step0 ⟨k.val, by omega⟩ (z0 ⟨k.val, by omega⟩)).prod (ofIdx b) =
        evalPoly env (lookupVec stateA0_lit3 b) := fun b => by
    rw [← heval b, evalVec_eq_lookupVec env stateA0_lit3 stateA0_lit3_nodup b]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [H0_char2]
    change Matrix.vecMul (A0 c) _ (ofIdx 1) + Matrix.vecMul (A0 c) _ (ofIdx 3) = z0 0
    rw [hread 1, hread 3]
    simp [stateA0_lit3, lookupVec, evalPoly, evalMon, env, envCanon]
  · change Matrix.vecMul (A0 c) _ (ofIdx 28) = _
    rw [hread 28]; simp [stateA0_lit3, lookupVec, evalPoly, evalMon, env, envCanon]; ring
  · change Matrix.vecMul (A0 c) _ (ofIdx 33) = _
    rw [hread 33]; simp [stateA0_lit3, lookupVec, evalPoly, evalMon, env, envCanon]
  · change Matrix.vecMul (A0 c) _ (ofIdx 37) = _
    rw [hread 37]; simp [stateA0_lit3, lookupVec, evalPoly, evalMon, env, envCanon]; ring
  · change Matrix.vecMul (A0 c) _ (ofIdx 38) = _
    rw [hread 38]; simp [stateA0_lit3, lookupVec, evalPoly, evalMon, env, envCanon]

private lemma a0_eq_one_lt14 : ∀ r : Fin 14, (posRootsR4 ⟨r.val, by omega⟩).1.toNat = 1 := by decide
private lemma a1Nat_9 : a1Nat ⟨9, by omega⟩ = 2 := by decide
private lemma a1Nat_10 : a1Nat ⟨10, by omega⟩ = 2 := by decide

theorem obstruction_D_jb {k : Type*} [Field k] [CharP k 2]
    (n h : ℕ) (c P : PowerSeries k)
    (hc1 : (PowerSeries.X : PowerSeries k) ∣ c) (hc2 : ¬ (PowerSeries.X : PowerSeries k) ^ 2 ∣ c)
    (hP1 : (PowerSeries.X : PowerSeries k) ^ h ∣ P) (hP2 : ¬ (PowerSeries.X : PowerSeries k) ^ (h + 1) ∣ P)
    (j b : ℕ) (hb : b ≤ 1) (hL : h < hgt (D j b) - n)
    (z0 : Fin 24 → PowerSeries k) (hz0 : ∀ i, (PowerSeries.X : PowerSeries k) ∣ z0 i)
    (hdiv : ∀ i : Fin 24,
      (PowerSeries.X : PowerSeries k) ^ (∑ m : I, (β0 i m).toNat * D j b m) ∣
        Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod (Sum.inr (false, i)))
    (hH_cong : (PowerSeries.X : PowerSeries k) ^ (hgt (D j b) - n) ∣
        H0 (Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod) - P) :
    (b = 0 → j ≤ 2 * h + 1) ∧ (b = 1 → j ≤ 2 * h) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  set G := Matrix.vecMul (A0 c) ((List.finRange 15).map fun m => step0 ⟨m.val, by omega⟩ (z0 ⟨m.val, by omega⟩)).prod
  have hprod_split : Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod =
      Matrix.vecMul G (((List.finRange 9).map fun m => (⟨15 + m.val, by omega⟩ : Fin 24)).map
        fun m => step0 m (z0 m)).prod := by
    rw [List.ofFn_eq_map, split_finRange_24, List.map_append, List.prod_append, ← Matrix.vecMul_vecMul]
    simp only [G, List.map_map, Function.comp_def]
  have hM0 := M0_prod_props ((List.finRange 9).map fun m => (⟨15 + m.val, by omega⟩ : Fin 24))
    (fun i hi => by simp only [List.mem_map] at hi; rcases hi with ⟨m, _, rfl⟩; simp)
    z0 hz0 G
  rw [hprod_split, hM0.1] at hH_cong
  have hdiv_r : ∀ r : Fin 14,
      (PowerSeries.X : PowerSeries k) ^ (j + b * a1Nat ⟨r.val, by omega⟩) ∣ G (Sum.inr (false, ⟨r.val, by omega⟩)) := by
    apply hM0.2 j b hb
    intro r
    have h := hdiv ⟨r.val, by omega⟩
    rw [hprod_split] at h
    have hexp : (∑ m : I, (β0 ⟨r.val, by omega⟩ m).toNat * D j b m) = j + b * a1Nat ⟨r.val, by omega⟩ := by
      have ha0 := a0_eq_one_lt14 r
      rw [Fin.sum_univ_four]
      simp only [D, β0, ofR4, a1Nat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha0]
      ring
    rwa [hexp] at h
  obtain ⟨hHG, hG0, hG5, hG9, hG10⟩ := canonical_G_formulas c z0
  rw [hHG] at hH_cong
  have hu_sub : (PowerSeries.X : PowerSeries k) ^ (h + 1) ∣ z0 0 - P :=
    X_pow_dvd_mono (by omega) hH_cong
  have hu1 : (PowerSeries.X : PowerSeries k) ^ h ∣ z0 0 := by
    have h1 := dvd_add (X_pow_dvd_mono (by omega) hu_sub) hP1
    have : z0 0 - P + P = z0 0 := by ring
    rwa [this] at h1
  have hu2 : ¬ (PowerSeries.X : PowerSeries k) ^ (h + 1) ∣ z0 0 := by
    intro hd
    apply hP2
    have h1 := dvd_sub hd hu_sub
    have : z0 0 - (z0 0 - P) = P := by ring
    rwa [this] at h1
  have hmaster : G (Sum.inr (false, 9)) + c * G (Sum.inr (false, 0)) +
      z0 1 * G (Sum.inr (false, 5)) + G (Sum.inr (false, 10)) = c * z0 0 ^ 2 + z0 3 ^ 2 := by
    dsimp only [G]
    rw [hG0, hG5, hG9, hG10]
    have h2 : (2 : PowerSeries k) = 0 := CharP.cast_eq_zero (PowerSeries k) 2
    linear_combination (z0 11 + c * z0 1 + z0 1 * z0 7) * h2
  have h0_dvd : (PowerSeries.X : PowerSeries k) ^ j ∣ G (Sum.inr (false, 0)) := by
    simpa [a1Nat, posRootsR4] using hdiv_r ⟨0, by omega⟩
  have h5_dvd : (PowerSeries.X : PowerSeries k) ^ (j + b) ∣ G (Sum.inr (false, 5)) := by
    simpa [a1Nat, posRootsR4] using hdiv_r ⟨5, by omega⟩
  have h9_dvd : (PowerSeries.X : PowerSeries k) ^ (j + 2 * b) ∣ G (Sum.inr (false, 9)) := by
    have := hdiv_r ⟨9, by omega⟩
    rw [a1Nat_9, mul_comm b 2] at this; exact this
  have h10_dvd : (PowerSeries.X : PowerSeries k) ^ (j + 2 * b) ∣ G (Sum.inr (false, 10)) := by
    have := hdiv_r ⟨10, by omega⟩
    rw [a1Nat_10, mul_comm b 2] at this; exact this
  have h_not := odd_val_plus_sq_not_dvd (y := z0 3) hc1 hc2 hu1 hu2
  have hc1' : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using hc1
  have hz1' : (PowerSeries.X : PowerSeries k) ^ 1 ∣ z0 1 := by simpa using hz0 1
  constructor
  · intro hb0
    subst hb0
    by_contra hgt
    apply h_not
    rw [← hmaster]
    apply dvd_add (dvd_add (dvd_add _ _) _) _
    · exact X_pow_dvd_mono (by omega) h9_dvd
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hc1' h0_dvd)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hz1' h5_dvd)
    · exact X_pow_dvd_mono (by omega) h10_dvd
  · intro hb1
    subst hb1
    by_contra hgt
    apply h_not
    rw [← hmaster]
    apply dvd_add (dvd_add (dvd_add _ _) _) _
    · exact X_pow_dvd_mono (by omega) h9_dvd
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hc1' h0_dvd)
    · exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hz1' h5_dvd)
    · exact X_pow_dvd_mono (by omega) h10_dvd

-- ============================================================
-- 4. Part 2 Attainment Witnesses (0 vars, 3 vars, 6 vars!)
-- ============================================================
def stateW3_lit : VecState :=
  [(1, [[1]]), (4, [[]]), (19, [[]]), (20, [[]]), (21, [[]]), (28, [[1, 1]]), (35, [[2], [0, 1]]), (51, [[0]])]

def stateW12_lit : VecState :=
  [(1, [[1]]), (4, [[]]), (19, [[]]), (20, [[]]), (21, [[]]), (28, [[2], [1, 1]]), (29, [[3], [1, 2]]),
   (34, [[4], [3, 3]]), (35, [[5], [0, 1]]), (37, [[0, 2]]), (42, [[4, 4], [0, 3, 3]]), (45, [[2]]), (51, [[0]])]

private lemma stateW3_eq :
    ([(0, 1), (9, 2), (10, 2)] : List (Fin 24 × ℕ)).foldl (fun acc p => applyStepSparse acc p.1 p.2) initVecSparse =
      stateW3_lit := by decide

private lemma stateW12_eq :
    ([(0, 1), (1, 2), (2, 3), (8, 4), (9, 5), (10, 5)] : List (Fin 24 × ℕ)).foldl
      (fun acc p => applyStepSparse acc p.1 p.2) initVecSparse = stateW12_lit := by decide

private lemma stateW3_nodup : (stateW3_lit.map Prod.fst).Nodup := by decide
private lemma stateW12_nodup : (stateW12_lit.map Prod.fst).Nodup := by decide

private lemma stateW3_h1 : lookupVec stateW3_lit 1 = [[1]] := by decide
private lemma stateW3_h3 : lookupVec stateW3_lit 3 = [] := by decide
private lemma stateW3_n0 : lookupVec stateW3_lit 28 = [[1, 1]] := by decide
private lemma stateW3_n7 : lookupVec stateW3_lit 35 = [[2], [0, 1]] := by decide
private lemma stateW3_n23 : lookupVec stateW3_lit 51 = [[0]] := by decide
private lemma stateW3_other :
    (List.finRange 24).all (fun i =>
      i == 0 || i == 7 || i == 23 || (lookupVec stateW3_lit ⟨28 + i.val, by omega⟩).isEmpty) = true := by
  decide

private lemma stateW12_h1 : lookupVec stateW12_lit 1 = [[1]] := by decide
private lemma stateW12_h3 : lookupVec stateW12_lit 3 = [] := by decide
private lemma stateW12_n0 : lookupVec stateW12_lit 28 = [[2], [1, 1]] := by decide
private lemma stateW12_n1 : lookupVec stateW12_lit 29 = [[3], [1, 2]] := by decide
private lemma stateW12_n6 : lookupVec stateW12_lit 34 = [[4], [3, 3]] := by decide
private lemma stateW12_n7 : lookupVec stateW12_lit 35 = [[5], [0, 1]] := by decide
private lemma stateW12_n9 : lookupVec stateW12_lit 37 = [[0, 2]] := by decide
private lemma stateW12_n14 : lookupVec stateW12_lit 42 = [[4, 4], [0, 3, 3]] := by decide
private lemma stateW12_n17 : lookupVec stateW12_lit 45 = [[2]] := by decide
private lemma stateW12_n23 : lookupVec stateW12_lit 51 = [[0]] := by decide
private lemma stateW12_other :
    (List.finRange 24).all (fun i =>
      i == 0 || i == 1 || i == 6 || i == 7 || i == 9 || i == 14 || i == 17 || i == 23 ||
      (lookupVec stateW12_lit ⟨28 + i.val, by omega⟩).isEmpty) = true := by
  decide

private lemma prod_ofFn_zero {k : Type*} [Field k] [CharP k 2] :
    (List.ofFn fun i : Fin 24 => step0 (k := k) i 0).prod = 1 := by
  rw [List.ofFn_eq_map]
  have hgen : ∀ l : List (Fin 24), (l.map fun i => step0 (k := k) i 0).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons a as _ => simp [step0_zero]
  exact hgen _

private lemma prod_ofFn_W3 {k : Type*} [Field k] [CharP k 2] (P c : PowerSeries k) :
    let z0 : Fin 24 → PowerSeries k := fun i => if i = 0 then P else if i = 9 ∨ i = 10 then c * P else 0
    (List.ofFn fun i => step0 i (z0 i)).prod = step0 0 P * step0 9 (c * P) * step0 10 (c * P) := by
  have hlist : List.finRange 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
    decide
  dsimp only
  rw [List.ofFn_eq_map, hlist]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Fin.isValue,
    step0_zero, Matrix.mul_one, Matrix.one_mul, ↓reduceIte, true_or, or_true,
    show ¬ ((1 : Fin 24) = 0) by decide, show ¬ ((1 : Fin 24) = 9 ∨ (1 : Fin 24) = 10) by decide,
    show ¬ ((2 : Fin 24) = 0) by decide, show ¬ ((2 : Fin 24) = 9 ∨ (2 : Fin 24) = 10) by decide,
    show ¬ ((3 : Fin 24) = 0) by decide, show ¬ ((3 : Fin 24) = 9 ∨ (3 : Fin 24) = 10) by decide,
    show ¬ ((4 : Fin 24) = 0) by decide, show ¬ ((4 : Fin 24) = 9 ∨ (4 : Fin 24) = 10) by decide,
    show ¬ ((5 : Fin 24) = 0) by decide, show ¬ ((5 : Fin 24) = 9 ∨ (5 : Fin 24) = 10) by decide,
    show ¬ ((6 : Fin 24) = 0) by decide, show ¬ ((6 : Fin 24) = 9 ∨ (6 : Fin 24) = 10) by decide,
    show ¬ ((7 : Fin 24) = 0) by decide, show ¬ ((7 : Fin 24) = 9 ∨ (7 : Fin 24) = 10) by decide,
    show ¬ ((8 : Fin 24) = 0) by decide, show ¬ ((8 : Fin 24) = 9 ∨ (8 : Fin 24) = 10) by decide,
    show ¬ ((9 : Fin 24) = 0) by decide,
    show ¬ ((10 : Fin 24) = 0) by decide,
    show ¬ ((11 : Fin 24) = 0) by decide, show ¬ ((11 : Fin 24) = 9 ∨ (11 : Fin 24) = 10) by decide,
    show ¬ ((12 : Fin 24) = 0) by decide, show ¬ ((12 : Fin 24) = 9 ∨ (12 : Fin 24) = 10) by decide,
    show ¬ ((13 : Fin 24) = 0) by decide, show ¬ ((13 : Fin 24) = 9 ∨ (13 : Fin 24) = 10) by decide,
    show ¬ ((14 : Fin 24) = 0) by decide, show ¬ ((14 : Fin 24) = 9 ∨ (14 : Fin 24) = 10) by decide,
    show ¬ ((15 : Fin 24) = 0) by decide, show ¬ ((15 : Fin 24) = 9 ∨ (15 : Fin 24) = 10) by decide,
    show ¬ ((16 : Fin 24) = 0) by decide, show ¬ ((16 : Fin 24) = 9 ∨ (16 : Fin 24) = 10) by decide,
    show ¬ ((17 : Fin 24) = 0) by decide, show ¬ ((17 : Fin 24) = 9 ∨ (17 : Fin 24) = 10) by decide,
    show ¬ ((18 : Fin 24) = 0) by decide, show ¬ ((18 : Fin 24) = 9 ∨ (18 : Fin 24) = 10) by decide,
    show ¬ ((19 : Fin 24) = 0) by decide, show ¬ ((19 : Fin 24) = 9 ∨ (19 : Fin 24) = 10) by decide,
    show ¬ ((20 : Fin 24) = 0) by decide, show ¬ ((20 : Fin 24) = 9 ∨ (20 : Fin 24) = 10) by decide,
    show ¬ ((21 : Fin 24) = 0) by decide, show ¬ ((21 : Fin 24) = 9 ∨ (21 : Fin 24) = 10) by decide,
    show ¬ ((22 : Fin 24) = 0) by decide, show ¬ ((22 : Fin 24) = 9 ∨ (22 : Fin 24) = 10) by decide,
    show ¬ ((23 : Fin 24) = 0) by decide, show ¬ ((23 : Fin 24) = 9 ∨ (23 : Fin 24) = 10) by decide,
    Matrix.mul_assoc]

private noncomputable def zW12 {k : Type*} [Field k] (c P : PowerSeries k) (i : Fin 24) : PowerSeries k :=
  if i = 0 then P
  else if i = 1 then P ^ 2
  else if i = 2 then P ^ 3
  else if i = 8 then P ^ 6
  else if i = 9 ∨ i = 10 then c * P
  else 0

private lemma prod_ofFn_W12 {k : Type*} [Field k] [CharP k 2] (P c : PowerSeries k) :
    (List.ofFn fun i => step0 i (zW12 c P i)).prod =
      step0 0 P * step0 1 (P ^ 2) * step0 2 (P ^ 3) * step0 8 (P ^ 6) * step0 9 (c * P) * step0 10 (c * P) := by
  have hlist : List.finRange 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
    decide
  have hzero : ∀ i : Fin 24, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → i ≠ 10 → zW12 c P i = 0 := by
    intro i h0 h1 h2 h8 h9 h10; simp [zW12, h0, h1, h2, h8, h9, h10]
  have hz0 : zW12 c P 0 = P := by simp [zW12]
  have hz1 : zW12 c P 1 = P ^ 2 := by simp [zW12]
  have hz2 : zW12 c P 2 = P ^ 3 := by simp [zW12]
  have hz8 : zW12 c P 8 = P ^ 6 := by simp [zW12]
  have hz9 : zW12 c P 9 = c * P := by simp [zW12]
  have hz10 : zW12 c P 10 = c * P := by simp [zW12]
  rw [List.ofFn_eq_map, hlist]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    hz0, hz1, hz2, hz8, hz9, hz10,
    hzero 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hzero 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    step0_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

private lemma attainment_W12 {k : Type*} [Field k] [CharP k 2]
    (h j : ℕ) (hh : 1 ≤ h) (hj : j ≤ 2 * h + 1)
    (c P : PowerSeries k) (hc1 : (PowerSeries.X : PowerSeries k) ∣ c)
    (hP1 : (PowerSeries.X : PowerSeries k) ^ h ∣ P) :
    ∃ z0 : Fin 24 → PowerSeries k,
      (∀ i, (PowerSeries.X : PowerSeries k) ∣ z0 i) ∧
      (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ m : I, (β0 i m).toNat * D j 0 m) ∣
        Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod (Sum.inr (false, i))) ∧
      H0 (Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod) = P := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hP_dvd1 : (PowerSeries.X : PowerSeries k) ∣ P := by simpa using X_pow_dvd_mono hh hP1
  refine ⟨zW12 c P, ?_, ?_, ?_⟩
  · intro i; unfold zW12; split_ifs
    · exact hP_dvd1
    · exact dvd_pow hP_dvd1 (by omega)
    · exact dvd_pow hP_dvd1 (by omega)
    · exact dvd_pow hP_dvd1 (by omega)
    · exact dvd_mul_of_dvd_left hc1 P
    · exact dvd_zero _
  · set env : ℕ → PowerSeries k := fun v =>
      match v with | 0 => c | 1 => P | 2 => P ^ 2 | 3 => P ^ 3 | 4 => P ^ 6 | _ => c * P
    have hread : ∀ b : Fin 52,
        Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (zW12 c P m)).prod (ofIdx b) =
          evalPoly env (lookupVec stateW12_lit b) := fun b => by
      rw [← evalVec_eq_lookupVec env stateW12_lit stateW12_nodup b, ← stateW12_eq, evalVec_foldl_applyStepSparse]
      have hA : (fun x => evalVec env initVecSparse (toIdx x)) = A0 c := funext (evalVec_initVecSparse env c rfl)
      rw [hA, prod_ofFn_W12 P c]; simp [env, Matrix.mul_assoc]
    intro i
    have hof : (Sum.inr (false, i) : J) = ofIdx ⟨28 + i.val, by omega⟩ := by
      simp [ofIdx, show ¬ (28 + i.val < 4) by omega, show ¬ (28 + i.val < 28) by omega]
    rw [hof, hread ⟨28 + i.val, by omega⟩]
    have hsum_eq : (∑ m : I, (β0 i m).toNat * D j 0 m) = (posRootsR4 i).1.toNat * j := by
      rw [Fin.sum_univ_four]; simp [D, β0, ofR4]
    rw [hsum_eq]
    by_cases hi0 : i = 0
    · subst hi0; rw [show (⟨28 + (0 : Fin 24).val, by omega⟩ : Fin 52) = 28 from rfl, stateW12_n0]
      simp [evalPoly, evalMon, env, sq, add_self_char2]
    · by_cases hi1 : i = 1
      · subst hi1; rw [show (⟨28 + (1 : Fin 24).val, by omega⟩ : Fin 52) = 29 from rfl, stateW12_n1]
        simp [evalPoly, evalMon, env, pow_succ, mul_comm, add_self_char2]
      · by_cases hi6 : i = 6
        · subst hi6; rw [show (⟨28 + (6 : Fin 24).val, by omega⟩ : Fin 52) = 34 from rfl, stateW12_n6]
          simp [evalPoly, evalMon, env, ← pow_add, add_self_char2]
        · by_cases hi7 : i = 7
          · subst hi7; rw [show (⟨28 + (7 : Fin 24).val, by omega⟩ : Fin 52) = 35 from rfl, stateW12_n7]
            simp [evalPoly, evalMon, env, add_self_char2]
          · by_cases hi9 : i = 9
            · subst hi9; rw [show (⟨28 + (9 : Fin 24).val, by omega⟩ : Fin 52) = 37 from rfl, stateW12_n9]
              rw [show (posRootsR4 9).1.toNat = 1 by decide, one_mul]
              simp only [evalPoly, evalMon, env, mul_one, add_zero]
              have hc1' : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using hc1
              have hP2 : (PowerSeries.X : PowerSeries k) ^ (2 * h) ∣ P ^ 2 := by
                rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hP1 2
              exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hc1' hP2)
            · by_cases hi14 : i = 14
              · subst hi14; rw [show (⟨28 + (14 : Fin 24).val, by omega⟩ : Fin 52) = 42 from rfl, stateW12_n14]
                rw [show (posRootsR4 14).1.toNat = 2 by decide]
                simp only [evalPoly, evalMon, env, mul_one, add_zero]
                have hP6 : (PowerSeries.X : PowerSeries k) ^ (6 * h) ∣ P ^ 6 := by
                  rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hP1 6
                have hP12 : (PowerSeries.X : PowerSeries k) ^ (12 * h) ∣ P ^ 6 * P ^ 6 :=
                  X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hP6 hP6)
                have hc1' : (PowerSeries.X : PowerSeries k) ^ 1 ∣ c := by simpa using hc1
                have hP3 : (PowerSeries.X : PowerSeries k) ^ (3 * h) ∣ P ^ 3 := by
                  rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hP1 3
                have hcP6 : (PowerSeries.X : PowerSeries k) ^ (1 + 6 * h) ∣ c * (P ^ 3 * P ^ 3) :=
                  X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hc1' (X_pow_dvd_mul_pow hP3 hP3))
                exact dvd_add (X_pow_dvd_mono (by omega) hP12) (X_pow_dvd_mono (by omega) hcP6)
              · by_cases hi17 : i = 17
                · subst hi17; rw [show (⟨28 + (17 : Fin 24).val, by omega⟩ : Fin 52) = 45 from rfl, stateW12_n17]
                  simp [posRootsR4]
                · by_cases hi23 : i = 23
                  · subst hi23; rw [show (⟨28 + (23 : Fin 24).val, by omega⟩ : Fin 52) = 51 from rfl, stateW12_n23]
                    simp [posRootsR4]
                  · have hemp : lookupVec stateW12_lit ⟨28 + i.val, by omega⟩ = [] := by
                      have h := List.all_eq_true.mp stateW12_other i (List.mem_finRange i)
                      simp only [Bool.or_eq_true, beq_iff_eq, hi0, hi1, hi6, hi7, hi9, hi14, hi17, hi23,
                        false_or] at h
                      exact List.isEmpty_iff.mp h
                    rw [hemp]; simp [evalPoly]
  · set env : ℕ → PowerSeries k := fun v =>
      match v with | 0 => c | 1 => P | 2 => P ^ 2 | 3 => P ^ 3 | 4 => P ^ 6 | _ => c * P
    have hread : ∀ b : Fin 52,
        Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (zW12 c P m)).prod (ofIdx b) =
          evalPoly env (lookupVec stateW12_lit b) := fun b => by
      rw [← evalVec_eq_lookupVec env stateW12_lit stateW12_nodup b, ← stateW12_eq, evalVec_foldl_applyStepSparse]
      have hA : (fun x => evalVec env initVecSparse (toIdx x)) = A0 c := funext (evalVec_initVecSparse env c rfl)
      rw [hA, prod_ofFn_W12 P c]; simp [env, Matrix.mul_assoc]
    rw [H0_char2]
    change Matrix.vecMul (A0 c) _ (ofIdx 1) + Matrix.vecMul (A0 c) _ (ofIdx 3) = P
    rw [hread 1, hread 3, stateW12_h1, stateW12_h3]
    simp [evalPoly, evalMon, env]

theorem attainment_canonical {k : Type*} [Field k] [CharP k 2]
    (n h : ℕ) (_hn : 2 ≤ n) (hh : 1 ≤ h) (_hhn : h < n)
    (c P : PowerSeries k) (hc1 : (PowerSeries.X : PowerSeries k) ∣ c)
    (hP1 : (PowerSeries.X : PowerSeries k) ^ h ∣ P) :
    ∃ z0 : Fin 24 → PowerSeries k,
      (∀ i, (PowerSeries.X : PowerSeries k) ∣ z0 i) ∧
      (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ j : I, (β0 i j).toNat * top n h j) ∣
        Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod (Sum.inr (false, i))) ∧
      (0 < hgt (top n h) - n →
        (PowerSeries.X : PowerSeries k) ^ (hgt (top n h) - n) ∣
          H0 (Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod) - P) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hP_dvd1 : (PowerSeries.X : PowerSeries k) ∣ P := by simpa using X_pow_dvd_mono hh hP1
  unfold top
  split_ifs with h1 h2 h3 h4
  · obtain ⟨z0, hz0, hdiv0, hH0⟩ := attainment_W12 h n hh h1 c P hc1 hP1
    exact ⟨z0, hz0, hdiv0, fun _ => by rw [hH0, sub_self]; exact dvd_zero _⟩
  · obtain ⟨z0, hz0, hdiv0, hH0⟩ := attainment_W12 h (2 * h + 1) hh (le_refl _) c P hc1 hP1
    exact ⟨z0, hz0, hdiv0, fun _ => by rw [hH0, sub_self]; exact dvd_zero _⟩
  · -- Case 3: top = D (2*h) 1 -> 3-var witness W3!
    let z0 : Fin 24 → PowerSeries k := fun i => if i = 0 then P else if i = 9 ∨ i = 10 then c * P else 0
    refine ⟨z0, ?_, ?_, ?_⟩
    · intro i; dsimp only [z0]; split_ifs
      · exact hP_dvd1
      · exact dvd_mul_of_dvd_left hc1 P
      · exact dvd_zero _
    · set env : ℕ → PowerSeries k := fun v => match v with | 0 => c | 1 => P | _ => c * P
      have hread : ∀ b : Fin 52,
          Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod (ofIdx b) =
            evalPoly env (lookupVec stateW3_lit b) := fun b => by
        rw [← evalVec_eq_lookupVec env stateW3_lit stateW3_nodup b, ← stateW3_eq, evalVec_foldl_applyStepSparse]
        have hA : (fun x => evalVec env initVecSparse (toIdx x)) = A0 c := funext (evalVec_initVecSparse env c rfl)
        rw [hA, prod_ofFn_W3 P c]; simp [env, Matrix.mul_assoc]
      intro i
      have hof : (Sum.inr (false, i) : J) = ofIdx ⟨28 + i.val, by omega⟩ := by
        simp [ofIdx, show ¬ (28 + i.val < 4) by omega, show ¬ (28 + i.val < 28) by omega]
      rw [hof, hread ⟨28 + i.val, by omega⟩]
      have hsum_eq : (∑ j : I, (β0 i j).toNat * D (2 * h) 1 j) =
          (posRootsR4 i).1.toNat * (2 * h) + (posRootsR4 i).2.1.toNat := by
        rw [Fin.sum_univ_four]; simp [D, β0, ofR4]
      rw [hsum_eq]
      by_cases hi0 : i = 0
      · subst hi0; rw [show (⟨28 + (0 : Fin 24).val, by omega⟩ : Fin 52) = 28 from rfl, stateW3_n0]
        rw [show (posRootsR4 0).1.toNat = 1 by decide, show (posRootsR4 0).2.1.toNat = 0 by decide, one_mul, add_zero]
        simp only [evalPoly, evalMon, env, mul_one, add_zero]
        exact X_pow_dvd_mono (by omega) (X_pow_dvd_mul_pow hP1 hP1)
      · by_cases hi7 : i = 7
        · subst hi7; rw [show (⟨28 + (7 : Fin 24).val, by omega⟩ : Fin 52) = 35 from rfl, stateW3_n7]
          simp [evalPoly, evalMon, env, add_self_char2]
        · by_cases hi23 : i = 23
          · subst hi23; rw [show (⟨28 + (23 : Fin 24).val, by omega⟩ : Fin 52) = 51 from rfl, stateW3_n23]
            simp only [evalPoly, evalMon, env, mul_one, add_zero, posRootsR4, Int.toNat_zero,
              Int.toNat_one, zero_mul, zero_add, pow_one]
            exact hc1
          · have hemp : lookupVec stateW3_lit ⟨28 + i.val, by omega⟩ = [] := by
              have h := List.all_eq_true.mp stateW3_other i (List.mem_finRange i)
              simp only [Bool.or_eq_true, beq_iff_eq, hi0, hi7, hi23, false_or] at h
              exact List.isEmpty_iff.mp h
            rw [hemp]; simp [evalPoly]
    · intro _
      set env : ℕ → PowerSeries k := fun v => match v with | 0 => c | 1 => P | _ => c * P
      have hread : ∀ b : Fin 52,
          Matrix.vecMul (A0 c) (List.ofFn fun m => step0 m (z0 m)).prod (ofIdx b) =
            evalPoly env (lookupVec stateW3_lit b) := fun b => by
        rw [← evalVec_eq_lookupVec env stateW3_lit stateW3_nodup b, ← stateW3_eq, evalVec_foldl_applyStepSparse]
        have hA : (fun x => evalVec env initVecSparse (toIdx x)) = A0 c := funext (evalVec_initVecSparse env c rfl)
        rw [hA, prod_ofFn_W3 P c]; simp [env, Matrix.mul_assoc]
      rw [H0_char2]
      change (PowerSeries.X : PowerSeries k) ^ _ ∣
        Matrix.vecMul (A0 c) _ (ofIdx 1) + Matrix.vecMul (A0 c) _ (ofIdx 3) - P
      rw [hread 1, hread 3, stateW3_h1, stateW3_h3]
      simp [evalPoly, evalMon, env]
  · -- Case 4: Even (n + h), top = D ((n + h)/2) 0 -> 0-var witness z0 = 0!
    refine ⟨fun _ => 0, fun _ => dvd_zero _, ?_, ?_⟩
    · intro i
      rw [prod_ofFn_zero, Matrix.vecMul_one]
      have hA : A0 c (Sum.inr (false, i)) = if i = 23 then c else 0 := by
        rw [← evalVec_initVecSparse (fun _ => c) c rfl]
        fin_cases i <;> simp [toIdx, initVecSparse, evalVec, evalPoly, evalMon]
      rw [hA]
      split_ifs with hi
      · subst hi
        have hexp : (∑ j : I, (β0 23 j).toNat * D ((n + h) / 2) 0 j) = 0 := by
          rw [Fin.sum_univ_four]; simp [D, β0, ofR4, posRootsR4]
        rw [hexp, pow_zero]; exact one_dvd _
      · exact dvd_zero _
    · intro _
      rw [prod_ofFn_zero, Matrix.vecMul_one, H0_char2]
      have hA1 : A0 c (ofIdx 1) = 0 := by
        rw [← evalVec_initVecSparse (fun _ => c) c rfl, toIdx_ofIdx]; simp [initVecSparse, evalVec]
      have hA3 : A0 c (ofIdx 3) = 0 := by
        rw [← evalVec_initVecSparse (fun _ => c) c rfl, toIdx_ofIdx]; simp [initVecSparse, evalVec]
      change (PowerSeries.X : PowerSeries k) ^ _ ∣ A0 c (ofIdx 1) + A0 c (ofIdx 3) - P
      rw [hA1, hA3, zero_add, zero_sub, dvd_neg]
      rcases h4 with ⟨m, hm⟩
      have hL : hgt (D ((n + h) / 2) 0) - n = h := by simp [hgt, D]; omega
      rw [hL]; exact hP1
  · -- Case 5: Odd (n + h), top = D ((n + h - 3)/2) 1 -> 0-var witness z0 = 0!
    refine ⟨fun _ => 0, fun _ => dvd_zero _, ?_, ?_⟩
    · intro i
      rw [prod_ofFn_zero, Matrix.vecMul_one]
      have hA : A0 c (Sum.inr (false, i)) = if i = 23 then c else 0 := by
        rw [← evalVec_initVecSparse (fun _ => c) c rfl]
        fin_cases i <;> simp [toIdx, initVecSparse, evalVec, evalPoly, evalMon]
      rw [hA]
      split_ifs with hi
      · subst hi
        have hexp : (∑ j : I, (β0 23 j).toNat * D ((n + h - 3) / 2) 1 j) = 1 := by
          rw [Fin.sum_univ_four]; simp [D, β0, ofR4, posRootsR4]
        rw [hexp, pow_one]; exact hc1
      · exact dvd_zero _
    · intro _
      rw [prod_ofFn_zero, Matrix.vecMul_one, H0_char2]
      have hA1 : A0 c (ofIdx 1) = 0 := by
        rw [← evalVec_initVecSparse (fun _ => c) c rfl, toIdx_ofIdx]; simp [initVecSparse, evalVec]
      have hA3 : A0 c (ofIdx 3) = 0 := by
        rw [← evalVec_initVecSparse (fun _ => c) c rfl, toIdx_ofIdx]; simp [initVecSparse, evalVec]
      change (PowerSeries.X : PowerSeries k) ^ _ ∣ A0 c (ofIdx 1) + A0 c (ofIdx 3) - P
      rw [hA1, hA3, zero_add, zero_sub, dvd_neg]
      have hodd : (n + h) % 2 = 1 := by
        by_contra he; apply h4; exact ⟨(n + h) / 2, by omega⟩
      have hL : hgt (D ((n + h - 3) / 2) 1) - n = h := by simp [hgt, D]; omega
      rw [hL]; exact hP1

-- ============================================================
-- 5. Complete Main Theorem for Arbitrary Bijection β!
-- ============================================================
theorem main_theorem {k : Type*} [Field k] [CharP k 2]
    (β : Fin 24 → V) (hinj : Function.Injective β)
    (hrange : Set.range β = {a | root a ∧ ∀ i, 0 ≤ a i})
    (n h : ℕ) (hn : 2 ≤ n) (hh : 1 ≤ h) (hhn : h < n)
    (c P : PowerSeries k)
    (hc1 : (PowerSeries.X : PowerSeries k) ∣ c) (hc2 : ¬ (PowerSeries.X : PowerSeries k) ^ 2 ∣ c)
    (hP1 : (PowerSeries.X : PowerSeries k) ^ h ∣ P) (hP2 : ¬ (PowerSeries.X : PowerSeries k) ^ (h + 1) ∣ P) :
    let val := fun z : Fin 24 → PowerSeries k =>
      Matrix.vecMul (AOf β c) (List.ofFn fun j => stepOf β j (z j)).prod
    let ok := fun u : I → ℕ =>
      let L := hgt u - n
      dom u (D n 0) ∧
      (u = ![0, 0, 0, 1] ∨ (u = D (u 0) (u 1) ∧ u 1 ≤ 1)) ∧
      ∃ z : Fin 24 → PowerSeries k, (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
        (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ j, (β i j).toNat * u j) ∣ val z (Sum.inr (false, i))) ∧
        (0 < L → L ≤ u 0 ∧ (PowerSeries.X : PowerSeries k) ^ L ∣ H0 (val z) - P)
    (∀ j : ℕ, ok (D j 0) → n + h < 2 * j → j ≤ 2 * h + 1) ∧
    (∀ j : ℕ, ok (D j 1) → n + h < 2 * j + 3 → j ≤ 2 * h) ∧
    ok (top n h) ∧
    (∀ u, ok u → dom u (top n h)) ∧
    (h = 1 → (6 ≤ n → ∀ u, ok u → hgt u ≤ n + 1) ∧ (4 ≤ n → ¬ ok (D n 0))) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_β0 β hinj hrange
  have hH_reindex : ∀ (z : Fin 24 → PowerSeries k),
      H0 (Matrix.vecMul (AOf β c) (List.ofFn fun j => stepOf β j (z j)).prod) =
      H0 (Matrix.vecMul (A0 c) (List.ofFn fun j => step0 (σ.symm j) (z j)).prod) := fun z => by
    simp only [H0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := val_reindex β σ hσ c z (Sum.inl i)
    simpa [equivJ] using congrArg ((![(2 : ℕ), 3, 2, 1] i : PowerSeries k) * ·) this
  have hobs : ∀ (j b : ℕ), b ≤ 1 →
      (∃ z : Fin 24 → PowerSeries k, (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
        (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ m, (β i m).toNat * D j b m) ∣
          Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod (Sum.inr (false, i))) ∧
        (0 < hgt (D j b) - n → hgt (D j b) - n ≤ D j b 0 ∧
          (PowerSeries.X : PowerSeries k) ^ (hgt (D j b) - n) ∣
            H0 (Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod) - P)) →
      h < hgt (D j b) - n →
      (b = 0 → j ≤ 2 * h + 1) ∧ (b = 1 → j ≤ 2 * h) := by
    intro j b hb ⟨z, hz, hdiv, hH⟩ hL
    obtain ⟨z0, hz0, hprod⟩ := reordering_to_canonical σ.symm z hz
    apply obstruction_D_jb n h c P hc1 hc2 hP1 hP2 j b hb hL z0 hz0
    · intro i
      have h1 := hdiv (σ i)
      rw [hσ i] at h1
      have h2 := val_reindex β σ hσ c z (Sum.inr (false, i))
      simp only [equivJ, Equiv.sumCongr_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Sum.map_inr, Prod.map_apply] at h2
      rwa [h2, hprod] at h1
    · have h1 := (hH (by omega)).2
      rwa [hH_reindex z, hprod] at h1
  have hb0 : ∀ j : ℕ,
      (dom (D j 0) (D n 0) ∧
        (D j 0 = ![0, 0, 0, 1] ∨ (D j 0 = D (D j 0 0) (D j 0 1) ∧ D j 0 1 ≤ 1)) ∧
        ∃ z : Fin 24 → PowerSeries k, (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
          (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ m, (β i m).toNat * D j 0 m) ∣
            Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod (Sum.inr (false, i))) ∧
          (0 < hgt (D j 0) - n → hgt (D j 0) - n ≤ D j 0 0 ∧
            (PowerSeries.X : PowerSeries k) ^ (hgt (D j 0) - n) ∣
              H0 (Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod) - P)) →
      n + h < 2 * j → j ≤ 2 * h + 1 := fun j hok hlt =>
    (hobs j 0 (by omega) hok.2.2 (by simp [hgt, D]; omega)).1 rfl
  have hb1 : ∀ j : ℕ,
      (dom (D j 1) (D n 0) ∧
        (D j 1 = ![0, 0, 0, 1] ∨ (D j 1 = D (D j 1 0) (D j 1 1) ∧ D j 1 1 ≤ 1)) ∧
        ∃ z : Fin 24 → PowerSeries k, (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
          (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ m, (β i m).toNat * D j 1 m) ∣
            Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod (Sum.inr (false, i))) ∧
          (0 < hgt (D j 1) - n → hgt (D j 1) - n ≤ D j 1 0 ∧
            (PowerSeries.X : PowerSeries k) ^ (hgt (D j 1) - n) ∣
              H0 (Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod) - P)) →
      n + h < 2 * j + 3 → j ≤ 2 * h := fun j hok hlt =>
    (hobs j 1 (by omega) hok.2.2 (by simp [hgt, D]; omega)).2 rfl
  have hdom_all : ∀ u : I → ℕ,
      (dom u (D n 0) ∧
        (u = ![0, 0, 0, 1] ∨ (u = D (u 0) (u 1) ∧ u 1 ≤ 1)) ∧
        ∃ z : Fin 24 → PowerSeries k, (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
          (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ m, (β i m).toNat * u m) ∣
            Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod (Sum.inr (false, i))) ∧
          (0 < hgt u - n → hgt u - n ≤ u 0 ∧
            (PowerSeries.X : PowerSeries k) ^ (hgt u - n) ∣
              H0 (Matrix.vecMul (AOf β c) (List.ofFn fun m => stepOf β m (z m)).prod) - P)) →
      dom u (top n h) := by
    intro u hok
    apply dom_u_top_of_bounds n h hn hh hhn u hok.1 hok.2.1
    · intro hL; rcases hok.2.2 with ⟨_, _, _, hH⟩; exact (hH hL).1
    · intro j hu hlt; subst hu; exact hb0 j hok hlt
    · intro j hu hlt; subst hu; exact hb1 j hok hlt
  refine ⟨hb0, hb1, ?_, hdom_all, ?_⟩
  · refine ⟨dom_top_Dn0 n h hn hh hhn, top_shape n h, ?_⟩
    obtain ⟨z0, hz0, hdiv0, hH0⟩ := attainment_canonical n h hn hh hhn c P hc1 hP1
    obtain ⟨z, hz, hprod⟩ := reordering_from_canonical σ.symm z0 hz0
    refine ⟨z, hz, ?_, fun hL => ⟨top_L_le_u0 n h hn hh hhn hL, ?_⟩⟩
    · intro i
      dsimp only
      have hi := hdiv0 (σ.symm i)
      have hβi : β0 (σ.symm i) = β i := by rw [← hσ (σ.symm i), σ.apply_symm_apply]
      rw [hβi] at hi
      have h2 := val_reindex β σ hσ c z (Sum.inr (false, σ.symm i))
      simp only [equivJ, Equiv.sumCongr_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Sum.map_inr, Prod.map_apply, Equiv.apply_symm_apply] at h2
      rwa [h2, hprod]
    · dsimp only
      rw [hH_reindex z, hprod]; exact hH0 hL
  · intro hh1
    subst hh1
    refine ⟨fun hn6 u hok => (h_eq_1_corollaries n hn u (hdom_all u hok)).1 hn6,
            fun hn4 hok => (h_eq_1_corollaries n hn (D n 0) (hdom_all (D n 0) hok)).2 hn4 rfl⟩

end Conjectures.LanglandsBridges.LongShortRootStationaryMaximum
