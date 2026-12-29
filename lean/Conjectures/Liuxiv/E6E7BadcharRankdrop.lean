import Mathlib

namespace Conjectures.Liuxiv.E6E7BadcharRankdropProof

private def eEdge (n : ℕ) (i j : Fin n) : Bool :=
  decide ((i.val = 0 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 4)) ∨
    (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val))

private def eCartan (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => if i = j then 2 else if eEdge n i j || eEdge n j i then -1 else 0

private def eDiag (n : ℕ) (x y : Fin n → ℕ) : ℕ :=
  ∑ i, x i * y i

private def eCross (n : ℕ) (x y : Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if eEdge n i j then x i * y j else 0

private def eStep (n : ℕ) (S : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) :=
  (S.biUnion fun x => Finset.univ.image fun i : Fin n => x + Pi.single i 1).filter fun x =>
    eDiag n x x = 1 + eCross n x x

private def eCode (n : ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ i, x i * 10 ^ (n - 1 - i.val)

private def eMat (n : ℕ) (rows cols : Finset (Fin n → ℕ)) : Matrix (↥rows) (↥cols) ℤ :=
  Matrix.of fun y x =>
    if ∀ i, y.val i ≤ x.val i then (-1) ^ (eDiag n x.val y.val + eCross n x.val y.val) else 0

-- Pure Nat/List computational counterparts for fast kernel verification
private def toRoot (n : ℕ) (l : List ℕ) : Fin n → ℕ :=
  fun i => l.getD i.val 0

private def incVec (l : List ℕ) (i : ℕ) : List ℕ :=
  l.set i (l.getD i 0 + 1)

private def edgeNat (i j : ℕ) : Bool :=
  decide ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (i = 2 ∧ j = 3) ∨ (4 ≤ i ∧ i + 1 = j))

private def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range n).map f).sum

private def sumRangeInt (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range n).map f).sum

private def diagL (n : ℕ) (x y : List ℕ) : ℕ :=
  sumRange n fun i => x.getD i 0 * y.getD i 0

private def crossEdges (n : ℕ) : List (ℕ × ℕ) :=
  if n = 6 then [(0, 1), (0, 2), (0, 4), (2, 3), (4, 5)]
  else if n = 7 then [(0, 1), (0, 2), (0, 4), (2, 3), (4, 5), (5, 6)]
  else [(0, 1), (0, 2), (0, 4), (2, 3), (4, 5), (5, 6), (6, 7)]

private def crossL (n : ℕ) (x y : List ℕ) : ℕ :=
  ((crossEdges n).map fun e => x.getD e.1 0 * y.getD e.2 0).sum

private def isRootL (n : ℕ) (x : List ℕ) : Bool :=
  decide (diagL n x x = 1 + crossL n x x)

private def codeL (n : ℕ) (x : List ℕ) : ℕ :=
  sumRange n fun i => x.getD i 0 * 10 ^ (n - 1 - i)

private def leqL (n : ℕ) (y x : List ℕ) : Bool :=
  (List.range n).all fun i => decide (y.getD i 0 ≤ x.getD i 0)

private def entryL (n : ℕ) (y x : List ℕ) : ℤ :=
  if leqL n y x then (-1) ^ (diagL n x y + crossL n x y) else 0

private def cartanEntryInt (i j : ℕ) : ℤ :=
  if i = j then 2 else if edgeNat i j || edgeNat j i then -1 else 0

private def checkCartanInv (n p : ℕ) (Cinv : List (List ℕ)) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      let s : ℤ := sumRangeInt n fun t => cartanEntryInt i t * ((Cinv.getD t []).getD j 0 : ℤ)
      decide ((s - (if i = j then 1 else 0)) % (p : ℤ) = 0)

private def checkStep (n : ℕ) (L1 L2 : List (List ℕ)) : Bool :=
  L1.all (fun x => decide (x.length = n)) &&
  L2.all (fun y => decide (y.length = n)) &&
  L1.all (fun x => (List.range n).all fun i =>
    let y := incVec x i
    (!isRootL n y) || L2.contains y) &&
  L2.all (fun y => isRootL n y &&
    L1.any (fun x => (List.range n).any fun i => decide (incVec x i = y)))

private def checkLeftInvInt (n r k : ℕ) (d : ℤ) (R C : List (List ℕ)) (L : List (List ℤ)) : Bool :=
  (List.range k).all fun i =>
    (List.range k).all fun j =>
      let s : ℤ := sumRangeInt r fun t =>
        ((L.getD i []).getD t 0) * entryL n (R.getD t []) (C.getD j [])
      decide (s = if i = j then d else 0)

private def vEntryInt (n : ℕ) (pos neg : List ℕ) (x : List ℕ) : ℤ :=
  if pos.contains (codeL n x) then 1 else if neg.contains (codeL n x) then -1 else 0

private def checkBvZero (n r k p : ℕ) (pos neg : List ℕ) (R C : List (List ℕ)) : Bool :=
  (List.range r).all fun t =>
    let s : ℤ := sumRangeInt k fun j =>
      entryL n (R.getD t []) (C.getD j []) * vEntryInt n pos neg (C.getD j [])
    decide (s % (p : ℤ) = 0)

private def checkPB (n r k p i0 : ℕ) (pos neg : List ℕ) (R C : List (List ℕ)) (P : List (List ℕ)) : Bool :=
  (List.range k).all fun i =>
    (List.range k).all fun j =>
      let lhs : ℤ := sumRangeInt r fun t =>
        (((P.getD i []).getD t 0 : ℤ)) * entryL n (R.getD t []) (C.getD j [])
      let rhs : ℤ := (if i = j then 1 else 0) - (if j = i0 then vEntryInt n pos neg (C.getD i []) else 0)
      decide ((lhs - rhs) % (p : ℤ) = 0)

-- Bridge lemmas between Fin sums and List.range sums
private lemma sum_fin_eq_sumRange {n : ℕ} (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.val) = sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, sumRange, List.range_succ,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]

private lemma sum_fin_eq_sumRangeInt {n : ℕ} (f : ℕ → ℤ) :
    (∑ i : Fin n, f i.val) = sumRangeInt n f := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, sumRangeInt, List.range_succ,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma toRoot_incVec {n : ℕ} {l : List ℕ} (hl : l.length = n) (i : Fin n) :
    toRoot n (incVec l i.val) = toRoot n l + Pi.single i 1 := by
  funext j
  simp only [toRoot, incVec, Pi.add_apply]
  have hi : i.val < l.length := hl.symm ▸ i.isLt
  have hj : j.val < l.length := hl.symm ▸ j.isLt
  by_cases hji : j = i
  · subst hji
    have hset_lt : j.val < (l.set j.val (l.getD j.val 0 + 1)).length := by simpa using hj
    rw [getD_eq_getElem_of_lt _ _ hset_lt, List.getElem_set_self, Pi.single_eq_same]
  · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    have hset_lt : j.val < (l.set i.val (l.getD i.val 0 + 1)).length := by simpa using hj
    rw [getD_eq_getElem_of_lt _ _ hset_lt, List.getElem_set_ne hne,
      getD_eq_getElem_of_lt _ _ hj, Pi.single_eq_of_ne hji, add_zero]

private lemma toRoot_injective {n : ℕ} {l₁ l₂ : List ℕ}
    (h1 : l₁.length = n) (h2 : l₂.length = n) (heq : toRoot n l₁ = toRoot n l₂) : l₁ = l₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun i hi1 hi2 => ?_
  have hi : i < n := h1 ▸ hi1
  have h := congr_fun heq ⟨i, hi⟩
  simp only [toRoot, getD_eq_getElem_of_lt _ _ hi1, getD_eq_getElem_of_lt _ _ hi2] at h
  exact h

private lemma diag_toRoot (n : ℕ) (x y : List ℕ) :
    eDiag n (toRoot n x) (toRoot n y) = diagL n x y := by
  simp only [eDiag, toRoot, diagL]
  exact sum_fin_eq_sumRange fun i => x.getD i 0 * y.getD i 0

private lemma code_toRoot (n : ℕ) (x : List ℕ) :
    eCode n (toRoot n x) = codeL n x := by
  simp only [eCode, toRoot, codeL]
  exact sum_fin_eq_sumRange fun i => x.getD i 0 * 10 ^ (n - 1 - i)

private lemma cross_toRoot_6 (x y : List ℕ) :
    eCross 6 (toRoot 6 x) (toRoot 6 y) = crossL 6 x y := by
  simp [eCross, eEdge, crossL, crossEdges, toRoot, Fin.sum_univ_six]
  abel

private lemma cross_toRoot_7 (x y : List ℕ) :
    eCross 7 (toRoot 7 x) (toRoot 7 y) = crossL 7 x y := by
  simp [eCross, eEdge, crossL, crossEdges, toRoot, Fin.sum_univ_seven]
  abel

private lemma cross_toRoot_8 (x y : List ℕ) :
    eCross 8 (toRoot 8 x) (toRoot 8 y) = crossL 8 x y := by
  simp [eCross, eEdge, crossL, crossEdges, toRoot, Fin.sum_univ_eight]
  abel

private lemma cross_toRoot {n : ℕ} (hn : n = 6 ∨ n = 7 ∨ n = 8) (x y : List ℕ) :
    eCross n (toRoot n x) (toRoot n y) = crossL n x y := by
  rcases hn with rfl | rfl | rfl
  · exact cross_toRoot_6 x y
  · exact cross_toRoot_7 x y
  · exact cross_toRoot_8 x y

private lemma leq_toRoot (n : ℕ) (y x : List ℕ) :
    (∀ i : Fin n, toRoot n y i ≤ toRoot n x i) ↔ leqL n y x = true := by
  simp only [toRoot, leqL, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i hi; exact h ⟨i, hi⟩
  · intro h i; exact h i.val i.isLt

private lemma entry_toRoot {n : ℕ} (hn : n = 6 ∨ n = 7 ∨ n = 8) (y x : List ℕ) :
    (if ∀ i : Fin n, toRoot n y i ≤ toRoot n x i
      then (-1 : ℤ) ^ (eDiag n (toRoot n x) (toRoot n y) + eCross n (toRoot n x) (toRoot n y))
      else 0) = entryL n y x := by
  rw [diag_toRoot, cross_toRoot hn]
  simp only [entryL]
  by_cases h : ∀ i : Fin n, toRoot n y i ≤ toRoot n x i
  · have hb : leqL n y x = true := (leq_toRoot n y x).mp h
    simp [h, hb]
  · have hb : leqL n y x = false := by
      cases hq : leqL n y x
      · rfl
      · exfalso; exact h ((leq_toRoot n y x).mpr hq)
    simp [h, hb]

private lemma step_of_checkStep {n : ℕ} (hn : n = 6 ∨ n = 7 ∨ n = 8)
    (L1 L2 : List (List ℕ)) (hcheck : checkStep n L1 L2 = true) :
    eStep n (L1.map (toRoot n)).toFinset = (L2.map (toRoot n)).toFinset := by
  simp only [checkStep, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true] at hcheck
  obtain ⟨⟨⟨hlen1, hlen2⟩, hfwd⟩, hbwd⟩ := hcheck
  ext z
  simp only [eStep, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, ⟨x, hx1, rfl⟩, i, rfl⟩, hroot⟩
    have hxlen : x.length = n := hlen1 x hx1
    rw [← toRoot_incVec hxlen i] at hroot ⊢
    rw [diag_toRoot, cross_toRoot hn] at hroot
    have hdisj := hfwd x hx1 i.val i.isLt
    rcases hdisj with hnot | hmem
    · exfalso
      simp [isRootL, hroot] at hnot
    · exact ⟨incVec x i.val, hmem, rfl⟩
  · rintro ⟨y, hy2, rfl⟩
    obtain ⟨hrootb, x, hx1, i, hi_lt, hinc⟩ := hbwd y hy2
    have hxlen : x.length = n := hlen1 x hx1
    have hroot : eDiag n (toRoot n y) (toRoot n y) = 1 + eCross n (toRoot n y) (toRoot n y) := by
      rw [diag_toRoot, cross_toRoot hn]
      simpa [isRootL] using hrootb
    refine ⟨⟨toRoot n x, ⟨x, hx1, rfl⟩, ⟨i, hi_lt⟩, ?_⟩, hroot⟩
    rw [← toRoot_incVec hxlen ⟨i, hi_lt⟩, hinc]

private lemma zero_singleton_eq (n : ℕ) :
    ({0} : Finset (Fin n → ℕ)) = ([List.replicate n 0].map (toRoot n)).toFinset := by
  ext z
  simp only [Finset.mem_singleton, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
  have hz : toRoot n (List.replicate n 0) = 0 := by
    funext i
    simp [toRoot, List.getD_eq_getElem?_getD, i.isLt]
  rw [hz]

-- Linear algebra certificate lemmas
private lemma det_ne_zero_of_checkCartanInv {n p : ℕ} [Fact p.Prime]
    (CinvL : List (List ℕ)) (hcheck : checkCartanInv n p CinvL = true) :
    (eCartan n p).det ≠ 0 := by
  let Cinv : Matrix (Fin n) (Fin n) (ZMod p) :=
    Matrix.of fun i j => ((CinvL.getD i.val []).getD j.val 0 : ZMod p)
  have hmul : eCartan n p * Cinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, eCartan, Cinv, Matrix.of_apply, Matrix.one_apply]
    simp only [checkCartanInv, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcheck
    have hmod := hcheck i.val i.isLt j.val j.isLt
    have hcast0 : Int.cast (R := ZMod p) ((sumRangeInt n fun t =>
        cartanEntryInt i.val t * ((CinvL.getD t []).getD j.val 0 : ℤ)) -
        (if i.val = j.val then (1 : ℤ) else 0)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_of_emod_eq_zero hmod
    have hcast : ((sumRangeInt n fun t =>
        cartanEntryInt i.val t * ((CinvL.getD t []).getD j.val 0 : ℤ)) : ZMod p) =
        ((if i.val = j.val then (1 : ℤ) else 0) : ZMod p) := by
      rw [Int.cast_sub, sub_eq_zero] at hcast0
      simpa [apply_ite] using hcast0
    have hsum_eq : (∑ t : Fin n,
        (if i = t then (2 : ZMod p) else if eEdge n i t || eEdge n t i then -1 else 0) *
          ((CinvL.getD t.val []).getD j.val 0 : ZMod p)) =
        ((sumRangeInt n fun t =>
          cartanEntryInt i.val t * ((CinvL.getD t []).getD j.val 0 : ℤ)) : ZMod p) := by
      rw [← sum_fin_eq_sumRangeInt, Int.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Int.cast_mul, Int.cast_natCast]
      congr 1
      simp only [cartanEntryInt, eEdge, edgeNat]
      by_cases hit : i = t
      · subst hit; simp
      · have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
        simp [hit, hne]
    rw [hsum_eq, hcast]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  intro h0
  have h1 : (eCartan n p * Cinv).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private noncomputable def finEquivOfList {n m : ℕ} (L : List (List ℕ))
    (hlen : L.length = m)
    (helen : ∀ x ∈ L, x.length = n)
    (hnodup : L.Nodup) :
    Fin m ≃ ↥((L.map (toRoot n)).toFinset) := by
  refine Equiv.ofBijective (fun i : Fin m =>
    ⟨toRoot n (L.getD i.val []), by
      rw [List.mem_toFinset, List.mem_map]
      have hi : i.val < L.length := hlen.symm ▸ i.isLt
      refine ⟨L[i.val], List.getElem_mem hi, ?_⟩
      rw [getD_eq_getElem_of_lt _ _ hi]⟩) ?_
  constructor
  · intro i j hij
    have hi : i.val < L.length := hlen.symm ▸ i.isLt
    have hj : j.val < L.length := hlen.symm ▸ j.isLt
    have hval : toRoot n L[i.val] = toRoot n L[j.val] := by
      have h1 := congr_arg Subtype.val hij
      dsimp only at h1
      rwa [getD_eq_getElem_of_lt _ _ hi, getD_eq_getElem_of_lt _ _ hj] at h1
    have hEq := toRoot_injective (helen _ (List.getElem_mem hi)) (helen _ (List.getElem_mem hj)) hval
    have hidx : i.val = j.val := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    exact Fin.ext hidx
  · rintro ⟨z, hz⟩
    rw [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
    apply Subtype.ext
    dsimp only
    rw [getD_eq_getElem_of_lt _ _ hi]

private lemma finEquivOfList_val {n m : ℕ} (L : List (List ℕ))
    (hlen : L.length = m) (helen : ∀ x ∈ L, x.length = n) (hnodup : L.Nodup) (i : Fin m) :
    (finEquivOfList L hlen helen hnodup i).val = toRoot n (L.getD i.val []) :=
  rfl

private lemma vEntry_eq {n p : ℕ} (pos neg : List ℕ) (x : List ℕ) :
    (if eCode n (toRoot n x) ∈ pos then (1 : ZMod p)
     else if eCode n (toRoot n x) ∈ neg then -1 else 0) =
    (vEntryInt n pos neg x : ZMod p) := by
  rw [code_toRoot]
  simp only [vEntryInt, List.contains_eq_mem, decide_eq_true_eq]
  split_ifs <;> simp

private lemma solve_case {n k p : ℕ} (r : ℕ) [Fact p.Prime]
    (hn : n = 6 ∨ n = 7 ∨ n = 8)
    (rows cols : Finset (Fin n → ℕ))
    (R C : List (List ℕ))
    (hrows : rows = (R.map (toRoot n)).toFinset)
    (hcols : cols = (C.map (toRoot n)).toFinset)
    (hRlen : R.length = r) (hClen : C.length = k)
    (hRelen : ∀ x ∈ R, x.length = n) (hCelen : ∀ x ∈ C, x.length = n)
    (hRnodup : R.Nodup) (hCnodup : C.Nodup)
    (CinvL : List (List ℕ)) (hCinv : checkCartanInv n p CinvL = true)
    (d : ℤ) (hd : d ≠ 0) (L : List (List ℤ))
    (hLM : checkLeftInvInt n r k d R C L = true)
    (pos neg : List ℕ)
    (hBv : checkBvZero n r k p pos neg R C = true)
    (i0 : Fin k) (hv_i0 : vEntryInt n pos neg (C.getD i0.val []) = 1)
    (P : List (List ℕ)) (hPB : checkPB n r k p i0.val pos neg R C P = true) :
    let M := eMat n rows cols
    let v : ↥cols → ZMod p := fun x =>
      if eCode n x.val ∈ pos then (1 : ZMod p) else if eCode n x.val ∈ neg then -1 else 0
    let B := M.map (Int.castRingHom (ZMod p))
    (eCartan n p).det ≠ 0 ∧ cols.card = k ∧ (M.map (Int.castRingHom ℚ)).rank = k ∧
      B.rank = k - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
      ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod p, z = a • v := by
  subst hrows
  subst hcols
  let rows := (R.map (toRoot n)).toFinset
  let cols := (C.map (toRoot n)).toFinset
  intro M v B
  let eR : Fin r ≃ ↥rows := finEquivOfList R hRlen hRelen hRnodup
  let eC : Fin k ≃ ↥cols := finEquivOfList C hClen hCelen hCnodup
  have hM_entry : ∀ (t : Fin r) (j : Fin k), M (eR t) (eC j) = entryL n (R.getD t.val []) (C.getD j.val []) := by
    intro t j
    simp only [M, eMat, Matrix.of_apply]
    exact entry_toRoot hn _ _
  have hv_entry : ∀ j : Fin k, v (eC j) = (vEntryInt n pos neg (C.getD j.val []) : ZMod p) := by
    intro j
    simp only [v]
    exact vEntry_eq pos neg _
  have hB_entry : ∀ (t : Fin r) (j : Fin k), B (eR t) (eC j) = (entryL n (R.getD t.val []) (C.getD j.val []) : ZMod p) := by
    intro t j
    simp only [B, Matrix.map_apply, Int.coe_castRingHom, hM_entry]
  -- 1. Cartan det ≠ 0
  have hdet : (eCartan n p).det ≠ 0 := det_ne_zero_of_checkCartanInv CinvL hCinv
  -- 2. cols.card = k
  have hcard : cols.card = k := by
    have h1 : Fintype.card (↥cols) = k := by
      rw [← Fintype.card_fin k]
      exact Fintype.card_congr eC.symm
    simpa [Fintype.card_coe] using h1
  -- 3. rank over ℚ = k
  have hrankQ : (M.map (Int.castRingHom ℚ)).rank = k := by
    have hinj : Function.Injective (M.map (Int.castRingHom ℚ)).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hz' : (M.map (Int.castRingHom ℚ)).mulVec z = 0 := hz
      have hzi : ∀ i : Fin k, z (eC i) = 0 := by
        intro i
        have hsum0 : ∑ t : Fin r, (((L.getD i.val []).getD t.val 0 : ℤ) : ℚ) *
            ((M.map (Int.castRingHom ℚ)).mulVec z (eR t)) = 0 := by
          rw [hz']
          simp
        have hexp : (∑ t : Fin r, (((L.getD i.val []).getD t.val 0 : ℤ) : ℚ) *
            ((M.map (Int.castRingHom ℚ)).mulVec z (eR t))) = (d : ℚ) * z (eC i) := by
          have h1 : ∀ t : Fin r, (M.map (Int.castRingHom ℚ)).mulVec z (eR t) =
              ∑ j : Fin k, ((entryL n (R.getD t.val []) (C.getD j.val []) : ℤ) : ℚ) * z (eC j) := by
            intro t
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
            rw [← Equiv.sum_comp eC]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hM_entry]
          simp_rw [h1, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin k,
              (∑ t : Fin r, (((L.getD i.val []).getD t.val 0 : ℤ) : ℚ) *
                (((entryL n (R.getD t.val []) (C.getD j.val []) : ℤ) : ℚ) * z (eC j))) =
              (if i = j then (d : ℚ) else 0) * z (eC j) := by
            intro j
            simp_rw [← mul_assoc, ← Finset.sum_mul]
            congr 1
            simp only [checkLeftInvInt, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hLM
            have hLM_ij := hLM i.val i.isLt j.val j.isLt
            have hcast : ((sumRangeInt r fun t =>
                ((L.getD i.val []).getD t 0) * entryL n (R.getD t []) (C.getD j.val [])) : ℚ) =
                ((if i.val = j.val then d else 0 : ℤ) : ℚ) := by
              exact_mod_cast hLM_ij
            rw [← sum_fin_eq_sumRangeInt, Int.cast_sum] at hcast
            have hlhs : (∑ t : Fin r, (((L.getD i.val []).getD t.val 0 : ℤ) : ℚ) *
                ((entryL n (R.getD t.val []) (C.getD j.val []) : ℤ) : ℚ)) =
                ∑ t : Fin r, (((L.getD i.val []).getD t.val 0 *
                  entryL n (R.getD t.val []) (C.getD j.val []) : ℤ) : ℚ) := by
              refine Finset.sum_congr rfl fun t _ => ?_; push_cast; rfl
            rw [hlhs, hcast]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              simp [hij, hne]
          simp_rw [hinner]
          simp
        rw [hexp] at hsum0
        have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
        exact (mul_eq_zero.mp hsum0).resolve_left hdq
      funext x
      obtain ⟨i, rfl⟩ := eC.surjective x
      exact hzi i
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
    simpa [Fintype.card_coe] using hcard
  -- 4. v ≠ 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : v (eC i0) = 0 := congr_fun h0 (eC i0)
    rw [hv_entry, hv_i0, Int.cast_one] at h1
    exact one_ne_zero h1
  -- 5. B.mulVec v = 0
  have hBv0 : B.mulVec v = 0 := by
    funext y
    obtain ⟨t, rfl⟩ := eR.surjective y
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp eC]
    have h1 : (∑ j : Fin k, B (eR t) (eC j) * v (eC j)) =
        ((sumRangeInt k fun j =>
          entryL n (R.getD t.val []) (C.getD j []) * vEntryInt n pos neg (C.getD j [])) : ZMod p) := by
      rw [← sum_fin_eq_sumRangeInt, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB_entry, hv_entry, Int.cast_mul]
    rw [h1]
    simp only [checkBvZero, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hBv
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (hBv t.val t.isLt)
  -- 6. Kernel characterization
  have hker : ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod p, z = a • v := by
    intro z
    constructor
    · intro hz
      refine ⟨z (eC i0), ?_⟩
      funext x
      obtain ⟨i, rfl⟩ := eC.surjective x
      have hsum0 : ∑ t : Fin r, (((P.getD i.val []).getD t.val 0 : ℕ) : ZMod p) *
          (B.mulVec z (eR t)) = 0 := by
        simp [hz]
      have hexp : (∑ t : Fin r, (((P.getD i.val []).getD t.val 0 : ℕ) : ZMod p) *
          (B.mulVec z (eR t))) = z (eC i) - v (eC i) * z (eC i0) := by
        have h1 : ∀ t : Fin r, B.mulVec z (eR t) =
            ∑ j : Fin k, B (eR t) (eC j) * z (eC j) := by
          intro t
          simp only [Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp eC]
        simp_rw [h1, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin k,
            (∑ t : Fin r, (((P.getD i.val []).getD t.val 0 : ℕ) : ZMod p) *
              (B (eR t) (eC j) * z (eC j))) =
            ((if i = j then (1 : ZMod p) else 0) -
              (if j = i0 then v (eC i) else 0)) * z (eC j) := by
          intro j
          simp_rw [← mul_assoc, ← Finset.sum_mul]
          congr 1
          simp only [checkPB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hPB
          have hmod := hPB i.val i.isLt j.val j.isLt
          have hcast0 : Int.cast (R := ZMod p) ((sumRangeInt r fun t =>
              (((P.getD i.val []).getD t 0 : ℤ)) * entryL n (R.getD t []) (C.getD j.val [])) -
              ((if i.val = j.val then (1 : ℤ) else 0) -
                (if j.val = i0.val then vEntryInt n pos neg (C.getD i.val []) else 0))) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact Int.dvd_of_emod_eq_zero hmod
          have hcast : ((sumRangeInt r fun t =>
              (((P.getD i.val []).getD t 0 : ℤ)) * entryL n (R.getD t []) (C.getD j.val [])) : ZMod p) =
              ((if i.val = j.val then (1 : ℤ) else 0) : ZMod p) -
                ((if j.val = i0.val then vEntryInt n pos neg (C.getD i.val []) else 0) : ZMod p) := by
            rw [Int.cast_sub, Int.cast_sub, sub_eq_zero] at hcast0
            by_cases hij : i.val = j.val <;> by_cases hji0 : j.val = i0.val
            · simpa [hij, hji0] using hcast0
            · simpa [hij, hji0] using hcast0
            · simpa [hij, hji0] using hcast0
            · simpa [hij, hji0] using hcast0
          rw [← sum_fin_eq_sumRangeInt, Int.cast_sum] at hcast
          have hlhs : (∑ t : Fin r, (((P.getD i.val []).getD t.val 0 : ℕ) : ZMod p) * B (eR t) (eC j)) =
              ∑ t : Fin r, ((((P.getD i.val []).getD t.val 0 : ℤ) *
                entryL n (R.getD t.val []) (C.getD j.val []) : ℤ) : ZMod p) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hB_entry, Int.cast_mul, Int.cast_natCast]
          rw [hlhs, hcast]
          congr 1
          · by_cases hij : i = j
            · subst hij; simp
            · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              simp [hij, hne]
          · by_cases hji0 : j = i0
            · subst hji0; simp [hv_entry]
            · have hne : j.val ≠ i0.val := fun h => hji0 (Fin.ext h)
              simp [hji0, hne]
        simp_rw [hinner, sub_mul, Finset.sum_sub_distrib]
        simp
      rw [hexp, sub_eq_zero] at hsum0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact hsum0
    · rintro ⟨a, rfl⟩
      rw [Matrix.mulVec_smul, hBv0, smul_zero]
  -- 7. B.rank = k - 1
  have hrankB : B.rank = k - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hdom : Module.finrank (ZMod p) (↥cols → ZMod p) = k := by
      rw [Module.finrank_pi]
      simpa [Fintype.card_coe] using hcard
    have hker_eq : LinearMap.ker B.mulVecLin = Submodule.span (ZMod p) {v} := by
      ext z
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker z, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker B.mulVecLin) = 1 := by
      rw [hker_eq, finrank_span_singleton hv_ne]
    rw [hdom, hker_dim] at hrn
    change Module.finrank (ZMod p) (LinearMap.range B.mulVecLin) = k - 1
    omega
  exact ⟨hdet, hcard, hrankQ, hrankB, hv_ne, hBv0, hker⟩

-- Case case1: (6, 3, 2, 5)
private def case1_L0 : List (List ℕ) := [[0, 0, 0, 0, 0, 0]]
private def case1_L1 : List (List ℕ) := [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
private def case1_L2 : List (List ℕ) := [[0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0], [1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0]]
private def case1_L3 : List (List ℕ) := [[1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0], [1, 0, 1, 1, 0, 0], [1, 1, 0, 0, 1, 0], [1, 1, 1, 0, 0, 0]]
private def case1_Cinv : List (List ℕ) := [[0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 1], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 1, 0]]
private def case1_L : List (List ℤ) := [[2, 0, 0, 0, 0], [(-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ), 1], [0, 2, 0, 0, 0], [(-1 : ℤ), 1, (-1 : ℤ), 1, (-1 : ℤ)], [1, (-1 : ℤ), 1, (-1 : ℤ), (-1 : ℤ)]]
private def case1_P : List (List ℕ) := [[1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0]]

private lemma case1_rows_eq : (eStep 6)^[2] ({0} : Finset (Fin 6 → ℕ)) = (case1_L2.map (toRoot 6)).toFinset := by
  have h0 : ({0} : Finset (Fin 6 → ℕ)) = (case1_L0.map (toRoot 6)).toFinset := zero_singleton_eq 6
  have hs1 : eStep 6 (case1_L0.map (toRoot 6)).toFinset = (case1_L1.map (toRoot 6)).toFinset :=
    step_of_checkStep (Or.inl rfl) case1_L0 case1_L1 (by decide)
  have hs2 : eStep 6 (case1_L1.map (toRoot 6)).toFinset = (case1_L2.map (toRoot 6)).toFinset :=
    step_of_checkStep (Or.inl rfl) case1_L1 case1_L2 (by decide)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, hs1, hs2]

private lemma case1_cols_eq : eStep 6 (case1_L2.map (toRoot 6)).toFinset = (case1_L3.map (toRoot 6)).toFinset :=
  step_of_checkStep (Or.inl rfl) case1_L2 case1_L3 (by decide)

private lemma case1_proof :
    let rows := (eStep 6)^[2] ({0} : Finset (Fin 6 → ℕ))
    let cols := eStep 6 rows
    let M := eMat 6 rows cols
    let pos : List ℕ := [101010, 110010, 111000]
    let neg : List ℕ := []
    let v : ↥cols → ZMod 2 := fun x =>
      if eCode 6 x.val ∈ pos then (1 : ZMod 2) else if eCode 6 x.val ∈ neg then -1 else 0
    let B := M.map (Int.castRingHom (ZMod 2))
    (eCartan 6 2).det ≠ 0 ∧ cols.card = 5 ∧ (M.map (Int.castRingHom ℚ)).rank = 5 ∧
      B.rank = 5 - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
      ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod 2, z = a • v := by
  dsimp only
  have hcols : eStep 6 ((eStep 6)^[2] ({0} : Finset (Fin 6 → ℕ))) = (case1_L3.map (toRoot 6)).toFinset := by
    rw [case1_rows_eq, case1_cols_eq]
  exact solve_case 5 (Or.inl rfl) _ _ case1_L2 case1_L3 case1_rows_eq hcols
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    case1_Cinv (by decide) 2 (by decide) case1_L (by decide)
    [101010, 110010, 111000] [] (by decide) ⟨1, by decide⟩ (by decide)
    case1_P (by decide)

-- Case case2: (7, 4, 3, 6)
private def case2_L0 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0]]
private def case2_L1 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
private def case2_L2 : List (List ℕ) := [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0]]
private def case2_L3 : List (List ℕ) := [[0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 0], [1, 0, 1, 0, 1, 0, 0], [1, 0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 0, 0]]
private def case2_L4 : List (List ℕ) := [[1, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 1, 1, 0], [1, 0, 1, 1, 1, 0, 0], [1, 1, 0, 0, 1, 1, 0], [1, 1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 0, 0, 0]]
private def case2_Cinv : List (List ℕ) := [[0, 0, 2, 1, 0, 0, 0], [0, 2, 1, 2, 0, 0, 0], [2, 1, 0, 0, 0, 1, 2], [1, 2, 0, 2, 0, 2, 1], [0, 0, 0, 0, 0, 2, 1], [0, 0, 1, 2, 2, 1, 2], [0, 0, 2, 1, 1, 2, 0]]
private def case2_L : List (List ℤ) := [[3, 0, 0, 0, 0, 0], [(-2 : ℤ), (-2 : ℤ), (-1 : ℤ), 1, 2, (-1 : ℤ)], [1, 1, (-1 : ℤ), (-2 : ℤ), (-1 : ℤ), 2], [(-1 : ℤ), (-1 : ℤ), 1, (-1 : ℤ), (-2 : ℤ), 1], [1, 1, (-1 : ℤ), 1, (-1 : ℤ), (-1 : ℤ)], [(-1 : ℤ), (-1 : ℤ), 1, (-1 : ℤ), 1, (-2 : ℤ)]]
private def case2_P : List (List ℕ) := [[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [2, 2, 2, 0, 1, 0], [2, 2, 0, 0, 0, 0], [1, 1, 0, 0, 2, 0], [1, 1, 1, 2, 2, 0]]

private lemma case2_rows_eq : (eStep 7)^[3] ({0} : Finset (Fin 7 → ℕ)) = (case2_L3.map (toRoot 7)).toFinset := by
  have h0 : ({0} : Finset (Fin 7 → ℕ)) = (case2_L0.map (toRoot 7)).toFinset := zero_singleton_eq 7
  have hs1 : eStep 7 (case2_L0.map (toRoot 7)).toFinset = (case2_L1.map (toRoot 7)).toFinset :=
    step_of_checkStep (Or.inr (Or.inl rfl)) case2_L0 case2_L1 (by decide)
  have hs2 : eStep 7 (case2_L1.map (toRoot 7)).toFinset = (case2_L2.map (toRoot 7)).toFinset :=
    step_of_checkStep (Or.inr (Or.inl rfl)) case2_L1 case2_L2 (by decide)
  have hs3 : eStep 7 (case2_L2.map (toRoot 7)).toFinset = (case2_L3.map (toRoot 7)).toFinset :=
    step_of_checkStep (Or.inr (Or.inl rfl)) case2_L2 case2_L3 (by decide)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, hs1, hs2, hs3]

private lemma case2_cols_eq : eStep 7 (case2_L3.map (toRoot 7)).toFinset = (case2_L4.map (toRoot 7)).toFinset :=
  step_of_checkStep (Or.inr (Or.inl rfl)) case2_L3 case2_L4 (by decide)

private lemma case2_proof :
    let rows := (eStep 7)^[3] ({0} : Finset (Fin 7 → ℕ))
    let cols := eStep 7 rows
    let M := eMat 7 rows cols
    let pos : List ℕ := [1010110, 1011100, 1110100]
    let neg : List ℕ := [1100110, 1111000]
    let v : ↥cols → ZMod 3 := fun x =>
      if eCode 7 x.val ∈ pos then (1 : ZMod 3) else if eCode 7 x.val ∈ neg then -1 else 0
    let B := M.map (Int.castRingHom (ZMod 3))
    (eCartan 7 3).det ≠ 0 ∧ cols.card = 6 ∧ (M.map (Int.castRingHom ℚ)).rank = 6 ∧
      B.rank = 6 - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
      ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod 3, z = a • v := by
  dsimp only
  have hcols : eStep 7 ((eStep 7)^[3] ({0} : Finset (Fin 7 → ℕ))) = (case2_L4.map (toRoot 7)).toFinset := by
    rw [case2_rows_eq, case2_cols_eq]
  exact solve_case 6 (Or.inr (Or.inl rfl)) _ _ case2_L3 case2_L4 case2_rows_eq hcols
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    case2_Cinv (by decide) 3 (by decide) case2_L (by decide)
    [1010110, 1011100, 1110100] [1100110, 1111000] (by decide) ⟨1, by decide⟩ (by decide)
    case2_P (by decide)

-- Case case3: (8, 4, 3, 7)
private def case3_L0 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0]]
private def case3_L1 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
private def case3_L2 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]]
private def case3_L3 : List (List ℕ) := [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0], [1, 0, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]]
private def case3_L4 : List (List ℕ) := [[0, 0, 0, 0, 1, 1, 1, 1], [1, 0, 0, 0, 1, 1, 1, 0], [1, 0, 1, 0, 1, 1, 0, 0], [1, 0, 1, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0], [1, 1, 1, 0, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]]
private def case3_Cinv : List (List ℕ) := [[0, 0, 2, 1, 0, 0, 0, 0], [0, 2, 1, 2, 0, 0, 0, 0], [2, 1, 2, 1, 1, 0, 2, 1], [1, 2, 1, 1, 2, 0, 1, 2], [0, 0, 1, 2, 2, 0, 1, 2], [0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 2, 1, 1, 2, 0, 0], [0, 0, 1, 2, 2, 1, 0, 2]]
private def case3_L : List (List ℤ) := [[3, 0, 0, 0, 0, 0, 0], [3, 3, 0, 0, 0, 0, 0], [(-2 : ℤ), (-2 : ℤ), (-2 : ℤ), (-1 : ℤ), 1, 2, (-1 : ℤ)], [1, 1, 1, (-1 : ℤ), (-2 : ℤ), (-1 : ℤ), 2], [(-1 : ℤ), (-1 : ℤ), (-1 : ℤ), 1, (-1 : ℤ), (-2 : ℤ), 1], [1, 1, 1, (-1 : ℤ), 1, (-1 : ℤ), (-1 : ℤ)], [(-1 : ℤ), (-1 : ℤ), (-1 : ℤ), 1, (-1 : ℤ), 1, (-2 : ℤ)]]
private def case3_P : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 0, 1, 0], [2, 2, 2, 0, 0, 0, 0], [1, 1, 1, 0, 0, 2, 0], [1, 1, 1, 1, 2, 2, 0]]

private lemma case3_rows_eq : (eStep 8)^[3] ({0} : Finset (Fin 8 → ℕ)) = (case3_L3.map (toRoot 8)).toFinset := by
  have h0 : ({0} : Finset (Fin 8 → ℕ)) = (case3_L0.map (toRoot 8)).toFinset := zero_singleton_eq 8
  have hs1 : eStep 8 (case3_L0.map (toRoot 8)).toFinset = (case3_L1.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case3_L0 case3_L1 (by decide)
  have hs2 : eStep 8 (case3_L1.map (toRoot 8)).toFinset = (case3_L2.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case3_L1 case3_L2 (by decide)
  have hs3 : eStep 8 (case3_L2.map (toRoot 8)).toFinset = (case3_L3.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case3_L2 case3_L3 (by decide)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, hs1, hs2, hs3]

private lemma case3_cols_eq : eStep 8 (case3_L3.map (toRoot 8)).toFinset = (case3_L4.map (toRoot 8)).toFinset :=
  step_of_checkStep (Or.inr (Or.inr rfl)) case3_L3 case3_L4 (by decide)

private lemma case3_proof :
    let rows := (eStep 8)^[3] ({0} : Finset (Fin 8 → ℕ))
    let cols := eStep 8 rows
    let M := eMat 8 rows cols
    let pos : List ℕ := [10101100, 10111000, 11101000]
    let neg : List ℕ := [11001100, 11110000]
    let v : ↥cols → ZMod 3 := fun x =>
      if eCode 8 x.val ∈ pos then (1 : ZMod 3) else if eCode 8 x.val ∈ neg then -1 else 0
    let B := M.map (Int.castRingHom (ZMod 3))
    (eCartan 8 3).det ≠ 0 ∧ cols.card = 7 ∧ (M.map (Int.castRingHom ℚ)).rank = 7 ∧
      B.rank = 7 - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
      ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod 3, z = a • v := by
  dsimp only
  have hcols : eStep 8 ((eStep 8)^[3] ({0} : Finset (Fin 8 → ℕ))) = (case3_L4.map (toRoot 8)).toFinset := by
    rw [case3_rows_eq, case3_cols_eq]
  exact solve_case 7 (Or.inr (Or.inr rfl)) _ _ case3_L3 case3_L4 case3_rows_eq hcols
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    case3_Cinv (by decide) 3 (by decide) case3_L (by decide)
    [10101100, 10111000, 11101000] [11001100, 11110000] (by decide) ⟨2, by decide⟩ (by decide)
    case3_P (by decide)

-- Case case4: (8, 10, 3, 6)
private def case4_L0 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0]]
private def case4_L1 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
private def case4_L2 : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0]]
private def case4_L3 : List (List ℕ) := [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0], [1, 0, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0]]
private def case4_L4 : List (List ℕ) := [[0, 0, 0, 0, 1, 1, 1, 1], [1, 0, 0, 0, 1, 1, 1, 0], [1, 0, 1, 0, 1, 1, 0, 0], [1, 0, 1, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0], [1, 1, 1, 0, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]]
private def case4_L5 : List (List ℕ) := [[1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 1, 0, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 0, 0], [1, 1, 0, 0, 1, 1, 1, 0], [1, 1, 1, 0, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0], [2, 1, 1, 0, 1, 0, 0, 0]]
private def case4_L6 : List (List ℕ) := [[1, 0, 1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1, 1, 1, 0], [1, 1, 0, 0, 1, 1, 1, 1], [1, 1, 1, 0, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 1, 1, 0, 0], [2, 1, 1, 1, 1, 0, 0, 0]]
private def case4_L7 : List (List ℕ) := [[1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 0], [2, 1, 1, 0, 1, 1, 1, 0], [2, 1, 1, 0, 2, 1, 0, 0], [2, 1, 1, 1, 1, 1, 0, 0], [2, 1, 2, 1, 1, 0, 0, 0]]
private def case4_L8 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 0, 1, 1, 1, 1], [2, 1, 1, 0, 2, 1, 1, 0], [2, 1, 1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 2, 1, 0, 0], [2, 1, 2, 1, 1, 1, 0, 0]]
private def case4_L9 : List (List ℕ) := [[2, 1, 1, 0, 2, 1, 1, 1], [2, 1, 1, 0, 2, 2, 1, 0], [2, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 2, 1, 1, 0], [2, 1, 2, 1, 1, 1, 1, 0], [2, 1, 2, 1, 2, 1, 0, 0]]
private def case4_L10 : List (List ℕ) := [[2, 1, 1, 0, 2, 2, 1, 1], [2, 1, 1, 1, 2, 1, 1, 1], [2, 1, 1, 1, 2, 2, 1, 0], [2, 1, 2, 1, 1, 1, 1, 1], [2, 1, 2, 1, 2, 1, 1, 0], [3, 1, 2, 1, 2, 1, 0, 0]]
private def case4_Cinv : List (List ℕ) := [[0, 0, 2, 1, 0, 0, 0, 0], [0, 2, 1, 2, 0, 0, 0, 0], [2, 1, 2, 1, 1, 0, 2, 1], [1, 2, 1, 1, 2, 0, 1, 2], [0, 0, 1, 2, 2, 0, 1, 2], [0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 2, 1, 1, 2, 0, 0], [0, 0, 1, 2, 2, 1, 0, 2]]
private def case4_L : List (List ℤ) := [[(-2 : ℤ), (-1 : ℤ), 1, 1, (-1 : ℤ), 0], [(-1 : ℤ), 1, (-1 : ℤ), (-1 : ℤ), 1, 0], [2, (-2 : ℤ), (-1 : ℤ), (-1 : ℤ), 1, 0], [1, (-1 : ℤ), (-2 : ℤ), 1, (-1 : ℤ), 0], [(-1 : ℤ), 1, 2, (-1 : ℤ), (-2 : ℤ), 0], [(-1 : ℤ), 1, 2, (-1 : ℤ), (-2 : ℤ), 3]]
private def case4_P : List (List ℕ) := [[0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [1, 0, 2, 0, 0, 0], [1, 1, 0, 2, 0, 0], [1, 1, 0, 2, 0, 1]]

private lemma case4_rows_eq : (eStep 8)^[9] ({0} : Finset (Fin 8 → ℕ)) = (case4_L9.map (toRoot 8)).toFinset := by
  have h0 : ({0} : Finset (Fin 8 → ℕ)) = (case4_L0.map (toRoot 8)).toFinset := zero_singleton_eq 8
  have hs1 : eStep 8 (case4_L0.map (toRoot 8)).toFinset = (case4_L1.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L0 case4_L1 (by decide)
  have hs2 : eStep 8 (case4_L1.map (toRoot 8)).toFinset = (case4_L2.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L1 case4_L2 (by decide)
  have hs3 : eStep 8 (case4_L2.map (toRoot 8)).toFinset = (case4_L3.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L2 case4_L3 (by decide)
  have hs4 : eStep 8 (case4_L3.map (toRoot 8)).toFinset = (case4_L4.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L3 case4_L4 (by decide)
  have hs5 : eStep 8 (case4_L4.map (toRoot 8)).toFinset = (case4_L5.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L4 case4_L5 (by decide)
  have hs6 : eStep 8 (case4_L5.map (toRoot 8)).toFinset = (case4_L6.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L5 case4_L6 (by decide)
  have hs7 : eStep 8 (case4_L6.map (toRoot 8)).toFinset = (case4_L7.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L6 case4_L7 (by decide)
  have hs8 : eStep 8 (case4_L7.map (toRoot 8)).toFinset = (case4_L8.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L7 case4_L8 (by decide)
  have hs9 : eStep 8 (case4_L8.map (toRoot 8)).toFinset = (case4_L9.map (toRoot 8)).toFinset :=
    step_of_checkStep (Or.inr (Or.inr rfl)) case4_L8 case4_L9 (by decide)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]

private lemma case4_cols_eq : eStep 8 (case4_L9.map (toRoot 8)).toFinset = (case4_L10.map (toRoot 8)).toFinset :=
  step_of_checkStep (Or.inr (Or.inr rfl)) case4_L9 case4_L10 (by decide)

private lemma case4_proof :
    let rows := (eStep 8)^[9] ({0} : Finset (Fin 8 → ℕ))
    let cols := eStep 8 rows
    let M := eMat 8 rows cols
    let pos : List ℕ := [21102211, 21211111]
    let neg : List ℕ := [21112111, 21112210, 21212110, 31212100]
    let v : ↥cols → ZMod 3 := fun x =>
      if eCode 8 x.val ∈ pos then (1 : ZMod 3) else if eCode 8 x.val ∈ neg then -1 else 0
    let B := M.map (Int.castRingHom (ZMod 3))
    (eCartan 8 3).det ≠ 0 ∧ cols.card = 6 ∧ (M.map (Int.castRingHom ℚ)).rank = 6 ∧
      B.rank = 6 - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
      ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod 3, z = a • v := by
  dsimp only
  have hcols : eStep 8 ((eStep 8)^[9] ({0} : Finset (Fin 8 → ℕ))) = (case4_L10.map (toRoot 8)).toFinset := by
    rw [case4_rows_eq, case4_cols_eq]
  exact solve_case 6 (Or.inr (Or.inr rfl)) _ _ case4_L9 case4_L10 case4_rows_eq hcols
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    case4_Cinv (by decide) 3 (by decide) case4_L (by decide)
    [21102211, 21211111] [21112111, 21112210, 21212110, 31212100] (by decide) ⟨0, by decide⟩ (by decide)
    case4_P (by decide)

end Conjectures.Liuxiv.E6E7BadcharRankdropProof

theorem Conjectures.Liuxiv.E6E7BadcharRankdrop : (∀ (n h p k : ℕ) [Fact p.Prime],
  (n, h, p, k) ∈ ([(6, 3, 2, 5), (7, 4, 3, 6), (8, 4, 3, 7), (8, 10, 3, 6)] :
    List (ℕ × ℕ × ℕ × ℕ)) →
  let I := Fin n
  let edge := fun i j : I =>
    decide ((i.val = 0 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 4)) ∨
      (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val))
  let cartan : Matrix I I (ZMod p) := Matrix.of fun i j =>
    if i = j then 2 else if edge i j || edge j i then -1 else 0
  let root := I → ℕ
  let diag := fun x y : root => ∑ i, x i * y i
  let cross := fun x y : root => ∑ i, ∑ j, if edge i j then x i * y j else 0
  let step := fun S : Finset root => (S.biUnion fun x =>
    Finset.univ.image fun i : I => x + Pi.single i 1).filter fun x =>
      diag x x = 1 + cross x x
  let rows := (step^[h - 1]) {0}
  let cols := step rows
  let M : Matrix (↥rows) (↥cols) ℤ := Matrix.of fun y x =>
    if ∀ i, y.val i ≤ x.val i then (-1) ^ (diag x.val y.val + cross x.val y.val) else 0
  let code := fun x : root => ∑ i, x i * 10 ^ (n - 1 - i.val)
  let pos : List ℕ :=
    if n = 6 then [101010, 110010, 111000]
    else if n = 7 then [1010110, 1011100, 1110100]
    else if h = 4 then [10101100, 10111000, 11101000]
    else [21102211, 21211111]
  let neg : List ℕ :=
    if n = 6 then [] else if n = 7 then [1100110, 1111000]
    else if h = 4 then [11001100, 11110000]
    else [21112111, 21112210, 21212110, 31212100]
  let v := fun x : ↥cols =>
    if code x.val ∈ pos then (1 : ZMod p) else if code x.val ∈ neg then -1 else 0
  let B := M.map (Int.castRingHom (ZMod p))
  cartan.det ≠ 0 ∧ cols.card = k ∧ (M.map (Int.castRingHom ℚ)).rank = k ∧
    B.rank = k - 1 ∧ v ≠ 0 ∧ B.mulVec v = 0 ∧
    ∀ z, B.mulVec z = 0 ↔ ∃ a : ZMod p, z = a • v) := by
  intro n h p k _ hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Conjectures.Liuxiv.E6E7BadcharRankdropProof.case1_proof
  · exact Conjectures.Liuxiv.E6E7BadcharRankdropProof.case2_proof
  · exact Conjectures.Liuxiv.E6E7BadcharRankdropProof.case3_proof
  · exact Conjectures.Liuxiv.E6E7BadcharRankdropProof.case4_proof

