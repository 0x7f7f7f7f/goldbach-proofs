import Conjectures.Goldbach.BmorPsiPerQSmall.LowRYFastSound1

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

universe u

theorem budEntryEq_iff (a b : BudEntry) : budEntryEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [budEntryEq, Bool.and_eq_true, Nat.beq_eq, BudEntry.mk.injEq]
  tauto

theorem evalBudVal_eq {be : BudEntry} {tbl64 phi : ℕ} (h : be = mkBudEntry tbl64 phi) (j : ℕ) :
    evalBudVal be j = budR64For tbl64 phi j := by
  subst h; rfl

theorem evalBudBounds1_eq {be : BudEntry} {tbl64 phi : ℕ} (h : be = mkBudEntry tbl64 phi) (j num1 : ℕ) :
    evalBudBounds1 be j num1 =
      (let bud := budR64For tbl64 phi j
       let cLo := Nat.div num1 (Nat.mul phi mDen)
       let bSc := Nat.shiftLeft bud 28
       let loB := Nat.sub (Nat.add cLo 1) bSc
       let hiB := Nat.add cLo bSc
       (loB, hiB, Nat.blt hiB (Nat.shiftLeft 1 63))) := by
  subst h
  unfold evalBudBounds1 mkBudEntry evalBudVal budR64For
  simp only [forceNat_eq]

def phiCompactEq (a b : PhiCompactMask) : Bool :=
  Nat.beq a.phi b.phi && Nat.beq a.sh b.sh && Nat.beq a.cMask b.cMask

theorem phiCompactEq_iff (a b : PhiCompactMask) : phiCompactEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [phiCompactEq, Bool.and_eq_true, Nat.beq_eq, PhiCompactMask.mk.injEq]
  tauto

def removeOnePhi (x : PhiCompactMask) : List PhiCompactMask → Option (List PhiCompactMask)
  | [] => none
  | y :: ys =>
    if phiCompactEq x y then some ys
    else match removeOnePhi x ys with
      | none => none
      | some zs => some (y :: zs)

def permPhiCheck : List PhiCompactMask → List PhiCompactMask → Bool
  | [], [] => true
  | [], _ :: _ => false
  | x :: xs, ys =>
    match removeOnePhi x ys with
    | none => false
    | some ys' => permPhiCheck xs ys'

theorem removeOnePhi_perm {x : PhiCompactMask} :
    ∀ {ys ys' : List PhiCompactMask}, removeOnePhi x ys = some ys' → ys.Perm (x :: ys')
  | [], _, h => by cases h
  | y :: ys, ys', h => by
    unfold removeOnePhi at h
    by_cases hxy : phiCompactEq x y = true
    · rw [ite_eq_left hxy] at h
      injection h with h'
      subst h'
      rw [(phiCompactEq_iff x y).mp hxy]
    · rw [ite_eq_right hxy] at h
      cases hr : removeOnePhi x ys with
      | none => rw [hr] at h; cases h
      | some zs =>
        rw [hr] at h
        injection h with h'
        subst h'
        exact ((removeOnePhi_perm hr).cons y).trans (List.Perm.swap x y zs)

theorem permPhiCheck_perm :
    ∀ {l1 l2 : List PhiCompactMask}, permPhiCheck l1 l2 = true → l1.Perm l2
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => by cases h
  | x :: xs, ys, h => by
    unfold permPhiCheck at h
    cases hr : removeOnePhi x ys with
    | none => rw [hr] at h; cases h
    | some ys' =>
      rw [hr] at h
      exact ((permPhiCheck_perm h).cons x).trans (removeOnePhi_perm hr).symm

theorem perm_sum_nat {l1 l2 : List ℕ} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons, Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def phiBandItemOk (tbl64 shB : ℕ) (it : PhiBandItem) : Bool :=
  budEntryEq it.be (mkBudEntry tbl64 it.phi) && Nat.beq it.shBase shB

def phiBandsOk (tbl64 : ℕ) (pb : PhiBandsFast) (pcs : List PhiCompactMask) : Bool :=
  pb.band0.all (phiBandItemOk tbl64 0) &&
  pb.band1.all (phiBandItemOk tbl64 44032) &&
  pb.band2.all (phiBandItemOk tbl64 88064) &&
  pb.band3.all (phiBandItemOk tbl64 132096) &&
  pb.bandWide.all (phiBandItemOk tbl64 0) &&
  permPhiCheck (pb.allItems.map PhiBandItem.toCompact) pcs

theorem list_sum_shiftLeft (xs : List ℕ) (sh : ℕ) :
    Nat.shiftLeft xs.sum sh = (xs.map (fun x => Nat.shiftLeft x sh)).sum := by
  induction xs with
  | nil => change 0 <<< sh = 0; simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, ← ih]
    change (x + xs.sum) <<< sh = (x <<< sh) + (xs.sum <<< sh)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul]

theorem shiftLeft_shiftLeft_eq (x a b : ℕ) :
    Nat.shiftLeft (Nat.shiftLeft x a) b = Nat.shiftLeft x (b + a) := by
  change (x <<< a) <<< b = x <<< (b + a)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← pow_add, Nat.add_comm a b]

def phiLoTerm (tbl64 j num1 : ℕ) (e : PhiCompactMask) : ℕ :=
  Nat.shiftLeft (Nat.mul (evalBudBounds1 (mkBudEntry tbl64 e.phi) j num1).1 e.cMask) e.sh

def phiHiTerm (tbl64 j num1 : ℕ) (e : PhiCompactMask) : ℕ :=
  Nat.shiftLeft (Nat.mul (evalBudBounds1 (mkBudEntry tbl64 e.phi) j num1).2.1 e.cMask) e.sh

def phiOkTerm (tbl64 j num1 : ℕ) (e : PhiCompactMask) : Bool :=
  (evalBudBounds1 (mkBudEntry tbl64 e.phi) j num1).2.2

theorem foldl_evalPhiCompactStep64 (tbl64 j num1 : ℕ) :
    ∀ (es : List PhiCompactMask) (acc : ℕ × ℕ × Bool),
      es.foldl (evalPhiCompactStep64 tbl64 j num1) acc =
        (acc.1 + (es.map (phiLoTerm tbl64 j num1)).sum,
         acc.2.1 + (es.map (phiHiTerm tbl64 j num1)).sum,
         acc.2.2 && es.all (phiOkTerm tbl64 j num1))
  | [], acc => by
    rcases acc with ⟨a1, a2, a3⟩
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, List.all_nil, Nat.add_zero, Bool.and_true]
  | e :: es, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.all_cons]
    rw [foldl_evalPhiCompactStep64 tbl64 j num1 es]
    unfold evalPhiCompactStep64 phiLoTerm phiHiTerm phiOkTerm
    rw [evalBudBounds1_eq rfl j num1]
    simp only [forceNat_eq, nat_add_eq]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) ?_)
    dsimp only; cases acc.2.2 <;> simp

theorem foldl_evalPhiBandStep_aux (j num1 : ℕ) :
    ∀ (bs : List PhiBandItem) (acc : ℕ × ℕ × Bool),
      bs.foldl (evalPhiBandStep j num1) acc =
        (acc.1 + (bs.map (fun it => Nat.shiftLeft (Nat.mul (evalBudBounds1 it.be j num1).1 it.cMask) it.localSh)).sum,
         acc.2.1 + (bs.map (fun it => Nat.shiftLeft (Nat.mul (evalBudBounds1 it.be j num1).2.1 it.cMask) it.localSh)).sum,
         acc.2.2 && bs.all (fun it => (evalBudBounds1 it.be j num1).2.2))
  | [], acc => by
    rcases acc with ⟨a1, a2, a3⟩
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, List.all_nil, Nat.add_zero, Bool.and_true]
  | it :: bs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.all_cons]
    rw [foldl_evalPhiBandStep_aux j num1 bs]
    unfold evalPhiBandStep
    rcases evalBudBounds1 it.be j num1 with ⟨loB, hiB, okB⟩
    dsimp only
    simp only [forceNat_eq, nat_add_eq]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) ?_)
    dsimp only; cases acc.2.2 <;> simp

theorem band_shifted_eq {tbl64 j num1 shB : ℕ} {bs : List PhiBandItem}
    (hbs : bs.all (phiBandItemOk tbl64 shB) = true) :
    let r := bs.foldl (evalPhiBandStep j num1) (0, 0, true)
    Nat.shiftLeft r.1 shB = ((bs.map PhiBandItem.toCompact).map (phiLoTerm tbl64 j num1)).sum ∧
    Nat.shiftLeft r.2.1 shB = ((bs.map PhiBandItem.toCompact).map (phiHiTerm tbl64 j num1)).sum ∧
    r.2.2 = (bs.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) := by
  dsimp only
  rw [foldl_evalPhiBandStep_aux]
  simp only [Nat.zero_add, Bool.true_and, list_sum_shiftLeft, List.map_map, List.all_map]
  have hitem : ∀ it ∈ bs, it.be = mkBudEntry tbl64 it.phi ∧ it.shBase = shB := by
    intro it hit
    have h := List.all_eq_true.mp hbs it hit
    unfold phiBandItemOk at h
    simp only [Bool.and_eq_true, budEntryEq_iff, Nat.beq_eq] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · congr 1; apply List.map_congr_left; intro it hit
    obtain ⟨hbe, hsh⟩ := hitem it hit
    dsimp only [Function.comp, PhiBandItem.toCompact, phiLoTerm]
    rw [hbe, shiftLeft_shiftLeft_eq, hsh, nat_add_eq]
  · congr 1; apply List.map_congr_left; intro it hit
    obtain ⟨hbe, hsh⟩ := hitem it hit
    dsimp only [Function.comp, PhiBandItem.toCompact, phiHiTerm]
    rw [hbe, shiftLeft_shiftLeft_eq, hsh, nat_add_eq]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Function.comp, PhiBandItem.toCompact, phiOkTerm]
    refine ⟨fun h it hit => by rw [← (hitem it hit).1]; exact h it hit,
            fun h it hit => by rw [(hitem it hit).1]; exact h it hit⟩

theorem sliceSlotBound64Fast_eq {tbl64 : ℕ} {pb : PhiBandsFast} {kctx : KnotZoneCtx}
    (hpb : phiBandsOk tbl64 pb kctx.phiCompact = true) (j num1 : ℕ) (s : SuperState) :
    sliceSlotBound64Fast pb kctx j num1 s = sliceSlotBound64F tbl64 j num1 s kctx := by
  unfold phiBandsOk at hpb
  simp only [Bool.and_eq_true] at hpb
  obtain ⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hbw⟩, hpermChk⟩ := hpb
  have hperm := permPhiCheck_perm hpermChk
  have e0 := band_shifted_eq (j := j) (num1 := num1) hb0
  have e1 := band_shifted_eq (j := j) (num1 := num1) hb1
  have e2 := band_shifted_eq (j := j) (num1 := num1) hb2
  have e3 := band_shifted_eq (j := j) (num1 := num1) hb3
  have ew := band_shifted_eq (j := j) (num1 := num1) hbw
  have hsh0 (x : ℕ) : Nat.shiftLeft x 0 = x := by change x <<< 0 = x; exact Nat.shiftLeft_zero
  dsimp only at e0 e1 e2 e3 ew
  rw [hsh0, hsh0] at e0 ew
  unfold sliceSlotBound64Fast sliceSlotBound64F
  dsimp only
  rw [foldl_evalPhiCompactStep64]
  simp only [forceNat_eq, Nat.zero_add, Bool.true_and, nat_add_eq]
  rw [e0.1, e1.1, e2.1, e3.1, ew.1, e0.2.1, e1.2.1, e2.2.1, e3.2.1, ew.2.1,
      e0.2.2, e1.2.2, e2.2.2, e3.2.2, ew.2.2]
  have hall_lo :
      ((pb.band0.map PhiBandItem.toCompact).map (phiLoTerm tbl64 j num1)).sum +
        ((pb.band1.map PhiBandItem.toCompact).map (phiLoTerm tbl64 j num1)).sum +
        (((pb.band2.map PhiBandItem.toCompact).map (phiLoTerm tbl64 j num1)).sum +
          (((pb.band3.map PhiBandItem.toCompact).map (phiLoTerm tbl64 j num1)).sum +
            ((pb.bandWide.map PhiBandItem.toCompact).map (phiLoTerm tbl64 j num1)).sum)) =
      (kctx.phiCompact.map (phiLoTerm tbl64 j num1)).sum := by
    rw [← perm_sum_nat (hperm.map (phiLoTerm tbl64 j num1))]
    unfold PhiBandsFast.allItems
    simp only [List.map_append, List.sum_append]
    omega
  have hall_hi :
      ((pb.band0.map PhiBandItem.toCompact).map (phiHiTerm tbl64 j num1)).sum +
        ((pb.band1.map PhiBandItem.toCompact).map (phiHiTerm tbl64 j num1)).sum +
        (((pb.band2.map PhiBandItem.toCompact).map (phiHiTerm tbl64 j num1)).sum +
          (((pb.band3.map PhiBandItem.toCompact).map (phiHiTerm tbl64 j num1)).sum +
            ((pb.bandWide.map PhiBandItem.toCompact).map (phiHiTerm tbl64 j num1)).sum)) =
      (kctx.phiCompact.map (phiHiTerm tbl64 j num1)).sum := by
    rw [← perm_sum_nat (hperm.map (phiHiTerm tbl64 j num1))]
    unfold PhiBandsFast.allItems
    simp only [List.map_append, List.sum_append]
    omega
  have hall_ok :
      (((pb.band0.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.band1.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.band2.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.band3.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.bandWide.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1))) =
      kctx.phiCompact.all (phiOkTerm tbl64 j num1) := by
    have h1 : (((pb.band0.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.band1.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.band2.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.band3.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) &&
        (pb.bandWide.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1))) =
        (pb.allItems.map PhiBandItem.toCompact).all (phiOkTerm tbl64 j num1) := by
      unfold PhiBandsFast.allItems
      simp only [List.map_append, List.all_append, Bool.and_assoc]
    rw [h1]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h x hx => h x (hperm.mem_iff.mpr hx), fun h x hx => h x (hperm.mem_iff.mp hx)⟩
  rw [hall_lo, hall_hi, hall_ok]
  cases kctx.phiCompact.all (phiOkTerm tbl64 j num1) <;> simp

def listEqBy {α : Type} (eqFn : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqFn x y && listEqBy eqFn xs ys
  | _, _ => false

theorem listEqBy_iff {α : Type} {eqFn : α → α → Bool}
    (heq : ∀ a b, eqFn a b = true ↔ a = b) :
    ∀ (l1 l2 : List α), listEqBy eqFn l1 l2 = true ↔ l1 = l2
  | [], [] => by simp [listEqBy]
  | [], _ :: _ => by simp [listEqBy]
  | _ :: _, [] => by simp [listEqBy]
  | x :: xs, y :: ys => by
    simp only [listEqBy, Bool.and_eq_true, heq, listEqBy_iff heq xs ys, List.cons.injEq]

def listSetEqBy {α : Type} (eqFn : α → α → Bool) (l1 l2 : List α) : Bool :=
  l1.all (fun x => l2.any (eqFn x)) && l2.all (fun y => l1.any (eqFn y))

theorem listSetEqBy_all {α : Type} {eqFn : α → α → Bool}
    (heq : ∀ a b, eqFn a b = true ↔ a = b)
    {l1 l2 : List α} (hset : listSetEqBy eqFn l1 l2 = true) (f : α → Bool) :
    l1.all f = l2.all f := by
  unfold listSetEqBy at hset
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hset
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine ⟨fun h1 y hy => ?_, fun h2 x hx => ?_⟩
  · obtain ⟨x, hx, hyx⟩ := hset.2 y hy
    rw [(heq y x).mp hyx]; exact h1 x hx
  · obtain ⟨y, hy, hxy⟩ := hset.1 x hx
    rw [(heq x y).mp hxy]; exact h2 y hy

theorem list_all_flatMap {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).all p = xs.all (fun x => (f x).all p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.all_append, List.all_cons, ih]

def nonMaxDescEq (a b : NonMaxDesc) : Bool :=
  Nat.beq a.q b.q && Nat.beq a.phi b.phi && Nat.beq a.Hq b.Hq &&
  (a.isComb == b.isComb) && Nat.beq a.sh5 b.sh5 && Nat.beq a.P b.P &&
  Nat.beq a.Hp b.Hp && (a.pComb == b.pComb) && Nat.beq a.m b.m &&
  Nat.beq a.bin1 b.bin1 && Nat.beq a.off1 b.off1 &&
  Nat.beq a.bin5 b.bin5 && Nat.beq a.off5 b.off5

theorem nonMaxDescEq_iff (a b : NonMaxDesc) : nonMaxDescEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [nonMaxDescEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, NonMaxDesc.mk.injEq]
  tauto

def nonMaxPreEq (a b : NonMaxPre) : Bool :=
  nonMaxDescEq a.nm b.nm && Nat.beq a.h64 b.h64 && Nat.beq a.mod64 b.mod64 &&
  Nat.beq a.maskHp b.maskHp && Nat.beq a.copU1 b.copU1 && Nat.beq a.copF1 b.copF1 &&
  Nat.beq a.copU5 b.copU5 && Nat.beq a.copF5 b.copF5

theorem nonMaxPreEq_iff (a b : NonMaxPre) : nonMaxPreEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [nonMaxPreEq, Bool.and_eq_true, nonMaxDescEq_iff, Nat.beq_eq, NonMaxPre.mk.injEq]
  tauto

def nmBudsOk (tbl64 : ℕ) (nb : NmBuds13) : Bool :=
  budEntryEq nb.b2 (mkBudEntry tbl64 2) &&
  budEntryEq nb.b4 (mkBudEntry tbl64 4) &&
  budEntryEq nb.b6 (mkBudEntry tbl64 6) &&
  budEntryEq nb.b8 (mkBudEntry tbl64 8) &&
  budEntryEq nb.b10 (mkBudEntry tbl64 10) &&
  budEntryEq nb.b12 (mkBudEntry tbl64 12) &&
  budEntryEq nb.b16 (mkBudEntry tbl64 16) &&
  budEntryEq nb.b18 (mkBudEntry tbl64 18) &&
  budEntryEq nb.b20 (mkBudEntry tbl64 20) &&
  budEntryEq nb.b22 (mkBudEntry tbl64 22) &&
  budEntryEq nb.b24 (mkBudEntry tbl64 24) &&
  budEntryEq nb.b28 (mkBudEntry tbl64 28) &&
  budEntryEq nb.b30 (mkBudEntry tbl64 30)

def nmPhiValid (phi : ℕ) : Bool :=
  Nat.beq phi 2 || Nat.beq phi 4 || Nat.beq phi 6 || Nat.beq phi 8 ||
  Nat.beq phi 10 || Nat.beq phi 12 || Nat.beq phi 16 || Nat.beq phi 18 ||
  Nat.beq phi 20 || Nat.beq phi 22 || Nat.beq phi 24 || Nat.beq phi 28 ||
  Nat.beq phi 30

def nmSmallPhiValid (phi : ℕ) : Bool :=
  Nat.beq phi 2 || Nat.beq phi 4 || Nat.beq phi 6 || Nat.beq phi 8

theorem getNmEval_eq {tbl64 phi : ℕ} {nb : NmBuds13}
    (hnb : nmBudsOk tbl64 nb = true) (hphi : nmPhiValid phi = true) (j num1 : ℕ) :
    getNmEval phi (evalNmBuds13 nb j num1) = evalBudBounds1 (mkBudEntry tbl64 phi) j num1 := by
  unfold nmBudsOk at hnb
  simp only [Bool.and_eq_true, budEntryEq_iff] at hnb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e2, e4⟩, e6⟩, e8⟩, e10⟩, e12⟩, e16⟩, e18⟩, e20⟩, e22⟩, e24⟩, e28⟩, e30⟩ := hnb
  unfold nmPhiValid at hphi
  simp only [Bool.or_eq_true, Nat.beq_eq] at hphi
  rcases hphi with ((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    simp [getNmEval, evalNmBuds13, e2, e4, e6, e8, e10, e12, e16, e18, e20, e22, e24, e28, e30]

theorem getNmEvalSmall_eq_13 {phi : ℕ} (hphi : nmSmallPhiValid phi = true) (nb : NmBuds13) (j num1 : ℕ) :
    getNmEval phi (evalNmBudsSmall nb j num1) = getNmEval phi (evalNmBuds13 nb j num1) := by
  unfold nmSmallPhiValid at hphi
  simp only [Bool.or_eq_true, Nat.beq_eq] at hphi
  rcases hphi with (((rfl | rfl) | rfl) | rfl) <;> rfl

def nmItemOk (pg : NmParentGroup) (fg : NmFoldGroup) (p : NonMaxPre) : Bool :=
  nmPhiValid p.nm.phi &&
  (p.nm.pComb == pg.pComb) &&
  Nat.beq p.nm.Hp pg.Hp &&
  Nat.beq p.maskHp pg.maskHp &&
  Nat.ble 8 p.nm.bin1 && Nat.ble p.nm.bin1 16 && Nat.ble (Nat.add p.nm.off1 pg.Hp) 162 &&
  (let s1 := binLocalShift p.nm.bin1 p.nm.off1; (pg.bin1Is16 == s1.1) && Nat.beq pg.sh1 s1.2) &&
  (pg.pComb || (Nat.ble 8 p.nm.bin5 && Nat.ble p.nm.bin5 16 && Nat.ble (Nat.add p.nm.off5 pg.Hp) 162 &&
    (let s5 := binLocalShift p.nm.bin5 p.nm.off5; (pg.bin5Is16 == s5.1) && Nat.beq pg.sh5 s5.2))) &&
  Nat.beq p.nm.Hq fg.Hq && Nat.beq p.nm.m fg.m && Nat.beq p.mod64 fg.mod64

def nmFoldGroupOk (pg : NmParentGroup) (fg : NmFoldGroup) : Bool :=
  Nat.beq fg.bits (Nat.mul 64 fg.Hq) &&
  Nat.beq fg.mod64 (Nat.sub (Nat.shiftLeft 1 fg.bits) 1) &&
  (!Nat.beq fg.m 1 || Nat.beq pg.maskHp fg.mod64) &&
  fg.items.all (nmItemOk pg fg)

def nmParentGroupOk (pg : NmParentGroup) : Bool :=
  Nat.beq pg.maskHp (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 pg.Hp)) 1) &&
  pg.folds.all (nmFoldGroupOk pg)

def nmSmallExtraOk (p : NonMaxPre) : Bool :=
  nmSmallPhiValid p.nm.phi &&
  (Nat.beq p.nm.bin1 9 || Nat.beq p.nm.bin1 15 || Nat.beq p.nm.bin1 16) &&
  (p.nm.pComb || Nat.beq p.nm.bin5 9 || Nat.beq p.nm.bin5 15 || Nat.beq p.nm.bin5 16)

def ryFastCtxOk (fc : RYFastCtx) (pc : RYPreCtx) : Bool :=
  fc.nmGroups.all nmParentGroupOk &&
  listSetEqBy nonMaxPreEq (fc.nmGroups.flatMap NmParentGroup.flatten) pc.kctx.nmAll &&
  fc.nmSmallGroups.all nmParentGroupOk &&
  (fc.nmSmallGroups.flatMap NmParentGroup.flatten).all nmSmallExtraOk &&
  listSetEqBy nonMaxPreEq (fc.nmSmallGroups.flatMap NmParentGroup.flatten) pc.kctx.nmSmall

theorem withBins8to16_eq_split {α : Sort u} (vec : ℕ) (f : (ℕ → ℕ) → α) :
    withBins8to16 vec f = f (splitBins8to16 vec) := by
  unfold withBins8to16 splitBins8to16 Bins8to16.get
  rw [sub_shl_eq_maskPow2 10368, sub_shl_eq_maskPow2 41472, sub_shl_eq_maskPow2 20736]
  simp only [forceNat_eq]

theorem evalNmParentGroup_eq {tbl64 j num1 : ℕ} {nb : NmBuds13}
    (hnb : nmBudsOk tbl64 nb = true) {pg : NmParentGroup} (hpg : nmParentGroupOk pg = true)
    (s : SuperState) :
    evalNmParentGroup (evalNmBuds13 nb j num1)
      (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944)
      (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg =
    pg.flatten.all (checkOneNonMax64F tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi)) := by
  unfold nmParentGroupOk at hpg
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpg
  obtain ⟨hmaskHp, hfoldsOk⟩ := hpg
  unfold evalNmParentGroup NmParentGroup.flatten
  simp only [forceNat_eq]
  rw [list_all_flatMap]
  cases hpC : pg.pComb with
  | true =>
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have hfg_eq : ∀ fg ∈ pg.folds,
        evalNmFoldGroup (evalNmBuds13 nb j num1) true
          (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
          (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
          0 0 fg =
        fg.items.all (checkOneNonMax64F tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi)) := by
      intro fg hfg
      have hfgOk := List.all_eq_true.mp hfoldsOk fg hfg
      unfold nmFoldGroupOk at hfgOk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hfgOk
      obtain ⟨⟨⟨hbits, hmod64⟩, hm1_mask⟩, hitemsOk⟩ := hfgOk
      unfold evalNmFoldGroup
      simp only [forceNat_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      have hit_eq : ∀ p ∈ fg.items,
          checkNmItemWithFolds (evalNmBuds13 nb j num1)
            (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp))
              (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
              (Nat.beq fg.m 1))
            (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp))
              (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
              (Nat.beq fg.m 1))
            0 0 p =
          checkOneNonMax64F tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi) p := by
        intro p hp
        have hpOk := List.all_eq_true.mp hitemsOk p hp
        unfold nmItemOk at hpOk
        simp only [hpC, Bool.true_or, Bool.and_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq, nat_add_eq] at hpOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hphi, hpComb⟩, hHp⟩, hpMask⟩, hb1_8⟩, hb1_16⟩, hoff1⟩, hs1_1, hs1_2⟩, hHq⟩, hm_eq⟩, hpMod64⟩ := hpOk
        have hexLo : extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp =
            Nat.land (Nat.shiftRight (splitBins8to16 s.lo p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp := by
          rw [hs1_1, hs1_2, hpMask, hmaskHp]
          exact extractParentFast_eq s.lo p.nm.bin1 p.nm.off1 pg.Hp hb1_8 hb1_16 hoff1 _ (Or.inr rfl)
        have hexHi : extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp =
            Nat.land (Nat.shiftRight (splitBins8to16 s.hi p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp := by
          rw [hs1_1, hs1_2, hpMask, hmaskHp]
          exact extractParentFast_eq s.hi p.nm.bin1 p.nm.off1 pg.Hp hb1_8 hb1_16 hoff1 _ (Or.inr rfl)
        rw [hexLo, hexHi]
        have hfold_eq (vec : ℕ) :
            Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (Nat.land (Nat.shiftRight (splitBins8to16 vec p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp))
              (Nat.land (Nat.shiftRight (splitBins8to16 vec p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp)
              (Nat.beq fg.m 1) =
            fold64 p.nm.Hq p.nm.m (Nat.land (Nat.shiftRight (splitBins8to16 vec p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp) := by
          rw [hHq, hm_eq]
          cases hm1 : Nat.beq fg.m 1 with
          | false =>
            dsimp only
            exact fold64Fast_eq hbits hmod64
          | true =>
            dsimp only
            have hfgm1 : fg.m = 1 := Nat.beq_eq.mp hm1
            rcases hm1_mask with hne | hpm
            · rw [hm1] at hne; cases hne
            · rw [hfgm1, hpMask]
              exact fold64_one_of_masked (by rw [hpm, hmod64, hbits])
        rw [hfold_eq s.lo, hfold_eq s.hi]
        unfold checkNmItemWithFolds checkOneNonMax64F
        dsimp only
        rw [getNmEval_eq hnb hphi j num1, evalBudBounds1_eq rfl j num1, hpComb]
        simp only [forceNat_eq]
      exact ⟨fun h p hp => hit_eq p hp ▸ h p hp, fun h p hp => (hit_eq p hp).symm ▸ h p hp⟩
    exact ⟨fun h fg hfg => List.all_eq_true.mp (hfg_eq fg hfg ▸ h fg hfg),
           fun h fg hfg => (hfg_eq fg hfg).symm ▸ List.all_eq_true.mpr (h fg hfg)⟩
  | false =>
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have hfg_eq : ∀ fg ∈ pg.folds,
        evalNmFoldGroup (evalNmBuds13 nb j num1) false
          (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
          (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
          (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin5Is16 pg.sh5 pg.maskHp)
          (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin5Is16 pg.sh5 pg.maskHp)
          fg =
        fg.items.all (checkOneNonMax64F tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi)) := by
      intro fg hfg
      have hfgOk := List.all_eq_true.mp hfoldsOk fg hfg
      unfold nmFoldGroupOk at hfgOk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hfgOk
      obtain ⟨⟨⟨hbits, hmod64⟩, hm1_mask⟩, hitemsOk⟩ := hfgOk
      unfold evalNmFoldGroup
      simp only [forceNat_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      have hit_eq : ∀ p ∈ fg.items,
          checkNmItemWithFolds (evalNmBuds13 nb j num1)
            (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp))
              (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
              (Nat.beq fg.m 1))
            (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp))
              (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp)
              (Nat.beq fg.m 1))
            (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin5Is16 pg.sh5 pg.maskHp))
              (extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin5Is16 pg.sh5 pg.maskHp)
              (Nat.beq fg.m 1))
            (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m
              (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin5Is16 pg.sh5 pg.maskHp))
              (extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin5Is16 pg.sh5 pg.maskHp)
              (Nat.beq fg.m 1))
            p =
          checkOneNonMax64F tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi) p := by
        intro p hp
        have hpOk := List.all_eq_true.mp hitemsOk p hp
        unfold nmItemOk at hpOk
        simp only [hpC, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq, nat_add_eq] at hpOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hphi, hpComb⟩, hHp⟩, hpMask⟩, hb1_8⟩, hb1_16⟩, hoff1⟩, hs1_1, hs1_2⟩,
          ⟨⟨⟨hb5_8, hb5_16⟩, hoff5⟩, hs5_1, hs5_2⟩⟩, hHq⟩, hm_eq⟩, hpMod64⟩ := hpOk
        have hexLo1 : extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin1Is16 pg.sh1 pg.maskHp =
            Nat.land (Nat.shiftRight (splitBins8to16 s.lo p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp := by
          rw [hs1_1, hs1_2, hpMask, hmaskHp]
          exact extractParentFast_eq s.lo p.nm.bin1 p.nm.off1 pg.Hp hb1_8 hb1_16 hoff1 _ (Or.inr rfl)
        have hexHi1 : extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin1Is16 pg.sh1 pg.maskHp =
            Nat.land (Nat.shiftRight (splitBins8to16 s.hi p.nm.bin1) (Nat.mul 64 p.nm.off1)) p.maskHp := by
          rw [hs1_1, hs1_2, hpMask, hmaskHp]
          exact extractParentFast_eq s.hi p.nm.bin1 p.nm.off1 pg.Hp hb1_8 hb1_16 hoff1 _ (Or.inr rfl)
        have hexLo5 : extractParentFast (Nat.shiftRight s.lo 165888) (Nat.shiftRight s.lo 82944) pg.bin5Is16 pg.sh5 pg.maskHp =
            Nat.land (Nat.shiftRight (splitBins8to16 s.lo p.nm.bin5) (Nat.mul 64 p.nm.off5)) p.maskHp := by
          rw [hs5_1, hs5_2, hpMask, hmaskHp]
          exact extractParentFast_eq s.lo p.nm.bin5 p.nm.off5 pg.Hp hb5_8 hb5_16 hoff5 _ (Or.inr rfl)
        have hexHi5 : extractParentFast (Nat.shiftRight s.hi 165888) (Nat.shiftRight s.hi 82944) pg.bin5Is16 pg.sh5 pg.maskHp =
            Nat.land (Nat.shiftRight (splitBins8to16 s.hi p.nm.bin5) (Nat.mul 64 p.nm.off5)) p.maskHp := by
          rw [hs5_1, hs5_2, hpMask, hmaskHp]
          exact extractParentFast_eq s.hi p.nm.bin5 p.nm.off5 pg.Hp hb5_8 hb5_16 hoff5 _ (Or.inr rfl)
        rw [hexLo1, hexHi1, hexLo5, hexHi5]
        have hfold_eq (raw : ℕ) :
            Bool.rec (fold64Fast fg.bits fg.mod64 fg.m (Nat.land raw p.maskHp))
              (Nat.land raw p.maskHp) (Nat.beq fg.m 1) =
            fold64 p.nm.Hq p.nm.m (Nat.land raw p.maskHp) := by
          rw [hHq, hm_eq]
          cases hm1 : Nat.beq fg.m 1 with
          | false => dsimp only; exact fold64Fast_eq hbits hmod64
          | true =>
            dsimp only
            have hfgm1 : fg.m = 1 := Nat.beq_eq.mp hm1
            rcases hm1_mask with hne | hpm
            · rw [hm1] at hne; cases hne
            · rw [hfgm1, hpMask]; exact fold64_one_of_masked (by rw [hpm, hmod64, hbits])
        rw [hfold_eq, hfold_eq, hfold_eq, hfold_eq]
        unfold checkNmItemWithFolds checkOneNonMax64F
        dsimp only
        rw [getNmEval_eq hnb hphi j num1, evalBudBounds1_eq rfl j num1, hpComb, hpMod64]
        simp only [forceNat_eq]
      exact ⟨fun h p hp => hit_eq p hp ▸ h p hp, fun h p hp => (hit_eq p hp).symm ▸ h p hp⟩
    exact ⟨fun h fg hfg => List.all_eq_true.mp (hfg_eq fg hfg ▸ h fg hfg),
           fun h fg hfg => (hfg_eq fg hfg).symm ▸ List.all_eq_true.mpr (h fg hfg)⟩

theorem evalNmParentGroupSmall_eq_13 {j num1 : ℕ} (nb : NmBuds13)
    {pg : NmParentGroup} (hsm : pg.flatten.all nmSmallExtraOk = true)
    (b16Lo top8Lo b16Hi top8Hi : ℕ) :
    evalNmParentGroup (evalNmBudsSmall nb j num1) b16Lo top8Lo b16Hi top8Hi pg =
      evalNmParentGroup (evalNmBuds13 nb j num1) b16Lo top8Lo b16Hi top8Hi pg := by
  have hfg_all : ∀ fg ∈ pg.folds, ∀ p ∈ fg.items, nmSmallPhiValid p.nm.phi = true := by
    intro fg hfg p hp
    have h1 := List.all_eq_true.mp hsm p (List.mem_flatMap.mpr ⟨fg, hfg, hp⟩)
    unfold nmSmallExtraOk at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1
  have hitem (p : NonMaxPre) (hphi : nmSmallPhiValid p.nm.phi = true) (l1 h1 l5 h5 : ℕ) :
      checkNmItemWithFolds (evalNmBudsSmall nb j num1) l1 h1 l5 h5 p =
        checkNmItemWithFolds (evalNmBuds13 nb j num1) l1 h1 l5 h5 p := by
    unfold checkNmItemWithFolds
    dsimp only
    rw [getNmEvalSmall_eq_13 hphi nb j num1]
  have hfg (fg : NmFoldGroup) (hfgm : fg ∈ pg.folds) (pC : Bool) (l1p h1p l5p h5p : ℕ) :
      evalNmFoldGroup (evalNmBudsSmall nb j num1) pC l1p h1p l5p h5p fg =
        evalNmFoldGroup (evalNmBuds13 nb j num1) pC l1p h1p l5p h5p fg := by
    unfold evalNmFoldGroup
    simp only [forceNat_eq]
    cases pC <;> dsimp only <;> apply Bool.eq_iff_iff.mpr <;> simp only [List.all_eq_true] <;>
      exact ⟨fun h p hp => hitem p (hfg_all fg hfgm p hp) _ _ _ _ ▸ h p hp,
             fun h p hp => (hitem p (hfg_all fg hfgm p hp) _ _ _ _).symm ▸ h p hp⟩
  unfold evalNmParentGroup
  simp only [forceNat_eq]
  cases pg.pComb <;> dsimp only <;> apply Bool.eq_iff_iff.mpr <;> simp only [List.all_eq_true] <;>
    exact ⟨fun h fg hfgm => hfg fg hfgm _ _ _ _ _ ▸ h fg hfgm,
           fun h fg hfgm => (hfg fg hfgm _ _ _ _ _).symm ▸ h fg hfgm⟩

theorem checkOneNonMax64F_smallBins_eq (tbl64 j num1 : ℕ) (fLo fHi : ℕ → ℕ)
    {p : NonMaxPre} (hsm : nmSmallExtraOk p = true) :
    checkOneNonMax64F tbl64 j num1
      (fun b => if b = 9 then fLo 9 else if b = 15 then fLo 15 else fLo 16)
      (fun b => if b = 9 then fHi 9 else if b = 15 then fHi 15 else fHi 16)
      p =
    checkOneNonMax64F tbl64 j num1 fLo fHi p := by
  unfold nmSmallExtraOk at hsm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hsm
  obtain ⟨⟨_, hb1⟩, hb5⟩ := hsm
  have hmatch (f : ℕ → ℕ) (b : ℕ) (hb : (b = 9 ∨ b = 15) ∨ b = 16) :
      (if b = 9 then f 9 else if b = 15 then f 15 else f 16) = f b := by
    rcases hb with (rfl | rfl) | rfl <;> simp
  unfold checkOneNonMax64F
  have h1Lo : (if p.nm.bin1 = 9 then fLo 9 else if p.nm.bin1 = 15 then fLo 15 else fLo 16) = fLo p.nm.bin1 :=
    hmatch fLo p.nm.bin1 hb1
  have h1Hi : (if p.nm.bin1 = 9 then fHi 9 else if p.nm.bin1 = 15 then fHi 15 else fHi 16) = fHi p.nm.bin1 :=
    hmatch fHi p.nm.bin1 hb1
  cases hpC : p.nm.pComb with
  | true =>
    simp only [hpC, h1Lo, h1Hi]
  | false =>
    have hb5' : (p.nm.bin5 = 9 ∨ p.nm.bin5 = 15) ∨ p.nm.bin5 = 16 := by
      rcases hb5 with ((h | h) | h) | h
      · rw [hpC] at h; cases h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have h5Lo : (if p.nm.bin5 = 9 then fLo 9 else if p.nm.bin5 = 15 then fLo 15 else fLo 16) = fLo p.nm.bin5 :=
      hmatch fLo p.nm.bin5 hb5'
    have h5Hi : (if p.nm.bin5 = 9 then fHi 9 else if p.nm.bin5 = 15 then fHi 15 else fHi 16) = fHi p.nm.bin5 :=
      hmatch fHi p.nm.bin5 hb5'
    simp only [hpC, h1Lo, h1Hi, h5Lo, h5Hi]

def subModCheckEq (a b : SubModCheck) : Bool :=
  Nat.beq a.q b.q && Nat.beq a.phi b.phi && Nat.beq a.Hq b.Hq && Nat.beq a.m b.m &&
  (a.isComb == b.isComb) && Nat.beq a.sh5 b.sh5 && Nat.beq a.h64 b.h64 &&
  Nat.beq a.mod64 b.mod64 && Nat.beq a.copU1 b.copU1 && Nat.beq a.copF1 b.copF1 &&
  Nat.beq a.copU5 b.copU5 && Nat.beq a.copF5 b.copF5

theorem subModCheckEq_iff (a b : SubModCheck) : subModCheckEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [subModCheckEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, SubModCheck.mk.injEq]
  tauto

def subGroupDescEq (a b : SubGroupDesc) : Bool :=
  Nat.beq a.dLog b.dLog && Nat.beq a.sD b.sD && Nat.beq a.H b.H && Nat.beq a.P b.P &&
  Nat.beq a.Hp b.Hp && Nat.beq a.mInit b.mInit && Nat.beq a.bin1 b.bin1 &&
  Nat.beq a.off1 b.off1 && Nat.beq a.bin5 b.bin5 && Nat.beq a.off5 b.off5 &&
  (a.qs == b.qs)

theorem subGroupDescEq_iff (a b : SubGroupDesc) : subGroupDescEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [subGroupDescEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, SubGroupDesc.mk.injEq]
  tauto

def subGroupPreEq (a b : SubGroupPre) : Bool :=
  subGroupDescEq a.g b.g && Nat.beq a.m13 b.m13 && Nat.beq a.maskHp b.maskHp &&
  listEqBy subModCheckEq a.checks b.checks

theorem subGroupPreEq_iff (a b : SubGroupPre) : subGroupPreEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [subGroupPreEq, Bool.and_eq_true, subGroupDescEq_iff, Nat.beq_eq,
    listEqBy_iff subModCheckEq_iff, SubGroupPre.mk.injEq]
  tauto

def sqModN (L : ℕ) : ℕ → ℕ → ℕ
  | 0, x => Nat.mod x L
  | k + 1, x => sqModN L k (Nat.mod (Nat.mul x x) L)

theorem sqModN_eq (L : ℕ) :
    ∀ (k e x : ℕ), x % L = pow2Val e % L → sqModN L k x = pow2Val (e * 2 ^ k) % L
  | 0, e, x, hx => by
    unfold sqModN
    change x % L = pow2Val (e * 1) % L
    rw [Nat.mul_one]; exact hx
  | k + 1, e, x, hx => by
    unfold sqModN
    have hsq : (Nat.mod (Nat.mul x x) L) % L = pow2Val (e * 2) % L := by
      change ((x * x) % L) % L = pow2Val (e * 2) % L
      rw [Nat.mod_mod, Nat.mul_mod, hx, ← Nat.mul_mod, pow2Val_add, show e + e = e * 2 by omega]
    rw [sqModN_eq L k (e * 2) _ hsq]
    congr 2
    rw [pow_succ]; ring

def subModCheckOk (lvl : SubLevelFast) (sc : SubModCheck) : Bool :=
  Nat.beq sc.mod64 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 sc.Hq)) 1) &&
  ((Nat.beq sc.phi 2 && lvl.need2) || (Nat.beq sc.phi 4 && lvl.need4) ||
   (Nat.beq sc.phi 6 && lvl.need6) || (Nat.beq sc.phi 8 && lvl.need8))

def subGroupFastOk (zc : RYZoneFastCfg) (lvl : SubLevelFast) (gf : SubGroupFast) : Bool :=
  let g := gf.sg.g
  Nat.beq g.dLog lvl.dLog && Nat.beq g.sD lvl.sD &&
  Nat.blt 0 g.H && Nat.ble g.H 16 &&
  Nat.beq gf.sg.m13 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1) &&
  Nat.beq (Nat.mod zc.crtL gf.sg.m13) 0 &&
  Nat.beq gf.foldBits (Nat.mul 64 g.H) &&
  Nat.beq gf.foldMask (Nat.sub (Nat.shiftLeft 1 gf.foldBits) 1) &&
  Nat.beq gf.sg.maskHp (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1) &&
  (!Nat.beq g.mInit 1 || Nat.beq g.Hp g.H) &&
  Nat.ble 8 g.bin1 && Nat.ble g.bin1 16 && Nat.ble (Nat.add g.off1 g.Hp) 162 &&
  Nat.ble 8 g.bin5 && Nat.ble g.bin5 16 && Nat.ble (Nat.add g.off5 g.Hp) 162 &&
  (!zc.bin16Only || (Nat.beq g.bin1 16 && Nat.beq g.bin5 16)) &&
  (let s1 := binLocalShift g.bin1 g.off1; (gf.bin1Is16 == s1.1) && Nat.beq gf.sh1 s1.2) &&
  (let s5 := binLocalShift g.bin5 g.off5; (gf.bin5Is16 == s5.1) && Nat.beq gf.sh5 s5.2) &&
  (!gf.shAlwaysZero || (Nat.beq (Nat.mod 65536 g.H) 0 && Nat.beq (Nat.mod lvl.step g.H) 0)) &&
  gf.sg.checks.all (subModCheckOk lvl)

def subLevelFastOk (zc : RYZoneFastCfg) (lvl : SubLevelFast) : Bool :=
  Nat.ble 1 lvl.dLog && Nat.ble lvl.dLog zc.maxDLog &&
  Nat.beq lvl.sD (Nat.shiftLeft 1 lvl.dLog) &&
  Nat.beq lvl.step (Nat.div 65536 lvl.sD) &&
  Nat.beq lvl.mDS (Nat.mul (Nat.mul lvl.sD lvl.sD) mDen) &&
  lvl.groups.all (subGroupFastOk zc lvl)

def zoneFastCfgOk (zc : RYZoneFastCfg) (cfg : RYZoneCfg) (pc : RYPreCtx) (sgs : List SubGroupPre) : Bool :=
  Nat.beq zc.kSupBig cfg.kSupBig &&
  Nat.beq zc.tbl64 cfg.tbl64 &&
  Nat.beq zc.jBaseSup cfg.jBaseSup &&
  (zc.bin16Only == cfg.bin16Only) &&
  (Nat.beq zc.maxDLog 2 || Nat.beq zc.maxDLog 3 || Nat.beq zc.maxDLog 4) &&
  Nat.beq zc.crtK4 (sqModN zc.crtL 12 8192) &&
  Nat.beq zc.crtK8 (Nat.mod (Nat.mul zc.crtK4 zc.crtK4) zc.crtL) &&
  Nat.beq zc.crtK16 (Nat.mod (Nat.mul zc.crtK8 zc.crtK8) zc.crtL) &&
  phiBandsOk cfg.tbl64 zc.phiBands pc.kctx.phiCompact &&
  nmBudsOk cfg.tbl64 zc.nmBuds &&
  zc.subLevels.all (subLevelFastOk zc) &&
  listSetEqBy subGroupPreEq (zc.subLevels.flatMap (fun l => l.groups.map SubGroupFast.sg)) sgs

theorem checkKnot64Fast_eq {zc : RYZoneFastCfg} {cfg : RYZoneCfg} {fc : RYFastCtx}
    {pc : RYPreCtx} {sgs : List SubGroupPre}
    (hfcOk : ryFastCtxOk fc pc = true) (hzcOk : zoneFastCfgOk zc cfg pc sgs = true)
    (j : ℕ) (s : SuperState) :
    checkKnot64Fast zc fc pc.kctx j s =
      checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx j s := by
  unfold ryFastCtxOk at hfcOk
  simp only [Bool.and_eq_true] at hfcOk
  obtain ⟨⟨⟨⟨hpgsOk, hnmSet⟩, hsmPgsOk⟩, hsmExtra⟩, hsmSet⟩ := hfcOk
  unfold zoneFastCfgOk at hzcOk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hzcOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkSupEq, _⟩, hjBaseEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpbOk⟩, hnbOk⟩, _⟩, _⟩ := hzcOk
  unfold checkKnot64Fast checkKnot64F
  rw [hkSupEq, hjBaseEq]
  simp only [forceNat_eq, shr_82944_twice]
  set num1 := Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28
  cases Nat.beq (Nat.mod (Nat.sub j cfg.jBaseSup) cfg.kSupBig) 0 with
  | true =>
    dsimp only
    rw [withBins8to16_eq_split, withBins8to16_eq_split, sliceSlotBound64Fast_eq hpbOk j num1 s]
    cases sliceSlotBound64F cfg.tbl64 j num1 s pc.kctx with
    | false => rfl
    | true =>
      dsimp only
      rw [← listSetEqBy_all nonMaxPreEq_iff hnmSet
        (checkOneNonMax64F cfg.tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi))]
      rw [list_all_flatMap]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, List.all_eq_true]
      refine ⟨fun h pg hpg => ?_, fun h pg hpg => ?_⟩
      · rw [← evalNmParentGroup_eq hnbOk (List.all_eq_true.mp hpgsOk pg hpg) s]
        exact h pg hpg
      · rw [evalNmParentGroup_eq hnbOk (List.all_eq_true.mp hpgsOk pg hpg) s]
        exact h pg hpg
  | false =>
    dsimp only
    rw [withBinsSmall9_15_16_eq, withBinsSmall9_15_16_eq]
    rw [← listSetEqBy_all nonMaxPreEq_iff hsmSet]
    have hsmExtraPg : ∀ pg ∈ fc.nmSmallGroups, pg.flatten.all nmSmallExtraOk = true := by
      rw [list_all_flatMap] at hsmExtra
      exact List.all_eq_true.mp hsmExtra
    have hrhs_eq :
        (fc.nmSmallGroups.flatMap NmParentGroup.flatten).all
          (checkOneNonMax64F cfg.tbl64 j num1
            (fun b => if b = 9 then splitBins8to16 s.lo 9 else if b = 15 then splitBins8to16 s.lo 15 else splitBins8to16 s.lo 16)
            (fun b => if b = 9 then splitBins8to16 s.hi 9 else if b = 15 then splitBins8to16 s.hi 15 else splitBins8to16 s.hi 16)) =
        (fc.nmSmallGroups.flatMap NmParentGroup.flatten).all
          (checkOneNonMax64F cfg.tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      have h1 : ∀ p ∈ fc.nmSmallGroups.flatMap NmParentGroup.flatten, nmSmallExtraOk p = true :=
        List.all_eq_true.mp hsmExtra
      exact ⟨fun h p hp => checkOneNonMax64F_smallBins_eq cfg.tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi) (h1 p hp) ▸ h p hp,
             fun h p hp => (checkOneNonMax64F_smallBins_eq cfg.tbl64 j num1 (splitBins8to16 s.lo) (splitBins8to16 s.hi) (h1 p hp)).symm ▸ h p hp⟩
    rw [hrhs_eq, list_all_flatMap]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    refine ⟨fun h pg hpg => ?_, fun h pg hpg => ?_⟩
    · rw [← evalNmParentGroup_eq hnbOk (List.all_eq_true.mp hsmPgsOk pg hpg) s,
          ← evalNmParentGroupSmall_eq_13 zc.nmBuds (hsmExtraPg pg hpg)]
      exact h pg hpg
    · rw [evalNmParentGroupSmall_eq_13 zc.nmBuds (hsmExtraPg pg hpg),
          evalNmParentGroup_eq hnbOk (List.all_eq_true.mp hsmPgsOk pg hpg) s]
      exact h pg hpg

def runSgCount {α : Sort u} (tbl64 : ℕ) (sg : SubGroupPre) (blk p1 p5 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool → α) → α
  | 0, _, lo1, hi1, lo5, hi5, k => k lo1 hi1 lo5 hi5 true
  | c + 1, t, lo1, hi1, lo5, hi5, k =>
    Bool.rec
      (let step := Nat.div 65536 sg.g.sD
       let k0 := Nat.add (Nat.mul blk 65536) (Nat.mul t step)
       let a := Nat.add (Nat.mul 6 k0) 1
       let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0 step) 1)) 5
       let sh := Nat.mod k0 sg.g.H
       let u1 := subLeafChunk (13 * step) t p1
       let u5 := subLeafChunk (13 * step) t p5
       let c1 := expand13to64 masks13to64_16 (rotW 13 sg.g.H sg.m13 (Nat.mod u1 sg.m13) sh)
       let c5 := expand13to64 masks13to64_16 (rotW 13 sg.g.H sg.m13 (Nat.mod u5 sg.m13) sh)
       let llo := ryLogLo a
       let lhi := ryLogHi b
       let lo1' := Nat.add lo1 (Nat.mul c1 llo)
       let hi1' := Nat.add hi1 (Nat.mul c1 lhi)
       let lo5' := Nat.add lo5 (Nat.mul c5 llo)
       let hi5' := Nat.add hi5 (Nat.mul c5 lhi)
       let jj := Nat.add (Nat.mul sg.g.sD (Nat.sub blk firstBlock)) (Nat.add t 1)
       let ok := sg.checks.all (checkOneSubMod64F tbl64 sg.g.sD jj lo1' hi1' lo5' hi5')
       Bool.rec (k lo1' hi1' lo5' hi5' false)
         (runSgCount tbl64 sg blk p1 p5 c (t + 1) lo1' hi1' lo5' hi5' k) ok)
      (k lo1 hi1 lo5 hi5 true)
      (Nat.beq (Nat.add t 1) sg.g.sD)

private theorem runSgCount_succ {α : Sort u} (tbl64 : ℕ) (sg : SubGroupPre) (blk p1 p5 : ℕ)
    (c t lo1 hi1 lo5 hi5 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool → α) :
    runSgCount tbl64 sg blk p1 p5 (c + 1) t lo1 hi1 lo5 hi5 k =
      Bool.rec
        (let step := Nat.div 65536 sg.g.sD
         let k0 := Nat.add (Nat.mul blk 65536) (Nat.mul t step)
         let a := Nat.add (Nat.mul 6 k0) 1
         let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0 step) 1)) 5
         let sh := Nat.mod k0 sg.g.H
         let u1 := subLeafChunk (13 * step) t p1
         let u5 := subLeafChunk (13 * step) t p5
         let c1 := expand13to64 masks13to64_16 (rotW 13 sg.g.H sg.m13 (Nat.mod u1 sg.m13) sh)
         let c5 := expand13to64 masks13to64_16 (rotW 13 sg.g.H sg.m13 (Nat.mod u5 sg.m13) sh)
         let llo := ryLogLo a
         let lhi := ryLogHi b
         let lo1' := Nat.add lo1 (Nat.mul c1 llo)
         let hi1' := Nat.add hi1 (Nat.mul c1 lhi)
         let lo5' := Nat.add lo5 (Nat.mul c5 llo)
         let hi5' := Nat.add hi5 (Nat.mul c5 lhi)
         let jj := Nat.add (Nat.mul sg.g.sD (Nat.sub blk firstBlock)) (Nat.add t 1)
         let ok := sg.checks.all (checkOneSubMod64F tbl64 sg.g.sD jj lo1' hi1' lo5' hi5')
         Bool.rec (k lo1' hi1' lo5' hi5' false)
           (runSgCount tbl64 sg blk p1 p5 c (t + 1) lo1' hi1' lo5' hi5' k) ok)
        (k lo1 hi1 lo5 hi5 true)
        (Nat.beq (Nat.add t 1) sg.g.sD) := rfl

theorem runSgCount_add {α : Sort u} (tbl64 : ℕ) (sg : SubGroupPre) (blk p1 p5 : ℕ) :
    ∀ (c1 c2 t lo1 hi1 lo5 hi5 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool → α),
      t + c1 + c2 ≤ sg.g.sD →
      runSgCount tbl64 sg blk p1 p5 (c1 + c2) t lo1 hi1 lo5 hi5 k =
        runSgCount tbl64 sg blk p1 p5 c1 t lo1 hi1 lo5 hi5 (fun l1 h1 l5 h5 ok1 =>
          Bool.rec (k l1 h1 l5 h5 false)
            (runSgCount tbl64 sg blk p1 p5 c2 (t + c1) l1 h1 l5 h5 k) ok1)
  | 0, c2, t, lo1, hi1, lo5, hi5, k, _ => by
    simp only [Nat.zero_add, Nat.add_zero]; rfl
  | c1 + 1, 0, t, lo1, hi1, lo5, hi5, k, _ => by
    simp only [Nat.add_zero]
    have hkeq : (fun l1 h1 l5 h5 (ok1 : Bool) =>
        Bool.rec (motive := fun _ => α) (k l1 h1 l5 h5 false) (k l1 h1 l5 h5 true) ok1) = k := by
      funext l1 h1 l5 h5 ok1; cases ok1 <;> rfl
    change _ = runSgCount tbl64 sg blk p1 p5 (c1 + 1) t lo1 hi1 lo5 hi5
      (fun l1 h1 l5 h5 ok1 => Bool.rec (motive := fun _ => α) (k l1 h1 l5 h5 false) (k l1 h1 l5 h5 true) ok1)
    rw [hkeq]
  | c1 + 1, c2 + 1, t, lo1, hi1, lo5, hi5, k, hle => by
    have hlt : t + 1 < sg.g.sD := by omega
    have hne : Nat.beq (Nat.add t 1) sg.g.sD = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h1 : t + 1 = sg.g.sD := Nat.beq_eq.mp h
        omega
    rw [show (c1 + 1) + (c2 + 1) = (c1 + (c2 + 1)) + 1 by omega]
    unfold runSgCount
    rw [hne]; dsimp only
    cases sg.checks.all _ with
    | false => rfl
    | true =>
      dsimp only
      rw [runSgCount_add tbl64 sg blk p1 p5 c1 (c2 + 1) (t + 1) _ _ _ _ k (by omega)]
      have htadd : (t + 1) + c1 = t + (c1 + 1) := by omega
      simp only [htadd]

theorem walkSubDirect64_eq_runSgCount {α : Sort u} (tbl64 : ℕ) (sg : SubGroupPre) (blk p1 p5 : ℕ) :
    let step13 := 13 * Nat.div 65536 sg.g.sD
    ∀ (d q p1C p5C lo1 hi1 lo5 hi5 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool → α),
      q * 2 ^ d + 2 ^ d ≤ sg.g.sD →
      p1C = (if q * 2 ^ d + 2 ^ d < sg.g.sD then subLeafChunk (2 ^ d * step13) q p1
             else Nat.shiftRight p1 ((q * 2 ^ d) * step13)) →
      p5C = (if q * 2 ^ d + 2 ^ d < sg.g.sD then subLeafChunk (2 ^ d * step13) q p5
             else Nat.shiftRight p5 ((q * 2 ^ d) * step13)) →
      walkSubDirect64 tbl64 masks13to64_16 sg blk d (q * 2 ^ d) p1C p5C lo1 hi1 lo5 hi5 k =
        runSgCount tbl64 sg blk p1 p5 (2 ^ d) (q * 2 ^ d) lo1 hi1 lo5 hi5 k := by
  intro step13 d; induction d with
  | zero =>
    intro q p1C p5C lo1 hi1 lo5 hi5 k hle hp1 hp5
    simp only [pow_zero, Nat.mul_one, Nat.one_mul] at hle hp1 hp5 ⊢
    change Bool.rec _ (k lo1 hi1 lo5 hi5 true) (Nat.beq (Nat.add q 1) sg.g.sD) =
      runSgCount tbl64 sg blk p1 p5 1 q lo1 hi1 lo5 hi5 k
    unfold runSgCount
    by_cases hlast : q + 1 = sg.g.sD
    · have hb : Nat.beq (Nat.add q 1) sg.g.sD = true := Nat.beq_eq.mpr hlast
      rw [hb]
    · have hb : Nat.beq (Nat.add q 1) sg.g.sD = false :=
        Bool.eq_false_iff.mpr fun h => hlast (Nat.beq_eq.mp h)
      have hlt : q + 1 < sg.g.sD := by omega
      rw [ite_eq_left hlt] at hp1 hp5
      rw [hb, hp1, hp5]
      dsimp only [step13]
      simp only [forceNat_eq]
      cases sg.checks.all _ <;> rfl
  | succ d ih =>
    intro q p1C p5C lo1 hi1 lo5 hi5 k hle hp1 hp5
    change (let half := Nat.shiftLeft 1 d
      let step := Nat.div 65536 sg.g.sD
      let halfBits := Nat.mul 13 (Nat.mul half step)
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land p1C hMask) fun p1L =>
      forceNat (Nat.shiftRight p1C halfBits) fun p1R =>
      forceNat (Nat.land p5C hMask) fun p5L =>
      forceNat (Nat.shiftRight p5C halfBits) fun p5R =>
      brk (walkSubDirect64 tbl64 masks13to64_16 sg blk d (q * 2 ^ (d + 1)) p1L p5L lo1 hi1 lo5 hi5 fun l1 h1 l5 h5 ok1 =>
        Bool.rec (motive := fun _ => α) (k l1 h1 l5 h5 false)
          (brk (walkSubDirect64 tbl64 masks13to64_16 sg blk d (Nat.add (q * 2 ^ (d + 1)) half) p1R p5R l1 h1 l5 h5 k)) ok1)) = _
    dsimp only
    simp only [forceNat_eq, brk_eq, shiftLeft_one_eq, nat_sub_eq, nat_mul_eq, nat_add_eq]
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hhb : 13 * (2 ^ d * Nat.div 65536 sg.g.sD) = 2 ^ d * step13 := by dsimp only [step13]; ring
    rw [hhb]
    have hqL : q * 2 ^ (d + 1) = (2 * q) * 2 ^ d := by rw [pow_succ]; ring
    have hqR : q * 2 ^ (d + 1) + 2 ^ d = (2 * q + 1) * 2 ^ d := by rw [pow_succ]; ring
    have hltL : (2 * q) * 2 ^ d + 2 ^ d < sg.g.sD := by
      have : 0 < 2 ^ d := Nat.two_pow_pos d
      omega
    have hchunk (p pC : ℕ) (hpC : pC = if q * 2 ^ (d + 1) + 2 ^ (d + 1) < sg.g.sD then
        subLeafChunk (2 ^ (d + 1) * step13) q p else Nat.shiftRight p ((q * 2 ^ (d + 1)) * step13)) :
        Nat.land pC (2 ^ (2 ^ d * step13) - 1) =
          (if (2 * q) * 2 ^ d + 2 ^ d < sg.g.sD then subLeafChunk (2 ^ d * step13) (2 * q) p
           else Nat.shiftRight p (((2 * q) * 2 ^ d) * step13)) ∧
        Nat.shiftRight pC (2 ^ d * step13) =
          (if (2 * q + 1) * 2 ^ d + 2 ^ d < sg.g.sD then subLeafChunk (2 ^ d * step13) (2 * q + 1) p
           else Nat.shiftRight p (((2 * q + 1) * 2 ^ d) * step13)) := by
      rw [ite_eq_left hltL]
      have h2W : 2 ^ (d + 1) * step13 = 2 * (2 ^ d * step13) := by rw [pow_succ]; ring
      have heq_cond : ((2 * q + 1) * 2 ^ d + 2 ^ d < sg.g.sD) ↔ (q * 2 ^ (d + 1) + 2 ^ (d + 1) < sg.g.sD) := by
        rw [← hqR, Nat.add_assoc, ← hpow2]
      by_cases hltP : q * 2 ^ (d + 1) + 2 ^ (d + 1) < sg.g.sD
      · rw [ite_eq_left hltP, h2W] at hpC
        rw [ite_eq_left (heq_cond.mpr hltP), hpC, maskPow2_eq]
        exact subLeafChunk_split (2 ^ d * step13) q p
      · rw [ite_eq_right hltP] at hpC
        rw [ite_eq_right (fun h => hltP (heq_cond.mp h)), hpC]
        constructor
        · rw [subLeafChunk_def]
          rw [maskPow2_eq]
          congr 2; rw [hqL]; ring
        · apply Nat.eq_of_testBit_eq; intro i
          change ((p >>> ((q * 2 ^ (d + 1)) * step13)) >>> (2 ^ d * step13)).testBit i =
            (p >>> (((2 * q + 1) * 2 ^ d) * step13)).testBit i
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
          congr 1; rw [← hqR]; ring
    have hc1 := hchunk p1 p1C hp1
    have hc5 := hchunk p5 p5C hp5
    conv_lhs => rw [hqL]
    rw [ih (2 * q) _ _ lo1 hi1 lo5 hi5 _ (by omega) hc1.1 hc5.1]
    rw [← hqL, hpow2, runSgCount_add tbl64 sg blk p1 p5 (2 ^ d) (2 ^ d) (q * (2 ^ d + 2 ^ d)) lo1 hi1 lo5 hi5 k (by rw [← hpow2]; omega)]
    apply congrArg; funext l1 h1 l5 h5 ok1
    cases ok1 with
    | false => rfl
    | true =>
      dsimp only
      rw [← hpow2, hqR]
      exact ih (2 * q + 1) _ _ l1 h1 l5 h5 k (by omega) hc1.2 hc5.2

set_option maxRecDepth 65536 in
theorem checkOneSubModFast_eq {tbl64 blk t : ℕ} {nb : NmBuds13} {lvl : SubLevelFast}
    (hnb : nmBudsOk tbl64 nb = true)
    (hmDS : lvl.mDS = Nat.mul (Nat.mul lvl.sD lvl.sD) mDen)
    (ht_lt : t + 1 < lvl.sD)
    {sc : SubModCheck} (hsc : subModCheckOk lvl sc = true)
    (lo1 hi1 lo5 hi5 : ℕ) :
    let jBlk := Nat.sub blk firstBlock
    let sSeg := mSegOfF jBlk
    let sShift9 := Nat.shiftLeft sSeg 9
    let sD2_c0 := Nat.mul (Nat.mul lvl.sD lvl.sD) (mSegC0F sSeg)
    let sD_c1 := Nat.mul lvl.sD (mSegC1F sSeg)
    let c2 := mSegC2F sSeg
    let bSc2 := Nat.shiftLeft (evalBudVal nb.b2 jBlk) 28
    let bSc4 := Nat.shiftLeft (evalBudVal nb.b4 jBlk) 28
    let bSc6 := Nat.shiftLeft (evalBudVal nb.b6 jBlk) 28
    let bSc8 := Nat.shiftLeft (evalBudVal nb.b8 jBlk) 28
    let jj := Nat.add (Nat.mul lvl.sD jBlk) (Nat.add t 1)
    let u := Nat.sub jj (Nat.mul lvl.sD sShift9)
    let mNumS := Nat.add (Nat.add sD2_c0 (Nat.mul sD_c1 u)) (Nat.mul (Nat.mul c2 u) u)
    let num28 := Nat.shiftLeft (Nat.add (Nat.mul (knotSub lvl.sD jj) lvl.mDS) mNumS) 28
    let zBd : ℕ × ℕ × Bool := (0, 0, false)
    let sp : SubPhi4 :=
      ⟨Bool.rec zBd (mkSubBound num28 (Nat.mul 2 lvl.mDS) bSc2) lvl.need2,
       Bool.rec zBd (mkSubBound num28 (Nat.mul 4 lvl.mDS) bSc4) lvl.need4,
       Bool.rec zBd (mkSubBound num28 (Nat.mul 6 lvl.mDS) bSc6) lvl.need6,
       Bool.rec zBd (mkSubBound num28 (Nat.mul 8 lvl.mDS) bSc8) lvl.need8⟩
    checkOneSubModFast sp lo1 hi1 lo5 hi5 sc =
      checkOneSubMod64F tbl64 lvl.sD jj lo1 hi1 lo5 hi5 sc := by
  dsimp only
  unfold nmBudsOk at hnb
  simp only [Bool.and_eq_true, budEntryEq_iff] at hnb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e2, e4⟩, e6⟩, e8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hnb
  unfold subModCheckOk at hsc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hsc
  obtain ⟨hmod64, hphiNeed⟩ := hsc
  have hjj_div : Nat.div (Nat.add (Nat.mul lvl.sD (Nat.sub blk firstBlock)) (Nat.add t 1)) lvl.sD =
      Nat.sub blk firstBlock := by
    change (lvl.sD * (blk - firstBlock) + (t + 1)) / lvl.sD = blk - firstBlock
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht_lt, Nat.zero_add]
  have hmNum_eq : mNumSubF lvl.sD (Nat.add (Nat.mul lvl.sD (Nat.sub blk firstBlock)) (Nat.add t 1)) =
      Nat.add (Nat.add (Nat.mul (Nat.mul lvl.sD lvl.sD) (mSegC0F (mSegOfF (Nat.sub blk firstBlock))))
        (Nat.mul (Nat.mul lvl.sD (mSegC1F (mSegOfF (Nat.sub blk firstBlock))))
          (Nat.sub (Nat.add (Nat.mul lvl.sD (Nat.sub blk firstBlock)) (Nat.add t 1))
            (Nat.mul lvl.sD (Nat.shiftLeft (mSegOfF (Nat.sub blk firstBlock)) 9)))))
        (Nat.mul (Nat.mul (mSegC2F (mSegOfF (Nat.sub blk firstBlock)))
          (Nat.sub (Nat.add (Nat.mul lvl.sD (Nat.sub blk firstBlock)) (Nat.add t 1))
            (Nat.mul lvl.sD (Nat.shiftLeft (mSegOfF (Nat.sub blk firstBlock)) 9))))
          (Nat.sub (Nat.add (Nat.mul lvl.sD (Nat.sub blk firstBlock)) (Nat.add t 1))
            (Nat.mul lvl.sD (Nat.shiftLeft (mSegOfF (Nat.sub blk firstBlock)) 9)))) := by
    unfold mNumSubF; rw [hjj_div]
  let jBlk := Nat.sub blk firstBlock
  let jj := Nat.add (Nat.mul lvl.sD jBlk) (Nat.add t 1)
  let u := Nat.sub jj (Nat.mul lvl.sD (Nat.shiftLeft (mSegOfF jBlk) 9))
  let mNumS := Nat.add (Nat.add (Nat.mul (Nat.mul lvl.sD lvl.sD) (mSegC0F (mSegOfF jBlk)))
    (Nat.mul (Nat.mul lvl.sD (mSegC1F (mSegOfF jBlk))) u))
    (Nat.mul (Nat.mul (mSegC2F (mSegOfF jBlk)) u) u)
  let num28 := Nat.shiftLeft (Nat.add (Nat.mul (knotSub lvl.sD jj) lvl.mDS) mNumS) 28
  have hsp_eq : getSubPhi sc.phi
      ⟨Bool.rec (0, 0, false) (mkSubBound num28 (Nat.mul 2 lvl.mDS) (Nat.shiftLeft (evalBudVal nb.b2 jBlk) 28)) lvl.need2,
       Bool.rec (0, 0, false) (mkSubBound num28 (Nat.mul 4 lvl.mDS) (Nat.shiftLeft (evalBudVal nb.b4 jBlk) 28)) lvl.need4,
       Bool.rec (0, 0, false) (mkSubBound num28 (Nat.mul 6 lvl.mDS) (Nat.shiftLeft (evalBudVal nb.b6 jBlk) 28)) lvl.need6,
       Bool.rec (0, 0, false) (mkSubBound num28 (Nat.mul 8 lvl.mDS) (Nat.shiftLeft (evalBudVal nb.b8 jBlk) 28)) lvl.need8⟩ =
      ((ryBounds64 tbl64 lvl.sD jj sc.phi).1,
       (ryBounds64 tbl64 lvl.sD jj sc.phi).2,
       Nat.blt (ryBounds64 tbl64 lvl.sD jj sc.phi).2 (Nat.shiftLeft 1 63)) := by
    rcases hphiNeed with (((⟨hp, hn⟩ | ⟨hp, hn⟩) | ⟨hp, hn⟩) | ⟨hp, hn⟩) <;>
      (rw [hp, hn]
       dsimp only [getSubPhi, jBlk, jj, u, mNumS, num28]
       unfold mkSubBound ryBounds64
       simp only [forceNat_eq, evalBudVal_eq e2, evalBudVal_eq e4, evalBudVal_eq e6, evalBudVal_eq e8,
         hjj_div, hmNum_eq, hmDS])
  unfold checkOneSubModFast
  rw [hsp_eq, checkOneSubMod64F_eq_ite]
  dsimp only
  simp only [forceNat_eq, fold64Fast_eq rfl hmod64]
  cases Nat.blt _ (Nat.shiftLeft 1 63) <;> cases sc.isComb <;> rfl

set_option maxRecDepth 65536 in
theorem evalSubLevelLoop_iff {fc : RYFastCtx} {pc : RYPreCtx} {zc : RYZoneFastCfg}
    (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    (hmax : zc.maxDLog = 2 ∨ zc.maxDLog = 3 ∨ zc.maxDLog = 4)
    (hK4 : zc.crtK4 = pow2Val 53248 % zc.crtL)
    (hK8 : zc.crtK8 = pow2Val 106496 % zc.crtL)
    (hK16 : zc.crtK16 = pow2Val 212992 % zc.crtL)
    {tbl64 : ℕ} (hnb : nmBudsOk tbl64 zc.nmBuds = true)
    {lvl : SubLevelFast} (hlvl : subLevelFastOk zc lvl = true)
    (blk p1 p5 : ℕ) :
    let jBlk := Nat.sub blk firstBlock
    let sSeg := mSegOfF jBlk
    let sShift9 := Nat.shiftLeft sSeg 9
    let sD2_c0 := Nat.mul (Nat.mul lvl.sD lvl.sD) (mSegC0F sSeg)
    let sD_c1 := Nat.mul lvl.sD (mSegC1F sSeg)
    let c2 := mSegC2F sSeg
    let bSc2 := Nat.shiftLeft (evalBudVal zc.nmBuds.b2 jBlk) 28
    let bSc4 := Nat.shiftLeft (evalBudVal zc.nmBuds.b4 jBlk) 28
    let bSc6 := Nat.shiftLeft (evalBudVal zc.nmBuds.b6 jBlk) 28
    let bSc8 := Nat.shiftLeft (evalBudVal zc.nmBuds.b8 jBlk) 28
    let res1 := buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p1
    let res5 := buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p5
    ∀ (fuel t : ℕ) (stList : List (SubGroupFast × SubAcc4)),
      t + fuel + 1 = lvl.sD →
      (∀ e ∈ stList, subGroupFastOk zc lvl e.1 = true) →
      (evalSubLevelLoop fc lvl blk jBlk sShift9 sD2_c0 sD_c1 c2 bSc2 bSc4 bSc6 bSc8 res1 res5 fuel t stList = true ↔
        ∀ e ∈ stList,
          runSgCount tbl64 e.1.sg blk p1 p5 fuel t e.2.lo1 e.2.hi1 e.2.lo5 e.2.hi5 (fun _ _ _ _ ok => ok) = true) := by
  dsimp only
  have hlvl_copy := hlvl
  unfold subLevelFastOk at hlvl
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hlvl
  obtain ⟨⟨⟨⟨⟨hd1, hdMax⟩, hsD_eq⟩, hstep_eq⟩, hmDS_eq⟩, _⟩ := hlvl
  rw [shiftLeft_one_eq] at hsD_eq
  intro fuel; induction fuel with
  | zero =>
    intro t stList _ _
    unfold evalSubLevelLoop runSgCount
    simp
  | succ fuel ih =>
    intro t stList htf hstOk
    have ht_lt : t + 1 < lvl.sD := by omega
    have ht_pow : t + 1 < 2 ^ lvl.dLog := by rw [← hsD_eq]; exact ht_lt
    have hr1_eq : crtGet lvl.dLog t (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p1) =
        subLeafChunk (13 * lvl.step) t p1 % zc.crtL := by
      rw [hstep_eq]; change crtGet _ _ _ = subLeafChunk (13 * (65536 / lvl.sD)) t p1 % zc.crtL
      rw [hsD_eq]; exact crtGet_eq_mod hfc hmax hd1 hdMax ht_pow hK4 hK8 hK16
    have hr5_eq : crtGet lvl.dLog t (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p5) =
        subLeafChunk (13 * lvl.step) t p5 % zc.crtL := by
      rw [hstep_eq]; change crtGet _ _ _ = subLeafChunk (13 * (65536 / lvl.sD)) t p5 % zc.crtL
      rw [hsD_eq]; exact crtGet_eq_mod hfc hmax hd1 hdMax ht_pow hK4 hK8 hK16
    let stepNext (e : SubGroupFast × SubAcc4) : SubAcc4 × Bool :=
      let sg := e.1.sg
      let step := Nat.div 65536 sg.g.sD
      let k0 := Nat.add (Nat.mul blk 65536) (Nat.mul t step)
      let a := Nat.add (Nat.mul 6 k0) 1
      let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0 step) 1)) 5
      let sh := Nat.mod k0 sg.g.H
      let u1 := subLeafChunk (13 * step) t p1
      let u5 := subLeafChunk (13 * step) t p5
      let c1 := expand13to64 masks13to64_16 (rotW 13 sg.g.H sg.m13 (Nat.mod u1 sg.m13) sh)
      let c5 := expand13to64 masks13to64_16 (rotW 13 sg.g.H sg.m13 (Nat.mod u5 sg.m13) sh)
      let llo := ryLogLo a
      let lhi := ryLogHi b
      let lo1' := Nat.add e.2.lo1 (Nat.mul c1 llo)
      let hi1' := Nat.add e.2.hi1 (Nat.mul c1 lhi)
      let lo5' := Nat.add e.2.lo5 (Nat.mul c5 llo)
      let hi5' := Nat.add e.2.hi5 (Nat.mul c5 lhi)
      let jj := Nat.add (Nat.mul sg.g.sD (Nat.sub blk firstBlock)) (Nat.add t 1)
      let ok := sg.checks.all (checkOneSubMod64F tbl64 sg.g.sD jj lo1' hi1' lo5' hi5')
      (⟨lo1', hi1', lo5', hi5'⟩, ok)
    let jBlk := Nat.sub blk firstBlock
    let sSeg := mSegOfF jBlk
    let sShift9 := Nat.shiftLeft sSeg 9
    let sD2_c0 := Nat.mul (Nat.mul lvl.sD lvl.sD) (mSegC0F sSeg)
    let sD_c1 := Nat.mul lvl.sD (mSegC1F sSeg)
    let c2 := mSegC2F sSeg
    let bSc2 := Nat.shiftLeft (evalBudVal zc.nmBuds.b2 jBlk) 28
    let bSc4 := Nat.shiftLeft (evalBudVal zc.nmBuds.b4 jBlk) 28
    let bSc6 := Nat.shiftLeft (evalBudVal zc.nmBuds.b6 jBlk) 28
    let bSc8 := Nat.shiftLeft (evalBudVal zc.nmBuds.b8 jBlk) 28
    let k0L := Nat.add (Nat.mul blk 65536) (Nat.mul t lvl.step)
    let aL := Nat.add (Nat.mul 6 k0L) 1
    let bL := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0L lvl.step) 1)) 5
    let r1L := crtGet lvl.dLog t (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p1)
    let r5L := crtGet lvl.dLog t (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p5)
    let jjL := Nat.add (Nat.mul lvl.sD jBlk) (Nat.add t 1)
    let uL := Nat.sub jjL (Nat.mul lvl.sD sShift9)
    let mNumSL := Nat.add (Nat.add sD2_c0 (Nat.mul sD_c1 uL)) (Nat.mul (Nat.mul c2 uL) uL)
    let num28L := Nat.shiftLeft (Nat.add (Nat.mul (knotSub lvl.sD jjL) lvl.mDS) mNumSL) 28
    let spL : SubPhi4 :=
      ⟨Bool.rec (0, 0, false) (mkSubBound num28L (Nat.mul 2 lvl.mDS) bSc2) lvl.need2,
       Bool.rec (0, 0, false) (mkSubBound num28L (Nat.mul 4 lvl.mDS) bSc4) lvl.need4,
       Bool.rec (0, 0, false) (mkSubBound num28L (Nat.mul 6 lvl.mDS) bSc6) lvl.need6,
       Bool.rec (0, 0, false) (mkSubBound num28L (Nat.mul 8 lvl.mDS) bSc8) lvl.need8⟩
    have hstep_list : ∀ (xs : List (SubGroupFast × SubAcc4)),
        (∀ e ∈ xs, subGroupFastOk zc lvl e.1 = true) →
        stepSubGroupList fc spL k0L r1L r5L (ryLogLo aL) (ryLogHi bL) xs =
          if xs.all (fun e => (stepNext e).2) then
            some (xs.map (fun e => (e.1, (stepNext e).1)))
          else none := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons hd tl ihL =>
        intro hxsOk
        rcases hd with ⟨gf, acc⟩
        have hgfOk := hxsOk (gf, acc) (List.mem_cons_self ..)
        unfold subGroupFastOk at hgfOk
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hgfOk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgdLog, hgsD⟩, hgH0⟩, hgH16⟩, hm13_eq⟩, hcrt_dvd⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hshZ_raw⟩, hchecksOk⟩ := hgfOk
        have hshZ : gf.shAlwaysZero = false ∨ (Nat.mod 65536 gf.sg.g.H = 0 ∧ Nat.mod lvl.step gf.sg.g.H = 0) := by
          simpa only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] using hshZ_raw
        rw [two_pow_sub_one_eq, nat_mul_eq] at hm13_eq
        have hstep_g : Nat.div 65536 gf.sg.g.sD = lvl.step := by rw [hgsD, hstep_eq]
        have hm13_pos : 0 < gf.sg.m13 := by
          rw [hm13_eq]; have : 2 ^ 1 ≤ 2 ^ (13 * gf.sg.g.H) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdvd_m13 : gf.sg.m13 ∣ zc.crtL := Nat.dvd_of_mod_eq_zero hcrt_dvd
        have hu1_eq : Nat.mod r1L gf.sg.m13 = Nat.mod (subLeafChunk (13 * Nat.div 65536 gf.sg.g.sD) t p1) gf.sg.m13 := by
          dsimp only [r1L]; rw [hr1_eq, hstep_g]; exact Nat.mod_mod_of_dvd _ hdvd_m13
        have hu5_eq : Nat.mod r5L gf.sg.m13 = Nat.mod (subLeafChunk (13 * Nat.div 65536 gf.sg.g.sD) t p5) gf.sg.m13 := by
          dsimp only [r5L]; rw [hr5_eq, hstep_g]; exact Nat.mod_mod_of_dvd _ hdvd_m13
        have hv_eq (u : ℕ) (hu : u = u % gf.sg.m13) :
            Bool.rec (rotW13ZeroSkip gf.sg.g.H gf.sg.m13 u (Nat.mod k0L gf.sg.g.H)) u gf.shAlwaysZero =
              rotW 13 gf.sg.g.H gf.sg.m13 u (Nat.mod k0L gf.sg.g.H) := by
          have hu_lt : u < 2 ^ (13 * gf.sg.g.H) := by
            rw [hu]; exact (Nat.mod_lt u hm13_pos).trans_le (by rw [hm13_eq]; omega)
          cases hsz : gf.shAlwaysZero with
          | false =>
            dsimp only; rw [hu]; exact rotW13ZeroSkip_mod_eq hgH0 hm13_eq
          | true =>
            dsimp only
            rcases hshZ with hne | ⟨h65_0, hst_0⟩
            · rw [hsz] at hne; cases hne
            · have hk0_0 : Nat.mod k0L gf.sg.g.H = 0 := by
                change (blk * 65536 + t * lvl.step) % gf.sg.g.H = 0
                change 65536 % gf.sg.g.H = 0 at h65_0
                change lvl.step % gf.sg.g.H = 0 at hst_0
                rw [Nat.add_mod, Nat.mul_mod, h65_0, Nat.mul_zero, Nat.zero_mod,
                    Nat.mul_mod t, hst_0, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.zero_mod]
              rw [hk0_0]; exact (rotW_zero_of_lt hm13_eq hu_lt).symm
        have hv1 := hv_eq (Nat.mod r1L gf.sg.m13) (Nat.mod_mod _ _).symm
        have hv5 := hv_eq (Nat.mod r5L gf.sg.m13) (Nat.mod_mod _ _).symm
        have hc1_eq : expand13to64Dispatch fc gf.sg.g.H
            (Bool.rec (rotW13ZeroSkip gf.sg.g.H gf.sg.m13 (Nat.mod r1L gf.sg.m13) (Nat.mod k0L gf.sg.g.H)) (Nat.mod r1L gf.sg.m13) gf.shAlwaysZero) =
            expand13to64 masks13to64_16 (rotW 13 gf.sg.g.H gf.sg.m13
              (Nat.mod (subLeafChunk (13 * Nat.div 65536 gf.sg.g.sD) t p1) gf.sg.m13)
              (Nat.mod (Nat.add (Nat.mul blk 65536) (Nat.mul t (Nat.div 65536 gf.sg.g.sD))) gf.sg.g.H)) := by
          rw [hv1]
          have hrot_lt : rotW 13 gf.sg.g.H gf.sg.m13 (Nat.mod r1L gf.sg.m13) (Nat.mod k0L gf.sg.g.H) < 2 ^ (13 * gf.sg.g.H) :=
            rotW13_lt_two_pow hgH0 hm13_eq ((Nat.mod_lt _ hm13_pos).trans_le (by rw [hm13_eq]; omega))
          rw [expand13to64Dispatch_eq hfc hpc hrot_lt, hu1_eq]
          dsimp only [k0L]; rw [hstep_g]
        have hc5_eq : expand13to64Dispatch fc gf.sg.g.H
            (Bool.rec (rotW13ZeroSkip gf.sg.g.H gf.sg.m13 (Nat.mod r5L gf.sg.m13) (Nat.mod k0L gf.sg.g.H)) (Nat.mod r5L gf.sg.m13) gf.shAlwaysZero) =
            expand13to64 masks13to64_16 (rotW 13 gf.sg.g.H gf.sg.m13
              (Nat.mod (subLeafChunk (13 * Nat.div 65536 gf.sg.g.sD) t p5) gf.sg.m13)
              (Nat.mod (Nat.add (Nat.mul blk 65536) (Nat.mul t (Nat.div 65536 gf.sg.g.sD))) gf.sg.g.H)) := by
          rw [hv5]
          have hrot_lt : rotW 13 gf.sg.g.H gf.sg.m13 (Nat.mod r5L gf.sg.m13) (Nat.mod k0L gf.sg.g.H) < 2 ^ (13 * gf.sg.g.H) :=
            rotW13_lt_two_pow hgH0 hm13_eq ((Nat.mod_lt _ hm13_pos).trans_le (by rw [hm13_eq]; omega))
          rw [expand13to64Dispatch_eq hfc hpc hrot_lt, hu5_eq]
          dsimp only [k0L]; rw [hstep_g]
        unfold stepSubGroupList
        simp only [forceNat_eq, hc1_eq, hc5_eq]
        have ha_eq : aL = Nat.add (Nat.mul 6 (Nat.add (Nat.mul blk 65536) (Nat.mul t (Nat.div 65536 gf.sg.g.sD)))) 1 := by
          dsimp only [aL, k0L]; rw [hstep_g]
        have hb_eq : bL = Nat.add (Nat.mul 6 (Nat.sub (Nat.add (Nat.add (Nat.mul blk 65536) (Nat.mul t (Nat.div 65536 gf.sg.g.sD))) (Nat.div 65536 gf.sg.g.sD)) 1)) 5 := by
          dsimp only [bL, k0L]; rw [hstep_g]
        rw [ha_eq, hb_eq]
        set lo1' := (stepNext (gf, acc)).1.lo1
        set hi1' := (stepNext (gf, acc)).1.hi1
        set lo5' := (stepNext (gf, acc)).1.lo5
        set hi5' := (stepNext (gf, acc)).1.hi5
        have hchk_all : gf.sg.checks.all (checkOneSubModFast spL lo1' hi1' lo5' hi5') =
            (stepNext (gf, acc)).2 := by
          change gf.sg.checks.all (checkOneSubModFast spL lo1' hi1' lo5' hi5') =
            gf.sg.checks.all (checkOneSubMod64F tbl64 gf.sg.g.sD (Nat.add (Nat.mul gf.sg.g.sD jBlk) (Nat.add t 1)) lo1' hi1' lo5' hi5')
          rw [hgsD]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          have h1 : ∀ sc ∈ gf.sg.checks,
              checkOneSubModFast spL lo1' hi1' lo5' hi5' sc =
                checkOneSubMod64F tbl64 lvl.sD (Nat.add (Nat.mul lvl.sD jBlk) (Nat.add t 1)) lo1' hi1' lo5' hi5' sc :=
            fun sc hsc => checkOneSubModFast_eq hnb hmDS_eq ht_lt (List.all_eq_true.mp hchecksOk sc hsc) lo1' hi1' lo5' hi5'
          exact ⟨fun h sc hsc => h1 sc hsc ▸ h sc hsc, fun h sc hsc => (h1 sc hsc).symm ▸ h sc hsc⟩
        change Bool.rec (motive := fun _ => Option (List (SubGroupFast × SubAcc4))) none
          (match stepSubGroupList fc spL k0L r1L r5L (ryLogLo _) (ryLogHi _) tl with
           | none => none
           | some tl' => some ((gf, ⟨lo1', hi1', lo5', hi5'⟩) :: tl'))
          (gf.sg.checks.all (checkOneSubModFast spL lo1' hi1' lo5' hi5')) = _
        rw [hchk_all, ← ha_eq, ← hb_eq,
            ihL (fun e he => hxsOk e (List.mem_cons_of_mem _ he))]
        simp only [List.all_cons, List.map_cons]
        cases (stepNext (gf, acc)).2 <;> cases tl.all (fun e => (stepNext e).2) <;> rfl
    unfold evalSubLevelLoop
    simp only [forceNat_eq]
    change (match stepSubGroupList fc spL k0L r1L r5L (ryLogLo aL) (ryLogHi bL) stList with
      | none => false
      | some stList' => evalSubLevelLoop fc lvl blk jBlk sShift9 sD2_c0 sD_c1 c2 bSc2 bSc4 bSc6 bSc8
          (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p1)
          (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p5) fuel (Nat.add t 1) stList') = true ↔ _
    rw [hstep_list stList hstOk]
    have hrun_one : ∀ e ∈ stList,
        runSgCount tbl64 e.1.sg blk p1 p5 (fuel + 1) t e.2.lo1 e.2.hi1 e.2.lo5 e.2.hi5 (fun _ _ _ _ ok => ok) =
          ((stepNext e).2 &&
            runSgCount tbl64 e.1.sg blk p1 p5 fuel (t + 1)
              (stepNext e).1.lo1 (stepNext e).1.hi1 (stepNext e).1.lo5 (stepNext e).1.hi5 (fun _ _ _ _ ok => ok)) := by
      intro e he
      have hgfOk := hstOk e he
      unfold subGroupFastOk at hgfOk
      simp only [Bool.and_eq_true, Nat.beq_eq] at hgfOk
      have hgsD : e.1.sg.g.sD = lvl.sD := by tauto
      have hne : Nat.beq (Nat.add t 1) e.1.sg.g.sD = false :=
        Bool.eq_false_iff.mpr fun h => by
          have h1 : t + 1 = e.1.sg.g.sD := Nat.beq_eq.mp h
          omega
      rw [runSgCount_succ, hne]
      dsimp only [stepNext]
      cases e.1.sg.checks.all _ <;> rfl
    by_cases hall1 : stList.all (fun e => (stepNext e).2) = true
    · rw [ite_eq_left hall1]; dsimp only
      rw [ih (t + 1) (stList.map (fun e => (e.1, (stepNext e).1))) (by omega)
        (fun e' he' => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; exact hstOk e he)]
      have hall1' := List.all_eq_true.mp hall1
      constructor
      · intro h2 e he
        rw [hrun_one e he, hall1' e he, Bool.true_and]
        exact h2 (e.1, (stepNext e).1) (List.mem_map_of_mem he)
      · intro h e' he'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
        have heAll := h e he
        rw [hrun_one e he, Bool.and_eq_true] at heAll
        exact heAll.2
    · rw [ite_eq_right hall1]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      apply hall1
      apply List.all_eq_true.mpr
      intro e he
      have heAll := hall e he
      rw [hrun_one e he, Bool.and_eq_true] at heAll
      exact heAll.1

set_option maxRecDepth 65536 in
theorem checkSubKnots64Fast_eq {zc : RYZoneFastCfg} {cfg : RYZoneCfg}
    {fc : RYFastCtx} {pc : RYPreCtx} {sgs : List SubGroupPre}
    (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    (hzcOk : zoneFastCfgOk zc cfg pc sgs = true)
    (blk : ℕ) (s : SuperState) (p1 p5 : ℕ) :
    checkSubKnots64Fast zc fc blk s p1 p5 =
      checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s p1 p5 := by
  have hm16 : pc.m16 = masks13to64_16 := by rw [hpc]; rfl
  rw [hm16]
  unfold zoneFastCfgOk at hzcOk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at hzcOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htbl⟩, _⟩, hbin16⟩, hmax⟩, hK4_sq⟩, hK8_sq⟩, hK16_sq⟩, _⟩, hnbOk⟩, hlvlsOk⟩, hsgsSet⟩ := hzcOk
  have hK4 : zc.crtK4 = pow2Val 53248 % zc.crtL := by
    rw [hK4_sq]
    have h8192 : (8192 : ℕ) % zc.crtL = pow2Val 13 % zc.crtL := by rw [pow2Val_def]; rfl
    rw [sqModN_eq zc.crtL 12 13 8192 h8192, show 13 * 2 ^ 12 = 53248 by decide]
  have hK8 : zc.crtK8 = pow2Val 106496 % zc.crtL := by
    rw [hK8_sq]; change (zc.crtK4 * zc.crtK4) % zc.crtL = pow2Val 106496 % zc.crtL
    rw [Nat.mul_mod, hK4, Nat.mod_mod, ← Nat.mul_mod, pow2Val_add, show 53248 + 53248 = 106496 by decide]
  have hK16 : zc.crtK16 = pow2Val 212992 % zc.crtL := by
    rw [hK16_sq]; change (zc.crtK8 * zc.crtK8) % zc.crtL = pow2Val 212992 % zc.crtL
    rw [Nat.mul_mod, hK8, Nat.mod_mod, ← Nat.mul_mod, pow2Val_add, show 106496 + 106496 = 212992 by decide]
  let initRef (sg : SubGroupPre) : SubAcc4 :=
    let g := sg.g
    if cfg.bin16Only then
      let b16Lo := Nat.shiftRight s.lo 165888
      let b16Hi := Nat.shiftRight s.hi 165888
      ⟨fold64 g.H g.mInit (Nat.land (Nat.shiftRight b16Lo (Nat.mul 64 g.off1)) sg.maskHp),
       fold64 g.H g.mInit (Nat.land (Nat.shiftRight b16Hi (Nat.mul 64 g.off1)) sg.maskHp),
       fold64 g.H g.mInit (Nat.land (Nat.shiftRight b16Lo (Nat.mul 64 g.off5)) sg.maskHp),
       fold64 g.H g.mInit (Nat.land (Nat.shiftRight b16Hi (Nat.mul 64 g.off5)) sg.maskHp)⟩
    else
      ⟨fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo g.bin1) (Nat.mul 64 g.off1)) sg.maskHp),
       fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi g.bin1) (Nat.mul 64 g.off1)) sg.maskHp),
       fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo g.bin5) (Nat.mul 64 g.off5)) sg.maskHp),
       fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)⟩
  let runOneRef (sg : SubGroupPre) : Bool :=
    let a0 := initRef sg
    walkSubDirect64 cfg.tbl64 masks13to64_16 sg blk sg.g.dLog 0 p1 p5 a0.lo1 a0.hi1 a0.lo5 a0.hi5 (fun _ _ _ _ ok => ok)
  have hrhs : checkSubKnots64F cfg.tbl64 cfg.bin16Only masks13to64_16 sgs blk s p1 p5 =
      sgs.all runOneRef := by
    unfold checkSubKnots64F
    cases hbo : cfg.bin16Only with
    | false =>
      dsimp only
      rw [withBins8to16_eq_split, withBins8to16_eq_split]
      apply congrArg; funext sg
      dsimp only [runOneRef, initRef]
      rw [hbo]; simp only [Bool.false_eq_true, ite_false, forceNat_eq]
    | true =>
      dsimp only; simp only [forceNat_eq]
      apply congrArg; funext sg
      dsimp only [runOneRef, initRef]
      rw [hbo]; simp only [ite_true]
  rw [hrhs, ← listSetEqBy_all subGroupPreEq_iff hsgsSet runOneRef, list_all_flatMap]
  unfold checkSubKnots64Fast
  simp only [forceNat_eq, hbin16]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.all_map]
  have hlvl_iff : ∀ lvl ∈ zc.subLevels,
      evalSubLevelFast fc blk (Nat.sub blk firstBlock) (Nat.shiftLeft (mSegOfF (Nat.sub blk firstBlock)) 9)
        (mSegC0F (mSegOfF (Nat.sub blk firstBlock)))
        (mSegC1F (mSegOfF (Nat.sub blk firstBlock)))
        (mSegC2F (mSegOfF (Nat.sub blk firstBlock)))
        (Nat.shiftLeft (evalBudVal zc.nmBuds.b2 (Nat.sub blk firstBlock)) 28)
        (Nat.shiftLeft (evalBudVal zc.nmBuds.b4 (Nat.sub blk firstBlock)) 28)
        (Nat.shiftLeft (evalBudVal zc.nmBuds.b6 (Nat.sub blk firstBlock)) 28)
        (Nat.shiftLeft (evalBudVal zc.nmBuds.b8 (Nat.sub blk firstBlock)) 28)
        (Nat.shiftRight s.lo 165888)
        (Bool.rec (Nat.shiftRight s.lo 82944) 0 cfg.bin16Only)
        (Nat.shiftRight s.hi 165888)
        (Bool.rec (Nat.shiftRight s.hi 82944) 0 cfg.bin16Only)
        (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p1)
        (buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p5) lvl = true ↔
      ∀ gf ∈ lvl.groups, runOneRef gf.sg = true := by
    intro lvl hlvl
    have hlvlOk := List.all_eq_true.mp hlvlsOk lvl hlvl
    have hlvlOk_copy := hlvlOk
    unfold subLevelFastOk at hlvlOk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hlvlOk
    obtain ⟨⟨⟨⟨⟨hd1, _⟩, hsD_eq⟩, _⟩, _⟩, hgsOk⟩ := hlvlOk
    rw [shiftLeft_one_eq] at hsD_eq
    have hsD_pos : 0 < lvl.sD := by rw [hsD_eq]; exact Nat.two_pow_pos _
    unfold evalSubLevelFast
    simp only [forceNat_eq]
    have hinit_eq : ∀ gf ∈ lvl.groups,
        initSubGroupAcc (Nat.shiftRight s.lo 165888) (Bool.rec (Nat.shiftRight s.lo 82944) 0 cfg.bin16Only)
          (Nat.shiftRight s.hi 165888) (Bool.rec (Nat.shiftRight s.hi 82944) 0 cfg.bin16Only) gf =
        (gf, initRef gf.sg) := by
      intro gf hgf
      have hgfOk := List.all_eq_true.mp hgsOk gf hgf
      unfold subGroupFastOk at hgfOk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, beq_iff_eq, nat_add_eq] at hgfOk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hfb⟩, hfm⟩, hmaskHp⟩, hmInit1⟩, hb1_8⟩, hb1_16⟩, hoff1⟩, hb5_8⟩, hb5_16⟩, hoff5⟩, honly16⟩, hs1_1, hs1_2⟩, hs5_1, hs5_2⟩, _⟩, _⟩ := hgfOk
      unfold initSubGroupAcc
      simp only [forceNat_eq]
      have hraw :
          extractParentFast (Nat.shiftRight s.lo 165888) (Bool.rec (Nat.shiftRight s.lo 82944) 0 cfg.bin16Only) gf.bin1Is16 gf.sh1 gf.sg.maskHp =
            (if cfg.bin16Only then Nat.land (Nat.shiftRight (Nat.shiftRight s.lo 165888) (Nat.mul 64 gf.sg.g.off1)) gf.sg.maskHp
             else Nat.land (Nat.shiftRight (splitBins8to16 s.lo gf.sg.g.bin1) (Nat.mul 64 gf.sg.g.off1)) gf.sg.maskHp) ∧
          extractParentFast (Nat.shiftRight s.hi 165888) (Bool.rec (Nat.shiftRight s.hi 82944) 0 cfg.bin16Only) gf.bin1Is16 gf.sh1 gf.sg.maskHp =
            (if cfg.bin16Only then Nat.land (Nat.shiftRight (Nat.shiftRight s.hi 165888) (Nat.mul 64 gf.sg.g.off1)) gf.sg.maskHp
             else Nat.land (Nat.shiftRight (splitBins8to16 s.hi gf.sg.g.bin1) (Nat.mul 64 gf.sg.g.off1)) gf.sg.maskHp) ∧
          extractParentFast (Nat.shiftRight s.lo 165888) (Bool.rec (Nat.shiftRight s.lo 82944) 0 cfg.bin16Only) gf.bin5Is16 gf.sh5 gf.sg.maskHp =
            (if cfg.bin16Only then Nat.land (Nat.shiftRight (Nat.shiftRight s.lo 165888) (Nat.mul 64 gf.sg.g.off5)) gf.sg.maskHp
             else Nat.land (Nat.shiftRight (splitBins8to16 s.lo gf.sg.g.bin5) (Nat.mul 64 gf.sg.g.off5)) gf.sg.maskHp) ∧
          extractParentFast (Nat.shiftRight s.hi 165888) (Bool.rec (Nat.shiftRight s.hi 82944) 0 cfg.bin16Only) gf.bin5Is16 gf.sh5 gf.sg.maskHp =
            (if cfg.bin16Only then Nat.land (Nat.shiftRight (Nat.shiftRight s.hi 165888) (Nat.mul 64 gf.sg.g.off5)) gf.sg.maskHp
             else Nat.land (Nat.shiftRight (splitBins8to16 s.hi gf.sg.g.bin5) (Nat.mul 64 gf.sg.g.off5)) gf.sg.maskHp) := by
        cases hbo : cfg.bin16Only with
        | false =>
          dsimp only; simp only [Bool.false_eq_true, ite_false]
          rw [hs1_1, hs1_2, hs5_1, hs5_2, hmaskHp]
          exact ⟨extractParentFast_eq s.lo _ _ _ hb1_8 hb1_16 hoff1 _ (Or.inr rfl),
                 extractParentFast_eq s.hi _ _ _ hb1_8 hb1_16 hoff1 _ (Or.inr rfl),
                 extractParentFast_eq s.lo _ _ _ hb5_8 hb5_16 hoff5 _ (Or.inr rfl),
                 extractParentFast_eq s.hi _ _ _ hb5_8 hb5_16 hoff5 _ (Or.inr rfl)⟩
        | true =>
          rcases honly16 with hne | ⟨his16_1, his16_5⟩
          · rw [hbin16, hbo] at hne; cases hne
          · simp only [ite_true]
            rw [hs1_1, hs1_2, hs5_1, hs5_2, his16_1, his16_5]
            unfold binLocalShift extractParentFast
            exact ⟨rfl, rfl, rfl, rfl⟩
      rw [hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2]
      have hfold_init (raw16 rawSp : ℕ) :
          (if Nat.beq gf.sg.g.mInit 1 then
            (if cfg.bin16Only then Nat.land raw16 gf.sg.maskHp else Nat.land rawSp gf.sg.maskHp)
           else fold64Fast gf.foldBits gf.foldMask gf.sg.g.mInit
            (if cfg.bin16Only then Nat.land raw16 gf.sg.maskHp else Nat.land rawSp gf.sg.maskHp)) =
          (if cfg.bin16Only then fold64 gf.sg.g.H gf.sg.g.mInit (Nat.land raw16 gf.sg.maskHp)
           else fold64 gf.sg.g.H gf.sg.g.mInit (Nat.land rawSp gf.sg.maskHp)) := by
        cases hmi : Nat.beq gf.sg.g.mInit 1 with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [fold64Fast_eq hfb hfm]
          cases cfg.bin16Only <;> rfl
        | true =>
          simp only [ite_true]
          have hm1 : gf.sg.g.mInit = 1 := Nat.beq_eq.mp hmi
          rcases hmInit1 with hne | hHpEq
          · rw [hmi] at hne; cases hne
          · rw [hm1]
            have hmH : gf.sg.maskHp = Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 gf.sg.g.H)) 1 := by
              rw [hmaskHp, hHpEq]
            cases cfg.bin16Only with
            | false => simp only [Bool.false_eq_true, ite_false]; exact fold64_one_of_masked hmH
            | true => simp only [ite_true]; exact fold64_one_of_masked hmH
      dsimp only [initRef]
      cases hmi : Nat.beq gf.sg.g.mInit 1 with
      | true =>
        simp only [ite_true]
        have h1 := hfold_init (Nat.shiftRight (Nat.shiftRight s.lo 165888) (Nat.mul 64 gf.sg.g.off1))
          (Nat.shiftRight (splitBins8to16 s.lo gf.sg.g.bin1) (Nat.mul 64 gf.sg.g.off1))
        have h2 := hfold_init (Nat.shiftRight (Nat.shiftRight s.hi 165888) (Nat.mul 64 gf.sg.g.off1))
          (Nat.shiftRight (splitBins8to16 s.hi gf.sg.g.bin1) (Nat.mul 64 gf.sg.g.off1))
        have h3 := hfold_init (Nat.shiftRight (Nat.shiftRight s.lo 165888) (Nat.mul 64 gf.sg.g.off5))
          (Nat.shiftRight (splitBins8to16 s.lo gf.sg.g.bin5) (Nat.mul 64 gf.sg.g.off5))
        have h4 := hfold_init (Nat.shiftRight (Nat.shiftRight s.hi 165888) (Nat.mul 64 gf.sg.g.off5))
          (Nat.shiftRight (splitBins8to16 s.hi gf.sg.g.bin5) (Nat.mul 64 gf.sg.g.off5))
        rw [hmi] at h1 h2 h3 h4; simp only [ite_true] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        cases cfg.bin16Only <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h1 := hfold_init (Nat.shiftRight (Nat.shiftRight s.lo 165888) (Nat.mul 64 gf.sg.g.off1))
          (Nat.shiftRight (splitBins8to16 s.lo gf.sg.g.bin1) (Nat.mul 64 gf.sg.g.off1))
        have h2 := hfold_init (Nat.shiftRight (Nat.shiftRight s.hi 165888) (Nat.mul 64 gf.sg.g.off1))
          (Nat.shiftRight (splitBins8to16 s.hi gf.sg.g.bin1) (Nat.mul 64 gf.sg.g.off1))
        have h3 := hfold_init (Nat.shiftRight (Nat.shiftRight s.lo 165888) (Nat.mul 64 gf.sg.g.off5))
          (Nat.shiftRight (splitBins8to16 s.lo gf.sg.g.bin5) (Nat.mul 64 gf.sg.g.off5))
        have h4 := hfold_init (Nat.shiftRight (Nat.shiftRight s.hi 165888) (Nat.mul 64 gf.sg.g.off5))
          (Nat.shiftRight (splitBins8to16 s.hi gf.sg.g.bin5) (Nat.mul 64 gf.sg.g.off5))
        rw [hmi] at h1 h2 h3 h4; simp only [Bool.false_eq_true, ite_false] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        cases cfg.bin16Only <;> rfl
    have hmap_eq : lvl.groups.map (initSubGroupAcc (Nat.shiftRight s.lo 165888)
        (Bool.rec (Nat.shiftRight s.lo 82944) 0 cfg.bin16Only)
        (Nat.shiftRight s.hi 165888)
        (Bool.rec (Nat.shiftRight s.hi 82944) 0 cfg.bin16Only)) =
        lvl.groups.map (fun gf => (gf, initRef gf.sg)) :=
      List.map_congr_left hinit_eq
    rw [hmap_eq]
    have hmax' : zc.maxDLog = 2 ∨ zc.maxDLog = 3 ∨ zc.maxDLog = 4 := by tauto
    rw [evalSubLevelLoop_iff hfc hpc hmax' hK4 hK8 hK16 hnbOk hlvlOk_copy blk p1 p5
      (Nat.sub lvl.sD 1) 0 (lvl.groups.map (fun gf => (gf, initRef gf.sg)))
      (by change 0 + (lvl.sD - 1) + 1 = lvl.sD; omega)
      (fun e he => by obtain ⟨gf, hgf, rfl⟩ := List.mem_map.mp he; exact List.all_eq_true.mp hgsOk gf hgf)]
    have hwalk_eq : ∀ gf ∈ lvl.groups,
        runSgCount cfg.tbl64 gf.sg blk p1 p5 (Nat.sub lvl.sD 1) 0
          (initRef gf.sg).lo1 (initRef gf.sg).hi1 (initRef gf.sg).lo5 (initRef gf.sg).hi5
          (fun _ _ _ _ ok => ok) = runOneRef gf.sg := by
      intro gf hgf
      have hgfOk := List.all_eq_true.mp hgsOk gf hgf
      unfold subGroupFastOk at hgfOk
      simp only [Bool.and_eq_true, Nat.beq_eq] at hgfOk
      have hgdLog : gf.sg.g.dLog = lvl.dLog := by tauto
      have hgsD : gf.sg.g.sD = lvl.sD := by tauto
      dsimp only [runOneRef]
      have hw := walkSubDirect64_eq_runSgCount cfg.tbl64 gf.sg blk p1 p5 gf.sg.g.dLog 0 p1 p5
        (initRef gf.sg).lo1 (initRef gf.sg).hi1 (initRef gf.sg).lo5 (initRef gf.sg).hi5
        (fun _ _ _ _ ok => ok)
        (by rw [Nat.zero_mul, Nat.zero_add, hgdLog, ← hsD_eq, hgsD])
        (by rw [Nat.zero_mul, Nat.zero_add, hgdLog, ← hsD_eq, hgsD, ite_eq_right (Nat.lt_irrefl _), Nat.zero_mul]; rfl)
        (by rw [Nat.zero_mul, Nat.zero_add, hgdLog, ← hsD_eq, hgsD, ite_eq_right (Nat.lt_irrefl _), Nat.zero_mul]; rfl)
      rw [Nat.zero_mul] at hw
      rw [hw, hgdLog, ← hsD_eq]
      have hsplit : lvl.sD = Nat.sub lvl.sD 1 + 1 := by change lvl.sD = lvl.sD - 1 + 1; omega
      conv_rhs => rw [hsplit]
      rw [runSgCount_add cfg.tbl64 gf.sg blk p1 p5 (Nat.sub lvl.sD 1) 1 0
        (initRef gf.sg).lo1 (initRef gf.sg).hi1 (initRef gf.sg).lo5 (initRef gf.sg).hi5
        (fun _ _ _ _ ok => ok) (by rw [Nat.zero_add, hgsD]; change lvl.sD - 1 + 1 ≤ lvl.sD; omega)]
      apply congrArg; funext l1 h1 l5 h5 ok1
      rw [Nat.zero_add]
      unfold runSgCount
      have hlast : Nat.beq (Nat.add (Nat.sub lvl.sD 1) 1) gf.sg.g.sD = true :=
        Nat.beq_eq.mpr (by rw [hgsD]; change lvl.sD - 1 + 1 = lvl.sD; omega)
      rw [hlast]; cases ok1 <;> rfl
    constructor
    · intro h gf hgf
      rw [← hwalk_eq gf hgf]
      exact h (gf, initRef gf.sg) (List.mem_map_of_mem hgf)
    · intro h e he
      obtain ⟨gf, hgf, rfl⟩ := List.mem_map.mp he
      rw [hwalk_eq gf hgf]
      exact h gf hgf
  exact ⟨fun h lvl hlvl x hx => (hlvl_iff lvl hlvl).mp (h lvl hlvl) x hx,
         fun h lvl hlvl => (hlvl_iff lvl hlvl).mpr (h lvl hlvl)⟩

set_option maxRecDepth 65536 in
private theorem walkSuper64Fast_zero {α : Sort u} (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx)
    (sp16 : ℕ → ℕ) (blk c1 c5 : ℕ) (s : SuperState) (k : SuperState → Bool → α) :
    walkSuper64Fast zc fc pc sp16 0 blk c1 c5 s k =
      (let kStart := Nat.mul blk 65536
       forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
       forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
       forceNat (sp16 s1) fun p1 =>
       forceNat (sp16 s5) fun p5 =>
       let subOk := Bool.rec true (checkSubKnots64Fast zc fc blk s p1 p5) (Nat.ble firstBlock blk)
       Bool.rec
         (k s false)
         (v4_accumSuperPFast pc.ectx fc.frt pc.kctx.maskTop5 kStart 65536 p1 p5 s fun s' okAcc =>
           Bool.rec
             (k s' false)
             (let nextBlk := Nat.add blk 1
              Bool.rec
                (k s' true)
                (Bool.rec (k s' false) (k s' true)
                  (checkKnot64Fast zc fc pc.kctx (Nat.sub nextBlk firstBlock) s'))
                (Nat.ble firstBlock nextBlk))
             okAcc)
         subOk) := rfl

private theorem walkSuper64F_zero {α : Sort u} (cfg : RYZoneCfg) (pc : RYPreCtx) (sgs : List SubGroupPre)
    (sp16 : ℕ → ℕ) (blk c1 c5 : ℕ) (s : SuperState) (k : SuperState → Bool → α) :
    walkSuper64F cfg pc sgs sp16 0 blk c1 c5 s k =
      (let kStart := Nat.mul blk 65536
       forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
       forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
       forceNat (sp16 s1) fun p1 =>
       forceNat (sp16 s5) fun p5 =>
       let subOk := Bool.rec true (checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s p1 p5) (Nat.ble firstBlock blk)
       Bool.rec
         (k s false)
         (v4_accumSuperPF pc.ectx pc.rt pc.kctx.maskTop5 kStart 65536 p1 p5 s fun s' okAcc =>
           Bool.rec
             (k s' false)
             (let nextBlk := Nat.add blk 1
              Bool.rec
                (k s' true)
                (Bool.rec (k s' false) (k s' true)
                  (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub nextBlk firstBlock) s'))
                (Nat.ble firstBlock nextBlk))
             okAcc)
         subOk) := rfl

set_option maxRecDepth 65536 in
private theorem walkSuper64Fast_succ {α : Sort u} (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx)
    (sp16 : ℕ → ℕ) (d blk c1 c5 : ℕ) (s : SuperState) (k : SuperState → Bool → α) :
    walkSuper64Fast zc fc pc sp16 (d + 1) blk c1 c5 s k =
      (let half := Nat.shiftLeft 1 d
       let halfBits := Nat.mul half 65536
       forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
       forceNat (Nat.land c1 hMask) fun c1L =>
       forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
       forceNat (Nat.land c5 hMask) fun c5L =>
       forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
       brk (walkSuper64Fast zc fc pc sp16 d blk c1L c5L s fun s1 ok1 =>
         Bool.rec (k s1 false) (brk (walkSuper64Fast zc fc pc sp16 d (Nat.add blk half) c1R c5R s1 k)) ok1)) := rfl

private theorem walkSuper64F_succ {α : Sort u} (cfg : RYZoneCfg) (pc : RYPreCtx) (sgs : List SubGroupPre)
    (sp16 : ℕ → ℕ) (d blk c1 c5 : ℕ) (s : SuperState) (k : SuperState → Bool → α) :
    walkSuper64F cfg pc sgs sp16 (d + 1) blk c1 c5 s k =
      (let half := Nat.shiftLeft 1 d
       let halfBits := Nat.mul half 65536
       forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
       forceNat (Nat.land c1 hMask) fun c1L =>
       forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
       forceNat (Nat.land c5 hMask) fun c5L =>
       forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
       brk (walkSuper64F cfg pc sgs sp16 d blk c1L c5L s fun s1 ok1 =>
         Bool.rec (k s1 false) (brk (walkSuper64F cfg pc sgs sp16 d (Nat.add blk half) c1R c5R s1 k)) ok1)) := rfl

theorem walkSuper64Fast_eq {α : Sort u} {zc : RYZoneFastCfg} {cfg : RYZoneCfg}
    {fc : RYFastCtx} {pc : RYPreCtx} {sgs : List SubGroupPre}
    (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    (hfcOk : ryFastCtxOk fc pc = true) (hzcOk : zoneFastCfgOk zc cfg pc sgs = true)
    (sp16 : ℕ → ℕ) :
    ∀ (d blk c1 c5 : ℕ) (s : SuperState) (k : SuperState → Bool → α),
      walkSuper64Fast zc fc pc sp16 d blk c1 c5 s k =
        walkSuper64F cfg pc sgs sp16 d blk c1 c5 s k
  | 0, blk, c1, c5, s, k => by
    rw [walkSuper64Fast_zero, walkSuper64F_zero]
    dsimp only
    simp only [forceNat_eq]
    rw [checkSubKnots64Fast_eq hfc hpc hzcOk, v4_accumSuperPFast_eq hfc hpc]
    cases Bool.rec (motive := fun _ => Bool) true
      (checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s
        (sp16 (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)))
        (sp16 (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16))))
      (Nat.ble firstBlock blk) with
    | false => rfl
    | true =>
      dsimp only
      apply congrArg; funext s' okAcc
      cases okAcc with
      | false => rfl
      | true =>
        dsimp only
        rw [checkKnot64Fast_eq hfcOk hzcOk]
  | d + 1, blk, c1, c5, s, k => by
    rw [walkSuper64Fast_succ, walkSuper64F_succ]
    dsimp only
    simp only [forceNat_eq, brk_eq, walkSuper64Fast_eq hfc hpc hfcOk hzcOk sp16 d]

private theorem runSuperZoneMultiFast_succ {α : Sort u} (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx)
    (sp16 : ℕ → ℕ) (pats : List (ℕ × ℕ × ℕ × ℕ)) (m blk : ℕ) (s : SuperState) (k : SuperState → Bool → α) :
    runSuperZoneMultiFast zc fc pc sp16 pats (m + 1) blk s k =
      markFourPat2Branch 2097152 (Nat.mul blk 65536) pats fun c10 c11 c12 c13 c50 c51 c52 c53 =>
      walkSuper64Fast zc fc pc sp16 5 blk c10 c50 s fun s1 ok1 =>
      Bool.rec (k s1 false)
        (walkSuper64Fast zc fc pc sp16 5 (Nat.add blk 32) c11 c51 s1 fun s2 ok2 =>
         Bool.rec (k s2 false)
           (walkSuper64Fast zc fc pc sp16 5 (Nat.add blk 64) c12 c52 s2 fun s3 ok3 =>
            Bool.rec (k s3 false)
              (walkSuper64Fast zc fc pc sp16 5 (Nat.add blk 96) c13 c53 s3 fun s4 ok4 =>
               Bool.rec (k s4 false) (brk (runSuperZoneMultiFast zc fc pc sp16 pats m (Nat.add blk 128) s4 k)) ok4)
              ok3)
           ok2)
        ok1 := rfl

set_option maxRecDepth 65536 in
theorem checkSuperZoneNFast_sound (ht : LogTableOK)
    {cfg : RYZoneCfg} (hcfg : ryZoneCfgValid cfg = true)
    {fc : RYFastCtx} {pc : RYPreCtx} (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    (hfcOk : ryFastCtxOk fc pc = true)
    {sgs : List SubGroupPre} (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    {zc : RYZoneFastCfg} (hzcOk : zoneFastCfgOk zc cfg pc sgs = true)
    {n baseBlk : ℕ} {st dest : SuperState}
    (hLo : 1 ≤ baseBlk) (hHi : baseBlk + 128 * n ≤ lastBlock)
    (hInv : SuperSlotInv (baseBlk * 65536) st)
    (hok : checkSuperZoneNFast zc fc pc n baseBlk st dest = true) :
    SuperSlotInv ((baseBlk + 128 * n) * 65536) dest ∧ ClosedRYValid cfg baseBlk (baseBlk + 128 * n) := by
  have htbl : budTbl64Pos cfg.tbl64 = true := by
    unfold ryZoneCfgValid at hcfg; simp only [Bool.and_eq_true] at hcfg; exact hcfg.1.1.1
  have hkctx : pc.kctx = mkKnotZoneCtx := by rw [hpc]; rfl
  have hm5_eq : pc.kctx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : pc.kctx.h64_2754 = simdH64 2754 := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  unfold checkSuperZoneNFast at hok
  rw [checkKnot64Fast_eq hfcOk hzcOk, nat_sub_eq] at hok
  have hinit : ∀ j, baseBlk = firstBlock + j →
      (∀ q a : ℕ, IsIndepMod q → q.totient < 10 → a < q → a.Coprime q →
        |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
          ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ)) ∧
      ((j - cfg.jBaseSup) % cfg.kSupBig = 0 →
        ∀ q a : ℕ, IsIndepMod q → a < q → a.Coprime q →
          |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
            ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ)) := by
    intro j hbj
    have hfb : firstBlock ≤ baseBlk := by omega
    rw [Nat.ble_eq.mpr hfb] at hok; dsimp only at hok
    cases hkn : checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (baseBlk - firstBlock) st with
    | false => rw [hkn] at hok; cases hok
    | true =>
      have hj_eq : baseBlk - firstBlock = j := by omega
      rw [hj_eq, hkctx] at hkn
      have hK_eq : 6 * (baseBlk * 65536) = knot j := by
        rw [hbj]; unfold knot firstKnot knotStep; ring
      exact checkKnot64F_sound htbl hK_eq hInv hkn
  cases hinitB : Bool.rec (motive := fun _ => Bool) true
      (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (baseBlk - firstBlock) st)
      (Nat.ble firstBlock baseBlk) with
  | false => rw [hinitB] at hok; cases hok
  | true =>
    rw [hinitB] at hok; dsimp only at hok
    rw [withSeedsPat_eq] at hok
    set sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512 pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
    have hsp16 : ∀ x < 2 ^ 65536, sp16 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) x) c8_13) (mask8_13 16) := by
      intro x hx; dsimp only [sp16]; rw [hpc]; exact spread16_noC4k_eq hx
    have hloop : ∀ (pats : List (ℕ × ℕ × ℕ × ℕ)),
        (∀ (b0 : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
          markFourPat2Branch 2097152 b0 pats f = markFour2Branch 2097152 b0 seeds2160 f) →
        ∀ (m blk : ℕ) (s : SuperState),
          1 ≤ blk → blk + 128 * m ≤ lastBlock → SuperSlotInv (blk * 65536) s →
          ∀ (P : Bool → Prop) (k : SuperState → Bool → Bool),
            (∀ s' ok, (ok = true → SuperSlotInv ((blk + 128 * m) * 65536) s' ∧ StepRYValid cfg blk (blk + 128 * m)) → P (k s' ok)) →
            P (runSuperZoneMultiFast zc fc pc sp16 pats m blk s k) := by
      intro pats hpats m; induction m with
      | zero =>
        intro blk s _ _ hs P k hk
        exact hk s true fun _ => ⟨by simpa using hs,
          ⟨fun j h1 h2 => by omega, fun b h1 h2 _ => by omega⟩⟩
      | succ m ih =>
        intro blk s hbLo hbHi hs P k hk
        rw [runSuperZoneMultiFast_succ, hpats, markFour2Branch_eq]
        simp only [walkSuper64Fast_eq hfc hpc hfcOk hzcOk sp16, nat_mul_eq, nat_add_eq, brk_eq]
        have h2p5 : 2 ^ 5 * 65536 = 2097152 := by decide
        have hm_bits (u bstart : ℕ) (he : bstart = u * 65536) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
            ∀ j < 2 ^ 5 * 65536, (rawMark 2097152 bstart br seeds2160 0).testBit j = true ↔
              ∃ e ∈ seeds2160, e.1 ∣ 6 * (u * 65536 + j) + br := by
          intro j hj; rw [← he]; exact rawMark_chunk_bits_L hbr j (h2p5 ▸ hj)
        refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 blk _ _ s hbLo (by omega)
          (hm_bits blk _ rfl 1 (Or.inl rfl)) (hm_bits blk _ rfl 5 (Or.inr rfl)) hs P _ fun s1 ok1 hs1 => ?_
        cases ok1 with | false => exact hk s1 false (fun h => by cases h) | true =>
        dsimp only
        obtain ⟨hinv1, hst1⟩ := hs1 rfl
        rw [show 2 ^ 5 = 32 by decide] at hinv1 hst1
        refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 (blk + 32) _ _ s1 (by omega) (by omega)
          (hm_bits (blk + 32) _ (by ring) 1 (Or.inl rfl)) (hm_bits (blk + 32) _ (by ring) 5 (Or.inr rfl)) hinv1 P _ fun s2 ok2 hs2 => ?_
        cases ok2 with | false => exact hk s2 false (fun h => by cases h) | true =>
        dsimp only
        obtain ⟨hinv2, hst2⟩ := hs2 rfl
        rw [show blk + 32 + 2 ^ 5 = blk + 64 by omega] at hinv2 hst2
        refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 (blk + 64) _ _ s2 (by omega) (by omega)
          (hm_bits (blk + 64) _ (by ring) 1 (Or.inl rfl)) (hm_bits (blk + 64) _ (by ring) 5 (Or.inr rfl)) hinv2 P _ fun s3 ok3 hs3 => ?_
        cases ok3 with | false => exact hk s3 false (fun h => by cases h) | true =>
        dsimp only
        obtain ⟨hinv3, hst3⟩ := hs3 rfl
        rw [show blk + 64 + 2 ^ 5 = blk + 96 by omega] at hinv3 hst3
        refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 (blk + 96) _ _ s3 (by omega) (by omega)
          (hm_bits (blk + 96) _ (by ring) 1 (Or.inl rfl)) (hm_bits (blk + 96) _ (by ring) 5 (Or.inr rfl)) hinv3 P _ fun s4 ok4 hs4 => ?_
        cases ok4 with | false => exact hk s4 false (fun h => by cases h) | true =>
        dsimp only
        obtain ⟨hinv4, hst4⟩ := hs4 rfl
        rw [show blk + 96 + 2 ^ 5 = blk + 128 by omega] at hinv4 hst4
        refine ih (blk + 128) s4 (by omega) (by rw [Nat.mul_succ] at hbHi; omega) hinv4 P k fun s5 ok5 hs5 => ?_
        exact hk s5 ok5 fun hok5 => by
          obtain ⟨hinv5, hst5⟩ := hs5 hok5
          have h128 : blk + 128 + 128 * m = blk + 128 * (m + 1) := by ring
          rw [h128] at hinv5 hst5
          exact ⟨hinv5, stepRYValid_trans (stepRYValid_trans (stepRYValid_trans (stepRYValid_trans hst1 hst2) hst3) hst4) hst5⟩
    have hstep_all : SuperSlotInv ((baseBlk + 128 * n) * 65536) dest ∧ StepRYValid cfg baseBlk (baseBlk + 128 * n) := by
      refine hloop _ (fun b0 f => by unfold markFourPat2Branch markFour2Branch; exact markFourPatGo_eq 2097152 b0 _ _ _ f seeds2160 0 0 0 0 0 0 0 0)
        n baseBlk st hLo hHi hInv (fun b => b = true → _) _ (fun last ok hs hfin => ?_) hok
      simp only [Bool.and_eq_true] at hfin
      obtain ⟨hinv_last, hst_last⟩ := hs hfin.1
      exact ⟨leSuper28_sound hh64_eq hm5_eq hinv_last hfin.2, hst_last⟩
    obtain ⟨hdest, hstep⟩ := hstep_all
    refine ⟨hdest, ⟨fun j hj1 hj2 => ?_, hstep.2⟩⟩
    by_cases heq : firstBlock + j = baseBlk
    · exact hinit j heq.symm
    · exact hstep.1 j (by omega) hj2

set_option maxRecDepth 65536 in
theorem checkSuperZoneTail80Fast_sound (ht : LogTableOK)
    {cfg : RYZoneCfg} (hcfg : ryZoneCfgValid cfg = true)
    {fc : RYFastCtx} {pc : RYPreCtx} (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    (hfcOk : ryFastCtxOk fc pc = true)
    {sgs : List SubGroupPre} (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    {zc : RYZoneFastCfg} (hzcOk : zoneFastCfgOk zc cfg pc sgs = true)
    {st dest : SuperState}
    (hInv : SuperSlotInv (23168 * 65536) st)
    (hok : checkSuperZoneTail80Fast zc fc pc st dest = true) :
    SuperSlotInv (lastBlock * 65536) dest ∧ ClosedRYValid cfg 23168 lastBlock := by
  have heq : checkSuperZoneTail80Fast zc fc pc st dest = checkSuperZoneTail80 cfg pc sgs st dest := by
    unfold checkSuperZoneTail80Fast checkSuperZoneTail80
    rw [checkKnot64Fast_eq hfcOk hzcOk]
    cases checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub 23168 firstBlock) st with
    | false => rfl
    | true =>
      dsimp only
      apply congrArg; funext c10 c50
      rw [walkSuper64Fast_eq hfc hpc hfcOk hzcOk]
      apply congrArg; funext s2 ok2
      cases ok2 with
      | false => rfl
      | true =>
        dsimp only
        apply congrArg; funext c11 c51
        exact walkSuper64Fast_eq hfc hpc hfcOk hzcOk _ 4 23232 c11 c51 s2 _
  rw [heq] at hok
  exact checkSuperZoneTail80_sound ht hcfg hpc hsgs hInv hok

end

end Conjectures.Goldbach.BmorPsiPerQSmall
