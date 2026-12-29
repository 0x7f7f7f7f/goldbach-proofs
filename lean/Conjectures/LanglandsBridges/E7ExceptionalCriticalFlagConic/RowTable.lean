import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Outside

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {l : L → K} {m n : Space K}

def key0 : L := ![1,0,1,1,1,1,1]
def key1 : L := ![1,1,1,1,1,1,1]
def key2 : L := ![2,1,1,1,1,1,1]
def key3 : L := ![2,1,1,1,2,1,1]
def key4 : L := ![2,1,2,1,1,1,1]
def key5 : L := ![2,1,2,1,2,1,1]
def key6 : L := ![2,1,1,1,2,2,1]
def key7 : L := ![3,1,2,1,2,1,1]
def key8 : L := ![2,1,2,1,2,2,1]
def key9 : L := ![3,2,2,1,2,1,1]
def key10 : L := ![3,1,2,1,2,2,1]
def key11 : L := ![3,2,2,1,2,2,1]
def key12 : L := ![3,1,2,1,3,2,1]
def key13 : L := ![3,2,2,1,3,2,1]
def key14 : L := ![4,2,2,1,3,2,1]
def key15 : L := ![4,2,3,1,3,2,1]
def key16 : L := ![4,2,3,2,3,2,1]

private def stepEntry (n : Space K) (a : L) (i : Fin 6) : K :=
  sign K (-e i.castSucc) (a + e i.castSucc) * coord n (a + e i.castSucc)

private theorem noEntry (n : Space K) (a : L) (i : Fin 6)
    (h : ¬ Rt (a + e i.castSucc)) : stepEntry n a i = 0 := by
  rw [stepEntry, coord_not _ h, mul_zero]

private theorem negEntry (n : Space K) (a : L) (i : Fin 6) (b : L)
    (h : a + e i.castSucc = b ∧ D (-e i.castSucc) b % 2 ≠ 0) :
    stepEntry n a i = -coord n b := by
  rw [stepEntry, h.1, sign, ite_eq_right h.2, neg_one_mul]

private theorem posEntry (n : Space K) (a : L) (i : Fin 6) (b : L)
    (h : a + e i.castSucc = b ∧ D (-e i.castSucc) b % 2 = 0) :
    stepEntry n a i = coord n b := by
  rw [stepEntry, h.1, sign, ite_eq_left h.2, one_mul]

private theorem summed (n : Space K) {a : L} (ha : reg a) :
    coord (ad (f K) n) a =
      stepEntry n a 0 + (stepEntry n a 1 + (stepEntry n a 2 +
        (stepEntry n a 3 + (stepEntry n a 4 + stepEntry n a 5)))) := by
  rw [row_eq n ha]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

private theorem eval0 (n : Space K) :
    coord (ad (f K) n) key0 = -coord n key1 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key0),
    noEntry n key0 0 (by decide +kernel),
    negEntry n key0 1 key1 (by decide +kernel),
    noEntry n key0 2 (by decide +kernel),
    noEntry n key0 3 (by decide +kernel),
    noEntry n key0 4 (by decide +kernel),
    noEntry n key0 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval1 (n : Space K) :
    coord (ad (f K) n) key1 = -coord n key2 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key1),
    negEntry n key1 0 key2 (by decide +kernel),
    noEntry n key1 1 (by decide +kernel),
    noEntry n key1 2 (by decide +kernel),
    noEntry n key1 3 (by decide +kernel),
    noEntry n key1 4 (by decide +kernel),
    noEntry n key1 5 (by decide +kernel)]
  simp only [add_zero]

private theorem eval2 (n : Space K) :
    coord (ad (f K) n) key2 = -coord n key4 + -coord n key3 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key2),
    noEntry n key2 0 (by decide +kernel),
    noEntry n key2 1 (by decide +kernel),
    negEntry n key2 2 key4 (by decide +kernel),
    noEntry n key2 3 (by decide +kernel),
    negEntry n key2 4 key3 (by decide +kernel),
    noEntry n key2 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval3 (n : Space K) :
    coord (ad (f K) n) key3 = -coord n key5 + -coord n key6 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key3),
    noEntry n key3 0 (by decide +kernel),
    noEntry n key3 1 (by decide +kernel),
    negEntry n key3 2 key5 (by decide +kernel),
    noEntry n key3 3 (by decide +kernel),
    noEntry n key3 4 (by decide +kernel),
    negEntry n key3 5 key6 (by decide +kernel)]
  simp only [zero_add]

private theorem eval4 (n : Space K) :
    coord (ad (f K) n) key4 = -coord n key5 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key4),
    noEntry n key4 0 (by decide +kernel),
    noEntry n key4 1 (by decide +kernel),
    noEntry n key4 2 (by decide +kernel),
    noEntry n key4 3 (by decide +kernel),
    negEntry n key4 4 key5 (by decide +kernel),
    noEntry n key4 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval5 (n : Space K) :
    coord (ad (f K) n) key5 = coord n key7 + -coord n key8 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key5),
    posEntry n key5 0 key7 (by decide +kernel),
    noEntry n key5 1 (by decide +kernel),
    noEntry n key5 2 (by decide +kernel),
    noEntry n key5 3 (by decide +kernel),
    noEntry n key5 4 (by decide +kernel),
    negEntry n key5 5 key8 (by decide +kernel)]
  simp only [zero_add]

private theorem eval6 (n : Space K) :
    coord (ad (f K) n) key6 = -coord n key8 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key6),
    noEntry n key6 0 (by decide +kernel),
    noEntry n key6 1 (by decide +kernel),
    negEntry n key6 2 key8 (by decide +kernel),
    noEntry n key6 3 (by decide +kernel),
    noEntry n key6 4 (by decide +kernel),
    noEntry n key6 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval7 (n : Space K) :
    coord (ad (f K) n) key7 = coord n key9 + -coord n key10 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key7),
    noEntry n key7 0 (by decide +kernel),
    posEntry n key7 1 key9 (by decide +kernel),
    noEntry n key7 2 (by decide +kernel),
    noEntry n key7 3 (by decide +kernel),
    noEntry n key7 4 (by decide +kernel),
    negEntry n key7 5 key10 (by decide +kernel)]
  simp only [zero_add]

private theorem eval8 (n : Space K) :
    coord (ad (f K) n) key8 = coord n key10 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key8),
    posEntry n key8 0 key10 (by decide +kernel),
    noEntry n key8 1 (by decide +kernel),
    noEntry n key8 2 (by decide +kernel),
    noEntry n key8 3 (by decide +kernel),
    noEntry n key8 4 (by decide +kernel),
    noEntry n key8 5 (by decide +kernel)]
  simp only [add_zero]

private theorem eval9 (n : Space K) :
    coord (ad (f K) n) key9 = -coord n key11 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key9),
    noEntry n key9 0 (by decide +kernel),
    noEntry n key9 1 (by decide +kernel),
    noEntry n key9 2 (by decide +kernel),
    noEntry n key9 3 (by decide +kernel),
    noEntry n key9 4 (by decide +kernel),
    negEntry n key9 5 key11 (by decide +kernel)]
  simp only [zero_add]

private theorem eval10 (n : Space K) :
    coord (ad (f K) n) key10 = coord n key11 + -coord n key12 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key10),
    noEntry n key10 0 (by decide +kernel),
    posEntry n key10 1 key11 (by decide +kernel),
    noEntry n key10 2 (by decide +kernel),
    noEntry n key10 3 (by decide +kernel),
    negEntry n key10 4 key12 (by decide +kernel),
    noEntry n key10 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval11 (n : Space K) :
    coord (ad (f K) n) key11 = -coord n key13 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key11),
    noEntry n key11 0 (by decide +kernel),
    noEntry n key11 1 (by decide +kernel),
    noEntry n key11 2 (by decide +kernel),
    noEntry n key11 3 (by decide +kernel),
    negEntry n key11 4 key13 (by decide +kernel),
    noEntry n key11 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval12 (n : Space K) :
    coord (ad (f K) n) key12 = coord n key13 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key12),
    noEntry n key12 0 (by decide +kernel),
    posEntry n key12 1 key13 (by decide +kernel),
    noEntry n key12 2 (by decide +kernel),
    noEntry n key12 3 (by decide +kernel),
    noEntry n key12 4 (by decide +kernel),
    noEntry n key12 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval13 (n : Space K) :
    coord (ad (f K) n) key13 = -coord n key14 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key13),
    negEntry n key13 0 key14 (by decide +kernel),
    noEntry n key13 1 (by decide +kernel),
    noEntry n key13 2 (by decide +kernel),
    noEntry n key13 3 (by decide +kernel),
    noEntry n key13 4 (by decide +kernel),
    noEntry n key13 5 (by decide +kernel)]
  simp only [add_zero]

private theorem eval14 (n : Space K) :
    coord (ad (f K) n) key14 = coord n key15 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key14),
    noEntry n key14 0 (by decide +kernel),
    noEntry n key14 1 (by decide +kernel),
    posEntry n key14 2 key15 (by decide +kernel),
    noEntry n key14 3 (by decide +kernel),
    noEntry n key14 4 (by decide +kernel),
    noEntry n key14 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval15 (n : Space K) :
    coord (ad (f K) n) key15 = coord n key16 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key15),
    noEntry n key15 0 (by decide +kernel),
    noEntry n key15 1 (by decide +kernel),
    noEntry n key15 2 (by decide +kernel),
    posEntry n key15 3 key16 (by decide +kernel),
    noEntry n key15 4 (by decide +kernel),
    noEntry n key15 5 (by decide +kernel)]
  simp only [add_zero, zero_add]

private theorem eval16 (n : Space K) :
    coord (ad (f K) n) key16 = 0 := by
  rw [summed n (by unfold reg out; decide +kernel : reg key16),
    noEntry n key16 0 (by decide +kernel),
    noEntry n key16 1 (by decide +kernel),
    noEntry n key16 2 (by decide +kernel),
    noEntry n key16 3 (by decide +kernel),
    noEntry n key16 4 (by decide +kernel),
    noEntry n key16 5 (by decide +kernel)]
  simp only [add_zero]

/-- The seventeen signed coordinate equations in order of increasing height. -/
structure Block (l : L → K) (n : Space K) : Prop where
  h0 : l key0 + (-coord n key1) = 0
  h1 : l key1 + (-coord n key2) = 0
  h2 : l key2 + (-coord n key4 + -coord n key3) = 0
  h3 : l key3 + (-coord n key5 + -coord n key6) = 0
  h4 : l key4 + (-coord n key5) = 0
  h5 : l key5 + (coord n key7 + -coord n key8) = 0
  h6 : l key6 + (-coord n key8) = 0
  h7 : l key7 + (coord n key9 + -coord n key10) = 0
  h8 : l key8 + (coord n key10) = 0
  h9 : l key9 + (-coord n key11) = 0
  h10 : l key10 + (coord n key11 + -coord n key12) = 0
  h11 : l key11 + (-coord n key13) = 0
  h12 : l key12 + (coord n key13) = 0
  h13 : l key13 + (-coord n key14) = 0
  h14 : l key14 + (coord n key15) = 0
  h15 : l key15 + (coord n key16) = 0
  h16 : l key16 + (0) = 0

theorem block_iff (l : L → K) (n : Space K) : system l n ↔ Block l n := by
  constructor
  · intro hs
    constructor
    · exact (congrArg (l key0 + ·) (eval0 n)).symm.trans
        (hs key0 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key1 + ·) (eval1 n)).symm.trans
        (hs key1 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key2 + ·) (eval2 n)).symm.trans
        (hs key2 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key3 + ·) (eval3 n)).symm.trans
        (hs key3 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key4 + ·) (eval4 n)).symm.trans
        (hs key4 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key5 + ·) (eval5 n)).symm.trans
        (hs key5 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key6 + ·) (eval6 n)).symm.trans
        (hs key6 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key7 + ·) (eval7 n)).symm.trans
        (hs key7 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key8 + ·) (eval8 n)).symm.trans
        (hs key8 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key9 + ·) (eval9 n)).symm.trans
        (hs key9 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key10 + ·) (eval10 n)).symm.trans
        (hs key10 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key11 + ·) (eval11 n)).symm.trans
        (hs key11 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key12 + ·) (eval12 n)).symm.trans
        (hs key12 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key13 + ·) (eval13 n)).symm.trans
        (hs key13 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key14 + ·) (eval14 n)).symm.trans
        (hs key14 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key15 + ·) (eval15 n)).symm.trans
        (hs key15 (by unfold reg out; decide +kernel))
    · exact (congrArg (l key16 + ·) (eval16 n)).symm.trans
        (hs key16 (by unfold reg out; decide +kernel))
  · intro h a ha
    rcases (reg_iff a).mp ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (congrArg (l key0 + ·) (eval0 n)).trans h.h0
    · exact (congrArg (l key1 + ·) (eval1 n)).trans h.h1
    · exact (congrArg (l key2 + ·) (eval2 n)).trans h.h2
    · exact (congrArg (l key3 + ·) (eval3 n)).trans h.h3
    · exact (congrArg (l key4 + ·) (eval4 n)).trans h.h4
    · exact (congrArg (l key5 + ·) (eval5 n)).trans h.h5
    · exact (congrArg (l key6 + ·) (eval6 n)).trans h.h6
    · exact (congrArg (l key7 + ·) (eval7 n)).trans h.h7
    · exact (congrArg (l key8 + ·) (eval8 n)).trans h.h8
    · exact (congrArg (l key9 + ·) (eval9 n)).trans h.h9
    · exact (congrArg (l key10 + ·) (eval10 n)).trans h.h10
    · exact (congrArg (l key11 + ·) (eval11 n)).trans h.h11
    · exact (congrArg (l key12 + ·) (eval12 n)).trans h.h12
    · exact (congrArg (l key13 + ·) (eval13 n)).trans h.h13
    · exact (congrArg (l key14 + ·) (eval14 n)).trans h.h14
    · exact (congrArg (l key15 + ·) (eval15 n)).trans h.h15
    · exact (congrArg (l key16 + ·) (eval16 n)).trans h.h16

end EFC
