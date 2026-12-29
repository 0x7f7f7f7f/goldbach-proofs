import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerRows

noncomputable section
open scoped Classical
namespace EMF.Word

private def prodRows (l r : List Mon) : List Mon :=
  l.flatMap fun a => r.map fun b => (a.1 * b.1, a.2 ++ b.2)

private def lowerRow (l : List Mon) : List Mon :=
  l.map fun a => (a.1, a.2.map fun i => i - 16)

private def blocks := (List.finRange 10).flatMap fun i =>
  prodRows (highList i) (lowerRow (highList i))

private def pairRow : List Mon :=
  (1,[32,32]) :: (List.finRange 16).map fun i => (-1,[32, i.val+16, i.val])

-- Each quadratic form uses the high row on the second group of inputs
-- and the same row shifted to the first group.
private theorem perm_last : last.Perm (pairRow ++ blocks) := by
  decide +kernel

variable {A : Type} [CommRing A]

private theorem val_mul (f : ℕ → A) (a b : Mon) :
    val f (a.1 * b.1, a.2 ++ b.2) = val f a * val f b := by
  simp only [val, Int.cast_mul, List.map_append, List.prod_append]
  ring

private theorem read_append (x y : T → A) (l r : List Mon) :
    readRow x y (l ++ r) = readRow x y l + readRow x y r := by
  rw [readRow, List.map_append, List.sum_append]
  rfl

private theorem read_flat {ι : Type} (x y : T → A) (s : List ι) (f : ι → List Mon) :
    readRow x y (s.flatMap f) = (s.map fun i => readRow x y (f i)).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.flatMap_cons, read_append, ih, List.map_cons, List.sum_cons]

private theorem read_prod (x y : T → A) (l r : List Mon) :
    readRow x y (prodRows l r) = readRow x y l * readRow x y r := by
  rw [prodRows, read_flat]
  simp only [readRow, List.map_map, Function.comp_def, val_mul, List.sum_map_mul_left,
    List.sum_map_mul_right]

private theorem read_lower (x y : T → A) (i : H) :
    readRow x y (lowerRow (highList i)) = readRow y x (highList i) := by
  fin_cases i <;> rfl

private theorem read_high_row (x y : T → A) (i : H) :
    readRow x y (highList i) = qf y i := by
  fin_cases i <;>
    norm_num [readRow, val, input, highList, high0, high1, high2, high3, high4,
      high5, high6, high7, high8, high9, qf] <;> ring

private theorem read_blocks (x y : T → A) :
    readRow x y blocks = ∑ i : H, qf x i * qf y i := by
  rw [blocks, read_flat, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [read_prod, read_lower, read_high_row, read_high_row, mul_comm]

private theorem read_pair_term (x y : T → A) (i : J) :
    val (input x y) (-1, [32, i.val + 16, i.val]) =
      -y 16 * (x i.castSucc * y i.castSucc) := by
  have hi : i.val < 16 := i.isLt
  have hx : input x y i.val = x i.castSucc := by
    rw [input, dite_eq_left hi]
    rfl
  have hy : input x y (i.val + 16) = y i.castSucc := by
    rw [input, dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
  have h32 : input x y 32 = y 16 := rfl
  simp only [val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.cast_neg,
    Int.cast_one, hx, hy, h32]
  ring

private theorem read_pair_row (x y : T → A) :
    readRow x y pairRow = (y 16 - pair x y) * y 16 := by
  have hh : val (input x y) (1,[32,32]) = y 16 * y 16 := by
    have h32 : input x y 32 = y 16 := rfl
    simp [val, h32]
  rw [readRow, pairRow, List.map_cons, List.sum_cons, hh, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_apply, read_pair_term, ← Finset.mul_sum, pair]
  ring

theorem read_last {A : Type} [CommRing A] (x y : T → A) :
    readRow x y last = (y 16 - pair x y) * y 16 + ∑ i : H, qf x i * qf y i := by
  have h : readRow x y last = readRow x y (pairRow ++ blocks) :=
    (perm_last.map (val (input x y))).sum_eq
  rw [h, read_append, read_pair_row, read_blocks]

end EMF.Word
