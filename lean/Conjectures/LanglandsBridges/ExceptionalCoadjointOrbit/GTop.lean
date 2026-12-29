import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Data
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Natural
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GTable

noncomputable section
open scoped Classical Matrix
namespace ECO

private theorem single_prod {M : Type} [Monoid M] {n : ℕ} (f : Fin n → M) (i : Fin n)
    (hf : ∀ j, j ≠ i → f j = 1) : (List.ofFn f).prod = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => f j.succ) = (fun _ => 1) :=
        funext fun j => hf _ (Fin.succ_ne_zero j)
      rw [h, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
    | succ i =>
      rw [hf 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact ih (fun j => f j.succ) i fun j hj => hf _ (mt Fin.succ_inj.mp hj)

variable {a : Fin 6 → Vec 2}

private theorem word_single (a : Fin 6 → Vec 2) (k : Type) [Field k] (i : Fin 6) :
    word a 2 (fun j => if j = i then (1 : k) else 0) = step a 2 i (1 : k) := by
  unfold word
  rw [single_prod _ i]
  · simp
  · intro j hj
    simp [hj, step_zero]

private theorem height_three : ht (gList 3) = 3 := by decide +kernel

private theorem back_count (ha : Good 2 a) (v : Vec 2) :
    ((Finset.range 3).filter (fun j => isRoot a (v - (j + 1) • gList 3))).card =
      ((Finset.range 3).filter (fun j => gRoot (v - (j + 1) • gList 3) = true)).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, g_root_iff ha]

private theorem linear_zero (ha : Good 2 a) (k : Type) [Field k] [CharP k 2]
    {l j : Slot 2 6} (hl : ht (root a l) = 1)
    (he : root a l = root a j + (1 : ℕ) • gList 3) :
    (Nat.choose
      (((Finset.range 3).filter (fun d => isRoot a (root a j - (d + 1) • gList 3))).card + 1)
      1 : k) = 0 := by
  have hh := congrArg ht he
  rw [hl, ht_add, ht_nsmul, height_three] at hh
  have hj : ht (root a j) = -2 := by omega
  have hu : root a j = -gList 2 := by
    obtain ⟨i, rfl⟩ := (gSlot ha).surjective j
    rw [g_root ha] at hj ⊢
    exact (show ∀ i : Slot 2 6, ht (root gList i) = -2 → root gList i = -gList 2 by
      decide +kernel) i hj
  have hc : ((Finset.range 3).filter
      (fun d => gRoot (-gList 2 - (d + 1) • gList 3) = true)).card = 1 := by decide +kernel
  rw [back_count ha, hu, hc, Nat.choose_one_right]
  exact CharP.cast_eq_zero k 2

theorem kernelG (ha : Good 2 a) (k : Type) [Field k] [CharP k 2] :
    xi a k ᵥ* gen a k 2 (gEquiv ha 3) = 0 := by
  funext j
  change tangent a k 2 (gEquiv ha 3) j = 0
  unfold tangent
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : ht (root a l) = 1
  · rw [xi, ite_eq_left hl, one_mul]
    have hn : root a l ≠ gList 3 := by
      intro he
      rw [he, height_three] at hl
      omega
    rcases j with q | t
    · simp [gen, gEquiv_eq, hn]
    simp only [gen, Matrix.of_apply, gEquiv_eq]
    split
    · rcases l with q | u
      · rw [root_cart, ht_zero] at hl
        omega
      · rfl
    · split
      · next he => rw [linear_zero ha k hl he, mul_zero]
      · rfl
  · rw [xi, ite_eq_right hl, zero_mul]

private theorem step_low (ha : Good 2 a) (k : Type) [Field k] [CharP k 2]
    {l j : Slot 2 6} (hl : ht (root a l) = 1) (hj : ow a j < 6) :
    step a 2 (gEquiv ha 3) (1 : k) l j = if l = j then 1 else 0 := by
  have hn : root a l ≠ gList 3 := by
    intro he
    rw [he, height_three] at hl
    omega
  rcases j with q | t
  · simp [step, gEquiv_eq, hn]
  simp only [step, Matrix.of_apply, gEquiv_eq, add_eq_left]
  split
  · rcases l with q | u
    · rw [root_cart, ht_zero] at hl
      omega
    · rfl
  · refine Finset.sum_eq_zero fun d hd => ?_
    split
    · next he =>
        have hh := congrArg ht he
        rw [hl, ht_add, ht_nsmul, height_three] at hh
        have hd' := (Finset.mem_Icc.mp hd).1
        unfold ow at hj
        have hd1 : d = 1 := by omega
        subst d
        rw [linear_zero ha k hl he, mul_zero, zero_mul]
    · rfl

private theorem step_high (ha : Good 2 a) (k : Type) [Field k]
    {l : Slot 2 6} (hl : ht (root a l) = 1) :
    step a 2 (gEquiv ha 3) (1 : k) l (.inr (false, gEquiv ha 5)) -
      (if l = .inr (false, gEquiv ha 5) then 1 else 0) =
        if l = .inr (true, gEquiv ha 0) then 1 else 0 := by
  have hn : -gList 5 ≠ -gList 3 := by decide +kernel
  simp only [step, Matrix.of_apply, gEquiv_eq, root_neg, ite_eq_right hn, add_sub_cancel_left]
  rw [Finset.sum_eq_single_of_mem 2 (by decide)]
  · have hc : ((Finset.range 3).filter
        (fun d => gRoot (-gList 5 - (d + 1) • gList 3) = true)).card = 0 := by decide +kernel
    have he : root a l = gList 0 ↔ l = .inr (true, gEquiv ha 0) := by
      rw [← gEquiv_eq ha 0]
      exact ⟨fun h => root_unique ha h (pos_ne ha _), fun h => by rw [h, root_pos]⟩
    rw [back_count ha, hc,
      show -gList 5 + (2 : ℕ) • gList 3 = gList 0 by decide +kernel,
      show B 2 (gList 3) (-gList 5) % 2 = 0 by rw [g_B]; decide +kernel]
    simp [he]
  · intro d _ hd
    apply ite_eq_right
    intro he
    have hh := congrArg ht he
    rw [hl, ht_add, ht_nsmul, height_three, show ht (-gList 5) = -5 by decide +kernel] at hh
    omega

theorem topG (ha : Good 2 a) (k : Type) [Field k] [CharP k 2] : TopOK a 2 k := by
  refine ⟨fun i => if i = gEquiv ha 3 then 1 else 0, ?_, .inr (false, gEquiv ha 5), ?_⟩
  · intro j hj
    unfold phi
    refine Finset.sum_eq_zero fun l _ => ?_
    split
    · next hl => rw [word_single, step_low ha k hl hj, sub_self]
    · rfl
  · unfold phi
    rw [Finset.sum_eq_single_of_mem (.inr (true, gEquiv ha 0)) (Finset.mem_univ _)]
    · have hl : ht (root a (.inr (true, gEquiv ha 0))) = 1 := by
        rw [root_pos, gEquiv_eq ha]
        decide +kernel
      rw [ite_eq_left hl, word_single, step_high ha k hl, ite_eq_left rfl]
      exact one_ne_zero
    · intro l _ hne
      split
      · next hl => rw [word_single, step_high ha k hl, ite_eq_right hne]
      · rfl

end ECO
