import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusWeightedSchubertTree : (by
  classical
  exact
    ∀ (k : Type) [Field k] (a b : Fin 6 → k),
      (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      let p : Fin 6 → Fin 7 := ![0,0,2,0,4,5]
      let L := fun x : Fin 7 → k => ∀ i, a i * x (p i) + b i * x i.succ = 0
      (∀ j : Fin 7, ∀ c : k, ∃! x, L x ∧ x j = c) ∧
        ∀ x, L x → x ≠ 0 → ∀ j, x j ≠ 0) := by
  intro k _ a b ha hb p L
  let r := fun i => -(a i) / b i
  have rn (i) : r i ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ha i)) (hb i)
  let y : Fin 7 → k := ![1,r 0,r 1,r 2 * r 1,r 3,r 4 * r 3,r 5 * (r 4 * r 3)]
  have yn (j) : y j ≠ 0 := by
    fin_cases j
    · exact one_ne_zero
    · exact rn 0
    · exact rn 1
    · exact mul_ne_zero (rn 2) (rn 1)
    · exact rn 3
    · exact mul_ne_zero (rn 4) (rn 3)
    · exact mul_ne_zero (rn 5) (mul_ne_zero (rn 4) (rn 3))
  have step (i) : y (Fin.succ i) = r i * y (p i) := by
    fin_cases i <;> first | rfl | exact (mul_one _).symm
  have ch (x) : L x ↔ ∀ i, x (Fin.succ i) = r i * x (p i) := by
    apply forall_congr'
    intro i
    rw [add_comm,add_eq_zero_iff_eq_neg,mul_comm (b i),← eq_div_iff (hb i)]
    unfold r
    rw [div_mul_eq_mul_div,neg_mul]
  have det (x) (hx : L x) (j) : x j = y j * x 0 := by
    have e := (ch x).mp hx
    fin_cases j
    · exact (one_mul _).symm
    · exact e 0
    · exact e 1
    · exact (e 2).trans ((congrArg (r 2 * ·) (e 1)).trans (mul_assoc _ _ _).symm)
    · exact e 3
    · exact (e 4).trans ((congrArg (r 4 * ·) (e 3)).trans (mul_assoc _ _ _).symm)
    · exact (e 5).trans ((congrArg (r 5 * ·) ((e 4).trans ((congrArg (r 4 * ·) (e 3)).trans (mul_assoc _ _ _).symm))).trans (mul_assoc _ _ _).symm)
  constructor
  · intro j c
    refine ⟨fun i => y i * (c / y j),⟨(ch (fun i => y i * (c / y j))).mpr ?_,mul_div_cancel₀ c (yn j)⟩,?_⟩
    · intro i
      simp only [step,mul_assoc]
    · rintro x ⟨hx,hj⟩
      have z : x 0 = c / y j := (eq_div_iff (yn j)).mpr (by rw [mul_comm,← det x hx j,hj])
      funext i
      exact (det x hx i).trans (congrArg (y i * ·) z)
  · intro x hx ne j e
    have h := (mul_eq_zero.mp ((det x hx j).symm.trans e)).resolve_left (yn j)
    apply ne
    funext i
    exact (det x hx i).trans (by rw [h,mul_zero]; rfl)
