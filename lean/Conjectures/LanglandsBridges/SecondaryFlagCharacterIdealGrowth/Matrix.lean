import Conjectures.LanglandsBridges.SecondaryFlagCharacterIdealGrowth.Word
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

namespace FlagGrowth

open Module

variable (k : Type) [Field k] {D d : ℕ}

-- 矩阵单位把第 j 个坐标送到第 i 个坐标。
def unitMap (i j : Fin D) : End k (Fin D → k) :=
  (LinearMap.single k (fun _ : Fin D => k) i).comp (LinearMap.proj j)

theorem unitMul (i j l m : Fin D) :
    unitMap k i j * unitMap k l m = if j = l then unitMap k i m else 0 := by
  ext v a
  by_cases h : j = l
  · subst l
    simp [unitMap]
  · simp [unitMap, h]

-- 间隔矩阵逐次核对当前行列；任意一处不匹配都会使整项为零。
private theorem chain (a : Fin D) (r : Fin (d+1) → Fin D) (c : Fin d → Fin D)
    (p : Fin d → Fin D × Fin D) :
    unitMap k a (r 0) * (List.ofFn (fun i : Fin d =>
      unitMap k (p i).1 (p i).2 * unitMap k (c i) (r i.succ))).prod =
    if ∀ i, p i = (r i.castSucc, c i) then unitMap k a (r (Fin.last d)) else 0 := by
  classical
  induction d with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ← mul_assoc, unitMul]
    by_cases h : r 0 = (p 0).1
    · rw [ite_eq_left h, unitMul]
      by_cases h' : (p 0).2 = c 0
      · rw [ite_eq_left h', ih (fun i => r i.succ) (fun i => c i.succ) (fun i => p i.succ)]
        have head : p 0 = (r 0, c 0) := Prod.ext h.symm h'
        simp only [Fin.forall_fin_succ, Fin.castSucc_zero, head, true_and,
          Fin.succ_castSucc, Fin.succ_last]
      · have bad : ¬ ∀ i, p i = (r i.castSucc, c i) :=
          fun e => h' (congrArg Prod.snd (e 0))
        rw [ite_eq_right h', ite_eq_right bad, zero_mul]
    · have bad : ¬ ∀ i, p i = (r i.castSucc, c i) :=
        fun e => h (congrArg Prod.fst (e 0)).symm
      rw [ite_eq_right h, ite_eq_right bad, zero_mul, zero_mul]

-- 用不同的有序对编码输入，只有恒等排列能通过全部核对。
theorem selectUnit (a : Fin D) (hd : d ≤ D^2) :
    ∃ (X : Fin d → End k (Fin D → k)) (Y : Fin (d+1) → End k (Fin D → k)),
      altSum X Y = unitMap k a a := by
  classical
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (Fin D × Fin D) by
      simpa [Fintype.card_prod, pow_two] using hd)
  let r : Fin (d+1) → Fin D := Fin.lastCases a (fun i => (p i).1)
  let c : Fin d → Fin D := fun i => (p i).2
  let X := fun i => unitMap k (p i).1 (p i).2
  let Y : Fin (d+1) → End k (Fin D → k) :=
    Fin.cases (unitMap k a (r 0)) (fun i => unitMap k (c i) (r i.succ))
  have ev (σ : Equiv.Perm (Fin d)) :
      Y 0 * (List.ofFn (fun i : Fin d => X (σ i) * Y i.succ)).prod =
        if σ = 1 then unitMap k a a else 0 := by
    have test : (∀ i, p (σ i) = (r i.castSucc, c i)) ↔ σ = 1 := by
      simp only [r, c, Fin.lastCases_castSucc, Prod.mk.eta, p.injective.eq_iff]
      exact ⟨fun h => Equiv.ext h, fun h => by simp [h]⟩
    simp only [X, Y, Fin.cases_zero, Fin.cases_succ]
    rw [chain k a r c (fun i => p (σ i))]
    exact if_congr test (by simp [r]) rfl
  refine ⟨X, Y, ?_⟩
  unfold altSum
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [ev 1]
    simp
  · intro σ _ h
    rw [ev, ite_eq_right h, smul_zero]

theorem unitWitness (a : Fin D) :
    unitMap k a a ≠ 0 ∧ unitMap k a a * unitMap k a a = unitMap k a a := by
  refine ⟨fun h => ?_, by rw [unitMul, ite_eq_left rfl]⟩
  have he := congrArg (fun f : End k (Fin D → k) => f (fun _ => 1) a) h
  simp [unitMap] at he

end FlagGrowth
