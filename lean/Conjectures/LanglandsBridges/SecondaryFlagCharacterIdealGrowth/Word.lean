import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace FlagGrowth

open Module

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]
  {d : ℕ}

-- 用有序乘积保留各个间隔算子的位置。
def altSum (X : Fin d → End k V) (Y : Fin (d+1) → End k V) : End k V :=
  ∑ σ : Equiv.Perm (Fin d),
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) •
      (Y 0 * (List.ofFn (fun i : Fin d => X (σ i) * Y i.succ)).prod)

theorem linearX (Y : Fin (d+1) → End k V) :
    ∃ F : MultilinearMap (RingHom.id k) (fun _ : Fin d => End k V) (End k V),
      ∀ X, F X = altSum X Y := by
  let P := MultilinearMap.mkPiAlgebraFin k d (End k V)
  let Q := (LinearMap.mulLeft k (Y 0)).compMultilinearMap
    (P.compLinearMap (fun i => LinearMap.mulRight k (Y i.succ)))
  refine ⟨∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) •
    Q.domDomCongr σ, fun X => ?_⟩
  simp only [altSum, sum_apply, smul_apply]
  rfl

theorem linearY (X : Fin d → End k V) :
    ∃ F : MultilinearMap (RingHom.id k) (fun _ : Fin (d+1) => End k V) (End k V),
      ∀ Y, F Y = altSum X Y := by
  let P := MultilinearMap.mkPiAlgebraFin k (d+1) (End k V)
  let L (σ : Equiv.Perm (Fin d)) : Fin (d+1) → End k V :=
    Fin.cases 1 (fun i => X (σ i))
  let Q (σ : Equiv.Perm (Fin d)) :=
    P.compLinearMap (fun i => LinearMap.mulLeft k (L σ i))
  refine ⟨∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) • Q σ, fun Y => ?_⟩
  simp only [altSum, sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro σ _
  change _ • (List.ofFn (fun i => L σ i * Y i)).prod = _
  rw [List.ofFn_succ, List.prod_cons]
  simp only [L, Fin.cases_zero, Fin.cases_succ, one_mul]

-- 每次只展开一个槽，所有槽最终都取自原来给定的集合。
theorem spanEval {ι A B Γ : Type} [Finite ι] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (ρ : Γ → A)
    (total : ∀ a, a ∈ Submodule.span k (Set.range ρ))
    (P : Submodule k B) (F : MultilinearMap (RingHom.id k) (fun _ : ι => A) B)
    (h : ∀ g : ι → Γ, F (fun i => ρ (g i)) ∈ P) (x : ι → A) : F x ∈ P := by
  classical
  let := Fintype.ofFinite ι
  suffices aux : ∀ s : Finset ι, ∀ y : ι → A,
      (∀ i ∉ s, y i ∈ Set.range ρ) → F y ∈ P from aux Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    choose g hg using fun i => hy i (Finset.notMem_empty i)
    rw [← funext hg]
    exact h g
  | @insert i s _ ih =>
    intro y hy
    suffices aux : ∀ a ∈ Submodule.span k (Set.range ρ), F (Function.update y i a) ∈ P by
      simpa using aux (y i) (total (y i))
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      apply ih (Function.update y i a)
      intro j hj
      by_cases e : j = i
      · simpa [e] using ha
      · rw [Function.update_of_ne e]
        exact hy j (by simp [e, hj])
    | zero =>
      rw [F.map_update_zero]
      exact P.zero_mem
    | add a b _ _ ha hb =>
      rw [F.map_update_add]
      exact P.add_mem ha hb
    | smul c a _ ha =>
      rw [F.map_update_smul]
      exact P.smul_mem c ha

end FlagGrowth
