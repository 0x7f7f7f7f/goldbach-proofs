import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Series
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Lattice

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

def source (c : PowerSeries K) : L → PowerSeries K := fun a =>
  if ∃ i : I, a = -(e i) then 1
  else if a = beta then c else 0

def step (v : (I → PowerSeries K) × (L → PowerSeries K)) (p : L × PowerSeries K) :
    (I → PowerSeries K) × (L → PowerSeries K) :=
  let a := p.1
  let z := p.2
  let m := ∑ i : I, ((D a (e i) + D (e i) a : ℤ) : PowerSeries K) * v.1 i
  ((fun i : I => v.1 i - z * v.2 (-a) * (a i : PowerSeries K)),
    (fun b : L =>
      if D b b = 1 then
        v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
          (if D (b - a) (b - a) = 1 then
            (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
          else 0)
      else 0))

private def FrozenEq (v : Space (PowerSeries K))
    (w : (I → PowerSeries K) × (L → PowerSeries K)) : Prop :=
  v.1 = w.1 ∧ ∀ b, Rt b → coord v b = w.2 b

private theorem basis_injective : Function.Injective e := by
  intro i j h
  have h' := congrFun h i
  simp [e] at h'
  exact h'.symm

private theorem neg_e_ne_beta (i : I) : -e i ≠ beta := by
  intro h
  have h' := congrFun h 0
  by_cases hi : i = 0 <;> norm_num [e, beta, hi] at h'

private theorem frozen_start (c : PowerSeries K) : FrozenEq (start c) (0, source c) := by
  constructor
  · simp [start, xi, rv, Prod.fst_sum]
  · intro b hb
    simp only [start, xi, coord_add, coord_smul, coord_sum, coord_rv _ _ hb]
    by_cases he : ∃ i : I, b = -e i
    · rw [source, ite_eq_left he]
      obtain ⟨i, rfl⟩ := he
      simp [neg_e_ne_beta, basis_injective.eq_iff]
    · have hn : ∀ i, b ≠ -e i := fun i h => he ⟨i, h⟩
      simp [source, hn]

private theorem frozen_root_formula (v : Space (PowerSeries K)) (a : L) (z : PowerSeries K)
    {b : L} (hb : Rt b) :
    coord (x a z v) b = coord v b +
      (if b = a then z ^ 2 * coord v (-a) - z * charge a v.1 else 0) +
        z * (sign (PowerSeries K) a (b - a) * coord v (b - a)) := by
  rw [x_apply, coord_add, coord_add, coord_smul, coord_rootOp _ _ hb,
    coord_smul, coord_smul, coord_rv _ _ hb]
  by_cases he : b = a <;> simp only [he, ↓reduceIte] <;> ring

private theorem frozen_step {v : Space (PowerSeries K)}
    {w : (I → PowerSeries K) × (L → PowerSeries K)} (h : FrozenEq v w)
    (p : L × PowerSeries K) (hp : Rt p.1) :
    FrozenEq (x p.1 p.2 v) (step w p) := by
  rcases p with ⟨a, z⟩
  change Rt a at hp
  constructor
  · funext i
    rw [x_apply]
    change v.1 i + z * -(coord v (-a) * (a i : PowerSeries K)) +
      z ^ 2 * (coord v (-a) * 0) = w.1 i - z * w.2 (-a) * (a i : PowerSeries K)
    rw [h.1, h.2 _ (rt_neg hp)]
    ring
  · intro b hb
    rw [frozen_root_formula _ _ _ hb, h.1, h.2 _ hb, h.2 _ (rt_neg hp)]
    dsimp only [step]
    rw [ite_eq_left hb]
    congr 1
    by_cases hba : Rt (b - a)
    · rw [ite_eq_left hba, h.2 _ hba]
      by_cases hs : D a (b - a) % 2 = 0 <;> simp [sign, hs]
    · rw [ite_eq_right hba, coord_not _ hba, mul_zero, mul_zero]

private theorem frozen_run (word : List (L × PowerSeries K)) (hw : ∀ p ∈ word, Rt p.1)
    {v : Space (PowerSeries K)} {w : (I → PowerSeries K) × (L → PowerSeries K)}
    (h : FrozenEq v w) : FrozenEq (run v word) (word.foldl step w) := by
  induction word generalizing v w with
  | nil => exact h
  | cons p tail ih =>
    exact ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) (frozen_step h p (hw p (by simp)))

theorem run_coord (c : PowerSeries K) (word : List (L × PowerSeries K))
    (hw : ∀ p ∈ word, Rt p.1) (b : L) (hb : Rt b) :
    coord (run (start c) word) b = (word.foldl step (0, source c)).2 b :=
  (frozen_run word hw (frozen_start c)).2 b hb

end EIC
