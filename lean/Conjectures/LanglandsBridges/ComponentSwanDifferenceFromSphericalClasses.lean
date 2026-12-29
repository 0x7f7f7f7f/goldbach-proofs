import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.ComponentSwanDifferenceFromSphericalClasses : (by
  classical
  exact
    ∀ (A W T : Type) [Fintype W] [Fintype T] (n d N : ℕ)
      (e f : W → ℕ) (len : T → ℚ) (h : W → T → ℕ),
      0 < n → 0 < d → 0 < N →
      (∀ w, 0 < e w ∧ 0 < f w) →
      (∀ w t, 0 < h w t ∧ h w t ∣ e w) →
      (∀ t, 0 < len t) → (∑ t, len t) = N →
      let V := Fin n → ℂ
      ∀ (P : A → W → T → Set (Module.End ℂ V))
        (F : A → W → T → Submodule ℂ V),
        (∀ i w t x, (x ∈ F i w t ↔ ∀ g ∈ P i w t, g x = x)) →
        let mult := fun w t => (e w : ℚ) / (h w t : ℚ)
        let deg := ∑ w, (e w : ℚ) * f w
        let swPerm := ∑ t, len t * (deg - ∑ w, (f w : ℚ) * mult w t)
        let rank := fun i w t => (Module.finrank ℂ ↥(F i w t) : ℚ)
        let sw := fun i => ∑ t, len t *
          (deg * n - ∑ w, (f w : ℚ) * mult w t * rank i w t)
        let branch := fun i w => ∑ t, len t * mult w t * ((n : ℚ) - rank i w t)
        let loss := fun i => sw i - n * swPerm
        let tame := fun i => ∀ w t, ∀ g ∈ P i w t, g = 1
        ∀ (num den : A → Bool → Polynomial ℂ) (rest : A → ℚ),
          let degree := fun i b =>
            ((num i b).natDegree : ℚ) - ((den i b).natDegree : ℚ)
          (∀ i b, num i b ≠ 0 ∧ den i b ≠ 0) →
          (∀ i j b, num i b * den j b = num j b * den i b) →
          (∀ i b, degree i b = rest i + (d : ℚ) *
            (if b then (N : ℚ) * deg * n else sw i)) →
          (∀ i, loss i = ∑ w, (f w : ℚ) * branch i w) ∧
          (∀ i, 0 ≤ loss i ∧ (loss i = 0 ↔ tame i)) ∧
          (∀ i, loss i = (N : ℚ) * deg * n -
            (degree i true - degree i false) / d - n * swPerm) ∧
          (∀ i j, loss i = loss j ∧ (tame i ↔ tame j))) := by
  classical
  intro A W T _ _ n d N e f len h _ hd _ hef hh hl _ V P F hf mult deg swPerm rank sw
    branch loss tame num den rest degree hnd hcross hdeg
  let cost := fun i w t => (f w : ℚ) * (len t * mult w t * ((n : ℚ) - rank i w t))
  have hs : ∀ i, loss i = ∑ w, ∑ t, cost i w t := by
    intro i
    dsimp only [loss,sw,swPerm]
    rw [Finset.sum_comm (f := fun w t => cost i w t),Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show len t * (deg * n - ∑ w, (f w : ℚ) * mult w t * rank i w t) -
        n * (len t * (deg - ∑ w, (f w : ℚ) * mult w t)) =
        len t * n * (∑ w, (f w : ℚ) * mult w t) -
        len t * (∑ w, (f w : ℚ) * mult w t * rank i w t) by ring,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun w _ => by dsimp only [cost]; ring)
  have hpos : ∀ w t, 0 < mult w t := fun w t => div_pos (by exact_mod_cast (hef w).1)
    (by exact_mod_cast (hh w t).1)
  have hdim : Module.finrank ℂ V = n := by simp [V]
  have hc : ∀ i w t, 0 ≤ cost i w t := by
    intro i w t
    have hr : rank i w t ≤ (n : ℚ) := by
      dsimp only [rank]
      exact_mod_cast ((F i w t).finrank_le.trans hdim.le)
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (mul_pos (hl t) (hpos w t)).le (sub_nonneg.mpr hr))
  have ht : ∀ i, 0 ≤ loss i ∧ (loss i = 0 ↔ tame i) := by
    intro i
    rw [hs]
    have hw : ∀ w, 0 ≤ ∑ t, cost i w t := fun w => Finset.sum_nonneg fun t _ => hc i w t
    refine ⟨Finset.sum_nonneg fun w _ => hw w,?_,?_⟩
    · intro h0 w t g hg
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hw w)).mp h0 w (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hc i w t)).mp h1 t (Finset.mem_univ _)
      have hr : (n : ℚ) = rank i w t := sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp h2).resolve_left (by exact_mod_cast (hef w).2.ne'))).resolve_left
          (mul_pos (hl t) (hpos w t)).ne')
      have heq : F i w t = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [hdim]
        dsimp only [rank] at hr
        exact_mod_cast hr.symm)
      exact LinearMap.ext fun x => (hf i w t x).mp (by rw [heq]; exact Submodule.mem_top) g hg
    · intro h0
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun t _ => ?_
      have heq : F i w t = ⊤ := top_unique (fun x _ => (hf i w t x).mpr
        (fun g hg => by rw [h0 w t g hg]; rfl))
      have hr : rank i w t = (n : ℚ) := by
        dsimp only [rank]
        rw [heq,finrank_top,hdim]
      simp [cost,hr]
  have he : ∀ i, loss i = (N : ℚ) * deg * n -
      (degree i true - degree i false) / d - n * swPerm := by
    intro i
    rw [hdeg i true,hdeg i false]
    simp only [Bool.false_eq_true,ite_false,ite_true,loss]
    have hdz : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    <;> ring
  refine ⟨fun i => by rw [hs]; simp only [branch,Finset.mul_sum,cost],ht,he,?_⟩
  intro i j
  have heq (b : Bool) : degree i b = degree j b := by
    have eq := congrArg Polynomial.natDegree (hcross i j b)
    rw [Polynomial.natDegree_mul (hnd i b).1 (hnd j b).2,
      Polynomial.natDegree_mul (hnd j b).1 (hnd i b).2] at eq
    dsimp only [degree]
    rw [sub_eq_sub_iff_add_eq_add]
    exact_mod_cast eq
  have eq : loss i = loss j := by rw [he i,he j,heq true,heq false]
  exact ⟨eq,by rw [← (ht i).2, ← (ht j).2,eq]⟩
