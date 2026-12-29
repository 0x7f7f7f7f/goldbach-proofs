import Conjectures.TriangleLogSaving.Ek04.Isolated
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Finset ArithmeticFunction Filter
noncomputable section
namespace EK04.Q

abbrev Parts := Finset ℕ

def num (S : Parts) : ℕ := ∏ p ∈ S, p

def wt (S : Parts) : ℝ := (num S : ℝ)⁻¹

def Pr (S : Parts) : Prop := ∀ p ∈ S, Nat.Prime p

variable {S T : Parts}

theorem Pr.sub (h : Pr S) (hst : T ⊆ S) : Pr T := fun p hp => h p (hst hp)

theorem Pr.pos (h : Pr S) : 0 < num S :=
  Finset.prod_pos fun p hp => (h p hp).pos

theorem Pr.factors (h : Pr S) : (num S).primeFactors = S :=
  Nat.primeFactors_prod h

theorem Pr.sqfree (h : Pr S) : Squarefree (num S) := by
  have hsq := Nat.squarefree_prod_primeFactors (num S)
  rw [h.factors] at hsq
  exact hsq

theorem Pr.eq_of_num (h : Pr S) (h' : Pr T) (he : num S = num T) : S = T :=
  h.factors.symm.trans ((congrArg Nat.primeFactors he).trans h'.factors)

theorem Pr.div_rep (h : Pr S) {d : ℕ} (hd : d ∣ num S) : ∃ T ⊆ S, num T = d := by
  refine ⟨d.primeFactors, (Nat.primeFactors_mono hd h.pos.ne').trans h.factors.subset, ?_⟩
  exact Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hd h.sqfree)

theorem num_dvd (hst : S ⊆ T) : num S ∣ num T :=
  Finset.prod_dvd_prod_of_subset _ _ _ hst

theorem num_insert {p : ℕ} (hp : p ∉ S) : num (insert p S) = p * num S :=
  Finset.prod_insert hp

theorem num_union (hd : Disjoint S T) : num (S ∪ T) = num S * num T :=
  Finset.prod_union hd

theorem wt_nonneg (S : Parts) : 0 ≤ wt S := by
  unfold wt
  positivity

theorem wt_insert {p : ℕ} (hp : p ∉ S) : wt (insert p S) = (p:ℝ)⁻¹ * wt S := by
  rw [wt, wt, num_insert hp, Nat.cast_mul, mul_inv]

theorem wt_union (hd : Disjoint S T) : wt (S ∪ T) = wt S * wt T := by
  rw [wt, wt, wt, num_union hd, Nat.cast_mul, mul_inv]

def close (R a b : ℕ) : Prop := a ≤ R^10*b ∧ b ≤ R^10*a

def bad (R : ℕ) (S : Parts) : Finset Parts := by
  classical
  exact S.powerset.filter fun A => ∃ B ⊆ S, B ≠ A ∧ close R (num A) (num B)

theorem mem_bad {R : ℕ} {A : Parts} :
    A ∈ bad R S ↔ A ⊆ S ∧ ∃ B ⊆ S, B ≠ A ∧ close R (num A) (num B) := by
  classical
  simp only [bad, mem_filter, mem_powerset]

def marked (R : ℕ) (σ : ℤ) (S : Parts) : Finset Parts :=
  (S.powerset \ bad R S).filter fun A => moebius (num A) = σ

theorem mem_marked {R : ℕ} {σ : ℤ} {A : Parts} :
    A ∈ marked R σ S ↔ (A ⊆ S ∧ A ∉ bad R S) ∧ moebius (num A) = σ := by
  rw [marked, mem_filter, Finset.mem_sdiff, Finset.mem_powerset]

theorem mark_iso {R Y : ℕ} {σ : ℤ} {A : Parts} (hp : Pr S)
    (hs : num S ≤ Y) (hr : ∀ p ∈ S, R^20 < p) (hA : A ∈ marked R σ S) :
    Isolated R Y σ (num S) (num A) := by
  obtain ⟨⟨hsub,hgood⟩,hsign⟩ := mem_marked.mp hA
  refine ⟨hp.pos,hs,?_,num_dvd hsub,hsign,?_⟩
  · intro p pr pd
    exact hr p (hp.factors ▸ pr.mem_primeFactors pd hp.pos.ne')
  · intro a ha ha1 ha2
    obtain ⟨B,hB,rfl⟩ := hp.div_rep ha
    by_contra he
    exact hgood (mem_bad.mpr ⟨hsub,B,hB,fun h => he (congrArg num h),ha2,ha1⟩)

end EK04.Q
