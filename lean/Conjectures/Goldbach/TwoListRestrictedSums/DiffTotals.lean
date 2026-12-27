import Conjectures.Goldbach.TwoListRestrictedSums.PackingTotals

/-!
在表间禁止任意有限多个差，可用不同的形状，结论对实际可行总和计数。
-/

open Finset MvPolynomial TwoListRestrictedSumsWeightedSelection TwoListRestrictedSumsSeparatedRanks TwoListRestrictedSumsVandermondeStaircase TwoListRestrictedSumsGridPowers TwoListRestrictedSumsPackingTotals
noncomputable section
namespace TwoListRestrictedSumsDiffTotals

variable {n d t : ℕ} {F : Type} [Field F] {D : Fin n →₀ ℕ} {S : Fin n → Finset F}

def allowed (B : Pair n → Finset F) (x : Fin n → F) : Prop :=
  ∀ i j, i < j → x j - x i ∉ B ⟨i,j⟩

theorem transfer (h : Fits S d t D) (B : Pair n → Finset F)
    (hb : ∀ i j, i < j → (B ⟨i,j⟩).card ≤ d)
    {A : (Fin n → F) → Prop} (ha : ∀ x, allowed B x → A x) :
    t < (sums S A).card := by
  let P := fun e : Pair n => block (sep F e) (B e) d
  have hp : Principal (ones n) (↑(pairs n*d:ℕ)) (∏ e ∈ edges n, P e) (delta F n ^ d) :=
    complete d P fun e he => block_top (sep_top F e) (hb _ _ ((has_edge _ _).mp he))
  apply h.card hp
  intro x he
  apply ha
  intro i j hij
  rw [map_prod,prod_ne_zero_iff] at he
  have hg := outside (he ⟨i,j⟩ ((has_edge i j).mpr hij))
  simpa only [sep,map_sub,eval_X] using hg

/-- 每一对行的禁差只要求不超过同一上界，集合可完全不同。 -/
theorem avoid (h : Fits S d t D) (B : Pair n → Finset F)
    (hb : ∀ i j, i < j → (B ⟨i,j⟩).card ≤ d) : t < (sums S (allowed B)).card :=
  transfer h B hb (fun _ hx => hx)

def overlap [DecidableEq F] (A : Fin n → Finset F) (e : Pair n) : Finset F :=
  (A e.1 ×ˢ A e.2).image fun p => p.1 - p.2

/-- 平移各形状直到两两不交，统计全部位移之和。 -/
theorem pack [DecidableEq F] (h : Fits S d t D) (A : Fin n → Finset F)
    (ha : ∀ i j, i < j → (overlap A ⟨i,j⟩).card ≤ d) :
    t < (sums S fun x => ∀ i j, i < j →
      Disjoint ((A i).image fun a => x i + a) ((A j).image fun b => x j + b)).card := by
  apply transfer h (overlap A) ha
  intro x hx i j hij
  apply disjoint_left.mpr
  intro z hz hu
  obtain ⟨a,ha,hza⟩ := mem_image.mp hz
  obtain ⟨b,hb,hzb⟩ := mem_image.mp hu
  apply hx i j hij
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by dsimp; linear_combination hza - hzb⟩

end TwoListRestrictedSumsDiffTotals
