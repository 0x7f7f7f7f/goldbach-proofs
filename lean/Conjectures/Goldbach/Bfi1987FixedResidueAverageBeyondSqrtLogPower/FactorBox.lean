import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowSharp
-- SPDX-License-Identifier: Apache-2.0

/- Factor pairs on a hyperbolic strip. The product of two weights
can be put on either side of the diagonal before the dyadic cut. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

def conv (α β : ℕ → ℂ) (n : ℕ) :=
  ∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2

def sectionBox (L U : ℕ) :=
  ((Icc 1 U) ×ˢ (Icc 1 U)).filter (fun p : ℕ × ℕ => p.1*p.2 ∈ Icc L U)

lemma section_mem {p : ℕ × ℕ} {L U : ℕ} (hl : 0 < L) :
    p ∈ sectionBox L U ↔ L ≤ p.1*p.2 ∧ p.1*p.2 ≤ U := by
  simp only [sectionBox,mem_filter,mem_product,mem_Icc,and_iff_right_iff_imp]
  intro h
  have hp : 0 < p.1*p.2 := hl.trans_le h.1
  have h1 : 0 < p.1 := Nat.pos_of_mul_pos_right hp
  have h2 : 0 < p.2 := Nat.pos_of_mul_pos_left hp
  exact ⟨⟨h1, (Nat.le_mul_of_pos_right _ h2).trans h.2⟩,
    ⟨h2,(Nat.le_mul_of_pos_left _ h1).trans h.2⟩⟩

lemma section_conv (α β g : ℕ → ℂ) {L : ℕ} (U : ℕ) (hl : 0 < L) :
    (∑ n ∈ Icc L U, conv α β n * g n) =
    ∑ p ∈ sectionBox L U, α p.1 * β p.2 * g (p.1*p.2) := by
  have h : ∀ p ∈ sectionBox L U, p.1*p.2 ∈ Icc L U :=
    fun p hp => mem_Icc.mpr ((section_mem hl).mp hp)
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun n hn => ?_
  have he : (sectionBox L U).filter (fun p => p.1*p.2=n) = n.divisorsAntidiagonal := by
    ext p
    rw [mem_filter,section_mem hl,Nat.mem_divisorsAntidiagonal]
    have h1 := mem_Icc.mp hn
    omega
  rw [he,conv,sum_mul]
  exact sum_congr rfl (fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1])

def lower (L a : ℕ) := (L-1)/a + 1

lemma mem_row {a b L U : ℕ} (ha : 0 < a) (hl : 0 < L) :
    b ∈ Ico (lower L a) (U/a+1) ↔ L ≤ a*b ∧ a*b ≤ U := by
  rw [mem_Ico,lower,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul ha,
    Nat.lt_succ_iff,Nat.le_div_iff_mul_le ha,Nat.mul_comm b a]
  omega

lemma section_row {L U a k : ℕ} (hl : 0 < L) (ha : 0 < a) :
    (Icc 1 U).filter (fun b => (a,b) ∈ sectionBox L U ∧ a+k ≤ b) =
    Ico (max (a+k) (lower L a)) (U/a+1) := by
  ext b
  simp only [mem_filter,mem_Icc,section_mem hl,← mem_row ha hl,
    mem_Ico,max_le_iff]
  have hlb : 0 < lower L a := Nat.succ_pos _
  have hub := Nat.div_le_self U a
  omega

def triangle (L U k : ℕ) (α β g : ℕ → ℂ) (a : ℕ) :=
  ∑ b ∈ Ico (max (a+k) (lower L a)) (U/a+1), α a * β b * g (a*b)

lemma triangle_total {L U : ℕ} (hl : 0 < L) (k : ℕ) (α β g : ℕ → ℂ) :
    (∑ p ∈ sectionBox L U with p.1+k ≤ p.2, α p.1*β p.2*g (p.1*p.2)) =
    ∑ a ∈ Icc 1 U, triangle L U k α β g a := by
  let F := fun p : ℕ × ℕ => α p.1 * β p.2 * g (p.1*p.2)
  have he : (sectionBox L U).filter (fun p => p.1+k ≤ p.2) =
      ((Icc 1 U) ×ˢ (Icc 1 U)).filter (fun p => p ∈ sectionBox L U ∧ p.1+k ≤ p.2) := by
    ext p
    simp only [sectionBox,mem_filter]
    tauto
  rw [he,sum_filter,Finset.sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter,section_row hl (mem_Icc.mp ha).1]
  rfl

lemma conv_triangles {L U : ℕ} (hl : 0 < L) (α β g : ℕ → ℂ) :
    (∑ n ∈ Icc L U, conv α β n * g n) =
    (∑ a ∈ Icc 1 U, triangle L U 0 α β g a) + ∑ a ∈ Icc 1 U, triangle L U 1 β α g a := by
  rw [section_conv _ _ _ _ hl,← triangle_total hl,← triangle_total hl,
    ← sum_filter_add_sum_filter_not (sectionBox L U) (fun p => p.1+0 ≤ p.2)]
  congr 1
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro p hp
    simp only [mem_filter,section_mem hl,Prod.fst_swap,Prod.snd_swap] at hp ⊢
    rw [Nat.mul_comm p.2 p.1]
    omega
  · intro p hp
    simp only [mem_filter,section_mem hl,Prod.fst_swap,Prod.snd_swap] at hp ⊢
    rw [Nat.mul_comm p.2 p.1]
    omega
  · intro p _
    simp only [Prod.fst_swap,Prod.snd_swap,Nat.mul_comm p.2 p.1,mul_comm (β _)]

end Conjectures.Goldbach.Maynard11over21.Single
