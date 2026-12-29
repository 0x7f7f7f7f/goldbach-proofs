import Conjectures.TriangleLogSaving.Ek04.QWindow

open Finset ArithmeticFunction Filter
noncomputable section
namespace EK04.Q

def groups (U : ℕ) : ℕ → Finset Parts :=
  Nat.rec (motive := fun _ => Finset Parts) {∅} fun j A =>
    (A ×ˢ ((boxP U j).powersetCard 1999)).image (fun z => z.1 ∪ z.2)

theorem groups_zero (U : ℕ) : groups U 0 = {∅} := rfl

theorem groups_step (U j : ℕ) :
    groups U (j+1) = ((groups U j) ×ˢ ((boxP U j).powersetCard 1999)).image
      (fun z => z.1 ∪ z.2) := rfl

structure Spec (U j : ℕ) (S : Parts) : Prop where
  primes : Pr S
  card : S.card = 1999*j
  lo : ∀ p ∈ S, (2^U)^20 < p
  hi : ∀ p ∈ S, p ≤ 2^(cut U j)
  size : num S ≤ 2^(4000*cut U j)

variable {U j : ℕ} {S T : Parts}

theorem Spec.dis (h : Spec U j S) (ht : T ⊆ boxP U j) : Disjoint S T :=
  disjoint_left.mpr fun p hp hp' => (box_mem (ht hp')).1.not_ge (h.hi p hp)

private theorem twice_le (c n : ℕ) (hn : n ≠ 0) : 2*c ≤ c*2^n := by
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow hn 2)

theorem Spec.step (hu : 1 ≤ U) (h : Spec U j S)
    (ht : T ∈ (boxP U j).powersetCard 1999) : Spec U (j+1) (S ∪ T) := by
  obtain ⟨ht,hk⟩ := mem_powersetCard.mp ht
  have hd := h.dis ht
  have hmul : 2 * cut U j ≤ cut U (j+1) := by
    rw [cut_step]
    exact twice_le (cut U j) 2000 (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (h.primes p) ((box_prime U j).sub ht p)
  · rw [card_union_of_disjoint hd, h.card, hk, Nat.mul_succ]
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact h.lo p hp
    rw [← pow_mul,mul_comm U]
    exact (Nat.pow_le_pow_right (by decide) (cut_lo hu j)).trans_lt (box_mem (ht hp)).1
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (h.hi p hp).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (box_mem (ht hp)).2
  · have hs : num T ≤ 2^(cut U (j+1)*1999) := by
      refine (Finset.prod_le_prod (s := T) (f := id)
        (g := fun _ => 2^(cut U (j+1))) (fun p hp => (box_mem (ht hp)).2)).trans_eq ?_
      rw [prod_const,hk,pow_mul]
    rw [num_union hd]
    refine (Nat.mul_le_mul h.size hs).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem spec_of_mem (hu : 1 ≤ U) (h : S ∈ groups U j) : Spec U j S := by
  induction j generalizing S with
  | zero =>
    rw [groups_zero,mem_singleton] at h
    subst S
    refine ⟨by simp [Pr], by simp, by simp, by simp, ?_⟩
    rw [num,prod_empty]
    exact Nat.one_le_pow _ _ (by decide)
  | succ j ih =>
    rw [groups_step] at h
    obtain ⟨⟨A,B⟩,hm,rfl⟩ := mem_image.mp h
    exact (ih (mem_product.mp hm).1).step hu (mem_product.mp hm).2

theorem groups_sum (hu : 1 ≤ U) (j : ℕ) (f : Parts → ℝ) :
    (∑ S ∈ groups U (j+1), f S) =
      ∑ S ∈ groups U j, ∑ T ∈ (boxP U j).powersetCard 1999, f (S ∪ T) := by
  have inj : Set.InjOn (fun z : Parts × Parts => z.1 ∪ z.2)
      ↑(groups U j ×ˢ (boxP U j).powersetCard 1999) := by
    rintro ⟨A,B⟩ h ⟨C,D⟩ h' he
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hc,hd⟩ := mem_product.mp h'
    have hAD := (spec_of_mem hu ha).dis (mem_powersetCard.mp hd).1
    have hCB := (spec_of_mem hu hc).dis (mem_powersetCard.mp hb).1
    change A ∪ B = C ∪ D at he
    refine Prod.ext ?_ ?_
    · apply Subset.antisymm
      · intro x hx
        have hm : x ∈ C ∪ D := he ▸ mem_union_left B hx
        exact (mem_union.mp hm).resolve_right (disjoint_left.mp hAD hx)
      · intro x hx
        have hm : x ∈ A ∪ B := he.symm ▸ mem_union_left D hx
        exact (mem_union.mp hm).resolve_right (disjoint_left.mp hCB hx)
    · apply Subset.antisymm
      · intro x hx
        have hm : x ∈ C ∪ D := he ▸ mem_union_right A hx
        exact (mem_union.mp hm).resolve_left (disjoint_left.mp hCB.symm hx)
      · intro x hx
        have hm : x ∈ A ∪ B := he.symm ▸ mem_union_right C hx
        exact (mem_union.mp hm).resolve_left (disjoint_left.mp hAD.symm hx)
  rw [groups_step,sum_image inj,sum_product]

end EK04.Q
