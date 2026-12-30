import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusSectionGysinExpansion : (by
  classical
  exact
    ∀ (k R V : Type) [Field k] [CommRing R] [Algebra k R]
      [AddCommGroup V] [Module k V] (I : Type) [Fintype I] [DecidableEq I]
      (p : I → R) (T : R →ₗ[k] V) (t : ℕ),
      (∀ s : Finset I, t < s.card → T (∏ i ∈ s, p i) = 0) →
      T 1 = ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset I => s.card ≤ t),
        T ((∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1-p i))) := by
  classical
  intro k R V _ _ _ _ _ I _ _ p T t h
  have hz (s : Finset I) (hs : t < s.card) :
      T ((∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1-p i)) = 0 := by
    have aux (r : Finset I) (hr : Disjoint s r) :
        T ((∏ i ∈ s,p i) * ∏ i ∈ r, (1-p i)) = 0 := by
      have exp := Finset.prod_add (fun i => -p i) (fun _ => (1:R)) r
      simp only [prod_const_one,mul_one,neg_add_eq_sub] at exp
      rw [exp,Finset.mul_sum,map_sum]
      apply sum_eq_zero
      intro u hu
      rw [prod_neg, mul_left_comm,← prod_union (hr.mono_right (mem_powerset.mp hu))]
      have z := h (s ∪ u) (lt_of_lt_of_le hs (card_le_card subset_union_left))
      rcases Nat.even_or_odd u.card with e|e
      · rw [e.neg_one_pow,one_mul,z]
      · rw [e.neg_one_pow,neg_one_mul,map_neg,z,neg_zero]
    exact aux sᶜ disjoint_compl_right
  have eq := Finset.prod_add p (fun i => 1 - p i) univ
  simp only [add_sub_cancel,prod_const_one,← Finset.compl_eq_univ_sdiff] at eq
  conv_lhs => rw [eq,map_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro s hs hn
  apply hz
  simpa [hs] using hn
