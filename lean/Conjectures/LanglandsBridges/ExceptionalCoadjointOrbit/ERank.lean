import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Data
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ETable
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ETangent
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EInverse

noncomputable section
open scoped Classical
namespace ECO

variable {a : Fin 120 → Vec 8}

namespace Rank8

variable {k : Type} [Field k] {d : ℕ} {x : Fin 120 → k}

private theorem restrict_tangent (ha : Good 5 a)
    (hx : ∀ j, ∑ i, tangent a k 5 i j * x i = 0) {r : Row} (j : Slot 8 120)
    (hj : ∀ i, tangent a k 5 i j = if wt a i = d then (entry r (a i) : k) else 0) :
    ∑ u ∈ (eBlock d).toFinset, (entry r u : k) * x (idx a u) = 0 := by
  calc
    _ = ∑ u ∈ (eBlock d).toFinset, (entry r (a (idx a u)) : k) * x (idx a u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [eBlock_idx ha (List.mem_toFinset.mp hu)]
    _ = ∑ i with wt a i = d, (entry r (a i) : k) * x i :=
      (eBlock_sum_finset ha d (fun i => (entry r (a i) : k) * x i)).symm
    _ = ∑ i, tangent a k 5 i j * x i := by
      rw [Finset.sum_filter]
      simp only [hj, ite_mul, zero_mul]
    _ = 0 := hx j

private theorem neg_tangent (ha : Good 5 a) (hd : 0 < d) {v : Vec 8}
    (hv : v ∈ eBlock (d - 1)) (i : Fin 120) :
    tangent a k 5 i (.inr (false, idx a v)) =
      if wt a i = d then (entry (.neg v) (a i) : k) else 0 := by
  rw [e8_tangent_neg k ha, eBlock_idx ha hv, entry]
  by_cases h : ∃ q : Fin 8, a i - v = e q
  · have he : wt a i = d := by
      obtain ⟨q, hq⟩ := h
      have hi := congrArg ht (sub_eq_iff_eq_add.mp hq)
      rw [ht_add, ht_e, ht_wt ha, eBlock_ht hv] at hi
      omega
    rw [ite_eq_left he, ite_eq_left h, ite_eq_left h, EIC.sign, EIC.sign]
    split <;> simp
  · simp [h]

theorem rows_zero (ha : Good 5 a) (hd : 0 < d) (hq : x (idx a special) = 0)
    (hx : ∀ j, ∑ i, tangent a k 5 i j * x i = 0) (r : Row) (hr : r ∈ rows d) :
    ∑ u ∈ (eBlock d).toFinset, (entry r u : k) * x (idx a u) = 0 := by
  rw [rows] at hr
  split at hr
  · rename_i hd₁
    subst d
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    apply restrict_tangent ha hx (.inl q)
    intro i
    rw [e8_tangent_cart k ha, ht_wt ha, entry, Int.cast_neg]
    simp
  · rcases List.mem_append.mp hr with hm | he
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      exact restrict_tangent ha hx (.inr (false, idx a v)) (neg_tangent ha hd hv)
    · have : r = Row.extra := by
        split at he
        · exact List.mem_singleton.mp he
        · exact (List.not_mem_nil he).elim
      subst r
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = special
      · rw [hu, hq, mul_zero]
      · rw [entry, ite_eq_right hu, Int.cast_zero, zero_mul]

end Rank8

theorem rank8 (ha : Good 5 a) (k : Type) [Field k] [CharP k 5] :
    RankOK a 5 k (idx a ![1,0,1,0,1,1,1,1]) := by
  intro x hq hx
  funext i
  have hi := Rank8.block_zero (d := wt a i)
    (Rank8.leftInverse_checked ⟨wt a i, e_wt_lt ha i⟩) (fun u => x (idx a u))
    (Rank8.rows_zero ha (wt_pos ha i) hq hx) (mem_eBlock_wt ha i)
  rw [idx_a ha] at hi
  exact hi

end ECO
