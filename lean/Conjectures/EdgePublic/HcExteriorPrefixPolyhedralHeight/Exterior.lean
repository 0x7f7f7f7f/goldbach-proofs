import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.LinearAlgebra.Matrix.CauchyBinet

-- The Cauchy–Binet formula is due here to Bin Wu (Ember Edison).
namespace PrefixH
open Matrix
variable {F : Type} [Field F] {N : ℕ}

private theorem wedge_mul (A B : Mat F N) (j : Fin (N+1)) :
    wedge (A * B) j = wedge A j * wedge B j := by
  ext I J
  rw [Matrix.mul_apply]
  exact (Matrix.cauchy_binet j.val N (A.submatrix (I.val.orderEmbOfFin I.property) id)
    (B.submatrix id (J.val.orderEmbOfFin J.property))).1

private theorem wedge_one (j : Fin (N+1)) :
    wedge (1 : Mat F N) j = 1 := by
  ext I J
  rw [wedge, Matrix.of_apply, Matrix.one_apply]
  split
  · next h =>
      subst J
      rw [Matrix.submatrix_one _ (I.val.orderEmbOfFin I.property).injective, Matrix.det_one]
  · next h =>
      have hns : ¬ I.val ⊆ J.val := fun hi => h (Subtype.ext
        (Finset.eq_of_subset_of_card_le hi (by rw [I.property, J.property])))
      obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp hns
      have hm : x ∈ Set.range (I.val.orderEmbOfFin I.property) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨i, rfl⟩ := hm
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro k
      rw [Matrix.submatrix_apply, Matrix.one_apply, ite_eq_right]
      exact fun he => hx' (he.symm ▸ J.val.orderEmbOfFin_mem J.property k)

private theorem sum_pick {j : Fin (N+1)} (I : Idx j) (b : Fin N → ℝ) :
    (∑ i ∈ I.val, b i) = ∑ k, b (I.val.orderEmbOfFin I.property k) := by
  symm
  apply Finset.sum_bij (fun i _ => I.val.orderEmbOfFin I.property i)
  · exact fun i _ => I.val.orderEmbOfFin_mem I.property i
  · exact fun _ _ _ _ h => (I.val.orderEmbOfFin I.property).injective h
  · intro x hx
    have hm : x ∈ Set.range (I.val.orderEmbOfFin I.property) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, rfl⟩ := hm
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intros; rfl

private theorem sum_shift (v : AddValuation F (WithTop ℝ)) {ι : Type}
    (s : Finset ι) (f : ι → F) (a b : WithTop ℝ) (h : ∀ i ∈ s, a ≤ v (f i) + b) :
    a ≤ v (∑ i ∈ s, f i) + b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    rcases v.map_add' (f x) (∑ i ∈ s, f i) with ht | ht
    · exact (h x (Finset.mem_insert_self _ _)).trans (add_le_add_left ht b)
    · exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).trans (add_le_add_left ht b)

private theorem prod_val (v : AddValuation F (WithTop ℝ)) {ι : Type}
    (s : Finset ι) (f : ι → F) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_one]
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, v.map_mul, ih]

private theorem entry_le (v : AddValuation F (WithTop ℝ)) (A : Mat F N)
    (b d : Fin N → ℝ)
    (h : ∀ f, normV v b (A.mulVec f) = normV v d f)
    (i k : Fin N) : (d k : WithTop ℝ) ≤ v (A i k) + (b i : WithTop ℝ) := by
  have hh := h (Pi.single k 1)
  rw [Matrix.mulVec_single_one] at hh
  refine le_trans ?_ (show normV v b (A.col k) ≤ v (A i k) + (b i : WithTop ℝ) from
    Finset.inf_le (f := fun t => v (A.col k t) + (b t : WithTop ℝ)) (Finset.mem_univ i))
  rw [hh]
  apply Finset.le_inf
  intro t _
  by_cases ht : t = k
  · subst t
    simp [v.map_one]
  · simp [Pi.single_eq_of_ne ht, v.map_zero]

private theorem minor_le (v : AddValuation F (WithTop ℝ)) (A : Mat F N)
    (b d : Fin N → ℝ)
    (h : ∀ f, normV v b (A.mulVec f) = normV v d f)
    (j : Fin (N+1)) (I J : Idx j) :
    ((∑ i ∈ J.val, d i : ℝ) : WithTop ℝ) ≤
      v (wedge A j I J) + ((∑ i ∈ I.val, b i : ℝ) : WithTop ℝ) := by
  rw [wedge, Matrix.of_apply, Matrix.det_apply', sum_pick J, sum_pick I]
  apply sum_shift
  intro σ _
  have hsign : v (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp | hp <;>
      simp [hp, v.map_one, v.map_neg]
  rw [v.map_mul, hsign, zero_add, prod_val, WithTop.coe_sum, WithTop.coe_sum,
      ← Equiv.sum_comp σ (fun k => (b (I.val.orderEmbOfFin I.property k) : WithTop ℝ)),
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => entry_le v A b d h
    (I.val.orderEmbOfFin I.property (σ k)) (J.val.orderEmbOfFin J.property k)

private theorem wedge_le (v : AddValuation F (WithTop ℝ)) (A : Mat F N)
    (b d : Fin N → ℝ)
    (h : ∀ f, normV v b (A.mulVec f) = normV v d f)
    (j : Fin (N+1)) (z : Idx j → F) :
    normE v d j z ≤ normE v b j ((wedge A j).mulVec z) := by
  apply Finset.le_inf
  intro I _
  rw [Matrix.mulVec, dotProduct]
  apply sum_shift
  intro J hJ
  rw [mul_comm, v.map_mul, add_assoc]
  refine le_trans ?_ (add_le_add_right (minor_le v A b d h j I J) (v (z J)))
  exact Finset.inf_le (f := fun T : Idx j =>
    v (z T) + ((∑ i ∈ T.val, d i : ℝ) : WithTop ℝ)) hJ

private theorem wedge_iso (v : AddValuation F (WithTop ℝ)) (A B : Mat F N)
    (hab : A * B = 1) (hba : B * A = 1) (b d : Fin N → ℝ)
    (h : ∀ f, normV v b (A.mulVec f) = normV v d f)
    (j : Fin (N+1)) (z : Idx j → F) :
    normE v b j ((wedge A j).mulVec z) = normE v d j z := by
  have hi : ∀ f, normV v d (B.mulVec f) = normV v b f := by
    intro f
    rw [← h (B.mulVec f), Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  have he : wedge B j * wedge A j = 1 :=
    (wedge_mul B A j).symm.trans (by rw [hba]; exact wedge_one j)
  have hh := wedge_le v B d b hi j ((wedge A j).mulVec z)
  rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] at hh
  exact le_antisymm hh (wedge_le v A b d h j z)

theorem exterior : ∀ (F : Type) [Field F] (N : ℕ) (j : Fin (N+1)),
 (∀ A B : Mat F N, wedge (A*B) j = wedge A j * wedge B j) ∧
 wedge (1 : Mat F N) j = 1 ∧
 ∀ (v : AddValuation F (WithTop ℝ)) (A : (Mat F N)ˣ) (b d : Fin N → ℝ),
 (∀ f, normV v b ((A : Mat F N).mulVec f) = normV v d f) →
 ∀ z, normE v b j ((wedge (A : Mat F N) j).mulVec z) = normE v d j z := by
  intro F _ N j
  refine ⟨fun A B => wedge_mul A B j, wedge_one (F := F) j, ?_⟩
  intro v A b d h
  exact wedge_iso v A.val A.inv A.val_inv A.inv_val b d h j

end PrefixH
