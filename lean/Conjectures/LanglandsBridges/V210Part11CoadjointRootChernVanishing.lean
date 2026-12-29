import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V210Part11CoadjointRootChernVanishing : (by
  classical
  exact
    ∀ (I : Type) [Fintype I]
      (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
      (pull : R →ₐ[ℚ] S) (a : R) (c : I → S)
      (C : Finset I → ℕ → S),
      let n := Fintype.card I
      (∀ A, C A 0 = 1) →
      (∀ j, C ∅ (j+1) = 0) →
      (∀ (A : Finset I) (i : I), i ∉ A → ∀ j,
        C (insert i A) (j+1) = C A (j+1) + c i * C A j) →
      pull a = C Finset.univ n →
      (pull a = ∏ i, c i) ∧
      ∀ (trace : S →ₗ[ℚ] R) (u : S) (d : ℚ),
        d ≠ 0 → (∀ r, trace (u * pull r) = d • r) →
        ∀ (k : Type) [Field k] (X H : Type)
          (tor : X → H → k) (root : X → I → k)
          (supp : Set X → AddSubgroup S),
          (∀ x, tor x ≠ 0 ∨ root x ≠ 0) →
          (∀ x, ∃ b : H → I → k, ∀ h,
            tor x h + ∑ i, b h i * root x i = 0) →
          supp ∅ = ⊥ → 1 ∈ supp Set.univ →
          (∀ A B : Set X, ∀ r ∈ supp A, ∀ s ∈ supp B,
            r * s ∈ supp (A ∩ B)) →
          (∀ i, c i ∈ supp {x | root x i = 0}) →
          (∀ x, ∃ i, root x i ≠ 0) ∧ a = 0) := by
  classical
  intro I _ R S _ _ _ _ pull a c C n h0 he hi hp
  have ht (A : Finset I) :
      C A A.card = ∏ i ∈ A, c i ∧ ∀ j, A.card < j → C A j = 0 := by
    induction A using Finset.induction_on with
    | empty =>
      constructor
      · simp [h0]
      · intro j hj
        cases j with
        | zero => omega
        | succ j => exact he j
    | @insert i A h ih =>
      rw [Finset.card_insert_of_notMem h]
      constructor
      · rw [hi A i h,ih.2 (A.card+1) (by omega),ih.1,zero_add,Finset.prod_insert h]
      · intro j hj
        cases j with
        | zero => omega
        | succ j =>
          rw [hi A i h,ih.2 (j+1) (by omega),ih.2 j (by omega),mul_zero,zero_add]
  have ha : pull a = ∏ i, c i := hp.trans (ht Finset.univ).1
  refine ⟨ha,?_⟩
  intro tr u d hd htr k _ X H tor root supp hn hr hbot htop hmul hc
  have hroot (x : X) : ∃ i, root x i ≠ 0 := by
    by_contra! hall
    obtain ⟨b,hb⟩ := hr x
    have hz : root x = 0 := funext hall
    apply (hn x).resolve_right (not_not.mpr hz)
    funext j
    simpa [hz] using hb j
  refine ⟨hroot,?_⟩
  have hs (A : Finset I) : (∏ i ∈ A, c i) ∈ supp {x | ∀ i ∈ A, root x i = 0} := by
    induction A using Finset.induction_on with
    | empty => simpa using htop
    | @insert i A h ih =>
      rw [Finset.prod_insert h]
      have heq : {x | ∀ j ∈ insert i A, root x j = 0} =
          {x | root x i = 0} ∩ {x | ∀ j ∈ A, root x j = 0} := by
        ext x
        simp
      rw [heq]
      exact hmul _ _ _ (hc i) _ ih
  have hz := hs Finset.univ
  have heq : {x | ∀ i ∈ (Finset.univ : Finset I), root x i = 0} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi⟩ := hroot x
    exact hi (hx i (Finset.mem_univ _))
  rw [heq,hbot,AddSubgroup.mem_bot] at hz
  have h := (htr a).symm
  rw [ha,hz,mul_zero,map_zero] at h
  calc
    a = d⁻¹ • (d • a) := (inv_smul_smul₀ hd a).symm
    _ = 0 := by rw [h,smul_zero]
