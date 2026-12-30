import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Nilpotent.Defs

theorem Conjectures.LanglandsBridges.DanusExcursionPairingBlock : (by
  classical
  exact
    ∀ (k I J V : Type) [Field k] [AddCommGroup V] [Module k V]
      (A : I → Module.End k V) (c : I → k) (S : Finset I) (a : I → k)
      (n : I → ℕ) (P : Module.End k V) (L : Module.Dual k V)
      (B : J → Module.End k V) (s : Finset J) (R : J → Module.End k V) (x : V),
      (∀ i j, Function.Commute (A i) (A j)) →
      (∀ i ∈ S, 0 < n i) → (∑ i ∈ S, a i * c i) = 1 →
      P = ∑ i ∈ S, a i • A i → P * P = P →
      (∀ i ∈ S, ((A i - c i • (1 : Module.End k V)) ^ n i) x = 0) →
      (∀ j ∈ s, ∀ y, L (B j y) = 0) →
      (∀ j ∈ s, Commute (R j) (B j)) →
      (∀ j ∈ s, Commute P (R j * B j)) →
      IsNilpotent (1 - P - ∑ j ∈ s, R j * B j) →
      P x = x ∧ (∀ y, L (P y) = L y) ∧
      (L x ≠ 0 → ∃ v ∈ LinearMap.range P, L v = 1)) := by
  classical
  intro k I J V _ _ _ A c S a n P L B s R x hc _ ha hp he hx hb hr hpr hnil
  have aux (T : Finset I) (ht : T ⊆ S) :
      x ∈ Module.End.genEigenspace (∑ i ∈ T, a i • A i) (∑ i ∈ T, a i * c i) ⊤ := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, Module.End.mem_genEigenspace_top]
      exact ⟨1, by simp⟩
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have h : Commute (a i • A i) (∑ j ∈ T, a j • A j) := by
        apply Commute.sum_right
        intro j _
        exact ((show Commute (A i) (A j) from LinearMap.ext (hc i j)).smul_left _).smul_right _
      have hh := Module.End.genEigenspace_inf_le_add _ _ (a i * c i) (∑ j ∈ T, a j * c j) ⊤ ⊤ h
      rw [top_add] at hh
      apply hh
      refine ⟨Module.End.genEigenspace_le_smul (A i) (c i) (a i) ⊤ ?_, ih (fun j hj => ht (Finset.mem_insert_of_mem hj))⟩
      exact Module.End.mem_genEigenspace_top.mpr ⟨n i,hx i (ht (Finset.mem_insert_self _ _))⟩
  have h := aux S (by exact fun _ h => h)
  rw [← hp,ha,Module.End.mem_genEigenspace_top] at h
  obtain ⟨m,hm⟩ := h
  rw [LinearMap.mem_ker,one_smul] at hm
  have px : P x = x := by
    suffices ∀ t : ℕ, ((P - 1)^t) x = 0 → P x = x from this m hm
    intro t
    induction t with
    | zero => simp; intro hz; rw [hz,map_zero]
    | succ t ih =>
      rw [pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero]
      cases t with
      | zero => simp
      | succ t =>
        have hz : P * (P - 1) ^ (t+1) = 0 := by
          rw [pow_succ',← mul_assoc,mul_sub,he,mul_one,sub_self,zero_mul]
        intro e
        apply ih
        rw [← e,← mul_apply_eq_comp,hz]
        rfl
  let D := ∑ j ∈ s, R j * B j
  let N := 1 - P - D
  have hn : Commute P N := ((Commute.one_right P).sub_right (Commute.refl P)).sub_right (Commute.sum_right _ _ _ hpr)
  have hd (y : V) : L (D y) = 0 := by
    dsimp [D]
    rw [LinearMap.coe_sum,Finset.sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [(hr j hj).eq,mul_apply_eq_comp,hb j hj]
  have hl (y : V) : L (P y) = L y := by
    have eq (t : ℕ) (z : V) (hz : P z = 0) : L ((N ^ t) z) = L z := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hh : P ((N^t) z) = 0 := by rw [← mul_apply_eq_comp,(hn.pow_right t).eq,mul_apply_eq_comp,hz,map_zero]
        rw [pow_succ',mul_apply_eq_comp]
        change L ((N^t) z - P ((N^t) z) - D ((N^t) z)) = _
        rw [map_sub,map_sub,hd,hh,map_zero,sub_zero,sub_zero,ih]
    obtain ⟨t,ht⟩ := hnil
    have ht' : N ^ t = 0 := ht
    have hy := eq t (y - P y) (by rw [map_sub,← mul_apply_eq_comp,he,sub_self])
    rw [ht',LinearMap.zero_apply,map_zero,map_sub] at hy
    exact (sub_eq_zero.mp hy.symm).symm
  refine ⟨px,hl,fun h => ⟨(L x)⁻¹ • x,?_,?_⟩⟩
  · exact ⟨(L x)⁻¹ • x,by rw [map_smul,px]⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]
