import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Ampl
theorem comm : ∀ (F:Type*) [Field F] (p a:ℕ) [Fact p.Prime] [CharP F p],3≤a→p∣a→
let M:=Matrix (Fin a) (Fin a) F
let J:M:=fun i j=>if j.val=i.val+1 then 1 else 0
let Z:M:=fun i j=>if i.val=j.val+1 then (i.val:F) else 0
J*Z-Z*J=1∧Matrix.trace J=0∧Matrix.trace Z=0∧
(∀ A:M,Matrix.trace A=0→Matrix.trace (Z*(A*J-J*A))=0)∧
(∀ c:F,∃ i j:Fin a,j.val < i.val∧(Z+c • (1:M)) i j≠0) := by
  intro F _ p a _ _ ha hd M J Z
  have hc : (a:F)=0 := (CharP.cast_eq_zero_iff F p a).mpr hd
  have hm : J*Z-Z*J=1 := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.mul_apply]
    by_cases e : i=j
    · subst j
      rw [ite_eq_left rfl]
      have l : ∑ k, J i k * Z k i = (i.val:F)+1 := by
        by_cases h : i.val + 1 < a
        · rw [sum_eq_single (⟨i.val+1,h⟩:Fin a)]
          · simp [J,Z]
          · intro k _ hk
            have ne : k.val ≠ i.val+1 := fun hx => hk (Fin.ext hx)
            simp [J,ne]
          · simp
        · have hh : i.val+1=a := by omega
          have he : (i.val:F)+1=0 := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,hh,hc]
          rw [he]
          exact sum_eq_zero fun k _ => by
            have hne : k.val ≠ i.val+1 := by omega
            simp [J,hne]
      have r : ∑ k, Z i k * J k i = (i.val:F) := by
        by_cases h : i.val=0
        · simp [Z,h]
        · rw [sum_eq_single (⟨i.val-1, by omega⟩:Fin a)]
          · simp [Z,J,Nat.sub_add_cancel (show 1 ≤ i.val by omega)]
          · intro k _ hk
            have hn : i.val ≠ k.val+1 := fun hx => hk (Fin.ext (by simp; omega))
            simp [Z,hn]
          · simp
      rw [l,r]
      ring
    have hne : i.val ≠ j.val := fun h => e (Fin.ext h)
    rw [ite_eq_right e, sub_eq_zero]
    apply sum_congr rfl
    intro k _
    simp only [J,Z]
    split_ifs <;> first | omega | simp
  refine ⟨hm,?_,?_,?_,?_⟩
  · rw [Matrix.trace]
    apply sum_eq_zero
    intro i _
    rw [Matrix.diag_apply]
    simp [J]
  · rw [Matrix.trace]
    apply sum_eq_zero
    intro i _
    rw [Matrix.diag_apply]
    simp [Z]
  · intro A hA
    rw [mul_sub,Matrix.trace_sub, Matrix.trace_mul_cycle' Z A J,
      ← mul_assoc, ← mul_assoc, ← Matrix.trace_sub, ← sub_mul,hm,one_mul,hA]
  · intro c
    refine ⟨⟨1,by omega⟩,⟨0,by omega⟩,by simp,?_⟩
    have ne : (⟨1,by omega⟩:Fin a) ≠ ⟨0,by omega⟩ := by simp [Fin.ext_iff]
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_right ne,smul_zero,add_zero]
    simp [Z]
