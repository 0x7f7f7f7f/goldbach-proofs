import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Ampl

private theorem shift_entries {a : ℕ} {A : Type*} [CommRing A]
    (J : Matrix (Fin a) (Fin a) A)
    (hJ : ∀ i j : Fin a, J i j = if j.val = i.val + 1 then 1 else 0)
    (n : ℕ) (i j : Fin a) :
    (J ^ n) i j = if j.val = i.val + n then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Fin.ext_iff, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : j.val = i.val + (n + 1)
    · let k : Fin a := ⟨i.val + n, by omega⟩
      rw [ite_eq_left h, sum_eq_single_of_mem k (mem_univ k)]
      · have hk : j.val = k.val + 1 := by dsimp [k]; omega
        rw [ih, hJ, ite_eq_left hk, ite_eq_left (show k.val = i.val + n from rfl), one_mul]
      · intro b _ hb
        have hne : b.val ≠ i.val + n := fun e => hb (Fin.ext e)
        rw [ih, ite_eq_right hne, zero_mul]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro b _
      rw [ih, hJ]
      split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | omega

theorem central (a:ℕ) (ha:3≤a) (A:Type*) [CommRing A] :
let JA:Matrix (Fin a) (Fin a) A:=fun i j=>if j.val=i.val+1 then 1 else 0
∀ g:Matrix (Fin a) (Fin a) A,
(g*JA=JA*g∧Matrix.det g=1)↔
(∃! c:Fin a→A,g=∑ i,c i • JA^i.val∧∀ i,i.val=0→(c i)^a=1) := by
  intro J g
  let z : Fin a := ⟨0, by omega⟩
  have powJ := shift_entries J (fun _ _ => rfl)
  let P := fun c : Fin a → A => ∑ k, c k • J ^ k.val
  have entry (c : Fin a → A) (i j : Fin a) :
      P c i j = ∑ k : Fin a, c k * (if j.val = i.val + k.val then 1 else 0) := by
    simp only [P, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, powJ]
  have row (c : Fin a → A) (j : Fin a) : P c z j = c j := by
    rw [entry, sum_eq_single_of_mem j (mem_univ j)]
    · simp [z]
    · intro k _ hk
      simp [z, ← Fin.ext_iff, Ne.symm hk]
  have detP (c : Fin a → A) : Matrix.det (P c) = (c z)^a := by
    have ht : (P c).IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      rw [entry]
      apply sum_eq_zero
      intro k _
      rw [ite_eq_right (show j.val ≠ i.val + k.val by omega), mul_zero]
    have hd (i : Fin a) : P c i i = c z := by
      rw [entry, sum_eq_single_of_mem z (mem_univ z)]
      · simp [z]
      · intro k _ hk
        have hk' : k.val ≠ 0 := fun e => hk (Fin.ext e)
        rw [ite_eq_right (show i.val ≠ i.val + k.val by omega), mul_zero]
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  constructor
  · rintro ⟨hc, hd⟩
    have he : g = P (g z) := by
      ext i j
      have eq := congrArg (fun M : Matrix (Fin a) (Fin a) A => M z j)
        ((show Commute g J from hc).pow_right i.val).eq
      change (g * J ^ i.val) z j = (J ^ i.val * g) z j at eq
      rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)
        (f := fun k => (J ^ i.val) z k * g k j)] at eq
      · rw [powJ, ite_eq_left (show i.val = z.val + i.val by simp [z]), one_mul] at eq
        rw [← eq, entry]
        apply sum_congr rfl
        intro k _
        rw [powJ, Nat.add_comm k.val i.val]
      · intro k _ hk
        simp [powJ, z, ← Fin.ext_iff, hk]
    refine ⟨g z, ⟨he, ?_⟩, ?_⟩
    · intro i hi
      have e : i = z := Fin.ext hi
      rw [e, ← detP, ← he, hd]
    · intro c h
      funext j
      exact (row c j).symm.trans (congrArg (fun M : Matrix (Fin a) (Fin a) A => M z j) h.1.symm)
  · rintro ⟨c, ⟨he, hc⟩, _⟩
    change g = P c at he
    rw [he, detP, hc z rfl]
    refine ⟨?_, rfl⟩
    simp only [P, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

end Ampl
