import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilChart

theorem triangular {K:Type} [Field K] {n m d:ℕ}
    (s:Fin n ↪ Fin m) (P:Fin m → MvPolynomial (Fin n) K)
    (β:Fin n → Fin d → ℤ) (α:Fin m → Fin d → ℤ) (η:Fin d → ℤ)
    (hpos:∀ i,α (s i)=β i ∧ 0<∑ z,β i z*η z)
    (hsort:∀ i j,i<j → (∑ z,β i z*η z)≤∑ z,β j z*η z)
    (hneg:∀ j,j∉Set.range s → (∑ z,α j z*η z)≤0)
    (h0:∀ j,(P j).coeff 0=0)
    (h1:∀ j i,(P j).coeff (Finsupp.single i 1)=if s i=j then 1 else 0)
    (hw:∀ j (q:Fin n →₀ ℕ),(P j).coeff q≠0 → ∀ z,∑ i,(q i:ℤ)*β i z=α j z) :
    (∀ j,j∉Set.range s → P j=0) ∧
    (∃ Q:∀ i:Fin n,MvPolynomial (Fin i.val) K,∀ i,
      P (s i)=MvPolynomial.X i+MvPolynomial.rename
        (fun j:Fin i.val => (⟨j.val,lt_trans j.isLt i.isLt⟩:Fin n)) (Q i)) := by
  let w := fun i => ∑ z, β i z * η z
  have wp (i) : 0 < w i := (hpos i).2
  have deg (j) (q : Fin n →₀ ℕ) (hq : (P j).coeff q ≠ 0) :
      ∑ k, (q k : ℤ) * w k = ∑ z, α j z * η z := by
    simp only [w, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul, hw j q hq z]
  constructor
  · intro j hj
    apply MvPolynomial.ext
    intro q
    rw [AddMonoidAlgebra.coeff_zero]
    by_contra hq
    have hne : ∃ k, q k ≠ 0 := by
      by_contra! h
      exact hq ((show q = 0 from Finsupp.ext h) ▸ h0 j)
    obtain ⟨k, hk⟩ := hne
    have hp : 0 < ∑ l, (q l : ℤ) * w l :=
      Finset.sum_pos' (fun l _ => mul_nonneg (by simp) (wp l).le)
        ⟨k, mem_univ _, mul_pos (by omega) (wp k)⟩
    exact (hneg j hj).not_gt (deg j q hq ▸ hp)
  · have sub (i : Fin n) : ∃ Q : MvPolynomial (Fin i.val) K,
        MvPolynomial.rename (fun j : Fin i.val => (⟨j.val,lt_trans j.isLt i.isLt⟩ : Fin n)) Q =
          P (s i) - MvPolynomial.X i := by
      apply MvPolynomial.exists_rename_eq_of_vars_subset_range
      · exact fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
      intro k hk
      obtain ⟨q, hq, hkq⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hk
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X] at hq
      have ne (l : Fin n) : q ≠ Finsupp.single l 1 := by
        rintro rfl
        by_cases h : l = i
        · subst l
          simp [h1] at hq
        · have h' : Finsupp.single i (1 : ℕ) ≠ Finsupp.single l 1 := by
            intro e
            have := DFunLike.congr_fun e l
            simp [Ne.symm h] at this
          simp [h1, h', h] at hq
      rw [ite_eq_right (ne i).symm, sub_zero] at hq
      have eq := deg (s i) q hq
      rw [(hpos i).1] at eq
      have hk' : q k ≠ 0 := Finsupp.mem_support_iff.mp hkq
      let t : Fin n →₀ ℕ := Finsupp.single k 1
      have le (l : Fin n) : t l ≤ q l := by
        simp only [t, Finsupp.single_apply]
        split
        · subst l
          omega
        · exact Nat.zero_le _
      have ex : ∃ l, t l < q l := by
        by_contra! h
        exact ne k (Finsupp.ext fun l => le_antisymm (h l) (le l))
      obtain ⟨l, hl⟩ := ex
      have lt : (∑ a, (t a : ℤ) * w a) < ∑ a, (q a : ℤ) * w a :=
        Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (by exact_mod_cast le a) (wp a).le)
          ⟨l, mem_univ _, mul_lt_mul_of_pos_right (by exact_mod_cast hl) (wp l)⟩
      rw [eq] at lt
      have ltw : w k < w i := by simpa [t, Finsupp.single_apply] using lt
      have hki : k < i := by
        by_contra! h
        rcases h.eq_or_lt with e | e
        · exact ltw.ne (congrArg w e.symm)
        · exact ltw.not_ge (hsort i k e)
      exact ⟨⟨k.val,hki⟩, rfl⟩
    choose Q hQ using sub
    exact ⟨Q, fun i => by rw [hQ, add_sub_cancel]⟩

end NilChart
