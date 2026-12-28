import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Reg

theorem fusion {A J : Type} [Fintype A] [DecidableEq J] (e : A) (dual : A → A)
    (d : A → ℕ) (T : A → A → A → ℕ) (M : A → J → J →₀ ℕ)
    (hd : ∀ a, 0 < d a)
    (he : ∀ i, M e i = Finsupp.single i 1)
    (hs : ∀ a i j, M (dual a) j i = M a i j)
    (hm : ∀ a b i j, (M b i).sum (fun k n => n*M a k j) = ∑ u, T a b u*M u i j)
    (i : J) :
    let K := Finset.univ.biUnion (fun a => (M a i).support)
    let R := fun a => Matrix.of fun j k : ↥K => (M a k.val j.val : ℂ)
    i ∈ K ∧ (∀ j, j ∈ K ↔ 0 < ∑ a, d a*M a i j) ∧
    (∀ a k, k ∈ K → ∀ j, 0 < M a k j → j ∈ K) ∧
    R e = 1 ∧ (∀ a, R (dual a) = (R a).conjTranspose) ∧
    (∀ a b, R a * R b = ∑ u, (T a b u : ℂ) • R u) := by
  intro K R
  have mem (j : J) : j ∈ K ↔ ∃ a, 0 < M a i j := by
    simp [K, Nat.pos_iff_ne_zero]
  have closed (a : A) (k : J) (hk : k ∈ K) (j : J) (hj : 0 < M a k j) : j ∈ K := by
    obtain ⟨b, hb⟩ := (mem k).mp hk
    have hp : 0 < ∑ u, T a b u * M u i j := by
      rw [← hm, Finsupp.sum]
      exact sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨k, Finsupp.mem_support_iff.mpr hb.ne', Nat.mul_pos hb hj⟩
    obtain ⟨u, _, hu⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
    exact (mem j).mpr ⟨u, pos_of_mul_pos_right hu (Nat.zero_le _)⟩
  refine ⟨(mem i).mpr ⟨e, by simp [he]⟩, ?_, closed, ?_, ?_, ?_⟩
  · intro j
    rw [mem, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [mul_pos_iff_of_pos_left (hd _)]
  · ext j k
    simp [R, he, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  · intro a
    ext j k
    simp [R, hs]
  · intro a b
    ext j k
    have sub : (M b k.val).support ⊆ K := by
      intro l hl
      exact closed b k.val k.property l (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl))
    have hnat : (∑ l : ↥K, M a l.val j.val * M b k.val l.val) =
        ∑ u, T a b u * M u k.val j.val := by
      rw [← hm, Finsupp.sum, sum_coe_sort K (fun l => M a l j.val * M b k.val l)]
      exact (sum_subset sub (f := fun l => M a l j.val * M b k.val l)
        (fun l _ hl => by simp [Finsupp.notMem_support_iff.mp hl])).symm.trans
        (sum_congr rfl (fun _ _ => Nat.mul_comm _ _))
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, R, Matrix.of_apply]
    exact_mod_cast hnat

end Reg
