import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EKernel
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightRoot

noncomputable section
open scoped Classical Matrix
namespace ECO

namespace TopPaths

private def startVec : Vec 8 := ![6,3,4,2,5,4,3,2]
private def endVec : Vec 8 := ![1,1,1,0,1,1,0,0]

-- Only the seven height-six generators occur. A path from a negative root stays
-- negative as long as the remaining total shift is smaller than its absolute height.
private def paths : ℕ → Vec 8 → ℤ
  | 0, x => if x = endVec then -1 else 0
  | d + 1, x => ∑ t : Fin 7, ekVals t *
      (if EIC.Rt (-x + ekRoots t) then EIC.sign ℤ (ekRoots t) (-x) * paths d (x - ekRoots t)
        else 0)

private theorem at_start : paths 4 startVec = 24 := by decide +kernel

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

private theorem descend (ha : Good 5 a) {x y : Vec 8}
    (hd : ht y < ht x) (he : EIC.Rt (-x + y)) : a (idx a (x - y)) = x - y := by
  have hx : x - y ∈ Set.range a := by
    rcases (isRoot_eight ha _).mpr he with ⟨i, hi⟩ | h
    · have hg := ht_pos ha i
      rw [hi, ht_add, ht_neg] at hg
      omega
    · rw [neg_add, neg_neg, ← sub_eq_add_neg] at h
      exact h
  obtain ⟨i, hi⟩ := hx
  rw [← hi, idx_a ha]

private theorem column (ha : Good 5 a) (w : Slot 8 120 → S) (i j : Fin 120)
    (hd : ht (a i) < ht (a j)) :
    (w ᵥ* gen a S 5 i) (.inr (false, j)) =
      if EIC.Rt (-a j + a i) then
        EIC.sign S (a i) (-a j) * w (.inr (false, idx a (a j - a i))) else 0 := by
  have hn : root a (.inr (false, j)) ≠ -a i :=
    neg_injective.ne (fun he => hd.ne (congrArg ht he.symm))
  have hneg : ht (-a j + a i) < 0 := by rw [ht_add, ht_neg]; omega
  have nz : -a j + a i ≠ 0 := by
    intro he
    rw [he, ht_zero] at hneg
    omega
  have hgen (k : Slot 8 120) :
      gen a S 5 i k (.inr (false, j)) =
        if root a k = -a j + a i then EIC.sign S (a i) (-a j) else 0 :=
    gen_inr_eight S ha i k (false, j) hn
  simp only [Matrix.vecMul, dotProduct, hgen]
  by_cases he : EIC.Rt (-a j + a i)
  · let l : Slot 8 120 := .inr (false, idx a (a j - a i))
    have hl : root a l = -a j + a i := by
      rw [show root a l = -a (idx a (a j - a i)) by rfl,
        descend ha hd he, sub_eq_add_neg, neg_add, neg_neg]
    rw [ite_eq_left he, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · rw [ite_eq_left hl, mul_comm]
    · intro k _ hk
      have hne : root a k ≠ -a j + a i := by
        intro h
        exact hk (root_unique ha (h.trans hl.symm) (hl ▸ nz))
      rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro k _
    have hne : root a k ≠ -a j + a i := by
      intro h
      cases k with
      | inl q => exact nz h.symm
      | inr t => exact he (h ▸ root_eight ha t)
    rw [ite_eq_right hne, mul_zero]

private theorem paths_eq (ha : Good 5 a) (S : Type) [CommRing S] (d : ℕ) (j : Fin 120)
    (hd : 6 * (d : ℤ) < ht (a j)) :
    (ew8 a S ᵥ* combo a 5 (ek a S) ^ d) (.inr (false, j)) = (paths d (a j) : S) := by
  induction d generalizing j with
  | zero =>
    have hend : a (idx a endVec) = endVec := by
      apply idx_eq ha
      rw [B_eight]
      decide +kernel
    have he : j = idx a endVec ↔ a j = endVec := by
      constructor
      · rintro rfl
        exact hend
      · intro hj
        exact ha.1 (hj.trans hend.symm)
    rw [pow_zero, Matrix.vecMul_one, paths]
    change (if (.inr (false, j) : Slot 8 120) = .inr (false, idx a endVec)
      then (-1 : S) else 0) = _
    simp [he]
  | succ d ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, paths, Int.cast_sum]
    nth_rw 2 [combo_ek a S]
    rw [Matrix.vecMul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro t _
    have hht := ekRoots_height t
    have hlt : ht (a (idx a (ekRoots t))) < ht (a j) := by rw [ekRoots_idx ha]; omega
    rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, column ha _ _ _ hlt,
      ekRoots_idx ha, Int.cast_mul]
    by_cases h : EIC.Rt (-a j + ekRoots t)
    · have hs := descend ha (show ht (ekRoots t) < ht (a j) by omega) h
      have hl : 6 * (d : ℤ) < ht (a (idx a (a j - ekRoots t))) := by
        rw [hs, sub_eq_add_neg, ht_add, ht_neg]
        omega
      rw [ite_eq_left h, ite_eq_left h, ih _ hl, hs, Int.cast_mul]
      simp [EIC.sign]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

end TopPaths

open TopPaths in
theorem ew8_pow {a : Fin 120 → Vec 8} (ha : Good 5 a) (S : Type) [CommRing S] :
    (ew8 a S ᵥ* combo a 5 (ek a S) ^ 4) (ej8 a) = 24 := by
  have hs : a (idx a startVec) = startVec := by
    apply idx_eq ha
    rw [B_eight]
    decide +kernel
  have hh : 6 * ((4 : ℕ) : ℤ) < ht (a (idx a startVec)) := by rw [hs]; decide +kernel
  change (ew8 a S ᵥ* combo a 5 (ek a S) ^ 4) (.inr (false, idx a startVec)) = 24
  rw [paths_eq ha S 4 _ hh, hs, at_start]
  norm_num

end ECO
