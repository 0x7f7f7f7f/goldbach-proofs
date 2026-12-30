import Mathlib

theorem Conjectures.LanglandsBridges.V210Part10ResidueJetLatticeTest : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype I] [Fintype J]
      (v : I → J → LaurentSeries k) (N : ℕ),
      (∀ i j m, m < -(N : ℤ) → (v i j).coeff m = 0) →
      ((∀ (a : I → J → Fin N → k),
        ∑ i, ∑ j, HahnSeries.coeff
          (v i j * ∑ l : Fin N, HahnSeries.single (l.val : ℤ) (a i j l)) (-1) = 0) ↔
       (∀ i j, ∃ f : PowerSeries k, (f : LaurentSeries k) = v i j))) := by
  classical
  intro k I J _ _ _ v N hv
  have hco : ∀ (x : LaurentSeries k) (a : Fin N → k),
      HahnSeries.coeff (x * ∑ l : Fin N, HahnSeries.single (l.val : ℤ) (a l)) (-1) = ∑ l : Fin N, x.coeff (-1 - (l.val : ℤ)) * a l := by
    intro x a
    rw [Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := HahnSeries.coeff_mul_single_add (r := a l) (x := x) (a := -1 - (l.val : ℤ)) (b := (l.val : ℤ))
    rw [sub_add_cancel] at h
    exact h
  constructor
  · intro h i j
    have hneg : ∀ m : ℤ, m < 0 → (v i j).coeff m = 0 := by
      intro m hm
      by_cases hmN : m < -(N : ℤ)
      · exact hv i j m hmN
      · let l : Fin N := ⟨(-1 - m).toNat, by omega⟩
        have h1 := h (Pi.single i (Pi.single j (Pi.single l 1)))
        have h2 : ∀ i' j', HahnSeries.coeff (v i' j' * ∑ l' : Fin N, HahnSeries.single (l'.val : ℤ) ((Pi.single i (Pi.single j (Pi.single l 1)) : I → J → Fin N → k) i' j' l')) (-1) =
            if i' = i then (if j' = j then (v i j).coeff m else 0) else 0 := by
          intro i' j'
          rw [hco]
          by_cases hi : i' = i
          · subst hi
            by_cases hj : j' = j
            · subst hj
              rw [if_pos rfl, if_pos rfl, Pi.single_eq_same, Pi.single_eq_same, Finset.sum_eq_single l (fun l' _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero])
                (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, mul_one]
              congr 1
              change -1 - (((-1 - m).toNat : ℕ) : ℤ) = m
              omega
            · rw [if_pos rfl, if_neg hj, Pi.single_eq_same, Pi.single_eq_of_ne hj]
              exact Finset.sum_eq_zero fun l' _ => mul_zero _
          · rw [if_neg hi, Pi.single_eq_of_ne hi]
            exact Finset.sum_eq_zero fun l' _ => mul_zero _
        rw [Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => h2 i' j', Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => if_neg hi)
          (fun h => absurd (Finset.mem_univ i) h), Finset.sum_eq_single j (fun j' _ hj => by rw [if_pos rfl, if_neg hj]) (fun h => absurd (Finset.mem_univ j) h),
          if_pos rfl, if_pos rfl] at h1
        exact h1
    refine ⟨PowerSeries.mk fun n => (v i j).coeff (n : ℤ), HahnSeries.ext (funext fun m => ?_)⟩
    rw [PowerSeries.coeff_coe]
    split_ifs with hm
    · exact (hneg m hm).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  · intro h a
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hco]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨f, hf⟩ := h i j
    rw [← hf, PowerSeries.coeff_coe, if_pos (by omega), zero_mul]
