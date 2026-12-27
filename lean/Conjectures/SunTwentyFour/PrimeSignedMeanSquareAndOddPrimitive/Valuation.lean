import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Defs

/- Split the Jacobi sum according to the valuation of a common prime.
   The hyperbola cuts come from allezgavin's S24 estimate. -/
open Finset S24 S24.XC
open scoped Classical
noncomputable section
namespace OP

private lemma valuation_eq {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hc : d.Coprime p) (j : ℕ) : (p^j*d).factorization p = j := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hd.ne', Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc.symm), add_zero]

def slice (M m b D : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (D/b), if d.Coprime M ∧ d ∣ m then chi (b*d) else 0

private lemma slice_rect {M m b D : ℕ} (hb : 1 ≤ b) :
    slice M m b D =
      ∑ d ∈ Icc 1 D, if b*d ≤ D ∧ d.Coprime M ∧ d ∣ m then chi (b*d) else 0 := by
  have sub : (Icc 1 D).filter (fun d => b*d ≤ D) = Icc 1 (D/b) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hb,mul_comm d b]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left _ hb).trans h.2⟩,h.2⟩⟩
  rw [slice,← sub,sum_filter]
  exact sum_congr rfl (fun d _ => by simp only [ite_and])

lemma portion_slices {p L m : ℕ} (hp : p.Prime) (hm : 0 < m) (hl : m.Coprime L)
    (h4 : ¬ p^4 ∣ m) (D : ℕ) :
    portion m D = ∑ j ∈ range 4,
      if p^j ∣ m then slice (L*p) m (p^j) D else 0 := by
  let R := (range 4 ×ˢ Icc 1 D).filter fun u : ℕ × ℕ =>
    p^u.1 ∣ m ∧ p^u.1*u.2 ≤ D ∧ u.2.Coprime (L*p) ∧ u.2 ∣ m
  have fromR : (∑ u ∈ R, chi (p^u.1*u.2)) =
      ∑ j ∈ range 4, if p^j ∣ m then slice (L*p) m (p^j) D else 0 := by
    unfold R
    rw [sum_filter, sum_product]
    refine sum_congr rfl ?_
    intro j _
    by_cases h : p^j ∣ m
    · rw [ite_eq_left h,slice_rect (pow_pos hp.pos j)]
      simp only [h,true_and]
    · simp [h]
  rw [← fromR, portion_div hm, ← sum_filter]
  symm
  refine sum_bij (fun u _ => p^u.1*u.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j,d⟩ h
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨((Nat.coprime_mul_iff_right.mp h₃).2.symm.pow_left j).mul_dvd_of_dvd_of_dvd h₁ h₄,
        hm.ne'⟩,h₂⟩
  · rintro ⟨j,d⟩ h ⟨i,e⟩ he heq
    have aux : ∀ u ∈ R, (p^u.1*u.2).factorization p = u.1 := by
      intro u hu
      obtain ⟨ha,_,_,hc,_⟩ := mem_filter.mp hu
      exact valuation_eq hp (mem_Icc.mp (mem_product.mp ha).2).1
        (Nat.coprime_mul_iff_right.mp hc).2 _
    have hji : j = i := (aux _ h).symm.trans (heq ▸ aux _ he)
    subst i
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) heq)
  · intro k hk
    obtain ⟨hd,hkD⟩ := mem_filter.mp hk
    have hkd := Nat.dvd_of_mem_divisors hd
    have hkp := Nat.pos_of_mem_divisors hd
    let j := k.factorization p
    let d := k / p^j
    have hkj : p^j ∣ k := Nat.ordProj_dvd k p
    have hmd : p^j ∣ m := dvd_trans hkj hkd
    have he : p^j*d = k := Nat.ordProj_mul_ordCompl_eq_self k p
    have hjs : j < 4 := lt_of_not_ge fun h => h4 (dvd_trans (pow_dvd_pow p h) hmd)
    have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hkp hkj) (pow_pos hp.pos _)
    have hdv : d ∣ m := dvd_trans (Nat.div_dvd_of_dvd hkj) hkd
    have hdL : d.Coprime L := hl.of_dvd_left hdv
    have hdp : d.Coprime p := (Nat.coprime_ordCompl hp hkp.ne').symm
    exact ⟨(j,d),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hjs,
      mem_Icc.mpr ⟨hd0,(Nat.div_le_self ..).trans hkD⟩⟩,hmd,he.le.trans hkD,
      Nat.coprime_mul_iff_right.mpr ⟨hdL,hdp⟩,hdv⟩,he⟩

end OP
end
