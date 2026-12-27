import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Saturation
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Discriminant

noncomputable section
open NumberField Module
open scoped Classical nonZeroDivisors
namespace Qrt2.Field

lemma minkowski_bound :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
        ((Nat.factorial (finrank ℚ K) : ℝ) / (finrank ℚ K : ℝ) ^ finrank ℚ K *
          Real.sqrt |((NumberField.discr K : ℤ) : ℝ)|) < 6 := by
  rw [rank, complex_places, pow_one]
  have hh : |((NumberField.discr K : ℤ) : ℝ)| ≤ 2048 := by
    have hi : |NumberField.discr K| ≤ 2048 := by
      rw [abs_of_neg disc_bounds.2]
      linarith [disc_bounds.1]
    exact_mod_cast hi
  have hs : Real.sqrt |((NumberField.discr K : ℤ) : ℝ)| ≤ 46 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hπ : 4 / Real.pi ≤ 4 / 3.14 := by gcongr; exact Real.pi_gt_d2.le
  calc
    _ ≤ (4 / 3.14) * ((Nat.factorial 4 : ℝ) / (4:ℝ)^4 * 46) := by
      push_cast
      gcongr
    _ < 6 := by norm_num [Nat.factorial]

lemma generated_by_small (P : Ideal O) (hp : P.IsPrime) {a : O}
    (ha : a ∈ P) (hN : (Algebra.norm ℤ a).natAbs.Prime) : Submodule.IsPrincipal P := by
  have hi : Irreducible (Ideal.absNorm (Ideal.span {a})) := by
    rw [Ideal.absNorm_span_singleton]
    exact (Nat.irreducible_iff_nat_prime _).mpr hN
  have hne : Ideal.span {a} ≠ (0 : Ideal O) := (Ideal.irreducible_of_irreducible_absNorm hi).ne_zero
  have hm := (Ideal.isPrime_of_irreducible_absNorm hi).isMaximal hne
  exact ⟨⟨a,(hm.eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr ha)).symm⟩⟩

lemma over_two (P : Ideal O) (hp : P.IsPrime) (h : (2:O) ∈ P) :
    Submodule.IsPrincipal P := by
  have hl : root ∈ P := hp.mem_of_pow_mem 4 (root_fourth.symm ▸ h)
  apply generated_by_small P hp hl
  rw [show root = ofTriple (0,1,0,0) by simp [ofTriple_def],norm_eq]
  decide

lemma residue_root (P : Ideal O) {p : ℕ} (hp : Nat.Prime p) (h : P.absNorm=p) :
    ∃ y : ZMod p, y^4 = 2 := by
  let R := O ⧸ P
  have hc : Nat.card R = p := (Ideal.absNorm_eq_natCard P).symm.trans h
  have hf : Finite R := (Nat.card_pos_iff.mp (hc.symm ▸ hp.pos)).2
  let _ := Fintype.ofFinite R
  let e := (ZMod.ringEquivOfPrime R hp ((Nat.card_eq_fintype_card (α:=R)).symm.trans hc)).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk P)
  exact ⟨f root,by rw [← map_pow,root_fourth,map_ofNat]⟩

instance principal_ring : IsPrincipalIdealRing O := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hbound
  have hlt : (I : Ideal O).absNorm < 6 := by exact_mod_cast hbound.trans_lt minkowski_bound
  let _ : (I : Ideal O).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨p,n,hn,hm,hp',he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (I : Ideal O)
  rw [he] at hlt
  by_cases h2 : p = 2
  · subst p; exact over_two _ hp (by simpa using hm)
  have hlo : 3 ≤ p := by have := hp'.two_le; omega
  have hn1 : n = 1 := by
    by_contra h
    have : (3:ℕ)^2 ≤ p^n := by gcongr <;> omega
    omega
  rw [hn1,pow_one] at he hlt
  obtain ⟨y,hy⟩ := residue_root _ hp' he
  interval_cases p <;> norm_num at hp'
  · exact (by decide : ∀ y : ZMod 3, y^4 ≠ 2) y hy |>.elim
  · exact (by decide : ∀ y : ZMod 5, y^4 ≠ 2) y hy |>.elim

theorem class_one : classNumber K = 1 := NumberField.classNumber_eq_one_iff.mpr principal_ring

end Qrt2.Field
end
