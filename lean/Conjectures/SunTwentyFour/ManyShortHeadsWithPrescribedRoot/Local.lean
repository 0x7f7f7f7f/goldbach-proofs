import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
open scoped ComplexConjugate
namespace Heads

theorem root_poly (a r : ℕ) : periodic (poly a r) := by
  intro q i j h
  have e := ((h.add_right 1).mul_left 96).add_left r
  exact ((e.mul ((e.mul_left 6).add_left a)).pow 2).add_left (a^4)

private theorem roots_mul (P : ℕ → ℕ) (hp : periodic P) (n a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    roots P n (a*b) = roots P n a * roots P n b := by
  unfold roots
  rw [← card_product]
  refine card_bij (fun i _ => (i % a, i % b)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨u,v⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h).mpr (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i ha),
      u.trans (hp a _ _ (Nat.mod_modEq i a).symm)⟩, mem_filter.mpr ⟨mem_range.mpr
      (Nat.mod_lt i hb), v.trans (hp b _ _ (Nat.mod_modEq i b).symm)⟩⟩
  · intro i hi j hj e
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨li,ei⟩ := mem_filter.mp hi
    obtain ⟨lj,ej⟩ := mem_filter.mp hj
    obtain ⟨u,v⟩ := (Nat.chineseRemainder h i j).property
    refine ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul h i j ha.ne' hb.ne'),
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨ei.trans (hp a _ _ u.symm), ej.trans (hp b _ _ v.symm)⟩⟩,Prod.ext ?_ ?_⟩
    · exact Eq.trans u (Nat.mod_eq_of_lt (mem_range.mp li))
    · exact Eq.trans v (Nat.mod_eq_of_lt (mem_range.mp lj))

theorem ram_mul (P : ℕ → ℕ) (hp : periodic P) (n a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    ram P n (a*b) = ram P n a * ram P n b := by
  let F := fun d : ℕ × ℕ =>
    (ArithmeticFunction.moebius (a*b/(d.1*d.2)) : ℤ) * (roots P n (d.1*d.2) : ℝ)
  unfold ram
  rw [h.divisors_mul, sum_map, sum_mul_sum]
  change ∑ d ∈ (a.divisors ×ˢ b.divisors).attach, F d.val = _
  rw [sum_attach, sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have u := Nat.dvd_of_mem_divisors hi
  have v := Nat.dvd_of_mem_divisors hj
  dsimp only [F]
  rw [Nat.mul_div_mul_comm u v, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    ((h.of_dvd_left (Nat.div_dvd_of_dvd u)).of_dvd_right (Nat.div_dvd_of_dvd v)),
    roots_mul P hp n i j (Nat.pos_of_dvd_of_pos u ha) (Nat.pos_of_dvd_of_pos v hb)
      ((h.of_dvd_left u).of_dvd_right v), Nat.cast_mul, Int.cast_mul]
  ring

private theorem roots_one (P : ℕ → ℕ) (n : ℕ) : roots P n 1 = 1 := by
  simp [roots, Nat.ModEq, Nat.mod_one, filter_singleton]

theorem ram_one (P : ℕ → ℕ) (n : ℕ) : ram P n 1 = 1 := by
  simp [ram, roots_one]

private theorem ram_pow (P : ℕ → ℕ) (n p k : ℕ) (hp : p.Prime) :
    ram P n (p^(k+1)) = (roots P n (p^(k+1)) : ℝ) - roots P n (p^k) := by
  unfold ram
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_succ,
    Nat.pow_div (le_refl _) hp.pos, Nat.pow_div (Nat.le_succ k) hp.pos]
  have hz : ∀ i ∈ range k, ArithmeticFunction.moebius (p^(k+1)/p^i) = 0 := by
    intro i hi
    have := mem_range.mp hi
    rw [Nat.pow_div (by omega) hp.pos, ArithmeticFunction.moebius_apply_prime_pow hp
      (by omega), ite_eq_right (by omega)]
  rw [sum_eq_zero (fun i hi => by rw [hz i hi, Int.cast_zero, zero_mul])]
  simp [ArithmeticFunction.moebius_apply_prime hp]
  ring

private theorem roots_step (P : ℕ → ℕ) (hP : periodic P) (n p d : ℕ) (hd : 0 < d) :
    roots P n (d*p) ≤ roots P n d * p := by
  unfold roots
  conv_rhs => rhs; rw [← card_range p]
  rw [← card_product]
  refine card_le_card_of_injOn (fun i => (i % d, i / d)) ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hd),
      (h2.of_dvd (dvd_mul_right d p)).trans (hP d _ _ (Nat.mod_modEq i d).symm)⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact mem_range.mp h1))⟩
  · intro i _ j _ hij
    have h := Prod.mk.inj hij
    exact (Nat.mod_add_div i d).symm.trans (by rw [h.1, h.2, Nat.mod_add_div])

private theorem three (a r n : ℕ) (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    roots (poly a r) n 3 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply hn
  apply (mem_filter.mp hi).2.trans
  have h : step r i ≡ step r 0 [MOD 3] := by
    simp [step, Nat.ModEq, Nat.add_mod, Nat.mul_mod]
  exact ((h.mul ((h.mul_left 6).add_left a)).pow 2).add_left (a^4)

open Polynomial in
private theorem four (a r n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Heads.roots (poly a r) n p ≤ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := (ZMod.isUnit_iff_coprime 2 p).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    simpa using h.ne_zero
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h := (ZMod.isUnit_iff_coprime 3 p).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    simpa using h.ne_zero
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2*3 by norm_num]
    exact mul_ne_zero h2 h3
  have h96 : (96 : ZMod p) ≠ 0 := by
    rw [show (96 : ZMod p) = 2^5*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  let F : (ZMod p)[X] := (X * (C (a : ZMod p) + C 6 * X))^2 - C ((n : ZMod p) - a^4)
  have hd : F.natDegree = 4 := by
    have hq : (C (a : ZMod p) + C 6 * X).natDegree = 1 := by
      rw [natDegree_C_add, natDegree_C_mul h6, natDegree_X]
    have hq0 : C (a : ZMod p) + C 6 * X ≠ 0 := fun e => by rw [e, natDegree_zero] at hq; contradiction
    unfold F
    rw [natDegree_sub_C, natDegree_pow, natDegree_mul X_ne_zero hq0, hq, natDegree_X]
  have hf : F ≠ 0 := fun e => by simp [e] at hd
  refine le_trans ?_ (F.roots.toFinset_card_le.trans ((card_roots' F).trans hd.le))
  unfold Heads.roots
  refine card_le_card_of_injOn (fun i => (step r i : ZMod p)) ?_ ?_
  · intro i hi
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp hi).2
    simp only [poly, yy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
    simp only [IsRoot, F, eval_sub, eval_pow, eval_mul, eval_X, eval_add, eval_C, e]
    ring
  · intro i hi j hj hij
    simp only [step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hij
    have hij := add_right_cancel (mul_left_cancel₀ h96 (add_left_cancel hij))
    exact ((ZMod.natCast_eq_natCast_iff i j p).mp hij).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

private theorem num_bound (p : ℕ) (h5 : 5 ≤ p) :
    (1 - 1/(p:ℝ))^12 ≤ 1 - 4/(p:ℝ) := by
  by_cases h : p < 7
  · interval_cases p <;> norm_num
  have h7 : (7 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_lt h
  have hp : (0 : ℝ) < p := by linarith
  have ha : 0 ≤ 1 - 1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hb : 0 < 1 + 12/(p:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hb
  calc
    _ ≤ (1-1/(p:ℝ))^12 * (1 + 1/(p:ℝ))^12 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [div_eq_mul_inv] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/(p:ℝ) by linarith [div_pos (show (0:ℝ)<1 by norm_num) hp]) 12
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1/(p:ℝ))])
    _ ≤ _ := by field_simp; nlinarith

private theorem main_bound (P : ℕ → ℕ) (hP : periodic P) (n p : ℕ) (hp : p.Prime)
    (hr : roots P n p ≤ 4)
    (ht : (1 - 1/(p:ℝ))^12 ≤ 1 - (roots P n p : ℝ)/p) :
    (∀ k : ℕ, 0 < k → |ram P n (p^k) / (p:ℝ)^k| ≤ 5 / p) ∧
    (∀ l : ℕ, (1 - 1/(p:ℝ))^12 ≤
      ∑ k ∈ range (l+1), χ (p^k) * ram P n (p^k) / (p:ℝ)^k) := by
  let D := fun k : ℕ => (roots P n (p^k) : ℝ)/(p:ℝ)^k
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h0 : (0 : ℝ) < p := by linarith
  have dn (k) : 0 ≤ D k := by unfold D; positivity
  have d0 : D 0 = 1 := by simp [D, roots_one]
  have down : Antitone D := by
    apply antitone_nat_of_succ_le
    intro k
    unfold D
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, pow_succ]
    have e : (roots P n (p^k*p) : ℝ) ≤ roots P n (p^k) * (p:ℝ) := by
      exact_mod_cast roots_step P hP n p (p^k) (pow_pos hp.pos _)
    exact (mul_le_mul_of_nonneg_right e (pow_nonneg h0.le k)).trans_eq (by ring)
  have d1 : D 1 ≤ 4 / p := by
    simp only [D,pow_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) h0.le
  have dt : (1 - 1/(p:ℝ))^12 ≤ 1 - D 1 := by simpa only [D,pow_one] using ht
  have de (k : ℕ) : ram P n (p^(k+1)) / (p:ℝ)^(k+1) = D (k+1) - D k / p := by
    rw [ram_pow P n p k hp]
    unfold D
    rw [sub_div]
    congr 1
    rw [pow_succ]
    ring
  have dx (k) : D k / p ≤ D k := div_le_self (dn k) h1
  constructor
  · rintro (_|k) hk
    · omega
    rw [de, abs_le]
    have lo := div_le_div_of_nonneg_right ((down (Nat.zero_le k)).trans_eq d0) h0.le
    have hi := (down (show 1 ≤ k+1 by omega)).trans d1
    constructor
    · linarith [dn (k+1), div_le_div_of_nonneg_right (show (1:ℝ) ≤ 5 by norm_num) h0.le]
    · linarith [div_nonneg (dn k) h0.le, div_le_div_of_nonneg_right (show (4:ℝ) ≤ 5 by norm_num) h0.le]
  · let S := fun l : ℕ => ∑ k ∈ range (l+1), χ (p^k) * ram P n (p^k) / (p:ℝ)^k
    have s0 : S 0 = 1 := by simp [S, χ_one, ram_one]
    have ss (l : ℕ) : S (l+1) = S l + χ (p^l) * χ p * (D (l+1) - D l / p) := by
      unfold S
      rw [sum_range_succ, ← de, ← mul_div_assoc]
      simp only [pow_succ, χ_mul]
    intro l
    change _ ≤ S l
    rcases χ_choices p with hz|hz|hz
    · have h : S l = 1 := by
        induction l with
        | zero => exact s0
        | succ k ih => rw [ss, hz, ih]; ring
      linarith [dn 1]
    · have hc (k : ℕ) : χ (p^k) = 1 := by
        induction k with
        | zero => simp [χ_one]
        | succ j hj => rw [pow_succ, χ_mul, hz, hj, one_mul]
      have h (k : ℕ) : 1 - 1/(p:ℝ) + D (k+1) ≤ S (k+1) := by
        induction k with
        | zero => rw [ss,hc,hz,s0,d0]; linarith
        | succ k ih =>
          rw [ss,hc,hz]
          linarith [dx (k+1)]
      have ha : 0 ≤ 1 - 1/(p:ℝ) := by
        linarith [div_le_self (show (0:ℝ) ≤ 1 by norm_num) h1]
      have hb : 1 - 1/(p:ℝ) ≤ 1 := sub_le_self _ (by positivity)
      apply (pow_le_of_le_one ha hb (show 12 ≠ 0 by decide)).trans
      cases l with
      | zero => exact hb.trans_eq s0.symm
      | succ k => linarith [h k, dn (k+1)]
    · have aux (k : ℕ) :
          (χ (p^(k+1)) = -1 ∧ 1 - D 1 + D (k+1) / p ≤ S (k+1)) ∨
          (χ (p^(k+1)) = 1 ∧ 1 - D 1 + D (k+1) ≤ S (k+1)) := by
        induction k with
        | zero =>
          left
          rw [ss, pow_zero, χ_one, hz, s0, d0, pow_one]
          have e := div_le_div_of_nonneg_right ((down (show 0 ≤ 1 by decide)).trans_eq d0) h0.le
          exact ⟨hz, by linarith⟩
        | succ k ih =>
          rw [ss, pow_succ p (k+1), χ_mul, hz]
          rcases ih with ⟨e, h⟩|⟨e, h⟩
          · right
            rw [e]
            exact ⟨by norm_num, by linarith⟩
          · left
            rw [e]
            have hm : D (k+1+1) ≤ D (k+1) := down (Nat.le_succ (k+1))
            exact ⟨by norm_num, by linarith [div_le_div_of_nonneg_right hm h0.le]⟩
      cases l with
      | zero => linarith [dn 1]
      | succ k =>
        rcases aux k with ⟨_,h⟩|⟨_,h⟩
        · linarith [div_nonneg (dn (k+1)) h0.le]
        · linarith [dn (k+1)]

theorem ram_local (a r n p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    (hn : ¬ n ≡ poly a r 0 [MOD 3]) :
    (∀ k : ℕ, 0 < k → |ram (poly a r) n (p^k) / (p:ℝ)^k| ≤ 5 / p) ∧
    (∀ l : ℕ, (1 - 1/(p:ℝ))^12 ≤
      ∑ k ∈ range (l+1), χ (p^k) * ram (poly a r) n (p^k) / (p:ℝ)^k) := by
  apply main_bound _ (root_poly a r) n p hp
  · by_cases h : 5 ≤ p
    · exact four a r n p hp h
    · have he : p = 3 := by
        have : p ≠ 4 := by rintro rfl; revert hp; decide
        omega
      subst p
      rw [three a r n hn]
      decide
  · by_cases h : 5 ≤ p
    · exact (num_bound p h).trans (sub_le_sub_left (div_le_div_of_nonneg_right
        (by exact_mod_cast four a r n p hp h) (by positivity)) _)
    · have he : p = 3 := by
        have : p ≠ 4 := by rintro rfl; revert hp; decide
        omega
      subst p
      rw [three a r n hn]
      norm_num

end Heads
