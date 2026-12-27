import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Quota
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.PrimeReplacement

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! Uniqueness of the sampled factorization by divisibility of integer norms. -/

open Filter Real Finset
open scoped Classical
noncomputable section

namespace Quartic7.Semi
open Supply

variable {t d A : ℝ} {Ω : Set Space} {M : Level} {T N : ℕ} {r s : Residue.Ring M}
    {a b c e : Quad}

theorem mass_gap {a b : Quad} (ht : 1 < T)
    (ha : mass a ≤ (T:ℝ)^(1.76:ℝ)) (hb : (T:ℝ)^(2.24:ℝ) ≤ mass b) :
    nval a < nval b := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  exact (ha.trans_lt (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast ht)
    (by norm_num : (1.76:ℝ) < 2.24))).trans_le hb

private lemma norm_divides (ha : good a) (he : good e)
    (hlt : nval a < nval e) (h : prod a b = prod c e) : nval a ∣ nval c := by
  have hd : nval a ∣ nval c * nval e := by
    change nval a ∣ (normForm c).natAbs * (normForm e).natAbs
    rw [← Int.natAbs_mul,← Quartic7.norm_prod,← h,Quartic7.norm_prod,Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact ((show Nat.Prime (nval a) from ha).dvd_mul.mp hd).resolve_right
    (fun hp => hlt.ne ((Nat.prime_dvd_prime_iff_eq ha he).mp hp))

private lemma diff_divides (ha : good a) (he : good e)
    (hlt : nval a < nval e) (h : prod a b = prod c e) : nval a ∣ nval (a-c) := by
  have hh : prod a (e-b) = prod (a-c) e := by
    rw [prod_sub, h, Quartic7.prod_comm (a-c), prod_sub, Quartic7.prod_comm e a,
      Quartic7.prod_comm e c]
  exact norm_divides ha he hlt hh

private lemma exp_acute {z : ℂ} (hr : z.re ≤ 0) (hi : |z.im| ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 1 := by
  have hn : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact exp_le_one_iff.mpr hr
  have hc : 1/2 ≤ Real.cos z.im := by
    linarith only [(sq_le_one_iff_abs_le_one z.im).mpr hi,
      (Real.one_sub_sq_div_two_le_cos (x := z.im))]
  have hpr : ‖Complex.exp z‖ ≤ 2 * (Complex.exp z).re := by
    rw [Complex.norm_exp,Complex.exp_re]
    linarith only [mul_le_mul_of_nonneg_left hc (Real.exp_pos z.re).le]
  have hno : ‖Complex.exp z - 1‖^2 = ‖Complex.exp z‖^2 - 2*(Complex.exp z).re+1 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp
    <;> ring
  nlinarith only [hno,hpr,mul_le_mul_of_nonneg_left hn (norm_nonneg (Complex.exp z))]

private lemma exp_diff {x y : ℂ} (hi : |x.im-y.im| ≤ 1) :
    ‖Complex.exp x - Complex.exp y‖ ≤ max ‖Complex.exp x‖ ‖Complex.exp y‖ := by
  have aux (z w : ℂ) (hr : z.re ≤ w.re) (hi : |z.im-w.im| ≤ 1) :
      ‖Complex.exp z - Complex.exp w‖ ≤ ‖Complex.exp w‖ := by
    have e : Complex.exp z - Complex.exp w = (Complex.exp (z-w)-1) * Complex.exp w := by
      rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
    rw [e,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_acute (by simpa using sub_nonpos.mpr hr) hi)
  rcases le_total x.re y.re with h | h
  · exact (aux _ _ h hi).trans (le_max_right _ _)
  rw [norm_sub_rev]
  exact (aux _ _ h (by rwa [abs_sub_comm])).trans (le_max_left _ _)

private lemma cx_primes {r : Residue.Ring M} {a : Quad} (ht : t^4 = 7)
    (hd : 0 < d) (hd' : d < 1) (hA : 0 < A) (ha : a ∈ primes t (cube d) A M r) :
    ∃ z : ℂ, cx (emb t a) = A • Complex.exp z ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
  obtain ⟨⟨s,hs,he⟩,_,_⟩ := (mem_primes ht (cube_bounded _) hA).mp ha
  rw [chart_base] at he
  have hw : emb t a = A • expo s := by rw [he,smul_inv_smul₀ hA.ne']
  obtain ⟨hl,hu⟩ := mem_rect.mp hs 3
  refine ⟨cx s,by rw [hw,cx_smul,cx_expo],hl,?_⟩
  change s 3 ≤ 1
  exact hu.le.trans ((log_le_sub_one_of_pos (by linarith : 0 < 1+d)).trans (by linarith))

theorem small_unique (ht : t^4 = 7) (hd : 0 < d) (hd' : d < 1) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (hc : c ∈ primes t (cube d) A M s)
    (hm : mass a = mass c) (h : nval a ∣ nval (a-c)) : a = c := by
  have h₀ : mass (a-c) < mass a := by
    have hs (i : Fin 3) : |slot (emb t a) i - slot (emb t c) i| ≤ d*A := by
      obtain ⟨h₁,h₂⟩ := small_shape ht hd hA ha i
      obtain ⟨h₃,h₄⟩ := small_shape ht hd hA hc i
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂,h₃,h₄]
    have h₃ : |emb t (a-c) 0| ≤ d*A := by rw [emb_sub]; exact hs 0
    have h₄ : |emb t (a-c) 1| ≤ d*A := by rw [emb_sub]; exact hs 1
    set W := max ‖cx (emb t a)‖ ‖cx (emb t c)‖
    have hp : 0 < W := hA.trans_le (le_trans (show A ≤ ‖cx (emb t a)‖ from
      (small_shape ht hd hA ha 2).1) (le_max_left _ _))
    have h₂ : ‖cx (emb t (a-c))‖ ≤ W := by
      obtain ⟨z,hz,hzl,hzu⟩ := cx_primes ht hd hd' hA ha
      obtain ⟨w,hw,hwl,hwu⟩ := cx_primes ht hd hd' hA hc
      unfold W
      rw [emb_sub,cx_sub,hz,hw,← smul_sub,norm_smul,norm_smul,norm_smul,
        ← mul_max_of_nonneg _ _ (norm_nonneg A)]
      exact mul_le_mul_of_nonneg_left (exp_diff (by rw [abs_le];constructor <;> linarith))
        (norm_nonneg _)
    have hl {r : Residue.Ring M} {v : Quad} (hv : v ∈ primes t (cube d) A M r) :
        A*A*‖cx (emb t v)‖^2 ≤ mass v := by
      have p : A ≤ emb t v 0 := (small_shape ht hd hA hv 0).1
      have q : A ≤ emb t v 1 := (small_shape ht hd hA hv 1).1
      rw [mass_formula ht,weight,abs_of_pos (hA.trans_le p),abs_of_pos (hA.trans_le q)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul p q hA.le (hA.le.trans p)) (sq_nonneg _)
    rw [mass_formula ht (a-c),weight]
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by positivity) (by positivity)) ?_
    have hdA := mul_lt_of_lt_one_left hA hd'
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by simpa only [sq] using pow_lt_pow_left₀ hdA (by positivity) (by decide : (2:ℕ) ≠ 0)) (sq_pos_of_pos hp)) ?_
    rcases max_choice ‖cx (emb t a)‖ ‖cx (emb t c)‖ with h | h
    · rw [show W = _ from h]
      exact hl ha
    rw [show W = _ from h,hm]
    exact hl hc
  have h₀' : nval (a-c) < nval a := Nat.cast_lt (α:=ℝ) |>.mp h₀
  by_contra hne
  exact h₀'.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (norm_ne (sub_ne_zero.mpr hne))) h)

theorem product_not_good (ha : good a) (hb : good b) : ¬good (prod a b) := by
  intro h
  change (nval a).Prime at ha
  change (nval b).Prime at hb
  rw [good,Quartic7.norm_prod,Int.natAbs_mul] at h
  have he := (Nat.prime_dvd_prime_iff_eq ha h).mp (dvd_mul_right _ _)
  exact (lt_mul_of_one_lt_right ha.pos hb.one_lt).ne he

variable {x : Residue.Ring M} {i j : Index M}

theorem left_unique (ht : t^4 = 7) (hd : 0 < d) (hd' : d < 1)
    (ha : a ∈ left t d i) (hc : c ∈ left t d j)
    (hb : good e) (hgap : nval a < nval e) (he : prod a b = prod c e) :
    i = j ∧ a = c ∧ b = e := by
  obtain ⟨_,ha',hra⟩ := (mem_primes ht (cube_bounded _) (exp_pos _)).mp ha
  obtain ⟨_,hc',hrc⟩ := (mem_primes ht (cube_bounded _) (exp_pos _)).mp hc
  have h₁ : nval a = nval c := (Nat.prime_dvd_prime_iff_eq ha' hc').mp
    (norm_divides ha' hb hgap he)
  have h₂ : mass a = mass c := congrArg (fun n : ℕ => (n:ℝ)) h₁
  obtain ⟨hla,hua⟩ := small_mass ht hd hd' (exp_pos _) ha
  obtain ⟨hlc,huc⟩ := small_mass ht hd hd' (exp_pos _) hc
  have hij : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with h|h|h
    · exact False.elim (lt_irrefl _ (hua.trans ((pow_lt_pow_left₀ (scales_gap h)
        (by positivity) (by decide : (4:ℕ) ≠ 0)).trans_le (hlc.trans_eq h₂.symm))))
    · exact h
    exact False.elim (lt_irrefl _ (huc.trans ((pow_lt_pow_left₀ (scales_gap h)
      (by positivity) (by decide : (4:ℕ) ≠ 0)).trans_le (hla.trans_eq h₂))))
  unfold left at hc
  rw [← hij] at hc
  have hac := small_unique ht hd hd' (exp_pos _) ha hc h₂ (diff_divides ha' hb hgap he)
  subst c
  have hn : Field.ofQuad a ≠ 0 := by
    intro h
    have h₀ : a = 0 := Field.ofQuad_inj (h.trans (map_zero _).symm)
    subst a
    exact (show (nval 0).Prime from ha').ne_zero (by decide)
  have hh := congrArg Field.ofQuad he
  rw [Field.ofQuad_mul,Field.ofQuad_mul] at hh
  exact ⟨Prod.ext hij (Units.ext (hra.symm.trans hrc)), rfl,
    Field.ofQuad_inj (mul_left_cancel₀ hn hh)⟩

theorem inside_index (ht : t^4 = 7) (h : GoodWindow t d Ω) [Fintype (Residue.Ring M)]
    (hT : 1 < T) (hi : i ∈ indices M T)
    (ha : a ∈ left t d i) (hb : b ∈ right t Ω T x i) :
    prod a b ∈ box4 T ∧ Residue.res M (prod a b) = x ∧ ¬good (prod a b) := by
  obtain ⟨h₁,h₂⟩ := product_inside ht h (indices_spec hT hi) ha hb
  rw [mul_left_comm,Units.mul_inv, mul_one] at h₂
  exact ⟨h₁,h₂,product_not_good (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1⟩

theorem unique_index (ht : t^4 = 7) (h : GoodWindow t d Ω) [Fintype (Residue.Ring M)]
    (hT : 1 < T) (hN : 32*T < N) (hi : i ∈ indices M T) (hj : j ∈ indices M T)
    (ha : a ∈ left t d i) (hb : b ∈ right t Ω T x i)
    (hc : c ∈ left t d j) (he : e ∈ right t Ω T x j)
    (hgap : nval a < nval e)
    (hy : Edge.reduce N (prod a b) = Edge.reduce N (prod c e)) :
    i = j ∧ a = c ∧ b = e := by
  have hh : box4 T ⊆ box4 (5*T:ℝ) := fun y hy =>
    box_mem.mpr (by linarith [box_mem.mp hy,Nat.cast_nonneg (α:=ℝ) T])
  exact left_unique ht h.hd h.hd1 ha hc (mem_filter.mp he).2.1 hgap
    (Desieve.small_injective hN (hh (inside_index ht h hT hi ha hb).1)
      (hh (inside_index ht h hT hj hc he).1) hy)

end Quartic7.Semi

end
end
