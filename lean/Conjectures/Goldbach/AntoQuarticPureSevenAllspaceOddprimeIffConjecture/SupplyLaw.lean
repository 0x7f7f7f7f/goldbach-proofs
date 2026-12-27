import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SemiLattice
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Regular

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Quartic7.Semi
open Supply

def scales (T : ℕ) := Finset.Icc ⌈0.405*log T⌉₊ ⌊0.435*log T⌋₊

abbrev Index (M : Level) := ℕ × (Residue.Ring M)ˣ

def indices (M : Level) (T : ℕ) [Fintype (Residue.Ring M)] : Finset (Index M) :=
  scales T ×ˢ univ

def left {M : Level} (t d : ℝ) (i : Index M) : Finset Quad :=
  primes t (cube d) (exp i.1) M i.2.val

def right {M : Level} (t : ℝ) (Ω : Set Space) (T : ℕ) (x : Residue.Ring M)
    (i : Index M) : Finset Quad :=
  primes t Ω (T / exp i.1) M (x * (i.2⁻¹).val)

def law (N : ℕ) {M : Level} [Fintype (Residue.Ring M)] (t d : ℝ) (Ω : Set Space)
    (T : ℕ) (x : Residue.Ring M) : Edge.Grid N → ℂ :=
  sample N (indices M T) (left t d) (right t Ω T x)

structure Scales (T : ℕ) (A B : ℝ) : Prop where
  positive : 1 < T
  first : 0 < A
  second : 0 < B
  mul : A*B = T
  small_lo : (T:ℝ)^(0.405:ℝ) ≤ A
  small_hi : A ≤ (T:ℝ)^(0.435:ℝ)
  large_lo : (T:ℝ)^(0.565:ℝ) ≤ B
  large_hi : B ≤ (T:ℝ)^(0.595:ℝ)

variable {M : Level} {T : ℕ} {A B : ℝ}

theorem Scales.sizes (h : Scales T A B) :
    ((T:ℝ)^(0.4:ℝ) ≤ A ∧ A ≤ T) ∧ ((T:ℝ)^(0.4:ℝ) ≤ B ∧ B ≤ T) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast h.positive.le
  refine ⟨⟨le_trans ?_ h.small_lo,h.small_hi.trans ?_⟩,
    le_trans ?_ h.large_lo,h.large_hi.trans ?_⟩
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.435:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  · exact rpow_le_rpow_of_exponent_le ht (by norm_num)
  · exact (rpow_le_rpow_of_exponent_le ht (by norm_num : (0.595:ℝ) ≤ 1)).trans_eq
      (rpow_one _)

theorem scales_spec {j : ℕ} (ht : 1 < T) (hj : j ∈ scales T) :
    Scales T (exp j) (T / exp j) := by
  have ht' : 1 < (T:ℝ) := by exact_mod_cast ht
  have hT := zero_lt_one.trans ht'
  have hl := log_pos ht'
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hx := (Nat.ceil_le.mp h₁)
  have hy := (Nat.le_floor_iff (by positivity : 0 ≤ 0.435*log T)).mp h₂
  have h₃ : (T:ℝ)^(0.405:ℝ) ≤ exp j := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have h₄ : exp j ≤ (T:ℝ)^(0.435:ℝ) := by
    rw [Real.rpow_def_of_pos hT,exp_le_exp]
    linarith
  have hp := exp_pos (j:ℝ)
  refine ⟨ht,hp,div_pos hT hp,mul_div_cancel₀ _ hp.ne',h₃,h₄,?_,?_⟩
  · rw [le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (T:ℝ)^(0.565:ℝ))).trans_eq ?_
    rw [← rpow_add hT,show (0.565:ℝ)+0.435=1 by norm_num,rpow_one]
  rw [div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [← rpow_add hT,show (0.595:ℝ)+0.405=1 by norm_num,rpow_one]

theorem scales_card (hT : 100 ≤ log T) :
    log T / 50 ≤ ((scales T).card:ℝ) := by
  have hl : 0 ≤ log T := by linarith
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 0.405*log T)
  have h₂ := Nat.lt_floor_add_one (0.435*log T)
  have h₃ : ⌈0.405*log T⌉₊ ≤ ⌊0.435*log T⌋₊ + 1 := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_one]
    linarith
  rw [scales,Nat.card_Icc,Nat.cast_sub h₃,Nat.cast_add,Nat.cast_one]
  linarith

theorem scales_nonempty (hT : 100 ≤ log T) : (scales T).Nonempty := by
  rw [← card_pos,← Nat.cast_pos (α:=ℝ)]
  exact lt_of_lt_of_le (by linarith) (scales_card hT)

theorem scales_gap {i j : ℕ} (h : i < j) : 2 * exp i < exp j := by
  calc
    _ < exp 1 * exp i := mul_lt_mul_of_pos_right (by linarith [exp_one_gt_d9]) (exp_pos _)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      exact_mod_cast (show 1+i ≤ j by omega)

variable [Fintype (Residue.Ring M)]

theorem indices_nonempty (M : Level) [Fintype (Residue.Ring M)] (hT : 100 ≤ log T) :
    (indices M T).Nonempty :=
  (scales_nonempty hT).product univ_nonempty

theorem indices_card (M : Level) (T : ℕ) [Fintype (Residue.Ring M)] :
    (indices M T).card = (scales T).card * phiK M := by
  rw [indices,card_product,card_univ,phiK,Nat.card_eq_fintype_card]

theorem indices_spec (ht : 1 < T) {i : Index M} (hi : i ∈ indices M T) :
    Scales T (exp i.1) (T / exp i.1) := scales_spec ht (mem_product.mp hi).1

end Quartic7.Semi

end
end

section

/-! Geometric control of the physical product and the sizes of its factors. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Quartic7.Semi
open Supply

variable {t d A B : ℝ} {Ω : Set Space} {M : Level} {T : ℕ} {r s : Residue.Ring M} {a b : Quad}

theorem times_smul (a b : ℝ) (x y : Space) :
    cmul (a • x) (b • y) = (a*b) • cmul x y := by
  rw [smul_cmul,cmul_smul,smul_smul]

theorem mass_formula (ht : t^4 = 7) (v : Quad) :
    mass v = weight (emb t v) := (weight_emb ht v).symm

theorem product_inside (ht : t^4 = 7) (h : GoodWindow t d Ω) (hs : Scales T A B)
    (ha : a ∈ primes t (cube d) A M r) (hb : b ∈ primes t Ω B M s) :
    prod a b ∈ box4 T ∧ Residue.res M (prod a b) = r*s := by
  obtain ⟨ha,_,hr⟩ := (mem_primes ht (cube_bounded _) hs.first).mp ha
  obtain ⟨hb,_,hs'⟩ := (mem_primes ht h.bounded hs.second).mp hb
  refine ⟨box_mem.mpr ?_,by rw [Residue.res_mul,hr,hs']⟩
  have hh := h.inside _ ha _ hb
  change cmul (A⁻¹ • emb t a) (B⁻¹ • emb t b) ∈ body t at hh
  rw [times_smul,← mul_inv,hs.mul,← emb_mul ht] at hh
  exact (mem_body ht (by exact_mod_cast (zero_lt_one.trans hs.positive))).mp hh

/-- Moduli of the three components, with the signs retained on the two real lines. -/
def slot (x : Space) : Fin 3 → ℝ := ![x 0,x 1,‖cx x‖]

theorem slot_smul (x : Space) (hA : 0 < A) (i : Fin 3) :
    slot (A • x) i = A * slot x i := by
  fin_cases i <;> simp [slot,norm_smul,abs_of_pos hA]

theorem slot_emb (t : ℝ) (x : Quad) (i : Fin 3) :
    |slot (emb t x) i| = ‖arch t i x‖ := by
  have hz : cx (emb t x) = complexPlace t x := rfl
  fin_cases i <;> simp [slot,hz] <;> rfl

theorem slot_expo (s : Space) (i : Fin 3) :
    slot (expo s) i = exp (s i.castSucc) := by
  fin_cases i <;> simp [slot,Complex.norm_exp] <;> rfl

theorem small_shape (ht : t^4 = 7) (hd0 : 0 < d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Fin 3) :
    A ≤ slot (emb t a) i ∧ slot (emb t a) i < (1+d)*A := by
  obtain ⟨hx,_,_⟩ := (mem_primes ht (cube_bounded _) hA).mp ha
  obtain ⟨s,hs,he⟩ := hx
  rw [chart_base] at he
  have he' := congrArg (fun x => slot x i) he
  change slot (expo s) i = slot (A⁻¹ • emb t a) i at he'
  rw [slot_expo,slot_smul _ (inv_pos.mpr hA)] at he'
  obtain ⟨hl,hu⟩ := mem_rect.mp hs i.castSucc
  have h₁ : 1 ≤ A⁻¹ * slot (emb t a) i := he' ▸ one_le_exp_iff.mpr hl
  have hd : 0 < 1+d := by linarith
  have h₂ := exp_lt_exp.mpr hu
  rw [exp_log hd,he'] at h₂
  rw [le_inv_mul_iff₀ hA, mul_one] at h₁
  rw [inv_mul_lt_iff₀ hA,mul_comm A] at h₂
  exact ⟨h₁,h₂⟩

theorem weight_smul (x : Space) (hA : 0 < A) :
    weight (A • x) = A^4 * weight x := by
  simp only [weight,Pi.smul_apply,smul_eq_mul,abs_mul,cx_smul,
    norm_smul,Real.norm_eq_abs,abs_of_pos hA]
  ring

theorem small_mass (ht : t^4 = 7) (hd : 0 < d) (hd' : d < 1) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) :
    A^4 ≤ mass a ∧ mass a < (2*A)^4 := by
  obtain ⟨hx,_,_⟩ := (mem_primes ht (cube_bounded _) hA).mp ha
  obtain ⟨s,hs,he⟩ := hx
  rw [chart_base] at he
  have he' : emb t a = A • expo s := by rw [he,smul_inv_smul₀ hA.ne']
  rw [← weight_emb ht,he',weight_smul _ hA,weight_expo]
  have hl : 0 ≤ rate s := by simpa using (rate_bounds hs).1
  have hu : exp (rate s) < 2^4 := by
    refine (exp_le_exp.mpr (rate_bounds hs).2).trans_lt ?_
    rw [show 4*log (1+d) = ((4:ℕ):ℝ)*log (1+d) by norm_num,
      Real.exp_nat_mul,exp_log (by linarith)]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  refine ⟨le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr hl),?_⟩
  rw [mul_comm (2:ℝ) A,mul_pow]
  exact mul_lt_mul_of_pos_left hu (by positivity)

theorem large_mass (ht : t^4 = 7) (h : GoodWindow t d Ω) :
    ∃ q : ℝ, 0 < q ∧ ∀ (B : ℝ), 0 < B → ∀ b : Quad,
      B⁻¹ • emb t b ∈ Ω → q * B^4 ≤ mass b := by
  have hn : Ω.Nonempty := by
    by_contra! he
    have hv := h.volume_pos
    simp [vol,he] at hv
  obtain ⟨v,hv,hmin⟩ := h.bounded.isCompact_closure.exists_isMinOn
    (hn.mono subset_closure) weight_cont.continuousOn
  refine ⟨weight v,weight_pos (h.away _ hv),?_⟩
  intro B hB b hb
  have h₁ := hmin (subset_closure hb)
  change weight v ≤ weight (B⁻¹ • emb t b) at h₁
  rw [weight_smul _ (inv_pos.mpr hB),inv_pow,weight_emb ht,le_inv_mul_iff₀ (by positivity)] at h₁
  exact (mul_comm _ _).le.trans h₁

theorem mass_late (ht : t^4 = 7) (h : GoodWindow t d Ω) :
    ∀ᶠ T : ℕ in atTop, ∀ {A B : ℝ}, Scales T A B → ∀ {M : Level} {r s : Residue.Ring M}
      {a b : Quad}, a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
      (T:ℝ)^(1.60:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.76:ℝ) ∧
        (T:ℝ)^(2.24:ℝ) ≤ mass b := by
  obtain ⟨q,hq,hq'⟩ := large_mass ht h
  have hpow : Tendsto (fun T : ℕ => (T:ℝ)^(0.020:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.020)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 16,hpow.eventually_ge_atTop (1/q)]
    with T h₁ h₂ A B hs M r s a b ha hb
  have hT : 1 < (T:ℝ) := by exact_mod_cast hs.positive
  have hT' := zero_lt_one.trans hT
  obtain ⟨hl,hu⟩ := small_mass ht h.hd h.hd1 hs.first ha
  have hb' := hq' B hs.second b ((mem_primes ht h.bounded hs.second).mp hb).1
  refine ⟨le_trans ?_ hl,hu.le.trans ?_,le_trans ?_ hb'⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs.small_lo 4)
    rw [← rpow_mul_natCast hT'.le]
    exact rpow_le_rpow_of_exponent_le hT.le (by norm_num)
  · rw [mul_pow]
    refine (mul_le_mul (by exact (show (2:ℝ)^4 ≤ 16 by norm_num).trans h₁)
      (pow_le_pow_left₀ hs.first.le hs.small_hi 4) (by have := hs.first; positivity) (by positivity)).trans_eq ?_
    rw [← rpow_mul_natCast hT'.le, ← rpow_add hT']
    norm_num
  · have hh : (T:ℝ)^(2.24:ℝ) ≤ (T:ℝ)^(2.24:ℝ)*(q*(T:ℝ)^(0.020:ℝ)) :=
      le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hq).mp h₂)
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs.large_lo 4) hq.le))
    rw [mul_left_comm,← rpow_add hT',← rpow_mul_natCast hT'.le]
    norm_num

end Quartic7.Semi

end
end
