import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LayoutCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from SupplyLaw in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
namespace Quartic5.Semi
open LogGrid

def cube (d : ℝ) : Set Space := cell unity d

structure GoodWindow (t d : ℝ) (Ω : Set Space) : Prop where
  hd : 0 < d
  hd1 : LogGrid.tiny d
  bounded : Bornology.IsBounded Ω
  frontier_null : MeasureTheory.volume (frontier Ω) = 0
  away : ∀ x ∈ closure Ω, LogGrid.solid x
  volume_pos : 0 < vol Ω
  inside : ∀ x ∈ cube d, ∀ y ∈ Ω, times x y ∈ body t

theorem cube_bounded (d : ℝ) : Bornology.IsBounded (cube d) := cell_bounded solid_one _

theorem cube_frontier (d : ℝ) : MeasureTheory.volume (frontier (cube d)) = 0 :=
  (cell_regular solid_one _).boundary

theorem cube_pos {d : ℝ} (hd : 0 < d) : 0 < vol (cube d) := cell_vol_pos solid_one hd

end Quartic5.Semi

namespace Quartic5.LogGrid
open Semi Finset

theorem Layout.window {t r : ℝ} {V : Finset Space} (h : Layout t r V) :
    GoodWindow t r (patch V (1000*r)) := by
  have hr := h.small.pos
  have hw := patch_regular h.solid (1000*r)
  refine ⟨hr,h.small,hw.bounded,hw.boundary,hw.away,lt_of_lt_of_le (by norm_num) h.large,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,hmem⟩ := mem_patch.mp hy
  have hu := cell_mul (show x ∈ cell unity r from hx) hmem
  rw [one_times] at hu
  exact h.inside (mem_patch.mpr ⟨v,hv,cell_mono v (by linarith only [hr]) hu⟩)

end Quartic5.LogGrid
end

section

/-! Integer logarithmic scales, residue labels, and the product distribution. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Quartic5.Semi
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

end Quartic5.Semi

end
end

section

/-! Geometric control of the physical product and the sizes of its factors. -/

open Filter Real Finset
open scoped Classical Topology
noncomputable section

namespace Quartic5.Semi
open Supply

variable {t d A B : ℝ} {Ω : Set Space} {M : Level} {T : ℕ} {r s : Residue.Ring M} {a b : Quad}


open LogGrid
theorem mem_body (_ht : t^4 = 5) (hA : 0 < A) :
    A⁻¹ • emb t a ∈ body t ↔ ‖a‖ ≤ A := by
  have h : (A⁻¹ • coeff a ∈ Set.Icc (-1 : Space) 1) ↔ ‖A⁻¹ • coeff a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Set.mem_Icc,Pi.le_def,Pi.neg_apply, Pi.one_apply,Real.norm_eq_abs, abs_le]
    exact forall_and.symm
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),norm_coeff,inv_mul_le_iff₀ hA,mul_one] at h
  exact h

theorem prod_scale (t : ℝ) (A B : ℝ) (a b : Quad) :
    times (A⁻¹ • emb t a) (B⁻¹ • emb t b) = (A*B)⁻¹ • emb t (prod a b) := by
  apply evaluate.injective
  unfold emb
  rw [ev_times,map_smul,map_smul,map_smul,ev_prod,smul_mul_assoc,mul_smul_comm,
    smul_smul,← mul_inv]

theorem product_inside (ht : t^4 = 5) (h : GoodWindow t d Ω) (hs : Scales T A B)
    (ha : a ∈ primes t (cube d) A M r) (hb : b ∈ primes t Ω B M s) :
    prod a b ∈ box4 T ∧ Residue.res M (prod a b) = r*s := by
  obtain ⟨ha,_,hr⟩ := (mem_primes ht (cube_bounded _) hs.first).mp ha
  obtain ⟨hb,_,hs'⟩ := (mem_primes ht h.bounded hs.second).mp hb
  refine ⟨box_mem.mpr ?_,by rw [Residue.res_mul,hr,hs']⟩
  have hh := h.inside _ ha _ hb
  rw [prod_scale,hs.mul] at hh
  exact (mem_body ht (by exact_mod_cast (zero_lt_one.trans hs.positive))).mp hh


/-- All three places, with the real components regarded as complex numbers. -/
def coords : Target →ₗ[ℝ] (Places → ℂ) where
  toFun u := ![(u.1 0:ℂ),(u.1 1:ℂ),u.2]
  map_add' := by intro x y; funext i; fin_cases i <;> simp
  map_smul' := by intro a x; funext i; fin_cases i <;> simp [Complex.real_smul]

lemma coords_one : coords 1 = 1 := by funext i; fin_cases i <;> simp [coords]
lemma coords_mul (u v : Target) : coords (u*v) = coords u * coords v := by
  funext i
  fin_cases i <;> simp [coords]

lemma coord_norm (x : Target) (i : Places) : ‖coords x i‖ = |Fejer.axisValue x i| := by
  fin_cases i <;> simp [coords,Fejer.axisValue]

lemma coords_norm (x : Target) : ‖coords x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun i => (coord_norm x i).trans_le (Fejer.axisValue_bound _ _)
  exact Fejer.norm_le_axes (norm_nonneg _) fun i =>
    (coord_norm x i).symm.trans_le (norm_le_pi_norm _ i)

def pointsAt : Space →ₗ[ℝ] (Places → ℂ) := coords.comp evaluate.toLinearEquiv.toLinearMap

lemma pointsAt_val (x : Space) : pointsAt x = coords (evaluate x) := rfl

lemma size_points (x : Space) :
    size x = ∏ i, ‖pointsAt x i‖^(mult i) := by
  rw [Fin.prod_univ_three,pointsAt_val]
  simp [size,coords,mult]

lemma coords_ne {v : Space} (hv : solid v) (i : Places) : coords (evaluate v) i ≠ 0 := by
  fin_cases i
  · exact Complex.ofReal_ne_zero.mpr (hv.1 0)
  · exact Complex.ofReal_ne_zero.mpr (hv.1 1)
  · exact hv.2

theorem small_shape (ht : t^4 = 5) (hd : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Places) :
    ‖pointsAt (coeff a) i - (A : ℂ)‖ ≤ 0.1 * A := by
  obtain ⟨hx,_,_⟩ := (mem_primes ht (cube_bounded _) hA).mp ha
  obtain ⟨x,hx,he⟩ := hx
  rw [chart_unity] at he
  have hn := (hd.close x ((block_norm hx).trans (by linarith only [hd.pos]))).le
  rw [he] at hn
  have hi := (norm_le_pi_norm (coords (evaluate (A⁻¹ • emb t a) - 1)) i).trans
    (le_trans (coords_norm _).le hn)
  have hh : pointsAt (coeff a) i - (A:ℂ) =
      A • coords (evaluate (A⁻¹ • emb t a) - 1) i := by
    rw [map_sub,Pi.sub_apply,map_smul,map_smul,Pi.smul_apply,coords_one,Pi.one_apply,
      smul_sub,smul_inv_smul₀ hA.ne',Complex.real_smul,mul_one]
    rfl
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos hA]
  linarith only [mul_le_mul_of_nonneg_left hi hA.le]

theorem size_bounds {a : Quad} {L U : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, L ≤ ‖pointsAt (coeff a) i‖ ∧ ‖pointsAt (coeff a) i‖ ≤ U) :
    L^4 ≤ mass a ∧ mass a ≤ U^4 := by
  rw [mass_eq,size_points]
  have he (x : ℝ) : (∏ i : Places, x^(mult i)) = x^4 := by
    rw [Fin.prod_univ_three]
    change x^1*x^1*x^2=x^4
    ring
  rw [← he L,← he U]
  exact ⟨prod_le_prod₀ (fun _ _ => pow_nonneg hL _) (fun i _ => pow_le_pow_left₀ hL (h i).1 _),
    prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i).2 _)⟩

theorem small_low (ht : t^4 = 5) (hd : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) (i : Places) :
    0.9*A ≤ ‖pointsAt (coeff a) i‖ ∧ ‖pointsAt (coeff a) i‖ ≤ 1.1*A := by
  have hu := abs_norm_sub_norm_le (pointsAt (coeff a) i) (A:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA] at hu
  obtain ⟨hl,hr⟩ := abs_le.mp (hu.trans (small_shape ht hd hA ha i))
  constructor <;> linarith only [hl,hr]

theorem small_mass (ht : t^4 = 5) (hd : LogGrid.tiny d) (hA : 0 < A)
    (ha : a ∈ primes t (cube d) A M r) :
    (0.9*A)^4 ≤ mass a ∧ mass a ≤ (1.1*A)^4 :=
  size_bounds (by positivity) (small_low ht hd hA ha)

theorem large_mass (_ht : t^4 = 5) (h : GoodWindow t d Ω) :
    ∃ q : ℝ, 0 < q ∧ ∀ (B : ℝ), 0 < B → ∀ b : Quad,
      B⁻¹ • emb t b ∈ Ω → q * B^4 ≤ mass b := by
  have hn : Ω.Nonempty := by
    by_contra! he
    have hv := h.volume_pos
    simp [vol,he] at hv
  obtain ⟨v,hv,hmin⟩ := h.bounded.isCompact_closure.exists_isMinOn
    (hn.mono subset_closure) size_cont.continuousOn
  refine ⟨size v,lt_of_le_of_ne (by unfold size; positivity) (solid_size (h.away v hv)).symm,?_⟩
  intro B hB b hb
  have h₁ : size v ≤ size (B⁻¹ • coeff b) := hmin (subset_closure hb)
  rw [size_smul,inv_pow,← mass_eq,le_inv_mul_iff₀ (pow_pos hB _)] at h₁
  exact (mul_comm _ _).le.trans h₁

theorem mass_late (ht : t^4 = 5) (h : GoodWindow t d Ω) :
    ∀ᶠ T : ℕ in atTop, ∀ {A B : ℝ}, Scales T A B → ∀ {M : Level} {r s : Residue.Ring M}
      {a b : Quad}, a ∈ primes t (cube d) A M r → b ∈ primes t Ω B M s →
      (T:ℝ)^(1.60:ℝ) ≤ mass a ∧ mass a ≤ (T:ℝ)^(1.76:ℝ) ∧
        (T:ℝ)^(2.24:ℝ) ≤ mass b := by
  obtain ⟨q,hq,hq'⟩ := large_mass ht h
  have hpow : Tendsto (fun T : ℕ => (T:ℝ)^(0.02:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 8,hpow.eventually_ge_atTop (1/q)]
    with T h₁ h₂ A B hs M r s a b ha hb
  have hT : 1 < (T:ℝ) := by exact_mod_cast hs.positive
  have hT' := zero_lt_one.trans hT
  obtain ⟨hl,hu⟩ := small_mass ht h.hd1 hs.first ha
  have hb' := hq' B hs.second b ((mem_primes ht h.bounded hs.second).mp hb).1

  refine ⟨le_trans ?_ hl,hu.trans ?_,le_trans ?_ hb'⟩
  · have hh : (T:ℝ)^(1.60:ℝ) ≤ (0.9:ℝ)^4*((T:ℝ)^(1.60:ℝ)*(T:ℝ)^(0.02:ℝ)) := by
      linarith only [show 0 ≤ (T:ℝ)^(1.60:ℝ) by positivity,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (T:ℝ)^(1.60:ℝ) by positivity)]
    rw [mul_pow]
    refine hh.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀
      (by positivity) hs.small_lo _)) (by positivity))
    rw [← rpow_mul_natCast hT'.le,← rpow_add hT']
    norm_num
  · rw [mul_pow]
    refine (mul_le_mul (by exact (show (1.1:ℝ)^4 ≤ 8 by norm_num).trans h₁)
      (pow_le_pow_left₀ hs.first.le hs.small_hi 4) (by have := hs.first; positivity) (by positivity)).trans_eq ?_
    rw [← rpow_mul_natCast hT'.le, ← rpow_add hT']
    norm_num
  · have hh : (T:ℝ)^(2.24:ℝ) ≤ (T:ℝ)^(2.24:ℝ)*(q*(T:ℝ)^(0.02:ℝ)) :=
      le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hq).mp h₂)
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs.large_lo 4) hq.le))
    rw [mul_left_comm,← rpow_add hT',← rpow_mul_natCast hT'.le]
    norm_num

end Quartic5.Semi
end
end
