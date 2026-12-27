import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model4

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Cuts.Taskd7633dd858178f9bdbc49612。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
Adaptations here cover version 4.36.0, real progression endpoints, the character estimate from short intervals, and the six-to-five implication.
The short-interval result is due to the FrontierSqrtModulusArcBand contributors in CGandGameEngineLearner/goldbach-proofs.
Dirichlet GRH is provided by Levent Alpöge and Claude, with the formalization from grh-lean.
-/

section

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def clip (Y : ℕ) (s : ℂ) (f : ArithmeticFunction ℝ) (q : ℕ) : ℂ :=
  if q ∈ Icc 1 Y then s * (f q : ℂ) else 0

set_option maxHeartbeats 4000000 in
def term (Y : ℕ) (f g : ℕ → ℂ) (α : ℝ) (m n : ℕ) : ℂ :=
  if m*n ≤ Y then f m * g n * e ((m:ℝ)*n*α) else 0

set_option maxHeartbeats 4000000 in
theorem convolution_grid (Y : ℕ) (s : ℂ) (f g : ArithmeticFunction ℝ)
    (M N : Finset ℕ) (hf : ∀ m, f m ≠ 0 → m ∈ M) (hg : ∀ n, g n ≠ 0 → n ∈ N)
    (hM : ∀ m ∈ M, 0 < m) (hN : ∀ n ∈ N, 0 < n) (α : ℝ) :
    s * (∑ q ∈ Icc 1 Y, (((f*g) q : ℝ) : ℂ) * e ((q:ℝ)*α)) =
      ∑ m ∈ M, ∑ n ∈ N, term Y (clip Y s f) (clip Y 1 g) α m n := by
  let W := fun m n => clip Y s f m * clip Y 1 g n * e ((m:ℝ)*n*α)
  have single (q : ℕ) (hq : q ∈ Icc 1 Y) :
      s * ((((f*g) q : ℝ) : ℂ) * e ((q:ℝ)*α)) =
        ∑ m ∈ M, ∑ n ∈ N, if m*n=q then W m n else 0 := by
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul, mul_sum, ← sum_product']
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · rintro ⟨m,n⟩ hp hmn
      by_cases hfm : f m = 0
      · simp [hfm]
      · have hgn : g n = 0 := by
          by_contra hgn
          exact hmn (mem_product.mpr ⟨hf m hfm, hg n hgn⟩)
        simp [hgn]
    · rintro ⟨m,n⟩ _ hp
      have hq0 := (mem_Icc.mp hq).1
      have hmn : m*n ≠ q := fun he => hp (Nat.mem_divisorsAntidiagonal.mpr ⟨he, by omega⟩)
      exact if_neg hmn
    · rintro ⟨m,n⟩ hp _
      have hmn : m*n=q := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hm := Nat.fst_mem_divisors_of_mem_antidiagonal hp
      have hn := Nat.snd_mem_divisors_of_mem_antidiagonal hp
      have hmy := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, (Nat.divisor_le hm).trans (mem_Icc.mp hq).2⟩
      have hny := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, (Nat.divisor_le hn).trans (mem_Icc.mp hq).2⟩
      simp only [hmn, if_true, W, clip, hmy, hny, one_mul, Complex.ofReal_mul]
      rw [← hmn, Nat.cast_mul]
      ring
  rw [mul_sum, sum_congr rfl single, sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hpos : 1 ≤ m*n := Nat.mul_pos (hM m hm) (hN n hn)
  simp [term, W, mem_Icc, hpos]

set_option maxHeartbeats 4000000 in
theorem dyadic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d k : ℕ) :
    (∑ i ∈ Ico d (2^k*d), f i) = ∑ j ∈ range k, ∑ i ∈ J_N (2^j*d), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : d ≤ 2^k*d := Nat.le_mul_of_pos_left _ (by positivity)
    have ht : 2^k*d ≤ 2*(2^k*d) := by omega
    rw [sum_range_succ, ← ih, J_N, sum_Ico_consecutive _ hd ht]
    congr 2
    ring

set_option maxHeartbeats 4000000 in
def rectangleSet (Y M N : ℕ) : Finset (ℕ × ℕ) :=
  ((range 8) ×ˢ (range 8)).filter fun j => (2^j.1*M)*(2^j.2*N) ≤ Y

set_option maxHeartbeats 4000000 in
theorem rectangle_count (Y M N : ℕ) : (rectangleSet Y M N).card ≤ 64 := by
  exact (card_filter_le _ _).trans_eq (by simp)

set_option maxHeartbeats 4000000 in
theorem rect_sum (Y M N : ℕ) (f g : ℕ → ℂ) (α : ℝ) :
    (∑ m ∈ Ico M (2^8*M), ∑ n ∈ Ico N (2^8*N), term Y f g α m n) =
      ∑ j ∈ rectangleSet Y M N,
        ∑ m ∈ J_N (2^j.1*M), ∑ n ∈ J_N (2^j.2*N), term Y f g α m n := by
  rw [dyadic_sum]
  simp_rw [dyadic_sum (fun n => term Y f g α _ n) N 8]
  have hswap (a : ℕ) : (∑ m ∈ J_N (2^a*M), ∑ b ∈ range 8, ∑ n ∈ J_N (2^b*N),
      term Y f g α m n) = _ := sum_comm
  simp_rw [hswap]
  rw [← sum_product']
  symm
  apply sum_subset (filter_subset _ _)
  rintro ⟨i,j⟩ hij hmem
  have hbad : ¬ (2^i*M)*(2^j*N) ≤ Y := fun h => hmem (mem_filter.mpr ⟨hij,h⟩)
  apply sum_eq_zero
  intro m hm
  apply sum_eq_zero
  intro n hn
  exact if_neg fun hmn => hbad ((Nat.mul_le_mul (mem_Ico.mp hm).1 (mem_Ico.mp hn).1).trans hmn)

set_option maxHeartbeats 4000000 in
def makePiece (M N : ℕ) (f g : ℕ → ℂ) (coeff : ℕ → ℕ → ℂ) : Piece where
  M := M
  N := N
  a h i := if h < U_N N ∧ 1 ≤ i then f i * (coeff i h / (modeWeight N h : ℂ)) else 0
  b h i := g i * e ((h:ℝ)*i/U_N N)

set_option maxHeartbeats 4000000 in
theorem weight_pos (N h : ℕ) (hh : h < U_N N) : 0 < modeWeight N h := by
  have hd : (0 : ℝ) ≤ (U_N N : ℝ) - h := sub_nonneg.mpr (by exact_mod_cast hh.le)
  unfold modeWeight
  positivity

set_option maxHeartbeats 4000000 in
theorem makePiece_bounds (M N : ℕ) (f g : ℕ → ℂ) (coeff : ℕ → ℕ → ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hc : ∀ i h, 1 ≤ i → h < U_N N → ‖coeff i h‖ ≤ modeWeight N h) (h i : ℕ) :
    ‖(makePiece M N f g coeff).a h i‖ ≤ B ∧ ‖(makePiece M N f g coeff).b h i‖ ≤ B := by
  constructor
  · change ‖if h < U_N N ∧ 1 ≤ i then _ else (0:ℂ)‖ ≤ _
    split_ifs with hi
    · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos N h hi.1)]
      calc
        _ ≤ ‖f i‖ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (weight_pos N h hi.1)).2 (hc i h hi.2 hi.1)) (norm_nonneg _)
        _ ≤ B := by simpa using hf i
    · simpa using (norm_nonneg (f i)).trans (hf i)
  · simpa [makePiece, norm_mul, ModelMajor.norm_e] using hg i

set_option maxHeartbeats 4000000 in
theorem makePiece_val (Y M N : ℕ) (f g : ℕ → ℂ) (coeff : ℕ → ℕ → ℂ) (hM : 1 ≤ M)
    (hcut : ∀ i n, 1 ≤ i → n ∈ J_N N →
      (if i*n ≤ Y then (1:ℂ) else 0) =
        ∑ h ∈ range (U_N N), coeff i h * e ((h:ℝ)*n/U_N N)) (α : ℝ) :
    (makePiece M N f g coeff).val α = ∑ m ∈ J_N M, ∑ n ∈ J_N N, term Y f g α m n := by
  unfold Piece.val bilinSum
  change (∑ h ∈ range (U_N N), (modeWeight N h : ℂ) *
    ∑ m ∈ J_N M, ∑ n ∈ J_N N, _) = _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hm1 := hM.trans (mem_Ico.mp hm).1
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  let Z := f m * g n * e ((m:ℝ)*n*α)
  calc
    _ = ∑ h ∈ range (U_N N), (coeff m h * e ((h:ℝ)*n/U_N N)) * Z := by
      apply sum_congr rfl
      intro h hh
      have hw : (modeWeight N h : ℂ) ≠ 0 := by exact_mod_cast (weight_pos N h (mem_range.mp hh)).ne'
      simp only [makePiece, mem_range.mp hh, hm1, and_self, if_true, Z]
      field_simp
    _ = (if m*n ≤ Y then (1:ℂ) else 0) * Z := by rw [← sum_mul, ← hcut m n hm1 hn]
    _ = _ := by by_cases h : m*n ≤ Y <;> simp [term,Z,h]

end
end Goldbach.Boxes

end

section

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace Boxes

set_option maxHeartbeats 4000000 in
def modes (U v h : ℕ) : ℂ :=
  (∑ l ∈ range (v + 1), e ((l : ℝ) * (-(h : ℝ) / U))) / U

set_option maxHeartbeats 4000000 in
lemma geom_range (v : ℕ) (y : ℝ) :
    (∑ l ∈ range v, e ((l : ℝ) * y)) = intervalGeom 0 v y := by
  unfold intervalGeom
  rw [zero_add]
  apply sum_nbij' (fun l : ℕ => (l : ℤ)) Int.toNat
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨h0, hv⟩ := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  · simp
  · intro i hi
    exact Int.toNat_of_nonneg (mem_Ico.mp hi).1
  · simp

set_option maxHeartbeats 4000000 in
lemma modeWeight_on_range (N h : ℕ) (hh : h ≤ U_N N) :
    modeWeight N h = 2 / (1 + ((min h (U_N N - h) : ℕ) : ℝ)) := by
  rw [Nat.cast_min, Nat.cast_sub hh]
  rfl

set_option maxHeartbeats 4000000 in
lemma modes_norm (geom : ps_interval_geom) (N v h : ℕ) (hv : v < U_N N)
    (hh : h < U_N N) : ‖modes (U_N N) v h‖ ≤ modeWeight N h := by
  let U := U_N N
  have hU : 0 < (U : ℝ) := by dsimp [U, U_N]; positivity
  let y := -(h : ℝ) / U
  have hb := geom 0 (v+1) y
  change ‖(∑ l ∈ range (v+1), e ((l : ℝ) * y)) / (U : ℂ)‖ ≤ _
  rw [norm_div, geom_range, Complex.norm_natCast, modeWeight_on_range N h hh.le]
  by_cases hh0 : h = 0
  · subst h
    simp only [Nat.zero_min, Nat.cast_zero, add_zero, div_one]
    apply (div_le_iff₀ hU).2
    have hv' : v + 1 ≤ U := hv
    have hv'' := (show (v+1 : ℕ) ≤ (U : ℝ) by exact_mod_cast hv')
    linarith [hb.1]
  · let d := min h (U - h)
    have hd : 0 < d := lt_min (Nat.pos_of_ne_zero hh0) (Nat.sub_pos_of_lt hh)
    have hdy : (d : ℝ) / U ≤ torusDist y := by
      have h₁ : (d : ℝ) ≤ h := by exact_mod_cast min_le_left h (U-h)
      have h₂ : (d : ℝ) ≤ (U : ℝ) - h := by
        rw [← Nat.cast_sub (le_of_lt hh : h ≤ U)]
        exact_mod_cast min_le_right h (U-h)
      unfold torusDist
      rcases le_or_gt 0 (round y) with hz | hz
      · have hz' : (0 : ℝ) ≤ (round y : ℤ) := by exact_mod_cast hz
        apply le_trans _ (neg_le_abs _)
        calc
          _ ≤ (h : ℝ)/U := div_le_div_of_nonneg_right h₁ hU.le
          _ ≤ -(y - (round y : ℤ)) := by
            change _ ≤ -(-(h:ℝ)/U - (round y : ℤ))
            rw [neg_div]
            linarith only [hz']
      · have hz' : ((round y : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show round y ≤ -1 by omega)
        apply le_trans _ (le_abs_self _)
        calc
          _ ≤ ((U:ℝ)-h)/U := div_le_div_of_nonneg_right h₂ hU.le
          _ = 1 + y := by dsimp only [y]; field_simp; ring
          _ ≤ _ := by linarith only [hz']
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hy := (div_pos hd' hU).trans_le hdy
    have hgeom := hb.2 hy
    change _ ≤ 2 / (1 + (d : ℝ))
    calc
      _ ≤ (1 / (2 * torusDist y)) / U := div_le_div_of_nonneg_right hgeom hU.le
      _ ≤ (1 / (2 * ((d : ℝ) / U))) / U := by
        gcongr
      _ = 1 / (2 * (d : ℝ)) := by field_simp
      _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

set_option maxHeartbeats 4000000 in
lemma modes_invert (U v n : ℕ) (hU : 0 < U) (hv : v < U) (hn : n < U) :
    (∑ h ∈ range U, modes U v h * e ((h : ℝ) * n / U)) = if n ≤ v then 1 else 0 := by
  have hUc : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  simp only [modes, div_mul_eq_mul_div, ← sum_div]
  calc
    _ = (∑ l ∈ range (v+1), ∑ h ∈ range U, e (((n : ℤ) - l : ℤ) * (h : ℝ) / U)) / U := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      rw [← Fourier.e_add]
      congr 1
      push_cast
      ring
    _ = (∑ l ∈ range (v+1), if l = n then (U : ℂ) else 0) / U := by
      congr 1
      apply sum_congr rfl
      intro l hl
      rw [Fourier.sum_e_range U hU]
      congr 1
      apply propext
      constructor
      · intro hd
        have hlv := mem_range.mp hl
        have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      · rintro rfl
        simp
    _ = _ := by
      simp [mem_range, apply_ite (fun z : ℂ => z / U), hUc]

set_option maxHeartbeats 4000000 in
lemma weights_sum (N : ℕ) :
    (∑ h ∈ range (U_N N), modeWeight N h) ≤ 6 * (1 + Real.log (U_N N)) := by
  let U := U_N N
  let f := fun j : ℕ => 2 * ((j+1 : ℕ) : ℝ)⁻¹
  have hmajor (j : ℕ) (hj : j < U) : modeWeight N j ≤ f j + f (U-1-j) := by
    have hre : U - 1 - j + 1 = U - j := by omega
    have hj0 : 0 < U-j := Nat.sub_pos_of_lt hj
    rw [modeWeight_on_range N j hj.le]
    change 2 / (1 + ((min j (U-j) : ℕ) : ℝ)) ≤ _
    dsimp only [f]
    rw [hre]
    by_cases h : j ≤ U-j
    · rw [min_eq_left h, Nat.cast_add_one, add_comm (1:ℝ), div_eq_mul_inv]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h)]
      have h' : 2 / (1 + ((U-j : ℕ) : ℝ)) ≤ 2 * ((U-j : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        gcongr
        linarith
      exact h'.trans (le_add_of_nonneg_left (by positivity))
  have hsum : ∑ j ∈ range U, f j ≤ 2 * (1 + Real.log U) := by
    have hh := ModelCount.harm_le U
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at hh
    simp only [Nat.add_sub_cancel, Nat.add_comm 1] at hh
    simpa only [f, ← mul_sum] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by dsimp [U,U_N]; norm_cast; omega)
  calc
    _ ≤ ∑ j ∈ range U, (f j + f (U-1-j)) := sum_le_sum fun j hj => hmajor j (mem_range.mp hj)
    _ = (∑ j ∈ range U, f j) + ∑ j ∈ range U, f j := by rw [sum_add_distrib, sum_range_reflect]
    _ ≤ _ := by change _ ≤ 6 * (1 + Real.log U); linarith

set_option maxHeartbeats 4000000 in
theorem cutoff_modes (geom : ps_interval_geom) : ps_cutoff_modes := by
  intro bound N hN
  let v := fun m : ℕ => min (2*N) (bound/m)
  have hv (m : ℕ) : v m < U_N N := Nat.lt_succ_of_le (min_le_left _ _)
  refine ⟨fun m h => modes (U_N N) (v m) h, fun m h _ hh => modes_norm geom N _ h (hv m) hh,
    ?_, weights_sum N⟩
  intro m n hm hn
  have hn' := (mem_Ico.mp hn).2
  rw [modes_invert _ _ _ (by unfold U_N; omega) (hv m) (by unfold U_N; omega)]
  have hiff : n ≤ v m ↔ m*n ≤ bound := by
    simp only [v, le_min_iff, Nat.le_div_iff_mul_le hm, Nat.mul_comm n m]
    exact and_iff_right hn'.le
  simp only [hiff]

end Boxes
end
end Goldbach

end

section

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem xi_pos (p : PSExponents) : 0 < ξ p := by unfold ξ s; linarith [p.s_pos]

end
end Goldbach.Boxes

end

section

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace TypeI

set_option maxHeartbeats 4000000 in
def coordinateSet {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) : Finset ℕ :=
  (J_N (box.D i)).filter fun n => i.val < box.j → n ≤ z X

set_option maxHeartbeats 4000000 in
def coordinateWeight {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) (n : ℕ) : ℂ :=
  if i.val < box.j then (ArithmeticFunction.moebius n : ℂ)
  else if i.val = box.j then (Real.log n : ℂ)
  else 1

set_option maxHeartbeats 4000000 in
def boxSign {X : ℕ} (box : Box X) : ℂ :=
  (-1 : ℂ) ^ box.level.val * (kHB.choose box.j : ℂ)

set_option maxHeartbeats 4000000 in
theorem box_D_pos {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) : 0 < box.D i :=
  pow_pos (by decide) _

set_option maxHeartbeats 4000000 in
theorem coordinateSet_lower {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) {n : ℕ}
    (hn : n ∈ coordinateSet box i) : box.D i ≤ n :=
  (mem_Ico.mp (mem_filter.mp hn).1).1

set_option maxHeartbeats 4000000 in
theorem card_coordinateSet_le {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) :
    (coordinateSet box i).card ≤ box.D i := by
  unfold coordinateSet
  refine (card_filter_le _ _).trans_eq ?_
  unfold J_N
  rw [Nat.card_Ico]
  omega

set_option maxHeartbeats 4000000 in
theorem norm_boxSign_le {X : ℕ} (box : Box X) : ‖boxSign box‖ ≤ 16 := by
  rw [boxSign, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  exact_mod_cast (Nat.choose_le_two_pow kHB box.j : kHB.choose box.j ≤ 16)

set_option maxHeartbeats 4000000 in
theorem weight_append {X : ℕ} (box : Box X)
    (t : (Fin box.j → ℕ) × (Fin box.j → ℕ)) :
    (box.weight t : ℂ) = ∏ i, coordinateWeight box i (Fin.append t.1 t.2 i) := by
  rw [Box.weight, Complex.ofReal_mul, Complex.ofReal_prod]
  conv_rhs => rw [Fin.prod_univ_add (a := box.j) (b := box.j)]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [coordinateWeight, i.isLt]
  · rw [Fin.prod_univ_succ]
    have hfirst : coordinateWeight box (Fin.natAdd box.j (0 : Fin box.j)) (t.2 0) =
        (Real.log (t.2 0) : ℂ) := by
      have hv : (Fin.natAdd box.j (0 : Fin box.j)).val = box.j := by simp
      rw [coordinateWeight, hv, if_neg (lt_irrefl _), if_pos rfl]
    have hrest : (∏ i : Fin box.level.val,
        coordinateWeight box (Fin.natAdd box.j i.succ) (t.2 i.succ)) = 1 := by
      refine prod_eq_one fun i _ => ?_
      have hv : (Fin.natAdd box.j i.succ).val = box.j + (i.val + 1) := rfl
      rw [coordinateWeight, hv, if_neg (by omega), if_neg (by omega)]
    rw [hfirst, hrest, mul_one]

set_option maxHeartbeats 4000000 in
theorem mem_box_tuples_iff {X n : ℕ} (box : Box X) (hn : n ≠ 0)
    (t : (Fin box.j → ℕ) × (Fin box.j → ℕ)) :
    t ∈ box.tuples n ↔
      Fin.append t.1 t.2 ∈ Fintype.piFinset (coordinateSet box) ∧
      (∏ i, Fin.append t.1 t.2 i) = n := by
  simp only [Box.tuples, mem_filter, mem_heathBrownFactorizations,
    Fintype.mem_piFinset, coordinateSet, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨⟨hprod, _, hcut⟩, hdyadic⟩
    refine ⟨fun i => ⟨hdyadic i, fun hi => ?_⟩, hprod⟩
    let j : Fin box.j := ⟨i.val, hi⟩
    have hji : Fin.castAdd box.j j = i := Fin.ext rfl
    simpa only [← hji, Fin.append_left] using hcut j
  · rintro ⟨hall, hprod⟩
    refine ⟨⟨hprod, hn, fun i => ?_⟩, fun i => (hall i).1⟩
    simpa only [Fin.append_left] using (hall (Fin.castAdd box.j i)).2 i.isLt

set_option maxHeartbeats 4000000 in
theorem box_val_eq_factors {X : ℕ} (box : Box X) (α : ℝ) :
    box.val α = boxSign box *
      ∑ t ∈ (Fintype.piFinset (coordinateSet box)).filter (fun t => (∏ i, t i) ≤ Y X),
        (∏ i, coordinateWeight box i (t i)) * e (((∏ i, t i : ℕ) : ℝ) * α) := by
  let all := (Fintype.piFinset (coordinateSet box)).filter (fun t => (∏ i, t i) ≤ Y X)
  have hmaps : ∀ t ∈ all, (∏ i, t i) ∈ Icc 1 (Y X) := by
    intro t ht
    obtain ⟨hcoord, hprod⟩ := mem_filter.mp ht
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, hprod⟩
    exact ne_of_gt (prod_pos fun i _ =>
      (box_D_pos box i).trans_le (coordinateSet_lower box i (Fintype.mem_piFinset.mp hcoord i)))
  unfold Box.val
  change boxSign box * _ = boxSign box * _
  congr 1
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro n hn
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_equiv (Fin.appendEquiv box.j box.j) ?_ ?_
  · intro t
    have hn' : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    change t ∈ box.tuples n ↔ Fin.append t.1 t.2 ∈ all.filter _
    rw [mem_box_tuples_iff box hn']
    simp only [all, mem_filter, and_assoc, and_congr_right_iff]
    intro _
    constructor
    · intro ht
      exact ⟨ht ▸ (mem_Icc.mp hn).2, ht⟩
    · exact And.right
  · intro t ht
    have hn' : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hprod := ((mem_box_tuples_iff box hn' t).mp ht).2
    change (box.weight t : ℂ) * _ =
      (∏ i, coordinateWeight box i (Fin.append t.1 t.2 i)) *
        e (((∏ i, Fin.append t.1 t.2 i : ℕ) : ℝ) * α)
    rw [weight_append box t, hprod]

set_option maxHeartbeats 4000000 in
def boxEquiv (X : ℕ) :
    Box X ≃ Σ l : Fin kHB, Fin ((l.val + 1) + (l.val + 1)) → Fin (dyadicLevels (Y X)) where
  toFun box := ⟨box.level, box.exponent⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 4000000 in
theorem box_card_bound (X : ℕ) (hY : 0 < Y X) :
    (boxes X).card ≤ 4 * (1 + Nat.log 2 (Y X)) ^ 8 := by
  have hlevels : dyadicLevels (Y X) = 1 + Nat.log 2 (Y X) := by
    simp [dyadicLevels, hY.ne', Nat.add_comm]
  calc
    _ ≤ Fintype.card (Box X) := card_le_univ _
    _ = ∑ i : Fin kHB, (1 + Nat.log 2 (Y X)) ^ ((i.val + 1) + (i.val + 1)) := by
      rw [Fintype.card_congr (boxEquiv X), Fintype.card_sigma]
      simp [hlevels]
    _ ≤ ∑ _i : Fin kHB, (1 + Nat.log 2 (Y X)) ^ 8 := by
      apply sum_le_sum
      intro i _
      have hi := i.isLt
      change i.val < 4 at hi
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, kHB]
      rfl

set_option maxHeartbeats 4000000 in
theorem hb_level_partition {X n : ℕ} (hn : n ∈ Icc 1 (Y X)) (l : Fin kHB) :
    let j := l.val + 1
    (∑ t ∈ heathBrownFactorizations (z X) j n,
      (∏ i, (ArithmeticFunction.moebius (t.1 i) : ℝ)) * Real.log (t.2 0)) =
      ∑ ep : Fin (j + j) → Fin (dyadicLevels (Y X)),
        if (Box.mk l ep).U ≤ Y X then
          ∑ t ∈ (Box.mk l ep).tuples n, (Box.mk l ep).weight t
        else 0 := by
  intro j
  let tuples := heathBrownFactorizations (z X) j n
  let weight : (Fin j → ℕ) × (Fin j → ℕ) → ℝ :=
    fun t => (∏ i, (ArithmeticFunction.moebius (t.1 i) : ℝ)) * Real.log (t.2 0)
  let good := fun (ep : Fin (j + j) → Fin (dyadicLevels (Y X)))
      (t : (Fin j → ℕ) × (Fin j → ℕ)) =>
    ∀ i, Fin.append t.1 t.2 i ∈ J_N ((Box.mk l ep).D i)
  have hY : 0 < Y X := (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
  change ∑ t ∈ tuples, weight t =
    ∑ ep, if (Box.mk l ep).U ≤ Y X then ∑ t ∈ tuples.filter (good ep), weight t else 0
  calc
    _ = ∑ t ∈ tuples, ∑ ep, if (Box.mk l ep).U ≤ Y X ∧ good ep t then weight t else 0 := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hprod, hn0, _⟩ := mem_heathBrownFactorizations.mp ht
      let coords := Fin.append t.1 t.2
      have hprod' : (∏ i, coords i) = n := by
        simpa only [coords, Fin.prod_univ_add, Fin.append_left, Fin.append_right] using hprod
      have hcoords (i : Fin (j + j)) : coords i ∈ Icc 1 (Y X) := by
        have hdvd : coords i ∣ n := hprod' ▸ dvd_prod_of_mem coords (mem_univ i)
        have hi := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
        exact mem_Icc.mpr ⟨hi, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans (mem_Icc.mp hn).2⟩
      let ep : Fin (j + j) → Fin (dyadicLevels (Y X)) := fun i =>
        ⟨Nat.log 2 (coords i), by
          rw [dyadicLevels, if_neg hY.ne']
          exact Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (hcoords i)).2)⟩
      have hgood : good ep t := by
        intro i
        have hi := (mem_Icc.mp (hcoords i)).1
        change coords i ∈ Ico (2 ^ Nat.log 2 (coords i)) (2 * 2 ^ Nat.log 2 (coords i))
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
        rw [mul_comm, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by decide) _
      have hU : (Box.mk l ep).U ≤ Y X := by
        exact (show (Box.mk l ep).U ≤ ∏ i, coords i from
          prod_le_prod' fun i _ => (mem_Ico.mp (hgood i)).1).trans (hprod'.symm ▸ (mem_Icc.mp hn).2)
      rw [sum_eq_single ep]
      · rw [if_pos ⟨hU, hgood⟩]
      · intro ep' _ hne
        refine if_neg fun ⟨_, hgood'⟩ => hne ?_
        funext i
        apply Fin.ext
        have hi := mem_Ico.mp (hgood' i)
        change 2 ^ (ep' i).val ≤ coords i ∧ coords i < 2 * 2 ^ (ep' i).val at hi
        rw [mul_comm 2, ← pow_succ] at hi
        exact (Nat.log_eq_of_pow_le_of_lt_pow hi.1 hi.2).symm
      · simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ep _
      by_cases h : (Box.mk l ep).U ≤ Y X
      · simp only [h, true_and, if_true, sum_filter]
      · simp [h]

set_option maxHeartbeats 4000000 in
theorem hb_point_boxes (X n : ℕ) (hn : n ∈ Icc 1 (Y X)) :
    vM n = ∑ box ∈ boxes X, boxSign box * ((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) := by
  have hY : n ≤ Y X := (mem_Icc.mp hn).2
  have hpow : Y X < (z X + 1) ^ kHB := by
    have hbase : 0 ≤ 2 * x X := by unfold x; positivity
    have hfloor : (2 * x X) ^ (1 / 4 : ℝ) < (z X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp := pow_lt_pow_left₀ hfloor (Real.rpow_nonneg hbase _) (by decide : 4 ≠ 0)
    rw [← Real.rpow_mul_natCast hbase] at hp
    norm_num at hp
    change 2 * (X : ℝ) < ((z X : ℝ) + 1) ^ 4 at hp
    exact_mod_cast hp
  rw [vM, heathBrown_identity_pointwise kHB (z X) n (by decide) (mem_Icc.mp hn).1 (hY.trans_lt hpow),
    ← Fin.sum_univ_eq_sum_range]
  rw [boxes, sum_filter]
  rw [← (boxEquiv X).symm.sum_comp (fun box =>
    if box.U ≤ Y X then boxSign box * ((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) else 0)]
  rw [Fintype.sum_sigma]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro l _
  rw [Complex.ofReal_mul, hb_level_partition hn l, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro ep _
  by_cases h : (Box.mk l ep).U ≤ Y X <;>
    simp [boxEquiv, boxSign, h, Complex.ofReal_mul, Complex.ofReal_pow]

set_option maxHeartbeats 4000000 in
theorem hb_boxes : ps_hb_boxes := by
  intro X hX
  refine ⟨fun α => ?_, box_card_bound X (by unfold Y; omega)⟩
  unfold S expSum
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ∑ box ∈ boxes X,
        boxSign box * (((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) * e ((n : ℝ) * α)) := by
      apply sum_congr rfl
      intro n hn
      rw [hb_point_boxes X n hn, sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro box _
      rw [← mul_sum]
      rfl

end TypeI

end
end Goldbach

end

section

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
theorem geomMajorant_nonneg (length : ℕ) (y : ℝ) : 0 ≤ geomMajorant length y := by
  unfold geomMajorant
  split
  · positivity
  · exact le_min (Nat.cast_nonneg _) (by unfold torusDist; positivity)

set_option maxHeartbeats 4000000 in
theorem geomMajorant_le_length (length : ℕ) (y : ℝ) :
    geomMajorant length y ≤ (length : ℝ) := by
  unfold geomMajorant
  split
  · exact le_rfl
  · exact min_le_left _ _

set_option maxHeartbeats 4000000 in
theorem mul_dist_of_small {t num : ℕ} (ht : 2 ≤ t) (hc : num.Coprime t)
    (i : ℤ) {γ : ℝ} (hγ : |γ| ≤ 1 / (t : ℝ) ^ 2) {h : ℕ}
    (hh : 1 ≤ h) (hht : h ≤ t / 2) (b : ℤ) :
    1 / (2 * (t : ℝ)) ≤ |(h : ℝ) * ((num : ℝ) / t + i + γ) - b| := by
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℤ := (h : ℤ) * num - (b - (h : ℤ) * i) * t
  have ha0 : a ≠ 0 := by
    intro ha
    have he := sub_eq_zero.mp ha
    have hd : (t : ℤ) ∣ (h : ℤ) * num := ⟨b - (h : ℤ) * i, by rw [he, mul_comm]⟩
    have hd' : t ∣ h * num := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd)
    have hdiv : t ∣ h := hc.symm.dvd_of_dvd_mul_right hd'
    have := Nat.le_of_dvd hh hdiv
    omega
  have ha : 1 / (t : ℝ) ≤ |(a : ℝ) / t| := by
    rw [abs_div, abs_of_pos htR]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs ha0) htR.le
  have hrewrite : (h : ℝ) * ((num : ℝ) / t + i + γ) - b =
      (a : ℝ) / t + (h : ℝ) * γ := by
    unfold a
    push_cast
    field_simp
    ring
  have hhR : (h : ℝ) ≤ (t : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show h * 2 ≤ t by omega)
  have herr : |(h : ℝ) * γ| ≤ 1 / (2 * (t : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
    calc
      _ ≤ ((t : ℝ) / 2) * (1 / (t : ℝ) ^ 2) :=
        mul_le_mul hhR hγ (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  rw [hrewrite]
  have htri := abs_sub_abs_le_abs_add ((a : ℝ) / t) ((h : ℝ) * γ)
  have hhalf : 1 / (t : ℝ) = 2 * (1 / (2 * (t : ℝ))) := by ring
  linarith only [ha, herr, htri, hhalf]

set_option maxHeartbeats 4000000 in
theorem block_bound {t length : ℕ} (ht : 2 ≤ t) (α : ℝ)
    (hsep : ∀ h : ℕ, 1 ≤ h → h ≤ t / 2 → ∀ b : ℤ,
      1 / (2 * (t : ℝ)) ≤ |(h : ℝ) * α - b|) (offset : ℕ) :
    (∑ k ∈ Icc 1 (t / 2), geomMajorant length (((offset + k : ℕ) : ℝ) * α)) ≤
      4 * (t : ℝ) * (1 + Real.log t) + (if offset = 0 then 0 else 2 * (length : ℝ)) := by
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let phase (k : ℕ) : ℝ := ((offset + k : ℕ) : ℝ) * α
  let scaled (k : ℕ) : ℝ := 2 * (t : ℝ) * (phase k - (round (phase k) : ℤ))
  let bin (k : ℕ) : ℤ := round (scaled k)
  let key (k : ℕ) : ℕ × Bool := ((bin k).natAbs, decide (0 ≤ bin k))
  have hscaled (k : ℕ) : |scaled k| = 2 * (t : ℝ) * torusDist (phase k) := by
    dsimp [scaled, torusDist]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (t : ℝ))]
  have hbin (k : ℕ) : (bin k : ℝ) - 1 / 2 ≤ scaled k ∧ scaled k < (bin k : ℝ) + 1 / 2 :=
    round_eq_iff.mp rfl
  have habsBin (k : ℕ) : ((bin k).natAbs : ℝ) ≤ |scaled k| + 1 / 2 := by
    have hh := abs_sub_abs_le_abs_sub ((bin k : ℤ) : ℝ) (scaled k)
    rw [abs_sub_comm ((bin k : ℤ) : ℝ)] at hh
    have hr := abs_sub_round (scaled k)
    change |scaled k - (bin k : ℝ)| ≤ 1 / 2 at hr
    have hcast : ((bin k).natAbs : ℝ) = |(bin k : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcast]
    linarith only [hh, hr]
  have hbin_le (k : ℕ) : (bin k).natAbs ≤ t := by
    by_contra! hh
    have hlarge : (t : ℝ) + 1 ≤ ((bin k).natAbs : ℝ) := by
      exact_mod_cast (show t + 1 ≤ (bin k).natAbs by omega)
    have hsmall : |scaled k| ≤ (t : ℝ) := by
      rw [hscaled]
      have h := mul_le_mul_of_nonneg_left (abs_sub_round (phase k)) (by positivity : 0 ≤ 2 * (t : ℝ))
      change 2 * (t : ℝ) * torusDist (phase k) ≤ 2 * (t : ℝ) * (1 / 2) at h
      linarith only [h]
    linarith only [habsBin k, hsmall, hlarge]
  have hscaled_sep {a b : ℕ} (ha : a ∈ Icc 1 (t / 2)) (hb : b ∈ Icc 1 (t / 2)) (hab : a < b) :
      1 ≤ |scaled b - scaled a| := by
    let m : ℤ := round (phase b) - round (phase a)
    have hdiff : scaled b - scaled a = 2 * (t : ℝ) * (((b - a : ℕ) : ℝ) * α - m) := by
      dsimp [scaled, phase, m]
      rw [Nat.cast_sub hab.le]
      push_cast
      ring
    have hh := hsep (b - a) (by omega) (by have := (mem_Icc.mp hb).2; omega) m
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * (t : ℝ))]
    simpa only [mul_comm (2 * (t : ℝ))] using (div_le_iff₀ (by positivity : 0 < 2 * (t : ℝ))).mp hh
  have hbin_inj : Set.InjOn bin (↑(Icc 1 (t / 2)) : Set ℕ) := by
    intro a ha b hb he
    change a ∈ Icc 1 (t / 2) at ha
    change b ∈ Icc 1 (t / 2) at hb
    have ha' := hbin a
    have hb' := hbin b
    rw [he] at ha'
    have hdiff : |scaled b - scaled a| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith only [ha', hb'], by linarith only [ha', hb']⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact False.elim ((not_lt_of_ge (hscaled_sep ha hb hab)) hdiff)
    · rfl
    · rw [abs_sub_comm] at hdiff
      exact False.elim ((not_lt_of_ge (hscaled_sep hb ha hba)) hdiff)
  have hkey_inj : Set.InjOn key (↑(Icc 1 (t / 2)) : Set ℕ) := by
    intro a ha b hb he
    apply hbin_inj ha hb
    have hn : (bin a).natAbs = (bin b).natAbs := congrArg Prod.fst he
    have hs : decide (0 ≤ bin a) = decide (0 ≤ bin b) := congrArg Prod.snd he
    by_cases ha' : 0 ≤ bin a <;> by_cases hb' : 0 ≤ bin b
    · exact (Int.natAbs_inj_of_nonneg_of_nonneg ha' hb').mp hn
    · simp [ha', hb'] at hs
    · simp [ha', hb'] at hs
    · exact (Int.natAbs_inj_of_nonpos_of_nonpos (le_of_not_ge ha') (le_of_not_ge hb')).mp hn
  let cap : ℝ := if offset = 0 then 0 else length
  let envelope (j : ℕ) : ℝ := if j = 0 then cap else (2 * (t : ℝ)) * (j : ℝ)⁻¹
  have hcap : 0 ≤ cap := by dsimp [cap]; split <;> positivity
  have henv (j : ℕ) : 0 ≤ envelope j := by dsimp [envelope]; split <;> positivity
  have hmajor (k : ℕ) (hk : k ∈ Icc 1 (t / 2)) :
      geomMajorant length (phase k) ≤ envelope (key k).1 := by
    change geomMajorant length (phase k) ≤ envelope (bin k).natAbs
    by_cases hk0 : bin k = 0
    · have ho : offset ≠ 0 := by
        intro he
        have hk' := mem_Icc.mp hk
        have hnear := hsep k hk'.1 hk'.2 (round (phase k))
        have harg : (k : ℝ) * α = phase k := by simp [phase, he]
        rw [harg] at hnear
        change 1 / (2 * (t : ℝ)) ≤ torusDist (phase k) at hnear
        rw [div_le_iff₀ (by positivity)] at hnear
        have hlarge : 1 ≤ |scaled k| := by rw [hscaled, mul_comm]; exact hnear
        have hsmall := abs_sub_round (scaled k)
        change |scaled k - (bin k : ℝ)| ≤ 1 / 2 at hsmall
        rw [hk0, Int.cast_zero, sub_zero] at hsmall
        linarith only [hlarge, hsmall]
      simpa [envelope, hk0, cap, ho] using geomMajorant_le_length length (phase k)
    · have hn : 0 < (bin k).natAbs := Int.natAbs_pos.mpr hk0
      have hnR : (1 : ℝ) ≤ ((bin k).natAbs : ℝ) := by exact_mod_cast hn
      have hd : ((bin k).natAbs : ℝ) ≤ 4 * (t : ℝ) * torusDist (phase k) := by
        have hh := habsBin k
        rw [hscaled] at hh
        linarith only [hh, hnR]
      have hd0 : 0 < torusDist (phase k) := by
        by_contra! hzero
        have hnon := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * (t : ℝ)) hzero
        linarith only [hnR, hd, hnon]
      rw [geomMajorant, if_neg hd0.ne']
      dsimp [envelope]
      rw [if_neg hn.ne']
      apply (min_le_right _ _).trans
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hd]
  have hsubset : (Icc 1 (t / 2)).image key ⊆ Icc 0 t ×ˢ (univ : Finset Bool) := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hbin_le k⟩, mem_univ _⟩
  have hsplit : Icc 0 t = insert 0 (Icc 1 t) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have heval : (∑ p ∈ Icc 0 t ×ˢ (univ : Finset Bool), envelope p.1) =
      2 * (cap + (2 * (t : ℝ)) * ∑ j ∈ Icc 1 t, ((j : ℝ))⁻¹) := by
    rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_sum, hsplit, sum_insert (by simp)]
    have he : (∑ j ∈ Icc 1 t, envelope j) = (2 * (t : ℝ)) * ∑ j ∈ Icc 1 t, ((j : ℝ))⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      simp [envelope, (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega)]
    rw [he]
    simp [envelope]
  calc
    _ ≤ ∑ k ∈ Icc 1 (t / 2), envelope (key k).1 := sum_le_sum hmajor
    _ = ∑ p ∈ (Icc 1 (t / 2)).image key, envelope p.1 :=
      (sum_image (f := fun p : ℕ × Bool => envelope p.1) hkey_inj).symm
    _ ≤ ∑ p ∈ Icc 0 t ×ˢ (univ : Finset Bool), envelope p.1 :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => henv p.1)
    _ = 2 * (cap + (2 * (t : ℝ)) * ∑ j ∈ Icc 1 t, ((j : ℝ))⁻¹) := heval
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (ModelCount.harm_le t)
        (show 0 ≤ 2 * (t : ℝ) by positivity)
      by_cases ho : offset = 0 <;> simp only [cap, ho, if_true, if_false] <;> linarith only [hh]

set_option maxHeartbeats 4000000 in
theorem sum_full_blocks (f : ℕ → ℝ) (length blocks : ℕ) :
    (∑ k ∈ Icc 1 (blocks * length), f k) =
      ∑ q ∈ range blocks, ∑ j ∈ Icc 1 length, f (q * length + j) := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [sum_range_succ, ← ih, Nat.succ_mul]
    simp_rw [← Ico_add_one_right_eq_Icc]
    rw [← sum_Ico_consecutive f (show 1 ≤ blocks * length + 1 by omega)
      (show blocks * length + 1 ≤ blocks * length + length + 1 by omega)]
    have he := sum_Ico_add f 1 (length + 1) (blocks * length)
    have hlo : 1 + blocks * length = blocks * length + 1 := Nat.add_comm _ _
    have hhi : length + 1 + blocks * length = blocks * length + length + 1 := by omega
    rw [hlo, hhi] at he
    rw [he]

set_option maxHeartbeats 4000000 in
theorem multiplier_blocks : ps_multiplier_blocks := by
  refine ⟨12, by norm_num, ?_⟩
  intro t length count num i γ ht _ hc hγ α
  let block := t / 2
  let n := count / block
  let f := fun k : ℕ => geomMajorant length ((k : ℝ) * α)
  let H := 1 + Real.log (t : ℝ)
  have hblock : 0 < block := by dsimp [block]; omega
  have hcover : count ≤ (n + 1) * block := by
    have h1 := Nat.mod_lt count hblock
    have h2 := Nat.mod_add_div count block
    rw [add_mul, one_mul, mul_comm n]
    change count ≤ block * (count / block) + block
    omega
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthree : t ≤ 3 * block := by dsimp [block]; omega
  have hnR : (n : ℝ) * (t : ℝ) ≤ 3 * (count : ℝ) := by
    have hh : n * t ≤ 3 * count := calc
      _ ≤ n * (3 * block) := Nat.mul_le_mul_left _ hthree
      _ = 3 * (n * block) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self count block)
    exact_mod_cast hh
  have hlog : 0 ≤ H := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have hsum (q : ℕ) : (∑ j ∈ Icc 1 block, f (q * block + j)) ≤
      4 * (t : ℝ) * H + (if q = 0 then 0 else 2 * (length : ℝ)) := by
    have he := block_bound (length := length) ht α
      (fun _ hh hht b => mul_dist_of_small ht hc i hγ hh hht b) (q * block)
    simpa [f, block, H, hblock.ne'] using he
  change (∑ k ∈ Icc 1 count, f k) ≤
    12 * ((t : ℝ) * H + (count : ℝ) * H + (count : ℝ) * length / t)
  calc
    _ ≤ ∑ k ∈ Icc 1 ((n + 1) * block), f k := by
      refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hcover) (fun _ _ _ => ?_)
      apply geomMajorant_nonneg
    _ = ∑ q ∈ range (n + 1), ∑ j ∈ Icc 1 block, f (q * block + j) := sum_full_blocks f block _
    _ ≤ ∑ q ∈ range (n + 1),
          (4 * (t : ℝ) * H + if q = 0 then 0 else 2 * (length : ℝ)) := sum_le_sum (fun q _ => hsum q)
    _ = 4 * (t : ℝ) * H + (n : ℝ) * (4 * (t : ℝ) * H + 2 * (length : ℝ)) := by
      rw [sum_range_succ']
      simp [sum_const, nsmul_eq_mul, add_comm]
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right hnR hlog
      have h2 : (n : ℝ) * (length : ℝ) ≤ 3 * ((count : ℝ) * length / t) := by
        calc
          _ ≤ (3 * (count : ℝ) / t) * (length : ℝ) :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ htR).mpr hnR) (Nat.cast_nonneg _)
          _ = _ := by ring
      have h3 : 0 ≤ (count : ℝ) * length / t := by positivity
      nlinarith only [h1, h2, h3, mul_nonneg htR.le hlog]

end
end Goldbach.TypeI

end

section

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
theorem one_le_L (X : ℕ) : 1 ≤ L X := by
  have hy : (2 * x X) = (Y X : ℝ) := by simp [Y, x]
  rw [L, hy]
  linarith only [Real.log_natCast_nonneg (Y X)]

set_option maxHeartbeats 4000000 in
theorem log_le_L {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) : Real.log n ≤ L X := by
  have hy : (2 * x X) = (Y X : ℝ) := by simp [Y, x]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
    (Nat.cast_le.mpr hnY : (n : ℝ) ≤ Y X)
  rw [L, hy]
  linarith only [hlog]

set_option maxHeartbeats 4000000 in
theorem coordinateWeight_norm_le {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    {n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) : ‖coordinateWeight box i n‖ ≤ L X := by
  unfold coordinateWeight
  split
  · rw [Complex.norm_intCast]
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact hmu.trans (one_le_L X)
  · split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact log_le_L hn hnY
    · simpa using one_le_L X

set_option maxHeartbeats 4000000 in
theorem weight_prod_le {X n : ℕ} (box : Box X) (select : Fin n → Fin (box.j + box.j))
    (t : Fin n → ℕ) (ht : ∀ i, 1 ≤ t i) (hprod : (∏ i, t i) ≤ Y X) :
    ‖∏ i, coordinateWeight box (select i) (t i)‖ ≤ L X ^ n := by
  have hpos : 0 < ∏ i, t i := prod_pos (fun i _ => ht i)
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : Fin n, L X := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact coordinateWeight_norm_le box (select i) (ht i)
        ((Nat.le_of_dvd hpos (dvd_prod_of_mem t (mem_univ i))).trans hprod)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

set_option maxHeartbeats 4000000 in
theorem short_box_bound {X : ℕ} (box : Box X) (α : ℝ) :
    ‖box.val α‖ ≤ 16 * L X ^ 8 * (box.U : ℝ) := by
  let tuples := (Fintype.piFinset (coordinateSet box)).filter (fun t => (∏ i, t i) ≤ Y X)
  have hcard : tuples.card ≤ box.U := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Box.U]
    exact prod_le_prod' (fun i _ => card_coordinateSet_le box i)
  have hsize : box.j + box.j ≤ 8 := by
    have hi := box.level.isLt
    change box.level.val < 4 at hi
    change (box.level.val + 1) + (box.level.val + 1) ≤ 8
    omega
  rw [box_val_eq_factors, norm_mul]
  apply (mul_le_mul_of_nonneg_right (norm_boxSign_le box) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ t ∈ tuples, ‖(∏ i, coordinateWeight box i (t i)) * e (((∏ i, t i : ℕ) : ℝ) * α)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _t ∈ tuples, L X ^ 8 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hcoords, hprod⟩ := mem_filter.mp ht
      rw [norm_mul, Exc.norm_e, mul_one]
      exact (weight_prod_le box id t (fun i =>
        (box_D_pos box i).trans_le (coordinateSet_lower box i (Fintype.mem_piFinset.mp hcoords i)))
        hprod).trans (pow_le_pow_right₀ (one_le_L X) hsize)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard)
        (pow_nonneg (zero_le_one.trans (one_le_L X)) _)

set_option maxHeartbeats 4000000 in
theorem phase_range_norm_le (hgeom : ps_interval_geom) (lo length cap : ℕ) (y : ℝ)
    (hlen : length ≤ cap) :
    ‖∑ j ∈ range length, e (((lo + j : ℕ) : ℝ) * y)‖ ≤ geomMajorant cap y := by
  have he : intervalGeom lo length y =
      ∑ j ∈ range length, e (((lo + j : ℕ) : ℝ) * y) := by
    rw [intervalGeom, Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast]
    apply sum_congr rfl
    intro j _
    congr 2
  rw [← he]
  obtain ⟨htriv, hrecip⟩ := hgeom lo length y
  have hcap := htriv.trans (Nat.cast_le.mpr hlen)
  rw [geomMajorant]
  split
  · exact hcap
  · rename_i hne
    exact le_min hcap (hrecip (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)))

set_option maxHeartbeats 4000000 in
theorem log_phase_range_norm_le (hgeom : ps_interval_geom) {X lo length cap : ℕ} (y : ℝ)
    (hlo : 1 ≤ lo) (hlen : length ≤ cap) (hhi : lo + length ≤ Y X + 1) :
    ‖∑ j ∈ range length, (Real.log (lo + j : ℕ) : ℂ) * e (((lo + j : ℕ) : ℝ) * y)‖ ≤
      2 * L X * geomMajorant cap y := by
  by_cases hz : length = 0
  · rw [hz, range_zero, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_L X)))
      (geomMajorant_nonneg _ _)
  let w (j : ℕ) := Real.log (lo + j : ℕ)
  let g (j : ℕ) := e (((lo + j : ℕ) : ℝ) * y)
  let G (j : ℕ) := ∑ i ∈ range j, g i
  let U := geomMajorant cap y
  have hU : 0 ≤ U := geomMajorant_nonneg _ _
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L X)
  have hG {j : ℕ} (hj : j ≤ length) : ‖G j‖ ≤ U :=
    phase_range_norm_le hgeom lo j cap y (hj.trans hlen)
  have hw (j : ℕ) : 0 ≤ w j := Real.log_natCast_nonneg _
  have hmon (j : ℕ) : w j ≤ w (j + 1) := by
    apply Real.log_le_log (Nat.cast_pos.mpr (show 0 < lo + j by omega))
    exact Nat.cast_le.mpr (by omega)
  have hlast : w (length - 1) ≤ L X := log_le_L (by omega) (by omega)
  change ‖∑ j ∈ range length, w j • g j‖ ≤ 2 * L X * U
  rw [sum_range_by_parts]
  change ‖w (length - 1) • G length -
    ∑ j ∈ range (length - 1), (w (j + 1) - w j) • G (j + 1)‖ ≤ 2 * L X * U
  calc
    _ ≤ ‖w (length - 1) • G length‖ +
        ∑ j ∈ range (length - 1), ‖(w (j + 1) - w j) • G (j + 1)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ L X * U + ∑ j ∈ range (length - 1), (w (j + 1) - w j) * U := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact mul_le_mul hlast (hG le_rfl) (norm_nonneg _) hL
      · apply sum_le_sum
        intro j hj
        have hdiff := sub_nonneg.mpr (hmon j)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        apply mul_le_mul_of_nonneg_left (hG _) hdiff
        have hj' := mem_range.mp hj
        omega
    _ = L X * U + (w (length - 1) - w 0) * U := by
      rw [← sum_mul, sum_range_sub]
    _ ≤ _ := by
      have hvar : w (length - 1) - w 0 ≤ L X := by linarith only [hlast, hw 0]
      have h := mul_le_mul_of_nonneg_right hvar hU
      linarith only [h]

set_option maxHeartbeats 4000000 in
theorem smooth_interval_norm_le (hgeom : ps_interval_geom) {X : ℕ} (box : Box X)
    (i : Fin (box.j + box.j)) (hi : box.j ≤ i.val) (last : ℕ)
    (hlo : box.D i ≤ last) (hhi : last ≤ 2 * box.D i) (hY : last ≤ Y X + 1) (y : ℝ) :
    ‖∑ n ∈ Ico (box.D i) last, coordinateWeight box i n * e ((n : ℝ) * y)‖ ≤
      2 * L X * geomMajorant (box.D i) y := by
  let D := box.D i
  let length := last - D
  have he : D + length = last := Nat.add_sub_of_le hlo
  have hlen : length ≤ D := by dsimp [length, D]; omega
  have hshift : (∑ n ∈ Ico D last, coordinateWeight box i n * e ((n : ℝ) * y)) =
      ∑ j ∈ range length, coordinateWeight box i (D + j) * e (((D + j : ℕ) : ℝ) * y) := by
    rw [← Nat.Ico_zero_eq_range]
    have h := sum_Ico_add (fun n : ℕ => coordinateWeight box i n * e ((n : ℝ) * y)) 0 length D
    simpa only [zero_add, Nat.add_comm length D, he] using h.symm
  rw [hshift]
  simp only [coordinateWeight, Nat.not_lt.mpr hi, if_false]
  by_cases hlog : i.val = box.j
  · simp only [hlog, if_true]
    exact log_phase_range_norm_le hgeom y (box_D_pos box i) hlen (he ▸ hY)
  · simp only [hlog, if_false, one_mul]
    have hU := geomMajorant_nonneg D y
    have hL := one_le_L X
    apply (phase_range_norm_le hgeom D length D y hlen).trans
    nlinarith only [hU, mul_nonneg (sub_nonneg.mpr hL) hU]

set_option maxHeartbeats 4000000 in
def otherFactors {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) :
    Finset (Fin (box.j + box.level.val) → ℕ) :=
  (Fintype.piFinset fun j => coordinateSet box (i.succAbove j)).filter
    fun t => (∏ j, t j) ≤ Y X / box.D i

set_option maxHeartbeats 4000000 in
def smoothFactors {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) (k : ℕ) : Finset ℕ :=
  (coordinateSet box i).filter fun n => n * k ≤ Y X

set_option maxHeartbeats 4000000 in
theorem otherFactors_pos {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    {t : Fin (box.j + box.level.val) → ℕ} (ht : t ∈ otherFactors box i) (j : Fin (box.j + box.level.val)) :
    0 < t j :=
  (box_D_pos box (i.succAbove j)).trans_le
    (coordinateSet_lower box (i.succAbove j) (Fintype.mem_piFinset.mp (mem_filter.mp ht).1 j))

set_option maxHeartbeats 4000000 in
theorem otherFactors_maps_to {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    {t : Fin (box.j + box.level.val) → ℕ} (ht : t ∈ otherFactors box i) :
    (∏ j, t j) ∈ Icc 1 (Y X / box.D i) :=
  mem_Icc.mpr ⟨prod_pos (fun j _ => otherFactors_pos box i ht j), (mem_filter.mp ht).2⟩

set_option maxHeartbeats 4000000 in
theorem box_val_split {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) (α : ℝ) :
    box.val α = boxSign box * ∑ t ∈ otherFactors box i,
      (∏ j, coordinateWeight box (i.succAbove j) (t j)) *
        ∑ n ∈ smoothFactors box i (∏ j, t j),
          coordinateWeight box i n * e ((n : ℝ) * (((∏ j, t j : ℕ) : ℝ) * α)) := by
  rw [box_val_eq_factors]
  congr 1
  simp_rw [mul_sum]
  rw [sum_sigma' (otherFactors box i) (fun t => smoothFactors box i (∏ j, t j))
    (fun t n => (∏ j, coordinateWeight box (i.succAbove j) (t j)) *
      (coordinateWeight box i n * e ((n : ℝ) * (((∏ j, t j : ℕ) : ℝ) * α))))]
  refine sum_nbij' (fun t => ⟨i.removeNth t, t i⟩) (fun p => i.insertNth p.2 p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hcoords, hprod⟩ := mem_filter.mp ht
    have hall := Fintype.mem_piFinset.mp hcoords
    have he : (∏ j : Fin (box.j + box.j), t j) = t i * (∏ j, t (i.succAbove j)) :=
      Fin.prod_univ_succAbove (n := box.j + box.level.val) t i
    rw [he] at hprod
    have hle : box.D i * (∏ j, t (i.succAbove j)) ≤ Y X :=
      (Nat.mul_le_mul_right _ (coordinateSet_lower box i (hall i))).trans hprod
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => hall (i.succAbove j)), ?_⟩,
      mem_filter.mpr ⟨hall i, hprod⟩⟩
    rw [Nat.le_div_iff_mul_le (box_D_pos box i), mul_comm]
    exact hle
  · intro p hp
    obtain ⟨hother, hsmooth⟩ := mem_sigma.mp hp
    obtain ⟨hcoord, hcut⟩ := mem_filter.mp hsmooth
    let t : Fin (box.j + box.j) → ℕ := i.insertNth (α := fun _ => ℕ) p.2 p.1
    have ht0 : t i = p.2 := by simp [t]
    have htj (j : Fin (box.j + box.level.val)) : t (i.succAbove j) = p.1 j := by simp [t]
    change t ∈ _
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · refine (Fin.forall_iff_succAbove
        (P := fun j => t j ∈ coordinateSet box j) i).mpr ⟨?_, ?_⟩
      · rwa [ht0]
      · intro j
        rw [htj]
        exact Fintype.mem_piFinset.mp (mem_filter.mp hother).1 j
    · have he : (∏ j : Fin (box.j + box.j), t j) =
          t i * (∏ j : Fin (box.j + box.level.val), t (i.succAbove j)) :=
        Fin.prod_univ_succAbove (n := box.j + box.level.val) t i
      have hrest : (∏ j : Fin (box.j + box.level.val), t (i.succAbove j)) = ∏ j, p.1 j :=
        prod_congr rfl fun j _ => htj j
      rw [he, ht0, hrest]
      exact hcut
  · intro t _
    exact Fin.insertNth_self_removeNth i t
  · intro p _
    simp
  · intro t _
    have hp : (∏ j : Fin (box.j + box.j), t j) = t i * (∏ j, t (i.succAbove j)) :=
      Fin.prod_univ_succAbove (n := box.j + box.level.val) t i
    have hw : (∏ j : Fin (box.j + box.j), coordinateWeight box j (t j)) =
        coordinateWeight box i (t i) * (∏ j, coordinateWeight box (i.succAbove j) (t (i.succAbove j))) :=
      Fin.prod_univ_succAbove (n := box.j + box.level.val) (fun j => coordinateWeight box j (t j)) i
    dsimp [Fin.removeNth]
    rw [hp, hw, Nat.cast_mul, mul_assoc (t i : ℝ)]
    ac_rfl

set_option maxHeartbeats 4000000 in
theorem smoothFactors_eq_Ico {X : ℕ} (box : Box X) (i : Fin (box.j + box.j))
    (hi : box.j ≤ i.val) {k : ℕ} (hk : 0 < k) :
    smoothFactors box i k = Ico (box.D i) (min (2 * box.D i) (Y X / k + 1)) := by
  ext n
  simp only [smoothFactors, coordinateSet, J_N, mem_filter, mem_Ico, Nat.not_lt.mpr hi, false_implies,
    and_true, lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hk, and_assoc]

set_option maxHeartbeats 4000000 in
theorem long_box_bound (hgeom : ps_interval_geom) {X : ℕ} (box : Box X)
    (i : Fin (box.j + box.j)) (hi : box.j ≤ i.val) (α : ℝ) (A : ℝ)
    (hfactor : ∀ k ∈ Icc 1 (Y X / box.D i),
      ((orderedFactorizations (box.j + box.level.val) k).card : ℝ) ≤ A) :
    ‖box.val α‖ ≤ 32 * L X ^ 8 * A *
      ∑ k ∈ Icc 1 (Y X / box.D i), geomMajorant (box.D i) ((k : ℝ) * α) := by
  let M := otherFactors box i
  let k (t : Fin (box.j + box.level.val) → ℕ) := ∏ j, t j
  let weight (t : Fin (box.j + box.level.val) → ℕ) :=
    ∏ j, coordinateWeight box (i.succAbove j) (t j)
  let E (n : ℕ) := geomMajorant (box.D i) ((n : ℝ) * α)
  let inside (n : ℕ) := ∑ q ∈ smoothFactors box i n,
    coordinateWeight box i q * e ((q : ℝ) * ((n : ℝ) * α))
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L X)
  have hsize : box.j + box.level.val ≤ 7 := by
    have h := box.level.isLt
    change box.level.val < 4 at h
    change box.level.val + 1 + box.level.val ≤ 7
    omega
  have hmaps : ∀ t ∈ M, k t ∈ Icc 1 (Y X / box.D i) := fun _ ht => otherFactors_maps_to box i ht
  have hweight {t} (ht : t ∈ M) : ‖weight t‖ ≤ L X ^ 7 := by
    have hkY : k t ≤ Y X := (mem_Icc.mp (hmaps t ht)).2.trans (Nat.div_le_self _ _)
    exact (weight_prod_le box i.succAbove t (otherFactors_pos box i ht) hkY).trans
      (pow_le_pow_right₀ (one_le_L X) hsize)
  have hinside {t} (ht : t ∈ M) : ‖inside (k t)‖ ≤ 2 * L X * E (k t) := by
    let D := box.D i
    let last := min (2 * D) (Y X / k t + 1)
    have hk0 : 0 < k t := (mem_Icc.mp (hmaps t ht)).1
    have hdiv : D ≤ Y X / k t := by
      rw [Nat.le_div_iff_mul_le hk0, mul_comm]
      exact (Nat.le_div_iff_mul_le (box_D_pos box i)).mp (mem_Icc.mp (hmaps t ht)).2
    have hlo : D ≤ last := le_min (by omega) (hdiv.trans (Nat.le_succ _))
    have hhi : last ≤ 2 * D := min_le_left _ _
    have hY : last ≤ Y X + 1 := (min_le_right _ _).trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
    dsimp [inside]
    rw [smoothFactors_eq_Ico box i hi hk0]
    exact smooth_interval_norm_le hgeom box i hi last hlo hhi hY _
  have hgroup : (∑ t ∈ M, E (k t)) ≤ A * ∑ n ∈ Icc 1 (Y X / box.D i), E n := by
    rw [← sum_fiberwise_of_maps_to' hmaps, mul_sum]
    apply sum_le_sum
    intro n hn
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (geomMajorant_nonneg _ _)
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hfactor n hn)
    intro t ht
    exact mem_orderedFactorizations.mpr ⟨(mem_filter.mp ht).2, by have := (mem_Icc.mp hn).1; omega⟩
  rw [box_val_split box i, norm_mul]
  change ‖boxSign box‖ * ‖∑ t ∈ M, weight t * inside (k t)‖ ≤
    32 * L X ^ 8 * A * ∑ n ∈ Icc 1 (Y X / box.D i), E n
  calc
    _ ≤ 16 * ∑ t ∈ M, ‖weight t * inside (k t)‖ :=
      mul_le_mul (norm_boxSign_le box) (norm_sum_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 16 * ∑ t ∈ M, L X ^ 7 * (2 * L X * E (k t)) := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro t ht
      rw [norm_mul]
      exact mul_le_mul (hweight ht) (hinside ht) (norm_nonneg _) (pow_nonneg hL _)
    _ = 32 * L X ^ 8 * (∑ t ∈ M, E (k t)) := by
      simp_rw [← mul_assoc, ← mul_sum]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hgroup (show 0 ≤ 32 * L X ^ 8 by positivity)

end
end Goldbach.TypeI

end

section

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
theorem ps_hb_boxes_of : ps_hb_boxes := TypeI.hb_boxes

set_option maxHeartbeats 4000000 in
theorem ps_multiplier_blocks_of : ps_multiplier_blocks := TypeI.multiplier_blocks

end
end Goldbach

end

section

namespace Goldbach.Progression

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
def point (s d b t : ℕ) : ℕ := s + 1 + (b + d * t)

set_option maxHeartbeats 4000000 in
lemma point_lt_in_window {s d b t T : ℕ} (hb : b < d) (ht : t < T) :
    s < point s d b t ∧ point s d b t ≤ s + d * T := by
  have hdt : d * (t + 1) ≤ d * T := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hdt
  unfold point
  omega

set_option maxHeartbeats 4000000 in
lemma point_inj {s d b b' t t' : ℕ} (hd : 0 < d) (hb : b < d) (hb' : b' < d)
    (h : point s d b t = point s d b' t') : b = b' ∧ t = t' := by
  change s + 1 + (b + d * t) = s + 1 + (b' + d * t') at h
  have hdigit : b + d * t = b' + d * t' := by omega
  have hb'' : b = b' := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using
      congrArg (fun n : ℕ => n % d) hdigit
  exact ⟨hb'', Nat.eq_of_mul_eq_mul_left hd (by omega)⟩

set_option maxHeartbeats 4000000 in
lemma point_surj {s d u n : ℕ} (hd : 0 < d) (hn : n ∈ Ioc s (s + d * u)) :
    ∃ b ∈ range d, ∃ t ∈ range u, point s d b t = n := by
  obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
  let k := n - (s + 1)
  have hk : k < d * u := by dsimp [k]; omega
  refine ⟨k % d, mem_range.mpr (Nat.mod_lt _ hd), k / d, mem_range.mpr ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hd).mpr
    simpa [Nat.mul_comm] using hk
  · unfold point
    rw [Nat.mod_add_div]
    dsimp [k]
    omega

set_option maxHeartbeats 4000000 in
noncomputable def residueMass (m : ℕ) (W : Finset ℕ) (z : ZMod m) : ℝ :=
  ∑ n ∈ W.filter (fun n : ℕ => (n : ZMod m) = z), ArithmeticFunction.vonMangoldt n

set_option maxHeartbeats 4000000 in
noncomputable def residueError (m : ℕ) (W : Finset ℕ) (h : ℕ) (z : ZMod m) : ℝ :=
  residueMass m W z - if IsUnit z then (h : ℝ) / m.totient else 0

end Goldbach.Progression

end

section

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
def clippedWindow (hi h s : ℕ) : Finset ℕ := Ioc (min hi (s - h)) (min hi s)

set_option maxHeartbeats 4000000 in
def clippedClassError {d : ℕ} (hi h s : ℕ) (z : ZMod d) : ℂ :=
  ∑ n ∈ (clippedWindow hi h s).filter (fun n : ℕ => (n : ZMod d) = z), (vM n - unitDensity d n)

set_option maxHeartbeats 4000000 in
def paddedError (hi d h n : ℕ) : ℂ :=
  if n ∈ Ioc h (h + hi) then vM (n - h) - unitDensity d (n - h) else 0

set_option maxHeartbeats 4000000 in
def coefficient (hi d length t : ℕ) : ℂ :=
  ∑ j ∈ range length, paddedError hi d (d * length) (t + d * j)

set_option maxHeartbeats 4000000 in
lemma step_product (X d length : ℕ) (α : ℝ) :
    stepError X d α * negativeBlock length ((d : ℝ) * α) =
      ∑ t ∈ Icc (d + 1) (d * length + Y X),
        coefficient (Y X) d length t * e (((t : ℝ) - (d * length : ℕ)) * α) := by
  let h := d * length
  have hstep : stepError X d α =
      ∑ n ∈ Icc 1 (Y X), (vM n - unitDensity d n) * e ((n : ℝ) * α) := by
    simp only [stepError, S, expSum, sub_mul, sum_sub_distrib]
  rw [hstep, negativeBlock, mul_sum]
  simp_rw [coefficient, sum_mul]
  rw [sum_comm (s := Icc (d + 1) (h + Y X))]
  refine sum_congr rfl fun j hj => ?_
  have hspan : d * j + d ≤ h := by
    have := Nat.mul_le_mul_left d (show j + 1 ≤ length from mem_range.mp hj)
    simpa only [Nat.mul_add, Nat.mul_one, h] using this
  simp only [paddedError, ite_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun t _ => t + d * j - h) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_Ioc.mp (mem_filter.mp ht).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t ht u hu he
    have ht' := (mem_Ioc.mp (mem_filter.mp ht).2).1
    have hu' := (mem_Ioc.mp (mem_filter.mp hu).2).1
    omega
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine ⟨n + h - d * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
  · intro t ht
    have ht' := (mem_Ioc.mp (mem_filter.mp ht).2).1
    rw [mul_assoc, ← Fourier.e_add]
    congr 2
    dsimp only [h]
    push_cast [Nat.cast_sub ht'.le]
    ring

set_option maxHeartbeats 4000000 in
lemma grid_mean_eq_coefficients {X d length : ℕ} (hh : d * length ≤ X) :
    gridMean (P X) (grid (P X)) (fun α => stepError X d α * negativeBlock length ((d : ℝ) * α)) =
      ∑ t ∈ Icc (d + 1) (d * length + Y X), ‖coefficient (Y X) d length t‖ ^ 2 := by
  have hbound : d * length + Y X < P X := by
    have := PowerSavingShell.twice_Y_lt_P X
    unfold Y at *
    omega
  have hP : 0 < P X := by omega
  have hFourier := Fourier.parseval_gen (P X) hP (Icc (d + 1) (d * length + Y X))
    (coefficient (Y X) d length) (fun t => (t : ℤ) - (d * length : ℕ)) (by
      intro t ht u hu hdvd
      have ht' := (mem_Icc.mp ht).2
      have hu' := (mem_Icc.mp hu).2
      have hdvd' : (P X : ℤ) ∣ (t : ℤ) - (u : ℤ) := by
        simpa only [sub_sub_sub_cancel_right] using hdvd
      have hzero := Int.eq_zero_of_abs_lt_dvd hdvd'
        (show |(t : ℤ) - (u : ℤ)| < (P X : ℤ) by rw [abs_lt]; omega)
      omega)
  have hphase (t k : ℕ) :
      (((t : ℤ) - (d * length : ℕ) : ℤ) : ℝ) * k / P X =
        ((t : ℝ) - (d * length : ℕ)) * gridPoint (P X) k := by
    simp [gridPoint, mul_div_assoc]
  simp_rw [hphase] at hFourier
  unfold gridMean grid
  simp_rw [step_product]
  rw [hFourier, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hP.ne')]

set_option maxHeartbeats 4000000 in
lemma mem_clippedWindow {hi h s n : ℕ} :
    n ∈ clippedWindow hi h s ↔ n + h ∈ Ioc s (s + h) ∧ n + h ∈ Ioc h (h + hi) := by
  simp only [clippedWindow, mem_Ioc]
  omega

set_option maxHeartbeats 4000000 in
def offsetResidue (d h s b : ℕ) : ZMod d := (b : ZMod d) + (s + 1 : ℕ) - (h : ℕ)

set_option maxHeartbeats 4000000 in
lemma offsetResidue_inj {d h s b b' : ℕ} (hb : b < d) (hb' : b' < d)
    (he : offsetResidue d h s b = offsetResidue d h s b') : b = b' := by
  unfold offsetResidue at he
  have hcast := add_right_cancel (sub_left_inj.mp he)
  simpa only [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hb'] using
    congrArg ZMod.val hcast

set_option maxHeartbeats 4000000 in
lemma sum_offsetResidue {d : ℕ} [NeZero d] (h s : ℕ) (f : ZMod d → ℝ) :
    ∑ b ∈ range d, f (offsetResidue d h s b) = ∑ z : ZMod d, f z := by
  refine sum_bij (fun b _ => offsetResidue d h s b) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro b hb b' hb' he
    exact offsetResidue_inj (mem_range.mp hb) (mem_range.mp hb') he
  · intro z _
    let a : ZMod d := z + (h : ZMod d) - (s + 1 : ℕ)
    refine ⟨a.val, mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [offsetResidue, ZMod.natCast_zmod_val]
    dsimp only [a]
    abel

set_option maxHeartbeats 4000000 in
lemma point_residue {d h s b j : ℕ} (hp : h ≤ Progression.point s d b j) :
    ((Progression.point s d b j - h : ℕ) : ZMod d) = offsetResidue d h s b := by
  rw [Nat.cast_sub hp]
  simp [Progression.point, offsetResidue, ZMod.natCast_self, add_left_comm] <;> ring

set_option maxHeartbeats 4000000 in
lemma coefficient_eq_class {hi d length s b : ℕ} (hd : 0 < d) (hb : b < d) :
    coefficient hi d length (s + 1 + b) =
      clippedClassError hi (d * length) s (offsetResidue d (d * length) s b) := by
  let h := d * length
  have hpoint (j : ℕ) : s + 1 + b + d * j = Progression.point s d b j := by
    simp only [Progression.point, add_assoc]
  simp only [coefficient, hpoint, paddedError, ← sum_filter, clippedClassError]
  refine sum_bij (fun j _ => Progression.point s d b j - h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    have hw := Progression.point_lt_in_window (s := s) hb (mem_range.mp hj)
    have hh := (mem_Ioc.mp hp).1.le
    apply mem_filter.mpr
    refine ⟨mem_clippedWindow.mpr ?_, point_residue hh⟩
    rw [Nat.sub_add_cancel hh]
    exact ⟨mem_Ioc.mpr hw, hp⟩
  · intro i hi' j hj he
    have hiH := (mem_Ioc.mp (mem_filter.mp hi').2).1
    have hjH := (mem_Ioc.mp (mem_filter.mp hj).2).1
    exact (Progression.point_inj hd hb hb (by omega : Progression.point s d b i =
      Progression.point s d b j)).2
  · intro n hn
    obtain ⟨hnW, hnz⟩ := mem_filter.mp hn
    obtain ⟨b', hb', j, hj, hp⟩ := Progression.point_surj hd (mem_clippedWindow.mp hnW).1
    have he : Progression.point s d b' j - h = n := by omega
    have hbEq := offsetResidue_inj (mem_range.mp hb') hb (calc
      _ = ((Progression.point s d b' j - h : ℕ) : ZMod d) := (point_residue (by omega)).symm
      _ = _ := by rw [he]; exact hnz)
    subst b'
    exact ⟨j, mem_filter.mpr ⟨hj, by rw [hp]; exact (mem_clippedWindow.mp hnW).2⟩, he⟩

set_option maxHeartbeats 4000000 in
lemma sum_coefficients_le_shifts (hi d length b : ℕ) (hb : b < d) :
    ∑ t ∈ Icc (d + 1) (d * length + hi), ‖coefficient hi d length t‖ ^ 2 ≤
      ∑ s ∈ range (d * length + hi), ‖coefficient hi d length (s + 1 + b)‖ ^ 2 := by
  let support := Icc (d + 1) (d * length + hi)
  calc
    _ = ∑ s ∈ (range (d * length + hi)).filter (fun s => s + 1 + b ∈ support),
        ‖coefficient hi d length (s + 1 + b)‖ ^ 2 := by
      refine sum_bij (fun t _ => t - (1 + b)) ?_ ?_ ?_ ?_
      · intro t ht
        have ht' := mem_Icc.mp ht
        have hid : t - (1 + b) + 1 + b = t := by omega
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [hid]⟩
      · intro t ht u hu he
        have ht' := (mem_Icc.mp ht).1
        have hu' := (mem_Icc.mp hu).1
        omega
      · intro s hs
        exact ⟨s + 1 + b, (mem_filter.mp hs).2, by omega⟩
      · intro t ht
        have ht' := (mem_Icc.mp ht).1
        rw [show t - (1 + b) + 1 + b = t by omega]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

set_option maxHeartbeats 4000000 in
lemma step_grid_le_clipped_variance {X d length : ℕ} [NeZero d] (hh : d * length ≤ X) :
    (d : ℝ) * gridMean (P X) (grid (P X))
        (fun α => stepError X d α * negativeBlock length ((d : ℝ) * α)) ≤
      ∑ s ∈ range (d * length + Y X), ∑ z : ZMod d,
        ‖clippedClassError (Y X) (d * length) s z‖ ^ 2 := by
  rw [grid_mean_eq_coefficients hh]
  have hcopies : (∑ _b ∈ range d, ∑ t ∈ Icc (d + 1) (d * length + Y X),
      ‖coefficient (Y X) d length t‖ ^ 2) =
      (d : ℝ) * ∑ t ∈ Icc (d + 1) (d * length + Y X), ‖coefficient (Y X) d length t‖ ^ 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← hcopies]
  refine (sum_le_sum (s := range d) fun b hb =>
    sum_coefficients_le_shifts (Y X) d length b (mem_range.mp hb)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ b ∈ range d,
        ‖clippedClassError (Y X) (d * length) s (offsetResidue d (d * length) s b)‖ ^ 2 :=
      sum_congr rfl fun b hb => by rw [coefficient_eq_class (NeZero.pos d) (mem_range.mp hb)]
    _ = _ := sum_offsetResidue (d * length) s (fun z => ‖clippedClassError (Y X) (d * length) s z‖ ^ 2)

end
end Goldbach.PowerSavingRankRange

end

section

namespace Goldbach.PowerSavingRankRange
open Finset GoldbachFivePower.Window SqrtBandGRH
open scoped Classical

set_option maxHeartbeats 4000000 in
lemma clipped_character_bound (_H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      3 ≤ X → d ≤ h → 1 ≤ h → h ≤ X →
      (∑ s ∈ range (h + Y X),
        ‖(∑ n ∈ clippedWindow (Y X) h s, vM n * χ (n : ZMod d)) -
          (if χ = 1 then ((clippedWindow (Y X) h s).card : ℂ) else 0)‖ ^ 2) ≤
        C * x X * h * L X ^ 4 := by
  obtain ⟨C,hC,hms⟩ := ms_vonMangoldt
  refine ⟨4*C + 6, by positivity, ?_⟩
  intro X d h _ χ hX hd hh hXh
  let W (s : ℕ) := Icc (s+1-h) (min s (Y X))
  have hy : Y X = 2 * X := rfl
  have hyR : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hr : 0 ≤ x X := Nat.cast_nonneg X
  have hbase : 0 < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
  have hL : 1 ≤ L X := PowerSavingGap.one_le_L X
  have hLL : Real.log (Y X : ℝ) ≤ L X := by rw [hyR, L]; linarith
  have hV := hms (Y X) d h χ (by omega) (by omega) hh (by omega)
  have hweight : (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) = vM := rfl
  rw [hweight] at hV
  have hsub : range (h+Y X) ⊆ range (Y X+1+h) := range_mono (by omega)
  have hfull : (∑ s ∈ range (h+Y X), ‖winErr vM χ (W s)‖ ^ 2) ≤ (2*C) * x X * h * L X ^ 4 := by
    have htrim := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hV
    calc
      _ ≤ C * (Y X : ℝ) * (h : ℝ) * Real.log (Y X : ℝ) ^ 4 := htrim
      _ ≤ C * (Y X : ℝ) * (h : ℝ) * L X ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLL 4) (by positivity)
      _ = _ := by rw [hyR]; ring
  have hI (s : ℕ) : clippedWindow (Y X) h s = (W s).erase 0 := by
    ext k
    simp only [clippedWindow, W, mem_Ioc, mem_erase, mem_Icc, le_min_iff]
    omega
  have cardCost : ((h + Y X : ℕ) : ℝ) * 2 ≤ 6 * x X * h * L X ^ 4 := by
    have hcount : ((h + Y X : ℕ) : ℝ) ≤ 3 * x X := by
      dsimp only [x]
      exact_mod_cast (show h + Y X ≤ 3 * X by omega)
    have hscale : 1 ≤ (h : ℝ) * L X ^ 4 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh) (one_le_pow₀ hL)
    calc
      _ ≤ (3 * x X) * 2 := mul_le_mul_of_nonneg_right hcount (by norm_num)
      _ = (6 * x X) * 1 := by ring
      _ ≤ (6 * x X) * ((h : ℝ) * L X ^ 4) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  change (∑ s ∈ range (h+Y X), ‖winErr vM χ (clippedWindow (Y X) h s)‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ s ∈ range (h+Y X), (2 * ‖winErr vM χ (W s)‖ ^ 2 + 2) := by
      apply sum_le_sum
      intro s _
      rw [hI]
      exact erasing_zero χ _
    _ = 2 * (∑ s ∈ range (h+Y X), ‖winErr vM χ (W s)‖ ^ 2) + ((h+Y X : ℕ) : ℝ) * 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 * ((2*C) * x X * h * L X ^ 4) + 6 * x X * h * L X ^ 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hfull (by norm_num)) cardCost
    _ = _ := by ring
end Goldbach.PowerSavingRankRange

end

section

namespace Goldbach.Progression

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
lemma sum_units_filter {m : ℕ} [NeZero m] {M : Type*}
    [AddCommMonoid M] (f : ZMod m → M) :
    ∑ u : (ZMod m)ˣ, f u = ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, f z := by
  refine sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ u.val, u.isUnit⟩
  · intro _ _ _ _ e
    exact Units.ext e
  · intro z hz
    obtain ⟨u, rfl⟩ := (mem_filter.mp hz).2
    exact ⟨u, mem_univ u, rfl⟩
  · intros
    rfl

set_option maxHeartbeats 4000000 in
lemma sum_char_units {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∑ z : (ZMod m)ˣ, χ z = if χ = 1 then (m.totient : ℂ) else 0 := by
  rw [sum_units_filter (fun z : ZMod m => χ z)]
  have h : ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, χ z = ∑ z : ZMod m, χ z := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases hz : IsUnit z
      · simp [hz]
      · simp [hz, MulChar.map_nonunit χ hz]
  rw [h]
  split_ifs with hc
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one hc

set_option maxHeartbeats 4000000 in
lemma residue_error_parseval {m : ℕ} [NeZero m] (W : Finset ℕ) (h : ℕ) :
    (m.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, (residueError m W h z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ m,
        ‖(∑ n ∈ W, vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0)‖ ^ 2 := by
  let F := fun z => (residueError m W h z : ℂ)
  have hP := sum_norm_sq_gcoef F
  have hreal (z : (ZMod m)ˣ) : ‖F (z : ZMod m)‖ ^ 2 = (residueError m W h z) ^ 2 := by
    simp [F, Complex.norm_real, sq_abs]
  rw [sum_congr rfl (fun z _ => hreal z), sum_units_filter (fun z => (residueError m W h z) ^ 2)] at hP
  rw [← hP]
  refine sum_congr rfl fun χ _ => ?_
  have hχ : (starRingEnd ℂ) (gcoef F χ) =
      (∑ n ∈ W, vM n * χ (n : ZMod m)) - (if χ = 1 then (h : ℂ) else 0) := by
    rw [conj_gcoef]
    have hterm (z : (ZMod m)ˣ) :
        χ z * (starRingEnd ℂ) (F z) =
          χ z * (residueMass m W z : ℂ) -
            χ z * ((h : ℂ) / (m.totient : ℂ)) := by
      simp [F, residueError, z.isUnit, Complex.ofReal_sub, Complex.ofReal_div, mul_sub]
    rw [sum_congr rfl (fun z _ => hterm z), sum_sub_distrib, ← sum_mul, sum_char_units]
    congr 1
    · have hfull : ∑ z : (ZMod m)ˣ, χ z * (residueMass m W z : ℂ) =
          ∑ z : ZMod m, χ z * (residueMass m W z : ℂ) := by
        rw [sum_units_filter (fun z => χ z * (residueMass m W z : ℂ)), sum_filter]
        exact sum_congr rfl fun z _ => by
          by_cases hz : IsUnit z
          · simp [hz]
          · simp [hz, MulChar.map_nonunit χ hz]
      rw [hfull, ← sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod m))
        (t := univ) (fun n _ => mem_univ (n : ZMod m))]
      refine sum_congr rfl fun z _ => ?_
      unfold residueMass
      rw [Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [(mem_filter.mp hn).2, mul_comm, vM]
    · split_ifs
      · have ht : (m.totient : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
        field_simp
      · simp
  rw [← hχ, Complex.norm_conj]

end Goldbach.Progression

end

end RoughShiftExceptionalLibrary
