import Mathlib
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup010
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup011
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup021

-- SPDX-License-Identifier: Apache-2.0

section
-- WedgeReal
/-!
Adapted from @zhengjieji, Seven.Part021 (commit 108bb05fa).
Licensed under the Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0

A four-direction construction for sums of real units. A large power at
one place forces a small one at the opposite place. Rounding in the
logarithmic plane bounds both transverse logarithms, while a fixed
initial shift ensures that the primary row dominates the other rows.
-/
section
open Filter Topology
open scoped Classical
noncomputable section
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen

private def projLogHom (m : ℕ) : ℤ × ℤ →+ ℝ where
  toFun := uLog₁ m
  map_zero' := by simp [uLog₁_eq]
  map_add' u v := by
    simp only [uLog₁_eq, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

lemma uLog₁_injective {m : ℕ} (hm : 0 < m) : Function.Injective (uLog₁ m) := by
  intro u v h
  have hz : uLog₁ m (u-v) = 0 := by rw [uLog₁_sub,h,sub_self]
  rw [uLog₁_eq, mul_eq_zero] at hz
  obtain ⟨h₁,h₂⟩ := log_relation _ _ (hz.resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  exact sub_eq_zero.mp (Prod.ext h₁ h₂)

lemma uLog₁_dense {m : ℕ} (hm : 0 < m) {x y : ℝ} (h : x < y) :
    ∃ g : ℤ × ℤ, x < uLog₁ m g ∧ uLog₁ m g < y := by
  rcases (projLogHom m).range.dense_or_isCyclic with hd|hc
  · obtain ⟨_,⟨g,rfl⟩,h⟩ := hd.exists_between h
    exact ⟨g,h⟩
  · have hi : Function.Injective (projLogHom m) := uLog₁_injective hm
    let e := AddEquiv.ofBijective (projLogHom m).rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), (projLogHom m).rangeRestrict_surjective⟩
    exact (not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ (e.isAddCyclic.mpr hc)).elim

private lemma wedge_round {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, ∃ w : ℤ × ℤ,
      t ≤ uLog₁ m w ∧ uLog₁ m w ≤ t + 2*D ∧ |uLog₂ m w| ≤ D := by
  let D := m * (|logAlpha| + |logBeta|)
  refine ⟨D, by unfold D; positivity, fun t => ?_⟩
  let a := (t+D) * logAlpha / (m*logDet)
  let b := (t+D) * logBeta / (m*logDet)
  have hd : 0 < logDet := log_det_pos
  have ha : m * (a*logAlpha + b*logBeta) = t+D := by
    unfold a b
    field_simp
    unfold logDet
    ring
  have hb : m * (a*logBeta + b*(-logAlpha)) = 0 := by
    unfold a b
    ring
  have h (x y : ℝ) : |((⌊x⌋:ℝ)-x)*y| ≤ |y| := by
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  refine ⟨(⌊a⌋,⌊b⌋),?_⟩
  have h₁ : |uLog₁ m (⌊a⌋,⌊b⌋) - (t+D)| ≤ D := by
    rw [uLog₁_eq, ← ha, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    exact (abs_add_le _ _).trans (add_le_add (h a _) (h b _))
  have h₂ : |uLog₂ m (⌊a⌋,⌊b⌋) - 0| ≤ D := by
    rw [uLog₂_eq, ← hb, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    simpa only [abs_neg, add_comm] using
      (abs_add_le _ _).trans (add_le_add (h a logBeta) (h b (-logAlpha)))
  rw [sub_zero] at h₂
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  exact ⟨by linarith, by linarith, h₂⟩

def wedgeEmb : Fin 4 → O →+* ℂ :=
  ![embedO, embedO.comp periodRotate, (embedO.comp periodRotate).comp periodRotate,
    ((embedO.comp periodRotate).comp periodRotate).comp periodRotate]

private def orient (i : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ :=
  ![u, unitTurn (unitTurn (unitTurn u)), unitTurn (unitTurn u), unitTurn u] i

private lemma wedge_primary (i : Fin 4) (u : ℤ × ℤ) (m : ℕ) :
    unitLog (wedgeEmb i) (unitScale m (orient i u)) = uLog₁ m u := by
  fin_cases i
  · rfl
  · change uLog₂ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₂_turn, uLog₃_turn, uLog₄_turn]
  · change uLog₃ m (unitTurn (unitTurn u)) = _
    rw [uLog₃_turn, uLog₄_turn]
  · exact uLog₄_turn m u

private lemma wedge_secondary {i j : Fin 4} (h : i ≠ j) (u : ℤ × ℤ) (m : ℕ) :
    unitLog (wedgeEmb i) (unitScale m (orient j u)) = uLog₂ m u ∨
    unitLog (wedgeEmb i) (unitScale m (orient j u)) = uLog₃ m u ∨
    unitLog (wedgeEmb i) (unitScale m (orient j u)) = uLog₄ m u := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · right; right
    change uLog₁ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₁_turn, uLog₂_turn, uLog₃_turn]
  · right; left
    change uLog₁ m (unitTurn (unitTurn u)) = _
    rw [uLog₁_turn, uLog₂_turn]
  · left
    change uLog₁ m (unitTurn u) = _
    rw [uLog₁_turn]
  · left
    rfl
  · exact (h rfl).elim
  · right; right
    change uLog₂ m (unitTurn (unitTurn u)) = _
    rw [uLog₂_turn, uLog₃_turn]
  · right; left
    change uLog₂ m (unitTurn u) = _
    rw [uLog₂_turn]
  · right; left
    rfl
  · left
    change uLog₃ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₃_turn, uLog₄_turn, uLog₁_turn]
  · exact (h rfl).elim
  · right; right
    change uLog₃ m (unitTurn u) = _
    rw [uLog₃_turn]
  · right; right
    rfl
  · right; left
    change uLog₄ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₄_turn, uLog₁_turn, uLog₂_turn]
  · left
    change uLog₄ m (unitTurn (unitTurn u)) = _
    rw [uLog₄_turn, uLog₁_turn]
  · exact (h rfl).elim

private lemma row_gap {N : ℕ} (v : Fin N → ℂ) {b B E A : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hE : 0 < E) (hA : 1 + 2*b*B ≤ A)
    (hu : ∀ i, ‖v i‖ ≤ b*E*A^i.val)
    (hl : ∀ i, v i ≠ 0 → E*A^i.val ≤ B*‖v i‖)
    (hn : ∃ i, v i ≠ 0) :
    E ≤ 2*B*‖∑ i, v i‖ := by
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s Fin.val hs
  have ha : 1 ≤ A := by nlinarith [mul_pos hb hB]
  have ha' : 0 < A := zero_lt_one.trans_le ha
  let T := s.erase j
  have hm : T.image Fin.val ⊆ Finset.range j.val := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_range.mpr ((hmax i hmem).lt_of_ne (fun h => hne (Fin.ext h)))
  have hp : ‖∑ i ∈ T, v i‖ ≤ b*E*(∑ n ∈ Finset.range j.val, A^n) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_injOn Fin.val
      Fin.val_injective.injOn hm (fun i _ => hu i) (fun _ _ _ => by positivity))
  have hg : 2*B*‖∑ i ∈ T, v i‖ ≤ E*(A^j.val - 1) := by
    rw [← geom_sum_mul_of_one_le ha]
    have hsum : (0:ℝ) ≤ ∑ n ∈ Finset.range j.val, A^n := by positivity
    calc
      _ ≤ 2*B*(b*E*(∑ n ∈ Finset.range j.val, A^n)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = E*((∑ n ∈ Finset.range j.val, A^n)*(2*b*B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hsum) hE.le
  have hj' := hl j (Finset.mem_filter.mp hj).2
  have he : ∑ i, v i = (∑ i ∈ T, v i) + v j := by
    rw [show T = s.erase j from rfl, Finset.sum_erase_add _ _ hj]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn =>
      by_contra fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)).symm
  rw [he]
  have hw := norm_sub_le ((∑ i ∈ T, v i) + v j) (∑ i ∈ T, v i)
  rw [add_sub_cancel_left] at hw
  have hi := mul_le_mul_of_nonneg_left hw hB.le
  nlinarith [mul_nonneg hB.le (norm_nonneg (v j))]

private lemma wedge_edge_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : Fin 4,
      ‖wedgeEmb i 1‖ ≤ C ∧ 1 ≤ C*‖wedgeEmb i 1‖ :=
  ⟨1,le_rfl,fun _ => by simp⟩

private lemma wedge_digit {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ)
    (hδ' : δ ≤ 1/(k:ℝ)) (x : Fin k) :
    Real.exp (x.val*δ) ≤ 3 ∧ ∀ y : Fin k, x < y →
      1 ≤ (2*k:ℝ) * (Real.exp (y.val*δ) - Real.exp (x.val*δ)) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hδ0 : 0 ≤ δ := (by positivity : (0:ℝ) ≤ 1/(2*k:ℝ)).trans hδ
  constructor
  · apply le_trans _ Real.exp_one_lt_three.le
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr x.isLt.le) hδ0).trans
      ((mul_le_mul_of_nonneg_left hδ' hk'.le).trans_eq (mul_one_div_cancel hk'.ne'))
  intro y h
  have hxy : (x.val:ℝ) + 1 ≤ y.val := by exact_mod_cast (show x.val + 1 ≤ y.val from h)
  have he : Real.exp (x.val*δ) + δ ≤ Real.exp (y.val*δ) := by
    apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hδ0))
    rw [add_mul, one_mul, Real.exp_add]
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg x.val) hδ0)
    nlinarith [Real.add_one_le_exp δ]
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < 2*k)]
  linarith

private lemma wedge_diff {k : ℕ} {δ C M : ℝ} (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ)
    (hδ' : δ ≤ 1/(k:ℝ)) (hC : 0 < C) (hM : 0 < M)
    {d : ℂ} (hd : ‖d‖ ≤ C) (hd' : 1 ≤ C*‖d‖)
    (u : Fin k → ℂ) (hu : ∀ x, ‖u x‖ = M*Real.exp (x.val*δ))
    (x y : Fin k) :
    ‖d*u x - d*u y‖ ≤ 6*C*M ∧
    (x ≠ y → M ≤ (2*(k:ℝ)*C)*‖d*u x - d*u y‖) := by
  have h (x : Fin k) : ‖d*u x‖ ≤ C*(M*3) := by
    rw [norm_mul, hu]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left (wedge_digit hk hδ hδ' x).1 hM.le)
      (by positivity) hC.le
  have hgap (x y : Fin k) (hxy : x < y) :
      M ≤ (2*(k:ℝ)*C)*‖d*u y - d*u x‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm_sub_norm_le (d*u y) (d*u x))
      (by positivity : 0 ≤ 2*(k:ℝ)*C))
    rw [norm_mul, norm_mul, hu, hu]
    refine (le_mul_of_one_le_right hM.le (one_le_mul_of_one_le_of_one_le hd'
      ((wedge_digit hk hδ hδ' x).2 y hxy))).trans_eq ?_
    ring
  constructor
  · exact (norm_sub_le _ _).trans (by linarith [h x,h y])
  · intro hxy
    rcases lt_or_gt_of_ne hxy with hxy|hxy
    · rw [norm_sub_rev]
      exact hgap x y hxy
    · exact hgap y x hxy

private lemma wedge_no_collision {N k : ℕ} {δ A C E R : ℝ}
    (hk : 0 < k) (hδ : 1 / (2*k:ℝ) ≤ δ) (hδ' : δ ≤ 1/(k:ℝ)) (hC : 0 < C)
    (hR : 0 < R) (hA : 1 + 2*(6*C)*(2*k*C) ≤ A) (hE : 2*(2*k*C)*(4*(N:ℝ)*(2*(C*R))) < E)
    (u : Fin 4 → Fin N → Fin k → O)
    (hu : ∀ i j x, ‖wedgeEmb i (u i j x)‖ = E*A^j.val*Real.exp (x.val*δ))
    (hv : ∀ i i' j x, i ≠ i' → ‖wedgeEmb i (u i' j x)‖ ≤ R)
    (d : Fin 4 → Fin N → O)
    (hd : ∀ i r j, ‖wedgeEmb i (d r j)‖ ≤ C ∧ 1 ≤ C * ‖wedgeEmb i (d r j)‖) :
    Function.Injective (fun x : Fin 4 → Fin N → Fin k => ∑ i, ∑ j, d i j * u i j (x i j)) := by
  intro x y heq
  funext i l
  by_contra h
  let f (r : Fin 4) (j : Fin N) (t : Fin k) := wedgeEmb i (d r j) * wedgeEmb i (u r j t)
  let v (r : Fin 4) (j : Fin N) := f r j (x r j) - f r j (y r j)
  have hz : ∑ r, ∑ j, v r j = 0 := by
    simp only [v, f, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
    exact sub_eq_zero.mpr (congrArg (wedgeEmb i) heq)
  have he : 0 < E := lt_of_le_of_lt (by positivity) hE
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hg (j : Fin N) : ‖v i j‖ ≤ 6*C*(E*A^j.val) ∧
      (x i j ≠ y i j → E*A^j.val ≤ (2*(k:ℝ)*C)*‖v i j‖) :=
    wedge_diff hk hδ hδ' hC (by positivity) (hd i i j).1 (hd i i j).2
      (fun t => wedgeEmb i (u i j t)) (hu i j) _ _
  have hw : E ≤ 2*(2*(k:ℝ)*C)*‖∑ j, v i j‖ := by
    apply row_gap (v i) (by positivity : 0 < 6*C) (by positivity) he hA
    · intro j
      rw [mul_assoc (6*C) E]
      exact (hg j).1
    · intro j hn
      exact (hg j).2 (fun h => hn (by unfold v; rw [h,sub_self]))
    · refine ⟨l,fun hl => ?_⟩
      have hh := (hg l).2 h
      rw [hl, norm_zero, mul_zero] at hh
      exact (not_le.mpr (by positivity : 0 < E*A^l.val)) hh
  have hother (r : Fin 4) (hr : i ≠ r) (j : Fin N) (t : Fin k) : ‖f r j t‖ ≤ C*R := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul (hd i r j).1 (hv i r j t hr) (norm_nonneg _) hC.le
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hz
  have hle : ‖∑ j, v i j‖ ≤ 4*(N:ℝ)*(2*(C*R)) := by
    rw [show (∑ j, v i j) = -(∑ r ∈ Finset.univ.erase i, ∑ j, v r j) from
      (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)), norm_neg]
    calc
      _ ≤ ∑ r ∈ Finset.univ.erase i, ∑ j, (2*(C*R)) := by
        apply (norm_sum_le _ _).trans
        refine Finset.sum_le_sum fun r hr => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        have hri := (Finset.mem_erase.mp hr).1.symm
        apply (norm_sub_le _ _).trans
        rw [two_mul]
        exact add_le_add (hother r hri j _) (hother r hri j _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_fin, ← mul_assoc]
        have hh : ((Finset.univ.erase i).card:ℝ) ≤ 4 := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin 4)
        gcongr
  exact (not_le.mpr hE) (hw.trans (mul_le_mul_of_nonneg_left hle (by positivity)))

private lemma wedge_step_size {a C D η : ℝ} {m : ℕ}
    (hC : 0 < C) (hη : 0 < η)
    (hr : ∀ t : ℝ, ∃ w : ℤ × ℤ,
      t ≤ uLog₁ m w ∧ uLog₁ m w ≤ t + 2*D ∧ |uLog₂ m w| ≤ D) :
    ∀ᶠ k : ℕ in atTop, ∃ w : ℤ × ℤ, 1 + 2*(6*C)*(2*k*C) ≤ Real.exp (uLog₁ m w) ∧
      a + uLog₁ m w + 1 ≤ (1+η/2)*Real.log k ∧ |uLog₂ m w| ≤ D ∧ 0 ≤ uLog₁ m w := by
  let b := 1 + 24*C^2
  have hb : 1 ≤ b := by unfold b; nlinarith
  have hb0 := zero_lt_one.trans_le hb
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (eventually_ge_atTop ((a+2*D+1+Real.log b)/(η/2)))] with k hk h
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk0 := zero_lt_one.trans_le hk'
  have hp := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hb hk')
  obtain ⟨w, hl, hu, hw⟩ := hr (Real.log (b*k))
  refine ⟨w, ?_, ?_, hw, hp.trans hl⟩
  · apply le_trans _ ((Real.log_le_iff_le_exp (by positivity : 0 < b*k)).mp hl)
    unfold b
    nlinarith
  · have he : (a+2*D+1+Real.log b) ≤ Real.log k*(η/2) :=
      (div_le_iff₀ (by positivity : 0 < η/2)).mp h
    rw [Real.log_mul hb0.ne' hk0.ne'] at hu
    linarith

private lemma wedge_expansion {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B*N < Real.exp (N*a) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ha
  filter_upwards [eventually_gt_atTop 0, ((Real.tendsto_exp_div_pow_atTop 1).comp ht).eventually
    (eventually_gt_atTop (B/a))] with N hN h
  change B/a < Real.exp (N*a) / ((N:ℝ)*a)^1 at h
  rw [pow_one, lt_div_iff₀ (by positivity)] at h
  exact lt_of_eq_of_lt (by field_simp : B*N = B/a*(N*a)) h

private def wedgeBase (g w d : ℤ × ℤ) (N j x : ℕ) : ℤ × ℤ :=
  ((N:ℤ) * g.1 + j*w.1 + x*d.1, (N:ℤ) * g.2 + j*w.2 + x*d.2)

private lemma wedgeBase_eq (m : ℕ) (g w d : ℤ × ℤ) (N j x : ℕ) :
    uLog₁ m (wedgeBase g w d N j x) = N*uLog₁ m g + j*uLog₁ m w + x*uLog₁ m d ∧
    uLog₂ m (wedgeBase g w d N j x) = N*uLog₂ m g + j*uLog₂ m w + x*uLog₂ m d := by
  simp only [uLog₁_eq, uLog₂_eq, wedgeBase, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  constructor <;> ring

private def dirCost (k : ℕ) (g w d : ℤ × ℤ) :=
  |(g.1:ℝ)| + |(g.2:ℝ)| + |(w.1:ℝ)| + |(w.2:ℝ)| + k * (|(d.1:ℝ)|+|(d.2:ℝ)|)

private lemma wedgeBase_bound {N k : ℕ} (hN : 1 ≤ N) (g w d : ℤ × ℤ)
    (i : Fin 4) (j : Fin N) (x : Fin k) :
    let u := orient i (wedgeBase g w d N j.val x.val)
    |(u.1:ℝ)| ≤ (1+dirCost k g w d)*N ∧ |(u.2:ℝ)| ≤ (1+dirCost k g w d)*N := by
  have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hc (a b c : ℤ) :
      |(N:ℝ)*a + j.val*(b:ℝ) + x.val*(c:ℝ)| ≤
      (|(a:ℝ)| + |(b:ℝ)| + k*|(c:ℝ)|)*(N:ℝ) := by
    apply (abs_add_le _ _).trans
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    simp only [abs_mul, Nat.abs_cast]
    have hj : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
    have hx : (x.val:ℝ) ≤ k := Nat.cast_le.mpr x.isLt.le
    have h₁ := mul_le_mul_of_nonneg_right hj (abs_nonneg (b:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (hx.trans (le_mul_of_one_le_right
      (Nat.cast_nonneg _) hn)) (abs_nonneg (c:ℝ))
    linarith
  let u := wedgeBase g w d N j.val x.val
  have hsum : |(u.1:ℝ)| + |(u.2:ℝ)| ≤ (1+dirCost k g w d)*N := by
    simp only [u, wedgeBase, Int.cast_add, Int.cast_mul, Int.cast_natCast, dirCost]
    linarith [hc g.1 w.1 d.1, hc g.2 w.2 d.2]
  have h₁ : |(u.1:ℝ)| ≤ (1+dirCost k g w d)*N := by linarith [abs_nonneg (u.2:ℝ)]
  have h₂ : |(u.2:ℝ)| ≤ (1+dirCost k g w d)*N := by linarith [abs_nonneg (u.1:ℝ)]
  change |((orient i u).1:ℝ)| ≤ _ ∧ |((orient i u).2:ℝ)| ≤ _
  fin_cases i
  · exact ⟨h₁,h₂⟩
  · change |((- -u.2:ℤ):ℝ)| ≤ _ ∧ |((-u.1:ℤ):ℝ)| ≤ _
    simpa only [neg_neg, Int.cast_neg, abs_neg] using And.intro h₂ h₁
  · change |((-u.1:ℤ):ℝ)| ≤ _ ∧ |((-u.2:ℤ):ℝ)| ≤ _
    simpa only [Int.cast_neg, abs_neg] using And.intro h₁ h₂
  · change |((-u.2:ℤ):ℝ)| ≤ _ ∧ |(u.1:ℝ)| ≤ _
    simpa only [Int.cast_neg, abs_neg] using And.intro h₂ h₁

private lemma wedge_transverse {a b D : ℝ} (_hD : 0 ≤ D) (ha : |a| ≤ D) (hb : |b| ≤ D)
    (c : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin N, ∀ x : Fin k,
      |N*a + j.val*b + x.val*c| ≤ N*(2*D+1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (k*|c|))] with N h
  change k*|c| ≤ (N:ℝ) at h
  intro j x
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul, Nat.abs_cast]
  have hx : (x.val:ℝ) ≤ k := Nat.cast_le.mpr x.isLt.le
  have hj : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
  linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg c),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg N),
    mul_le_mul hj hb (abs_nonneg _) (Nat.cast_nonneg N)]

private lemma wedge_height_log {a b δ η : ℝ} {N k : ℕ} (hN : 1 ≤ N) (hk : 0 < k)
    (hb : 0 ≤ b) (hδ : δ ≤ 1/(k:ℝ)) (hL : a + b + 1 ≤ (1+η/2)*Real.log k)
    (j : Fin N) (x : Fin k) :
    N*a + j.val*b + x.val*δ ≤ Real.log k*((1+η/2)*N) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h1 : (x.val:ℝ)*δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr x.isLt.le) (by positivity)).trans_eq
        (mul_one_div_cancel hk'.ne'))
  have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hj : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
  have h2 := mul_le_mul_of_nonneg_right hj hb
  linarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg N)]

def IsPositionEdge (d : O) : Prop :=
  d = 1

set_option maxHeartbeats 1200000 in
theorem wedge_geometry {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ h : Fin (4*N) → Fin k → ℤ × ℤ,
      (∀ l x, |((h l x).1:ℝ)| ≤ C*N ∧ |((h l x).2:ℝ)| ≤ C*N) ∧
      (∀ l x, cubicHeight (unitScale m (h l x)) ≤ (k:ℝ)^((1+η/2)*N:ℝ)) ∧
      (∀ d : Fin (4*N) → O, (∀ l, IsPositionEdge (d l)) →
        Function.Injective (fun x : Fin (4*N) → Fin k =>
          ∑ l, d l * (unitScale m (h l (x l)) : O))) := by
  obtain ⟨D,hD,hr⟩ := wedge_round hm
  obtain ⟨g,hga,_,hgb⟩ := hr (2*D+2)
  have hg : 0 < uLog₁ m g := by linarith
  have hga' : 0 < uLog₁ m g - (2*D+1) := by linarith
  obtain ⟨C,hC,he⟩ := wedge_edge_bounds
  have hC' := zero_lt_one.trans_le hC
  filter_upwards [wedge_step_size (a := uLog₁ m g) hC' hη hr, eventually_gt_atTop 1]
    with k hL hk
  obtain ⟨w,hA,hL,hwb,hwa⟩ := hL
  have hk0 := zero_lt_one.trans hk
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk0
  obtain ⟨d,hδ,hδ'⟩ := uLog₁_dense hm
    (show 1/(2*k:ℝ) < 1/(k:ℝ) from one_div_lt_one_div_of_lt hk' (by linarith))
  have hd : 0 < uLog₁ m d := lt_trans (by positivity) hδ
  refine ⟨1+dirCost k g w d, le_add_of_nonneg_right (by unfold dirCost; positivity),?_⟩
  filter_upwards [eventually_ge_atTop 1, wedge_transverse hD hgb hwb (uLog₂ m d) k,
    wedge_expansion hga' (2*(2*k*C)*(4*(2*C)))] with N hN ht hE
  let v (j : Fin N) (x : Fin k) := wedgeBase g w d N j.val x.val
  let U (i : Fin 4) (j : Fin N) (x : Fin k) := (unitScale m (orient i (v j x)) : O)
  have hv (i r : Fin 4) (j : Fin N) (x : Fin k) (h : i ≠ r) :
      unitLog (wedgeEmb i) (unitScale m (orient r (v j x))) ≤ N*(2*D+1) := by
    rcases wedge_secondary h (v j x) m with h'|h'|h'
    · rw [h', (wedgeBase_eq m g w d N j.val x.val).2]
      exact (abs_le.mp (ht j x)).2
    · rw [h', uLog₃_eq, (wedgeBase_eq m g w d N j.val x.val).1]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [h', uLog₄_eq, (wedgeBase_eq m g w d N j.val x.val).2]
      exact neg_le.mp (abs_le.mp (ht j x)).1
  have hw (i r : Fin 4) (j : Fin N) (x : Fin k) :
      unitLog (wedgeEmb i) (unitScale m (orient r (v j x))) ≤ Real.log k*((1+η/2)*N) := by
    by_cases hir : i = r
    · subst r
      rw [wedge_primary, (wedgeBase_eq m g w d N j.val x.val).1]
      exact wedge_height_log hN hk0 hwa hδ'.le hL j x
    · refine (hv i r j x hir).trans ?_
      have hh : 2*D+1 ≤ (1+η/2)*Real.log k := by linarith
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)]
  let E := Real.exp ((N:ℝ)*uLog₁ m g)
  let R := Real.exp ((N:ℝ)*(2*D+1))
  let A := Real.exp (uLog₁ m w)
  have hn (i r : Fin 4) (j : Fin N) (x : Fin k) :
      ‖wedgeEmb i (U r j x)‖ =
        Real.exp (unitLog (wedgeEmb i) (unitScale m (orient r (v j x)))) :=
    (Real.exp_log (norm_pos_iff.mpr (((unitScale m (orient r (v j x))).isUnit.map
      (wedgeEmb i)).ne_zero))).symm
  have hu₁ (i : Fin 4) (j : Fin N) (x : Fin k) :
      ‖wedgeEmb i (U i j x)‖ = E*A^j.val*Real.exp (x.val*uLog₁ m d) := by
    rw [hn, wedge_primary, (wedgeBase_eq m g w d N j.val x.val).1]
    unfold E A
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  have hu₂ (i r : Fin 4) (j : Fin N) (x : Fin k) (h : i ≠ r) :
      ‖wedgeEmb i (U r j x)‖ ≤ R := by
    unfold R
    rw [hn, Real.exp_le_exp]
    exact hv i r j x h
  let e : Fin 4 × Fin N ≃ Fin (4*N) := finProdFinEquiv
  let f (l : Fin (4*N)) (x : Fin k) := orient (e.symm l).1 (v (e.symm l).2 x)
  refine ⟨f, fun l x => wedgeBase_bound hN g w d (e.symm l).1 (e.symm l).2 x, ?_, ?_⟩
  · intro l x
    rw [Real.rpow_def_of_pos hk', cubicHeight_le]
    exact ⟨hw 0 _ _ x,hw 1 _ _ x,hw 2 _ _ x,hw 3 _ _ x⟩
  intro a ha x y h
  let b (i : Fin 4) (j : Fin N) := a (e (i,j))
  have hb (i r : Fin 4) (j : Fin N) : ‖wedgeEmb i (b r j)‖ ≤ C ∧
      1 ≤ C*‖wedgeEmb i (b r j)‖ := by
    have hb := ha (e (r,j))
    unfold IsPositionEdge at hb
    unfold b
    rw [hb]
    exact he i
  have hE' : 2*(2*k*C)*(4*(N:ℝ)*(2*(C*R))) < E := by
    rw [mul_sub, Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] at hE
    exact lt_of_eq_of_lt (by unfold R; ring) hE
  have hi := wedge_no_collision hk0 hδ.le hδ'.le hC' (Real.exp_pos _) hA hE' U hu₁ hu₂ b hb
  have ht (x : Fin (4*N) → Fin k) :
      (∑ l, a l * (unitScale m (f l (x l)) : O)) =
      ∑ i, ∑ j, b i j * U i j (x (e (i,j))) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [b, f, e.symm_apply_apply, U]
  have heq := hi (a₁ := fun i j => x (e (i,j))) (a₂ := fun i j => y (e (i,j)))
    ((ht x).symm.trans (h.trans (ht y)))
  funext l
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
  exact congrFun (congrFun heq i) j

theorem wedge_shift_injective {m k N : ℕ} {h : Fin (4*N) → Fin k → ℤ × ℤ}
    {d : Fin (4*N) → O}
    (hi : Function.Injective (fun x : Fin (4*N) → Fin k =>
      ∑ l, d l * (unitScale m (h l (x l)) : O))) :
    Function.Injective (fun x : Fin (4*N) → Fin k =>
      ∑ l, d l * ((unitScale m (h l (x l)) : O) - 1)) := by
  intro x y hxy
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_left_inj] at hxy
  exact hi hxy

section RealCounts

open NumberField CMGold IsCyclotomicExtension
open scoped ComplexConjugate

private lemma wedge_ext {R : Type*} [CommRing R] {f g : O →+* R}
    (h : f root16 = g root16) : f = g := by
  have he : f.toIntAlgHom = g.toIntAlgHom := periodBasis.algHom_ext
    (by rw [periodBasis_gen]; exact h)
  exact RingHom.ext fun x => DFunLike.congr_fun he x

lemma wedgeEmb_real {x : O} (hx : starO x = x) (i : Fin 4) :
    ((wedgeEmb i x).re : ℂ) = wedgeEmb i x := by
  have hcomm : starO.toRingHom.comp periodRotate = periodRotate.comp starO.toRingHom := by
    apply wedge_ext
    change starO (periodRotate root16) = periodRotate (starO root16)
    rw [periodRotate_root, map_pow, starO_root, map_pow, periodRotate_root,
      ← pow_mul, ← pow_mul, Nat.mul_comm 15 3]
  have hrot (y : O) (hy : starO y = y) : starO (periodRotate y) = periodRotate y := by
    change (starO.toRingHom.comp periodRotate) y = _
    rw [hcomm]
    change periodRotate (starO y) = _
    rw [hy]
  have h (y : O) (hy : starO y = y) : ((embedO y).re : ℂ) = embedO y := by
    have he : embedO (starO y) = conj (embedO y) :=
      starO_at_place (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom y
    rw [hy] at he
    have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  fin_cases i
  · exact h x hx
  · exact h _ (hrot x hx)
  · exact h _ (hrot _ (hrot x hx))

  · exact h _ (hrot _ (hrot _ (hrot x hx)))

lemma wedgeEmb_complete (σ : O →+* ℂ) (hi : Function.Injective σ) {x : O}
    (hx : starO x = x) : ∃ i, σ x = wedgeEmb i x := by
  have hr := primitive.map_of_injective embedO_injective
  have hs := primitive.map_of_injective hi
  obtain ⟨n,hn,hcop,he⟩ := hr.isPrimitiveRoot_iff.mp hs
  have main (i : Fin 4) (h : wedgeEmb i root16 = σ root16) : ∃ j, σ x = wedgeEmb j x :=
    ⟨i,DFunLike.congr_fun (wedge_ext h).symm x⟩
  have aux (i : Fin 4) (h : wedgeEmb i (starO root16) = σ root16) : ∃ j, σ x = wedgeEmb j x := by
    have hm : (wedgeEmb i).comp starO.toRingHom = σ := wedge_ext h
    refine ⟨i,?_⟩
    rw [←hm]
    change wedgeEmb i (starO x) = _
    rw [hx]
  have h1 : wedgeEmb 1 root16 = embedO root16 ^ 3 := by
    change embedO (periodRotate root16) = _
    rw [periodRotate_root,map_pow]
  have h2 : wedgeEmb 2 root16 = embedO root16 ^ 9 := by
    change embedO (periodRotate (periodRotate root16)) = _
    rw [periodRotate_root,map_pow,periodRotate_root,map_pow,map_pow,← pow_mul]
  have h3 : wedgeEmb 3 root16 = embedO root16 ^ 11 := by
    change embedO (periodRotate (periodRotate (periodRotate root16))) = _
    simp only [periodRotate_root, map_pow, ← pow_mul]
    rw [show (3:ℕ)*3*3 = 16 + 11 by rfl, pow_add, hr.pow_eq_one, one_mul]
  interval_cases n <;> try exact absurd hcop (by decide)
  · exact main 0 ((pow_one (embedO root16)).symm.trans he)
  · exact main 1 (h1.trans he)
  · apply aux 3
    rw [starO_root, map_pow, h3, ← pow_mul, ← he]
    rw [show (11:ℕ)*15 = 16*10+5 by decide, pow_add, pow_mul, hr.pow_eq_one, one_pow, one_mul]
  · apply aux 2
    rw [starO_root, map_pow, h2, ← pow_mul, ← he]
    rw [show (9:ℕ)*15 = 16*8+7 by decide, pow_add, pow_mul, hr.pow_eq_one, one_pow, one_mul]
  · exact main 2 (h2.trans he)
  · exact main 3 (h3.trans he)
  · apply aux 1
    rw [starO_root, map_pow, h1, ← pow_mul, ← he]
    rw [show (3:ℕ)*15 = 16*2+13 by decide, pow_add, pow_mul, hr.pow_eq_one, one_pow, one_mul]
  · apply aux 0
    rw [starO_root, map_pow]
    exact he

lemma wedge_shift_real {m : ℕ} {ι : Type*} [Fintype ι]
    (h : ι → ℤ × ℤ) {d : ι → O} (hd : ∀ l, IsPositionEdge (d l)) :
    starO (∑ l, d l * ((unitScale m (h l) : O) - 1)) =
      ∑ l, d l * ((unitScale m (h l) : O) - 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : d l = 1 := hd l
  rw [he,map_mul,map_sub,map_one,starO_unitScale]

def wedgeCell (x : O) (i : Fin 4) : ℤ := ⌊(wedgeEmb i x).re⌋

lemma wedgeCell_injective {x y : O} (hx : starO x = x) (hy : starO y = y)
    (h : wedgeCell x = wedgeCell y) : x = y := by
  have hi (i : Fin 4) : ‖wedgeEmb i (x-y)‖ < 1 := by
    have he : ⌊(wedgeEmb i x).re⌋ = ⌊(wedgeEmb i y).re⌋ := congrFun h i
    have h1 := Int.floor_le (wedgeEmb i x).re
    have h2 := Int.lt_floor_add_one (wedgeEmb i x).re
    rw [he] at h1 h2
    rw [map_sub, ← wedgeEmb_real hx, ← wedgeEmb_real hy, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one (wedgeEmb i y).re],
      by linarith [Int.floor_le (wedgeEmb i y).re]⟩
  have harch : ‖emb (x-y)‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro v
    let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    have hσ : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
    obtain ⟨i,hi'⟩ := wedgeEmb_complete σ hσ (x := x-y) (by rw [map_sub,hx,hy])
    change ‖σ (x-y)‖ < 1
    rw [hi']
    exact hi i
  by_contra hne
  have hn : 1 ≤ nrm (x-y) := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr (sub_ne_zero.mpr hne))
  have hd : 0 < deg K := by rw [deg_eq,cone_degree]; decide
  exact (not_le.mpr (pow_lt_one₀ (norm_nonneg _) harch hd.ne'))
    ((Nat.one_le_cast.mpr hn).trans (nrm_le_norm_emb _))

theorem wedge_real_card (S : Finset O) {R : ℝ} (hR : 1 ≤ R)
    (hs : ∀ x ∈ S, starO x = x)
    (hh : ∀ x ∈ S, ∀ i, ‖wedgeEmb i x‖ ≤ R) :
    (S.card:ℝ) ≤ (5*R)^4 := by
  let s := Finset.Icc (-⌈R⌉) ⌈R⌉
  have h : S.card ≤ s.card^4 := by
    rw [← Fintype.card_piFinset_const]
    refine Finset.card_le_card_of_injOn wedgeCell ?_ ?_
    · intro x hx
      apply Fintype.mem_piFinset.mpr
      intro i
      have hr := (Complex.abs_re_le_norm (wedgeEmb i x)).trans (hh x hx i)
      obtain ⟨h1,h2⟩ := abs_le.mp hr
      apply Finset.mem_Icc.mpr
      constructor
      · apply Int.le_floor.mpr
        rw [Int.cast_neg]
        exact (neg_le_neg (Int.le_ceil R)).trans h1
      · exact (Int.cast_le (R := ℝ)).mp
          ((Int.floor_le _).trans (h2.trans (Int.le_ceil R)))
    · intro x hx y hy heq
      exact wedgeCell_injective (hs x hx) (hs y hy) heq
  have hr : (s.card:ℝ) ≤ 5*R := by
    have h₁ : 1 ≤ ⌈R⌉ := by exact_mod_cast hR.trans (Int.le_ceil R)
    have hs' : (s.card:ℤ) = ⌈R⌉ + 1 - (-⌈R⌉) := Int.card_Icc_of_le _ _ (by omega)
    have hc : (s.card:ℝ) = (⌈R⌉:ℝ) + 1 - (-(⌈R⌉:ℝ)) := by exact_mod_cast hs'
    linarith [Int.ceil_lt_add_one R]
  exact (show (S.card:ℝ) ≤ (s.card:ℝ)^4 by exact_mod_cast h).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)

end RealCounts

open NumberField CMGold

def WedgeSupport (m k N : ℕ) (η : ℝ) (w : O) : Prop :=
  ∃ (d : Fin (4*N) → O) (h : Fin (4*N) → ℤ × ℤ),
    (∀ l, d l = 0 ∨ IsPositionEdge (d l)) ∧
    (∀ l, cubicHeight (unitScale m (h l)) ≤ (k:ℝ)^((1+η/2)*N:ℝ)) ∧
    w = ∑ l, d l * ((unitScale m (h l):O) - 1)

def WedgeDifference (m k N : ℕ) (η : ℝ) (x : O) : Prop :=
  ∃ w w', WedgeSupport m k N η w ∧ WedgeSupport m k N η w' ∧ x = w - w'

variable {m k N : ℕ} {η : ℝ} {x w : O}

lemma WedgeSupport.real (hw : WedgeSupport m k N η w) : starO w = w := by
  obtain ⟨d,h,hd,_,rfl⟩ := hw
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold IsPositionEdge at hd
  rcases hd l with he|he
  · rw [he,zero_mul,map_zero]
  · rw [he,map_mul,map_sub,map_one,starO_unitScale]

lemma WedgeDifference.real (hx : WedgeDifference m k N η x) : starO x = x := by
  obtain ⟨w,v,hw,hv,rfl⟩ := hx
  rw [map_sub,hw.real,hv.real]

lemma wedgeEmb_le_cubicHeight (u : Oˣ) (i : Fin 4) :
    ‖wedgeEmb i (u:O)‖ ≤ cubicHeight u := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

lemma unitScale_emb_le_cubicHeight (m : ℕ) (g : ℤ × ℤ) (v : InfinitePlace K) :
    ‖emb (unitScale m g : O) v‖ ≤ cubicHeight (unitScale m g) := by
  let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
  have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
  obtain ⟨i,he⟩ := wedgeEmb_complete σ hi (starO_unitScale m g)
  change ‖σ (unitScale m g : O)‖ ≤ _
  rw [he]
  exact wedgeEmb_le_cubicHeight _ _

private lemma wedge_support_estimate {C : ℝ} (hc : 1 ≤ C)
    (he : ∀ i : Fin 4, ‖wedgeEmb i 1‖ ≤ C ∧ 1 ≤ C*‖wedgeEmb i 1‖)
    (hk : 1 < k) (hη : 0 < η) (hw : WedgeSupport m k N η w) (i : Fin 4) :
    ‖wedgeEmb i w‖ ≤ 8*C*N*(k:ℝ)^((1+η/2)*N:ℝ) := by
  obtain ⟨d,h,hd,hh,rfl⟩ := hw
  let R := (k:ℝ)^((1+η/2)*N:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (Nat.one_le_cast.mpr hk.le) (by positivity)
  rw [map_sum]
  calc
    _ ≤ ∑ _ : Fin (4*N), C*(2*R) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      have h1 : ‖wedgeEmb i (d l)‖ ≤ C := by
        unfold IsPositionEdge at hd
        rcases hd l with h|h
        · rw [h,map_zero,norm_zero]; linarith
        · rw [h]; exact (he i).1
      rw [map_mul,norm_mul,map_sub,map_one]
      apply mul_le_mul h1 _ (norm_nonneg _) (by linarith)
      apply (norm_sub_le _ _).trans
      have h2 := (wedgeEmb_le_cubicHeight _ i).trans (hh l)
      rw [norm_one,two_mul]
      exact add_le_add h2 hR
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      unfold R
      ring

lemma wedge_difference_small (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ ((k:ℝ)^((1+η)*N:ℝ))/5 ∧ ∀ m : ℕ, ∀ x : O,
      WedgeDifference m k N η x → ∀ i, ‖wedgeEmb i x‖ < (k:ℝ)^((1+η)*N:ℝ)/5 := by
  obtain ⟨C,hc,he⟩ := wedge_edge_bounds
  have hk1 : (1:ℝ) < k := by exact_mod_cast hk
  have hk' := zero_lt_one.trans hk1
  have ha : 0 < Real.log k*(η/2) := mul_pos (Real.log_pos hk1) (by positivity)
  filter_upwards [eventually_ge_atTop 1, wedge_expansion ha (80*C)] with N hN hE
  let R := (k:ℝ)^((1+η/2)*N:ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hk1.le (by positivity)
  have hh : 16*C*N*R < (k:ℝ)^((1+η)*N:ℝ)/5 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<5),
      show (1+η)*(N:ℝ) = η/2*N + (1+η/2)*N by ring, Real.rpow_add hk',
      Real.rpow_def_of_pos hk']
    have hm := mul_lt_mul_of_pos_right hE (zero_lt_one.trans_le hR)
    rw [show N*(Real.log k * (η/2)) = Real.log k*(η/2*N) by ring] at hm
    exact lt_of_eq_of_lt (by ring : 16*C*N*R*5 = 80*C*N*R) hm
  constructor
  · have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    exact (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 16*C by linarith) hn) hR).trans hh.le
  intro m x hx i
  obtain ⟨w,v,hw,hv,rfl⟩ := hx
  rw [map_sub]
  apply (norm_sub_le _ _).trans_lt
  have hw' := wedge_support_estimate hc he hk hη hw i
  have hv' := wedge_support_estimate hc he hk hη hv i
  unfold R at hh
  linarith

theorem wedge_difference_card (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset O, (∀ x ∈ S, WedgeDifference m k N η x) →
      (S.card:ℝ) ≤ (k:ℝ)^(4*(1+η)*N:ℝ) := by
  filter_upwards [wedge_difference_small hk hη] with N h
  intro m S hS
  refine (wedge_real_card S h.1 (fun x hx => (hS x hx).real)
    (fun x hx i => (h.2 m x (hS x hx) i).le)).trans_eq ?_
  rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0),
    show (4:ℝ)*(1+η)*N = (1+η)*N*4 by ring,
    Real.rpow_mul (Nat.cast_nonneg k) ((1+η)*N) 4, Real.rpow_ofNat]

theorem wedge_difference_bounds (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ x : O, WedgeDifference m k N η x →
      (∀ v : InfinitePlace K, ‖emb x v‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm x:ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ) := by
  filter_upwards [wedge_difference_small hk hη] with N h
  intro m x hx
  have he (v : InfinitePlace K) : ‖emb x v‖ < (k:ℝ)^((1+η)*N:ℝ) := by
    let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
    obtain ⟨i,hi'⟩ := wedgeEmb_complete σ hi hx.real
    change ‖σ x‖ < _
    rw [hi']
    exact (h.2 m x hx i).trans (by linarith [h.1])
  refine ⟨he,(nrm_le_norm_emb x).trans_lt ?_⟩
  have hh : 0 < (k:ℝ)^((1+η)*N:ℝ) := lt_of_lt_of_le zero_lt_one (by linarith [h.1])
  rw [deg_eq, cone_degree, show (8:ℝ)*(1+η)*N = (1+η)*N*8 by ring,
    Real.rpow_mul (Nat.cast_nonneg k) ((1+η)*N) 8, Real.rpow_ofNat]
  exact pow_lt_pow_left₀ ((pi_norm_lt_iff hh).mpr he) (norm_nonneg _) (by decide)

end Sixteen
end
end

end

section
-- WedgeCart
/-!
A second copy of the real wedge is rotated by the nonreal sixteenth root.
All coordinates are independent, since conjugation separates the two real summands.
-/
open Seven (fiberFourier)

-- WedgeGrid
section
open NumberField CMGold Filter
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

variable {m k N : ℕ} {η C : ℝ}


lemma WedgeSupport.frozen {w : O} (hw : WedgeSupport m k N η w) :
    Ideal.Quotient.mk (frozenLevel m) w = 0 := by
  obtain ⟨d,h,hd,_,rfl⟩ := hw
  rw [map_sum]
  exact Finset.sum_eq_zero fun l _ => by
    rw [map_mul,map_sub, ((coneE_mem _ _).mp (unitScale_frozen m (h l))).2, map_one,
      sub_self,mul_zero]

def CartSupport (m k N : ℕ) (η : ℝ) (x : O) : Prop :=
  ∃ a b, WedgeSupport m k N η a ∧ WedgeSupport m k N η b ∧ x = a + root16*b

def CartDifference (m k N : ℕ) (η : ℝ) (x : O) : Prop :=
  ∃ w w', CartSupport m k N η w ∧ CartSupport m k N η w' ∧ x = w - w'

lemma CartSupport.lattice {w : O} (hw : CartSupport m k N η w)
    {R : Type*} [CommRing R] [Subsingleton R] (φ : O →+* R) (z : O) (g : ℤ × ℤ) :
    z * (unitScale m g : O) * w ∈ coneLattice (frozenLevel m) z φ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hw
  rw [coneLattice_mem]
  refine ⟨?_, Subsingleton.elim ..⟩
  rw [map_mul,map_add,map_mul _ root16,ha.frozen,hb.frozen,mul_zero,add_zero,mul_zero]

lemma CartDifference.parts {x : O} (h : CartDifference m k N η x) :
    ∃ a b, WedgeDifference m k N η a ∧ WedgeDifference m k N η b ∧ x = a + root16*b := by
  obtain ⟨_,_,⟨a,b,ha,hb,rfl⟩,⟨c,d,hc,hd,rfl⟩,rfl⟩ := h
  exact ⟨a-c,b-d,⟨a,c,ha,hc,rfl⟩,⟨b,d,hb,hd,rfl⟩,by ring⟩

theorem cart_difference_card (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ S : Finset O, (∀ x ∈ S, CartDifference m k N η x) →
      (S.card:ℝ) ≤ (k:ℝ)^(8*(1+η)*N:ℝ) := by
  filter_upwards [wedge_difference_card hk hη] with N h
  intro m S hS
  choose a b ha hb he using (fun x : S => (hS x x.property).parts)
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  have hA := h m A (by
    intro u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact ha x)
  have hB := h m B (by
    intro u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact hb x)
  have hs : S ⊆ (A ×ˢ B).image (fun p => p.1 + root16 * p.2) := by
    intro u hu
    let x : S := ⟨u,hu⟩
    exact Finset.mem_image.mpr ⟨(a x, b x),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
       Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩,(he x).symm⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_product] at hc
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [show (8:ℝ)*(1+η)*N=4*(1+η)*N+4*(1+η)*N by ring,Real.rpow_add hk']
  refine le_trans ?_ (mul_le_mul hA hB (by positivity) (by positivity))
  exact_mod_cast hc

theorem cart_difference_bounds (hk : 1 < k) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ x : O, CartDifference m k N η x →
      (∀ v : InfinitePlace K, ‖emb x v‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm x:ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ) := by
  filter_upwards [wedge_difference_small hk hη] with N h
  intro m x hx
  have he (v : InfinitePlace K) : ‖emb x v‖ < (k:ℝ)^((1+η)*N:ℝ) := by
    let σ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    have hi : Function.Injective σ := v.embedding.injective.comp RingOfIntegers.coe_injective
    obtain ⟨a,b,ha,hb,rfl⟩ := hx.parts
    obtain ⟨i,hi'⟩ := wedgeEmb_complete σ hi ha.real
    obtain ⟨j,hj'⟩ := wedgeEmb_complete σ hi hb.real
    change ‖σ (a + root16*b)‖ < _
    rw [map_add,map_mul,hi',hj']
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul,(primitive.map_of_injective hi).norm'_eq_one (by decide),one_mul]
    linarith only [h.1,h.2 m a ha i,h.2 m b hb j]
  refine ⟨he,(nrm_le_norm_emb x).trans_lt ?_⟩
  have hh : 0 < (k:ℝ)^((1+η)*N:ℝ) := lt_of_lt_of_le zero_lt_one (by linarith [h.1])
  rw [deg_eq, cone_degree, show (8:ℝ)*(1+η)*N = (1+η)*N*8 by ring,
    Real.rpow_mul (Nat.cast_nonneg k) ((1+η)*N) 8, Real.rpow_ofNat]
  exact pow_lt_pow_left₀ ((pi_norm_lt_iff hh).mpr he) (norm_nonneg _) (by decide)


lemma root16_nonreal : starO root16 ≠ root16 := by
  rw [starO_root]
  intro h
  have he : root16 ^ 15 = root16 ^ 1 := h.trans (pow_one _).symm
  exact absurd (primitive.pow_inj (by decide) (by decide) he) (by decide)

theorem separated_parts {a b c d : O} (ha : starO a = a) (hb : starO b = b)
    (hc : starO c = c) (hd : starO d = d)
    (h : a + root16*b = c + root16*d) : a = c ∧ b = d := by
  have h' := congrArg starO h
  rw [map_add,map_add,map_mul,map_mul,ha,hb,hc,hd] at h'
  have hv : (starO root16 - root16) * (b - d) = 0 := by linear_combination h' - h
  have hbd := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr root16_nonreal))
  rw [hbd] at h
  exact ⟨add_right_cancel h,hbd⟩

abbrev WedgeCoords (N k : ℕ) := Fin (4*N) → Fin k → ℤ × ℤ
abbrev CartSlots (N : ℕ) := Bool × Fin (4*N)

lemma card_cartSlots (N : ℕ) : Fintype.card (CartSlots N) = 8 * N := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,← mul_assoc,show (2:ℕ)*4=8 by rfl]

def wedgeUnits (m : ℕ) (h : WedgeCoords N k) (l : Fin (4*N)) (x : Fin k) :=
  (unitScale m (h l x) : O)

def wedgePoints (m : ℕ) (h : WedgeCoords N k) (l : CartSlots N) (_i _j : Fin 4)
    (x : Fin k) : O :=
  (if l.1 then root16 else 1) * (wedgeUnits m h l.2 x - 1)

def realWord (m : ℕ) (h : WedgeCoords N k) (x : Fin (4*N) → Fin k) : O :=
  ∑ l, (1 : O) * (wedgeUnits m h l (x l) - 1)

lemma cart_sum (m : ℕ) (h : WedgeCoords N k) (d : WedgeMode (CartSlots N))
    (x : CartSlots N → Fin k) :
    ∑ l, wedgePoints m h l (d l).1 (d l).2 (x l) =
      realWord m h (fun l => x (false,l)) + root16 * realWord m h (fun l => x (true,l)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [realWord,wedgePoints,Bool.false_eq_true,ite_false,ite_true,Finset.mul_sum,one_mul]

lemma realWord_real (m : ℕ) (h : WedgeCoords N k) (x : Fin (4*N) → Fin k) :
    starO (realWord m h x) = realWord m h x :=
  wedge_shift_real (fun l => h l (x l)) (d := fun _ => 1) (fun _ => rfl)

lemma wedge_points_injective {h : WedgeCoords N k}
    (hi : ∀ d : Fin (4*N) → O, (∀ l, IsPositionEdge (d l)) →
      Function.Injective (fun x : Fin (4*N) → Fin k =>
        ∑ l, d l * (unitScale m (h l (x l)) : O))) :
    WedgeInj (wedgePoints m h) := by
  have hr : Function.Injective (realWord m h) :=
    wedge_shift_injective (hi (fun _ => 1) (fun _ => rfl))
  intro d _ x y he
  change (∑ l, wedgePoints m h l (d l).1 (d l).2 (x l)) =
    (∑ l, wedgePoints m h l (d l).1 (d l).2 (y l)) at he
  rw [cart_sum,cart_sum] at he
  obtain ⟨h₁,h₂⟩ := separated_parts (realWord_real _ _ _) (realWord_real _ _ _)
    (realWord_real _ _ _) (realWord_real _ _ _) he
  funext ⟨b,l⟩
  cases b
  · exact congrFun (hr h₁) l
  · exact congrFun (hr h₂) l

variable [NeZero k]

lemma wedge_points_support {h : WedgeCoords N k}
    (hh : ∀ l x, cubicHeight (unitScale m (h l x)) ≤ (k:ℝ)^((1+η/2)*N:ℝ))
    (d : WedgeMode (CartSlots N)) (w : O) (hw : w ∈ wedgeWords (wedgePoints m h) d) :
    CartSupport m k N η w := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
  have hs (a : Fin (4*N) → Fin k) : WedgeSupport m k N η (realWord m h a) :=
    ⟨fun _ => 1,fun l => h l (a l),fun _ => Or.inr rfl,fun _ => hh _ _,rfl⟩
  exact ⟨_,_,hs _,hs _,cart_sum m h (wedgeEdge d) x⟩

structure WedgeGrid (m k N : ℕ) [NeZero k] (η C : ℝ) where
  h : WedgeCoords N k
  V : Finset O
  U : Finset O
  coord : ∀ l x, |((h l x).1:ℝ)| ≤ C*N ∧ |((h l x).2:ℝ)| ≤ C*N
  height : ∀ l x, cubicHeight (unitScale m (h l x)) ≤ (k:ℝ)^((1+η/2)*N:ℝ)
  inj : WedgeInj (wedgePoints m h)
  rows : V.card = k^(8*N)
  cols : (U.card:ℝ) ≤ (k:ℝ)^(8*(1+η)*N:ℝ)
  support : ∀ v ∈ V, CartSupport m k N η v
  diff : ∀ v ∈ U, CartDifference m k N η v
  domain : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeWords (wedgePoints m h) d, v - w ∈ U
  radius : ∀ v, CartDifference m k N η v →
    (∀ σ : InfinitePlace K, ‖emb v σ‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm v:ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ)
theorem wedge_grid (hm : 0 < m) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ [_i : NeZero k], ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, Nonempty (WedgeGrid m k N η C) := by
  filter_upwards [wedge_geometry hm hη, eventually_gt_atTop 1] with k hg hk inst
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hg, cart_difference_card hk hη, cart_difference_bounds hk hη]
    with N hh hcard hb
  obtain ⟨h,hco,hht,hi⟩ := hh
  have hinj := wedge_points_injective hi
  let W := wedgeWords (wedgePoints m h)
  let d₀ : WedgeMode (CartSlots N) := fun _ => (0,1)
  let V := W d₀
  let U := V.biUnion fun v => Finset.univ.biUnion fun d => (W d).image (v - ·)
  have hs : ∀ v ∈ V, CartSupport m k N η v := wedge_points_support hht d₀
  have hd : ∀ u ∈ U, CartDifference m k N η u := by
    intro u hu
    obtain ⟨v,hv,hz⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨d,_,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨v,w,hs _ hv,wedge_points_support hht d _ hw,rfl⟩
  refine ⟨⟨h,V,U,hco,hht,hinj,?_,hcard m _ hd,hs,hd,?_,hb m⟩⟩
  · change (wedgeWords _ d₀).card = _
    rw [wedge_card hinj]
    simp [d₀, wedgeHits, ← mul_assoc]
  · intro v hv d w hw
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩⟩

namespace WedgeGrid
variable (G : WedgeGrid m k N η C)

theorem pair_radius (u : O) (hu : u ∈ G.V) (v : O) (hv : v ∈ G.V) :
    (∀ σ : InfinitePlace K, ‖emb (u-v) σ‖ < (k:ℝ)^((1+η)*N:ℝ)) ∧
      (nrm (u-v):ℝ) < (k:ℝ)^(8*(1+η)*N:ℝ) :=
  G.radius _ ⟨u,v,G.support _ hu,G.support _ hv,rfl⟩

theorem lattice {R : Type*} [CommRing R] [Subsingleton R] (φ : O →+* R) (z : O) (g : ℤ × ℤ)
    (v : O) (hv : v ∈ G.V) :
    z * (unitScale m g : O) * v ∈ coneLattice (frozenLevel m) z φ :=
  (G.support _ hv).lattice φ z g

theorem col_lattice {R : Type*} [CommRing R] [Subsingleton R] (φ : O →+* R) (z : O) (g : ℤ × ℤ)
    (v : O) (hv : v ∈ G.U) :
    z * (unitScale m g : O) * v ∈ coneLattice (frozenLevel m) z φ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := G.diff _ hv
  rw [mul_sub]
  exact AddSubgroup.sub_mem _ (ha.lattice φ z g) (hb.lattice φ z g)

end WedgeGrid
end
end Sixteen
end

end

section
-- Directions
namespace Sixteen

lemma square_root_unit : IsUnit root16 := primitive.isUnit (by decide)

lemma square_direction_ne {i j : Fin 4} (hij : i ≠ j) :
    ConeSelection.direction i j ≠ 0 := by
  have hn : root16 ≠ 0 := square_root_unit.ne_zero
  have hp : root16 ≠ 1 := by
    intro h
    apply root16_nonreal
    rw [h,map_one]
  have hm : 1+root16 ≠ 0 := by
    intro h
    have he := eq_neg_of_add_eq_zero_right h
    apply root16_nonreal
    rw [he,map_neg,map_one]
  rw [ConeSelection.direction,sub_ne_zero]
  fin_cases i <;> fin_cases j <;> simp [positions,hn,hp,hm,Ne.symm hn,Ne.symm hp,Ne.symm hm] at hij ⊢

private lemma side_inj {R : Type*} [CommRing R] [Nontrivial R] {x : R}
    (hn : x ≠ 0) (h : x^2 ≠ 1) : Function.Injective (positions x) := by
  have hp : x ≠ 1 := by rintro rfl; simp at h
  have hm : 1+x ≠ 0 := by
    intro he
    apply h
    rw [eq_neg_of_add_eq_zero_right he,neg_sq,one_pow]
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [positions,hn,hp,hm,Ne.symm hn,Ne.symm hp,Ne.symm hm] at e ⊢

lemma difference_mem {P : Ideal O} (hp : Prime P) {b e : Fin 4} (he : b ≠ e)
    {m : ℕ} {i j : ℤ × ℤ}
    (h : (positions root16 e - positions root16 b) *
      ((unitScale m i : O) - (unitScale m j : O)) ∈ P) :
    (unitScale m i : O) - (unitScale m j : O) ∈ P := by
  rcases (Ideal.isPrime_of_prime hp).mem_or_mem h with h|h
  case inr => exact h
  let _ := Ideal.isPrime_of_prime hp
  let f := Ideal.Quotient.mk P
  have h' (k : Fin 4) : f (positions root16 k) = positions (f root16) k := by
    fin_cases k <;> simp [positions]
  have heq : f (positions root16 e) = f (positions root16 b) := Ideal.Quotient.eq.mpr h
  rw [h',h'] at heq
  have hx : f root16 ^ 2 = 1 := by
    by_contra hn
    exact he ((side_inj (square_root_unit.map f).ne_zero hn) heq.symm)
  have hp' : f realPeriod = 0 := by
    rw [realPeriod,map_add,map_pow,show 15=8+(2*3+1) by decide,pow_add,
      ← map_pow,eq_neg_of_add_eq_zero_left root_equation,map_neg,map_one,
      pow_succ,pow_mul,hx,one_pow,one_mul,neg_one_mul,add_neg_cancel]
  let g := Units.map f.toMonoidHom
  have h₁ : g realUnit₁ = 1 := by
    change Units.map f.toMonoidHom realUnit₁ = _
    apply Units.ext
    change f (realUnit₁:O) = 1
    simp [realUnit₁_val,periodA,periodB,hp']
  have h₂ : g realUnit₂ = 1 := by
    apply Units.ext
    change f (realUnit₂:O) = 1
    simp [realUnit₂_val,periodB,periodC,hp']
  have hh (k) : g (unitScale m k) = 1 := by
    simp only [unitScale,unitPair,map_pow,map_mul,map_zpow,h₁,h₂,one_zpow,mul_one,one_pow]
  exact Ideal.Quotient.eq.mp (congrArg (fun v : (O ⧸ P)ˣ => v.val) ((hh i).trans (hh j).symm))

lemma ConeSelection.frozen_shift {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) (i j : Fin 4) (w : ℤ × ℤ) :
    displacement z (positions root16) i j (unitScale m w : O) ∈ q.lattice := by
  have : Subsingleton (HalfRing q.D) := by
    rw [q.dempty]
    exact ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩
  exact coneLattice_position_displacement (splitTuple q.φ) z (unitScale_frozen _ _) i j
end Sixteen

end

section
-- WedgeFactors
/-!
In a Cartesian wedge the two directions occupy disjoint sets of slots.
For the Fourier decomposition it suffices to control a single average per
slot. We use the mean of the two complex absolute values.
-/
open Seven
open scoped BigOperators ComplexConjugate Classical
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

def squareCost (A : SixArray) : ℝ := (‖A 0 1‖ + ‖A 0 2‖) / 2

lemma squareCost_nonneg (A : SixArray) : 0 ≤ squareCost A := by
  unfold squareCost
  positivity

lemma squareCost_le_five (A : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i j, i ≠ j → ‖A i j‖ ≤ c) : squareCost A ≤ 5*c := by
  unfold squareCost
  linarith [ha 0 1 (by decide),ha 0 2 (by decide)]

lemma squareCost_avg {ι : Type*} (s : Finset ι) (A : ι → SixArray) :
    squareCost (fun i j => 𝔼 u ∈ s, A u i j) ≤ 𝔼 u ∈ s, squareCost (A u) := by
  unfold squareCost
  rw [← Finset.expect_div,Finset.expect_add_distrib]
  exact div_le_div_of_nonneg_right
    (add_le_add (RCLike.norm_expect_le (K := ℂ)) (RCLike.norm_expect_le (K := ℂ))) (by norm_num)

lemma squareCost_sub_le (A B : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, i ≠ j → ‖A i j - B i j‖ ≤ c) :
    squareCost A - squareCost B ≤ 5 * c := by
  unfold squareCost
  linarith [(norm_sub_norm_le (A 0 1) (B 0 1)).trans (h 0 1 (by decide)),
    (norm_sub_norm_le (A 0 2) (B 0 2)).trans (h 0 2 (by decide))]

lemma squareCost_lipschitz (A B : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, i ≠ j → ‖A i j - B i j‖ ≤ c) :
    |squareCost A - squareCost B| ≤ 5 * c := by
  rw [abs_sub_le_iff]
  exact ⟨squareCost_sub_le A B hc h, squareCost_sub_le B A hc fun i j hij => by
    rw [norm_sub_rev]
    exact h i j hij⟩

lemma squareCost_ones : squareCost (fun _ _ => 1) = 1 := by
  norm_num [squareCost]

section
variable {L R Γ : Type*} [Fintype L] [AddCommGroup R] [AddCommGroup Γ]
  {k : ℕ} [NeZero k]

theorem cart_witness [Nonempty L] [Fintype Γ] (π : R →+ Γ) (ξ : AddChar Γ ℂ)
    {x : L → Fin 4 → Fin 4 → Fin k → R} (hx : WedgeInj x)
    (A : L → ℝ)
    (hA : ∀ l i j, i ≠ j → A l = ‖𝔼 a, ξ (π (x l i j a))‖)
    (hgram : ∀ l, A l ≤ 1)
    {γ t : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (ht : t ≤ 𝔼 l, A l) :
    ∃ d : WedgeMode L, (t - 5 * γ) * Fintype.card L ≤ ((wedgeHits d).card : ℝ) ∧
      γ ^ Fintype.card L ≤ ‖wedgeSymbol π (wedgeWords x d) ξ‖ := by
  have he (l : L) : ∃ p : Fin 4 × Fin 4,
      if p.1 ≠ p.2 then γ ≤ A l else A l ≤ 5 * γ := by
    by_cases h : γ ≤ A l
    · exact ⟨(0,1), by simpa using h⟩
    · exact ⟨(0,0), by simp; linarith⟩
  choose d hd using he
  refine ⟨d, ?_, ?_⟩
  · have hu (l : L) : A l ≤ 5*γ + if (d l).1 ≠ (d l).2 then 1 else 0 := by
      split
      · linarith [hgram l]
      · rename_i h
        simpa only [ite_eq_right h, add_zero] using hd l
    have h := ht
    rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)] at h
    have hj := h.trans (Finset.sum_le_sum (fun l _ => hu l))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ] at hj
    unfold wedgeHits
    linarith
  · rw [wedge_symbol_prod π ξ hx d, norm_prod]
    have hg : γ ^ Fintype.card L = ∏ _l : L, γ := by simp
    rw [hg]
    refine Finset.prod_le_prod₀ (fun _ _ => hγ) fun l _ => ?_
    by_cases h : (d l).1 ≠ (d l).2
    · have h₁ := hd l
      rw [ite_eq_left h, hA l _ _ h] at h₁
      simpa only [wedgeSlots, wedgeEdge, ite_eq_left h] using h₁
    · simpa only [wedgeSlots, ite_eq_right h, Finset.expect_singleton, AddChar.norm_apply]
        using hγ'

variable [Fintype Γ]

theorem cart_factor [Nonempty L] (π : R →+ Γ)
    {x : L → Fin 4 → Fin 4 → Fin k → R} (hx : WedgeInj x)
    (A : AddChar Γ ℂ → L → ℝ)
    (hA : ∀ ξ l i j, i ≠ j → A ξ l = ‖𝔼 a, ξ (π (x l i j a))‖)
    (hgram : ∀ ξ l, A ξ l ≤ 1)
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 →
      t ≤ 𝔼 l, A ξ l) :
    ∃ g : WedgeMode L → Γ → ℂ,
      (∀ y, f y = ∑ d, 𝔼 w ∈ wedgeKeep x (t-5*γ) d, g d (y - π w)) ∧
      (∑ d, ∑ y, ‖g d y‖ ^ 2) ≤ (∑ y, ‖f y‖ ^ 2) / (γ ^ Fintype.card L) ^ 2 := by
  refine wedge_decompose π _ f (pow_pos hγ _) ?_
  intro ξ he
  obtain ⟨d,hd,hb⟩ := cart_witness π ξ hx (A ξ) (hA ξ) (hgram ξ) hγ.le hγ' (hf ξ he)
  exact ⟨d, by simpa only [wedgeKeep, ite_eq_left hd] using hb⟩

variable {V U : Finset R}

theorem cart_patch [Nonempty L] (π : R →+ Γ)
    {x : L → Fin 4 → Fin 4 → Fin k → R} (hx : WedgeInj x)
    (A : AddChar Γ ℂ → L → ℝ)
    (hA : ∀ ξ l i j, i ≠ j → A ξ l = ‖𝔼 a, ξ (π (x l i j a))‖)
    (hgram : ∀ ξ l, A ξ l ≤ 1)
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hU : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeWords x d, v - w ∈ U)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 →
      t ≤ 𝔼 l, A ξ l) :
    ∃ H : Γ → WedgeMode L × U → ℂ,
      (∀ y, ∀ v : V, f (y + π v.val) =
        ∑ p, (wedgeBasis V U (wedgeKeep x (t-5*γ)) v p : ℂ) * H y p) ∧
      (∑ y, ∑ p, ‖H y p‖ ^ 2) ≤
        (36/γ^2)^Fintype.card L * U.card * (∑ y, ‖f y‖ ^ 2) := by
  obtain ⟨g,hg,he⟩ := cart_factor π hx A hA hgram hγ hγ' f hf
  have hu : ∀ v ∈ V, ∀ d, ∀ w ∈ wedgeKeep x (t-5*γ) d, v - w ∈ U := by
    intro v hv d w hw
    apply hU v hv d w
    unfold wedgeKeep at hw
    split at hw
    · exact hw
    · simp at hw
  refine ⟨wedgeInput U π g, fun y v => ?_, ?_⟩
  · rw [wedgeBasis_apply π _ hu, hg]
  · rw [wedgeInput_energy, wedge_mode_card, Nat.cast_pow, Nat.cast_ofNat]
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card L) 2]
    apply le_trans _ (le_of_eq (show ((36:ℝ) ^ Fintype.card L) * U.card * ((∑ y, ‖f y‖ ^ 2) / (γ ^ (2 * Fintype.card L))) = _ by ring))
    gcongr; norm_num


end
end
end Sixteen

end

section
-- SquareLoss
open Seven
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
variable {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]

def squareLoss (π : R →+ Γ) (z : R) (a : Fin 4 → R) (U : Finset R)
    (F : Fin 4 → Γ → ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  squareCost (edgeSymbol π z a U ξ) * spectralPower F ξ

def lowSquareLoss (π : R →+ Γ) (z : R) (a : Fin 4 → R) (U : Finset R)
    (F : Fin 4 → Γ → ℝ) (D : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  if squareCost (edgeSymbol π z a U ξ) ≤ D then squareLoss π z a U F ξ else 0

def highSquareLoss (π : R →+ Γ) (z : R) (a : Fin 4 → R) (U : Finset R)
    (F : Fin 4 → Γ → ℝ) (D : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  if D < squareCost (edgeSymbol π z a U ξ) then squareLoss π z a U F ξ else 0

lemma squareLoss_split (π : R →+ Γ) (z : R) (a : Fin 4 → R) (U : Finset R)
    (F : Fin 4 → Γ → ℝ) (D : ℝ) :
    (𝔼 ξ, squareLoss π z a U F ξ) =
      (𝔼 ξ, highSquareLoss π z a U F D ξ) + (𝔼 ξ, lowSquareLoss π z a U F D ξ) := by
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun ξ _ => ?_
  rcases lt_or_ge D (squareCost (edgeSymbol π z a U ξ)) with h|h
  · simp [highSquareLoss, lowSquareLoss, h, h.not_ge]
  · simp [highSquareLoss, lowSquareLoss, h, h.not_gt]

end
end Sixteen

end
