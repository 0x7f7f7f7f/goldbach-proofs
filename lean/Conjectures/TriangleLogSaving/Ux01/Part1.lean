import Mathlib
import Conjectures.TriangleLogSaving.Zd04
import Conjectures.TriangleLogSaving.Ze02
import Conjectures.TriangleLogSaving.Uz03

noncomputable section

namespace Ux01Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog Uz03Proof
open scoped Classical Real

def okProp (r : ℕ) (a : ℕ → ℝ) (B : Finset ℕ) : Prop :=
  (∀ n ∈ B, 1 ≤ n) ∧
  ∃ f₀, pos f₀ ∧ ∃ l : ℝ, 0 < l ∧
    ∀ u : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → n ∉ B → |u n| ≤ 1) →
      ∃ f, pos f ∧ (∀ x, f₀ x / 2 ≤ f x ∧ f x ≤ 3 * f₀ x / 2) ∧
        (∀ j : ℕ, j ≤ r → mom j f = mom j f₀) ∧
        ∀ n : ℕ, 1 ≤ n → n ∉ B → f (node n) - f₀ (node n) = l * a n * u n

def divDiff (m : ℕ) (g : ℝ → ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ j : Fin (m + 1), g (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k)

lemma divDiff_zero (g : ℝ → ℝ) (x : Fin 1 → ℝ) :
    divDiff 0 g x = g (x 0) := by
  simp [divDiff]

lemma prod_erase_succ_eq {m : ℕ} (x : Fin (m + 2) → ℝ) (j : Fin (m + 1)) :
    ∏ k ∈ Finset.univ.erase j.succ, (x j.succ - x k) =
      (x j.succ - x 0) * ∏ k ∈ Finset.univ.erase j, (x j.succ - x k.succ) := by
  have h0 : (0 : Fin (m + 2)) ∈ Finset.univ.erase j.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h0]
  congr 1
  symm
  refine Finset.prod_bij (fun k _ => k.succ) ?_ ?_ ?_ ?_
  · intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
      Finset.mem_erase.mpr ⟨fun h => hkj (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩
  · intro a _ b _ hab
    exact Fin.succ_injective _ hab
  · intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    refine ⟨k.pred hk0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.succ_pred k hk0⟩
    intro h
    apply hkj
    rw [← Fin.succ_pred k hk0, h]
  · intro _ _
    rfl

lemma prod_erase_castSucc_eq {m : ℕ} (x : Fin (m + 2) → ℝ) (j : Fin (m + 1)) :
    ∏ k ∈ Finset.univ.erase j.castSucc, (x j.castSucc - x k) =
      (x j.castSucc - x (Fin.last (m + 1))) *
        ∏ k ∈ Finset.univ.erase j, (x j.castSucc - x k.castSucc) := by
  have hL : Fin.last (m + 1) ∈ Finset.univ.erase j.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last j).ne', Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hL]
  congr 1
  symm
  refine Finset.prod_bij (fun k _ => k.castSucc) ?_ ?_ ?_ ?_
  · intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
      Finset.mem_erase.mpr ⟨fun h => hkj (Fin.castSucc_injective _ h), Finset.mem_univ _⟩⟩
  · intro a _ b _ hab
    exact Fin.castSucc_injective _ hab
  · intro k hk
    have hkL : k ≠ Fin.last (m + 1) := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    refine ⟨k.castPred hkL, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.castSucc_castPred k hkL⟩
    intro h
    apply hkj
    rw [← Fin.castSucc_castPred k hkL, h]
  · intro _ _
    rfl

lemma divDiff_recurrence (m : ℕ) (g : ℝ → ℝ) (x : Fin (m + 2) → ℝ)
    (hx : Function.Injective x) :
    (x (Fin.last (m + 1)) - x 0) * divDiff (m + 1) g x =
      divDiff m g (fun i => x i.succ) - divDiff m g (fun i => x i.castSucc) := by
  have h1 : (∑ j : Fin (m + 2),
      (x j - x 0) * (g (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k))) =
      divDiff m g (fun i => x i.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [sub_self, zero_mul, zero_add, divDiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [prod_erase_succ_eq]
    have hne : x j.succ - x 0 ≠ 0 :=
      sub_ne_zero.mpr (fun h => Fin.succ_ne_zero j (hx h))
    field_simp [hne]
  have h2 : (∑ j : Fin (m + 2),
      (x j - x (Fin.last (m + 1))) * (g (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k))) =
      divDiff m g (fun i => x i.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    simp only [sub_self, zero_mul, add_zero, divDiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [prod_erase_castSucc_eq]
    have hne : x j.castSucc - x (Fin.last (m + 1)) ≠ 0 :=
      sub_ne_zero.mpr (fun h => (Fin.castSucc_lt_last j).ne (hx h))
    field_simp [hne]
  rw [← h1, ← h2, ← Finset.sum_sub_distrib, divDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma lagrange_sum_zero (m : ℕ) (x : Fin (m + 2) → ℝ) (hx : Function.Injective x) :
    divDiff (m + 1) (fun _ => (1 : ℝ)) x = 0 := by
  induction m with
  | zero =>
    have h := divDiff_recurrence 0 (fun _ => (1 : ℝ)) x hx
    simp only [divDiff_zero, sub_self] at h
    have hne : x (Fin.last 1) - x 0 ≠ 0 :=
      sub_ne_zero.mpr (fun h0 => by have := hx h0; simp [Fin.last] at this)
    exact (mul_eq_zero.mp h).resolve_left hne
  | succ m ih =>
    have h := divDiff_recurrence (m + 1) (fun _ => (1 : ℝ)) x hx
    have hs : Function.Injective (fun i : Fin (m + 2) => x i.succ) :=
      hx.comp (Fin.succ_injective _)
    have hc : Function.Injective (fun i : Fin (m + 2) => x i.castSucc) :=
      hx.comp (Fin.castSucc_injective _)
    rw [ih _ hs, ih _ hc, sub_self] at h
    have hne : x (Fin.last (m + 2)) - x 0 ≠ 0 :=
      sub_ne_zero.mpr (fun h0 => by have := hx h0; exact (Fin.last_pos (n := m + 1)).ne' this)
    exact (mul_eq_zero.mp h).resolve_left hne

lemma divDiff_integral (m : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (x : Fin (m + 2) → ℝ) (hx : Function.Injective x) :
    divDiff (m + 1) g x =
      ∫ t in (0 : ℝ)..1,
        divDiff m (fun u => deriv g (x 0 + t * (u - x 0))) (fun i => x i.succ) := by
  have hint : ∀ j : Fin (m + 1),
      IntervalIntegrable (fun t : ℝ =>
        deriv g (x 0 + t * (x j.succ - x 0)) /
          ∏ k ∈ Finset.univ.erase j, (x j.succ - x k.succ)) volume 0 1 := by
    intro j
    have hc : Continuous (fun t : ℝ =>
        deriv g (x 0 + t * (x j.succ - x 0)) /
          ∏ k ∈ Finset.univ.erase j, (x j.succ - x k.succ)) := by
      have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
      fun_prop
    exact hc.intervalIntegrable 0 1
  simp only [divDiff]
  rw [intervalIntegral.integral_finsetSum fun j _ => hint j]
  have heval : ∀ j : Fin (m + 1),
      (∫ t in (0 : ℝ)..1,
        deriv g (x 0 + t * (x j.succ - x 0)) /
          ∏ k ∈ Finset.univ.erase j, (x j.succ - x k.succ)) =
      (g (x j.succ) - g (x 0)) /
        ∏ k ∈ Finset.univ.erase j.succ, (x j.succ - x k) := by
    intro j
    rw [intervalIntegral.integral_div]
    have hne : x j.succ - x 0 ≠ 0 :=
      sub_ne_zero.mpr (fun h => Fin.succ_ne_zero j (hx h))
    have hftc : (∫ t in (0 : ℝ)..1, deriv g (x 0 + t * (x j.succ - x 0))) =
        (g (x j.succ) - g (x 0)) / (x j.succ - x 0) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => g (x 0 + s * (x j.succ - x 0)) / (x j.succ - x 0))
            (deriv g (x 0 + t * (x j.succ - x 0))) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => x 0 + s * (x j.succ - x 0)) (x j.succ - x 0) t := by
          simpa using ((hasDerivAt_id t).mul_const (x j.succ - x 0)).const_add (x 0)
        have hgd : HasDerivAt g (deriv g (x 0 + t * (x j.succ - x 0)))
            (x 0 + t * (x j.succ - x 0)) :=
          (hg.differentiable one_ne_zero _).hasDerivAt
        have hcomp := (hgd.comp t hlin).div_const (x j.succ - x 0)
        simpa only [Function.comp_def, mul_div_cancel_right₀ _ hne] using hcomp
      have hci : IntervalIntegrable (fun t : ℝ => deriv g (x 0 + t * (x j.succ - x 0))) volume 0 1 := by
        have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
        exact (hd.comp (by fun_prop)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
      simp [sub_div]
    rw [hftc, prod_erase_succ_eq, div_div]
  simp_rw [heval]
  have hlag := lagrange_sum_zero m x hx
  simp only [divDiff] at hlag
  rw [Fin.sum_univ_succ] at hlag ⊢
  have hsum : (∑ j : Fin (m + 1),
      (g (x j.succ) - g (x 0)) / ∏ k ∈ Finset.univ.erase j.succ, (x j.succ - x k)) =
      (∑ j : Fin (m + 1), g (x j.succ) / ∏ k ∈ Finset.univ.erase j.succ, (x j.succ - x k)) -
      g (x 0) * ∑ j : Fin (m + 1), 1 / ∏ k ∈ Finset.univ.erase j.succ, (x j.succ - x k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  have h0 : (∑ j : Fin (m + 1), 1 / ∏ k ∈ Finset.univ.erase j.succ, (x j.succ - x k)) =
      -(1 / ∏ k ∈ Finset.univ.erase (0 : Fin (m + 2)), (x 0 - x k)) := by
    linarith
  rw [h0]
  ring

lemma iteratedDeriv_comp_affine (k : ℕ) (f : ℝ → ℝ) (hf : ∀ l : ℕ, ContDiff ℝ l f)
    (a t u : ℝ) :
    iteratedDeriv k (fun v => f (a + t * (v - a))) u =
      t ^ k * iteratedDeriv k f (a + t * (u - a)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun v => f (a + t * (v - a))) =
        fun v => t ^ k * iteratedDeriv k f (a + t * (v - a)) := by
      ext v
      exact ih v
    rw [hfun]
    have hlin : HasDerivAt (fun v => a + t * (v - a)) t u := by
      have h1 : HasDerivAt (fun v => v - a) 1 u := (hasDerivAt_id u).sub_const a
      simpa using (h1.const_mul t).const_add a
    have hfk : DifferentiableAt ℝ (iteratedDeriv k f) (a + t * (u - a)) :=
      ContDiff.differentiable_iteratedDeriv' k (hf (k + 1)) _
    have hcomp := (hfk.hasDerivAt.comp u hlin).const_mul (t ^ k)
    have hderiv_eq : deriv (fun v => t ^ k * iteratedDeriv k f (a + t * (v - a))) u =
        t ^ k * (deriv (iteratedDeriv k f) (a + t * (u - a)) * t) := hcomp.deriv
    rw [hderiv_eq, pow_succ]
    ring

lemma contDiff_deriv_of_all {g : ℝ → ℝ} (hg : ∀ l : ℕ, ContDiff ℝ l g) (l : ℕ) :
    ContDiff ℝ l (deriv g) := by
  have h1 : ContDiff ℝ ((l : WithTop ℕ∞) + 1) g := by
    simpa only [Nat.cast_add, Nat.cast_one] using hg (l + 1)
  exact (contDiff_succ_iff_deriv.mp h1).2.2

lemma abs_divDiff_le (m : ℕ) (g : ℝ → ℝ) (hg : ∀ l : ℕ, ContDiff ℝ l g)
    (x : Fin (m + 1) → ℝ) (hx : StrictMono x) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ ξ ∈ Set.Icc (x 0) (x (Fin.last m)), |iteratedDeriv m g ξ| ≤ M) :
    |divDiff m g x| ≤ M := by
  induction m generalizing g with
  | zero =>
    rw [divDiff_zero]
    exact hbound (x 0) ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    rw [divDiff_integral m g (hg 1) x hx.injective]
    have hcont : Continuous (fun t : ℝ =>
        divDiff m (fun u => deriv g (x 0 + t * (u - x 0))) (fun i => x i.succ)) := by
      unfold divDiff
      have hd : Continuous (deriv g) := (hg 1).continuous_deriv le_rfl
      refine continuous_finsetSum _ fun j _ => ?_
      exact (hd.comp (by fun_prop)).div_const _
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |divDiff m (fun u => deriv g (x 0 + t * (u - x 0))) (fun i => x i.succ)| ≤ M := by
      intro t ht
      have hg' : ∀ l : ℕ, ContDiff ℝ l (deriv g) := contDiff_deriv_of_all hg
      have hsub : ∀ l : ℕ, ContDiff ℝ l (fun u => deriv g (x 0 + t * (u - x 0))) := by
        intro l
        exact (hg' l).comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      refine ih (fun u => deriv g (x 0 + t * (u - x 0))) hsub
        (fun i => x i.succ) (hx.comp Fin.strictMono_succ) ?_
      intro ξ hξ
      rw [iteratedDeriv_comp_affine m (deriv g) hg' (x 0) t ξ, ← iteratedDeriv_succ']
      have hx01 : x 0 ≤ x (Fin.succ 0) := (hx (Fin.succ_pos 0)).le
      have hξ0 : x 0 ≤ ξ := le_trans hx01 hξ.1
      have hξL : ξ ≤ x (Fin.last (m + 1)) := hξ.2
      have hconv1 : x 0 ≤ x 0 + t * (ξ - x 0) := by nlinarith [ht.1]
      have hconv2 : x 0 + t * (ξ - x 0) ≤ x (Fin.last (m + 1)) := by nlinarith [ht.1, ht.2]
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1]
      have htpow : t ^ m ≤ 1 := pow_le_one₀ ht.1 ht.2
      calc
        t ^ m * |iteratedDeriv (m + 1) g (x 0 + t * (ξ - x 0))|
            ≤ 1 * M := mul_le_mul htpow (hbound _ ⟨hconv1, hconv2⟩) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t => divDiff m (fun u => deriv g (x 0 + t * (u - x 0))) (fun i => x i.succ))
      zero_le_one
    have hle : (∫ t in (0 : ℝ)..1,
        |divDiff m (fun u => deriv g (x 0 + t * (u - x 0))) (fun i => x i.succ)|) ≤
        ∫ _t in (0 : ℝ)..1, M := by
      refine intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
        intervalIntegrable_const hpt
    have hconst : (∫ _t in (0 : ℝ)..1, M) = M := by simp
    linarith

lemma prod_sign_strictMono {m : ℕ} (x : Fin (m + 1) → ℝ) (hx : StrictMono x) (j : Fin (m + 1)) :
    ∏ k ∈ Finset.univ.erase j, (x j - x k) =
      (-1 : ℝ) ^ (m - j.val) * ∏ k ∈ Finset.univ.erase j, |x j - x k| := by
  have hterm : ∀ k ∈ Finset.univ.erase j,
      x j - x k = (if k < j then (1 : ℝ) else -1) * |x j - x k| := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    split_ifs with hlt
    · rw [one_mul, abs_of_pos (sub_pos.mpr (hx hlt))]
    · have hgt : j < k := lt_of_le_of_ne (le_of_not_gt hlt) hkj.symm
      rw [abs_of_neg (sub_neg.mpr (hx hgt))]
      ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  have hcard : ((Finset.univ.erase j).filter (fun k => ¬ k < j)).card = m - j.val := by
    have hfilt : (Finset.univ.erase j).filter (fun k => ¬ k < j) =
        Finset.univ.filter (fun k : Fin (m + 1) => j.val < k.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hkj, hnk⟩
        exact lt_of_le_of_ne (le_of_not_gt hnk) (Fin.val_ne_of_ne hkj).symm
      · intro hlt
        exact ⟨fun h => (congrArg Fin.val h ▸ hlt).false, not_lt.mpr hlt.le⟩
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun k : Fin (m + 1) => j.val < k.val)).card =
        (Finset.Ioo j.val (m + 1)).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro t ht
        have ⟨h1, h2⟩ := Finset.mem_Ioo.mp ht
        exact ⟨⟨t, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  rw [← hcard]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun k => k < j)
    (fun k => if k < j then (1 : ℝ) else -1)
  rw [← hsplit]
  have hp1 : (∏ k ∈ (Finset.univ.erase j).filter (fun k => k < j),
      if k < j then (1 : ℝ) else -1) = 1 :=
    Finset.prod_eq_one fun k hk => by simp [Finset.mem_filter.mp hk]
  have hp2 : (∏ k ∈ (Finset.univ.erase j).filter (fun k => ¬ k < j),
      if k < j then (1 : ℝ) else -1) =
      (-1 : ℝ) ^ ((Finset.univ.erase j).filter (fun k => ¬ k < j)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
  rw [hp1, hp2, one_mul]

lemma divDiff_alternating_lower {m n : ℕ} (g : ℝ → ℝ) (x : Fin (m + 1) → ℝ)
    (hx : StrictMono x)
    (hsgn : ∀ j : Fin (m + 1), 0 ≤ (-1 : ℝ) ^ (n + j.val) * g (x j)) :
    ((-1 : ℝ) ^ n * g (x 0)) / ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (x k - x 0) ≤
      |divDiff m g x| := by
  have hterm_nn : ∀ j : Fin (m + 1),
      0 ≤ (-1 : ℝ) ^ (n + m) * (g (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k)) := by
    intro j
    rw [prod_sign_strictMono x hx j]
    have hpow : (-1 : ℝ) ^ (n + m) / (-1 : ℝ) ^ (m - j.val) = (-1 : ℝ) ^ (n + j.val) := by
      have hjle : j.val ≤ m := Nat.le_of_lt_succ j.isLt
      rw [div_eq_iff (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)), ← pow_add]
      have heven : ∃ q : ℕ, n + j.val + (m - j.val) = n + m + 2 * q := ⟨0, by omega⟩
      have hpar : n + j.val + (m - j.val) = n + m := by omega
      rw [hpar]
    have heq : (-1 : ℝ) ^ (n + m) *
        (g (x j) / ((-1 : ℝ) ^ (m - j.val) * ∏ k ∈ Finset.univ.erase j, |x j - x k|)) =
        ((-1 : ℝ) ^ (n + j.val) * g (x j)) / ∏ k ∈ Finset.univ.erase j, |x j - x k| := by
      rw [← hpow]
      ring
    rw [heq]
    exact div_nonneg (hsgn j) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hsum : (-1 : ℝ) ^ (n + m) * divDiff m g x =
      ∑ j : Fin (m + 1),
        (-1 : ℝ) ^ (n + m) * (g (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k)) := by
    rw [divDiff, Finset.mul_sum]
  have hge0 := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ (0 : Fin (m + 1)))
  rw [← hsum] at hge0
  have h0eq : (-1 : ℝ) ^ (n + m) *
      (g (x 0) / ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (x 0 - x k)) =
      ((-1 : ℝ) ^ n * g (x 0)) / ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (x k - x 0) := by
    rw [prod_sign_strictMono x hx 0]
    simp only [Fin.val_zero, Nat.sub_zero]
    have hprod_eq : (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), |x 0 - x k|) =
        ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (x k - x 0) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk0 : (0 : Fin (m + 1)) < k := Fin.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      rw [abs_of_neg (sub_neg.mpr (hx hk0)), neg_sub]
    rw [hprod_eq, pow_add]
    have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
  rw [h0eq] at hge0
  calc
    ((-1 : ℝ) ^ n * g (x 0)) / ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (x k - x 0)
        ≤ (-1 : ℝ) ^ (n + m) * divDiff m g x := hge0
    _ ≤ |(-1 : ℝ) ^ (n + m) * divDiff m g x| := le_abs_self _
    _ = |divDiff m g x| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma necessity (r : ℕ) (a : ℕ → ℝ) (ha : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (B : Finset ℕ) (hB : okProp r a B) :
    ∀ b : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ b * a n ≤ C := by
  obtain ⟨_, f₀, hf₀, l, hl, hok⟩ := hB
  let u : ℕ → ℝ := fun n => (-1 : ℝ) ^ n
  have hu : ∀ n : ℕ, 1 ≤ n → n ∉ B → |u n| ≤ 1 := by
    intro n _ _
    simp [u]
  obtain ⟨f, hf, _, _, hval⟩ := hok u hu
  let g : ℝ → ℝ := f - f₀
  have hg_ker : ker g := ker_sub hf.1 hf₀.1
  let N₀ : ℕ := B.sup id + 2
  have hN₀ : ∀ n : ℕ, N₀ ≤ n → 1 ≤ n ∧ n ∉ B := by
    intro n hn
    refine ⟨by omega, fun hmem => ?_⟩
    have hle : n ≤ B.sup id := Finset.le_sup (f := id) hmem
    omega
  intro b
  obtain ⟨Cb, hCb, hbd⟩ := hg_ker.2.1.2 b
  have htail : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ b * a n ≤ Cb * ((b : ℝ) / 2) ^ b / l := by
    intro n hn
    have h1n : 1 ≤ n := (hN₀ n hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let x : Fin (b + 1) → ℝ := fun j => node (n + j.val)
    have hx : StrictMono x := by
      intro i j hij
      unfold x node
      refine div_lt_div_of_pos_right (Real.log_lt_log (by positivity) ?_) two_pos
      exact_mod_cast Nat.add_lt_add_left (show i.val < j.val from hij) n
    have hsgn : ∀ j : Fin (b + 1), 0 ≤ (-1 : ℝ) ^ (n + j.val) * g (x j) := by
      intro j
      have hnj := hN₀ (n + j.val) (by omega)
      have hgj : g (x j) = l * a (n + j.val) * (-1 : ℝ) ^ (n + j.val) := hval (n + j.val) hnj.1 hnj.2
      rw [hgj]
      have hsq : (-1 : ℝ) ^ (n + j.val) * (l * a (n + j.val) * (-1 : ℝ) ^ (n + j.val)) =
          l * a (n + j.val) := by
        have h1 : (-1 : ℝ) ^ (n + j.val) * (-1 : ℝ) ^ (n + j.val) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℝ) ^ (n + j.val) * (l * a (n + j.val) * (-1 : ℝ) ^ (n + j.val))
              = l * a (n + j.val) * ((-1 : ℝ) ^ (n + j.val) * (-1 : ℝ) ^ (n + j.val)) := by ring
          _ = l * a (n + j.val) := by rw [h1, mul_one]
      rw [hsq]
      exact (mul_pos hl (ha (n + j.val) hnj.1)).le
    have hlow := divDiff_alternating_lower g x hx hsgn
    have hgx0 : (-1 : ℝ) ^ n * g (x 0) = l * a n := by
      have hnj := hN₀ n hn
      have hg0 : g (x 0) = l * a n * (-1 : ℝ) ^ n := by
        change f (node (n + 0)) - f₀ (node (n + 0)) = l * a n * (-1 : ℝ) ^ n
        simpa [u] using hval n hnj.1 hnj.2
      rw [hg0]
      have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc
        (-1 : ℝ) ^ n * (l * a n * (-1 : ℝ) ^ n) = l * a n * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by ring
        _ = l * a n := by rw [h1, mul_one]
    rw [hgx0] at hlow
    have hup : |divDiff b g x| ≤ Cb := by
      refine abs_divDiff_le b g hg_ker.2.1.1 x hx Cb hCb.le fun ξ _ => ?_
      refine (hbd ξ).trans ?_
      have hexp : Real.exp (-|ξ|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg ξ])
      nlinarith
    have hprod_pos : 0 < ∏ k ∈ Finset.univ.erase (0 : Fin (b + 1)), (x k - x 0) :=
      Finset.prod_pos fun k hk => sub_pos.mpr (hx (Fin.pos_of_ne_zero (Finset.mem_erase.mp hk).1))
    have hprod_le : ∏ k ∈ Finset.univ.erase (0 : Fin (b + 1)), (x k - x 0) ≤
        ((b : ℝ) / (2 * (n : ℝ))) ^ b := by
      have hcard : (Finset.univ.erase (0 : Fin (b + 1))).card = b := by simp
      calc
        ∏ k ∈ Finset.univ.erase (0 : Fin (b + 1)), (x k - x 0)
            ≤ ∏ _k ∈ Finset.univ.erase (0 : Fin (b + 1)), ((b : ℝ) / (2 * (n : ℝ))) := by
              refine Finset.prod_le_prod₀ (fun k hk => (sub_pos.mpr (hx (Fin.pos_of_ne_zero (Finset.mem_erase.mp hk).1))).le)
                fun k hk => ?_
              unfold x node
              simp only [Fin.val_zero, Nat.add_zero]
              have hlog : Real.log ((n + k.val : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (k.val : ℝ) / (n : ℝ) := by
                rw [← Real.log_div (by positivity) hn_pos.ne']
                have hpos : 0 < ((n + k.val : ℕ) : ℝ) / (n : ℝ) := by positivity
                refine (Real.log_le_sub_one_of_pos hpos).trans ?_
                push_cast
                rw [add_div, div_self hn_pos.ne']
                linarith
              have hkb : (k.val : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
              have h1 : (Real.log ((n + k.val : ℕ) : ℝ) - Real.log (n : ℝ)) / 2 ≤
                  (b : ℝ) / (2 * (n : ℝ)) := by
                have h2 : (k.val : ℝ) / (n : ℝ) ≤ (b : ℝ) / (n : ℝ) :=
                  div_le_div_of_nonneg_right hkb hn_pos.le
                have h3 : (Real.log ((n + k.val : ℕ) : ℝ) - Real.log (n : ℝ)) / 2 ≤ ((b : ℝ) / (n : ℝ)) / 2 :=
                  div_le_div_of_nonneg_right (hlog.trans h2) zero_le_two
                simpa [div_div, mul_comm] using h3
              linarith
        _ = ((b : ℝ) / (2 * (n : ℝ))) ^ b := by rw [Finset.prod_const, hcard]
    have hmul : l * a n ≤ Cb * ((b : ℝ) / (2 * (n : ℝ))) ^ b := by
      have h1 : l * a n ≤ |divDiff b g x| * ∏ k ∈ Finset.univ.erase (0 : Fin (b + 1)), (x k - x 0) :=
        (div_le_iff₀ hprod_pos).mp hlow
      exact h1.trans (mul_le_mul hup hprod_le hprod_pos.le hCb.le)
    rw [div_pow, mul_pow] at hmul
    have hnp : (0 : ℝ) < (n : ℝ) ^ b := pow_pos hn_pos b
    have h2p : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos two_pos b
    have hmul2 : l * ((n : ℝ) ^ b * a n) ≤ Cb * ((b : ℝ) / 2) ^ b := by
      rw [div_pow]
      have h3 : (n : ℝ) ^ b * (l * a n) ≤ (n : ℝ) ^ b * (Cb * ((b : ℝ) ^ b / ((2 : ℝ) ^ b * (n : ℝ) ^ b))) :=
        mul_le_mul_of_nonneg_left hmul hnp.le
      have h4 : (n : ℝ) ^ b * (Cb * ((b : ℝ) ^ b / ((2 : ℝ) ^ b * (n : ℝ) ^ b))) =
          Cb * ((b : ℝ) ^ b / (2 : ℝ) ^ b) := by
        field_simp [hnp.ne', h2p.ne']
      linarith
    exact (le_div_iff₀ hl).mpr (by linarith)
  let Chead : ℝ := (Finset.Ico 1 N₀).sup' (by
      refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
      dsimp only [N₀]
      omega) (fun n : ℕ => (n : ℝ) ^ b * a n)
  refine ⟨max Chead (Cb * ((b : ℝ) / 2) ^ b / l), fun n hn => ?_⟩
  by_cases hlt : n < N₀
  · exact le_trans (Finset.le_sup' (fun m : ℕ => (m : ℝ) ^ b * a m) (Finset.mem_Ico.mpr ⟨hn, hlt⟩))
      (le_max_left _ _)
  · exact le_trans (htail n (not_lt.mp hlt)) (le_max_right _ _)

def hMod (z : ℂ) : ℂ :=
  Classical.choose (⟨(jacobiTheta z / ModularForm.eta z) ^ 12, rfl⟩ :
    ∃ w : ℂ, w = (jacobiTheta z / ModularForm.eta z) ^ 12)

lemma hMod_def (z : ℂ) : hMod z = (jacobiTheta z / ModularForm.eta z) ^ 12 :=
  Classical.choose_spec (⟨(jacobiTheta z / ModularForm.eta z) ^ 12, rfl⟩ :
    ∃ w : ℂ, w = (jacobiTheta z / ModularForm.eta z) ^ 12)

lemma hMod_eq_fun : hMod = fun z : ℂ => (jacobiTheta z / ModularForm.eta z) ^ 12 :=
  funext hMod_def

lemma hMod_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ hMod z := by
  rw [hMod_eq_fun]
  have ht := differentiableAt_jacobiTheta hz
  have he := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z := z) hz
  exact (ht.div he (ModularForm.eta_ne_zero hz)).pow 12

lemma hMod_period {z : ℂ} (hz : 0 < z.im) : hMod (2 + z) = hMod z := by
  have he := ModularForm.eta_ne_zero (z := z) hz
  simp only [hMod_def]
  rw [jacobiTheta_two_add, div_pow, HalfLog.Modular.eta_two_add_pow,
    div_eq_iff (pow_ne_zero 12 he), ← mul_pow, div_mul_cancel₀ _ he]

lemma hMod_S {z : ℂ} (hz : 0 < z.im) : hMod (-1 / z) = hMod z := by
  simp only [hMod_def]
  rw [HalfLog.Modular.theta_S hz, HalfLog.Modular.eta_S hz,
    mul_div_mul_left _ _ (HalfLog.Modular.factor_ne hz)]

lemma jacobiTheta_neg_conj (z : ℂ) :
    jacobiTheta (-starRingEnd ℂ z) = starRingEnd ℂ (jacobiTheta z) := by
  unfold jacobiTheta
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

lemma eta_neg_conj {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-starRingEnd ℂ z) = starRingEnd ℂ (ModularForm.eta z) := by
  unfold ModularForm.eta
  rw [map_mul]
  have hq24 : Function.Periodic.qParam 24 (-starRingEnd ℂ z) =
      starRingEnd ℂ (Function.Periodic.qParam 24 z) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod : (∏' n : ℕ, (1 - ModularForm.eta_q n (-starRingEnd ℂ z))) =
      starRingEnd ℂ (∏' n : ℕ, (1 - ModularForm.eta_q n z)) := by
    have hmult : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n z) := by
      have hq : ‖Complex.exp (2 * π * Complex.I * z)‖ < 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * π * Complex.I * z).re = -(2 * π * z.im) := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre]
        exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      simpa only [ModularForm.eta_q_eq_pow] using ModularForm.multipliable_one_sub_pow hq
    have hmap := hmult.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
    rw [← hmap.tprod_eq]
    refine tprod_congr fun n => ?_
    simp only [Function.comp_apply, map_sub, map_one, ModularForm.eta_q_eq_cexp, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hq24, hprod]

lemma hMod_neg_conj {z : ℂ} (hz : 0 < z.im) :
    hMod (-starRingEnd ℂ z) = starRingEnd ℂ (hMod z) := by
  simp only [hMod_def]
  rw [jacobiTheta_neg_conj, eta_neg_conj hz, ← map_div₀, ← map_pow]

lemma exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  linarith

lemma eta_exact_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ w : ℂ, 1 / 2 ≤ w.im →
      c₁ * Real.exp (-π * w.im / 12) ≤ ‖ModularForm.eta w‖ ∧
      ‖ModularForm.eta w‖ ≤ c₂ * Real.exp (-π * w.im / 12) := by
  let P : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - q ^ (n + 1))
  let K : Set ℂ := Metric.closedBall 0 (Real.exp (-π))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le⟩
  have hsub : K ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
  have hcont : ContinuousOn P K :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.mono hsub
  obtain ⟨q₁, hq₁, hmin⟩ := hK.exists_isMinOn hKne hcont.norm
  obtain ⟨q₂, hq₂, hmax⟩ := hK.exists_isMaxOn hKne hcont.norm
  have hq₁_lt : ‖q₁‖ < 1 := by simpa [Metric.mem_ball] using hsub hq₁
  have hP_ne : P q₁ ≠ 0 := by
    unfold P
    simp_rw [sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q₁ ^ (n + 1)) ?_ ?_
    · intro n
      rw [← sub_eq_add_neg]
      apply sub_ne_zero.mpr
      have hlt : ‖q₁ ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq₁_lt (Nat.succ_ne_zero n)
      exact fun he => (ne_of_lt hlt) (by rw [← he, norm_one])
    · simp only [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq₁_lt)
  have hc₁ : 0 < ‖P q₁‖ := norm_pos_iff.mpr hP_ne
  have hc₂ : 0 < ‖P q₂‖ + 1 := by linarith [norm_nonneg (P q₂)]
  refine ⟨‖P q₁‖, ‖P q₂‖ + 1, hc₁, hc₂, fun w hw => ?_⟩
  have hq_mem : Function.Periodic.qParam 1 w ∈ K := by
    simpa [K, Metric.mem_closedBall] using Function.Periodic.norm_qParam_le_of_one_half_le_im hw
  have hq24 : ‖Function.Periodic.qParam 24 w‖ = Real.exp (-π * w.im / 12) := by
    rw [Function.Periodic.norm_qParam]
    congr 1
    ring
  have heta : ModularForm.eta w = Function.Periodic.qParam 24 w * P (Function.Periodic.qParam 1 w) := by
    unfold ModularForm.eta P
    refine congrArg (Function.Periodic.qParam 24 w * ·) (tprod_congr fun n => ?_)
    rw [ModularForm.eta_q_eq_pow]
    unfold Function.Periodic.qParam
    simp only [Complex.ofReal_one, div_one]
  rw [heta, norm_mul, hq24, mul_comm (Real.exp _)]
  constructor
  · exact mul_le_mul_of_nonneg_right (hmin hq_mem) (Real.exp_pos _).le
  · have hle : ‖P (Function.Periodic.qParam 1 w)‖ ≤ ‖P q₂‖ + 1 := le_trans (hmax hq_mem) (by linarith)
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

lemma theta_high_bounds {w : ℂ} (hw : 1 / 2 ≤ w.im) :
    1 / 4 ≤ ‖jacobiTheta w‖ ∧ ‖jacobiTheta w‖ ≤ 2 := by
  have hw_pos : 0 < w.im := by linarith
  have hsub := norm_jacobiTheta_sub_one_le hw_pos
  have hexp_ge : 4 ≤ Real.exp (π * w.im) := by
    have hpi : (3 : ℝ) / 2 ≤ π * w.im := by nlinarith [Real.pi_gt_three]
    have h1 := exp_taylor3_le (x := (3 : ℝ) / 2) (by norm_num)
    have h2 : (4 : ℝ) ≤ 1 + (3 : ℝ) / 2 + ((3 : ℝ) / 2) ^ 2 / 2 + ((3 : ℝ) / 2) ^ 3 / 6 := by norm_num
    exact le_trans (h2.trans h1) (Real.exp_le_exp.mpr hpi)
  have hr_le : Real.exp (-π * w.im) ≤ 1 / 4 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp_ge
  have h1r : (3 : ℝ) / 4 ≤ 1 - Real.exp (-π * w.im) := by linarith
  have hdiff : ‖jacobiTheta w - 1‖ ≤ 2 / 3 := by
    refine hsub.trans ?_
    have hnum : 2 * Real.exp (-π * w.im) ≤ 1 / 2 := by linarith
    have hden : 0 < 1 - Real.exp (-π * w.im) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    linarith
  have htri1 := norm_sub_norm_le (1 : ℂ) (jacobiTheta w)
  have htri2 := norm_add_le (jacobiTheta w - 1) 1
  rw [norm_one, norm_sub_rev] at htri1
  rw [sub_add_cancel, norm_one] at htri2
  constructor <;> linarith

lemma theta_diff_lower {w : ℂ} (hw : 1 / 2 ≤ w.im) :
    (1 / 5 : ℝ) * Real.exp (-π * w.im / 4) ≤ ‖jacobiTheta (w / 4) - jacobiTheta w‖ := by
  have hw_pos : 0 < w.im := by linarith
  have hw4_pos : 0 < (w / 4).im := by rw [Complex.div_ofNat_im]; positivity
  set r : ℝ := Real.exp (-π * w.im / 4) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr3_le : r ^ 3 ≤ 33 / 100 := by
    have harg : (117 / 100 : ℝ) ≤ 3 * (π * w.im / 4) := by nlinarith [Real.pi_gt_d2]
    have h1 := exp_taylor3_le (x := (117 / 100 : ℝ)) (by norm_num)
    have h2 : (100 / 33 : ℝ) ≤ 1 + 117 / 100 + (117 / 100) ^ 2 / 2 + (117 / 100) ^ 3 / 6 := by norm_num
    have h3 : (100 / 33 : ℝ) ≤ Real.exp (3 * (π * w.im / 4)) := (h2.trans h1).trans (Real.exp_le_exp.mpr harg)
    have hr3_eq : r ^ 3 = (Real.exp (3 * (π * w.im / 4)))⁻¹ := by
      rw [hr_def, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    rw [hr3_eq, inv_eq_one_div]
    have h4 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100 / 33) h3
    simpa [one_div_div] using h4
  have hr4_le : r ^ 4 ≤ 1 / 4 := by
    have hr4_eq : r ^ 4 = Real.exp (-π * w.im) := by
      rw [hr_def, ← Real.exp_nat_mul]; congr 1; ring
    rw [hr4_eq, neg_mul, Real.exp_neg, inv_eq_one_div]
    have hexp_ge : 4 ≤ Real.exp (π * w.im) := by
      have hpi : (3 : ℝ) / 2 ≤ π * w.im := by nlinarith [Real.pi_gt_three]
      have h1 := exp_taylor3_le (x := (3 : ℝ) / 2) (by norm_num)
      have h2 : (4 : ℝ) ≤ 1 + (3 : ℝ) / 2 + ((3 : ℝ) / 2) ^ 2 / 2 + ((3 : ℝ) / 2) ^ 3 / 6 := by norm_num
      exact le_trans (h2.trans h1) (Real.exp_le_exp.mpr hpi)
    exact one_div_le_one_div_of_le (by norm_num) hexp_ge
  have htsum := jacobiTheta_eq_tsum_nat hw4_pos
  have hsum_nat : Summable (fun n : ℕ => Complex.exp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (w / 4))) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r) fun n => ?_
    rw [Complex.norm_exp]
    have hre : (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (w / 4)).re =
        -(π * w.im / 4) * (((n : ℝ) + 1) ^ 2) := by
      have hsq : (((n : ℂ) + 1) ^ 2) = (((((n : ℝ) + 1) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [hsq]
      simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, hr_def, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq_ge : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hpos : 0 ≤ π * w.im / 4 := by positivity
    nlinarith
  have hsplit : (∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 1) ^ 2 * (w / 4))) =
      Complex.exp (π * Complex.I * (w / 4)) +
        ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)) := by
    refine (hsum_nat.tsum_eq_zero_add).trans ?_
    refine congrArg₂ (· + ·) ?_ (tsum_congr fun n => ?_)
    · simp
    · have hn2 : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by push_cast; ring
      rw [hn2]
  have hlead_norm : ‖(2 : ℂ) * Complex.exp (π * Complex.I * (w / 4))‖ = 2 * r := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp, hr_def]
    congr 2
    simp [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
    ring
  have htail_bd : ‖(2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4))‖ ≤
      2 * r ^ 4 / (1 - r ^ 4) := by
    have hterm_norm : ∀ n : ℕ, ‖Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4))‖ ≤
        r ^ 4 * (r ^ 4) ^ n := by
      intro n
      rw [Complex.norm_exp]
      have hre : (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)).re =
          -(π * w.im / 4) * (((n : ℝ) + 2) ^ 2) := by
        have hsq : (((n : ℂ) + 2) ^ 2) = (((((n : ℝ) + 2) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
        rw [hsq]
        simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, hr_def, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq_ge : (4 : ℝ) + 4 * (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have hpos : 0 ≤ π * w.im / 4 := by positivity
      nlinarith
    have hgeom : Summable (fun n : ℕ => r ^ 4 * (r ^ 4) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (r ^ 4)
    have hsum_norm : Summable (fun n : ℕ => ‖Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hgeom
    have h1 := norm_tsum_le_tsum_norm hsum_norm
    have h2 := hsum_norm.tsum_le_tsum hterm_norm hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)] at h2
    rw [norm_mul, Complex.norm_ofNat]
    have h3 : (2 : ℝ) * (r ^ 4 * (1 - r ^ 4)⁻¹) = 2 * r ^ 4 / (1 - r ^ 4) := by ring
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2) zero_le_two]
  have hsub_w : ‖jacobiTheta w - 1‖ ≤ 2 * r ^ 4 / (1 - r ^ 4) := by
    have hr4_eq : r ^ 4 = Real.exp (-π * w.im) := by
      rw [hr_def, ← Real.exp_nat_mul]; congr 1; ring
    have h1 := norm_jacobiTheta_sub_one_le hw_pos
    rw [← hr4_eq, div_mul_eq_mul_div] at h1
    exact h1
  have heq : jacobiTheta (w / 4) - jacobiTheta w =
      (2 : ℂ) * Complex.exp (π * Complex.I * (w / 4)) +
        ((2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)) -
          (jacobiTheta w - 1)) := by
    rw [htsum, hsplit]
    ring
  rw [heq]
  have hrem_le : ‖(2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)) -
      (jacobiTheta w - 1)‖ ≤ (9 / 5 : ℝ) * r := by
    have h1 : ‖(2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)) -
        (jacobiTheta w - 1)‖ ≤ 4 * r ^ 4 / (1 - r ^ 4) := by
      have ht := norm_sub_le ((2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)))
        (jacobiTheta w - 1)
      calc
        ‖(2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)) -
            (jacobiTheta w - 1)‖
            ≤ 2 * r ^ 4 / (1 - r ^ 4) + 2 * r ^ 4 / (1 - r ^ 4) := by linarith
        _ = 4 * r ^ 4 / (1 - r ^ 4) := by ring
    have hden : 0 < 1 - r ^ 4 := by linarith
    have h2 : 4 * r ^ 4 / (1 - r ^ 4) ≤ (9 / 5 : ℝ) * r := by
      rw [div_le_iff₀ hden]
      have hpow : r ^ 4 = r * r ^ 3 := by ring
      rw [hpow]
      nlinarith
    exact h1.trans h2
  have htri := norm_sub_norm_le ((2 : ℂ) * Complex.exp (π * Complex.I * (w / 4)))
    (-((2 : ℂ) * ∑' n : ℕ, Complex.exp (π * Complex.I * ((n : ℂ) + 2) ^ 2 * (w / 4)) -
      (jacobiTheta w - 1)))
  rw [sub_neg_eq_add, norm_neg, hlead_norm] at htri
  linarith

lemma hMod_high_exact :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ w : ℂ, 1 / 2 ≤ w.im →
      e₁ * Real.exp (π * w.im) ≤ ‖hMod w‖ ∧ ‖hMod w‖ ≤ e₂ * Real.exp (π * w.im) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heta⟩ := eta_exact_bounds
  refine ⟨(1 / (4 * c₂)) ^ 12, (2 / c₁) ^ 12, by positivity, by positivity, fun w hw => ?_⟩
  obtain ⟨ht1, ht2⟩ := theta_high_bounds hw
  obtain ⟨he1, he2⟩ := heta w hw
  have hexp_pos : 0 < Real.exp (-π * w.im / 12) := Real.exp_pos _
  have h12 : (Real.exp (-π * w.im / 12)) ^ 12 = (Real.exp (π * w.im))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have hnorm : ‖hMod w‖ = (‖jacobiTheta w‖ / ‖ModularForm.eta w‖) ^ 12 := by
    rw [hMod_def]
    rw [norm_pow, norm_div]
  rw [hnorm]
  constructor
  · have hq : 1 / (4 * c₂ * Real.exp (-π * w.im / 12)) ≤ ‖jacobiTheta w‖ / ‖ModularForm.eta w‖ := by
      have hne : 0 < ‖ModularForm.eta w‖ := lt_of_lt_of_le (by positivity) he1
      rw [div_le_div_iff₀ (by positivity) hne]
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hq 12
    refine le_trans ?_ hpow
    simp only [div_pow, mul_pow, h12]
    field_simp [hc₂.ne', (Real.exp_pos _).ne']
    exact le_rfl
  · have hq : ‖jacobiTheta w‖ / ‖ModularForm.eta w‖ ≤ 2 / (c₁ * Real.exp (-π * w.im / 12)) := by
      have hne : 0 < ‖ModularForm.eta w‖ := lt_of_lt_of_le (by positivity) he1
      rw [div_le_div_iff₀ hne (by positivity)]
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hq 12
    refine hpow.trans ?_
    simp only [div_pow, mul_pow, h12]
    field_simp [hc₁.ne', (Real.exp_pos _).ne']
    exact le_rfl

lemma cone_inv_im {v : ℂ} (hv : 0 < v.im) (ha : |v.re| ≤ v.im) :
    1 / (2 * v.im) ≤ (-1 / v).im ∧ (-1 / v).im ≤ 1 / v.im := by
  have hne : v ≠ 0 := HalfLog.Modular.nz hv
  have hns : 0 < Complex.normSq v := Complex.normSq_pos.mpr hne
  have him : (-1 / v).im = v.im / Complex.normSq v := by
    rw [neg_div, one_div v, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
  rw [him, Complex.normSq_apply]
  have hsq : v.re * v.re ≤ v.im * v.im := by
    have h := sq_le_sq.mpr (ha.trans (le_abs_self _))
    simpa [sq] using h
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  · rw [div_le_div_iff₀ (by nlinarith) hv]
    nlinarith [sq_nonneg v.re]

lemma hMod_cone_exact :
    ∃ a₁ a₂ b₁ b₂ d₁ d₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      ∀ v : ℂ, 0 < v.im → v.im ≤ 1 → |v.re| ≤ v.im →
        let Y := (-1 / v).im
        (a₁ * Real.exp (-π * Y / 4) / ‖HalfLog.Modular.factor v‖ ≤ ‖jacobiTheta (1 + v)‖ ∧
         ‖jacobiTheta (1 + v)‖ ≤ a₂ * Real.exp (-π * Y / 4) / ‖HalfLog.Modular.factor v‖) ∧
        (b₁ * Real.exp (-π * Y / 12) / ‖HalfLog.Modular.factor v‖ ≤ ‖ModularForm.eta (1 + v)‖ ∧
         ‖ModularForm.eta (1 + v)‖ ≤ b₂ * Real.exp (-π * Y / 12) / ‖HalfLog.Modular.factor v‖) ∧
        (d₁ * Real.exp (-2 * π * Y) ≤ ‖hMod (1 + v)‖ ∧
         ‖hMod (1 + v)‖ ≤ d₂ * Real.exp (-2 * π * Y)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heta⟩ := eta_exact_bounds
  obtain ⟨B, hB, hth_up⟩ := HalfLog.Modular.theta_upper
  refine ⟨1 / 5, B, c₁, c₂, (1 / (5 * c₂)) ^ 12, (B / c₁) ^ 12,
    by positivity, hB, hc₁, hc₂, by positivity, by positivity, fun v hv hy ha => ?_⟩
  dsimp only
  have hY_ge : 1 / 2 ≤ (-1 / v).im :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * v.im) (by linarith)).trans
      (cone_inv_im hv ha).1
  have hfac_pos : 0 < ‖HalfLog.Modular.factor v‖ := norm_pos_iff.mpr (HalfLog.Modular.factor_ne hv)
  have hth_eq : ‖jacobiTheta (1 + v)‖ =
      ‖jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v)‖ / ‖HalfLog.Modular.factor v‖ := by
    rw [eq_div_iff hfac_pos.ne', mul_comm, ← norm_mul, HalfLog.Modular.theta_inverted hv]
  have heta_eq : ‖ModularForm.eta (1 + v)‖ =
      ‖ModularForm.eta (-1 / v)‖ / ‖HalfLog.Modular.factor v‖ := by
    rw [HalfLog.Modular.norm_eta_one_add, eq_div_iff hfac_pos.ne', mul_comm, ← norm_mul,
      HalfLog.Modular.eta_S hv]
  obtain ⟨he1, he2⟩ := heta (-1 / v) hY_ge
  have ht1 := theta_diff_lower hY_ge
  have ht2 := hth_up (-1 / v) hY_ge
  have hth_bd : (1 / 5) * Real.exp (-π * (-1 / v).im / 4) / ‖HalfLog.Modular.factor v‖ ≤
      ‖jacobiTheta (1 + v)‖ ∧
      ‖jacobiTheta (1 + v)‖ ≤ B * Real.exp (-π * (-1 / v).im / 4) / ‖HalfLog.Modular.factor v‖ := by
    rw [hth_eq]
    exact ⟨div_le_div_of_nonneg_right ht1 hfac_pos.le, div_le_div_of_nonneg_right ht2 hfac_pos.le⟩
  have heta_bd : c₁ * Real.exp (-π * (-1 / v).im / 12) / ‖HalfLog.Modular.factor v‖ ≤
      ‖ModularForm.eta (1 + v)‖ ∧
      ‖ModularForm.eta (1 + v)‖ ≤ c₂ * Real.exp (-π * (-1 / v).im / 12) / ‖HalfLog.Modular.factor v‖ := by
    rw [heta_eq]
    exact ⟨div_le_div_of_nonneg_right he1 hfac_pos.le, div_le_div_of_nonneg_right he2 hfac_pos.le⟩
  refine ⟨hth_bd, heta_bd, ?_⟩
  have hnorm : ‖hMod (1 + v)‖ = (‖jacobiTheta (1 + v)‖ / ‖ModularForm.eta (1 + v)‖) ^ 12 := by
    rw [hMod_def, norm_pow, norm_div]
  rw [hnorm, hth_eq, heta_eq, div_div_div_cancel_right₀ hfac_pos.ne']
  have he_pos : 0 < ‖ModularForm.eta (-1 / v)‖ := lt_of_lt_of_le (by positivity) he1
  have hexp_ratio : (Real.exp (-π * (-1 / v).im / 4) / Real.exp (-π * (-1 / v).im / 12)) ^ 12 =
      Real.exp (-2 * π * (-1 / v).im) := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; ring
  constructor
  · have hq : (1 / (5 * c₂)) * (Real.exp (-π * (-1 / v).im / 4) / Real.exp (-π * (-1 / v).im / 12)) ≤
        ‖jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v)‖ / ‖ModularForm.eta (-1 / v)‖ := by
      have h1 : (1 / 5) * Real.exp (-π * (-1 / v).im / 4) / (c₂ * Real.exp (-π * (-1 / v).im / 12)) ≤
          ‖jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v)‖ / ‖ModularForm.eta (-1 / v)‖ := by
        rw [div_le_div_iff₀ (by positivity) he_pos]
        exact mul_le_mul ht1 he2 he_pos.le (by positivity)
      refine le_trans ?_ h1
      field_simp [hc₂.ne', (Real.exp_pos _).ne']
      exact le_rfl
    have hpow := pow_le_pow_left₀ (by positivity) hq 12
    rw [mul_pow, hexp_ratio] at hpow
    exact hpow
  · have hq : ‖jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v)‖ / ‖ModularForm.eta (-1 / v)‖ ≤
        (B / c₁) * (Real.exp (-π * (-1 / v).im / 4) / Real.exp (-π * (-1 / v).im / 12)) := by
      have h1 : ‖jacobiTheta ((-1 / v) / 4) - jacobiTheta (-1 / v)‖ / ‖ModularForm.eta (-1 / v)‖ ≤
          B * Real.exp (-π * (-1 / v).im / 4) / (c₁ * Real.exp (-π * (-1 / v).im / 12)) := by
        rw [div_le_div_iff₀ he_pos (by positivity)]
        exact mul_le_mul ht2 he1 (by positivity) (by positivity)
      refine h1.trans ?_
      field_simp [hc₁.ne', (Real.exp_pos _).ne']
      exact le_rfl
    have hpow := pow_le_pow_left₀ (by positivity) hq 12
    rw [mul_pow, hexp_ratio] at hpow
    exact hpow

lemma hMod_arc_im_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (hMod (arc s)).im = 0 := by
  have hpos := arc_pos hs
  have hnorm := arc_norm s
  have hne : arc s ≠ 0 := HalfLog.Modular.nz hpos
  have hinv : -1 / arc s = -starRingEnd ℂ (arc s) := by
    have hmul : arc s * starRingEnd ℂ (arc s) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    rw [div_eq_iff hne]
    calc
      (-1 : ℂ) = -(arc s * starRingEnd ℂ (arc s)) := by rw [hmul]
      _ = -starRingEnd ℂ (arc s) * arc s := by ring
  have heq : starRingEnd ℂ (hMod (arc s)) = hMod (arc s) := by
    rw [← hMod_neg_conj hpos, ← hinv, hMod_S hpos]
  have him' := congrArg Complex.im heq
  simp only [Complex.conj_im] at him'
  linarith

lemma hMod_arc_re_ne_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (hMod (arc s)).re ≠ 0 := by
  intro hre0
  have h0 : hMod (arc s) = 0 := Complex.ext hre0 (hMod_arc_im_zero hs)
  obtain ⟨_, _, _, _, d₁, _, _, _, _, _, hd₁, _, hcone⟩ := hMod_cone_exact
  have hpos := arc_pos hs
  have hle1 : (arc s).im ≤ 1 := by
    rw [arc_im, div_le_one (by positivity)]
    nlinarith
  rcases arc_cone hs with h1 | h2
  · have hv_im : (arc s - 1).im = (arc s).im := by simp
    have hbd := (hcone (arc s - 1) (by rwa [hv_im]) (by rwa [hv_im]) (by simpa using h1)).2.2.1
    rw [show 1 + (arc s - 1) = arc s by ring, h0, norm_zero] at hbd
    linarith [mul_pos hd₁ (Real.exp_pos (-2 * π * (-1 / (arc s - 1)).im))]
  · have hv_im : (arc s + 1).im = (arc s).im := by simp
    have hbd := (hcone (arc s + 1) (by rwa [hv_im]) (by rwa [hv_im]) (by simpa using h2)).2.2.1
    rw [show 1 + (arc s + 1) = 2 + arc s by ring, hMod_period hpos, h0, norm_zero] at hbd
    linarith [mul_pos hd₁ (Real.exp_pos (-2 * π * (-1 / (arc s + 1)).im))]

lemma hMod_I_pos : 0 < (hMod Complex.I).re := by
  have harc0 : arc 0 = Complex.I := by
    apply Complex.ext <;> simp [arc_re, arc_im]
  have hth_im : (jacobiTheta Complex.I).im = 0 := by
    have h := jacobiTheta_neg_conj Complex.I
    have hc : -starRingEnd ℂ Complex.I = Complex.I := by simp
    rw [hc] at h
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    linarith
  have heta_im : (ModularForm.eta Complex.I).im = 0 := by
    have h := eta_neg_conj (by simp : 0 < Complex.I.im)
    have hc : -starRingEnd ℂ Complex.I = Complex.I := by simp
    rw [hc] at h
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    linarith
  have hq_im : (jacobiTheta Complex.I / ModularForm.eta Complex.I).im = 0 := by
    rw [Complex.div_im, hth_im, heta_im]; ring
  set q : ℂ := jacobiTheta Complex.I / ModularForm.eta Complex.I
  have hq_real : q = (q.re : ℂ) := Complex.ext rfl (by simp [hq_im])
  have hpow : hMod Complex.I = ((q.re ^ 12 : ℝ) : ℂ) := by
    rw [hMod_def]
    change q ^ 12 = _
    conv_lhs => rw [hq_real]
    rw [← Complex.ofReal_pow]
  rw [hpow, Complex.ofReal_re]
  have hne : q.re ≠ 0 := by
    intro h0
    have h1 := hMod_arc_re_ne_zero (s := 0) (by norm_num)
    rw [harc0, hpow, Complex.ofReal_re, h0] at h1
    exact h1 (by norm_num)
  exact Even.pow_pos ⟨6, by norm_num⟩ hne

lemma pos_of_continuousOn_Ioo_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo (-1 : ℝ) 1))
    (hne : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, f s ≠ 0) (hf0 : 0 < f 0) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < f t := by
  by_contra hle
  push Not at hle
  have hlt : f t < 0 := lt_of_le_of_ne hle (hne t ht)
  rcases le_total t 0 with ht0 | h0t
  · have hsub : Set.Icc t 0 ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨hlt.le, hf0.le⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht0 (hf.mono hsub) h0mem
    exact hne s (hsub hs) hs0
  · have hsub : Set.Icc 0 t ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun s hs => ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨hlt.le, hf0.le⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h0t (hf.mono hsub) h0mem
    exact hne s (hsub hs) hs0

lemma hMod_arc_cont : ContinuousOn (fun s : ℝ => (hMod (arc s)).re) (Set.Ioo (-1 : ℝ) 1) := by
  intro s hs
  have h1 : ContinuousAt hMod (arc s) := (hMod_diff (arc_pos hs)).continuousAt
  have h2 : ContinuousAt arc s := arc_cont.continuousAt
  have h3 : ContinuousAt (fun u : ℝ => hMod (arc u)) s :=
    ContinuousAt.comp (g := hMod) (f := arc) h1 h2
  exact (Complex.continuous_re.continuousAt.comp (f := fun u : ℝ => hMod (arc u)) h3).continuousWithinAt

lemma arc_zero_eq_I : arc 0 = Complex.I := by
  apply Complex.ext
  · rw [arc_re]; norm_num
  · rw [arc_im]; norm_num

lemma hMod_arc_pos_real {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (hMod (arc t)).im = 0 ∧ 0 < (hMod (arc t)).re := by
  have h0 : 0 < (hMod (arc 0)).re := by
    rw [arc_zero_eq_I]
    exact hMod_I_pos
  exact ⟨hMod_arc_im_zero ht,
    pos_of_continuousOn_Ioo_ne_zero (f := fun s : ℝ => (hMod (arc s)).re)
      hMod_arc_cont (fun _ hs => hMod_arc_re_ne_zero hs) h0 ht⟩

lemma hMod_vert_neg_real {s : ℝ} (hs : 0 < s) :
    (hMod (1 + Complex.I * (s : ℂ))).im = 0 ∧ (hMod (1 + Complex.I * (s : ℂ))).re < 0 := by
  have hz_im : 0 < (1 + Complex.I * (s : ℂ)).im := by simp [hs]
  have hneg : -starRingEnd ℂ (1 + Complex.I * (s : ℂ)) = -1 + Complex.I * (s : ℂ) := by
    apply Complex.ext <;> simp
  have hper_th : jacobiTheta (-1 + Complex.I * (s : ℂ)) = jacobiTheta (1 + Complex.I * (s : ℂ)) := by
    have h := (jacobiTheta_two_add (-1 + Complex.I * (s : ℂ))).symm
    rwa [show (2 : ℂ) + (-1 + Complex.I * (s : ℂ)) = 1 + Complex.I * (s : ℂ) by ring] at h
  have hth_im : (jacobiTheta (1 + Complex.I * s)).im = 0 := by
    have h := jacobiTheta_neg_conj (1 + Complex.I * s)
    rw [hneg, hper_th] at h
    have hi := congrArg Complex.im h.symm
    simp only [Complex.conj_im] at hi
    linarith
  have hth_ne : jacobiTheta (1 + Complex.I * (s : ℂ)) ≠ 0 := by
    by_cases hhalf : 1 / 2 ≤ s
    · intro h0
      have h1 := (theta_high_bounds (w := 1 + Complex.I * (s : ℂ)) (by simp; linarith)).1
      rw [h0, norm_zero] at h1
      norm_num at h1
    · push Not at hhalf
      obtain ⟨a₁, _, _, _, _, _, ha₁, _, _, _, _, _, hcone⟩ := hMod_cone_exact
      have hv : (Complex.I * (s : ℂ)).im = s := by simp
      have h1 := (hcone (Complex.I * (s : ℂ)) (by rwa [hv]) (by rw [hv]; linarith) (by simp [hs.le])).1.1
      intro h0
      rw [h0, norm_zero] at h1
      have hpos : 0 < a₁ * Real.exp (-π * (-1 / (Complex.I * (s : ℂ))).im / 4) /
          ‖HalfLog.Modular.factor (Complex.I * (s : ℂ))‖ :=
        div_pos (mul_pos ha₁ (Real.exp_pos _)) (norm_pos_iff.mpr (HalfLog.Modular.factor_ne (by rwa [hv])))
      linarith
  have hth12 : jacobiTheta (1 + Complex.I * (s : ℂ)) ^ 12 =
      (((jacobiTheta (1 + Complex.I * (s : ℂ))).re ^ 12 : ℝ) : ℂ) := by
    have hr : jacobiTheta (1 + Complex.I * (s : ℂ)) = ((jacobiTheta (1 + Complex.I * (s : ℂ))).re : ℂ) :=
      Complex.ext rfl (by simp [hth_im])
    conv_lhs => rw [hr]
    rw [← Complex.ofReal_pow]
  have hth12_pos : 0 < (jacobiTheta (1 + Complex.I * (s : ℂ))).re ^ 12 := by
    refine Even.pow_pos ⟨6, by norm_num⟩ ?_
    intro h0
    exact hth_ne (Complex.ext h0 hth_im)
  have heta12_neg : ∃ r : ℝ, 0 < r ∧ ModularForm.eta (1 + Complex.I * s) ^ 12 = ((-r : ℝ) : ℂ) := by
    unfold ModularForm.eta
    rw [mul_pow]
    have hq12 : Function.Periodic.qParam 24 (1 + Complex.I * (s : ℂ)) ^ 12 = ((-Real.exp (-π * s) : ℝ) : ℂ) := by
      unfold Function.Periodic.qParam
      rw [← Complex.exp_nat_mul]
      have harg : (12 : ℕ) * (2 * π * Complex.I * (1 + Complex.I * (s : ℂ)) / ((24 : ℝ) : ℂ)) =
          π * Complex.I + ((-π * s : ℝ) : ℂ) := by
        push_cast
        calc
          (12 : ℂ) * (2 * π * Complex.I * (1 + Complex.I * (s : ℂ)) / 24)
              = π * Complex.I + (π * (s : ℂ)) * (Complex.I * Complex.I) := by ring
          _ = π * Complex.I + (-(π : ℂ) * (s : ℂ)) := by rw [Complex.I_mul_I]; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
      simp
    have hprod_im : (∏' n : ℕ, (1 - ModularForm.eta_q n (1 + Complex.I * s))).im = 0 := by
      have hterm : ∀ n : ℕ, 1 - ModularForm.eta_q n (1 + Complex.I * s) =
          ((1 - Real.exp (-2 * π * ((n : ℝ) + 1) * s) : ℝ) : ℂ) := by
        intro n
        rw [ModularForm.eta_q_eq_cexp]
        have harg : 2 * π * Complex.I * ((n : ℂ) + 1) * (1 + Complex.I * s) =
            (2 * π * Complex.I * ((n : ℕ) + 1 : ℕ)) + ((-2 * π * ((n : ℝ) + 1) * s : ℝ) : ℂ) := by
          push_cast
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination (2 * π * ((n : ℂ) + 1) * s) * hI2
        rw [harg, Complex.exp_add]
        have hexp1 : Complex.exp (2 * π * Complex.I * ((n + 1 : ℕ) : ℂ)) = 1 := by
          rw [mul_comm (2 * π * Complex.I)]
          simpa using Complex.exp_nat_mul_two_pi_mul_I (n + 1)
        rw [hexp1, one_mul, ← Complex.ofReal_exp]
        simp
      simp_rw [hterm]
      have hmult : Multipliable (fun n : ℕ => (1 - Real.exp (-2 * π * ((n : ℝ) + 1) * s) : ℝ)) := by
        have hq : Real.exp (-2 * π * s) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        have hsum : Summable (fun n : ℕ => ‖-Real.exp (-2 * π * ((n : ℝ) + 1) * s)‖) := by
          refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
            (Real.exp (-2 * π * s))).congr fun n => ?_
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        have h1 := multipliable_one_add_of_summable hsum
        simpa [sub_eq_add_neg] using h1
      have hmap := hmult.hasProd.map (algebraMap ℝ ℂ) Complex.continuous_ofReal
      have heq_tprod : (∏' n : ℕ, Complex.ofReal (1 - Real.exp (-2 * π * ((n : ℝ) + 1) * s))) =
          Complex.ofReal (∏' n : ℕ, (1 - Real.exp (-2 * π * ((n : ℝ) + 1) * s))) := by
        simpa [Function.comp_def] using hmap.tprod_eq
      change (∏' n : ℕ, Complex.ofReal (1 - Real.exp (-2 * π * ((n : ℝ) + 1) * s))).im = 0
      rw [heq_tprod, Complex.ofReal_im]
    have hprod_ne : (∏' n : ℕ, (1 - ModularForm.eta_q n (1 + Complex.I * (s : ℂ)))) ≠ 0 :=
      ModularForm.eta_tprod_ne_zero hz_im
    set P := (∏' n : ℕ, (1 - ModularForm.eta_q n (1 + Complex.I * (s : ℂ))))
    have hP_real : P = (P.re : ℂ) := Complex.ext rfl (by simp [hprod_im])
    have hP_re_ne : P.re ≠ 0 := fun h0 => hprod_ne (Complex.ext h0 hprod_im)
    refine ⟨Real.exp (-π * s) * P.re ^ 12, mul_pos (Real.exp_pos _) (Even.pow_pos ⟨6, by norm_num⟩ hP_re_ne), ?_⟩
    conv_lhs => rw [hq12, hP_real]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    ring
  obtain ⟨r, hr, heta12⟩ := heta12_neg
  have hval : hMod (1 + Complex.I * s) = ((((jacobiTheta (1 + Complex.I * s)).re ^ 12) / (-r) : ℝ) : ℂ) := by
    rw [hMod_def]
    rw [div_pow, hth12, heta12, ← Complex.ofReal_div]
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, div_neg_of_pos_of_neg hth12_pos (neg_lt_zero.mpr hr)⟩

lemma deriv_hMod_high_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 4 ≤ w.im →
      ‖deriv hMod w‖ ≤ C * Real.exp (π * w.im) := by
  obtain ⟨_, e₂, _, he₂, hhigh⟩ := hMod_high_exact
  refine ⟨4 * e₂ * Real.exp (π / 4), by positivity, fun w hw => ?_⟩
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hdiff : DiffContOnCl ℂ hMod (Metric.ball w (1 / 4)) := by
    have hd : DifferentiableOn ℂ hMod {z : ℂ | 0 < z.im} := fun z hz => (hMod_diff hz).differentiableWithinAt
    refine hd.diffContOnCl_ball fun z hz => ?_
    show 0 < z.im
    have h1 := (abs_le.mp (Complex.abs_im_le_norm (z - w))).1
    rw [Complex.sub_im] at h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    linarith
  have hbd : ∀ z ∈ Metric.sphere w (1 / 4), ‖hMod z‖ ≤ e₂ * Real.exp (π * (w.im + 1 / 4)) := by
    intro z hz
    have hdist : ‖z - w‖ ≤ 1 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using le_of_eq hz
    have him_lo : 1 / 2 ≤ z.im := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm (z - w))).1
      rw [Complex.sub_im] at h1
      linarith
    have him_hi : z.im ≤ w.im + 1 / 4 := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm (z - w))).2
      rw [Complex.sub_im] at h1
      linarith
    exact (hhigh z him_lo).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_hi Real.pi_pos.le)) he₂.le)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hbd
  refine hcauchy.trans_eq ?_
  rw [show π * (w.im + 1 / 4) = π * w.im + π / 4 by ring, Real.exp_add]
  ring

lemma deriv_hMod_cone_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 0 < v.im → v.im ≤ 3 / 4 → |v.re| ≤ v.im →
      ‖deriv hMod (1 + v)‖ ≤ C * (v.im ^ 2)⁻¹ * Real.exp (-2 * π * (-1 / v).im) := by
  obtain ⟨c₁, _, hc₁, _, heta⟩ := eta_exact_bounds
  obtain ⟨B, hB, hth_up⟩ := HalfLog.Modular.theta_upper
  let d₂ : ℝ := (B / c₁) ^ 12
  have hd₂ : 0 < d₂ := by positivity
  refine ⟨8 * d₂ * Real.exp (π / 3), by positivity, fun v hv hy ha => ?_⟩
  set ρ : ℝ := v.im ^ 2 / 8 with hρ_def
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le : ρ ≤ v.im / 8 := by
    rw [hρ_def]
    nlinarith
  have hw_im_lo : ∀ z ∈ Metric.closedBall (1 + v) ρ, 3 * v.im / 4 ≤ (z - 1).im := by
    intro z hz
    have h1 := (abs_le.mp (Complex.abs_im_le_norm (z - (1 + v)))).1
    rw [Complex.sub_im, Complex.add_im, Complex.one_im, zero_add] at h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsub : (z - 1).im = z.im := by simp
    rw [hsub]
    linarith
  have hdiff : DiffContOnCl ℂ hMod (Metric.ball (1 + v) ρ) := by
    have hd : DifferentiableOn ℂ hMod {z : ℂ | 0 < z.im} := fun z hz => (hMod_diff hz).differentiableWithinAt
    refine hd.diffContOnCl_ball fun z hz => ?_
    show 0 < z.im
    have h1 := hw_im_lo z hz
    have hsub : (z - 1).im = z.im := by simp
    rw [hsub] at h1
    linarith
  have hbd : ∀ z ∈ Metric.sphere (1 + v) ρ,
      ‖hMod z‖ ≤ d₂ * Real.exp (π / 3) * Real.exp (-2 * π * (-1 / v).im) := by
    intro z hz
    let w' : ℂ := z - 1
    have hzw : z = 1 + w' := by ring
    have hw'_dist : ‖w' - v‖ = ρ := by
      have h1 : w' - v = z - (1 + v) := by ring
      rw [h1]
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hw'_im : 3 * v.im / 4 ≤ w'.im := hw_im_lo z (Metric.sphere_subset_closedBall hz)
    have hw'_im_pos : 0 < w'.im := by linarith
    have hinv_diff : ‖(-1 / w') - (-1 / v)‖ ≤ 1 / 6 := by
      have hne1 : w' ≠ 0 := HalfLog.Modular.nz hw'_im_pos
      have hne2 : v ≠ 0 := HalfLog.Modular.nz hv
      have heq : (-1 / w') - (-1 / v) = (w' - v) / (w' * v) := by
        field_simp [hne1, hne2]
        ring
      rw [heq, norm_div, norm_mul, hw'_dist]
      have hn1 : 3 * v.im / 4 ≤ ‖w'‖ := le_trans hw'_im (Complex.im_le_norm w')
      have hn2 : v.im ≤ ‖v‖ := Complex.im_le_norm v
      have hmul : 3 * v.im ^ 2 / 4 ≤ ‖w'‖ * ‖v‖ := by
        have h := mul_le_mul hn1 hn2 hv.le (by positivity)
        linarith
      rw [div_le_iff₀ (by positivity)]
      rw [hρ_def]
      linarith
    have hY_diff : (-1 / v).im - 1 / 6 ≤ (-1 / w').im := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm ((-1 / w') - (-1 / v)))).1
      rw [Complex.sub_im] at h1
      linarith
    have hYv_ge : 2 / 3 ≤ (-1 / v).im := by
      have h1 := (cone_inv_im hv ha).1
      have h2 : (2 : ℝ) / 3 ≤ 1 / (2 * v.im) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact h2.trans h1
    have hYw_ge : 1 / 2 ≤ (-1 / w').im := by linarith
    have hfac_pos : 0 < ‖HalfLog.Modular.factor w'‖ := norm_pos_iff.mpr (HalfLog.Modular.factor_ne hw'_im_pos)
    have hnorm : ‖hMod z‖ =
        (‖jacobiTheta ((-1 / w') / 4) - jacobiTheta (-1 / w')‖ / ‖ModularForm.eta (-1 / w')‖) ^ 12 := by
      rw [hzw, hMod_def]
      rw [norm_pow, norm_div]
      have hth_eq : ‖jacobiTheta (1 + w')‖ =
          ‖jacobiTheta ((-1 / w') / 4) - jacobiTheta (-1 / w')‖ / ‖HalfLog.Modular.factor w'‖ := by
        rw [eq_div_iff hfac_pos.ne', mul_comm, ← norm_mul, HalfLog.Modular.theta_inverted hw'_im_pos]
      have heta_eq : ‖ModularForm.eta (1 + w')‖ =
          ‖ModularForm.eta (-1 / w')‖ / ‖HalfLog.Modular.factor w'‖ := by
        rw [HalfLog.Modular.norm_eta_one_add, eq_div_iff hfac_pos.ne', mul_comm, ← norm_mul,
          HalfLog.Modular.eta_S hw'_im_pos]
      rw [hth_eq, heta_eq, div_div_div_cancel_right₀ hfac_pos.ne']
    rw [hnorm]
    have ht2 := hth_up (-1 / w') hYw_ge
    have he1 := (heta (-1 / w') hYw_ge).1
    have he_pos : 0 < ‖ModularForm.eta (-1 / w')‖ := lt_of_lt_of_le (by positivity) he1
    have hq : ‖jacobiTheta ((-1 / w') / 4) - jacobiTheta (-1 / w')‖ / ‖ModularForm.eta (-1 / w')‖ ≤
        (B / c₁) * (Real.exp (-π * (-1 / w').im / 4) / Real.exp (-π * (-1 / w').im / 12)) := by
      have h1 : ‖jacobiTheta ((-1 / w') / 4) - jacobiTheta (-1 / w')‖ / ‖ModularForm.eta (-1 / w')‖ ≤
          B * Real.exp (-π * (-1 / w').im / 4) / (c₁ * Real.exp (-π * (-1 / w').im / 12)) := by
        rw [div_le_div_iff₀ he_pos (by positivity)]
        exact mul_le_mul ht2 he1 (by positivity) (by positivity)
      refine h1.trans ?_
      field_simp [hc₁.ne', (Real.exp_pos _).ne']
      exact le_rfl
    have hpow := pow_le_pow_left₀ (by positivity) hq 12
    have hexp_ratio : (Real.exp (-π * (-1 / w').im / 4) / Real.exp (-π * (-1 / w').im / 12)) ^ 12 =
        Real.exp (-2 * π * (-1 / w').im) := by
      rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, hexp_ratio] at hpow
    refine hpow.trans ?_
    have hexp_le : Real.exp (-2 * π * (-1 / w').im) ≤ Real.exp (π / 3) * Real.exp (-2 * π * (-1 / v).im) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc
      d₂ * Real.exp (-2 * π * (-1 / w').im)
          ≤ d₂ * (Real.exp (π / 3) * Real.exp (-2 * π * (-1 / v).im)) :=
            mul_le_mul_of_nonneg_left hexp_le hd₂.le
      _ = d₂ * Real.exp (π / 3) * Real.exp (-2 * π * (-1 / v).im) := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdiff hbd
  refine hcauchy.trans_eq ?_
  rw [hρ_def]
  field_simp [hv.ne']

def waveDeriv (l : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (x / 2) : ℂ) *
    (HalfLog.Regular.scale z x ^ l * iteratedDeriv l HalfLog.Regular.kernel (HalfLog.Regular.scale z x))

lemma waveDeriv_zero (z : ℂ) (x : ℝ) :
    waveDeriv 0 z x = (Real.exp (x / 2) : ℂ) * wave z x := by
  simp [waveDeriv, HalfLog.Regular.kernel, HalfLog.Regular.scale, wave]

lemma waveDeriv_hasDerivAt (l : ℕ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    HasDerivAt (waveDeriv l z)
      (((1 / 2 + 2 * (l : ℝ) : ℝ) : ℂ) * waveDeriv l z x + 2 * waveDeriv (l + 1) z x) x := by
  have hexp : HasDerivAt (fun y : ℝ => (Real.exp (y / 2) : ℂ))
      (((1 / 2 : ℝ) : ℂ) * (Real.exp (x / 2) : ℂ)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have h2 := h1.exp.ofReal_comp
    convert h2 using 1
    push_cast
    ring
  have hpow : HasDerivAt (fun y : ℝ => HalfLog.Regular.scale z y ^ l)
      (2 * (l : ℂ) * HalfLog.Regular.scale z x ^ l) x :=
    HalfLog.Regular.scale_pow_deriv z x l
  have hker : HasDerivAt (fun y : ℝ => iteratedDeriv l HalfLog.Regular.kernel (HalfLog.Regular.scale z y))
      (iteratedDeriv (l + 1) HalfLog.Regular.kernel (HalfLog.Regular.scale z x) *
        (2 * HalfLog.Regular.scale z x)) x := by
    have hh := (HalfLog.Regular.kernel_analytic l (HalfLog.Regular.scale_pos hz x)).differentiableAt.hasDerivAt
    have hc := hh.comp x (HalfLog.Regular.scale_deriv z x)
    rwa [← iteratedDeriv_succ] at hc
  have hprod := hexp.fun_mul (hpow.fun_mul hker)
  refine hprod.congr_deriv ?_
  unfold waveDeriv
  rw [pow_succ]
  push_cast
  ring

lemma waveDeriv_bound (n l : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ∀ x : ℝ,
      ‖waveDeriv l z x‖ ≤ C * (‖z‖ / z.im) ^ l * (z.im ^ n)⁻¹ * Real.exp ((1 / 2 - 2 * (n : ℝ)) * x) := by
  obtain ⟨B, hB, hkb⟩ := HalfLog.Regular.kernel_deriv_bound n l hn
  refine ⟨B, hB, fun z hz x => ?_⟩
  unfold waveDeriv
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_pow]
  have hsc_im : (HalfLog.Regular.scale z x).im = z.im * Real.exp (2 * x) := HalfLog.Regular.scale_im z x
  have hsc_pos : 0 < (HalfLog.Regular.scale z x).im := HalfLog.Regular.scale_pos hz x
  have hsc_norm : ‖HalfLog.Regular.scale z x‖ = ‖z‖ * Real.exp (2 * x) := by
    unfold HalfLog.Regular.scale
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hker := hkb (HalfLog.Regular.scale z x) hsc_pos
  have hker_div : ‖iteratedDeriv l HalfLog.Regular.kernel (HalfLog.Regular.scale z x)‖ ≤
      B / (z.im * Real.exp (2 * x)) ^ (n + l) := by
    rw [le_div_iff₀ (by positivity)]
    rwa [← hsc_im]
  calc
    Real.exp (x / 2) * (‖HalfLog.Regular.scale z x‖ ^ l *
        ‖iteratedDeriv l HalfLog.Regular.kernel (HalfLog.Regular.scale z x)‖)
        ≤ Real.exp (x / 2) * ((‖z‖ * Real.exp (2 * x)) ^ l * (B / (z.im * Real.exp (2 * x)) ^ (n + l))) := by
          rw [hsc_norm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hker_div (by positivity)) (Real.exp_pos _).le
    _ = B * (‖z‖ / z.im) ^ l * (z.im ^ n)⁻¹ * Real.exp ((1 / 2 - 2 * (n : ℝ)) * x) := by
          rw [mul_pow, mul_pow, pow_add, pow_add, div_pow]
          have hexp1 : Real.exp (x / 2) * (Real.exp (2 * x) ^ n)⁻¹ = Real.exp ((1 / 2 - 2 * (n : ℝ)) * x) := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
            congr 1; ring
          have hne1 : z.im ^ n ≠ 0 := pow_ne_zero n hz.ne'
          have hne2 : z.im ^ l ≠ 0 := pow_ne_zero l hz.ne'
          have hne3 : Real.exp (2 * x) ^ l ≠ 0 := pow_ne_zero l (Real.exp_pos _).ne'
          have hne4 : Real.exp (2 * x) ^ n ≠ 0 := pow_ne_zero n (Real.exp_pos _).ne'
          rw [← hexp1]
          field_simp [hne1, hne2, hne3, hne4]

def K (τ z : ℂ) : ℂ :=
  (jacobiTheta τ ^ 3 / jacobiTheta z ^ 3) * (deriv hMod z / (π * Complex.I)) / (hMod τ - hMod z)

lemma deriv_hMod_period {z : ℂ} (hz : 0 < z.im) : deriv hMod (2 + z) = deriv hMod z := by
  have hev : (fun w : ℂ => hMod (2 + w)) =ᶠ[𝓝 z] hMod := by
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hMod_period hw
  have h1 : HasDerivAt (fun w : ℂ => hMod (2 + w)) (deriv hMod (2 + z)) z := by
    have hz2 : 0 < (2 + z).im := by simpa using hz
    have hlin : HasDerivAt (fun w : ℂ => (2 : ℂ) + w) 1 z := by simpa using (hasDerivAt_id z).const_add (2 : ℂ)
    simpa only [Function.comp_def, mul_one] using (hMod_diff hz2).hasDerivAt.comp z hlin
  exact (h1.congr_of_eventuallyEq hev.symm).deriv.symm

lemma deriv_hMod_S {z : ℂ} (hz : 0 < z.im) : deriv hMod (-1 / z) = z ^ 2 * deriv hMod z := by
  have hne : z ≠ 0 := HalfLog.Modular.nz hz
  have hinv_im : 0 < (-1 / z).im := by
    rw [neg_div, one_div z, Complex.neg_im, Complex.inv_im, ← neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hne)
  have hev : (fun w : ℂ => hMod (-1 / w)) =ᶠ[𝓝 z] hMod := by
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hMod_S hw
  have hinv_deriv : HasDerivAt (fun w : ℂ => (-1 : ℂ) / w) (1 / z ^ 2) z := by
    have h1 := hasDerivAt_inv hne
    have h2 : HasDerivAt (fun w : ℂ => (-1 : ℂ) * w⁻¹) (1 / z ^ 2) z := by
      convert h1.const_mul (-1 : ℂ) using 1
      ring
    simpa only [div_eq_mul_inv] using h2
  have hcomp : HasDerivAt (fun w : ℂ => hMod (-1 / w)) (deriv hMod (-1 / z) * (1 / z ^ 2)) z :=
    (hMod_diff hinv_im).hasDerivAt.comp z hinv_deriv
  have heq : deriv hMod (-1 / z) * (1 / z ^ 2) = deriv hMod z :=
    (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm
  calc
    deriv hMod (-1 / z) = z ^ 2 * (deriv hMod (-1 / z) * (1 / z ^ 2)) := by field_simp [hne]
    _ = z ^ 2 * deriv hMod z := by rw [heq]

lemma K_period_left {τ z : ℂ} (hτ : 0 < τ.im) : K (2 + τ) z = K τ z := by
  unfold K
  rw [jacobiTheta_two_add, hMod_period hτ]

lemma K_period_right {τ z : ℂ} (hz : 0 < z.im) : K τ (2 + z) = K τ z := by
  unfold K
  rw [jacobiTheta_two_add, deriv_hMod_period hz, hMod_period hz]

lemma K_S_right {τ z : ℂ} (hz : 0 < z.im) :
    K τ (-1 / z) = -HalfLog.Modular.factor z * K τ z := by
  unfold K
  rw [HalfLog.Modular.theta_S hz, deriv_hMod_S hz, hMod_S hz, mul_pow]
  have hfac_ne : HalfLog.Modular.factor z ≠ 0 := HalfLog.Modular.factor_ne hz
  have hsq : HalfLog.Modular.factor z ^ 2 = -Complex.I * z := HalfLog.Modular.factor_sq z
  have hratio : z ^ 2 / HalfLog.Modular.factor z ^ 3 = -HalfLog.Modular.factor z := by
    rw [div_eq_iff (pow_ne_zero 3 hfac_ne)]
    calc
      z ^ 2 = -((-Complex.I * z) ^ 2) := by
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            calc
              z ^ 2 = -(z ^ 2 * (Complex.I * Complex.I)) := by rw [hI2]; ring
              _ = -((-Complex.I * z) ^ 2) := by ring
      _ = -(HalfLog.Modular.factor z ^ 2) ^ 2 := by rw [hsq]
      _ = -HalfLog.Modular.factor z * HalfLog.Modular.factor z ^ 3 := by ring
  have h1 : jacobiTheta τ ^ 3 / (HalfLog.Modular.factor z ^ 3 * jacobiTheta z ^ 3) *
      (z ^ 2 * deriv hMod z / (π * Complex.I)) =
      (z ^ 2 / HalfLog.Modular.factor z ^ 3) *
        ((jacobiTheta τ ^ 3 / jacobiTheta z ^ 3) * (deriv hMod z / (π * Complex.I))) := by ring
  rw [h1, hratio]
  ring

def inFund (z : ℂ) : Prop := |z.re| ≤ 1 ∧ 1 ≤ ‖z‖ ∧ 0 < z.im

lemma inFund_cases {z : ℂ} (hz : inFund z) :
    3 / 4 ≤ z.im ∨ (z.im < 3 / 4 ∧ (|z.re - 1| ≤ z.im ∨ |z.re + 1| ≤ z.im)) := by
  by_cases hhi : 3 / 4 ≤ z.im
  · exact Or.inl hhi
  · push Not at hhi
    refine Or.inr ⟨hhi, ?_⟩
    have hnorm : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ zero_le_one hz.2.1 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    have hre_abs : 1 / 2 ≤ |z.re| := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ |z.re| ^ 2 := by rw [sq_abs]; nlinarith [hz.2.2]
      nlinarith [abs_nonneg z.re]
    have habs_le : |z.re| ≤ 1 := hz.1
    rcases le_total 0 z.re with hpos | hneg
    · left
      rw [abs_of_nonneg hpos] at hre_abs habs_le
      rw [abs_of_nonpos (by linarith)]
      nlinarith [hz.2.2]
    · right
      rw [abs_of_nonpos hneg] at hre_abs habs_le
      rw [abs_of_nonneg (by linarith)]
      nlinarith [hz.2.2]

lemma norm_sub_ge_of_opp_re {a b : ℂ} (ha_im : a.im = 0) (hopp : a.re * b.re ≤ 0) :
    ‖a‖ ≤ ‖a - b‖ ∧ ‖b‖ ≤ ‖a - b‖ ∧ ‖a‖ ^ (3 / 8 : ℝ) * ‖b‖ ^ (5 / 8 : ℝ) ≤ ‖a - b‖ := by
  have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ha_im]
    nlinarith
  have ha_le : ‖a‖ ≤ ‖a - b‖ := by
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg ‖b‖]
  have hb_le : ‖b‖ ≤ ‖a - b‖ := by
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg ‖a‖]
  refine ⟨ha_le, hb_le, ?_⟩
  have h1 : ‖a‖ ^ (3 / 8 : ℝ) ≤ ‖a - b‖ ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) ha_le (by norm_num)
  have h2 : ‖b‖ ^ (5 / 8 : ℝ) ≤ ‖a - b‖ ^ (5 / 8 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) hb_le (by norm_num)
  calc
    ‖a‖ ^ (3 / 8 : ℝ) * ‖b‖ ^ (5 / 8 : ℝ)
        ≤ ‖a - b‖ ^ (3 / 8 : ℝ) * ‖a - b‖ ^ (5 / 8 : ℝ) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ‖a - b‖ := by
          by_cases h0 : ‖a - b‖ = 0
          · simp [h0]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
            norm_num

lemma exp_neg_inv_le_pow (c : ℝ) (hc : 0 < c) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-c / u) ≤ (m.factorial : ℝ) * (u / c) ^ m := by
  have harg : 0 ≤ c / u := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := c / u) harg m
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpos : 0 < (c / u) ^ m / (m.factorial : ℝ) := by positivity
  rw [neg_div, Real.exp_neg]
  calc
    (Real.exp (c / u))⁻¹ ≤ ((c / u) ^ m / (m.factorial : ℝ))⁻¹ := inv_anti₀ hpos h1
    _ = (m.factorial : ℝ) * (u / c) ^ m := by
          rw [inv_div, div_pow, div_pow]
          field_simp [hc.ne', hu.ne']

lemma K_norm_eq (τ z : ℂ) :
    ‖K τ z‖ = (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) / ‖hMod τ - hMod z‖ := by
  unfold K
  rw [norm_div, norm_mul, norm_div, norm_pow, norm_pow, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]

lemma cone_shift_both {w : ℂ} (hw : 0 < w.im) (hca : |w.re - 1| ≤ w.im ∨ |w.re + 1| ≤ w.im) :
    ∃ v : ℂ, v.im = w.im ∧ |v.re| ≤ v.im ∧ ‖jacobiTheta w‖ = ‖jacobiTheta (1 + v)‖ ∧
      ‖hMod w‖ = ‖hMod (1 + v)‖ ∧ ‖deriv hMod w‖ = ‖deriv hMod (1 + v)‖ := by
  rcases hca with h1 | h2
  · refine ⟨w - 1, by simp, by simpa using h1, ?_, ?_, ?_⟩ <;>
      rw [show (1 : ℂ) + (w - 1) = w by ring]
  · refine ⟨w + 1, by simp, by simpa using h2, ?_, ?_, ?_⟩
    · rw [show (1 : ℂ) + (w + 1) = 2 + w by ring, jacobiTheta_two_add]
    · rw [show (1 : ℂ) + (w + 1) = 2 + w by ring, hMod_period hw]
    · rw [show (1 : ℂ) + (w + 1) = 2 + w by ring, deriv_hMod_period hw]

lemma factor_cone_lo {v : ℂ} (hv : 0 < v.im) (hvy : v.im ≤ 1) :
    v.im ≤ ‖HalfLog.Modular.factor v‖ := by
  apply (sq_le_sq₀ hv.le (norm_nonneg _)).mp
  rw [← norm_pow, HalfLog.Modular.factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact (pow_le_of_le_one hv.le hvy two_ne_zero).trans (Complex.im_le_norm _)

lemma factor_cone_hi {v : ℂ} (hv : 0 < v.im) (hvy : v.im ≤ 3 / 4) (hva : |v.re| ≤ v.im) :
    ‖HalfLog.Modular.factor v‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [← norm_pow, HalfLog.Modular.factor_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hnv : ‖v‖ ^ 2 ≤ 2 * v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsq : v.re * v.re ≤ v.im * v.im := by
      have h := sq_le_sq.mpr (hva.trans (le_abs_self _)); simpa [sq] using h
    nlinarith
  have hv_le : ‖v‖ ≤ 2 := by nlinarith [norm_nonneg v]
  nlinarith [norm_nonneg v]

lemma K_bound_high :
    ∃ C : ℝ, 0 < C ∧ ∀ z τ : ℂ, 3 / 4 ≤ z.im → (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
      ‖K τ z‖ ≤ C * ‖jacobiTheta τ‖ ^ 3 := by
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨Ch, hCh, hdh⟩ := deriv_hMod_high_bound
  refine ⟨64 * (Ch / (π * e₁)), by positivity, fun z τ hzhi him hopp => ?_⟩
  have hpi : 0 < π := Real.pi_pos
  have hsep := norm_sub_ge_of_opp_re him hopp
  have hthz : 1 / 4 ≤ ‖jacobiTheta z‖ := (theta_high_bounds (by linarith)).1
  have hhz : e₁ * Real.exp (π * z.im) ≤ ‖hMod z‖ := (hhigh z (by linarith)).1
  have hdhz : ‖deriv hMod z‖ ≤ Ch * Real.exp (π * z.im) := hdh z hzhi
  have hden_pos : 0 < ‖hMod τ - hMod z‖ := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hhz) hsep.2.1
  rw [K_norm_eq, div_eq_mul_inv (‖jacobiTheta τ‖ ^ 3), mul_div_assoc]
  have hstep1 : ‖deriv hMod z‖ / π / ‖hMod τ - hMod z‖ ≤ Ch / (π * e₁) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ‖deriv hMod z‖ * (π * e₁) ≤ Ch * Real.exp (π * z.im) * (π * e₁) :=
      mul_le_mul_of_nonneg_right hdhz (by positivity)
    have h2 : Ch * (π * (e₁ * Real.exp (π * z.im))) ≤ Ch * (π * ‖hMod τ - hMod z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hhz.trans hsep.2.1) hpi.le) hCh.le
    linarith
  have hstep2 : (‖jacobiTheta z‖ ^ 3)⁻¹ ≤ 64 := by
    have h3 : (1 / 64 : ℝ) ≤ ‖jacobiTheta z‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hthz 3; norm_num at this; exact this
    have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 64) h3
    norm_num at h4; exact h4
  calc
    ‖jacobiTheta τ‖ ^ 3 * (‖jacobiTheta z‖ ^ 3)⁻¹ * (‖deriv hMod z‖ / π / ‖hMod τ - hMod z‖)
        ≤ ‖jacobiTheta τ‖ ^ 3 * 64 * (Ch / (π * e₁)) := by
          have h1 : ‖jacobiTheta τ‖ ^ 3 * (‖jacobiTheta z‖ ^ 3)⁻¹ ≤ ‖jacobiTheta τ‖ ^ 3 * 64 :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
          exact mul_le_mul h1 hstep1 (by positivity) (by positivity)
    _ = 64 * (Ch / (π * e₁)) * ‖jacobiTheta τ‖ ^ 3 := by ring

lemma K_z_cone_factor :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ z : ℂ, inFund z → z.im < 3 / 4 →
      0 < ‖hMod z‖ ∧
      ‖deriv hMod z‖ / π / (‖jacobiTheta z‖ ^ 3 * ‖hMod z‖ ^ (5 / 8 : ℝ)) ≤ Cz * (z.im ^ 2)⁻¹ := by
  obtain ⟨a₁, _, _, _, d₁, _, ha₁, _, _, _, hd₁, _, hcone⟩ := hMod_cone_exact
  obtain ⟨Cc, hCc, hdc⟩ := deriv_hMod_cone_bound
  refine ⟨8 * Cc / (π * a₁ ^ 3 * d₁ ^ (5 / 8 : ℝ)), by positivity, fun z hz hzlo => ?_⟩
  have hpi : 0 < π := Real.pi_pos
  have hzca := ((inFund_cases hz).resolve_left (not_le.mpr hzlo)).2
  obtain ⟨vz, hvz_im, hvz_re, hthz_eq, hhz_eq, hdhz_eq⟩ := cone_shift_both hz.2.2 hzca
  have hvz_pos : 0 < vz.im := by rw [hvz_im]; exact hz.2.2
  have hvz_le : vz.im ≤ 3 / 4 := by rw [hvz_im]; linarith
  obtain ⟨⟨hthz_lo, _⟩, _, ⟨hhz_lo, _⟩⟩ := hcone vz hvz_pos (by linarith) hvz_re
  have hdhz_up := hdc vz hvz_pos hvz_le hvz_re
  have hfacz := factor_cone_hi hvz_pos hvz_le hvz_re
  have hthz_lo' : a₁ * Real.exp (-π * (-1 / vz).im / 4) / 2 ≤ ‖jacobiTheta z‖ := by
    rw [hthz_eq]
    exact (div_le_div_of_nonneg_left (by positivity)
      (norm_pos_iff.mpr (HalfLog.Modular.factor_ne hvz_pos)) hfacz).trans hthz_lo
  have hhz_pos : 0 < ‖hMod z‖ := by rw [hhz_eq]; exact lt_of_lt_of_le (by positivity) hhz_lo
  refine ⟨hhz_pos, ?_⟩
  have hth3 : a₁ ^ 3 * Real.exp (-3 * π * (-1 / vz).im / 4) / 8 ≤ ‖jacobiTheta z‖ ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hthz_lo' 3
    refine (le_of_eq ?_).trans h1
    rw [div_pow, mul_pow, ← Real.exp_nat_mul]
    have h2 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [h2]; congr 2; ring
  have hhz58 : d₁ ^ (5 / 8 : ℝ) * Real.exp (-5 * π * (-1 / vz).im / 4) ≤ ‖hMod z‖ ^ (5 / 8 : ℝ) := by
    rw [hhz_eq]
    have h1 := Real.rpow_le_rpow (by positivity) hhz_lo (by norm_num : (0 : ℝ) ≤ 5 / 8)
    refine (le_of_eq ?_).trans h1
    rw [Real.mul_rpow hd₁.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have hprod_lo : (a₁ ^ 3 * d₁ ^ (5 / 8 : ℝ) / 8) * Real.exp (-2 * π * (-1 / vz).im) ≤
      ‖jacobiTheta z‖ ^ 3 * ‖hMod z‖ ^ (5 / 8 : ℝ) := by
    have h1 := mul_le_mul hth3 hhz58 (by positivity) (by positivity)
    refine le_trans ?_ h1
    have hexp : Real.exp (-3 * π * (-1 / vz).im / 4) * Real.exp (-5 * π * (-1 / vz).im / 4) =
        Real.exp (-2 * π * (-1 / vz).im) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring_nf; exact le_rfl
  have hth3_pos : 0 < ‖jacobiTheta z‖ ^ 3 := lt_of_lt_of_le (by positivity) hth3
  have h58_pos : 0 < ‖hMod z‖ ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos hhz_pos _
  rw [div_div, div_le_iff₀ (by positivity)]
  rw [← hdhz_eq, hvz_im] at hdhz_up
  refine hdhz_up.trans ?_
  have hscale : Cc * (z.im ^ 2)⁻¹ * Real.exp (-2 * π * (-1 / vz).im) =
      (8 * Cc / (π * a₁ ^ 3 * d₁ ^ (5 / 8 : ℝ))) * (z.im ^ 2)⁻¹ *
        (π * ((a₁ ^ 3 * d₁ ^ (5 / 8 : ℝ) / 8) * Real.exp (-2 * π * (-1 / vz).im))) := by
    field_simp [hpi.ne', ha₁.ne', (Real.rpow_pos_of_pos hd₁ (5 / 8 : ℝ)).ne']
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_lo hpi.le) (by positivity)

lemma K_bound_cone_high :
    ∃ C : ℝ, 0 < C ∧ ∀ z τ : ℂ, inFund z → z.im < 3 / 4 → 1 ≤ τ.im →
      (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
      ‖K τ z‖ ≤ C * (z.im ^ 2)⁻¹ * Real.exp (-3 * π * τ.im / 8) := by
  obtain ⟨e₁, _, he₁, _, hhigh⟩ := hMod_high_exact
  obtain ⟨Cz, hCz, hzfac⟩ := K_z_cone_factor
  refine ⟨(8 / e₁ ^ (3 / 8 : ℝ)) * Cz, by positivity, fun z τ hz hzlo hτhi him hopp => ?_⟩
  obtain ⟨hhz_pos, hzf⟩ := hzfac z hz hzlo
  have hsep := norm_sub_ge_of_opp_re him hopp
  have hthτ_up : ‖jacobiTheta τ‖ ≤ 2 := (theta_high_bounds (by linarith)).2
  have hhτ_lo : e₁ * Real.exp (π * τ.im) ≤ ‖hMod τ‖ := (hhigh τ (by linarith)).1
  have hhτ_pos : 0 < ‖hMod τ‖ := lt_of_lt_of_le (by positivity) hhτ_lo
  have hτf : ‖jacobiTheta τ‖ ^ 3 / ‖hMod τ‖ ^ (3 / 8 : ℝ) ≤
      (8 / e₁ ^ (3 / 8 : ℝ)) * Real.exp (-3 * π * τ.im / 8) := by
    have hth3 : ‖jacobiTheta τ‖ ^ 3 ≤ 8 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hthτ_up 3; norm_num at this; exact this
    have hh38 : e₁ ^ (3 / 8 : ℝ) * Real.exp (3 * π * τ.im / 8) ≤ ‖hMod τ‖ ^ (3 / 8 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hhτ_lo (by norm_num : (0 : ℝ) ≤ 3 / 8)
      refine (le_of_eq ?_).trans h1
      rw [Real.mul_rpow he₁.le (Real.exp_pos _).le, ← Real.exp_mul]
      exact congrArg (fun u => e₁ ^ (3 / 8 : ℝ) * Real.exp u) (by ring)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hhτ_pos _)]
    have h8eq : (8 : ℝ) = (8 / e₁ ^ (3 / 8 : ℝ)) * Real.exp (-3 * π * τ.im / 8) *
        (e₁ ^ (3 / 8 : ℝ) * Real.exp (3 * π * τ.im / 8)) := by
      have hexp : Real.exp (-3 * π * τ.im / 8) * Real.exp (3 * π * τ.im / 8) = 1 := by
        rw [← Real.exp_add, show -3 * π * τ.im / 8 + 3 * π * τ.im / 8 = 0 by ring, Real.exp_zero]
      have hne : e₁ ^ (3 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos he₁ _).ne'
      calc
        (8 : ℝ) = 8 * (Real.exp (-3 * π * τ.im / 8) * Real.exp (3 * π * τ.im / 8)) := by rw [hexp, mul_one]
        _ = (8 / e₁ ^ (3 / 8 : ℝ)) * Real.exp (-3 * π * τ.im / 8) *
              (e₁ ^ (3 / 8 : ℝ) * Real.exp (3 * π * τ.im / 8)) := by field_simp [hne]
    rw [h8eq] at hth3
    exact hth3.trans (mul_le_mul_of_nonneg_left hh38 (by positivity))
  rw [K_norm_eq]
  have hsplit : (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) / ‖hMod τ - hMod z‖ ≤
      (‖jacobiTheta τ‖ ^ 3 / ‖hMod τ‖ ^ (3 / 8 : ℝ)) *
        (‖deriv hMod z‖ / π / (‖jacobiTheta z‖ ^ 3 * ‖hMod z‖ ^ (5 / 8 : ℝ))) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π))
      (mul_pos (Real.rpow_pos_of_pos hhτ_pos _) (Real.rpow_pos_of_pos hhz_pos _)) hsep.2.2
    refine h1.trans_eq ?_; ring
  calc
    (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) / ‖hMod τ - hMod z‖
        ≤ ((8 / e₁ ^ (3 / 8 : ℝ)) * Real.exp (-3 * π * τ.im / 8)) * (Cz * (z.im ^ 2)⁻¹) :=
          hsplit.trans (mul_le_mul hτf hzf (by positivity) (by positivity))
    _ = (8 / e₁ ^ (3 / 8 : ℝ)) * Cz * (z.im ^ 2)⁻¹ * Real.exp (-3 * π * τ.im / 8) := by ring

lemma K_bound_cone_cone :
    ∃ C : ℝ, 0 < C ∧ ∀ z τ : ℂ, inFund z → z.im < 3 / 4 → 0 < τ.im → τ.im ≤ 1 →
      (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
      (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
      ‖K τ z‖ ≤ C * (z.im ^ 2)⁻¹ * (τ.im ^ 3)⁻¹ := by
  obtain ⟨_, a₂, _, _, d₁, _, _, ha₂, _, _, hd₁, _, hcone⟩ := hMod_cone_exact
  obtain ⟨Cz, hCz, hzfac⟩ := K_z_cone_factor
  refine ⟨(a₂ ^ 3 / d₁ ^ (3 / 8 : ℝ)) * Cz, by positivity, fun z τ hz hzlo hτ hτle1 hτca him hopp => ?_⟩
  obtain ⟨hhz_pos, hzf⟩ := hzfac z hz hzlo
  have hsep := norm_sub_ge_of_opp_re him hopp
  obtain ⟨vτ, hvτ_im, hvτ_re, hthτ_eq, hhτ_eq, _⟩ := cone_shift_both hτ hτca
  have hvτ_pos : 0 < vτ.im := by rw [hvτ_im]; exact hτ
  have hvτ_le : vτ.im ≤ 1 := by rw [hvτ_im]; exact hτle1
  obtain ⟨⟨_, hthτ_up⟩, _, ⟨hhτ_lo, _⟩⟩ := hcone vτ hvτ_pos hvτ_le hvτ_re
  have hthτ_up' : ‖jacobiTheta τ‖ ≤ a₂ * Real.exp (-π * (-1 / vτ).im / 4) / τ.im := by
    rw [hthτ_eq, ← hvτ_im]
    exact hthτ_up.trans (div_le_div_of_nonneg_left (by positivity) hvτ_pos (factor_cone_lo hvτ_pos hvτ_le))
  have hhτ_pos : 0 < ‖hMod τ‖ := by rw [hhτ_eq]; exact lt_of_lt_of_le (by positivity) hhτ_lo
  have hτf : ‖jacobiTheta τ‖ ^ 3 / ‖hMod τ‖ ^ (3 / 8 : ℝ) ≤
      (a₂ ^ 3 / d₁ ^ (3 / 8 : ℝ)) * (τ.im ^ 3)⁻¹ := by
    have hth3 : ‖jacobiTheta τ‖ ^ 3 ≤ a₂ ^ 3 * Real.exp (-3 * π * (-1 / vτ).im / 4) * (τ.im ^ 3)⁻¹ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hthτ_up' 3
      refine h1.trans_eq ?_
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv]
      have hexp : Real.exp ((3 : ℕ) * (-π * (-1 / vτ).im / 4)) = Real.exp (-3 * π * (-1 / vτ).im / 4) :=
        congrArg Real.exp (by push_cast; ring)
      rw [hexp]
    have hh38 : d₁ ^ (3 / 8 : ℝ) * Real.exp (-3 * π * (-1 / vτ).im / 4) ≤ ‖hMod τ‖ ^ (3 / 8 : ℝ) := by
      rw [hhτ_eq]
      have h1 := Real.rpow_le_rpow (by positivity) hhτ_lo (by norm_num : (0 : ℝ) ≤ 3 / 8)
      refine (le_of_eq ?_).trans h1
      rw [Real.mul_rpow hd₁.le (Real.exp_pos _).le, ← Real.exp_mul]
      exact congrArg (fun u => d₁ ^ (3 / 8 : ℝ) * Real.exp u) (by ring)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hhτ_pos _)]
    refine hth3.trans ?_
    have hscale : a₂ ^ 3 * Real.exp (-3 * π * (-1 / vτ).im / 4) * (τ.im ^ 3)⁻¹ =
        (a₂ ^ 3 / d₁ ^ (3 / 8 : ℝ)) * (τ.im ^ 3)⁻¹ *
          (d₁ ^ (3 / 8 : ℝ) * Real.exp (-3 * π * (-1 / vτ).im / 4)) := by
      field_simp [(Real.rpow_pos_of_pos hd₁ (3 / 8 : ℝ)).ne']
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hh38 (by positivity)
  rw [K_norm_eq]
  have hsplit : (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) / ‖hMod τ - hMod z‖ ≤
      (‖jacobiTheta τ‖ ^ 3 / ‖hMod τ‖ ^ (3 / 8 : ℝ)) *
        (‖deriv hMod z‖ / π / (‖jacobiTheta z‖ ^ 3 * ‖hMod z‖ ^ (5 / 8 : ℝ))) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π))
      (mul_pos (Real.rpow_pos_of_pos hhτ_pos _) (Real.rpow_pos_of_pos hhz_pos _)) hsep.2.2
    refine h1.trans_eq ?_; ring
  calc
    (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π) / ‖hMod τ - hMod z‖
        ≤ ((a₂ ^ 3 / d₁ ^ (3 / 8 : ℝ)) * (τ.im ^ 3)⁻¹) * (Cz * (z.im ^ 2)⁻¹) :=
          hsplit.trans (mul_le_mul hτf hzf (by positivity) (by positivity))
    _ = (a₂ ^ 3 / d₁ ^ (3 / 8 : ℝ)) * Cz * (z.im ^ 2)⁻¹ * (τ.im ^ 3)⁻¹ := by ring

lemma exp_cone_small_diff {z τ vz vτ : ℂ} (hz : 0 < z.im) (hτ : 0 < τ.im) (hτsm : τ.im ≤ z.im / 4)
    (hYz_hi : (-1 / vz).im ≤ 1 / z.im) (hYτ_lo : 1 / (2 * τ.im) ≤ (-1 / vτ).im) :
    Real.exp (-3 * π * (-1 / vτ).im / 4) ≤
      Real.exp (-3 * π / (16 * τ.im)) * Real.exp (-3 * π * (-1 / vz).im / 4) := by
  have hpi : 0 < π := Real.pi_pos
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 3 * π / (4 * z.im) ≤ 3 * π / (16 * τ.im) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 3 * π * (-1 / vz).im / 4 ≤ 3 * π / (4 * z.im) := by
    have := mul_le_mul_of_nonneg_left hYz_hi (by positivity : (0 : ℝ) ≤ 3 * π / 4)
    have e1 : 3 * π / 4 * (-1 / vz).im = 3 * π * (-1 / vz).im / 4 := by ring
    have e2 : 3 * π / 4 * (1 / z.im) = 3 * π / (4 * z.im) := by ring
    linarith
  have h3 : 3 * π / (8 * τ.im) ≤ 3 * π * (-1 / vτ).im / 4 := by
    have := mul_le_mul_of_nonneg_left hYτ_lo (by positivity : (0 : ℝ) ≤ 3 * π / 4)
    have e1 : 3 * π / 4 * (1 / (2 * τ.im)) = 3 * π / (8 * τ.im) := by ring
    have e2 : 3 * π / 4 * (-1 / vτ).im = 3 * π * (-1 / vτ).im / 4 := by ring
    linarith
  have h4 : 3 * π / (16 * τ.im) + 3 * π / (16 * τ.im) = 3 * π / (8 * τ.im) := by ring
  have hn1 : -3 * π / (16 * τ.im) = -(3 * π / (16 * τ.im)) := by ring
  have hn2 : -3 * π * (-1 / vz).im / 4 = -(3 * π * (-1 / vz).im / 4) := by ring
  have hn3 : -3 * π * (-1 / vτ).im / 4 = -(3 * π * (-1 / vτ).im / 4) := by ring
  linarith

lemma K_bound_cone_small :
    ∃ C : ℝ, 0 < C ∧ ∀ z τ : ℂ, inFund z → z.im < 3 / 4 → 0 < τ.im → τ.im ≤ z.im / 4 →
      (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
      (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
      ‖K τ z‖ ≤ C * (z.im ^ 2)⁻¹ * (τ.im ^ 3)⁻¹ * Real.exp (-3 * π / (16 * τ.im)) := by
  obtain ⟨a₁, a₂, _, _, d₁, _, ha₁, ha₂, _, _, hd₁, _, hcone⟩ := hMod_cone_exact
  obtain ⟨Cc, hCc, hdc⟩ := deriv_hMod_cone_bound
  refine ⟨a₂ ^ 3 * (8 * Cc / (π * a₁ ^ 3 * d₁)), by positivity, fun z τ hz hzlo hτ hτsm hτca him hopp => ?_⟩
  have hpi : 0 < π := Real.pi_pos
  have hsep := norm_sub_ge_of_opp_re him hopp
  have hzca := ((inFund_cases hz).resolve_left (not_le.mpr hzlo)).2
  obtain ⟨vz, hvz_im, hvz_re, hthz_eq, hhz_eq, hdhz_eq⟩ := cone_shift_both hz.2.2 hzca
  obtain ⟨vτ, hvτ_im, hvτ_re, hthτ_eq, _, _⟩ := cone_shift_both hτ hτca
  have hvz_pos : 0 < vz.im := by rw [hvz_im]; exact hz.2.2
  have hvz_le : vz.im ≤ 3 / 4 := by rw [hvz_im]; linarith
  have hvτ_pos : 0 < vτ.im := by rw [hvτ_im]; exact hτ
  have hvτ_le : vτ.im ≤ 1 := by rw [hvτ_im]; linarith
  obtain ⟨⟨hthz_lo, _⟩, _, ⟨hhz_lo, _⟩⟩ := hcone vz hvz_pos (by linarith) hvz_re
  obtain ⟨⟨_, hthτ_up⟩, _, _⟩ := hcone vτ hvτ_pos hvτ_le hvτ_re
  have hdhz_up := hdc vz hvz_pos hvz_le hvz_re
  have hthz_lo' : a₁ * Real.exp (-π * (-1 / vz).im / 4) / 2 ≤ ‖jacobiTheta z‖ := by
    rw [hthz_eq]
    exact (div_le_div_of_nonneg_left (by positivity)
      (norm_pos_iff.mpr (HalfLog.Modular.factor_ne hvz_pos)) (factor_cone_hi hvz_pos hvz_le hvz_re)).trans hthz_lo
  have hthτ_up' : ‖jacobiTheta τ‖ ≤ a₂ * Real.exp (-π * (-1 / vτ).im / 4) / τ.im := by
    rw [hthτ_eq, ← hvτ_im]
    exact hthτ_up.trans (div_le_div_of_nonneg_left (by positivity) hvτ_pos (factor_cone_lo hvτ_pos hvτ_le))
  have hth3z : a₁ ^ 3 * Real.exp (-3 * π * (-1 / vz).im / 4) / 8 ≤ ‖jacobiTheta z‖ ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hthz_lo' 3
    refine (le_of_eq ?_).trans h1
    rw [div_pow, mul_pow, ← Real.exp_nat_mul]
    have h2 : (2 : ℝ) ^ 3 = 8 := by norm_num
    have hexp : Real.exp ((3 : ℕ) * (-π * (-1 / vz).im / 4)) = Real.exp (-3 * π * (-1 / vz).im / 4) :=
      congrArg Real.exp (by push_cast; ring)
    rw [h2, hexp]
  have hth3τ : ‖jacobiTheta τ‖ ^ 3 ≤ a₂ ^ 3 * Real.exp (-3 * π * (-1 / vτ).im / 4) * (τ.im ^ 3)⁻¹ := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hthτ_up' 3
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv]
    have hexp : Real.exp ((3 : ℕ) * (-π * (-1 / vτ).im / 4)) = Real.exp (-3 * π * (-1 / vτ).im / 4) :=
      congrArg Real.exp (by push_cast; ring)
    rw [hexp]
  have hhz_lo' : d₁ * Real.exp (-2 * π * (-1 / vz).im) ≤ ‖hMod τ - hMod z‖ := by
    rw [← hhz_eq] at hhz_lo; exact hhz_lo.trans hsep.2.1
  have hratio_d : ‖deriv hMod z‖ / π / ‖hMod τ - hMod z‖ ≤ (Cc / (π * d₁)) * (z.im ^ 2)⁻¹ := by
    have hden_pos : 0 < ‖hMod τ - hMod z‖ := lt_of_lt_of_le (by positivity) hhz_lo'
    rw [div_div, div_le_iff₀ (by positivity)]
    rw [← hdhz_eq, hvz_im] at hdhz_up
    refine hdhz_up.trans ?_
    have hscale : Cc * (z.im ^ 2)⁻¹ * Real.exp (-2 * π * (-1 / vz).im) =
        (Cc / (π * d₁)) * (z.im ^ 2)⁻¹ * (π * (d₁ * Real.exp (-2 * π * (-1 / vz).im))) := by
      field_simp [hpi.ne', hd₁.ne']
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhz_lo' hpi.le) (by positivity)
  have hratio_th : ‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3 ≤
      (8 * a₂ ^ 3 / a₁ ^ 3) * (τ.im ^ 3)⁻¹ * Real.exp (-3 * π / (16 * τ.im)) := by
    have hYz_hi : (-1 / vz).im ≤ 1 / z.im := by rw [← hvz_im]; exact (cone_inv_im hvz_pos hvz_re).2
    have hYτ_lo : 1 / (2 * τ.im) ≤ (-1 / vτ).im := by rw [← hvτ_im]; exact (cone_inv_im hvτ_pos hvτ_re).1
    have hexp_diff := exp_cone_small_diff hz.2.2 hτ hτsm hYz_hi hYτ_lo
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hth3z)]
    refine hth3τ.trans ?_
    have hmul : a₂ ^ 3 * Real.exp (-3 * π * (-1 / vτ).im / 4) * (τ.im ^ 3)⁻¹ ≤
        a₂ ^ 3 * (Real.exp (-3 * π / (16 * τ.im)) * Real.exp (-3 * π * (-1 / vz).im / 4)) * (τ.im ^ 3)⁻¹ := by
      gcongr
    refine hmul.trans ?_
    have hscale : a₂ ^ 3 * (Real.exp (-3 * π / (16 * τ.im)) * Real.exp (-3 * π * (-1 / vz).im / 4)) * (τ.im ^ 3)⁻¹ =
        (8 * a₂ ^ 3 / a₁ ^ 3) * (τ.im ^ 3)⁻¹ * Real.exp (-3 * π / (16 * τ.im)) *
          (a₁ ^ 3 * Real.exp (-3 * π * (-1 / vz).im / 4) / 8) := by
      have ha3 : a₁ ^ 3 ≠ 0 := pow_ne_zero 3 ha₁.ne'
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
      rw [eq_div_iff ha3]
      ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hth3z (by positivity)
  rw [K_norm_eq, mul_div_assoc]
  calc
    (‖jacobiTheta τ‖ ^ 3 / ‖jacobiTheta z‖ ^ 3) * (‖deriv hMod z‖ / π / ‖hMod τ - hMod z‖)
        ≤ ((8 * a₂ ^ 3 / a₁ ^ 3) * (τ.im ^ 3)⁻¹ * Real.exp (-3 * π / (16 * τ.im))) *
            ((Cc / (π * d₁)) * (z.im ^ 2)⁻¹) :=
          mul_le_mul hratio_th hratio_d (by positivity) (by positivity)
    _ = a₂ ^ 3 * (8 * Cc / (π * a₁ ^ 3 * d₁)) * (z.im ^ 2)⁻¹ * (τ.im ^ 3)⁻¹ *
          Real.exp (-3 * π / (16 * τ.im)) := by ring

lemma K_bound_general :
    ∃ C : ℝ, 0 < C ∧
      (∀ z τ : ℂ, inFund z → 0 < τ.im → (hMod τ).im = 0 → (hMod τ).re * (hMod z).re ≤ 0 →
        (3 / 4 ≤ z.im → ‖K τ z‖ ≤ C * ‖jacobiTheta τ‖ ^ 3) ∧
        (z.im < 3 / 4 → 1 ≤ τ.im → ‖K τ z‖ ≤ C * (z.im ^ 2)⁻¹ * Real.exp (-3 * π * τ.im / 8)) ∧
        (z.im < 3 / 4 → τ.im ≤ 1 → (|τ.re - 1| ≤ τ.im ∨ |τ.re + 1| ≤ τ.im) →
          ‖K τ z‖ ≤ C * (z.im ^ 2)⁻¹ * (τ.im ^ 3)⁻¹ ∧
          (τ.im ≤ z.im / 4 → ‖K τ z‖ ≤ C * (z.im ^ 2)⁻¹ * (τ.im ^ 3)⁻¹ * Real.exp (-3 * π / (16 * τ.im))))) := by
  obtain ⟨C1, hC1, hb1⟩ := K_bound_high
  obtain ⟨C2, hC2, hb2⟩ := K_bound_cone_high
  obtain ⟨C3, hC3, hb3⟩ := K_bound_cone_cone
  obtain ⟨C4, hC4, hb4⟩ := K_bound_cone_small
  let C : ℝ := max (max C1 C2) (max C3 C4)
  refine ⟨C, by positivity, fun z τ hz hτ him hopp => ⟨?_, ?_, ?_⟩⟩
  · intro hhi
    exact (hb1 z τ hhi him hopp).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C1 C2).trans (le_max_left _ _)) (by positivity))
  · intro hlo hτhi
    exact (hb2 z τ hz hlo hτhi him hopp).trans (by
      have hle : C2 ≤ C := (le_max_right C1 C2).trans (le_max_left _ _)
      gcongr)
  · intro hlo hτle hca
    refine ⟨(hb3 z τ hz hlo hτ hτle hca him hopp).trans (by
      have hle : C3 ≤ C := (le_max_left C3 C4).trans (le_max_right _ _)
      gcongr), fun hsm => (hb4 z τ hz hlo hτ hsm hca him hopp).trans (by
      have hle : C4 ≤ C := (le_max_right C3 C4).trans (le_max_right _ _)
      gcongr)⟩

lemma rect_boundary_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) hf
  simpa only [smul_eq_mul] using h

end Ux01Proof
