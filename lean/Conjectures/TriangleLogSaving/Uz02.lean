import Mathlib
import Conjectures.TriangleLogSaving.Zd04
import Conjectures.TriangleLogSaving.Ze02

noncomputable section

namespace Uz02Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog
open scoped Classical Real FourierTransform

/-! ### Core definitions aligned with Uz02 -/

def mom (j : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, x ^ (2 * j) * f x

def pos (f : ℝ → ℝ) : Prop := ker f ∧ (∀ x : ℝ, 0 < f x) ∧ mom 0 f = 1

def away (M : Finset ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = 0

def basisProp (W : (ℝ → ℝ) → Prop) (d : ℕ) : Prop :=
  ∃ b : Fin d → (ℝ → ℝ), LinearIndependent ℝ b ∧
    ∀ h : ℝ → ℝ, W h ↔ h ∈ Submodule.span ℝ (Set.range b)

def read (t : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, Real.cosh (t * x) * f x

def distM (M : Finset ℕ) (f : ℝ → ℝ) (a : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑ n ∈ M, (f (node n) - a n) ^ 2)

/-! ### Part 1: Vector space structure on ker, uniqueness from Ze02, and finite-dimensionality of W -/

lemma ker_zero : ker (0 : ℝ → ℝ) := by
  obtain ⟨b, hb, _⟩ := HalfLog.positive_kernel
  have h := HalfLog.Collision.scale hb 0
  have heq : (fun x : ℝ => (0 : ℝ) * b x) = (0 : ℝ → ℝ) := by ext x; simp
  rwa [heq] at h

lemma ker_add {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) : ker (f + g) :=
  HalfLog.Collision.add hf hg

lemma ker_smul {f : ℝ → ℝ} (a : ℝ) (hf : ker f) : ker (a • f) :=
  HalfLog.Collision.scale hf a

lemma ker_neg {f : ℝ → ℝ} (hf : ker f) : ker (-f) := by
  have h := ker_smul (-1 : ℝ) hf
  have heq : (-1 : ℝ) • f = -f := by ext x; simp
  rwa [heq] at h

lemma ker_sub {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) : ker (f - g) := by
  rw [sub_eq_add_neg]
  exact ker_add hf (ker_neg hg)

lemma mom_zero_fun (j : ℕ) : mom j (0 : ℝ → ℝ) = 0 := by
  simp [mom]

lemma mom_add {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) (j : ℕ) :
    mom j (f + g) = mom j f + mom j g :=
  HalfLog.Collision.moment_add hf hg j

lemma mom_smul (a : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    mom j (a • f) = a * mom j f :=
  HalfLog.Collision.moment_scale f a j

lemma mom_sub {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) (j : ℕ) :
    mom j (f - g) = mom j f - mom j g := by
  have h1 : f - g = f + (-1 : ℝ) • g := by ext x; simp [sub_eq_add_neg]
  rw [h1, mom_add hf (ker_smul (-1) hg), mom_smul]
  ring

lemma ker_unique_of_nodes {f : ℝ → ℝ} (hf : ker f)
    (hz : ∀ n : ℕ, 1 ≤ n → f (node n) = 0) : f = 0 := by
  obtain ⟨α, C, hα, hC, hze⟩ := Conjectures.TriangleLogSaving.Ze02
  obtain ⟨C0, hC0, hb0⟩ := hf.2.1.2 0
  obtain ⟨C1, hC1, hb1⟩ := hf.2.1.2 1
  obtain ⟨C2, hC2, hb2⟩ := hf.2.1.2 2
  let B : ℝ := max C0 (max C1 C2)
  have hB : 0 < B := lt_of_lt_of_le hC0 (le_max_left _ _)
  let g : ℝ → ℝ := B⁻¹ • f
  have hg : ker g := ker_smul B⁻¹ hf
  have hg_bd : ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j g x| ≤ Real.exp (-|x|) := by
    intro j hj x
    have hmul : iteratedDeriv j g x = B⁻¹ * iteratedDeriv j f x := by
      change iteratedDeriv j (fun y => B⁻¹ * f y) x = _
      rw [iteratedDeriv_const_mul_field]
    rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hB)]
    have hCj : |iteratedDeriv j f x| ≤ B * Real.exp (-|x|) := by
      interval_cases j
      · exact (hb0 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · exact (hb1 x).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
      · exact (hb2 x).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    calc
      B⁻¹ * |iteratedDeriv j f x| ≤ B⁻¹ * (B * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left hCj (inv_pos.mpr hB).le
      _ = Real.exp (-|x|) := by field_simp [hB.ne']
  have hsmall : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∫ x : ℝ, |g x|) ≤ C * δ ^ α := by
    intro δ hδ hδ1
    refine hze δ hδ hδ1 g hg hg_bd fun n hn => ?_
    change |B⁻¹ * f (node n)| ≤ δ
    rw [hz n hn, mul_zero, abs_zero]
    exact hδ.le
  have hint_abs : Integrable (fun x : ℝ => |g x|) := (HalfLog.Collision.integrable hg).abs
  have hcont_abs : Continuous (fun x : ℝ => |g x|) := (hg.2.1.1 0).continuous.abs
  have hint0 : (∫ x : ℝ, |g x|) = 0 := by
    by_contra hne
    have hnn : 0 ≤ ∫ x : ℝ, |g x| := integral_nonneg fun x => abs_nonneg _
    have hpos : 0 < ∫ x : ℝ, |g x| := lt_of_le_of_ne hnn (Ne.symm hne)
    set I := ∫ x : ℝ, |g x|
    let t : ℝ := (I / (2 * C)) ^ α⁻¹
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hpos (by positivity)) _
    let δ : ℝ := min 1 t
    have hδ_pos : 0 < δ := lt_min zero_lt_one ht_pos
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_let : δ ≤ t := min_le_right _ _
    have hpow : δ ^ α ≤ I / (2 * C) := by
      calc
        δ ^ α ≤ t ^ α := Real.rpow_le_rpow hδ_pos.le hδ_let hα.le
        _ = I / (2 * C) := Real.rpow_inv_rpow (div_pos hpos (by positivity)).le hα.ne'
    have h1 := hsmall δ hδ_pos hδ_le1
    have h2 : C * δ ^ α ≤ C * (I / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC.le
    have h3 : C * (I / (2 * C)) = I / 2 := by field_simp [hC.ne']
    linarith
  ext x
  by_contra hfx
  have hgx : |g x| ≠ 0 := by
    rw [abs_ne_zero]
    exact mul_ne_zero (inv_pos.mpr hB).ne' hfx
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hcont_abs hint_abs
    (fun y => abs_nonneg _) hgx
  linarith

def subW (M : Finset ℕ) (r : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {f | ker f ∧ away M f ∧ ∀ j : ℕ, j ≤ r → mom j f = 0} (by
        rintro f g ⟨hf, haf, hmf⟩ ⟨hg, hag, hmg⟩
        refine ⟨ker_add hf hg, fun n hn hnm => ?_, fun j hj => ?_⟩
        · change f (node n) + g (node n) = 0
          rw [haf n hn hnm, hag n hn hnm, add_zero]
        · rw [mom_add hf hg j, hmf j hj, hmg j hj, add_zero]))
      ⟨ker_zero, fun _ _ _ => rfl, fun j _ => mom_zero_fun j⟩)
    (by
      rintro a f ⟨hf, haf, hmf⟩
      refine ⟨ker_smul a hf, fun n hn hnm => ?_, fun j hj => ?_⟩
      · change a * f (node n) = 0
        rw [haf n hn hnm, mul_zero]
      · rw [mom_smul, hmf j hj, mul_zero])

def evalM (M : Finset ℕ) (r : ℕ) : subW M r →ₗ[ℝ] (M → ℝ) where
  toFun h k := h.1 (node k.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalM_injective (M : Finset ℕ) (r : ℕ) : Function.Injective (evalM M r) := by
  intro h₁ h₂ heq
  apply Subtype.ext
  have hsub : ker (h₁.1 - h₂.1) := ker_sub h₁.2.1 h₂.2.1
  have hz : ∀ n : ℕ, 1 ≤ n → (h₁.1 - h₂.1) (node n) = 0 := by
    intro n hn
    change h₁.1 (node n) - h₂.1 (node n) = 0
    by_cases hnm : n ∈ M
    · have hk := congrFun heq ⟨n, hnm⟩
      dsimp only [evalM, LinearMap.coe_mk, AddHom.coe_mk] at hk
      linarith
    · rw [h₁.2.2.1 n hn hnm, h₂.2.2.1 n hn hnm, sub_self]
  exact sub_eq_zero.mp (ker_unique_of_nodes hsub hz)

lemma finiteDimensional_subW (M : Finset ℕ) (r : ℕ) : FiniteDimensional ℝ (subW M r) :=
  FiniteDimensional.of_injective (evalM M r) (evalM_injective M r)

lemma finrank_subW_pos {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n) {r : ℕ}
    (hcard : r + 2 ≤ M.card) : 0 < Module.finrank ℝ (subW M r) := by
  have : FiniteDimensional ℝ (subW M r) := finiteDimensional_subW M r
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hcard
  have hM'pos : ∀ n ∈ M', 1 ≤ n := fun n hn => hM n (hM'sub hn)
  choose F hF hdiag hoff using fun i : M' => HalfLog.single_node i.1 (hM'pos i.1 i.2)
  obtain ⟨w, hw, hmom, hout, k, hk, hwk⟩ :=
    HalfLog.Collision.perturbation hM'card hM'pos F hF hdiag hoff
  have hwW : w ∈ subW M r :=
    ⟨hw, fun n hn hnm => hout n hn (fun h => hnm (hM'sub h)), hmom⟩
  have hw_ne : (⟨w, hwW⟩ : subW M r) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : subW M r => u.1 (node k)) h0
    exact hwk h1
  have : Nontrivial (subW M r) := ⟨⟨⟨w, hwW⟩, 0, hw_ne⟩⟩
  exact Module.finrank_pos

/-! ### Part 2: Moment injectivity on ker, existence of q, and canonical echelon basis -/

lemma convex_band : Convex ℝ GridStability.band := by
  intro x hx y hy a b ha hb hab
  change |((a • x + b • y).re - 1 / 2)| < 1
  change |x.re - 1 / 2| < 1 at hx
  change |y.re - 1 / 2| < 1 at hy
  have hre : (a • x + b • y).re - 1 / 2 = a * (x.re - 1 / 2) + b * (y.re - 1 / 2) := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  rw [hre]
  calc
    |a * (x.re - 1 / 2) + b * (y.re - 1 / 2)|
      ≤ |a * (x.re - 1 / 2)| + |b * (y.re - 1 / 2)| := abs_add_le _ _
    _ = a * |x.re - 1 / 2| + b * |y.re - 1 / 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · have h1 := mul_lt_mul_of_pos_left hx ha'
          have h2 := mul_le_mul_of_nonneg_left hy.le hb
          linarith
    _ = 1 := by linarith

lemma odd_moment_zero {h : ℝ → ℝ} (hsym : sym h) (m : ℕ) :
    (∫ x : ℝ, (x : ℂ) ^ (2 * m + 1) * (h x : ℂ)) = 0 := by
  let F : ℝ → ℂ := fun x => (x : ℂ) ^ (2 * m + 1) * (h x : ℂ)
  have hneg : ∀ x : ℝ, F (-x) = -F x := by
    intro x
    dsimp only [F]
    rw [hsym x, Complex.ofReal_neg, Odd.neg_pow ⟨m, rfl⟩, neg_mul]
  have hcomp : (∫ x : ℝ, F (-x)) = ∫ x : ℝ, F x := by
    have h := Measure.integral_comp_mul_left F (-1 : ℝ)
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using h
  have heq : (∫ x : ℝ, F x) = -(∫ x : ℝ, F x) := by
    calc
      (∫ x : ℝ, F x) = ∫ x : ℝ, F (-x) := hcomp.symm
      _ = ∫ x : ℝ, -F x := integral_congr_ae (ae_of_all _ hneg)
      _ = -(∫ x : ℝ, F x) := integral_neg F
  have h2 : (2 : ℂ) * (∫ x : ℝ, F x) = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma ker_eq_zero_of_all_mom_zero {h : ℝ → ℝ} (hh : ker h)
    (hm : ∀ j : ℕ, mom j h = 0) : h = 0 := by
  obtain ⟨hana, hderiv⟩ := GridStability.band_transform hh
  have hhalf : (1 / 2 : ℂ) ∈ GridStability.band := by
    change |(1 / 2 : ℂ).re - 1 / 2| < 1
    norm_num
  have hiter0 : ∀ j : ℕ, iteratedDeriv j (ZetaWindow.trans h) (1 / 2 : ℂ) = 0 := by
    intro j
    rw [hderiv (1 / 2) hhalf j]
    unfold ZetaWindow.J
    simp only [sub_self, zero_mul, Complex.exp_zero, mul_one]
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m]
      have hcast : (fun x : ℝ => (x : ℂ) ^ (2 * m) * (h x : ℂ)) =
          fun x : ℝ => ((x ^ (2 * m) * h x : ℝ) : ℂ) := by
        ext x; push_cast; rfl
      rw [hcast, integral_complex_ofReal]
      change ((mom m h : ℝ) : ℂ) = 0
      rw [hm m, Complex.ofReal_zero]
    · exact odd_moment_zero hh.1 m
  have hev : ZetaWindow.trans h =ᶠ[𝓝 (1 / 2 : ℂ)] 0 := by
    have htop : analyticOrderAt (ZetaWindow.trans h) (1 / 2 : ℂ) = ⊤ := by
      cases hord : analyticOrderAt (ZetaWindow.trans h) (1 / 2 : ℂ) with
      | top => rfl
      | coe n =>
        have hle : ((n + 1 : ℕ) : ENat) ≤ analyticOrderAt (ZetaWindow.trans h) (1 / 2 : ℂ) := by
          rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hana (1 / 2) hhalf)]
          intro j _
          exact hiter0 j
        rw [hord] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
    exact analyticOrderAt_eq_top.mp htop
  have hzero_band : Set.EqOn (ZetaWindow.trans h) 0 GridStability.band :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_band.isPreconnected hhalf hev
  have hF0 : 𝓕 (fun x : ℝ => (h x : ℂ)) = 0 := by
    ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    let s : ℂ := (1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hs : s ∈ GridStability.band := by
      change |s.re - 1 / 2| < 1
      simp [s]
    have hEq : (∫ x : ℝ, (Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I)) • (h x : ℂ)) =
        ZetaWindow.trans h s := by
      unfold ZetaWindow.trans
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [smul_eq_mul]
      congr 2
      dsimp only [s]
      push_cast
      ring
    rw [hEq, hzero_band hs]
    rfl
  have hintC : Integrable (fun x : ℝ => (h x : ℂ)) := (HalfLog.Collision.integrable hh).ofReal
  have hintF : Integrable (𝓕 (fun x : ℝ => (h x : ℂ))) := by
    rw [hF0]; exact integrable_zero _ _ _
  ext x
  have hcontAt : ContinuousAt (fun y : ℝ => (h y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (hh.2.1.1 0).continuous.continuousAt
  have hinv := hintC.fourierInv_fourier_eq hintF hcontAt
  rw [hF0] at hinv
  have hzeroC : (h x : ℂ) = 0 := by
    simpa [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] using hinv.symm
  exact Complex.ofReal_eq_zero.mp hzeroC

def momLin (M : Finset ℕ) (r : ℕ) (j : ℕ) : subW M r →ₗ[ℝ] ℝ where
  toFun h := mom j h.1
  map_add' h₁ h₂ := mom_add h₁.2.1 h₂.2.1 j
  map_smul' a h := by simp [mom_smul]

def filtW (M : Finset ℕ) (r : ℕ) (n : ℕ) : Submodule ℝ (subW M r) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {h | ∀ j < n, mom j h.1 = 0} (by
        intro h₁ h₂ hh₁ hh₂ j hj
        change mom j (h₁.1 + h₂.1) = 0
        rw [mom_add h₁.2.1 h₂.2.1 j, hh₁ j hj, hh₂ j hj, add_zero]))
      (fun j _ => mom_zero_fun j))
    (by
      intro a h hh j hj
      change mom j (a • h.1) = 0
      rw [mom_smul, hh j hj, mul_zero])

lemma filtW_antitone (M : Finset ℕ) (r : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    filtW M r n ≤ filtW M r m :=
  fun _ hh j hj => hh j (lt_of_lt_of_le hj hmn)

lemma filtW_zero (M : Finset ℕ) (r : ℕ) : filtW M r 0 = ⊤ := by
  ext h; simp [filtW]

lemma filtW_one (M : Finset ℕ) (r : ℕ) : filtW M r 1 = ⊤ := by
  ext h
  simp only [Submodule.mem_top, iff_true]
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  exact h.2.2.2 0 (Nat.zero_le r)

lemma filtW_succ (M : Finset ℕ) (r : ℕ) (n : ℕ) :
    filtW M r (n + 1) = filtW M r n ⊓ LinearMap.ker (momLin M r n) := by
  ext h
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  change (∀ j < n + 1, mom j h.1 = 0) ↔ (∀ j < n, mom j h.1 = 0) ∧ mom n h.1 = 0
  constructor
  · intro hh; exact ⟨fun j hj => hh j (Nat.lt_succ_of_lt hj), hh n (Nat.lt_succ_self n)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h1 j hlt
    · exact h2

lemma filtW_exists_bot (M : Finset ℕ) (r : ℕ) : ∃ N : ℕ, filtW M r N = ⊥ := by
  have : FiniteDimensional ℝ (subW M r) := finiteDimensional_subW M r
  have hex : ∃ k : ℕ, ∃ n : ℕ, Module.finrank ℝ (filtW M r n) = k := ⟨_, 0, rfl⟩
  let k := Nat.find hex
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨N, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro h hhN
  apply Subtype.ext
  apply ker_eq_zero_of_all_mom_zero h.2.1
  intro j
  by_cases hj : j < N
  · exact hhN j hj
  · have hle : filtW M r (j + 1) ≤ filtW M r N := filtW_antitone M r (by omega)
    have hfr_le : Module.finrank ℝ (filtW M r (j + 1)) ≤ Module.finrank ℝ (filtW M r N) :=
      Submodule.finrank_mono hle
    have hfr_ge : k ≤ Module.finrank ℝ (filtW M r (j + 1)) :=
      Nat.find_min' hex ⟨j + 1, rfl⟩
    have hfr_eq : Module.finrank ℝ (filtW M r (j + 1)) = Module.finrank ℝ (filtW M r N) := by
      omega
    have heq : filtW M r (j + 1) = filtW M r N :=
      Submodule.eq_of_le_of_finrank_eq hle hfr_eq
    have hh' : h ∈ filtW M r (j + 1) := heq.symm ▸ hhN
    exact hh' j (Nat.lt_succ_self j)

lemma filtW_finrank_step (M : Finset ℕ) (r : ℕ) (n : ℕ) :
    (filtW M r (n + 1) = filtW M r n ∧
      Module.finrank ℝ (filtW M r n) = Module.finrank ℝ (filtW M r (n + 1))) ∨
    (filtW M r (n + 1) < filtW M r n ∧
      Module.finrank ℝ (filtW M r n) = Module.finrank ℝ (filtW M r (n + 1)) + 1) := by
  have : FiniteDimensional ℝ (subW M r) := finiteDimensional_subW M r
  have hle : filtW M r (n + 1) ≤ filtW M r n := filtW_antitone M r (Nat.le_succ n)
  by_cases hall : ∀ h ∈ filtW M r n, mom n h.1 = 0
  · left
    have heq : filtW M r (n + 1) = filtW M r n := by
      apply le_antisymm hle
      intro h hh
      rw [filtW_succ, Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨hh, hall h hh⟩
    exact ⟨heq, by rw [heq]⟩
  · right
    push Not at hall
    obtain ⟨u0, hu0_mem, hu0_ne⟩ := hall
    let u : subW M r := (mom n u0.1)⁻¹ • u0
    have hu_mem : u ∈ filtW M r n := (filtW M r n).smul_mem _ hu0_mem
    have hu_mom : mom n u.1 = 1 := by
      change mom n ((mom n u0.1)⁻¹ • u0.1) = 1
      rw [mom_smul, inv_mul_cancel₀ hu0_ne]
    have hu_ne0 : u ≠ 0 := by
      intro h0
      rw [h0] at hu_mom
      change mom n (0 : ℝ → ℝ) = 1 at hu_mom
      rw [mom_zero_fun] at hu_mom
      norm_num at hu_mom
    have hsup : filtW M r (n + 1) ⊔ Submodule.span ℝ {u} = filtW M r n := by
      apply le_antisymm
      · exact sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      · intro h hh
        have hrem : h - mom n h.1 • u ∈ filtW M r (n + 1) := by
          rw [filtW_succ, Submodule.mem_inf, LinearMap.mem_ker]
          refine ⟨(filtW M r n).sub_mem hh ((filtW M r n).smul_mem _ hu_mem), ?_⟩
          change mom n (h.1 - mom n h.1 • u.1) = 0
          rw [mom_sub h.2.1 (ker_smul _ u.2.1), mom_smul, hu_mom, mul_one, sub_self]
        have hdecomp : h = (h - mom n h.1 • u) + mom n h.1 • u := by abel
        rw [hdecomp]
        exact Submodule.add_mem_sup hrem
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))
    have hinf : filtW M r (n + 1) ⊓ Submodule.span ℝ {u} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro h hh
      obtain ⟨hh1, hh2⟩ := Submodule.mem_inf.mp hh
      rw [Submodule.mem_span_singleton] at hh2
      obtain ⟨a, rfl⟩ := hh2
      have hm0 : mom n (a • u).1 = 0 := hh1 n (Nat.lt_succ_self n)
      change mom n (a • u.1) = 0 at hm0
      rw [mom_smul, hu_mom, mul_one] at hm0
      rw [hm0, zero_smul]
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq (filtW M r (n + 1))
      (Submodule.span ℝ {u})
    rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne0] at hfr
    have hne : filtW M r (n + 1) ≠ filtW M r n := by
      intro heq; rw [heq] at hfr; omega
    exact ⟨lt_of_le_of_ne hle hne, hfr⟩

lemma exists_echelon_basis {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n) {r : ℕ}
    (hcard : r + 2 ≤ M.card) :
    let d := Module.finrank ℝ (subW M r)
    ∃ q : ℕ, 0 < q ∧
      (∀ h : subW M r, h ≠ 0 → ∃ j : ℕ, j ≤ q ∧ mom j h.1 ≠ 0) ∧
      (∃ h : subW M r, mom q h.1 ≠ 0 ∧ ∀ j : ℕ, j < q → mom j h.1 = 0) ∧
      ∃ (jp : Fin d → ℕ) (v : Fin d → subW M r),
        StrictMono jp ∧
        (∀ a : Fin d, jp a ≤ q) ∧
        (∀ a : Fin d, mom (jp a) (v a).1 = 1 ∧ ∀ j < jp a, mom j (v a).1 = 0) ∧
        (∃ a0 : Fin d, jp a0 = q) ∧
        LinearIndependent ℝ v ∧
        Submodule.span ℝ (Set.range v) = ⊤ := by
  have : FiniteDimensional ℝ (subW M r) := finiteDimensional_subW M r
  set d := Module.finrank ℝ (subW M r)
  have hd_pos : 0 < d := finrank_subW_pos hM hcard
  have hex := filtW_exists_bot M r
  let N₀ := Nat.find hex
  have hN₀_bot : filtW M r N₀ = ⊥ := Nat.find_spec hex
  have hN₀_ge2 : 2 ≤ N₀ := by
    by_contra hlt
    have hle1 : N₀ ≤ 1 := by omega
    have htop : filtW M r N₀ = ⊤ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0, filtW_zero]
      · rw [h1, filtW_one]
    rw [htop] at hN₀_bot
    have hfr : Module.finrank ℝ (⊤ : Submodule ℝ (subW M r)) = 0 := by
      rw [hN₀_bot]; exact finrank_bot ℝ (subW M r)
    rw [finrank_top] at hfr
    omega
  let q := N₀ - 1
  have hq_pos : 0 < q := by omega
  have hq1 : q + 1 = N₀ := by omega
  have hVq1 : filtW M r (q + 1) = ⊥ := by rwa [hq1]
  have hVq_ne : filtW M r q ≠ ⊥ := Nat.find_min hex (by omega : q < N₀)
  have hall : ∀ h : subW M r, h ≠ 0 → ∃ j : ℕ, j ≤ q ∧ mom j h.1 ≠ 0 := by
    intro h hne
    by_contra hno
    push Not at hno
    have hmem : h ∈ filtW M r (q + 1) := fun j hj => hno j (Nat.lt_succ_iff.mp hj)
    rw [hVq1, Submodule.mem_bot] at hmem
    exact hne hmem
  have hex_q : ∃ h : subW M r, mom q h.1 ≠ 0 ∧ ∀ j : ℕ, j < q → mom j h.1 = 0 := by
    obtain ⟨h, hh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVq_ne
    refine ⟨h, ?_, hh⟩
    intro hmq
    have hmem : h ∈ filtW M r (q + 1) := by
      rw [filtW_succ, Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨hh, hmq⟩
    rw [hVq1, Submodule.mem_bot] at hmem
    exact hne hmem
  let pivots (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun m => filtW M r (m + 1) < filtW M r m)
  have hpiv_card : ∀ n : ℕ, (pivots n).card + Module.finrank ℝ (filtW M r n) = d := by
    intro n
    induction n with
    | zero =>
      simp only [pivots, Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add]
      rw [filtW_zero, finrank_top]
    | succ n ih =>
      unfold pivots at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert]
      rcases filtW_finrank_step M r n with ⟨heq, hfr⟩ | ⟨hlt, hfr⟩
      · have hnot : ¬ (filtW M r (n + 1) < filtW M r n) := by rw [heq]; exact lt_irrefl _
        rw [ite_eq_right hnot]
        omega
      · rw [ite_eq_left hlt, Finset.card_insert_of_notMem (by simp)]
        omega
  have hJ_card : (pivots (q + 1)).card = d := by
    have h := hpiv_card (q + 1)
    rw [hVq1, finrank_bot] at h
    omega
  let emb : Fin d ↪o ℕ := (pivots (q + 1)).orderEmbOfFin hJ_card
  let jp : Fin d → ℕ := fun a => emb a
  have hjp_mono : StrictMono jp := emb.strictMono
  have hjp_mem : ∀ a : Fin d, jp a ∈ pivots (q + 1) := fun a =>
    (pivots (q + 1)).orderEmbOfFin_mem hJ_card a
  have hjp_le : ∀ a : Fin d, jp a ≤ q := fun a =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hjp_mem a)).1)
  have hq_mem : q ∈ pivots (q + 1) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_self q), ?_⟩
    rw [hVq1]
    exact bot_lt_iff_ne_bot.mpr hVq_ne
  have hex_a0 : ∃ a0 : Fin d, jp a0 = q := by
    have hrange : Set.range emb = (pivots (q + 1) : Set ℕ) :=
      Finset.range_orderEmbOfFin (pivots (q + 1)) hJ_card
    have : q ∈ Set.range emb := by rw [hrange]; exact hq_mem
    exact this
  have hex_v : ∀ a : Fin d, ∃ w : subW M r, mom (jp a) w.1 = 1 ∧ ∀ j < jp a, mom j w.1 = 0 := by
    intro a
    have hlt : filtW M r (jp a + 1) < filtW M r (jp a) := (Finset.mem_filter.mp (hjp_mem a)).2
    have hnot : ¬ filtW M r (jp a) ≤ filtW M r (jp a + 1) := not_le_of_gt hlt
    have hex_u : ∃ u ∈ filtW M r (jp a), u ∉ filtW M r (jp a + 1) := by
      by_contra h
      push Not at h
      exact hnot h
    obtain ⟨u, hu, hu_not⟩ := hex_u
    have hmu : mom (jp a) u.1 ≠ 0 := by
      intro h0
      apply hu_not
      rw [filtW_succ, Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨hu, h0⟩
    refine ⟨(mom (jp a) u.1)⁻¹ • u, ?_, ?_⟩
    · change mom (jp a) ((mom (jp a) u.1)⁻¹ • u.1) = 1
      rw [mom_smul, inv_mul_cancel₀ hmu]
    · intro j hj
      change mom j ((mom (jp a) u.1)⁻¹ • u.1) = 0
      rw [mom_smul, hu j hj, mul_zero]
  choose v hv using hex_v
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hne_set : (Finset.univ.filter fun a : Fin d => c a ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      intro a
      by_contra hca
      have : a ∈ Finset.univ.filter (fun a : Fin d => c a ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩
      rw [hempty] at this
      exact Finset.notMem_empty a this
    let a0 := (Finset.univ.filter fun a : Fin d => c a ≠ 0).min' hne_set
    have ha0_mem : a0 ∈ Finset.univ.filter (fun a : Fin d => c a ≠ 0) := Finset.min'_mem _ hne_set
    have hca0 : c a0 ≠ 0 := (Finset.mem_filter.mp ha0_mem).2
    have hzero_sum : momLin M r (jp a0) (∑ a : Fin d, c a • v a) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hzero_sum
    have hterm : ∀ a : Fin d, momLin M r (jp a0) (c a • v a) =
        if a = a0 then c a0 else 0 := by
      intro a
      rw [map_smul, smul_eq_mul]
      change c a * mom (jp a0) (v a).1 = _
      by_cases ha : a = a0
      · subst ha; rw [ite_eq_left rfl, (hv a0).1, mul_one]
      · rw [ite_eq_right ha]
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · have hca : c a = 0 := by
            by_contra hca'
            have hmem_a : a ∈ Finset.univ.filter (fun x : Fin d => c x ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca'⟩
            have hle := Finset.min'_le _ a hmem_a
            exact not_le_of_gt hlt hle
          rw [hca, zero_mul]
        · rw [(hv a).2 (jp a0) (hjp_mono hgt), mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hzero_sum
    exact hca0 hzero_sum
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  exact ⟨q, hq_pos, hall, hex_q, jp, v, hjp_mono, hjp_le, hv, hex_a0, hv_lin, hv_span⟩

/-! ### Part 3: Elementary Taylor remainder for cosh and read(t, h) -/

def coshRem (k : ℕ) (u : ℝ) : ℝ :=
  Real.cosh u - ∑ j ∈ Finset.range k, u ^ (2 * j) / ((2 * j).factorial : ℝ)

def sinhRem (k : ℕ) (u : ℝ) : ℝ :=
  Real.sinh u - ∑ j ∈ Finset.range k, u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

lemma hasDerivAt_sinhRem (k : ℕ) (u : ℝ) :
    HasDerivAt (sinhRem k) (coshRem k u) u := by
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range k, x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      (∑ j ∈ Finset.range k, u ^ (2 * j) / ((2 * j).factorial : ℝ)) u := by
    have h1 := HasDerivAt.fun_sum (u := Finset.range k)
      (A := fun j (x : ℝ) => x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      (A' := fun j => u ^ (2 * j) / ((2 * j).factorial : ℝ))
      (fun j _ => by
        have hd := (hasDerivAt_pow (2 * j + 1) u).div_const ((2 * j + 1).factorial : ℝ)
        convert hd using 1
        rw [Nat.factorial_succ]
        push_cast
        have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne])
    exact h1
  exact (Real.hasDerivAt_sinh u).sub hsum

lemma hasDerivAt_coshRem_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (coshRem (k + 1)) (sinhRem k u) u := by
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((2 * j).factorial : ℝ))
      (∑ j ∈ Finset.range k, u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) u := by
    have hrew : (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((2 * j).factorial : ℝ)) =
        fun x : ℝ => 1 + ∑ j ∈ Finset.range k, x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
      ext x
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hrew]
    have htail := HasDerivAt.fun_sum (u := Finset.range k)
      (A := fun j (x : ℝ) => x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (A' := fun j => u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      (fun j _ => by
        have hd := (hasDerivAt_pow (2 * (j + 1)) u).div_const ((2 * (j + 1)).factorial : ℝ)
        convert hd using 1
        have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        have hfac : ((2 * (j + 1)).factorial : ℝ) =
            ((2 * (j + 1) : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
          have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [h2, Nat.factorial_succ]
          push_cast
          ring
        rw [h1, hfac]
        have hne1 : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hne1, hne2])
    simpa only [zero_add] using (hasDerivAt_const u (1 : ℝ)).fun_add htail
  exact (Real.hasDerivAt_cosh u).sub hsum

lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) ≥ 0 := by
    apply mul_nonneg (by linarith)
    have : Real.exp (-(a + b)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using sub_nonneg.mpr this
  have hprod : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

lemma coshRem_bounds (k : ℕ) :
    ∀ u : ℝ, 0 ≤ u →
      0 ≤ coshRem k u ∧ coshRem k u ≤ u ^ (2 * k) / ((2 * k).factorial : ℝ) * Real.cosh u := by
  induction k with
  | zero =>
    intro u _
    simp [coshRem, (Real.cosh_pos u).le]
  | succ k ih =>
    have hcont_c : Continuous (coshRem k) := by
      unfold coshRem; fun_prop
    have hcont_s : Continuous (sinhRem k) := by
      unfold sinhRem; fun_prop
    have hsinh : ∀ s : ℝ, 0 ≤ s →
        0 ≤ sinhRem k s ∧
        sinhRem k s ≤ s ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * Real.cosh s := by
      intro s hs
      have hftc : (∫ r in (0 : ℝ)..s, coshRem k r) = sinhRem k s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => hasDerivAt_sinhRem k r) (hcont_c.intervalIntegrable 0 s)
        have h0 : sinhRem k 0 = 0 := by simp [sinhRem]
        linarith
      rw [← hftc]
      constructor
      · exact intervalIntegral.integral_nonneg hs fun r hr => (ih r hr.1).1
      · have hle := intervalIntegral.integral_mono_on (μ := volume) hs (hcont_c.intervalIntegrable 0 s)
          ((show Continuous (fun r : ℝ => r ^ (2 * k) / ((2 * k).factorial : ℝ) * Real.cosh s) by
            fun_prop).intervalIntegrable 0 s)
          (fun r hr => (ih r hr.1).2.trans
            (mul_le_mul_of_nonneg_left (cosh_mono_nonneg hr.1 hr.2)
              (div_nonneg (pow_nonneg hr.1 _) (by positivity))))
        refine hle.trans_eq ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow]
        rw [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ]
        push_cast
        have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hne1, hne2]
    intro u hu
    have hftc : (∫ s in (0 : ℝ)..u, sinhRem k s) = coshRem (k + 1) u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_coshRem_succ k s) (hcont_s.intervalIntegrable 0 u)
      have h0 : coshRem (k + 1) 0 = 0 := by
        unfold coshRem
        rw [Finset.sum_range_succ']
        simp
      linarith
    rw [← hftc]
    constructor
    · exact intervalIntegral.integral_nonneg hu fun s hs => (hsinh s hs.1).1
    · have hle := intervalIntegral.integral_mono_on (μ := volume) hu (hcont_s.intervalIntegrable 0 u)
        ((show Continuous (fun r : ℝ => r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * Real.cosh u) by
          fun_prop).intervalIntegrable 0 u)
        (fun s hs => (hsinh s hs.1).2.trans
          (mul_le_mul_of_nonneg_left (cosh_mono_nonneg hs.1 hs.2)
            (div_nonneg (pow_nonneg hs.1 _) (by positivity))))
      refine hle.trans_eq ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow]
      rw [zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hfac : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k + 1 + 1 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, Nat.factorial_succ]
        push_cast
        ring
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hfac, h2]
      push_cast
      have hne1 : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
      have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]

lemma abs_coshRem_le (k : ℕ) (y : ℝ) :
    |coshRem k y| ≤ |y| ^ (2 * k) / ((2 * k).factorial : ℝ) * Real.exp |y| := by
  have heven : coshRem k y = coshRem k |y| := by
    unfold coshRem
    rw [Real.cosh_abs]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, pow_mul, sq_abs]
  rw [heven]
  obtain ⟨hnn, hle⟩ := coshRem_bounds k |y| (abs_nonneg y)
  rw [abs_of_nonneg hnn]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.cosh_eq]
  have h1 : Real.exp (-|y|) ≤ Real.exp |y| := Real.exp_le_exp.mpr (by linarith [abs_nonneg y])
  linarith

lemma tail_pow_exp_integrable (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * Real.exp (-(1 / 2) * |x|)) := by
  have hi : IntegrableOn (fun x : ℝ => |x| ^ m * Real.exp (-(1 / 2) * |x|)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1) (b := 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) zero_lt_one (by norm_num)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [abs_of_pos (Set.mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero]
  exact hi

lemma cosh_mul_integrable {f : ℝ → ℝ} (hf : ker f) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Integrable (fun x : ℝ => Real.cosh (t * x) * f x) := by
  obtain ⟨C, hC, hb⟩ := HalfLog.Collision.value_bound hf
  have hc := (hf.2.1.1 0).continuous
  refine ((tail_pow_exp_integrable 0).const_mul C).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _), pow_zero, one_mul]
  have hcosh : Real.cosh (t * x) ≤ Real.exp (|x| / 2) := by
    rw [Real.cosh_eq]
    have htx : |t * x| ≤ |x| / 2 := by
      rw [abs_mul, abs_of_nonneg ht0]
      linarith [mul_le_mul_of_nonneg_right ht1 (abs_nonneg x)]
    have h1 : Real.exp (t * x) ≤ Real.exp (|x| / 2) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans htx)
    have h2 : Real.exp (-(t * x)) ≤ Real.exp (|x| / 2) :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans htx)
    linarith
  calc
    Real.cosh (t * x) * |f x| ≤ Real.exp (|x| / 2) * (C * Real.exp (-|x|)) :=
      mul_le_mul hcosh (hb x) (abs_nonneg _) (Real.exp_pos _).le
    _ = C * Real.exp (-(1 / 2) * |x|) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

lemma read_sub {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    read t (f - g) = read t f - read t g := by
  unfold read
  have heq : (fun x : ℝ => Real.cosh (t * x) * (f - g) x) =
      fun x : ℝ => Real.cosh (t * x) * f x - Real.cosh (t * x) * g x := by
    ext x; simp [mul_sub]
  rw [heq, integral_sub (cosh_mul_integrable hf ht0 ht1) (cosh_mul_integrable hg ht0 ht1)]

lemma read_add {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    read t (f + g) = read t f + read t g := by
  unfold read
  have heq : (fun x : ℝ => Real.cosh (t * x) * (f + g) x) =
      fun x : ℝ => Real.cosh (t * x) * f x + Real.cosh (t * x) * g x := by
    ext x; simp [mul_add]
  rw [heq, integral_add (cosh_mul_integrable hf ht0 ht1) (cosh_mul_integrable hg ht0 ht1)]

lemma read_smul (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    read t (a • f) = a * read t f := by
  unfold read
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_left_comm])

lemma read_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, ker (F i))
    (c : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    read t (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i * read t (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [read]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hFi : ker (F i) := hF i (Finset.mem_insert_self i s)
    have hFs : ker (∑ j ∈ s, c j • F j) := by
      refine Finset.sum_induction (fun j => c j • F j) ker (fun _ _ => ker_add) ker_zero ?_
      intro j hj
      exact ker_smul (c j) (hF j (Finset.mem_insert_of_mem hj))
    rw [read_add (ker_smul (c i) hFi) hFs ht0 ht1, read_smul,
      ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]

lemma read_taylor_bound {h : ℝ → ℝ} (hh : ker h) (k : ℕ)
    (hzero : ∀ j < k, mom j h = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |read t h - (mom k h / ((2 * k).factorial : ℝ)) * t ^ (2 * k)| ≤ K * t ^ (2 * k + 2) := by
  obtain ⟨Ch, hCh, hbd⟩ := HalfLog.Collision.value_bound hh
  let I : ℝ := ∫ x : ℝ, |x| ^ (2 * k + 2) * Real.exp (-(1 / 2) * |x|)
  let K : ℝ := Ch / ((2 * k + 2).factorial : ℝ) * I + 1
  have hI_nn : 0 ≤ I := integral_nonneg fun x => by positivity
  have hK_pos : 0 < K := by unfold K; positivity
  refine ⟨K, hK_pos, fun t ht0 ht1 => ?_⟩
  have hpoly_int : Integrable (fun x : ℝ =>
      (∑ j ∈ Finset.range (k + 1), (t * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) * h x) := by
    have hrew : (fun x : ℝ =>
        (∑ j ∈ Finset.range (k + 1), (t * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) * h x) =
        fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
          (t ^ (2 * j) / ((2 * j).factorial : ℝ)) * (x ^ (2 * j) * h x) := by
      ext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    rw [hrew]
    exact integrable_finsetSum _ fun j _ =>
      (HalfLog.Collision.moment_integrable hh (2 * j)).const_mul _
  have hpoly_val : (∫ x : ℝ,
      (∑ j ∈ Finset.range (k + 1), (t * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) * h x) =
      (mom k h / ((2 * k).factorial : ℝ)) * t ^ (2 * k) := by
    have hrew : (fun x : ℝ =>
        (∑ j ∈ Finset.range (k + 1), (t * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) * h x) =
        fun x : ℝ => ∑ j ∈ Finset.range (k + 1),
          (t ^ (2 * j) / ((2 * j).factorial : ℝ)) * (x ^ (2 * j) * h x) := by
      ext x; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
    rw [hrew, integral_finsetSum _ fun j _ =>
      (HalfLog.Collision.moment_integrable hh (2 * j)).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single k]
    · change (t ^ (2 * k) / ((2 * k).factorial : ℝ)) * mom k h = _
      ring
    · intro j hj hjk
      have hlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
      change (t ^ (2 * j) / ((2 * j).factorial : ℝ)) * mom j h = 0
      rw [hzero j hlt, mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
  have hdiff : read t h - (mom k h / ((2 * k).factorial : ℝ)) * t ^ (2 * k) =
      ∫ x : ℝ, coshRem (k + 1) (t * x) * h x := by
    rw [← hpoly_val]
    unfold read
    rw [← integral_sub (cosh_mul_integrable hh ht0 ht1) hpoly_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold coshRem; ring
  rw [hdiff]
  have hpt : ∀ x : ℝ, |coshRem (k + 1) (t * x) * h x| ≤
      (Ch / ((2 * k + 2).factorial : ℝ) * t ^ (2 * k + 2)) *
        (|x| ^ (2 * k + 2) * Real.exp (-(1 / 2) * |x|)) := by
    intro x
    rw [abs_mul]
    have hrem := abs_coshRem_le (k + 1) (t * x)
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2, abs_mul, abs_of_nonneg ht0, mul_pow] at hrem
    have hexp : Real.exp (t * |x|) ≤ Real.exp ((1 / 2) * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht1 (abs_nonneg x))
    calc
      |coshRem (k + 1) (t * x)| * |h x|
        ≤ (t ^ (2 * k + 2) * |x| ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) *
            Real.exp (t * |x|)) * (Ch * Real.exp (-|x|)) :=
          mul_le_mul hrem (hbd x) (abs_nonneg _) (by positivity)
      _ ≤ (t ^ (2 * k + 2) * |x| ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) *
            Real.exp ((1 / 2) * |x|)) * (Ch * Real.exp (-|x|)) := by
          gcongr
      _ = (Ch / ((2 * k + 2).factorial : ℝ) * t ^ (2 * k + 2)) *
            (|x| ^ (2 * k + 2) * Real.exp (-(1 / 2) * |x|)) := by
          have hcomb : Real.exp ((1 / 2) * |x|) * Real.exp (-|x|) = Real.exp (-(1 / 2) * |x|) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            _ = (Ch / ((2 * k + 2).factorial : ℝ) * t ^ (2 * k + 2)) *
                  (|x| ^ (2 * k + 2) * (Real.exp ((1 / 2) * |x|) * Real.exp (-|x|))) := by ring
            _ = _ := by rw [hcomb]
  have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
    (fun x : ℝ => coshRem (k + 1) (t * x) * h x)
  rw [Real.norm_eq_abs] at hnorm
  have hint_maj : Integrable (fun x : ℝ =>
      (Ch / ((2 * k + 2).factorial : ℝ) * t ^ (2 * k + 2)) *
        (|x| ^ (2 * k + 2) * Real.exp (-(1 / 2) * |x|))) :=
    (tail_pow_exp_integrable (2 * k + 2)).const_mul _
  have hint_rem : Integrable (fun x : ℝ => |coshRem (k + 1) (t * x) * h x|) := by
    have h1 : (fun x : ℝ => coshRem (k + 1) (t * x) * h x) =
        fun x : ℝ => Real.cosh (t * x) * h x -
          (∑ j ∈ Finset.range (k + 1), (t * x) ^ (2 * j) / ((2 * j).factorial : ℝ)) * h x := by
      ext x; unfold coshRem; ring
    have h2 : Integrable (fun x : ℝ => coshRem (k + 1) (t * x) * h x) := by
      rw [h1]; exact (cosh_mul_integrable hh ht0 ht1).sub hpoly_int
    exact h2.abs
  have hle := integral_mono hint_rem hint_maj hpt
  rw [integral_const_mul] at hle
  have hnorm' : |∫ x : ℝ, coshRem (k + 1) (t * x) * h x| ≤
      (Ch / ((2 * k + 2).factorial : ℝ) * t ^ (2 * k + 2)) * I := by
    refine hnorm.trans ?_
    simpa only [Real.norm_eq_abs] using hle
  calc
    |∫ x : ℝ, coshRem (k + 1) (t * x) * h x|
      ≤ (Ch / ((2 * k + 2).factorial : ℝ) * I) * t ^ (2 * k + 2) := by linarith
    _ ≤ K * t ^ (2 * k + 2) := by
      unfold K
      nlinarith [pow_nonneg ht0 (2 * k + 2)]

/-! ### Part 4: Generalized Vandermonde invertibility via Rolle's theorem -/

lemma gen_vandermonde_injective :
    ∀ (n : ℕ) (e : Fin n → ℕ), StrictMono e →
    ∀ (x : Fin n → ℝ), StrictMono x → (∀ i, 0 < x i) →
    ∀ (w : Fin n → ℝ), (∀ i : Fin n, (∑ a : Fin n, w a * (x i) ^ (e a)) = 0) →
    w = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ w _
    ext i; exact Fin.elim0 i
  | succ n ih =>
    intro e he x hx hxpos w hsum
    let f : ℝ → ℝ := fun t => ∑ a : Fin (n + 1), w a * t ^ (e a - e 0)
    have hf_zero : ∀ i : Fin (n + 1), f (x i) = 0 := by
      intro i
      have hfac : (x i) ^ (e 0) * f (x i) = ∑ a : Fin (n + 1), w a * (x i) ^ (e a) := by
        dsimp only [f]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hle : e 0 ≤ e a := he.monotone (Fin.zero_le a)
        calc
          x i ^ e 0 * (w a * x i ^ (e a - e 0)) = w a * (x i ^ e 0 * x i ^ (e a - e 0)) := by ring
          _ = w a * x i ^ (e 0 + (e a - e 0)) := by rw [pow_add]
          _ = w a * x i ^ e a := by rw [Nat.add_sub_cancel' hle]
      rw [hsum i] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (pow_pos (hxpos i) _).ne'
    have hf_deriv : ∀ t : ℝ, HasDerivAt f
        (∑ b : Fin n, (w b.succ * ((e b.succ - e 0 : ℕ) : ℝ)) * t ^ (e b.succ - e 0 - 1)) t := by
      intro t
      have hrew : f = fun s : ℝ => w 0 + ∑ b : Fin n, w b.succ * s ^ (e b.succ - e 0) := by
        ext s; dsimp only [f]; rw [Fin.sum_univ_succ]; simp
      rw [hrew]
      have htail := HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun (b : Fin n) (s : ℝ) => w b.succ * s ^ (e b.succ - e 0))
        (A' := fun b : Fin n => (w b.succ * ((e b.succ - e 0 : ℕ) : ℝ)) * t ^ (e b.succ - e 0 - 1))
        (fun b _ => by
          have hd := (hasDerivAt_pow (e b.succ - e 0) t).const_mul (w b.succ)
          convert hd using 1
          ring)
      simpa only [zero_add] using (hasDerivAt_const t (w 0)).fun_add htail
    have hcont : Continuous f := by dsimp only [f]; fun_prop
    have hex_y : ∀ i : Fin n, ∃ y : ℝ, x i.castSucc < y ∧ y < x i.succ ∧ deriv f y = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
      obtain ⟨y, ⟨hy1, hy2⟩, hdy⟩ := exists_deriv_eq_zero hlt hcont.continuousOn
        ((hf_zero i.castSucc).trans (hf_zero i.succ).symm)
      exact ⟨y, hy1, hy2, hdy⟩
    choose y hy1 hy2 hdy using hex_y
    have hy_mono : StrictMono y := by
      intro i j hij
      have h1 : y i < x i.succ := hy2 i
      have h2 : x i.succ ≤ x j.castSucc := hx.monotone (by
        change i.val + 1 ≤ j.val
        exact hij)
      exact lt_trans (lt_of_lt_of_le h1 h2) (hy1 j)
    have hy_pos : ∀ i : Fin n, 0 < y i := fun i => lt_trans (hxpos i.castSucc) (hy1 i)
    let e' : Fin n → ℕ := fun b => e b.succ - e 0 - 1
    have he'_mono : StrictMono e' := by
      intro a b hab
      have hlt := he (Fin.succ_lt_succ_iff.mpr hab)
      have ha1 : e 0 < e a.succ := he (Fin.succ_pos a)
      dsimp only [e']
      omega
    let w' : Fin n → ℝ := fun b => w b.succ * ((e b.succ - e 0 : ℕ) : ℝ)
    have hsum' : ∀ i : Fin n, (∑ b : Fin n, w' b * (y i) ^ (e' b)) = 0 := by
      intro i
      have hd := (hf_deriv (y i)).deriv
      rw [hdy i] at hd
      exact hd.symm
    have hw'0 := ih e' he'_mono y hy_mono hy_pos w' hsum'
    have hsucc0 : ∀ b : Fin n, w b.succ = 0 := by
      intro b
      have hb := congrFun hw'0 b
      dsimp only [w', Pi.zero_apply] at hb
      have hpos_diff : 0 < e b.succ - e 0 := Nat.sub_pos_of_lt (he (Fin.succ_pos b))
      have hne : ((e b.succ - e 0 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_diff.ne'
      exact (mul_eq_zero.mp hb).resolve_right hne
    have hw0 : w 0 = 0 := by
      have h0 := hf_zero 0
      dsimp only [f] at h0
      rw [Fin.sum_univ_succ] at h0
      simp [hsucc0] at h0
      exact h0
    ext i
    refine Fin.cases hw0 hsucc0 i

/-! ### Part 5: Norm equivalence, adaptive observation builder, and main theorem -/

lemma norm_le_of_injective_lin {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hinj : Function.Injective T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin d → ℝ, 2 * δ * ‖u‖ ≤ ‖T u‖ := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let S : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := e.symm.toLinearMap.toContinuousLinearMap
  let M : ℝ := ‖S‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨1 / (2 * M), by positivity, fun u => ?_⟩
  have hu : u = S (T u) := (e.symm_apply_apply u).symm
  have hbd : ‖u‖ ≤ ‖S‖ * ‖T u‖ := by
    conv_lhs => rw [hu]
    exact S.le_opNorm (T u)
  have hle : ‖u‖ ≤ M * ‖T u‖ := hbd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hcalc : 2 * (1 / (2 * M)) * ‖u‖ = ‖u‖ / M := by field_simp [hM.ne']
  rw [hcalc, div_le_iff₀ hM]
  linarith

lemma l1_norm_lower_on_basis {d : ℕ} {v : Fin d → ℝ → ℝ}
    (hv : ∀ a : Fin d, ker (v a)) (hlin : LinearIndependent ℝ v) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ u : Fin d → ℝ,
      m₀ * ‖u‖ ≤ ∫ x : ℝ, |∑ a : Fin d, u a * v a x| := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun u => ?_⟩
    have hu : u = 0 := by ext i; exact Fin.elim0 i
    subst hu
    simp
  let F : (Fin d → ℝ) → ℝ := fun u => ∫ x : ℝ, |∑ a : Fin d, u a * v a x|
  let I : Fin d → ℝ := fun a => ∫ x : ℝ, |v a x|
  have hI_int : ∀ a : Fin d, Integrable (fun x : ℝ => |v a x|) :=
    fun a => (HalfLog.Collision.integrable (hv a)).abs
  have hF_lip : ∀ u₁ u₂ : Fin d → ℝ, |F u₁ - F u₂| ≤ (∑ a : Fin d, I a) * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    have hint1 : Integrable (fun x : ℝ => |∑ a : Fin d, u₁ a * v a x|) := by
      have h1 : Integrable (fun x : ℝ => ∑ a : Fin d, u₁ a * v a x) :=
        integrable_finsetSum _ fun a _ => (HalfLog.Collision.integrable (hv a)).const_mul (u₁ a)
      exact h1.abs
    have hint2 : Integrable (fun x : ℝ => |∑ a : Fin d, u₂ a * v a x|) := by
      have h2 : Integrable (fun x : ℝ => ∑ a : Fin d, u₂ a * v a x) :=
        integrable_finsetSum _ fun a _ => (HalfLog.Collision.integrable (hv a)).const_mul (u₂ a)
      exact h2.abs
    have hdiff : F u₁ - F u₂ =
        ∫ x : ℝ, (|∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|) :=
      (integral_sub hint1 hint2).symm
    rw [hdiff]
    have hpt : ∀ x : ℝ, |(|∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|)| ≤
        ∑ a : Fin d, ‖u₁ - u₂‖ * |v a x| := by
      intro x
      calc
        |(|∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|)|
          ≤ |(∑ a : Fin d, u₁ a * v a x) - ∑ a : Fin d, u₂ a * v a x| := abs_abs_sub_abs_le _ _
        _ = |∑ a : Fin d, (u₁ a - u₂ a) * v a x| := by
            rw [← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a : Fin d, |(u₁ a - u₂ a) * v a x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ‖u₁ - u₂‖ * |v a x| := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (u₁ - u₂) a) (abs_nonneg _)
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
      (fun x : ℝ => |∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|)
    rw [Real.norm_eq_abs] at hnorm
    have hmaj : Integrable (fun x : ℝ => ∑ a : Fin d, ‖u₁ - u₂‖ * |v a x|) :=
      integrable_finsetSum _ fun a _ => (hI_int a).const_mul _
    have hint_diff : Integrable (fun x : ℝ => |(|∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|)|) :=
      (hint1.sub hint2).abs
    have hle := integral_mono hint_diff hmaj hpt
    rw [integral_finsetSum _ fun a _ => (hI_int a).const_mul _] at hle
    simp_rw [integral_const_mul] at hle
    rw [← Finset.mul_sum, mul_comm] at hle
    have hnorm' : |∫ x : ℝ, (|∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|)| ≤
        ∫ x : ℝ, |(|∑ a : Fin d, u₁ a * v a x| - |∑ a : Fin d, u₂ a * v a x|)| := by
      simpa only [Real.norm_eq_abs] using hnorm
    exact hnorm'.trans hle
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let L := ∑ a : Fin d, I a
    have hL : 0 ≤ L := Finset.sum_nonneg fun a _ => integral_nonneg fun _ => abs_nonneg _
    refine ⟨ε / (L + 1), div_pos hε (by positivity), fun w hw => ?_⟩
    rw [Real.dist_eq]
    have h1 := hF_lip w u
    rw [dist_eq_norm] at hw
    have h2 : L * ‖w - u‖ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hw.le hL
    have h3 : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hne_sph : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    rw [Pi.norm_def]
    simp [Finset.sup_const Finset.univ_nonempty]
  have hcomp : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨u0, hu0_mem, hu0_min⟩ := hcomp.exists_isMinOn hne_sph hF_cont.continuousOn
  have hu0_norm : ‖u0‖ = 1 := by simpa [Metric.mem_sphere] using hu0_mem
  have hu0_ne : u0 ≠ 0 := by intro h; rw [h, norm_zero] at hu0_norm; norm_num at hu0_norm
  have hF_pos : 0 < F u0 := by
    let g : ℝ → ℝ := ∑ a : Fin d, u0 a • v a
    have hg_ker : ker g :=
      Finset.sum_induction (fun a => u0 a • v a) ker (fun _ _ => ker_add) ker_zero
        (fun a _ => ker_smul (u0 a) (hv a))
    have hg_ne : g ≠ 0 := by
      intro h0
      have hzero := (Fintype.linearIndependent_iff.mp hlin) u0 h0
      exact hu0_ne (funext hzero)
    obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, g x0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hg_ne (funext h)
    have hgx : ∀ x : ℝ, g x = ∑ a : Fin d, u0 a * v a x := fun x => by
      simp [g, Finset.sum_apply]
    change 0 < ∫ x : ℝ, |∑ a : Fin d, u0 a * v a x|
    simp_rw [← hgx]
    exact integral_pos_of_integrable_nonneg_ne_zero (hg_ker.2.1.1 0).continuous.abs
      (HalfLog.Collision.integrable hg_ker).abs (fun _ => abs_nonneg _) (abs_ne_zero.mpr hx0)
  refine ⟨F u0, hF_pos, fun u => ?_⟩
  by_cases hu : u = 0
  · subst hu; simp [F]
  · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : Fin d → ℝ := ‖u‖⁻¹ • u
    have hw_mem : w ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
    have hmin : F u0 ≤ F w := hu0_min hw_mem
    have hhom : F w = ‖u‖⁻¹ * F u := by
      dsimp only [F, w]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hpull : (∑ a : Fin d, (‖u‖⁻¹ * u a) * v a x) =
          ‖u‖⁻¹ * ∑ a : Fin d, u a * v a x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      change |∑ a : Fin d, (‖u‖⁻¹ * u a) * v a x| = _
      rw [hpull, abs_mul, abs_of_pos (inv_pos.mpr hnu)]
    rw [hhom] at hmin
    have := mul_le_mul_of_nonneg_left hmin hnu.le
    rwa [mul_comm (‖u‖) (F u0), ← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul] at this

def buildHist {d : ℕ} {Y : Type*} (Q : Fin d → Y → (Fin d → ℝ) → ℝ)
    (y : Y) (f₀ : ℝ → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => 0
  | k + 1 =>
    let prev := buildHist Q y f₀ k
    fun i => if i.val = k then read (Q i y prev) f₀ else prev i

lemma buildHist_prefix {d : ℕ} {Y : Type*} (Q : Fin d → Y → (Fin d → ℝ) → ℝ)
    (y : Y) (f₀ : ℝ → ℝ) {k : ℕ} {j : Fin d} (hj : j.val < k) :
    buildHist Q y f₀ (k + 1) j = buildHist Q y f₀ k j := by
  simp only [buildHist, ite_eq_right (Nat.ne_of_lt hj)]

lemma buildHist_prefix_le {d : ℕ} {Y : Type*} (Q : Fin d → Y → (Fin d → ℝ) → ℝ)
    (y : Y) (f₀ : ℝ → ℝ) {k m : ℕ} (hkm : k ≤ m) {j : Fin d} (hj : j.val < k) :
    buildHist Q y f₀ m j = buildHist Q y f₀ k j := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; omega
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hkm with hle | rfl
    · rw [buildHist_prefix Q y f₀ (lt_of_lt_of_le hj hle), ih hle]
    · rfl

lemma buildHist_spec {d : ℕ} {Y : Type*} (Q : Fin d → Y → (Fin d → ℝ) → ℝ)
    (hcausal : ∀ i y a b, (∀ j : Fin d, j < i → a j = b j) → Q i y a = Q i y b)
    (y : Y) (f₀ : ℝ → ℝ) :
    ∀ k : ℕ, ∀ i : Fin d, i.val < k →
      buildHist Q y f₀ k i = read (Q i y (buildHist Q y f₀ k)) f₀ := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [buildHist_prefix Q y f₀ hlt, ih i hlt]
      congr 1
      exact hcausal i y _ _ fun j hj =>
        (buildHist_prefix Q y f₀ (lt_trans hj hlt)).symm
    · simp only [buildHist, ite_eq_left heq]
      congr 1
      refine hcausal i y _ _ fun j hj => ?_
      have hjk : j.val < k := by omega
      exact (buildHist_prefix Q y f₀ hjk).symm

lemma distM_triangle (M : Finset ℕ) (f g : ℝ → ℝ) (u : ℕ → ℝ) :
    distM M f (fun n => g (node n)) ≤ distM M f u + distM M g u := by
  unfold distM
  have h1 : 0 ≤ Real.sqrt (∑ n ∈ M, (f (node n) - u n) ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (∑ n ∈ M, (g (node n) - u n) ^ 2) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (add_nonneg h1 h2)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq M (fun n => f (node n) - u n) (fun n => u n - g (node n))
  have hcs' : (∑ n ∈ M, (f (node n) - u n) * (u n - g (node n))) ≤
      Real.sqrt (∑ n ∈ M, (f (node n) - u n) ^ 2) *
      Real.sqrt (∑ n ∈ M, (g (node n) - u n) ^ 2) := by
    have heq2 : (∑ n ∈ M, (u n - g (node n)) ^ 2) = ∑ n ∈ M, (g (node n) - u n) ^ 2 :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [heq2] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsq)
  have hexp : (∑ n ∈ M, (f (node n) - g (node n)) ^ 2) =
      (∑ n ∈ M, (f (node n) - u n) ^ 2) + (∑ n ∈ M, (g (node n) - u n) ^ 2) +
      2 * ∑ n ∈ M, (f (node n) - u n) * (u n - g (node n)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

/-! ### Main proof of Uz02 -/

theorem uz02_main :
    ∀ M : Finset ℕ, (∀ n ∈ M, 1 ≤ n) → ∀ r : ℕ, r + 2 ≤ M.card →
    let W := fun f => ker f ∧ away M f ∧ (∀ j : ℕ, j ≤ r → mom j f = 0)
    let Y := (ℕ → ℝ) × (ℕ → ℝ)
    let data := fun f : ℝ → ℝ =>
      ((fun n : ℕ => if 1 ≤ n ∧ n ∉ M then f (node n) else 0),
       (fun j : ℕ => if j ≤ r then mom j f else 0))
    let distM' := fun (f : ℝ → ℝ) (a : ℕ → ℝ) => Real.sqrt (∑ n ∈ M, (f (node n) - a n) ^ 2)
    ∃ d q : ℕ, 0 < d ∧ 0 < q ∧ basisProp W d ∧
      (∀ h, W h → h ≠ 0 → ∃ j : ℕ, j ≤ q ∧ mom j h ≠ 0) ∧
      (∃ h, W h ∧ mom q h ≠ 0 ∧ ∀ j : ℕ, j < q → mom j h = 0) ∧
      ∃ c C τ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
      ∀ τ ε : ℝ, 0 < τ → τ ≤ τ₀ → 0 ≤ ε →
      let p := min 1 (ε / τ ^ (2 * q))
      let hist := Fin d → ℝ
      let valid := fun (Q : Fin d → Y → hist → ℝ) =>
        (∀ i y a, Q i y a ∈ Set.Icc 0 τ) ∧
        (∀ i y a b, (∀ j : Fin d, j < i → a j = b j) → Q i y a = Q i y b)
      let obs := fun (Q : Fin d → Y → hist → ℝ) (f : ℝ → ℝ) (a : hist) =>
        ∀ i : Fin d, |a i - read (Q i (data f) a) f| ≤ ε
      let fixed := fun (i : Fin d) (_ : Y) (_ : hist) => ((i.val : ℝ) + 1) * τ / d
      (∀ Q, valid Q → ∀ out : Y → hist → ℕ → ℝ,
        ∃ f, pos f ∧ ∃ a, obs Q f a ∧ c * p ≤ distM' f (out (data f) a)) ∧
      (valid fixed ∧ ∃ out : Y → hist → ℕ → ℝ, ∀ f, pos f → ∀ a, obs fixed f a →
        distM' f (out (data f) a) ≤ C * p) := by
  intro M hM r hcard W Y data distM'
  have : FiniteDimensional ℝ (subW M r) := finiteDimensional_subW M r
  set d := Module.finrank ℝ (subW M r)
  have hd_pos : 0 < d := finrank_subW_pos hM hcard
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  obtain ⟨q, hq_pos, hall_sub, hex_q_sub, jp, v, hjp_mono, hjp_le, hv_mom, ⟨a0, ha0⟩,
    hv_lin, hv_span⟩ := exists_echelon_basis hM hcard
  let b : Fin d → (ℝ → ℝ) := fun a => (v a).1
  have hb_ker : ∀ a : Fin d, ker (b a) := fun a => (v a).2.1
  have hb_lin : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    apply Fintype.linearIndependent_iff.mp hv_lin u
    apply Subtype.ext
    simpa [b] using hu
  have hbasis : basisProp W d := by
    refine ⟨b, hb_lin, fun h => ?_⟩
    constructor
    · intro hW
      have hmem : (⟨h, hW⟩ : subW M r) ∈ Submodule.span ℝ (Set.range v) := by
        rw [hv_span]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨u, hu⟩ := hmem
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨u, ?_⟩
      simpa [b] using congrArg Subtype.val hu
    · intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨u, rfl⟩ := hmem
      have hsub : (∑ a : Fin d, u a • v a : subW M r).1 = ∑ a : Fin d, u a • b a := by
        simp [b]
      rw [← hsub]
      exact (∑ a : Fin d, u a • v a : subW M r).2
  have hall : ∀ h, W h → h ≠ 0 → ∃ j : ℕ, j ≤ q ∧ mom j h ≠ 0 := by
    intro h hW hne
    exact hall_sub ⟨h, hW⟩ (fun h0 => hne (congrArg Subtype.val h0))
  have hex_q : ∃ h, W h ∧ mom q h ≠ 0 ∧ ∀ j : ℕ, j < q → mom j h = 0 := by
    obtain ⟨h, h1, h2⟩ := hex_q_sub
    exact ⟨h.1, h.2, h1, h2⟩
  -- Prepare positive base density f₀ and shift direction h₀ = b a0
  let h₀ : ℝ → ℝ := b a0
  have hh₀_W : W h₀ := (v a0).2
  have hh₀_ker : ker h₀ := hh₀_W.1
  have hh₀_momq : mom q h₀ = 1 := by simpa [h₀, b, ha0] using (hv_mom a0).1
  have hh₀_momlt : ∀ j < q, mom j h₀ = 0 := by simpa [h₀, b, ha0] using (hv_mom a0).2
  obtain ⟨f₀, hf₀_ker, hf₀_prob, s_pos, hs_pos, hshift_pos⟩ :=
    HalfLog.Collision.positive_shift HalfLog.positive_kernel hh₀_ker
  -- Also ensure f₀ - s*h₀ > 0 for s ≤ s_max using symmetric bound on h₀
  obtain ⟨base_b, hbase_ker, c_base, hc_base, hbase_low⟩ := HalfLog.positive_kernel
  have hbase_pos : ∀ x : ℝ, 0 < base_b x := fun x =>
    (mul_pos hc_base (Real.exp_pos _)).trans_le (hbase_low x)
  have hmass_base : 0 < ∫ x : ℝ, base_b x :=
    integral_pos_of_integrable_nonneg_ne_zero (hbase_ker.2.1.1 0).continuous
      (HalfLog.Collision.integrable hbase_ker) (fun x => (hbase_pos x).le) (hbase_pos 0).ne'
  let invM : ℝ := (∫ x : ℝ, base_b x)⁻¹
  have hinvM : 0 < invM := inv_pos.mpr hmass_base
  let p₀ : ℝ → ℝ := invM • base_b
  have hp₀_ker : ker p₀ := ker_smul invM hbase_ker
  have hp₀_low : ∀ x : ℝ, (invM * c_base) * Real.exp (-|x|) ≤ p₀ x := fun x => by
    change invM * c_base * Real.exp (-|x|) ≤ invM * base_b x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbase_low x) hinvM.le
  have hp₀_pos : pos p₀ := by
    refine ⟨hp₀_ker, fun x => (mul_pos (mul_pos hinvM hc_base) (Real.exp_pos _)).trans_le (hp₀_low x), ?_⟩
    unfold mom p₀
    simp only [mul_zero, pow_zero, one_mul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hmass_base.ne'
  obtain ⟨Ch₀, hCh₀, hbd_h₀⟩ := HalfLog.Collision.value_bound hh₀_ker
  let s_max : ℝ := min 1 ((invM * c_base) / (2 * Ch₀))
  have hs_max : 0 < s_max := lt_min zero_lt_one (div_pos (mul_pos hinvM hc_base) (by positivity))
  have hp₀_shift : ∀ s : ℝ, |s| ≤ s_max → pos (p₀ + s • h₀) := by
    intro s hs
    refine ⟨ker_add hp₀_ker (ker_smul s hh₀_ker), fun x => ?_, ?_⟩
    · change 0 < p₀ x + s * h₀ x
      have h1 : |s * h₀ x| ≤ ((invM * c_base) / 2) * Real.exp (-|x|) := by
        rw [abs_mul]
        have hs' : |s| ≤ (invM * c_base) / (2 * Ch₀) := hs.trans (min_le_right _ _)
        calc
          |s| * |h₀ x| ≤ ((invM * c_base) / (2 * Ch₀)) * (Ch₀ * Real.exp (-|x|)) :=
            mul_le_mul hs' (hbd_h₀ x) (abs_nonneg _) (by positivity)
          _ = ((invM * c_base) / 2) * Real.exp (-|x|) := by field_simp [hCh₀.ne']
      have h2 := neg_le_abs (s * h₀ x)
      have h3 := hp₀_low x
      have hexp := Real.exp_pos (-|x|)
      have hcb := mul_pos hinvM hc_base
      nlinarith
    · rw [mom_add hp₀_ker (ker_smul s hh₀_ker), hp₀_pos.2.2, mom_smul,
        hh₀_momlt 0 hq_pos, mul_zero, add_zero]
  -- Bound |read t h₀| ≤ K₀ * t^(2q) on [0, 1/2]
  obtain ⟨K_rem₀, hK_rem₀, hrem₀⟩ := read_taylor_bound hh₀_ker q hh₀_momlt
  let K₀ : ℝ := 1 / ((2 * q).factorial : ℝ) + K_rem₀
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  have hread_h₀ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → |read t h₀| ≤ K₀ * t ^ (2 * q) := by
    intro t ht0 ht1
    have hr := hrem₀ t ht0 ht1
    rw [hh₀_momq] at hr
    have htri := abs_sub_abs_le_abs_sub (read t h₀) (1 / ((2 * q).factorial : ℝ) * t ^ (2 * q))
    have ht2 : t ^ (2 * q + 2) ≤ t ^ (2 * q) := by
      rw [pow_add]
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_right (pow_nonneg ht0 _) htsq
    have hpos_lead : 0 ≤ 1 / ((2 * q).factorial : ℝ) * t ^ (2 * q) := by positivity
    rw [abs_of_nonneg hpos_lead] at htri
    unfold K₀
    nlinarith
  -- Norm of h₀ on M is positive
  have hh₀_M_pos : 0 < Real.sqrt (∑ n ∈ M, (h₀ (node n)) ^ 2) := by
    rw [Real.sqrt_pos]
    have hne : h₀ ≠ 0 := by
      intro h0
      rw [h0, mom_zero_fun] at hh₀_momq
      norm_num at hh₀_momq
    have hex_n : ∃ n ∈ M, h₀ (node n) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hne
      apply ker_unique_of_nodes hh₀_ker
      intro n hn
      by_cases hnm : n ∈ M
      · exact hno n hnm
      · exact hh₀_W.2.1 n hn hnm
    obtain ⟨n₀, hn₀, hne₀⟩ := hex_n
    exact Finset.sum_pos' (fun n _ => sq_nonneg _) ⟨n₀, hn₀, sq_pos_of_ne_zero hne₀⟩
  -- Prepare generalized Vandermonde matrix T₀ and Taylor remainder for each basis element b a
  let α : Fin d → ℝ := fun i => ((i.val : ℝ) + 1) / (d : ℝ)
  have hα_pos : ∀ i : Fin d, 0 < α i := fun i => by unfold α; positivity
  have hα_le1 : ∀ i : Fin d, α i ≤ 1 := fun i => by
    unfold α
    rw [div_le_one hd_posR]
    have hi : i.val + 1 ≤ d := i.isLt
    exact_mod_cast hi
  have hα_mono : StrictMono α := by
    intro i j hij
    unfold α
    apply div_lt_div_of_pos_right _ hd_posR
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  let β : Fin d → ℝ := fun i => (α i) ^ 2
  have hβ_pos : ∀ i : Fin d, 0 < β i := fun i => sq_pos_of_pos (hα_pos i)
  have hβ_mono : StrictMono β := fun i j hij =>
    sq_lt_sq' (by linarith [hα_pos i, hα_pos j]) (hα_mono hij)
  let T₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u i => ∑ a : Fin d, u a * (β i) ^ (jp a)
      map_add' := fun u₁ u₂ => by
        ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s u => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hT₀_inj : Function.Injective T₀ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact gen_vandermonde_injective d jp hjp_mono β hβ_mono hβ_pos u (fun i => congrFun hu i)
  obtain ⟨δ, hδ_pos, hT₀_low⟩ := norm_le_of_injective_lin T₀ hT₀_inj
  -- Taylor remainder for each b a
  choose Ka hKa_pos hKa_bd using fun a : Fin d => read_taylor_bound (hb_ker a) (jp a) (hv_mom a).2
  let Kmax : ℝ := ∑ a : Fin d, Ka a * ((2 * jp a).factorial : ℝ)
  have hKmax_pos : 0 < Kmax := by
    have : Nonempty (Fin d) := ⟨a0⟩
    exact Finset.sum_pos (fun a _ => mul_pos (hKa_pos a) (by positivity)) Finset.univ_nonempty
  -- L¹ norm equivalence on W
  obtain ⟨m₀, hm₀_pos, hl1_low⟩ := l1_norm_lower_on_basis hb_ker hb_lin
  let B_node : ℝ := ∑ a : Fin d, Real.sqrt (∑ n ∈ M, (b a (node n)) ^ 2)
  have hB_node_nn : 0 ≤ B_node := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  -- Choose constants c, C, τ₀
  let c : ℝ := min s_max (1 / K₀) * Real.sqrt (∑ n ∈ M, (h₀ (node n)) ^ 2)
  have hc_pos : 0 < c := mul_pos (lt_min hs_max (div_pos zero_lt_one hK₀)) hh₀_M_pos
  let τ₀ : ℝ := min (1 / 2) (Real.sqrt (δ / Kmax))
  have hτ₀_pos : 0 < τ₀ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hδ_pos hKmax_pos))
  have hτ₀_lt1 : τ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτ₀_le_half : τ₀ ≤ 1 / 2 := min_le_left _ _
  have hτ₀_sq : Kmax * τ₀ ^ 2 ≤ δ := by
    have h1 : τ₀ ≤ Real.sqrt (δ / Kmax) := min_le_right _ _
    have h2 : τ₀ ^ 2 ≤ δ / Kmax := by
      calc
        τ₀ ^ 2 ≤ (Real.sqrt (δ / Kmax)) ^ 2 := sq_le_sq' (by linarith) h1
        _ = δ / Kmax := Real.sq_sqrt (div_pos hδ_pos hKmax_pos).le
    exact (le_div_iff₀' hKmax_pos).mp h2
  let C1 : ℝ := (2 / m₀) * B_node + 1
  let C2 : ℝ := (2 * ((2 * q).factorial : ℝ) / δ) * B_node + 1
  let C : ℝ := max C1 C2
  have hC_pos : 0 < C := lt_of_lt_of_le (by unfold C1; positivity) (le_max_left _ _)
  refine ⟨d, q, hd_pos, hq_pos, hbasis, hall, hex_q, c, C, τ₀, hc_pos, hC_pos, hτ₀_pos, hτ₀_lt1, ?_⟩
  intro τ ε hτ_pos hτ_le hε_nn p hist valid obs fixed
  have hτ_half : τ ≤ 1 / 2 := hτ_le.trans hτ₀_le_half
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt hτ_le hτ₀_lt1
  constructor
  · -- LOWER BOUND
    intro Q hQ out
    let s : ℝ := min s_max (ε / (K₀ * τ ^ (2 * q)))
    have hs_nn : 0 ≤ s := le_min hs_max.le (div_nonneg hε_nn (by positivity))
    have hs_le_max : |s| ≤ s_max := by rw [abs_of_nonneg hs_nn]; exact min_le_left _ _
    have hs_neg_le : |-s| ≤ s_max := by rw [abs_neg]; exact hs_le_max
    have hs_ge_p : min s_max (1 / K₀) * p ≤ s := by
      dsimp only [p, s]
      by_cases hcmp : 1 ≤ ε / τ ^ (2 * q)
      · rw [min_eq_left hcmp, mul_one]
        refine le_min (min_le_left _ _) ?_
        have h1 : 1 / K₀ ≤ (ε / τ ^ (2 * q)) / K₀ := div_le_div_of_nonneg_right hcmp hK₀.le
        have heq : (ε / τ ^ (2 * q)) / K₀ = ε / (K₀ * τ ^ (2 * q)) := by
          rw [div_div, mul_comm]
        rw [← heq]
        exact (min_le_right _ _).trans h1
      · push Not at hcmp
        rw [min_eq_right hcmp.le]
        refine le_min ?_ ?_
        · have hpos_m : 0 ≤ min s_max (1 / K₀) := le_min hs_max.le (by positivity)
          exact (mul_le_of_le_one_right hpos_m hcmp.le).trans (min_le_left _ _)
        · have h1 := mul_le_mul_of_nonneg_right (min_le_right s_max (1 / K₀))
            (div_nonneg hε_nn (by positivity : 0 ≤ τ ^ (2 * q)))
          have heq : 1 / K₀ * (ε / τ ^ (2 * q)) = ε / (K₀ * τ ^ (2 * q)) := by
            rw [one_div_mul_eq_div, div_div, mul_comm]
          linarith
    let f_plus : ℝ → ℝ := p₀ + s • h₀
    let f_minus : ℝ → ℝ := p₀ + (-s) • h₀
    have hf_plus : pos f_plus := hp₀_shift s hs_le_max
    have hf_minus : pos f_minus := hp₀_shift (-s) hs_neg_le
    have hdata_eq : ∀ t : ℝ, data (p₀ + t • h₀) = data p₀ := by
      intro t
      dsimp only [data]
      rw [Prod.mk.injEq]
      constructor
      · ext n
        split_ifs with hcond
        · change p₀ (node n) + t * h₀ (node n) = p₀ (node n)
          rw [hh₀_W.2.1 n hcond.1 hcond.2, mul_zero, add_zero]
        · rfl
      · ext j
        split_ifs with hj
        · rw [mom_add hp₀_ker (ker_smul t hh₀_ker) j, mom_smul t h₀ j, hh₀_W.2.2 j hj, mul_zero, add_zero]
        · rfl
    let a : hist := buildHist Q (data p₀) p₀ d
    have ha_eq : ∀ i : Fin d, a i = read (Q i (data p₀) a) p₀ := fun i =>
      buildHist_spec Q hQ.2 (data p₀) p₀ d i i.isLt
    have hobs_shift : ∀ t : ℝ, |t| ≤ s → obs Q (p₀ + t • h₀) a := by
      intro t ht i
      rw [hdata_eq t, ha_eq i]
      set qi := Q i (data p₀) a
      have hqi_mem : qi ∈ Set.Icc 0 τ := hQ.1 i (data p₀) a
      have hqi0 : 0 ≤ qi := hqi_mem.1
      have hqi_half : qi ≤ 1 / 2 := hqi_mem.2.trans hτ_half
      rw [read_add hp₀_ker (ker_smul t hh₀_ker) hqi0 hqi_half, read_smul t h₀ qi]
      have hsub : read qi p₀ - (read qi p₀ + t * read qi h₀) = -(t * read qi h₀) := by ring
      rw [hsub, abs_neg, abs_mul]
      have hpow : qi ^ (2 * q) ≤ τ ^ (2 * q) := pow_le_pow_left₀ hqi0 hqi_mem.2 _
      have hr : |read qi h₀| ≤ K₀ * τ ^ (2 * q) :=
        (hread_h₀ qi hqi0 hqi_half).trans (mul_le_mul_of_nonneg_left hpow hK₀.le)
      have ht_le : |t| ≤ ε / (K₀ * τ ^ (2 * q)) := ht.trans (min_le_right _ _)
      calc
        |t| * |read qi h₀| ≤ (ε / (K₀ * τ ^ (2 * q))) * (K₀ * τ ^ (2 * q)) :=
          mul_le_mul ht_le hr (abs_nonneg _) (div_nonneg hε_nn (by positivity))
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hobs_plus : obs Q f_plus a := hobs_shift s (by rw [abs_of_nonneg hs_nn])
    have hobs_minus : obs Q f_minus a := hobs_shift (-s) (by rw [abs_neg, abs_of_nonneg hs_nn])
    let u : ℕ → ℝ := out (data p₀) a
    have htri := distM_triangle M f_plus f_minus u
    have hdist_pm : distM M f_plus (fun n => f_minus (node n)) =
        2 * s * Real.sqrt (∑ n ∈ M, (h₀ (node n)) ^ 2) := by
      unfold distM
      have hsq : (∑ n ∈ M, (f_plus (node n) - f_minus (node n)) ^ 2) =
          (2 * s) ^ 2 * ∑ n ∈ M, (h₀ (node n)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        change (p₀ (node n) + s * h₀ (node n) - (p₀ (node n) + (-s) * h₀ (node n))) ^ 2 = _
        ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsum_ge : 2 * (c * p) ≤ distM' f_plus (out (data f_plus) a) +
        distM' f_minus (out (data f_minus) a) := by
      have hd1 : data f_plus = data p₀ := hdata_eq s
      have hd2 : data f_minus = data p₀ := hdata_eq (-s)
      rw [hd1, hd2]
      change 2 * (c * p) ≤ distM M f_plus u + distM M f_minus u
      have h1 : 2 * (c * p) ≤ 2 * s * Real.sqrt (∑ n ∈ M, (h₀ (node n)) ^ 2) := by
        unfold c
        have hmul := mul_le_mul_of_nonneg_right hs_ge_p hh₀_M_pos.le
        linarith
      linarith [htri, hdist_pm]
    by_cases hge : c * p ≤ distM' f_plus (out (data f_plus) a)
    · exact ⟨f_plus, hf_plus, a, hobs_plus, hge⟩
    · exact ⟨f_minus, hf_minus, a, hobs_minus, by linarith⟩
  · -- UPPER BOUND
    have hfixed_valid : valid fixed := by
      refine ⟨fun i _ _ => ?_, fun _ _ _ _ _ => rfl⟩
      dsimp only [fixed]
      constructor
      · positivity
      · have h1 : ((i.val : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast i.isLt
        rw [div_le_iff₀ hd_posR]
        exact (mul_le_mul_of_nonneg_right h1 hτ_pos.le).trans_eq (mul_comm _ _)
    refine ⟨hfixed_valid, ?_⟩
    let out : Y → hist → ℕ → ℝ := fun y a =>
      if hex : ∃ g : ℝ → ℝ, pos g ∧ data g = y ∧ obs fixed g a then
        fun n => (Classical.choose hex) (node n)
      else 0
    refine ⟨out, fun f hf a hobs_f => ?_⟩
    have hex : ∃ g : ℝ → ℝ, pos g ∧ data g = data f ∧ obs fixed g a := ⟨f, hf, rfl, hobs_f⟩
    let g := Classical.choose hex
    have hg_spec := Classical.choose_spec hex
    have hg : pos g := hg_spec.1
    have hdata_fg : data g = data f := hg_spec.2.1
    have hobs_g : obs fixed g a := hg_spec.2.2
    have hout_eq : out (data f) a = fun n => g (node n) := by
      dsimp only [out]; rw [dite_eq_left hex]
    rw [hout_eq]
    -- h = f - g lies in W
    let h : ℝ → ℝ := f - g
    have hh_W : W h := by
      refine ⟨ker_sub hf.1 hg.1, fun n hn hnm => ?_, fun j hj => ?_⟩
      · change f (node n) - g (node n) = 0
        have h1 := congrFun (congrArg Prod.fst hdata_fg) n
        dsimp only [data] at h1
        rw [ite_eq_left ⟨hn, hnm⟩, ite_eq_left ⟨hn, hnm⟩] at h1
        linarith
      · rw [mom_sub hf.1 hg.1 j]
        have h1 := congrFun (congrArg Prod.snd hdata_fg) j
        dsimp only [data] at h1
        rw [ite_eq_left hj, ite_eq_left hj] at h1
        linarith
    -- Expand h = ∑ u a • b a
    have hh_mem_span : (⟨h, hh_W⟩ : subW M r) ∈ Submodule.span ℝ (Set.range v) := by
      rw [hv_span]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hh_mem_span
    obtain ⟨u, hu_sub⟩ := hh_mem_span
    have hu : ∑ a : Fin d, u a • b a = h := by
      simpa [b] using congrArg Subtype.val hu_sub
    have hu_pt : ∀ x : ℝ, h x = ∑ a : Fin d, u a * b a x := fun x => by
      rw [← hu]; simp [Finset.sum_apply]
    -- Bound distM' f (g ∘ node) in terms of ‖u‖
    have hdist_le_u : distM' f (fun n => g (node n)) ≤ B_node * ‖u‖ := by
      dsimp only [distM']
      have hrew : ∀ n ∈ M, f (node n) - g (node n) = ∑ a : Fin d, u a * b a (node n) :=
        fun n _ => hu_pt (node n)
      -- Triangle inequality on l2 norm via induction on Finset
      have hl2_sum : ∀ s : Finset (Fin d),
          Real.sqrt (∑ n ∈ M, (∑ a ∈ s, u a * b a (node n)) ^ 2) ≤
          ∑ a ∈ s, |u a| * Real.sqrt (∑ n ∈ M, (b a (node n)) ^ 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j0 s hj0 ih =>
          simp_rw [Finset.sum_insert hj0]
          let f1 : ℝ → ℝ := fun x => u j0 * b j0 x
          let g1 : ℝ → ℝ := fun x => -(∑ j ∈ s, u j * b j x)
          have htri := distM_triangle M f1 g1 0
          unfold distM at htri
          simp only [Pi.zero_apply] at htri
          have hL : (∑ n ∈ M, (u j0 * b j0 (node n) + ∑ j ∈ s, u j * b j (node n)) ^ 2) =
              ∑ n ∈ M, (f1 (node n) - g1 (node n)) ^ 2 :=
            Finset.sum_congr rfl fun n _ => by dsimp only [f1, g1]; ring
          have hR1 : Real.sqrt (∑ n ∈ M, (f1 (node n) - 0) ^ 2) =
              |u j0| * Real.sqrt (∑ n ∈ M, (b j0 (node n)) ^ 2) := by
            have hsq : (∑ n ∈ M, (f1 (node n) - 0) ^ 2) =
                (u j0) ^ 2 * ∑ n ∈ M, (b j0 (node n)) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by dsimp only [f1]; ring
            rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
          have hR2 : Real.sqrt (∑ n ∈ M, (g1 (node n) - 0) ^ 2) =
              Real.sqrt (∑ n ∈ M, (∑ j ∈ s, u j * b j (node n)) ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun n _ => by dsimp only [g1]; ring
          rw [hL]
          linarith [htri, hR1, hR2, ih]
      calc
        Real.sqrt (∑ n ∈ M, (f (node n) - g (node n)) ^ 2)
          = Real.sqrt (∑ n ∈ M, (∑ a : Fin d, u a * b a (node n)) ^ 2) := by
              congr 1; exact Finset.sum_congr rfl fun n hn => by rw [hrew n hn]
        _ ≤ ∑ a : Fin d, |u a| * Real.sqrt (∑ n ∈ M, (b a (node n)) ^ 2) := hl2_sum Finset.univ
        _ ≤ ∑ a : Fin d, ‖u‖ * Real.sqrt (∑ n ∈ M, (b a (node n)) ^ 2) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (norm_le_pi_norm u a) (Real.sqrt_nonneg _)
        _ = B_node * ‖u‖ := by rw [← Finset.mul_sum, mul_comm]
    -- Part A: Bound by C1 (using ∫ |f - g| ≤ ∫ f + ∫ g = 2)
    have hbd1 : distM' f (fun n => g (node n)) ≤ C1 := by
      have hl1_2 : (∫ x : ℝ, |∑ a : Fin d, u a * b a x|) ≤ 2 := by
        have hcongr : (fun x : ℝ => |∑ a : Fin d, u a * b a x|) = fun x : ℝ => |h x| := by
          ext x; rw [hu_pt x]
        rw [hcongr]
        have hf_int : Integrable f := HalfLog.Collision.integrable hf.1
        have hg_int : Integrable g := HalfLog.Collision.integrable hg.1
        have hpt : ∀ x : ℝ, |h x| ≤ f x + g x := fun x => by
          change |f x - g x| ≤ f x + g x
          rw [abs_le]
          constructor <;> linarith [hf.2.1 x, hg.2.1 x]
        have hle := integral_mono (show Integrable (fun x : ℝ => |h x|) from (hf_int.sub hg_int).abs)
          (show Integrable (fun x : ℝ => f x + g x) from hf_int.add hg_int) hpt
        rw [integral_add hf_int hg_int] at hle
        have hmf : (∫ x : ℝ, f x) = 1 := by simpa [mom] using hf.2.2
        have hmg : (∫ x : ℝ, g x) = 1 := by simpa [mom] using hg.2.2
        linarith
      have hu_le : ‖u‖ ≤ 2 / m₀ := by
        rw [le_div_iff₀ hm₀_pos, mul_comm]
        exact (hl1_low u).trans hl1_2
      calc
        distM' f (fun n => g (node n)) ≤ B_node * ‖u‖ := hdist_le_u
        _ ≤ B_node * (2 / m₀) := mul_le_mul_of_nonneg_left hu_le hB_node_nn
        _ ≤ C1 := by unfold C1; linarith
    -- Part B: Bound by C2 * (ε / τ^(2q)) via generalized Vandermonde perturbation
    have hbd2 : distM' f (fun n => g (node n)) ≤ C2 * (ε / τ ^ (2 * q)) := by
      let w : Fin d → ℝ := fun a => u a * (τ ^ (2 * jp a) / ((2 * jp a).factorial : ℝ))
      have hobs_h : ∀ i : Fin d, |read (α i * τ) h| ≤ 2 * ε := by
        intro i
        have ht_eq : α i * τ = fixed i (data f) a := by unfold α fixed; ring
        have ht0 : 0 ≤ α i * τ := mul_nonneg (hα_pos i).le hτ_pos.le
        have ht_half : α i * τ ≤ 1 / 2 := (mul_le_of_le_one_left hτ_pos.le (hα_le1 i)).trans hτ_half
        rw [read_sub hf.1 hg.1 ht0 ht_half]
        have h1 := hobs_f i
        have h2 := hobs_g i
        rw [← ht_eq] at h1
        have ht_eq' : α i * τ = fixed i (data g) a := by unfold α fixed; ring
        rw [← ht_eq'] at h2
        have htri := abs_sub_le (read (α i * τ) f) (a i) (read (α i * τ) g)
        rw [abs_sub_comm (read (α i * τ) f) (a i)] at htri
        linarith
      have hpert : ∀ i : Fin d, |read (α i * τ) h - T₀ w i| ≤ (Kmax * τ ^ 2) * ‖w‖ := by
        intro i
        have ht0 : 0 ≤ α i * τ := mul_nonneg (hα_pos i).le hτ_pos.le
        have ht_half : α i * τ ≤ 1 / 2 := (mul_le_of_le_one_left hτ_pos.le (hα_le1 i)).trans hτ_half
        rw [← hu, read_sum Finset.univ (fun a _ => hb_ker a) u ht0 ht_half]
        dsimp only [T₀, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ a : Fin d,
            |u a * read (α i * τ) (b a) - w a * (β i) ^ (jp a)| ≤
            Ka a * ((2 * jp a).factorial : ℝ) * τ ^ 2 * ‖w‖ := by
          intro a
          have hrem := hKa_bd a (α i * τ) ht0 ht_half
          have hm1 : mom (jp a) (b a) = 1 := (hv_mom a).1
          rw [hm1] at hrem
          have hlead : w a * (β i) ^ (jp a) =
              u a * ((1 / ((2 * jp a).factorial : ℝ)) * (α i * τ) ^ (2 * jp a)) := by
            dsimp only [w, β]
            rw [mul_pow, ← pow_mul]
            ring
          rw [hlead, ← mul_sub, abs_mul]
          have hα_pow : (α i * τ) ^ (2 * jp a + 2) ≤ τ ^ (2 * jp a + 2) :=
            pow_le_pow_left₀ ht0 (mul_le_of_le_one_left hτ_pos.le (hα_le1 i)) _
          have h1 : |read (α i * τ) (b a) - 1 / ((2 * jp a).factorial : ℝ) * (α i * τ) ^ (2 * jp a)| ≤
              Ka a * τ ^ (2 * jp a + 2) :=
            hrem.trans (mul_le_mul_of_nonneg_left hα_pow (hKa_pos a).le)
          have hua : |u a| * τ ^ (2 * jp a) = |w a| * ((2 * jp a).factorial : ℝ) := by
            dsimp only [w]
            rw [abs_mul, abs_of_pos (by positivity : 0 < τ ^ (2 * jp a) / ((2 * jp a).factorial : ℝ))]
            have hfac_ne : ((2 * jp a).factorial : ℝ) ≠ 0 := by positivity
            field_simp [hfac_ne]
          calc
            |u a| * |read (α i * τ) (b a) - 1 / ((2 * jp a).factorial : ℝ) * (α i * τ) ^ (2 * jp a)|
              ≤ |u a| * (Ka a * τ ^ (2 * jp a + 2)) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = Ka a * (|u a| * τ ^ (2 * jp a)) * τ ^ 2 := by rw [pow_add]; ring
            _ = Ka a * (|w a| * ((2 * jp a).factorial : ℝ)) * τ ^ 2 := by rw [hua]
            _ = Ka a * ((2 * jp a).factorial : ℝ) * τ ^ 2 * |w a| := by ring
            _ ≤ Ka a * ((2 * jp a).factorial : ℝ) * τ ^ 2 * ‖w‖ :=
                mul_le_mul_of_nonneg_left (norm_le_pi_norm w a)
                  (mul_nonneg (mul_nonneg (hKa_pos a).le (by positivity)) (sq_nonneg τ))
        refine (Finset.sum_le_sum fun a _ => hterm a).trans_eq ?_
        simp_rw [← Finset.sum_mul, Kmax]
      have hTw_le : ‖T₀ w‖ ≤ 2 * ε + (Kmax * τ ^ 2) * ‖w‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        rw [Real.norm_eq_abs]
        have htri := abs_sub_abs_le_abs_sub (T₀ w i) (read (α i * τ) h)
        rw [abs_sub_comm] at htri
        have h1 := hobs_h i
        have h2 := hpert i
        linarith
      have hw_norm : ‖w‖ ≤ 2 * ε / δ := by
        have hlow := hT₀_low w
        have hsq : Kmax * τ ^ 2 ≤ δ :=
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hτ_le) hKmax_pos.le).trans hτ₀_sq
        have hmul : (Kmax * τ ^ 2) * ‖w‖ ≤ δ * ‖w‖ :=
          mul_le_mul_of_nonneg_right hsq (norm_nonneg w)
        rw [le_div_iff₀ hδ_pos]
        linarith
      have hu_norm : ‖u‖ ≤ (2 * ((2 * q).factorial : ℝ) / δ) * (ε / τ ^ (2 * q)) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro a
        rw [Real.norm_eq_abs]
        have hwa : |w a| ≤ 2 * ε / δ := (norm_le_pi_norm w a).trans hw_norm
        have htau_pow : τ ^ (2 * q) ≤ τ ^ (2 * jp a) :=
          pow_le_pow_of_le_one hτ_pos.le hτ_lt1.le (by have := hjp_le a; omega)
        have hfac_le : ((2 * jp a).factorial : ℝ) ≤ ((2 * q).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by have := hjp_le a; omega)
        have hua_eq : |u a| = |w a| * ((2 * jp a).factorial : ℝ) / τ ^ (2 * jp a) := by
          dsimp only [w]
          rw [abs_mul, abs_of_pos (by positivity : 0 < τ ^ (2 * jp a) / ((2 * jp a).factorial : ℝ))]
          have h1 : τ ^ (2 * jp a) ≠ 0 := (pow_pos hτ_pos _).ne'
          have h2 : ((2 * jp a).factorial : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
        rw [hua_eq]
        calc
          |w a| * ((2 * jp a).factorial : ℝ) / τ ^ (2 * jp a)
            ≤ (2 * ε / δ) * ((2 * q).factorial : ℝ) / τ ^ (2 * q) := by
              apply div_le_div₀ (by positivity)
                (mul_le_mul hwa hfac_le (by positivity) (by positivity))
                (pow_pos hτ_pos _) htau_pow
          _ = (2 * ((2 * q).factorial : ℝ) / δ) * (ε / τ ^ (2 * q)) := by ring
      calc
        distM' f (fun n => g (node n)) ≤ B_node * ‖u‖ := hdist_le_u
        _ ≤ B_node * ((2 * ((2 * q).factorial : ℝ) / δ) * (ε / τ ^ (2 * q))) :=
            mul_le_mul_of_nonneg_left hu_norm hB_node_nn
        _ ≤ C2 * (ε / τ ^ (2 * q)) := by
            unfold C2
            have hnn : 0 ≤ ε / τ ^ (2 * q) := div_nonneg hε_nn (by positivity)
            nlinarith
    -- Combine Part A and Part B
    dsimp only [p]
    by_cases hcmp : 1 ≤ ε / τ ^ (2 * q)
    · rw [min_eq_left hcmp, mul_one]
      exact hbd1.trans (le_max_left C1 C2)
    · push Not at hcmp
      rw [min_eq_right hcmp.le]
      exact hbd2.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2)
        (div_nonneg hε_nn (by positivity)))

end Uz02Proof

theorem Conjectures.TriangleLogSaving.Uz02 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
let mom := fun j (f : ℝ → ℝ) => ∫ x : ℝ, x^(2*(j:ℕ))*f x
let pos := fun f => ker f ∧ (∀ x, 0 < f x) ∧ mom 0 f = 1
let away := fun (M : Finset ℕ) (f : ℝ → ℝ) =>
 ∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = 0
let basis := fun (W : (ℝ → ℝ) → Prop) (d : ℕ) =>
 ∃ b : Fin d → (ℝ → ℝ), LinearIndependent ℝ b ∧
 (∀ h : ℝ → ℝ, W h ↔ h ∈ Submodule.span ℝ (Set.range b))
∀ M : Finset ℕ, (∀ n ∈ M, 1 ≤ n) → ∀ r : ℕ, r+2 ≤ M.card →
let W := fun f => ker f ∧ away M f ∧ (∀ j : ℕ, j ≤ r → mom j f = 0)
let Y := (ℕ → ℝ) × (ℕ → ℝ)
let data := fun f : ℝ → ℝ =>
 ((fun n : ℕ => if 1 ≤ n ∧ n ∉ M then f (node n) else 0),
  (fun j : ℕ => if j ≤ r then mom j f else 0))
let read := fun (t : ℝ) (f : ℝ → ℝ) => ∫ x : ℝ, Real.cosh (t*x)*f x
let distM := fun (f : ℝ → ℝ) (a : ℕ → ℝ) => Real.sqrt (∑ n ∈ M, (f (node n)-a n)^2)
∃ d q : ℕ, 0 < d ∧ 0 < q ∧ basis W d ∧
 (∀ h, W h → h ≠ 0 → ∃ j : ℕ, j ≤ q ∧ mom j h ≠ 0) ∧
 (∃ h, W h ∧ mom q h ≠ 0 ∧ ∀ j : ℕ, j < q → mom j h = 0) ∧
 ∃ c C τ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
 ∀ τ ε : ℝ, 0 < τ → τ ≤ τ₀ → 0 ≤ ε →
 let p := min 1 (ε/τ^(2*q))
 let hist := Fin d → ℝ
 let valid := fun (Q : Fin d → Y → hist → ℝ) =>
   (∀ i y a, Q i y a ∈ Set.Icc 0 τ) ∧
   (∀ i y a b, (∀ j : Fin d, j < i → a j = b j) → Q i y a = Q i y b)
 let obs := fun (Q : Fin d → Y → hist → ℝ) (f : ℝ → ℝ) (a : hist) =>
   ∀ i : Fin d, |a i - read (Q i (data f) a) f| ≤ ε
 let fixed := fun (i : Fin d) (_ : Y) (_ : hist) => ((i.val:ℝ)+1)*τ/d
 (∀ Q, valid Q → ∀ out : Y → hist → ℕ → ℝ,
    ∃ f, pos f ∧ ∃ a, obs Q f a ∧ c*p ≤ distM f (out (data f) a)) ∧
 (valid fixed ∧ ∃ out : Y → hist → ℕ → ℝ, ∀ f, pos f → ∀ a, obs fixed f a →
    distM f (out (data f) a) ≤ C*p)) :=
  Uz02Proof.uz02_main
