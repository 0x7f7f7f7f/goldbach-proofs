import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.FourierTools
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.MarkTheory
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LeafDichotomy

-- SPDX-License-Identifier: Apache-2.0
-- Includes changes from the Apache-2.0 quartic-2 development (gb_agoc_zfourth2_acct1).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Balancing the weighted logarithmic length in each archimedean place. -/

noncomputable section
open Finset Filter Quartic3.Rank
open scoped Classical BigOperators Topology
namespace Quartic3.Fejer

variable {t : ℝ}

def gear (t : ℝ) (i : Axis) (n : ℕ) := fitter t (axisBox i (span (step t) n))

theorem Root.gear_bound (r : Root t) (i : Axis) (n : ℕ) (j : Axis) :
    (mesh (step t) n : ℝ) * |place t (gear t i n) j| ≤
       factor t * (if j = i then Real.exp (span (step t) n / (mult j:ℝ)) else 1) :=
  mesh_balance (i := i) (n := n) (a := place t (gear t i n))
    r.step_pos.le (r.fitter_bound _ (axisBox_sum _ _)) j

lemma Root.abs_place_pow (r : Root t) (a : Expo) (n : ℕ) (j : Axis) :
    |place t (a^n) j| = |place t a j|^n := by
  rw [← zpow_natCast,r.place_zpow,abs_zpow,zpow_natCast]

/-- Translate the test along a fixed expanding action. This works also when the
selected coordinate is a complex place. -/
lemma Root.shift_bound (r : Root t) (i : Axis) :
    ∃ d : ℕ, ∀ n : ℕ, ∀ j : Axis,
      (mesh (step t) n:ℝ) * |place t (gear t i n * (grow^d)^(n-1)) j| ≤
        factor t * (if j = 0 then |place t (grow^(d+1)) 0|^(n-1) else 1) := by
  have hh (j : Axis) (hj : |place t grow j| < 1) :
      ∀ᶠ d : ℕ in atTop, |place t grow j|^d ≤ Real.exp (-step t) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hj).eventually
      (ge_mem_nhds (Real.exp_pos _))
  obtain ⟨d,h₁,h₂⟩ := ((hh 1 r.grow1).and (hh 2 r.grow2)).exists
  refine ⟨d,fun n j => ?_⟩
  have hp := (factor_pos t).le
  have hw : (1:ℝ) ≤ mult j := by exact_mod_cast mult_pos j
  have hs : 0 ≤ span (step t) n := mul_nonneg (Nat.cast_nonneg _) r.step_pos.le
  have hb : (mesh (step t) n:ℝ) * |place t (gear t i n) j| ≤
      factor t * Real.exp (step t)^(n-1) := by
    refine (r.gear_bound i n j).trans (mul_le_mul_of_nonneg_left ?_ hp)
    rw [← Real.exp_nat_mul]
    split
    · exact Real.exp_le_exp.mpr (div_le_self hs hw)
    · exact Real.one_le_exp_iff.mpr hs
  rw [r.place_mul,abs_mul,←mul_assoc,r.abs_place_pow,r.abs_place_pow]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hp
  split
  next hj =>
    subst j
    have ht : Real.exp (step t) = |place t grow 0| :=
      Real.exp_log (abs_pos.mpr (r.place_ne _ _))
    rw [ht,r.abs_place_pow,pow_succ' _ d]
  next hj =>
    apply pow_le_one₀ (by positivity)
    have hd : |place t grow j|^d ≤ Real.exp (-step t) := by
      fin_cases j
      · exact (hj rfl).elim
      · exact h₁
      · exact h₂
    exact (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])

def dial (r : Root t) (i : Axis) : ∀ n, Tile t n → Torus → ℝ :=
  gridTest (mesh (step t)) (aligned r.frame.model (gear t i)
    (fun j x => chi x (axisVec j)))

theorem dial_cont (r : Root t) (i : Axis) (n : ℕ) (j : Tile t n) :
    Continuous (dial r i n j) :=
  gridTest_cont (fun k a => (continuous_chi (axisVec a)).comp
    (r.frame.model.op (gear t i k)).continuous) n j

theorem dial_sum (r : Root t) (i : Axis) (n : ℕ) (x : Torus) :
    ∑ j, dial r i n j x = 1 := gridTest_sum (fun _ _ _ => chi_norm _ _) n x

theorem dial_nonneg (r : Root t) (i : Axis) (n : ℕ) (j : Tile t n) (x : Torus) :
    0 ≤ dial r i n j x :=
  gridTest_nonneg _ _ _ _

end Quartic3.Fejer

end
end

section

/-! Any sparse tag choice has small mass on every real line component. -/

noncomputable section
open Finset Filter Quartic3.Rank MeasureTheory
open scoped Classical BigOperators Topology
namespace Quartic3.Fejer

open scoped ComplexConjugate

variable {t γ ε : ℝ} {n : ℕ}
variable {ν : Measure Torus} [IsFiniteMeasure ν] {i : RayAxis}

/-- Orthogonality on one real line already suffices for these finite averages. -/
theorem Root.line_beam (r : Root t) (h : r.frame.model.LineInvariant i ν)
    {J : Type} [Fintype J] [Nonempty J] (w : J → Quad) (hw : Function.Injective w)
    (β : J → ℂ) (hb : ∀ j, ‖β j‖ = 1) :
    (∫ x, ‖circle univ w β (chi x)‖ ^ 2 ∂ν) = ν.real Set.univ / Fintype.card J := by
  let u (j : J) (x : Torus) := β j * chi x (w j)
  have hu (j : J) (x : Torus) : ‖u j x‖ = 1 := by
    rw [show u j x = β j * chi x (w j) from rfl, norm_mul,hb,chi_norm,mul_one]
  have hc (j : J) : Continuous (u j) := continuous_const.mul (continuous_chi _)
  have ho (j k : J) (hne : j ≠ k) : (∫ x, u j x * conj (u k x) ∂ν) = 0 := by
    have hn := sub_ne_zero.mpr (hw.ne hne)
    have he (x : Torus) : u j x * conj (u k x) =
        (β j * conj (β k)) * chi x (w j - w k) := by
      simp only [u,chi_sub,map_mul]
      ring
    simp_rw [he]
    rw [integral_const_mul,Marked.line_zero h hn,mul_zero]
  have hprod (j k : J) : Integrable (fun x => u j x * conj (u k x)) ν :=
    ((hc j).mul (hc k).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrow (j : J) : Integrable (fun x => ∑ k, u j x * conj (u k x)) ν :=
    integrable_finsetSum _ fun k _ => hprod j k
  have hrow' (j : J) (hj : j ∈ univ) :
      (∫ x, ∑ k, u j x * conj (u k x) ∂ν) = (ν.real Set.univ : ℂ) := by
    rw [integral_finsetSum _ (fun k _ => hprod j k),
      sum_eq_single_of_mem j hj (fun k _ hkj => ho _ _ hkj.symm)]
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one,
      integral_const,Complex.real_smul,mul_one]
  have hx : (∫ x, ‖∑ j, u j x‖ ^ 2 ∂ν) = (Fintype.card J:ℝ) * ν.real Set.univ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => hrow j), Finset.sum_congr rfl hrow']
    simp
  simp only [circle, expect_eq_sum_div_card, card_univ, norm_div, Complex.norm_natCast, div_pow]
  change (∫ x, ‖∑ j, u j x‖ ^ 2 / _ ∂ν) = _
  rw [integral_div,hx]
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := J))
  field_simp

theorem Root.line_dial (r : Root t) (h : r.frame.model.LineInvariant i ν) (a : Axis)
    (n : ℕ) (j : Tile t n) :
    (∫ x, dial r a n j x ∂ν) = ν.real Set.univ / Fintype.card (Tile t n) := by
  let v (k : Coord) := act (gear t a n) (axisVec k)
  have he (x : Torus) : dial r a n j x = ‖beam (cube v) rootPhase j (chi x)‖ ^ 2 := by
    rw [cube_weight]
    simp only [dial,gridTest,aligned, r.chi_act,v]
  have hi : Function.Injective (cube v : Tile t n → Quad) := by
    intro x y hv
    unfold v at hv
    rw [cube_map, cube_map] at hv
    exact cube_inj (act_inj _ hv)
  simp_rw [he]
  exact r.line_beam h _ hi (rootPhase j) (rootPhase_norm j)

theorem Root.line_sparse (r : Root t) (h : r.frame.model.LineInvariant i ν)
    (hm : ν.real Set.univ ≤ 1) (a : Axis) (d : Choice (Tile t) n γ) :
    (∫ x, d.test (dial r a) x ∂ν) ≤ Real.exp (γ*d.length) /
      Fintype.card (Tile t d.length) := by
  unfold Choice.test
  rw [integral_finsetSum _ (fun j _ => (dial_cont r a _ j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [r.line_dial h,sum_const,nsmul_eq_mul,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hm).trans (by linarith [d.size])

theorem Root.line_uniform (r : Root t) (hγ : γ < step t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : Axis) (d : Choice (Tile t) n γ)
      (ν : Measure Torus) [IsFiniteMeasure ν] (i : RayAxis), r.frame.model.LineInvariant i ν →
      ν.real Set.univ ≤ 1 → (∫ x, d.test (dial r a) x ∂ν) ≤ ε := by
  have hp := sub_pos.mpr hγ
  let C := step t + 4 * Real.log 2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((C-Real.log ε)/(step t-γ)))] with n hn a d ν hν i h hm
  have hl := (div_le_iff₀ hp).mp (hn.trans (Nat.cast_le.mpr d.length_ge))
  refine (r.line_sparse h hm a d).trans ?_
  have hN : (0:ℝ) < Fintype.card (Tile t d.length) := by positivity
  rw [div_le_iff₀ hN,←Real.log_le_log_iff (Real.exp_pos _) (mul_pos he hN),Real.log_exp,
    Real.log_mul he.ne' hN.ne']
  change γ * d.length ≤ Real.log ε + meshScore (step t) d.length
  unfold C at hl
  linarith [meshScore_lower r.step_pos.le d.length]

end Quartic3.Fejer

end
end

section

/-! A sparse probe can be recovered at any of the three places. -/

noncomputable section
open Finset Filter Quartic3.Rank MeasureTheory
open scoped Classical BigOperators Topology
namespace Quartic3.Fejer

variable {t γ ε : ℝ} {r : Root t}
variable {μ : Measure Torus} [IsProbabilityMeasure μ]

structure SparseProbe (r : Root t) (ε : ℝ) where
  test : Torus → ℝ
  cont : Continuous test
  range : ∀ x, 0 ≤ test x ∧ test x ≤ 1
  flat : ∀ (ν : Measure Torus) [IsFiniteMeasure ν] (i : RayAxis),
    r.frame.model.LineInvariant i ν → ν.real Set.univ ≤ 1 → (∫ x, test x ∂ν) ≤ ε

lemma torus_int {f : Torus → ℝ} (hc : Continuous f) (ν : Measure Torus) [IsFiniteMeasure ν] :
    Integrable f ν := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem SparseProbe.recover (s : SparseProbe r ε)
    {i : RayAxis} {E : Set Torus} (hE : MeasurableSet E)
    (hl : r.frame.model.LineInvariant i (μ.restrict E)) {f : Torus → ℝ}
    (hc : Continuous f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hm : (∫ x in E, f x ∂μ) ≤ ε)
    (hk : μ.real Eᶜ - 2 * ε ≤ ∫ x, f x ∂μ) :
    (∫ x, s.test x * (1 - f x) ∂μ) ≤ 4*ε := by
  have hs := s.flat (μ.restrict E) i hl (by
    rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact measureReal_le_one)
  let g (x : Torus) := s.test x * (1 - f x)
  have hg : Continuous g := s.cont.mul (continuous_const.sub hc)
  have ha : (∫ x in E, g x ∂μ) ≤ ε :=
    (integral_mono (torus_int hg _) (torus_int s.cont _) (fun x =>
      mul_le_of_le_one_right (s.range x).1 (sub_le_self _ (hf x).1))).trans hs
  have hb : (∫ x in Eᶜ, g x ∂μ) ≤ (∫ x in Eᶜ, 1 - f x ∂μ) :=
    integral_mono (torus_int hg _) ((integrable_const _).sub (torus_int hc _)) (fun x =>
      mul_le_of_le_one_left (sub_nonneg.mpr (hf x).2) (s.range x).2)
  rw [integral_sub (integrable_const _) (torus_int hc _), setIntegral_const,smul_eq_mul,
    mul_one] at hb
  have hh := integral_add_measure (torus_int hc (μ.restrict E)) (torus_int hc (μ.restrict Eᶜ))
  rw [Measure.restrict_add_restrict_compl hE] at hh
  have hh' := integral_add_measure (torus_int hg (μ.restrict E)) (torus_int hg (μ.restrict Eᶜ))
  rw [Measure.restrict_add_restrict_compl hE] at hh'
  change (∫ x, g x ∂μ) ≤ _
  linarith only [ha,hb,hh,hh',hm,hk]

/-- Recovery in one direction with a freely chosen sufficiently long length. -/
theorem SparseProbe.one_axis (s : SparseProbe r ε)
    (hμ : r.frame.model.Invariant μ) (hγ : 0 < γ) (hγ' : γ < step t)
    (he : 0 < ε) (he' : ε ≤ 1) (i : Axis) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Finset (Tile t n), (U.card:ℝ)+1 ≤ Real.exp (γ*n) ∧
      (∫ x, s.test x * (1 - ∑ j ∈ U, dial r i n j x) ∂μ) ≤ 4*ε := by
  have : Countable Expo := (inferInstance : Countable (ℤ × ℤ × ZMod 2))
  obtain ⟨d₀,hd⟩ := r.shift_bound i
  let G := grow^(d₀+1)
  let v (n : ℕ) := (grow^d₀)^(n-1)
  let u (n : ℕ) := gear t i n * v n
  have hdir : Expands (r.frame.model.α G) 0 := by
    constructor
    · change 1 < |r.frame.model.r (grow^(d₀+1)) 0|
      rw [Model.α_pow, abs_pow]
      exact one_lt_pow₀ r.expands.1 (Nat.succ_ne_zero _)
    · unfold G
      rw [Model.diag_pow,cut_pow]
      exact (norm_pow_le _ _).trans_lt (pow_lt_one₀ (norm_nonneg _) r.expands.2 (Nat.succ_ne_zero _))
  obtain ⟨E,w⟩ := r.frame.model.split hμ hdir
  obtain ⟨H,hf⟩ := Model.Grid.fine_exists r.frame.model μ G
  obtain ⟨K,hK,hV⟩ := r.chi_lipschitz
  have hclose := aligned_close (m := mesh (step t)) (u := u)
    (V := fun j x => chi x (axisVec j)) hf (factor_pos t).le hK
    (Eventually.of_forall hd) hV
  obtain ⟨R,hR⟩ := grid_capture (fun _ _ _ => chi_norm _ _) he he' hclose
  have hl (_ : Unit) : lowComponent μ (r.frame.model.op G) H.tag (μ.real Eᶜ) := by
    intro hd
    obtain ⟨ν,hν,hi,hz,hdom⟩ := w.normalized hd rfl
    exact ⟨ν,hν,hi _,hz H.label,hdom⟩
  let q (n : ℕ) (j : Tile t n) (x : Torus) := dial r i n j (r.frame.model.op (v n) x)
  have eq : gridTest (mesh (step t)) (aligned r.frame.model u
      (fun j x => chi x (axisVec j))) = q := by
    funext n j x
    simp only [q,dial,gridTest,aligned,u,Model.op_mul]
  erw [eq] at hR
  have hs := shared_detector (fun _ : Unit => μ)
    (r.frame.model.op G).continuous.measurable hl H.label
    (fun _ => measureReal_le_one) hγ he (Nat.cast_nonneg R) q
    (fun n j x => dial_nonneg r i n j _) (fun n j _ => torus_int
      ((dial_cont r i n j).comp (r.frame.model.op (v n)).continuous) μ) hR
  filter_upwards [hs,r.line_uniform hγ' he] with n hn ht
  obtain ⟨U,hU,hu⟩ := hn
  let d : Choice (Tile t) n γ := ⟨⟨n,U⟩,le_rfl,hU⟩
  have heq := integral_map (μ := μ) (hμ (v n)).measurable.aemeasurable
    (d.test_cont (dial_cont r i)).aestronglyMeasurable
  rw [(hμ (v n)).map_eq] at heq
  refine ⟨U,hU,s.recover w.measurable w.line (d.test_cont (dial_cont r i))
    (d.test_bounds (dial_nonneg r i) (fun n x => (dial_sum r i n x).le)) ?_ ((hu ()).trans_eq heq.symm)⟩
  exact ht i d _ 0 w.line (by
    rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact measureReal_le_one)

end Quartic3.Fejer

end
end

section

/-! One sparse plan sees a given probe in all three directions at the same length. -/

noncomputable section
open Finset Filter Quartic3.Rank MeasureTheory
open scoped Classical BigOperators Topology
namespace Quartic3.Fejer

variable {t ε γ : ℝ} {n : ℕ}

structure Joint (K : ℕ → Type) (n : ℕ) (γ : ℝ) where
  length : ℕ
  high : n ≤ length
  keep : Axis → Finset (K length)
  size : ∀ i, ((keep i).card : ℝ) + 1 ≤ Real.exp (γ * length)

abbrev Plan (t : ℝ) (n : ℕ) (γ : ℝ) := Joint (Tile t) n γ

namespace Plan

variable (d : Plan t n γ) (r : Root t)

def choice (i : Axis) : Choice (Tile t) n γ := ⟨⟨d.length,d.keep i⟩,d.high,d.size i⟩

def eye (i : Axis) := (d.choice i).test (dial r i)

def test (x : Torus) := ∏ i, d.eye r i x

theorem eye_range (i : Axis) (x : Torus) : 0 ≤ d.eye r i x ∧ d.eye r i x ≤ 1 :=
  (d.choice i).test_bounds (dial_nonneg r i) (fun n x => (dial_sum r i n x).le) x

theorem eye_cont (i : Axis) : Continuous (d.eye r i) :=
  (d.choice i).test_cont (dial_cont r i)

theorem cont : Continuous (d.test r) :=
  continuous_finsetProd _ fun i _ => d.eye_cont r i

theorem test_range (x : Torus) : 0 ≤ d.test r x ∧ d.test r x ≤ 1 :=
  ⟨prod_nonneg fun i _ => (d.eye_range r i x).1,
    prod_le_one₀ (fun i _ => (d.eye_range r i x).1) (fun i _ => (d.eye_range r i x).2)⟩

theorem test_le (x : Torus) (i : Axis) : d.test r x ≤ d.eye r i x := by
  unfold test
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (d.eye_range r i x).1
    (prod_le_one₀ (fun j _ => (d.eye_range r j x).1) (fun j _ => (d.eye_range r j x).2))

theorem gap (x : Torus) : 1 - d.test r x ≤ ∑ i, (1 - d.eye r i x) := by
  have h₀ := d.eye_range r 0 x
  have h₁ := d.eye_range r 1 x
  have h₂ := d.eye_range r 2 x
  rw [test,Fin.prod_univ_three,Fin.sum_univ_three]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₀.2) (sub_nonneg.mpr h₁.2),
    mul_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_left h₁.1 h₀.2).trans h₁.2)) (sub_nonneg.mpr h₂.2)]

end Plan

variable {r : Root t}

def SparseProbe.loss (s : SparseProbe r ε) (d : Plan t n γ) (x : Torus) :=
  s.test x * (1 - d.test r x)

theorem SparseProbe.loss_cont (s : SparseProbe r ε) (d : Plan t n γ) :
    Continuous (s.loss d) := s.cont.mul (continuous_const.sub (d.cont r))

theorem SparseProbe.common (s : SparseProbe r ε)
    {μ : Measure Torus} [IsProbabilityMeasure μ] (hμ : r.frame.model.Invariant μ)
    (hγ : 0 < γ) (hγ' : γ < step t) (he : 0 < ε) (he' : ε ≤ 1) (n : ℕ) :
    ∃ d : Plan t n γ, (∫ x, s.loss d x ∂μ) ≤ 12*ε := by
  have h := eventually_all.mpr (s.one_axis hμ hγ hγ' he he')
  obtain ⟨m,hm,hn⟩ := (h.and (eventually_ge_atTop n)).exists
  choose U hU hu using hm
  let d : Plan t n γ := ⟨m,hn,U,hU⟩
  let L (i : Axis) (x : Torus) := s.test x * (1 - d.eye r i x)
  have hi (i : Axis) : Integrable (L i) μ :=
    torus_int (s.cont.mul (continuous_const.sub (d.eye_cont r i))) _
  refine ⟨d, ?_⟩
  calc
    _ ≤ ∫ x, ∑ i, L i x ∂μ := by
      refine integral_mono (torus_int (s.loss_cont d) μ)
        (integrable_finsetSum _ fun i _ => hi i) fun x => ?_
      unfold L
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (d.gap r x) (s.range x).1
    _ ≤ ∑ _i : Axis, 4*ε := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact sum_le_sum fun i _ => hu i
    _ = _ := by rw [Fin.sum_univ_three]; ring

theorem SparseProbe.uniform (s : SparseProbe r ε)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {μ : Y → ProbabilityMeasure Torus} (hc : Continuous μ)
    (hμ : ∀ y, r.frame.model.Invariant (μ y))
    {f : Y → ℝ} (hmix : Compatible μ f)
    (hγ : 0 < γ) (hγ' : γ < step t) (he : 0 < ε) (he' : ε ≤ 1) (n : ℕ) :
    ∃ (A : Finset (Plan t n γ)) (p : A → ℝ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ y, (∑ j : A, p j * ∫ x, s.loss j.val x ∂(μ y)) < 13*ε := by
  let F (u : Plan t n γ) (_ : Unit) (y : Y) := 13*ε - ∫ x, s.loss u x ∂(μ y)
  have hct (u : Plan t n γ) (i : Unit) : Continuous (F u i) := by
    have ha := ProbabilityMeasure.continuous_integral_continuousMap
      (ContinuousMap.mk (s.loss u) (s.loss_cont u))
    exact continuous_const.sub (ha.comp hc)
  have hm (i : Unit) (y z : Y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      ∃ w : Y, ∀ u, F u i w = a * F u i y + b * F u i z := by
    obtain ⟨w,_,hν⟩ := hmix y z a b ha hb hab
    refine ⟨w,fun u => ?_⟩
    have hg (v : Y) := torus_int (s.loss_cont u) (μ v)
    unfold F
    rw [hν, integral_add_measure
      ((hg y).smul_measure ENNReal.ofReal_ne_top) ((hg z).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    linear_combination -13 * ε * hab
  have hcommon (y : Unit → Y) : ∃ u, ∀ i, 0 < F u i (y i) := by
    obtain ⟨u,hu⟩ := s.common (hμ (y ())) hγ hγ' he he' n
    refine ⟨u, fun i => ?_⟩
    cases i
    unfold F
    linarith only [hu,he]
  obtain ⟨A,p,hp,ht,h⟩ := finite_strategy F hct hm hcommon
  refine ⟨A,p,hp,ht,fun y => ?_⟩
  have hh := h () y
  simp only [F,mul_sub,sum_sub_distrib,←sum_mul,ht,one_mul] at hh
  exact sub_pos.mp hh

end Quartic3.Fejer

end
end

section

/-! Transfer of both affine estimates to finite orbits of the sampling pool. -/

noncomputable section
open Finset Filter Quartic3.Rank MeasureTheory Quartic3.Edge
open scoped Classical BigOperators Topology
namespace Quartic3.Fejer

variable {t ε γ η : ℝ} {n M : ℕ}

/-- The single-direction pilot is used before selecting the joint plans. -/
def pilot (r : Root t) {A : Finset (Choice (Tile t) n γ)} (p : A → ℝ) (x : Torus) :=
  ∑ j : A, p j * j.val.test (rotor r) x

theorem pilot_cont (r : Root t) {A : Finset (Choice (Tile t) n γ)} (p : A → ℝ) :
    Continuous (pilot r p) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (j.val.test_cont (rotor_cont r))

theorem pilot_range (r : Root t) {A : Finset (Choice (Tile t) n γ)} {p : A → ℝ}
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) (x : Torus) :
    0 ≤ pilot r p x ∧ pilot r p x ≤ 1 := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hp j) (rotor_range r _ x).1, ?_⟩
  exact (sum_le_sum fun j _ => mul_le_of_le_one_right (hp j)
    (rotor_range r j.val x).2).trans_eq ht

theorem pilot_mean (r : Root t) {A : Finset (Choice (Tile t) n γ)}
    (p : A → ℝ) (U : Finset Expo) (M : ℕ) (x : Torus) :
    (𝔼 u ∈ U, pilot r p (r.frame.model.op u (M • x))) =
    ∑ j : A, p j * (𝔼 u ∈ U, pulseAt r M j.val u x) := by
  simp only [pilot,expect_sum_comm,mul_expect,pulseAt]

variable {H : Type} [CommGroup H] [Fintype H] [TopologicalSpace H] [DiscreteTopology H]
  [MeasurableSpace H] [BorelSpace H] {q : Expo →* H} {z : Quad} {c : (H → ℂ) → ℝ}

theorem Root.pilot_probe (r : Root t) (hη : regular η)
    [DecidableEq H] (hc : Continuous c) (he : Marked.Ready r q M z c ε)
    (hγ : 0 < γ) (hγ' : γ < step t) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ s : SparseProbe r ε, ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N),
        c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ) - 4*ε <
          𝔼 u ∈ primary t η T, s.test (r.frame.model.op u (M • freqLift ξ)) := by
  obtain ⟨k,hk⟩ := (r.line_uniform hγ' hε).exists
  obtain ⟨A,p,hp,ht,hd⟩ := r.finite_detection hη q z hc he k hγ hε hε'
  have hs (ν : Measure Torus) [IsFiniteMeasure ν] (i : RayAxis)
      (h : r.frame.model.LineInvariant i ν) (hm : ν.real Set.univ ≤ 1) :
      (∫ x, pilot r p x ∂ν) ≤ ε := by
    unfold pilot
    rw [integral_finsetSum _ (fun j _ =>
      (torus_int (j.val.test_cont (rotor_cont r)) ν).const_mul (p j))]
    simp only [integral_const_mul]
    have hl (j : A) : (∫ x, j.val.test (rotor r) x ∂ν) ≤ ε := hk 0 j.val ν i h hm
    exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (hp j)).trans_eq
      (by rw [←sum_mul,ht,one_mul])
  refine ⟨⟨pilot r p,pilot_cont r p,pilot_range r hp ht,hs⟩,?_⟩
  filter_upwards [hd] with T hT N hn ξ
  simpa only [pilot_mean] using hT N ξ

theorem Root.finite_loss (r : Root t) (hη : regular η) (q : Expo →* H)
    (s : SparseProbe r ε) (M n : ℕ) (hγ : 0 < γ) (hγ' : γ < step t) (he : 0 < ε)
    (he' : ε ≤ 1) :
    ∃ (A : Finset (Plan t n γ)) (p : A → ℝ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
    ∀ᶠ T : ℕ in atTop, ∀ x : Torus, (∑ j : A, p j *
      𝔼 u ∈ primary t η T, s.loss j.val (r.frame.model.op u (M • x))) < 13*ε := by
  let _ := Marked.family_compact r q
  let _ := Marked.family_nonempty r q
  have hm := Marked.compatible r q M 0 (L := fun _ => 0) (by intros; simp)
  obtain ⟨A,p,hp,ht,hplan⟩ := s.uniform (Marked.proj_cont r q M) (Marked.proj_inv r q M)
    hm hγ hγ' he he' n
  let k (j : A) : C(H × Torus, ℝ) :=
    ⟨s.loss j.val ∘ Marked.scale M,(s.loss_cont j.val).comp (Marked.scale_cont M)⟩
  let f (μ : ProbabilityMeasure (H × Torus)) :=
    13*ε - ∑ j : A, p j * ∫ y, k j y ∂μ
  have hf : Continuous f :=
    continuous_const.sub (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ProbabilityMeasure.continuous_integral_continuousMap (k j))))
  have hpos : ∀ μ : ProbabilityMeasure (H × Torus),
      (∀ g, MeasurePreserving (Marked.op r q g) (μ : Measure (H × Torus)) μ) → 0 < f μ := by
    intro μ hμ
    apply sub_pos.mpr
    refine lt_of_eq_of_lt ?_ (hplan ⟨μ,hμ⟩)
    refine sum_congr rfl fun j _ => ?_
    rw [Marked.proj,ProbabilityMeasure.toMeasure_map,integral_map
      (Marked.scale_cont M).measurable.aemeasurable (s.loss_cont j.val).aestronglyMeasurable]
    rfl
  refine ⟨A,p,hp,ht,?_⟩
  filter_upwards [r.empirical_bound hη (Marked.op r q) (Marked.op_cont r q)
    (Marked.op_mul r q) hf hpos, eventually_ge_atTop 2] with T ht hT x
  have hj := ht (1,x)
  unfold f at hj
  refine lt_of_eq_of_lt ?_ (sub_pos.mp hj)
  refine sum_congr rfl fun j _ => ?_
  rw [empirical_eq (r.primary_pos hη hT),expect_eq_sum_div_card,smul_eq_mul,div_eq_inv_mul]
  simp only [k,ContinuousMap.coe_mk,Function.comp_apply,Marked.op,Marked.scale,r.op_nsmul]

end Quartic3.Fejer

end
end
