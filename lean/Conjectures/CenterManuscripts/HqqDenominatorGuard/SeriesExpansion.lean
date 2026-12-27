import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Analytic

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach port of MerelAllDimensions and the abc-lean
library. We select the prerequisites for the CM argument, regroup the
theorems and adjust the scopes. The source module and original file for
each extract are marked below. Author and copyright information appears
in ArithmeticBase. The Apache license is reproduced in Lattices. -/

-- MerelAllDimensions.M029
-- Lib.Modular.Expansions.Holomorphic
section
open UpperHalfPlane Function.Periodic Filter Topology Derivative LaurentSeries
open scoped Manifold MatrixGroups Real
section
namespace Modular
end Modular
open Modular
variable {N : ℕ} {f g : ℍ → ℂ} {φ ψ : ℂ⸨X⸩}
theorem Modular.exists_eq_mul_of_orderAt_le (hf : MDiff f) (hg : MDiff g)
    (le : ∀ τ, orderAt g τ ≤ orderAt f τ) : ∃ K : ℍ → ℂ, MDiff K ∧ f = g * K := by
  choose K hK eq using exists_forall_eq_mul_of_orderAt_le (K := Set.univ)
    (fun τ _ => hf.contMDiff τ) (fun τ _ => hg.contMDiff τ) fun τ _ => le τ
  exact ⟨K, fun τ => (hK τ trivial).mdifferentiableAt (by simp), funext (eq · trivial)⟩
def Modular.HasQExpansion (N : ℕ) (f : ℍ → ℂ) (φ : ℂ⸨X⸩) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℤ => φ.coeff n * qParam N τ ^ n) (f τ)
theorem Modular.qParam_mem_puncturedDisc [NeZero N] (τ : ℍ) :
    qParam N τ ∈ Complex.puncturedDisc :=
  ⟨mem_ball_zero_iff.2 (norm_qParam_lt_one N τ), qParam_ne_zero _⟩
theorem Modular.tendsto_qParam (N : ℕ) [NeZero N] :
    Tendsto (fun τ : ℍ => qParam N τ) atImInfty (𝓝[≠] 0) :=
  (qParam_tendsto (mod_cast NeZero.pos N)).comp tendsto_coe_atImInfty
theorem Modular.exists_qParam_eq_of_mem_sphere [NeZero N] {w : ℍ} {q : ℂ}
    (hq : q ∈ Metric.sphere 0 ‖qParam N w‖) : ∃ z : ℍ, z.im = w.im ∧ qParam N z = q := by
  obtain ⟨z, rfl⟩ := Complex.exists_qParam_eq (Nat.cast_pos.2 (NeZero.pos N))
    (Metric.sphere_subset_ball (norm_qParam_lt_one N w) hq)
    (Metric.ne_of_mem_sphere hq (by simp [qParam]))
  exact ⟨z, by simpa [norm_qParam, NeZero.ne N] using hq, rfl⟩
theorem Modular.hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (qParam h) (qParam h z * (2 * π * Complex.I / h)) z :=
  ((hasDerivAt_const_mul _).div_const _).cexp
theorem hasSum_ite_dvd_iff {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] {a : α}
    [∀ m, Decidable (a ∣ m)] (ha : a ≠ 0) {u : α → ℂ} {s : ℂ} :
    HasSum (fun m => if a ∣ m then u m else 0) s ↔ HasSum (fun n => u (a * n)) s := by
  rw [← (mul_right_injective₀ ha).hasSum_iff]
  · simp [Function.comp_def]
  · exact fun m hm => ite_eq_right fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
namespace Modular.HasQExpansion
variable (hf : HasQExpansion N f φ)
include hf
theorem add (hg : HasQExpansion N g ψ) : HasQExpansion N (f + g) (φ + ψ) := fun τ => by
  simpa [add_mul] using (hf τ).add (hg τ)
theorem mul (hg : HasQExpansion N g ψ) : HasQExpansion N (f * g) (φ * ψ) :=
  fun τ => hasSum_coeff_mul_mul_zpow (qParam_ne_zero _) (hf τ) (hg τ)
theorem eval_qParam (τ : ℍ) : φ.eval (qParam N τ) = f τ :=
  (hf τ).tsum_eq
theorem eq (hg : HasQExpansion N g φ) : f = g :=
  funext fun τ => (hf τ).unique (hg τ)
end Modular.HasQExpansion
theorem Modular.hasQExpansion_single (n : ℤ) (c : ℂ) :
    HasQExpansion N (fun τ => c * qParam N τ ^ n) (HahnSeries.single n c) :=
  fun _ => hasSum_coeff_single_mul_zpow n c _
theorem Modular.hasQExpansion_const (c : ℂ) : HasQExpansion N (fun _ => c) (HahnSeries.C c) := by
  simpa using hasQExpansion_single (N := N) 0 c
variable (N) in
def Modular.qExpansionPairs : Subalgebra ℂ ((ℍ → ℂ) × ℂ⸨X⸩) where
  carrier := {x | HasQExpansion N x.1 x.2}; add_mem' := .add
  mul_mem' := .mul
  algebraMap_mem' c := (algebraMap_eq_hahnSeriesC c).symm.subst (hasQExpansion_const c)
noncomputable section
def Modular.QSeriesFunction (N : ℕ) : Type := qExpansionPairs N
deriving CommRing, Algebra ℂ
section
namespace Modular.QSeriesFunction
end Modular.QSeriesFunction
open Modular.QSeriesFunction
def Modular.QSeriesFunction.toFun : QSeriesFunction N →ₐ[ℂ] ℍ → ℂ := (AlgHom.fst ..).comp (qExpansionPairs N).val
instance : CoeFun (QSeriesFunction N) fun _ => ℍ → ℂ := ⟨toFun⟩
def Modular.QSeriesFunction.value (τ : ℍ) : QSeriesFunction N →+* ℂ := (Pi.evalRingHom _ τ).comp toFun.toRingHom
def Modular.QSeriesFunction.series : QSeriesFunction N →+* ℂ⸨X⸩ := (RingHom.snd ..).comp (qExpansionPairs N).val.toRingHom
def Modular.HasQExpansion.toQSeriesFunction (hf : HasQExpansion N f φ) : QSeriesFunction N :=
  ⟨(f, φ), hf⟩
@[simp] theorem Modular.QSeriesFunction.coe_toQSeriesFunction (hf : HasQExpansion N f φ) : hf.toQSeriesFunction = f := (rfl)
@[simp] theorem Modular.QSeriesFunction.series_toQSeriesFunction (hf : HasQExpansion N f φ) :
    hf.toQSeriesFunction.series = φ := (rfl)
@[simp] theorem Modular.QSeriesFunction.series_algebraMap (c : ℂ) : (algebraMap ℂ (QSeriesFunction N) c).series = .C c :=
  algebraMap_eq_hahnSeriesC c
variable (F : QSeriesFunction N)
theorem Modular.QSeriesFunction.hasQExpansion : HasQExpansion N F F.series := F.2
@[simp] theorem Modular.QSeriesFunction.series_smul (c : ℂ) : (c • F).series = c • F.series :=
  (smul_eq_algebraMap_mul ..).symm
@[simp] theorem Modular.QSeriesFunction.aeval_apply (P : Polynomial ℂ) (τ : ℍ) : P.aeval F τ = P.eval (F τ) := by
  simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
theorem Modular.QSeriesFunction.series_injective : Function.Injective (series (N := N)) := fun F G eq =>
  Subtype.ext (Prod.ext (F.hasQExpansion.eq (eq ▸ G.hasQExpansion)) eq)
@[simp] theorem Modular.QSeriesFunction.series_eq_zero {F : QSeriesFunction N} : F.series = 0 ↔ F = 0 :=
  map_eq_zero_iff _ series_injective
end
end
theorem Modular.HasQExpansion.pow (hf : HasQExpansion N f φ) (k : ℕ) : HasQExpansion N (f ^ k) (φ ^ k) :=
  (hf.toQSeriesFunction ^ k).hasQExpansion
instance : IsDomain (QSeriesFunction N) := QSeriesFunction.series_injective.isDomain
theorem Modular.hasQExpansion_ofPowerSeries_iff {P : PowerSeries ℂ} :
    HasQExpansion N f (HahnSeries.ofPowerSeries ℤ ℂ P) ↔
      ∀ τ : ℍ, HasSum (fun n : ℕ => P.coeff n * qParam N τ ^ n) (f τ) :=
  forall_congr' fun _ => by
    rw [hasSum_coeff_mul_zpow_iff_nat (zero_le_orderTop_coe _)]
    simp
theorem LaurentSeries.hasSum_substXPow_iff {e : ℕ} [NeZero e] {s a : ℂ} :
    HasSum (fun n : ℤ ↦ (substXPow e φ).coeff n * s ^ n) a ↔
      HasSum (fun n : ℤ ↦ φ.coeff n * (s ^ e) ^ n) a := by
  simp [coeff_substXPow_eq_ite, hasSum_ite_dvd_iff, NeZero.ne e, zpow_mul]
theorem Modular.qParam_pow_of_mul_eq {n M : ℕ} [NeZero n] (level : N * n = M) (z : ℂ) :
    qParam M z ^ n = qParam N z := by
  simp [← level, qParam, ← Complex.exp_nat_mul, ← mul_div_assoc, mul_comm (N : ℂ),
    mul_div_mul_left, NeZero.ne n]
theorem Modular.hasQExpansion_substXPow_iff {n M : ℕ} [NeZero n] (level : N * n = M) :
    HasQExpansion M f (substXPow n φ) ↔ HasQExpansion N f φ := by
  simp only [HasQExpansion, hasSum_substXPow_iff, qParam_pow_of_mul_eq level]
variable [NeZero N]
theorem Modular.hasQExpansion_eval (hφ : φ ∈ convergent 1) :
    HasQExpansion N (fun τ => φ.eval (qParam N τ)) φ :=
  fun τ => hasSum_eval hφ (qParam_mem_puncturedDisc τ)
namespace Modular.HasQExpansion
variable (hf : HasQExpansion N f φ)
include hf
theorem mem_convergent : φ ∈ convergent 1 := by
  intro q hq
  obtain ⟨τ, rfl⟩ := Complex.exists_qParam_eq (Nat.cast_pos.2 (NeZero.pos N)) hq.1 hq.2
  exact (hf τ).summable
theorem vadd_eq (τ : ℍ) : f ((N : ℝ) +ᵥ τ) = f τ := by
  simp [← hf.eval_qParam, qParam, mul_add, add_div, Complex.exp_add, NeZero.ne N]
theorem tendsto_zpow_mul {n : ℤ} {c : ℂ} (start : StartsWith φ n c) :
    Tendsto (fun τ : ℍ => qParam N τ ^ (-n) * f τ) atImInfty (𝓝 c) := by
  simpa [Function.comp_def, hf.eval_qParam] using
    ((hasSumNearZero_eval hf.mem_convergent).tendsto_zpow_mul start).comp (tendsto_qParam N)
theorem tendsto_coeff_zero (regular : 0 ≤ φ.orderTop) : Tendsto f atImInfty (𝓝 (φ.coeff 0)) := by
  simpa using hf.tendsto_zpow_mul ⟨regular, rfl⟩
theorem norm_coeff_mul_le {w : ℍ} {M : ℝ} (le : ∀ z : ℍ, z.im = w.im → ‖f z‖ ≤ M) (n : ℤ) :
    ‖φ.coeff n * qParam N w ^ n‖ ≤ M := by
  refine LaurentSeries.norm_coeff_mul_le (fun q hq ↦ ?_) n
  obtain ⟨z, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere hq
  exact ⟨_, hf z, le z im_eq⟩
theorem eq_zero_iff : f = 0 ↔ φ = 0 := by
  constructor <;> rintro rfl
  ·
    ext n
    have term_le : ‖φ.coeff n * qParam N I ^ n‖ ≤ 0 := hf.norm_coeff_mul_le (by simp) n
    simpa [zpow_ne_zero, qParam_ne_zero] using norm_le_zero_iff.1 term_le
  ·
    exact hf.eq fun _ => by simp
theorem unique (hψ : HasQExpansion N f ψ) : φ = ψ :=
  sub_eq_zero.1
    ((hf.toQSeriesFunction - hψ.toQSeriesFunction).hasQExpansion.eq_zero_iff.1 (sub_self f))
theorem hasDerivAt (τ : ℍ) : HasDerivAt (f ∘ ofComplex)
    ((derivative ℂ φ).eval (qParam N τ) * (qParam N τ * (2 * π * Complex.I / N))) τ := by
  refine ((hasDerivAt_eval hf.mem_convergent (qParam_mem_puncturedDisc τ)).comp (τ : ℂ)
    (hasDerivAt_qParam N τ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  simpa [ofComplex_apply_of_im_pos hz] using (hf.eval_qParam ⟨z, hz⟩).symm
theorem mdifferentiable : MDiff f :=
  fun τ => UpperHalfPlane.mdifferentiableAt_iff.2 (hf.hasDerivAt τ).differentiableAt
theorem mul_right_cancel {g' : ℍ → ℂ} (hφ : φ ≠ 0) (hg : MDiff g) (hg' : MDiff g')
    (mul_eq : g * f = g' * f) : g = g' := by
  rw [← sub_eq_zero, ← sub_mul, UpperHalfPlane.mul_eq_zero_iff (hg.sub hg') hf.mdifferentiable,
    hf.eq_zero_iff] at mul_eq
  exact sub_eq_zero.1 (mul_eq.resolve_right hφ)
open Metric in
theorem exists_norm_le (regular : 0 ≤ φ.orderTop) (c : ℍ) :
    ∃ u : ℍ, u.im = c.im ∧ ∀ z : ℍ, c.im ≤ z.im → ‖f z‖ ≤ ‖f u‖ := by
  have pos : 0 < ‖qParam N c‖ := norm_pos_iff.2 (qParam_ne_zero _)
  obtain ⟨q, hq, largest⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.2 pos) <| (differentiableOn_eval_of_zero_le_orderTop hf.mem_convergent
      regular).diffContOnCl_ball (closedBall_subset_ball (norm_qParam_lt_one N c))
  obtain ⟨u, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere (frontier_ball_subset_sphere hq)
  refine ⟨u, im_eq, fun z hz ↦ ?_⟩
  have inside : qParam N z ∈ closure (ball 0 ‖qParam N c‖) := by
    rw [closure_ball _ pos.ne', mem_closedBall_zero_iff]
    simp only [norm_qParam, coe_im, neg_mul, neg_div]
    gcongr
  simpa [hf.eval_qParam] using largest inside
omit [NeZero N] in
theorem comp_of_qParam_eq {v : ℍ → ℍ} {ζ : ℂˣ} (hv : ∀ τ, qParam N (v τ) = ζ * qParam N τ) :
    HasQExpansion N (fun τ => f (v τ)) (rescale ζ φ) := fun τ => by
  simpa [hv, mul_zpow, mul_assoc, mul_left_comm] using hf (v τ)
omit [NeZero N] in
theorem vadd {b : ℝ} {ζ : ℂˣ} (root : ζ = qParam N b) :
    HasQExpansion N (fun τ => f (b +ᵥ τ)) (rescale ζ φ) :=
  hf.comp_of_qParam_eq (by simp [root, Complex.qParam_add])
theorem coeff_eq_of_T_zpow_smul (hg : HasQExpansion N g ψ) {b : ℤ}
    (eq : ∀ τ, f (ModularGroup.T ^ b • τ) = g τ) (m : ℤ) :
    ψ.coeff m = ZMod.stdAddChar (b * m : ZMod N) * φ.coeff m := by
  let ζ := (ZMod.stdAddChar.val_isUnit (b : ZMod N)).unit
  have root : ζ = qParam N (b : ℝ) := by simp [ζ, ZMod.stdAddChar_coe, qParam]
  obtain rfl : ψ = rescale ζ φ :=
    hg.unique (by simpa only [← modular_T_zpow_smul, eq] using hf.vadd root)
  simp [ζ, ← AddChar.map_zsmul_eq_zpow, mul_comm]
theorem coeff_eq_zero_of_not_dvd (periodic : ∀ τ, f (ModularGroup.T • τ) = f τ) {m : ℤ}
    (hm : ¬(N : ℤ) ∣ m) : φ.coeff m = 0 :=
  eq_zero_of_eq_stdAddChar_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.2 hm)
    (by simpa using hf.coeff_eq_of_T_zpow_smul hf (b := 1) periodic m)
end Modular.HasQExpansion
theorem Modular.exists_hasQExpansion (hf : MDiff f) (periodic : ∀ τ, f ((N : ℝ) +ᵥ τ) = f τ) {A : ℤ}
    (bounded : IsBoundedAtImInfty fun τ : ℍ => qParam N τ ^ A * f τ) :
    ∃ φ, HasQExpansion N f φ ∧ (-A : ℤ) ≤ φ.orderTop := by
  have monomial : HasQExpansion N (fun τ => qParam N τ ^ A) (HahnSeries.single A 1) := by
    simpa only [one_mul] using hasQExpansion_single (N := N) A 1
  let g (τ : ℍ) := qParam N τ ^ A * f τ
  have series : HasQExpansion N g (qExpansion N g) := hasQExpansion_ofPowerSeries_iff.2 <|
    hasSum_qExpansion (mod_cast NeZero.pos N)
      (periodic_comp_ofComplex fun τ => (have eqStep1 := monomial.vadd_eq τ; have eqStep2 := periodic τ; congr(($eqStep1) * ($eqStep2))))
      (monomial.mdifferentiable.mul hf) bounded
  exact ⟨_, by simpa [g, Pi.mul_def, zpow_ne_zero, qParam_ne_zero] using
    (hasQExpansion_single (-A) 1).mul series,
    ((startsWith_single (-A) 1).mul (startsWith_ofPowerSeries _)).le_orderTop⟩
namespace Modular.QSeriesFunction
variable {F G : QSeriesFunction N}
theorem ext (eq : ∀ τ, F τ = G τ) : F = G :=
  series_injective (F.hasQExpansion.unique (funext eq ▸ G.hasQExpansion :))
theorem mdifferentiable (F : QSeriesFunction N) : MDiff F :=
  F.hasQExpansion.mdifferentiable
theorem dvd_of_coe_eq_mul {h : ℍ → ℂ} (hh : MDiff h) (ne : G.series ≠ 0) (eq : F = h * G) :
    G ∣ F := by
  have periodic : (fun τ : ℍ => h ((N : ℝ) +ᵥ τ)) = h := by
    have cancel := G.hasQExpansion.mul_right_cancel ne (hh.comp_smul (ModularGroup.T ^ (N : ℤ))) hh
    simp only [modular_T_zpow_smul, Int.cast_natCast] at cancel
    exact cancel (funext fun τ => by
      simpa [eq, G.hasQExpansion.vadd_eq] using F.hasQExpansion.vadd_eq τ)
  have leading : G.series.coeff G.series.order ≠ 0 := by simpa using ne
  have limit : Tendsto (fun τ : ℍ => qParam N τ ^ (G.series.order - F.series.order) * h τ)
      atImInfty (𝓝 (F.series.coeff F.series.order / G.series.coeff G.series.order)) := by
    rw [← tendsto_mul_iff_of_ne_zero (G.hasQExpansion.tendsto_zpow_mul (startsWith_order _))
      leading]
    convert F.hasQExpansion.tendsto_zpow_mul (startsWith_order _) using 2 <;>
      simp [eq, zpow_sub₀, qParam_ne_zero, leading, field]
  obtain ⟨χ, hχ, -⟩ := exists_hasQExpansion hh (congrFun periodic) (limit.isBigO_one ℝ)
  exact Dvd.intro_left hχ.toQSeriesFunction (ext (congrFun eq.symm))
theorem dvd_of_orderAt_le (ne : G.series ≠ 0) (le_order : ∀ τ, orderAt G τ ≤ orderAt F τ) :
    G ∣ F := by
  obtain ⟨K, hK, eq⟩ := exists_eq_mul_of_orderAt_le F.mdifferentiable G.mdifferentiable le_order
  exact dvd_of_coe_eq_mul hK ne (eq.trans (mul_comm ..))
theorem isUnit_of_ne_zero (ne_zero : ∀ τ, F τ ≠ 0) : IsUnit F := by
  have ne : F.series ≠ 0 := fun zero => ne_zero I (by simp [series_eq_zero.1 zero])
  exact isUnit_of_dvd_one (dvd_of_orderAt_le ne fun τ => by simp [orderAt_of_ne_zero (ne_zero τ)])
end Modular.QSeriesFunction
theorem Modular.HasQExpansion.zpow (hf : HasQExpansion N f φ) (ne_zero : ∀ τ, f τ ≠ 0) (n : ℤ) :
    HasQExpansion N (f ^ n) (φ ^ n) := by
  let u := (hf.toQSeriesFunction.isUnit_of_ne_zero ne_zero).unit
  have values : ⇑(u ^ n).val = f ^ n := funext fun τ => map_units_zpow (QSeriesFunction.value τ) u n
  simpa [values, map_units_zpow, u] using (u ^ n).val.hasQExpansion
end
end
