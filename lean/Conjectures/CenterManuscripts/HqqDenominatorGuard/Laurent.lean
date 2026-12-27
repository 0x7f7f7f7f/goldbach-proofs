import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ArithmeticBase

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach port of MerelAllDimensions and the abc-lean
library. We select the prerequisites for the CM argument, regroup the
theorems and adjust the scopes. The source module and original file for
each extract are marked below. Author and copyright information appears
in ArithmeticBase. The Apache license is reproduced in Lattices. -/

-- MerelAllDimensions.M004
-- Lib.LaurentSeries.Basic
section
open HahnSeries (single)
open scoped LaurentSeries PowerSeries
noncomputable section
namespace LaurentSeries
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
theorem algebraMap_eq_hahnSeriesC [Algebra R S] (a : R) :
    algebraMap R S⸨X⸩ a = .C (algebraMap R S a) := by
  simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
theorem smul_eq_algebraMap_mul (a : R) (f : R⸨X⸩) : a • f = algebraMap R R⸨X⸩ a * f := by
  simp [algebraMap_eq_hahnSeriesC]
instance : SMulCommClass R R⸨X⸩ R⸨X⸩ where
  smul_comm a f g := by simp only [smul_eq_algebraMap_mul a, smul_eq_mul, mul_left_comm]
instance isScalarTower_algebra_of_tower {T : Type*} [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : @IsScalarTower R S T⸨X⸩ _ Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp [algebraMap_eq_hahnSeriesC, IsScalarTower.algebraMap_apply R S T]
theorem le_orderTop_iff {n : ℤ} {y : R⸨X⸩} : n ≤ y.orderTop ↔ ∀ m < n, y.coeff m = 0 :=
  HahnSeries.le_orderTop_iff_forall.trans (by simp)
theorem hasSum_coeff_mul [TopologicalSpace R] (f g : R⸨X⸩) (m : ℤ) :
    HasSum (fun k ↦ f.coeff k * g.coeff (m - k)) ((f * g).coeff m) := by
  rw [HahnSeries.coeff_mul, ← Finset.sum_preimage (fun k ↦ (k, m - k)) _
    (Set.injOn_of_injective fun _ _ ↦ congrArg Prod.fst) _ (by simp; grind)]
  exact hasSum_sum_of_ne_finset_zero fun k _ ↦ by by_cases f.coeff k = 0 <;> simp_all
theorem exists_eq_single_mul_coe {f : R⸨X⸩} {m : ℤ} (hf : m ≤ f.orderTop) :
    ∃ g : R⟦X⟧, f = single m 1 * (g : R⸨X⸩) := by
  refine ⟨.mk fun n ↦ f.coeff (n + m), ?_⟩
  ext n
  simp only [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  grind [le_orderTop_iff]
theorem exists_eq_coe {f : R⸨X⸩} (hf : 0 ≤ f.orderTop) : ∃ g : R⟦X⟧, f = g := by
  simpa using exists_eq_single_mul_coe (m := 0) hf
theorem valuation_eq_exp_neg_order {f : F⸨X⸩} (hf : f ≠ 0) :
    Valued.v f = WithZero.exp (-f.order) := by
  refine eq_of_forall_ge_iff (WithZero.expRecOn · (by simp [hf]) fun m ↦ ?_)
  simp [valuation_le_iff_coeff_lt_log_eq_zero, ← HahnSeries.le_order_iff_forall hf, neg_le]
def mapRingHom (e : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map e
  map_one' := HahnSeries.map_one e.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul e.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero e.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add e.toAddMonoidHom
@[simp]
theorem coeff_mapRingHom (e : R →+* S) (f : R⸨X⸩) (n : ℤ) :
    (mapRingHom e f).coeff n = e (f.coeff n) := rfl
@[simp]
theorem mapRingHom_single (e : R →+* S) (n : ℤ) (a : R) :
    mapRingHom e (single n a) = single n (e a) :=
  HahnSeries.map_single e.toAddMonoidHom.toZeroHom
theorem mapRingHom_algebraMap (e : R →+* S) (a : R) :
    mapRingHom e (algebraMap R R⸨X⸩ a) = algebraMap S S⸨X⸩ (e a) := by
  simp [algebraMap_eq_hahnSeriesC, HahnSeries.C_apply]
theorem mapRingHom_injective {e : R →+* S} (he : Function.Injective e) :
    Function.Injective (mapRingHom e) :=
  fun _ _ eq ↦ HahnSeries.ext (funext fun n ↦ he congr(($eq).coeff n))
theorem exists_mapRingHom_eq {e : R →+* S} {f : S⸨X⸩} (coeff_mem : ∀ n, f.coeff n ∈ e.range) :
    ∃ g : R⸨X⸩, mapRingHom e g = f := by
  choose c hc using coeff_mem
  refine ⟨⟨f.support.indicator c, f.isPWO_support.mono (by simp)⟩, HahnSeries.ext ?_⟩
  ext n
  by_cases hn : n ∈ f.support <;> simp_all
def twist (σ : R →+* S) (μ : Sˣ) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := ⟨fun n : ℤ ↦ ↑(μ ^ n) * σ (f.coeff n),
    f.isPWO_support.mono fun n ↦ mt (by simp +contextual)⟩
  map_one' := by
    ext
    simp +contextual [HahnSeries.coeff_one, apply_ite σ]
  map_mul' f g := by
    ext n
    let : TopologicalSpace R := ⊥
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    refine (((hasSum_coeff_mul f g n).map σ continuous_bot).mul_left _).unique
      ((hasSum_coeff_mul ..).congr_fun fun k ↦ ?_)
    simp [mul_mul_mul_comm _ (σ _), ← Units.val_mul, ← zpow_add]
  map_zero' := by
    ext
    simp
  map_add' f g := by
    ext
    simp [mul_add]
@[simp]
theorem coeff_twist (σ : R →+* S) (μ : Sˣ) (f : R⸨X⸩) (n : ℤ) :
    (twist σ μ f).coeff n = ↑(μ ^ n) * σ (f.coeff n) := rfl
@[simp]
theorem twist_single (σ : R →+* S) (μ : Sˣ) (n : ℤ) (c : R) :
    twist σ μ (single n c) = single n (↑(μ ^ n) * σ c) := by
  ext
  simp +contextual [HahnSeries.coeff_single, apply_ite σ]
abbrev rescale (μ : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  ⟨twist (.id R) μ, by simp [algebraMap_eq_hahnSeriesC, HahnSeries.C_apply]⟩
theorem derivative_coe (g : PowerSeries R) :
    derivative R (g : R⸨X⸩) = (g.derivative : PowerSeries R) := by
  ext (n | _ | n) <;> simp [PowerSeries.coeff_coe, PowerSeries.coeff_derivative, mul_comm]
  all_goals grind
end LaurentSeries
end
end

-- MerelAllDimensions.M009
-- Lib.LaurentSeries.Pole
section
open Finset
open scoped LaurentSeries
noncomputable section
section
namespace LaurentSeries
end LaurentSeries
open LaurentSeries
variable {R R' : Type*} [CommRing R] [CommRing R']
theorem LaurentSeries.algHom_smul {A : Type*} [Semiring A] [Algebra R A] (j : A →ₐ[R] R⸨X⸩) (c : R) (a : A) :
    j (c • a) = c • j a := by
  rw [Algebra.smul_def, map_mul, j.commutes, smul_eq_algebraMap_mul]
section Order
variable {i j n : ℤ} {y z : R⸨X⸩}
theorem LaurentSeries.exists_neg_le_orderTop (y : R⸨X⸩) : ∃ d : ℕ, (-d : ℤ) ≤ y.orderTop :=
  ⟨(-y.order).toNat,
    le_orderTop_iff.2 fun _ hm ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
theorem LaurentSeries.zero_le_orderTop_coe (g : PowerSeries R) : 0 ≤ (g : R⸨X⸩).orderTop :=
  le_orderTop_iff.2 fun _ hm ↦ by rw [PowerSeries.coeff_coe, ite_eq_left hm]
theorem LaurentSeries.le_orderTop_mono (hy : i ≤ y.orderTop) (le : n ≤ i := by omega) : n ≤ y.orderTop :=
  (WithTop.coe_le_coe.2 le).trans hy
theorem LaurentSeries.le_orderTop_of_coeff_eq_zero (hy : n ≤ y.orderTop) {w : R'⸨X⸩}
    (zero : ∀ m, y.coeff m = 0 → w.coeff m = 0 := by simp +contextual) : n ≤ w.orderTop :=
  le_orderTop_iff.2 fun m hm ↦ zero m (le_orderTop_iff.1 hy m hm)
theorem LaurentSeries.le_orderTop_add {n : WithTop ℤ} (hy : n ≤ y.orderTop) (hz : n ≤ z.orderTop) :
    n ≤ (y + z).orderTop :=
  (le_min hy hz).trans HahnSeries.min_orderTop_le_orderTop_add
theorem LaurentSeries.le_orderTop_sub {n : WithTop ℤ} (hy : n ≤ y.orderTop) (hz : n ≤ z.orderTop) :
    n ≤ (y - z).orderTop :=
  (le_min hy hz).trans HahnSeries.min_orderTop_le_orderTop_sub
theorem LaurentSeries.le_orderTop_smul {n : WithTop ℤ} (hy : n ≤ y.orderTop) (c : R) : n ≤ (c • y).orderTop :=
  hy.trans (HahnSeries.orderTop_le_orderTop_smul c y)
theorem LaurentSeries.le_orderTop_mul (hy : i ≤ y.orderTop) (hz : j ≤ z.orderTop) (le : n ≤ i + j := by omega) :
    n ≤ (y * z).orderTop :=
  le_orderTop_mono ((add_le_add hy hz).trans HahnSeries.orderTop_add_le_mul) le
end Order
section LeadingTerm
variable {φ ψ : R⸨X⸩}
structure LaurentSeries.StartsWith (φ : R⸨X⸩) (n : ℤ) (c : R) : Prop where
  le : n ≤ φ.orderTop
  coeff_eq : φ.coeff n = c
theorem LaurentSeries.startsWith_order (φ : R⸨X⸩) : StartsWith φ φ.order (φ.coeff φ.order) :=
  ⟨le_orderTop_iff.2 fun _ => HahnSeries.coeff_eq_zero_of_lt_order, rfl⟩
theorem LaurentSeries.startsWith_single (n : ℤ) (c : R) : StartsWith (HahnSeries.single n c) n c :=
  ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same n c⟩
theorem LaurentSeries.startsWith_ofPowerSeries (P : PowerSeries R) :
    StartsWith (HahnSeries.ofPowerSeries ℤ R P) 0 (P.coeff 0) :=
  ⟨zero_le_orderTop_coe P, coeff_coe_powerSeries P 0⟩
theorem LaurentSeries.startsWith_zero_iff {n : ℤ} : StartsWith φ n 0 ↔ (n + 1 : ℤ) ≤ φ.orderTop := by
  grind [StartsWith, le_orderTop_iff]
section
namespace LaurentSeries.StartsWith
end LaurentSeries.StartsWith
open LaurentSeries.StartsWith
variable {n k : ℤ} {c d : R}
theorem LaurentSeries.StartsWith.eq_zero (hφ : StartsWith φ n c) : ∀ m < n, φ.coeff m = 0 := le_orderTop_iff.1 hφ.le
theorem LaurentSeries.StartsWith.le_orderTop (hφ : StartsWith φ n c) (le : k ≤ n := by omega) : k ≤ φ.orderTop :=
  le_orderTop_mono hφ.le le
theorem LaurentSeries.StartsWith.mul (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) :
    StartsWith (φ * ψ) (n + k) (c * d) :=
  ⟨le_orderTop_mul hφ.le hψ.le, by
    rw [HahnSeries.coeff_mul, sum_eq_single (n, k)] <;>
      grind [StartsWith, eq_zero, Finset.mem_antidiagonal, HahnSeries.mem_support]⟩
theorem LaurentSeries.StartsWith.add (hφ : StartsWith φ n c) (hψ : StartsWith ψ n d) : StartsWith (φ + ψ) n (c + d) :=
  ⟨le_orderTop_add hφ.le hψ.le, by simp [hφ.coeff_eq, hψ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.smul (hφ : StartsWith φ n c) (d : R) : StartsWith (d • φ) n (d * c) :=
  ⟨le_orderTop_smul hφ.le d, by simp [hφ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.le_orderTop_sub_iff (hψ : StartsWith ψ n c) :
    (n + 1 : ℤ) ≤ (φ - ψ).orderTop ↔ StartsWith φ n c := by
  have agree : (n + 1 : ℤ) ≤ (φ - ψ).orderTop ↔ ∀ m ≤ n, φ.coeff m = ψ.coeff m := by
    grind [le_orderTop_iff, HahnSeries.coeff_sub]
  grind [StartsWith, le_orderTop_iff]
theorem LaurentSeries.StartsWith.le_orderTop_sub (hφ : StartsWith φ n c) (hψ : StartsWith ψ n c)
    (le : k ≤ n + 1 := by omega) : k ≤ (φ - ψ).orderTop :=
  le_orderTop_mono (hψ.le_orderTop_sub_iff.2 hφ) le
theorem LaurentSeries.StartsWith.prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {n : ι → ℤ} {c : ι → R}
    (hφ : ∀ i ∈ s, StartsWith (φ i) (n i) (c i)) :
    StartsWith (∏ i ∈ s, φ i) (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact startsWith_single 0 1
  | cons i s hi ih => simp_all [mul]
theorem LaurentSeries.StartsWith.pow (hφ : StartsWith φ n c) (e : ℕ) : StartsWith (φ ^ e) (e * n) (c ^ e) := by
  simpa using prod (s := .range e) fun _ _ => hφ
theorem LaurentSeries.StartsWith.ne_zero (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)
theorem LaurentSeries.StartsWith.order_eq (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ.order = n :=
  (HahnSeries.order_le_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)).antisymm <|
    (HahnSeries.le_order_iff_forall (hφ.ne_zero hc)).2 hφ.eq_zero
theorem LaurentSeries.startsWith_iff_order_eq (hc : c ≠ 0) :
    StartsWith φ n c ↔ φ.order = n ∧ φ.leadingCoeff = c := by
  rw [HahnSeries.leadingCoeff_eq]
  exact ⟨fun hφ ↦ by simp [hφ.order_eq hc, hφ.coeff_eq], by grind [startsWith_order φ]⟩
theorem LaurentSeries.StartsWith.isUnit (hφ : StartsWith φ n c) (hc : IsUnit c) : IsUnit φ := by
  nontriviality R
  refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ (AddGroup.isAddUnit _)
  rwa [HahnSeries.leadingCoeff_eq, hφ.order_eq hc.ne_zero, hφ.coeff_eq]
variable {K : Type*} [Field K] {φ ψ : K⸨X⸩} {c d : K}
theorem LaurentSeries.StartsWith.inv (hφ : StartsWith φ n c) (hc : c ≠ 0) : StartsWith φ⁻¹ (-n) c⁻¹ := by
  have ne := hφ.ne_zero hc
  have start := startsWith_order φ⁻¹
  have one := hφ.mul start
  rw [mul_inv_cancel₀ ne, startsWith_iff_order_eq (by simp [hc, ne])] at one
  convert start <;> grind [HahnSeries.order_one, HahnSeries.leadingCoeff_one]
theorem LaurentSeries.StartsWith.div (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) (hd : d ≠ 0) :
    StartsWith (φ / ψ) (n - k) (c / d) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using hφ.mul (hψ.inv hd)
theorem LaurentSeries.StartsWith.zpow (hφ : StartsWith φ n 1) (k : ℤ) : StartsWith (φ ^ k) (k * n) 1 := by
  obtain ⟨e, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hφ.pow e
  · simpa using (hφ.pow e).inv (by simp)
end
end LeadingTerm
end
end
end

-- MerelAllDimensions.M009
-- Lib.Modular.Expansions.LaurentSeries
section
open scoped LaurentSeries
namespace LaurentSeries
variable {R : Type*} [CommRing R] {φ : R⸨X⸩} {n : ℤ}
theorem exists_neg_le_orderTop_of_finite {ι : Type*} [Finite ι] (φ : ι → R⸨X⸩) :
    ∃ A : ℕ, ∀ i, (-A : ℤ) ≤ (φ i).orderTop := by
  choose A hA using fun i => exists_neg_le_orderTop (φ i)
  exact (Finite.exists_le A).imp fun a ha i => le_orderTop_mono (hA i) (by grind [ha i])
theorem le_orderTop_prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {k : ι → ℤ}
    (hφ : ∀ i ∈ s, k i ≤ (φ i).orderTop) (le : n ≤ ∑ i ∈ s, k i) : n ≤ (∏ i ∈ s, φ i).orderTop :=
  (StartsWith.prod fun i hi => ⟨hφ i hi, rfl⟩).le_orderTop le
theorem hasSum_coeff_mul_ofPowerSeries [TopologicalSpace R] (φ : R⸨X⸩) (g : ℕ → R) (n : ℤ) :
    HasSum (fun m : ℕ => φ.coeff (n - m) * g m)
      ((φ * HahnSeries.ofPowerSeries ℤ R (.mk g)).coeff n) := by
  have sum := hasSum_coeff_mul (.ofPowerSeries ℤ R (.mk g)) φ n
  rw [← Nat.cast_injective.hasSum_iff (by rintro (_ | _) <;> simp [PowerSeries.coeff_coe])] at sum
  simpa [mul_comm, Function.comp_def] using sum
variable (e : ℕ) [NeZero e]
noncomputable def substXPow : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  __ := HahnSeries.embDomainRingHom (.mulLeft (e : ℤ)) (mul_right_injective₀ (NeZero.ne _))
    fun _ _ ↦ mul_le_mul_iff_right₀ (mod_cast NeZero.pos e)
  commutes' c := by simpa only [algebraMap_eq_hahnSeriesC] using! HahnSeries.embDomainRingHom_C
theorem coeff_substXPow (f : R⸨X⸩) (n : ℤ) : (substXPow e f).coeff (e * n) = f.coeff n :=
  HahnSeries.embDomain_coeff
theorem coeff_substXPow_eq_ite (f : R⸨X⸩) (n : ℤ) :
    (substXPow e f).coeff n = if (e : ℤ) ∣ n then f.coeff (n / e) else 0 := by
  split_ifs with dvd
  · rw [← coeff_substXPow e f, Int.mul_ediv_cancel' dvd]
  · exact HahnSeries.embDomain_of_notMem_range fun ⟨m, eq⟩ ↦ dvd ⟨m, eq.symm⟩
theorem substXPow_coe (g : PowerSeries R) :
    substXPow e (g : R⸨X⸩) = g.expand e (NeZero.ne e) := by
  ext n
  obtain neg | nonneg := lt_or_ge n 0
  · simp [coeff_substXPow_eq_ite, PowerSeries.coeff_coe, neg,
      Int.ediv_neg_of_neg_of_pos neg (Nat.cast_pos.2 (NeZero.pos e))]
  · lift n to ℕ using nonneg
    simp only [coeff_substXPow_eq_ite, ← Int.natCast_ediv, Int.natCast_dvd_natCast,
      coeff_coe_powerSeries, PowerSeries.coeff_expand]
variable {e} in
theorem le_orderTop_substXPow_iff :
    (e * n : ℤ) ≤ (substXPow e φ).orderTop ↔ n ≤ φ.orderTop := by
  have order_eq : (substXPow e φ).orderTop = φ.orderTop.map ((e : ℤ) * ·) :=
    HahnSeries.orderTop_embDomain
  rw [order_eq, ← WithTop.map_coe ((e : ℤ) * ·), WithTop.map_le_iff _ (by simp [NeZero.pos e])]
theorem StartsWith.substXPow {n : ℤ} {c : R} (hφ : StartsWith φ n c) :
    StartsWith (substXPow e φ) (e * n) c where
  le := le_orderTop_substXPow_iff.2 hφ.le
  coeff_eq := by rw [coeff_substXPow, hφ.coeff_eq]
theorem StartsWith.rescale {g : PowerSeries R} {n : ℕ} {c : R} (hg : StartsWith (g : R⸨X⸩) n c)
    (ζ : R) : StartsWith (g.rescale ζ : R⸨X⸩) n (ζ ^ n * c) where
  le := le_orderTop_of_coeff_eq_zero hg.le fun _ _ ↦ by simp_all [PowerSeries.coeff_coe]
  coeff_eq := by simp [← hg.coeff_eq]
theorem mapRingHom_substXPow {S : Type*} [CommRing S] (ρ : R →+* S) (φ : R⸨X⸩) :
    mapRingHom ρ (substXPow e φ) = substXPow e (mapRingHom ρ φ) := by
  ext
  simp [coeff_substXPow_eq_ite, apply_ite ρ]
end LaurentSeries
section
namespace Modular
end Modular
open Modular
open LaurentSeries
section Coefficients
variable {R : Type*} [CommRing R] {φ : R⸨X⸩}
noncomputable def Modular.coeffSubring (S : Subring R) : Subring R⸨X⸩ :=
  (mapRingHom S.subtype).range.copy {φ | ∀ n, φ.coeff n ∈ S} <| Set.ext fun _ =>
    ⟨fun mem => exists_mapRingHom_eq fun n => ⟨⟨_, mem n⟩, rfl⟩,
      fun ⟨g, eq⟩ n => eq ▸ (g.coeff n).2⟩
theorem Modular.coeffSubring_eq_range (S : Subring R) : coeffSubring S = (mapRingHom S.subtype).range :=
  Subring.copy_eq ..
theorem Modular.single_mem_coeffSubring {S : Subring R} (n : ℤ) {c : R} (hc : c ∈ S) :
    HahnSeries.single n c ∈ coeffSubring S :=
  fun m => by simp [HahnSeries.coeff_single, ite_mem, hc]
theorem Modular.smul_mem_coeffSubring {S : Subring R} {c : R} (hc : c ∈ S) (hφ : φ ∈ coeffSubring S) :
    c • φ ∈ coeffSubring S :=
  fun n => mul_mem hc (hφ n)
theorem Modular.ofPowerSeries_mem_coeffSubring {S : Subring R} {g : PowerSeries R}
    (hg : ∀ n, g.coeff n ∈ S) : HahnSeries.ofPowerSeries ℤ R g ∈ coeffSubring S :=
  fun n => by simp [PowerSeries.coeff_coe, ite_mem, hg]
theorem map_units_zpow {A K : Type*} [Ring A] [Field K] (f : A →+* K) (u : Aˣ) (k : ℤ) :
    f (u ^ k : Aˣ) = f u ^ k :=
  map_zpow (f.toMonoidHom.comp (Units.coeHom A)) u k
theorem LaurentSeries.StartsWith.zpow_mem_coeffSubring {K : Type*} [Field K] {S : Subring K}
    {φ : K⸨X⸩} {n : ℤ} {c : K} (start : StartsWith φ n c) (hφ : φ ∈ coeffSubring S) (k : ℤ)
    (inv : c⁻¹ ∈ S := by simp) (ne : c ≠ 0 := by simp) : φ ^ k ∈ coeffSubring S := by
  obtain ⟨g, rfl⟩ := (coeffSubring_eq_range S).le hφ
  obtain ⟨pole, rfl⟩ := start
  have start : StartsWith g n (g.coeff n) :=
    ⟨le_orderTop_of_coeff_eq_zero pole fun _ zero => Subtype.ext zero, rfl⟩
  obtain ⟨u, rfl⟩ : IsUnit g :=
    start.isUnit (.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (mul_inv_cancel₀ ne)))
  exact (coeffSubring_eq_range S).ge ⟨_, map_units_zpow ..⟩
theorem Modular.substXPow_mem_coeffSubring {S : Subring R} (e : ℕ) [NeZero e] (hφ : φ ∈ coeffSubring S) :
    substXPow e φ ∈ coeffSubring S :=
  fun n => by simp [coeff_substXPow_eq_ite, ite_mem, hφ _]
end Coefficients
open ZMod (stdAddChar)
variable {N : ℕ} [NeZero N]
theorem Modular.stdAddChar_natCast_mul (a : ℕ) [NeZero a] (t : ℤ) :
    stdAddChar (a * t : ZMod (N * a)) = stdAddChar (t : ZMod N) := by
  simp only [← Int.cast_natCast (R := ZMod _) a, ← Int.cast_mul, ZMod.stdAddChar_coe]
  exact congrArg _ (by push_cast; field [NeZero.ne (a : ℂ)])
theorem Modular.sum_stdAddChar (x : ZMod N) : ∑ t, stdAddChar (t * x) = if x = 0 then (N : ℂ) else 0 := by
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
theorem Modular.eq_zero_of_eq_stdAddChar_mul {t : ZMod N} (ht : t ≠ 0) {z : ℂ}
    (eigen : z = stdAddChar t * z) : z = 0 :=
  eq_zero_of_mul_eq_self_left
    (((ZMod.isPrimitive_stdAddChar N).zmod_char_eq_one_iff _ _).not.2 ht) eigen.symm
theorem Modular.stdAddChar_pow_eq_one (t : ZMod N) : stdAddChar t ^ N = 1 := by
  simp [← AddChar.map_nsmul_eq_pow]
variable (N) in
noncomputable def Modular.cyclotomicIntegers : Subring ℂ :=
  (Algebra.adjoin ℤ {z | z ^ N = 1}).toSubring
theorem Modular.stdAddChar_mem_cyclotomicIntegers (t : ZMod N) : stdAddChar t ∈ cyclotomicIntegers N :=
  Algebra.subset_adjoin (stdAddChar_pow_eq_one t)
theorem Modular.cyclotomicIntegers_le (O : ValuationSubring ℂ) : cyclotomicIntegers N ≤ O.toSubring :=
  Algebra.adjoin_le (S := subalgebraOfSubring O.toSubring) fun _ root =>
    (O.pow_mem_iff (NeZero.ne N)).1 (root.symm ▸ one_mem O)
end
end
