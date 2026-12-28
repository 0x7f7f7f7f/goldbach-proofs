import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Ogp01Holomorphic.Local15
import Conjectures.Goldbach.Ogp01Holomorphic.Local16
import Conjectures.Goldbach.Ogp01Holomorphic.Local17
import Conjectures.Goldbach.Ogp01Holomorphic.Local18
import Conjectures.Goldbach.Ogp01Holomorphic.Local19
import Conjectures.Goldbach.Ogp01Holomorphic.Local20
import Conjectures.Goldbach.Ogp01Holomorphic.Local21
import Conjectures.Goldbach.Ogp01Holomorphic.Local22
import Conjectures.Goldbach.Ogp01Holomorphic.Local23
import Conjectures.Goldbach.Ogp01Holomorphic.Local24
import Conjectures.Goldbach.Ogp01Holomorphic.Local25
import Conjectures.Goldbach.Ogp01Holomorphic.Local26
import Conjectures.Goldbach.Ogp01Holomorphic.Local27
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Places.DecompositionCompletion
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.ComputeDegree
import New.Main
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- MatrixTest.Continue
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace.Log
open Sums Real Filter Set
open scoped Topology
namespace Mellin
def Scaling (d : ℕ → ℂ) (a b : ℝ) : Prop :=
  ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → ∀ t : ℝ, 1 ≤ t →
    ∀ f : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → Function.support f ⊆ window →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, ∀ y, ‖iteratedDeriv j f y‖ ≤ t^j * R) →
        ‖test d x f‖ ≤ C * x ^ a * t ^ b * R
variable {d : ℕ → ℂ} {α a b ε : ℝ}
lemma scaling_mild (h : Mild d α) (hε : 0 < ε) :
    ∃ k : ℕ, Scaling d (α-1/2+ε) k := by
  obtain ⟨k,C,hC,h⟩ := h _ compact ε hε
  refine ⟨k,k,C,hC, fun x hx t ht f hf hs R hR hb ↦ ?_⟩
  rw [rpow_natCast, mul_assoc]
  apply h x hx f hf hs _ (by positivity)
  exact fun j hj y ↦ (hb j hj y).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hj) hR)
lemma Scaling.block_bound (h : Scaling d a b) (A B : ℝ) :
    ∃ C > (0 : ℝ), ∀ m (s : ℂ), s.re ∈ Icc A B →
      ‖block d m s‖ ≤ C * (X m ^ (a+1-s.re) * height s ^ b) := by
  obtain ⟨k,C,hC,h⟩ := h
  obtain ⟨D,hD,hb⟩ := ψ_bound A B k
  refine ⟨C*D, by positivity, fun m s hs ↦ ?_⟩
  rw [block_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (X_pos m),
    Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (u_pos m).le]
  have ht := h _ (X_ge m) _ (one_le_height s) _ (ψ_smooth m s) (ψ_support m s)
    _ hD.le (hb m s hs)
  have hx := X_pos m
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (u_le m) (by positivity)) ht
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [add_sub_assoc, rpow_add hx]
  ring
lemma summable_X (hε : 0 < ε) : Summable fun m ↦ X m ^ (-ε) := by
  refine ((summable_geometric_of_lt_one (exp_pos (-ε)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hε))).mul_right (exp (-ε))).congr fun m ↦ ?_
  rw [← exp_nat_mul, X, ← exp_add, ← exp_mul]
  ring_nf
def Normal (d : ℕ → ℂ) (A B : ℝ) (g : ℂ → ℝ) : Prop :=
  ∃ w : ℕ → ℝ, Summable w ∧ (∀ m, 0 ≤ w m) ∧
    ∀ m (s : ℂ), s.re ∈ Icc A B → ‖block d m s‖ ≤ w m * g s
variable {A : ℝ}
lemma normal_mild (h : Mild d α) (hA : α + 1/2 < A) (B : ℝ) :
    ∃ k : ℕ, Normal d A B (fun s ↦ height s ^ k) := by
  let ε := (A - (α+1/2)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hA)
  obtain ⟨k,hk⟩ := scaling_mild h hε
  obtain ⟨C,hC,h⟩ := hk.block_bound A B
  refine ⟨k, _, (summable_X hε).mul_left C, fun m ↦ ?_, fun m s hs ↦ (h m s hs).trans ?_⟩
  · have := X_pos m; positivity
  · rw [mul_assoc, rpow_natCast]
    have := height_pos s
    have := one_le_X m
    gcongr
    unfold ε; linarith [hs.1]
lemma analytic (h : Mild d α) : AnalyticOnNhd ℂ (first d) {s | α + 1/2 < s.re} := by
  intro s hs
  change α + 1/2 < s.re at hs
  obtain ⟨A,hA,hAs⟩ := exists_between hs
  obtain ⟨B,hB⟩ := exists_gt s.re
  obtain ⟨R,hR⟩ := exists_gt (height s)
  obtain ⟨k,w,hw,hp,h⟩ := normal_mild h hA B
  have ho : IsOpen (Complex.re ⁻¹' Ioo A B ∩ {z | height z < R}) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_const.add Complex.continuous_im.abs) continuous_const)
  refine (Complex.differentiableOn_tsum_of_summable_norm (hw.mul_right (R ^ k))
    (fun m ↦ (diff_block d m).differentiableOn) ho ?_).analyticAt
    (ho.mem_nhds ⟨⟨hAs,hB⟩,hR⟩)
  exact fun m z hz ↦ (h m z (Ioo_subset_Icc_self hz.1)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (height_pos z).le (le_of_lt hz.2) k) (hp m))
end Mellin
end CurveBSD.BSDSpec.Trace.Log
end
end
-- TransferTest.Goal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace CurveBSD.BSDSpec.Trace
open Abelian Sums
def Smooth (F : Frame ℚ) : Prop :=
  ∀ (ℓ : Nat.Primes) (Γ E : Type)
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [Field E] [NumberField E],
    ∀ (T : Template ℓ Γ E) (r : Run F T), Mild r.d T.weight
def SmoothInput : Prop := ∃ F, Smooth F
end CurveBSD.BSDSpec.Trace
end
end
-- TransferTest.Values
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open scoped NNReal
def valuation (w : Prolong v) : Valuation Ω ℝ≥0 where
  toFun x := ⟨w.abs x,w.abs.nonneg x⟩
  map_zero' := by ext;exact w.abs.map_zero
  map_one' := by ext;exact w.abs.map_one
  map_mul' x y := by ext;exact w.abs.map_mul x y
  map_add_le_max' x y := by
    rcases le_max_iff.mp (w.nonarch x y) with h|h
    · exact le_max_of_le_left (NNReal.coe_le_coe.mp h)
    · exact le_max_of_le_right (NNReal.coe_le_coe.mp h)
def location (w : Prolong v) : ClosurePlace := (valuation w).valuationSubring
lemma member_iff (x : Ω) : x ∈ location w ↔ w.abs x ≤ 1 := by
  rw [location,Valuation.mem_valuationSubring_iff,← NNReal.coe_le_coe]
  rfl
lemma weak_iff (x : Ω) : (location w).valuation x ≤ 1 ↔ w.abs x ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, member_iff]
lemma strict_iff (x : Ω) : (location w).valuation x < 1 ↔ w.abs x < 1 := by
  rw [location, ← (valuation w).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one,
    ← NNReal.coe_lt_coe]
  rfl
lemma decomposition (h : w.Decomposition g) : g ∈ decompGroup GQ (location w) := by
  rw [mem_decompGroup_iff]
  intro x
  rw [member_iff,member_iff]
  exact iff_of_eq (congrArg (· ≤ 1) (h x))
lemma inertia (h : w.Inertia g) : g ∈ inertiaGroup GQ (location w) := by
  rw [mem_inertiaGroup_iff]
  refine ⟨decomposition h.1,fun x hx => (strict_iff _).mpr ?_⟩
  rw [pow_one]
  exact h.2 x ((weak_iff _).mp hx)
lemma isFrob (h : w.Arithmetic g) : IsFrob (location w) (Abelian.q v) g :=
  ⟨decomposition h.1,fun x hx => (strict_iff _).mpr (h.2 x ((weak_iff _).mp hx))⟩
lemma normalized (p : Nat.Primes) (hp : p.val ∣ Abelian.q v) (w : Prolong v) :
    (location w).valuation p.val < 1 := by
  rw [strict_iff]
  change w.abs p.val < 1
  rw [w.normalization p hp]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
lemma index (p : Nat.Primes) (hp : p.val ∣ Abelian.q v) (w : Prolong v) :
    v = New.ratPlace p.prop := by
  by_contra h
  have hv := New.valuation_eq_one_of_ne_ratPlace p.prop h
  have hu := (w.above (p.val:ℚ)⁻¹).mpr (by rw [map_inv₀,hv,inv_one])
  rw [map_inv₀,map_natCast,map_inv₀,w.normalization p hp,inv_inv] at hu
  exact (show 1 < (p.val:ℝ) by exact_mod_cast p.prop.one_lt).not_ge hu
end GLPrime.Published
end
end
-- TransferTest.Frame
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
lemma index_rat (F : Trace.Frame ℚ) (v : F.V) :
    F.index v = New.ratPlace (F.p v).prop :=
  index _ (by rw [← F.q_eq];exact F.p_dvd _) (F.prolong v)
lemma norm_rat (F : Trace.Frame ℚ) (v : F.V) : F.q v = (F.p v).val := by
  rw [F.q_eq,index_rat]
  exact New.q_ratPlace _
lemma prime_bij (F : Trace.Frame ℚ) : Function.Bijective F.p := by
  constructor
  · intro v v' hv
    apply F.index.injective
    rw [index_rat,index_rat F v']
    simpa using congrArg (fun p : Nat.Primes => New.ratPlace p.prop) hv
  intro p
  let v := F.index.symm (New.ratPlace p.prop)
  refine ⟨v,Subtype.ext ?_⟩
  rw [← norm_rat,F.q_eq]
  unfold v
  rw [Equiv.apply_symm_apply]
  exact New.q_ratPlace _
lemma val_small (F : Trace.Frame ℚ) (v : F.V) :
    (location (F.prolong v)).valuation (F.p v).val < 1 :=
  normalized _ (by rw [← F.q_eq];exact F.p_dvd _) _
lemma arithmetic (F : Trace.Frame ℚ) (v : F.V) :
    PlaceTheory.Arithmetic (F.p v).val (F.frob v) := by
  refine ⟨_,val_small F v,?_⟩
  have h := isFrob (F.arithmetic v)
  rwa [← F.q_eq,norm_rat] at h
lemma unram (F : Trace.Frame ℚ) (v : F.V) (h : g ∈ F.inertia v) :
    g ∈ inertiaGroup GQ (location (F.prolong v)) :=
  inertia ((F.mem_inertia v g).mp h)
lemma sum_one (F : Trace.Frame ℚ) (d : F.V → ℂ) (v : F.V) :
    Sums.aggregate F.q d (F.p v).val = d v := by
  have he : {u | F.q u = (F.p v).val} = {v} := by
    ext u
    simp only [Set.mem_ofPred_eq,norm_rat,Set.mem_singleton_iff]
    exact ⟨fun h => (prime_bij F).1 (Subtype.ext h),fun h => h ▸ rfl⟩
  rw [Sums.aggregate,he,finsum_mem_singleton]
lemma sum_other (F : Trace.Frame ℚ) (d : F.V → ℂ) (h : ¬ p.Prime) :
    Sums.aggregate F.q d p = 0 := by
  have he : {u | F.q u = p} = ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq,norm_rat,Set.notMem_empty,iff_false]
    exact fun h' => h (h' ▸ (F.p u).prop)
  rw [Sums.aggregate,he,finsum_mem_empty]
end GLPrime.Published
end
end
-- TransferTest.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {G K L : Type} [Group G] [Field K] [Field L]
  {f : G → K} {i : K →+* L} {ψ : G →* K}
def mult (ψ : G →* K) : (G → K) →ₗ[K] G → K where
  toFun f x := f x * ψ x
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]
lemma shift_le (f : G → K) (ψ : G →* K) :
    Harmonic.translates (mult ψ f) ≤ (Harmonic.translates f).map (mult ψ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨(ψ x) • (fun g => f (x*g) : G → K), Submodule.smul_mem _ _
    (Submodule.subset_span ⟨x,rfl⟩),?_⟩
  funext g
  simp [mult,mul_left_comm]
lemma finite_shift (h : Module.Finite K (Harmonic.translates f)) :
    Module.Finite K (Harmonic.translates (mult ψ f)) := by
  let := h
  exact Submodule.finiteDimensional_of_le (shift_le f ψ)
def opposite (ψ : G →* K) : G →* K where
  toFun g := (ψ g)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]
lemma twist_remove {w : G →* K}
    (h : (w : G → K) ∈ Harmonic.translates (mult ψ f)) :
    ∃ u : G →* K, (u : G → K) ∈ Harmonic.translates f := by
  obtain ⟨g,hg,he⟩ := shift_le f ψ h
  refine ⟨w * opposite ψ,?_⟩
  suffices (⇑(w * opposite ψ) : G → K) = g by exact this.symm ▸ hg
  funext x
  have hp : ψ x ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit x).map ψ)
  have hw : g x * ψ x = w x := congrFun he x
  simp only [MonoidHom.mul_apply,opposite,MonoidHom.coe_mk,OneHom.coe_mk,← hw,mul_assoc,mul_inv_cancel₀ hp,mul_one]
lemma descend [Algebra K L] (a b : G → K)
    (h : (fun g => algebraMap K L (a g)) ∈
      Harmonic.translates (fun g => algebraMap K L (b g))) :
    a ∈ Harmonic.translates b := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have h₁ (x : K) : r (algebraMap K L x) = x := LinearMap.congr_fun hr x
  have h₂ (v : G → L) (hv : v ∈ Harmonic.translates (fun g => algebraMap K L (b g)))
      (z : L) : (fun g => r (z * v g)) ∈ Harmonic.translates b := by
    induction hv using Submodule.span_induction generalizing z with
    | mem v hv =>
      obtain ⟨x,rfl⟩ := hv
      have he : (fun g => r (z * algebraMap K L (b (x*g)))) =
          r z • (fun g => b (x*g)) := by
        funext g
        rw [mul_comm,← Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
    | zero => simp only [Pi.zero_apply,mul_zero,map_zero]; exact Submodule.zero_mem _
    | add v u _ _ hv hu => simp only [Pi.add_apply,mul_add,map_add]; exact Submodule.add_mem _ (hv z) (hu z)
    | smul c v _ hv => simpa [mul_assoc] using hv (z*c)
  simpa only [one_mul,h₁] using h₂ _ h 1
end GLPrime.Published
end
end
-- OAITwist.Algebra
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
lemma available (ℓ : Nat.Primes) : Nonempty (Algebra ℚ_[ℓ] ℂ) := by
  obtain ⟨φ,_⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl ℓ.val))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl ℓ.val)).injective
  exact ⟨(φ.symm.toRingHom.comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ.val))).toAlgebra⟩
variable [Algebra ℚ_[ℓ] ℂ]
def tr (T : Table ℓ c k a) (d : ℕ) (ψ : GQ →* ℚ_[ℓ]) (g : GQ) : ℂ :=
  algebraMap ℚ_[ℓ] ℂ (character T.ρ d g * ψ g)
lemma tr_weak (T : Table ℓ c k a) (d : ℕ) (hψ : Continuous ψ) :
    Weak ℓ (tr T d ψ) := by
  intro f
  have he (x : ℚ_[ℓ]) : f (algebraMap ℚ_[ℓ] ℂ x) = x * f 1 := by
    have h := f.map_smul x (1:ℂ)
    rw [Algebra.smul_def,mul_one] at h
    exact h
  simp only [tr,he]
  exact ((T.all d).1.mul hψ).mul continuous_const
lemma tr_rank (T : Table ℓ c k a) (d : ℕ) (ψ : GQ →* ℚ_[ℓ]) :
    Module.Finite ℂ (Trace.translates (tr T d ψ)) := by
  let j := algebraMap ℚ_[ℓ] ℂ
  have he : tr T d ψ = mult (j.toMonoidHom.comp ψ)
      (character (transport T.ρ j 1) d) := by
    funext g
    change j (character T.ρ d g * ψ g) = character (transport T.ρ j 1) d g * j (ψ g)
    rw [map_mul,character,character,transport_trace,transport_det,H_map]
  rw [he]
  exact finite_shift (ψ:=j.toMonoidHom.comp ψ) (Harmonic.rank (transport T.ρ j 1) d).1
lemma tr_exclude (hℓ : 2 < ℓ.val) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM a)
    (hd : 0 < d) (ψ : GQ →* ℚ_[ℓ]) (n : ℕ) :
    (⇑(cyclo ℚ ℓ) : GQ → ℂ) ^ n ∉ Trace.translates (tr T d ψ) := by
  intro h
  have he : (⇑(cyclo ℚ ℓ) : GQ → ℂ) ^ n =
      (fun g : GQ => algebraMap ℚ_[ℓ] ℂ ((eps ℓ ^ n) g)) := by
    funext g
    rw [Pi.pow_apply]
    have hv : ((eps ℓ) ^ n) g = (eps ℓ g) ^ n :=
      MonoidHom.pow_apply _ _ _
    rw [hv,map_pow]
    rfl
  rw [he] at h
  have hh := descend (⇑(eps ℓ ^ n)) (mult ψ (character T.ρ d)) h
  obtain ⟨u,hu⟩ := twist_remove hh
  exact GammaMatch.no_character hℓ.ne' hf T hc hn hd u hu
end GLPrime.Published
end
end
-- OAITwist.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
variable {α : ℝ} {b : ℕ → ℂ} {P : ℕ}
structure Packet (T : Table ℓ c k a) (d : ℕ) (ψ : GQ →* ℚ_[ℓ]) (α : ℝ)
    (b : ℕ → ℂ) (P : ℕ) : Prop where
  odd : 2 < ℓ.val
  complexConj : IsComplexConj c
  form : ∃ (N : ℕ) (χ : DirichletCharacter ℂ N), OGP.Form N k χ a
  noncm : ¬ HolShift.HasCM a
  degree : 0 < d
  cont : Continuous ψ
  nonneg : 0 ≤ α
  bound : ℓ.val < P
  support : ∀ n, ¬ n.Prime → b n = 0
  localData : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime],
    (∀ A : ClosurePlace, A.valuation (p:Ω) < 1 →
      ∀ i ∈ inertiaGroup GQ A, T.ρ i = 1 ∧ ψ i = 1) ∧
    ∃ u : T.E, IsIntegral ℤ u ∧ T.arch u = b p ∧
      (∀ g : GQ, PlaceTheory.Arithmetic p g → T.localMap u = character T.ρ d g * ψ g) ∧
      (∀ j : T.E →+* ℂ, ‖j u‖ ≤ (d+1:ℝ) * (p:ℝ)^α)
namespace Packet
variable [Algebra ℚ_[ℓ] ℂ] (D : Packet T d ψ α b P)
def template : Template ℓ GQ T.E where
  c := tr T d ψ
  χ := cyclo ℚ ℓ
  ι := T.arch
  ιℓ := (algebraMap ℚ_[ℓ] ℂ).comp T.localMap
  α := fun _ => α
  bound := (d:ℝ)+1
  central g h := by
    unfold tr
    rw [(T.all d).2.1,map_mul ψ g,map_mul ψ h,mul_comm (ψ g)]
  weak := tr_weak T d D.cont
  rank_finite := tr_rank T d ψ
  excludes := by
    obtain ⟨N,χ,hf⟩ := D.form
    exact tr_exclude D.odd hf T D.complexConj D.noncm D.degree ψ
  nonneg _ := D.nonneg
  bound_nonneg := by positivity
lemma weight : (D.template).weight = α := rfl
end Packet
end GLPrime.Published
end
end
-- OAITwist.Run
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
variable {α : ℝ} {b : ℕ → ℂ} {P : ℕ}
namespace Packet
variable [Algebra ℚ_[ℓ] ℂ] (D : Packet T d ψ α b P)
lemma excluded (F : Trace.Frame ℚ) (P : ℕ) :
    ∃ bad : Finset F.V, ∀ v, v ∉ bad ↔ P ≤ (F.p v).val := by
  let e : F.V → ℕ := fun v => (F.p v).val
  have he : Function.Injective e := fun _ _ h => (prime_bij F).1 (Subtype.ext h)
  refine ⟨(range P).preimage e he.injOn,fun v => ?_⟩
  simp only [mem_preimage,mem_range,not_lt,e]
omit [Algebra ℚ_[ℓ] ℂ] in
include D in
lemma read (F : Trace.Frame ℚ) (v : F.V) :
    ∃ u : 𝓞 T.E,
      (P ≤ (F.p v).val → T.arch (u:T.E) = b (F.p v).val ∧
        T.localMap (u:T.E) = character T.ρ d (F.frob v) * ψ (F.frob v)) ∧
      (∀ j : InfinitePlace T.E, j (u:T.E) ≤ (d+1:ℝ) * (F.q v:ℝ)^α) ∧
      (¬P ≤ (F.p v).val → u = 0) := by
  by_cases hv : P ≤ (F.p v).val
  · obtain ⟨u,hu,he,hg,hj⟩ := (D.localData (F.p v).val hv).2
    refine ⟨⟨u,hu⟩,fun _ => ⟨he,hg _ (arithmetic F v)⟩,fun j => ?_,fun h => (h hv).elim⟩
    rw [norm_rat,← j.norm_embedding_eq]
    exact hj j.embedding
  refine ⟨0,fun h => (hv h).elim,fun j => ?_,fun _ => rfl⟩
  change j 0 ≤ _
  rw [map_zero]
  positivity
lemma run (F : Trace.Frame ℚ) : ∃ r : Run F D.template,
    ∀ n : ℕ, r.d n = if P ≤ n then b n else 0 := by
  obtain ⟨bad,hbad⟩ := excluded F P
  choose u hu hj hz using D.read F
  have hs (v : F.V) (hv : v ∉ bad) : F.p v ≠ ℓ :=
    fun h => by have := D.bound.trans_le ((hbad v).mp hv);rw [h] at this;exact lt_irrefl _ this
  have hr (v : F.V) (hv : v ∉ bad) (i : GQ) (hi : i ∈ F.inertia v) (g : GQ) :
      tr T d ψ (i*g) = tr T d ψ g := by
    obtain ⟨h₁,h₂⟩ := (D.localData _ ((hbad v).mp hv)).1 _ (val_small F v) _ (unram F v hi)
    unfold tr character
    rw [map_mul T.ρ,h₁,one_mul,map_mul ψ,h₂,one_mul]
  have hf (v : F.V) (hv : v ∉ bad) :
      D.template.ιℓ (u v:T.E) = D.template.c (F.frob v) :=
    congrArg (algebraMap ℚ_[ℓ] ℂ) (hu v ((hbad v).mp hv)).2
  have he (v : F.V) (hv : v ∈ bad) : u v = 0 := hz v fun h => (hbad v).mpr h hv
  let r : Run F D.template :=
    ⟨bad,MonoidHom.id GQ,u,Function.surjective_id,continuous_id,fun _ => rfl,hs,hr,hf,hj,he⟩
  refine ⟨r,fun n => ?_⟩
  by_cases hp : n.Prime
  · obtain ⟨v,hv⟩ := (prime_bij F).2 ⟨n,hp⟩
    have h : (F.p v).val = n := congrArg Subtype.val hv
    rw [← h,Run.d,sum_one]
    change T.arch (u v:T.E) = _
    split_ifs with h'
    · exact (hu v h').1
    rw [hz v h']
    exact map_zero _
  rw [Run.d,sum_other F _ hp,D.support _ hp,ite_self]
end Packet
end GLPrime.Published
end
end
-- OAITwist.Apply
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
variable {α : ℝ} {b : ℕ → ℂ} {P : ℕ}
theorem Packet.mild (D : Packet T d ψ α b P) (h : SmoothInput) : Sums.Mild b α := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨i⟩ := available ℓ
  obtain ⟨r,hr⟩ := D.run F
  have hh := hF ℓ GQ T.E D.template r
  rw [D.weight] at hh
  refine hh.congr_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop P] with n hn
  rw [hr,ite_eq_left hn]
end GLPrime.Published
end
end
-- Balancing.Determinant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
open GLPrime.Projective
variable {A : ClosurePlace}
def balance (T : Table ℓ c k a) (m : ℕ) :=
  ((eps ℓ.val)^(k-1) * opposite (AbTrace.d T.ρ))^m
lemma balance_eval (T : Table ℓ c k a) (m : ℕ) (g : GQ) :
    balance T m g = (eps ℓ.val g ^ (k-1) / (T.ρ g).det)^m := by
  change ((eps ℓ.val ^ (k-1) * opposite (AbTrace.d T.ρ))^m) g = _
  rw [MonoidHom.pow_apply,MonoidHom.mul_apply,MonoidHom.pow_apply,div_eq_mul_inv]
  rfl
lemma balance_cont (T : Table ℓ c k a) (m : ℕ) : Continuous (balance T m) := by
  apply Continuous.congr
    (((eps_cont ℓ).pow (k-1)).div (AbTrace.det_cont T.cont) (fun g => det_ne T.ρ g) |>.pow m)
  exact fun g => (balance_eval T m g).symm
lemma balance_inertia [hp : Fact p.Prime] (hv : A.valuation (p:Ω) < 1)
    (hp' : p ≠ ℓ.val) (hi : g ∈ inertiaGroup GQ A) (h : T.ρ g = 1) (m : ℕ) :
    balance T m g = 1 := by
  have ht : eps ℓ g = (1:ℕ) := by
    apply Fiber.eps_eq
    intro i
    rw [Fiber.tame hv (((Nat.coprime_primes hp.out ℓ.prop).mpr hp').pow_right i) hi]
    simp
  rw [balance_eval,ht,h,Matrix.det_one,Nat.cast_one,one_pow,div_one,one_pow]
lemma inverse_phase [NeZero N] [hp : Fact p.Prime] (h : DataAt T χ p)
    (hp' : p ≠ ℓ.val) (hc : p.Coprime N) :
    ∃ z : T.E, IsIntegral ℤ z ∧ T.arch z = (χ p)⁻¹ ∧
      (∀ g, PlaceTheory.Arithmetic p g → ∀ m : ℕ, T.localMap (z^m) = balance T m g) ∧
      ∀ j : T.E →+* ℂ, ‖j z‖ = 1 := by
  obtain ⟨x,y,_,_,_,hy,he⟩ := h
  let z := (p:T.E)^(k-1) / y
  have hu := (ZMod.isUnit_iff_coprime p N).mpr hc
  have hχ : χ p ^ Nat.card (ZMod N)ˣ = 1 := by
    rw [← map_pow,show (p:ZMod N)^Nat.card (ZMod N)ˣ = 1 from
      congrArg Units.val (pow_card_eq_one' (x:=hu.unit)),map_one]
  have ha : T.arch z = (χ p)⁻¹ := by
    have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    unfold z
    rw [map_div₀,map_pow,map_natCast,hy,div_eq_mul_inv,mul_inv_rev,
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp₀),one_mul]
  have hv : z ^ Nat.card (ZMod N)ˣ = 1 := by
    apply T.arch.injective
    rw [map_pow,ha,inv_pow,hχ,inv_one,map_one]
  have hN := Nat.card_pos (α:=(ZMod N)ˣ)
  refine ⟨z,IsIntegral.of_pow hN (by rw [hv];exact isIntegral_one),ha,?_,?_⟩
  · intro g hg m
    unfold z
    rw [map_pow,map_div₀,map_pow,map_natCast,← (he g hg).2,balance_eval,Fiber.eps_prime hg hp']
  intro j
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hv,map_one]) hN.ne'
end GLPrime.Published
end
end
-- Balancing.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
open GLPrime.Projective
variable {A : ClosurePlace}
open GLPrime.Line
def shift (α : ℝ) (f : ℕ → ℂ) (n : ℕ) := (n:ℂ)^(α:ℂ) * f n
def slope (k d : ℕ) := ((↑(k-1:ℕ):ℝ)/2)*(d:ℝ)
lemma slope_eq (k d p : ℕ) : (p:ℝ)^slope k d = root k p ^ d := by
  rw [slope,Real.rpow_mul_natCast (by positivity),root,Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (p:ℝ) (k-1),← Real.rpow_mul (by positivity),
    show (↑(k-1:ℕ):ℝ)/2 = (↑(k-1:ℕ):ℝ)*(1/2) by ring]
def untwisted (N k : ℕ) (a : ℕ → ℂ) (d : ℕ) :=
  Satake.sym N k a d (1:DirichletCharacter ℂ 1)
lemma untwisted_zero (N k d : ℕ) (a : ℕ → ℂ) (hp : ¬ p.Prime) :
    untwisted N k a d p = 0 := by simp [untwisted,Satake.sym,hp]
lemma untwisted_eq (hf : OGP.Form N k χ a) (hp : p.Prime) (hn : ¬ p ∣ N) (d : ℕ) :
    shift (slope k d) (untwisted N k a d) p = a (p^d) * ((χ p)⁻¹)^(d/2) := by
  have h : (p:ℂ)^(slope k d:ℂ) = (root k p:ℂ)^d := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow (by positivity),slope_eq,
      Complex.ofReal_pow]
  have hψ : (1:DirichletCharacter ℂ 1) p = 1 := by
    rw [show (p:ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
  rw [shift,untwisted,h,sym_formula hf hp hn,power hf hp,hψ,mul_one,← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (root_pos k hp).ne'))]
end GLPrime.Published
end
end
-- Balancing.AllDegrees
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.GalChar GLPrime.Local
variable {ℓ : Nat.Primes} {a : ℕ → ℂ} {c : GQ} {χ : DirichletCharacter ℂ N}
  {T : Table ℓ c k a} {ψ : GQ →* ℚ_[ℓ]} {d : ℕ}
open GLPrime.Projective
variable {A : ClosurePlace}
open GLPrime.Line
theorem packets (hℓ : 2 < ℓ.val) (hf : OGP.Form N k χ a) (hn : ¬ HolShift.HasCM a)
    (hc : IsComplexConj c) (T : Table ℓ c k a) :
    ∃ P : ℕ, N < P ∧ ∀ d : ℕ, 0 < d →
      Packet T d (balance T (d/2)) (slope k d)
        (shift (slope k d) (untwisted N k a d)) P := by
  have : NeZero N := ⟨hf.level.ne'⟩
  obtain ⟨P,hP⟩ := eventually_atTop.1
    (((eventually_gt_atTop N).and (eventually_gt_atTop ℓ.val)).and
      (T.primes.and (Projective.data hf T)))
  refine ⟨P,(hP P le_rfl).1.1,fun d hd => ⟨hℓ,hc,⟨N,χ,hf⟩,hn,hd,balance_cont T _,
    by unfold slope;positivity,(hP P le_rfl).1.2,?_,?_⟩⟩
  · intro n h
    rw [shift,untwisted_zero N k d a h,mul_zero]
  intro p hp hp'
  obtain ⟨⟨hpN,hpℓ⟩,hu,hr⟩ := hP p hp
  have hv := Nat.not_dvd_of_pos_of_lt hf.level hpN
  obtain ⟨z,hz,ha,hg,hj⟩ := inverse_phase hr hpℓ.ne' (hp'.out.coprime_iff_not_dvd.mpr hv)
  obtain ⟨u,hi,he,ht,hb⟩ := hu.2 d
  refine ⟨?_,u*z^(d/2),hi.mul (hz.pow _),?_,?_,?_⟩
  · intro A hA i h
    have hρ := hu.1 A hA i h
    exact ⟨hρ,balance_inertia hA hpℓ.ne' h hρ _⟩
  · rw [untwisted_eq hf hp'.out hv,map_mul,map_pow,he,ha]
  · intro g h
    rw [map_mul,hg g h,ht g h]
  intro j
  rw [map_mul,map_pow,norm_mul,norm_pow,hj,one_pow,mul_one,slope_eq]
  exact hb j
theorem prime_mild (h : SmoothInput) (hf : OGP.Form N k χ a) (hn : ¬ HolShift.HasCM a)
    (hd : 0 < d) : Sums.Mild (shift (slope k d) (untwisted N k a d)) (slope k d) := by
  obtain ⟨c,hc⟩ := Eich.exists_conj
  obtain ⟨l,hl,hp,⟨T⟩⟩ := Harmonic.table hf hc 2
  obtain ⟨P,_,he⟩ := packets (ℓ:=⟨l,hp.out⟩) hl hf hn hc T
  exact (he _ hd).mild h
end GLPrime.Published
end
end
-- NearOne.Transfer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Published
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.Fiber
open CurveBSD.BSDSpec
open Trace Abelian NumberField
variable {p q n m k N : ℕ} {s : ℂ} {v : FinitePrime ℚ}
  {w : Prolong v} {F : Trace.Frame ℚ} {g : GQ}
open GLPrime.Line GLPrime.Line.Point Trace.Log.Mellin
variable {α B : ℝ} {b : ℕ → ℂ}
def extended (α : ℝ) (b : ℕ → ℂ) (s : ℂ) :=
  first (shift α b) (s+α)
theorem extended_analytic (h : Sums.Mild (shift α b) α) :
    AnalyticOnNhd ℂ (extended α b) {s : ℂ | 1/2 < s.re} := by
  intro z hz
  change 1/2 < z.re at hz
  have hu := analytic h (z+α)
    (by change α+1/2 < (z+(α:ℂ)).re;rw [Complex.add_re,Complex.ofReal_re];linarith)
  have hu' : AnalyticAt ℂ (fun z : ℂ => z + α) z := analyticAt_id.add analyticAt_const
  change AnalyticAt ℂ (first (shift α b) ∘ (fun z : ℂ => z+α)) z
  exact hu.comp (f:=fun z : ℂ => z+α) hu'
lemma shifted_term (h : b 0 = 0) (n : ℕ) (α : ℝ) (s : ℂ) :
    LSeries.term b s n = shift α b n * (n:ℂ)^(-(s+α)) := by
  by_cases hn : n = 0
  · rw [hn,LSeries.term_zero,shift,h,mul_zero,zero_mul]
  have he : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn,shift,mul_comm _ (b n),mul_assoc,← Complex.cpow_add _ _ he,
    show (α:ℂ) + -(s+α) = -s by ring,Complex.cpow_neg,div_eq_mul_inv]
theorem extended_eq (hb : ∀ n, ‖b n‖ ≤ B) (hp : ∀ n, ¬ n.Prime → b n = 0)
    (α : ℝ) (hs : 1 < s.re) : extended α b s = LSeries b s := by
  refine agree (fun n h => ?_) ?_
  · rw [shift,hp n (fun he => h.not_ge he.two_le),mul_zero]
  exact (Series.bounded_sum hb hs).hasSum.congr_fun
    (fun n => (shifted_term (hp _ Nat.not_prime_zero) n α s).symm)
theorem germ (hb : ∀ n, ‖b n‖ ≤ B) (hp : ∀ n, ¬ n.Prime → b n = 0)
    (h : Sums.Mild (shift α b) α) : Germ b := by
  refine ⟨Complex.exp ∘ extended α b,
    (extended_analytic h 1 (by change 1/2 < (1:ℂ).re;norm_num)).cexp,fun s hs => ?_⟩
  rw [Function.comp_apply,extended_eq hb hp α hs]
end GLPrime.Published
end
end
-- NearOne.Holomorphic
section
namespace GLPrime.Published
open GLPrime.Line GLPrime.Line.Point GLPrime.Eisen.Quartic
open CurveBSD.BSDSpec.Trace
open HolShift
open scoped Classical
theorem even_cover (h : SmoothInput) (E : Datum) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ Cover E n B := by
  induction n with
  | zero => exact ⟨1,one_pos,fun _ hm hn => by omega⟩
  | succ n ih =>
    have hg : Germ (signal E (n+1)) :=
      germ (signal_bound E _) (signal_zero E _)
        (prime_mild (d:=2*(n+1)) h E.form E.nonCM (by omega))
    obtain ⟨A,hA,ha⟩ := hg.extension (signal_bound _ _) (signal_zero _ _)
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨A+B,by positivity,fun m hm hl => ?_⟩
    rcases eq_or_lt_of_le hl with rfl|he
    · exact enlarge ha (by linarith)
    exact enlarge (hb _ hm (by omega)) (by linarith)
theorem even_all (h : SmoothInput) (E : Datum) : All E := by
  intro n
  obtain ⟨B,hB,hb⟩ := even_cover h E (4*n)
  obtain ⟨C,hC,hc⟩ := all_pole
  have ht := GLPrime.Line.Point.basic hC hB n
  exact ⟨_,ht.1.trans ht.2,hb.bounded hC hB hc⟩
theorem trace_primes (h : SmoothInput) : PrimeHyp := by
  intro N k χ a hf
  by_cases hn : HasCM a
  · rw [meanAbs,ite_eq_left hn]
    exact GLPrime.Registry.lifts.series.primes.primes _ _ _ _ hf hn
  rw [meanAbs,ite_eq_right hn]
  exact (even_all h (data GLPrime.Tate.all_good hf hn)).harmonic
end GLPrime.Published
namespace GLPrime.Goals
open CurveBSD.BSDSpec.Trace
theorem trace_holomorphic (h : SmoothInput) : (
by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    let α := if cm a then 2/Real.pi else 8/(3*Real.pi)
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      coef k a n * g ((n : ℤ)+h).toNat‖ ≤ K*(X/q)*Real.log X ^ (α-2+ε)
) := HolShift.reduction Tate.all_local (Published.trace_primes h)
end GLPrime.Goals
end
