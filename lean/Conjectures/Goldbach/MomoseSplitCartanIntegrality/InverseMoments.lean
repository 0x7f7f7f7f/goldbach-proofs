import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskDescent
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisorOrders
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ExactInversion
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ZeroMoments
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LogPairing
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.UniformOperator

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.InverseMoments in the Goldbach archive (Apache-2.0).

section DiskDescent

/-!
Descent of an effective section with a complete prescribed zero cycle.
The order at the cusp is controlled separately by the Laurent pole bound.
-/

open Curve CuspField CuspMove DiskPoint InverseSplit
open scoped Classical LaurentSeries TensorProduct PowerSeries
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)
    {E : Curve.Divisor ℚ K} {b : ℂ_[p] ⊗[ℚ] D.o.affineRing} {R : ℂ_[p]⟦X⟧}

set_option maxHeartbeats 320000 in
theorem order_contract (hE : 0 ≤ E) (hf : (fibres D r p).Full E)
    (hs : DiskHecke.small (1 / 4) ((fibres D r p).localize 1 E))
    (hR : DiskLog.Bound (1 / 2) ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2))
    (hb : expanded D b =
      DiskHecke.numerator ((fibres D r p).localize 1 E) * (R : ℂ_[p]⸨X⸩))
    (g : ℂ_[p] →ₗ[ℚ] ℚ) (hn : contract g b ≠ 0) (P : Closed D)
    (hP : P.pt ∈ E.support) : E P.pt ≤ P.pt.ord (contract g b).val := by
  let S := fibres D r p
  have he := hf P.pt hP
  have h : (E P.pt).toNat ≤ (P.pt.ord (contract g b).val).toNat := by
    have hk : ((E P.pt).toNat : ℤ) ≤ P.pt.ord (contract g b).val := by
      refine (DiskDescend.ord_contract (ℓ := p) D r P (by norm_num : (1:ℝ)/4 < 1)
        (x := b) (n := (E P.pt).toNat) ?_ g).resolve_left hn
      intro ι
      obtain ⟨z,hz⟩ := (fibre_bijective D r P he).2 (P.geometric r ℂ_[p] ι)
      have hzP := (mem_fibres D r).mpr z.property
      have hz₀ := (located_closed D r P).mp z.property
      have hl : S.localize 1 E z.val = E P.pt := S.localize_at E hzP
      have hr := hs z.val (Finsupp.mem_support_iff.mpr
        (hl.trans_ne (Finsupp.mem_support_iff.mp hP)))
      refine ⟨z.val.val,hz₀.choose,hr,fun a => ?_,(E P.pt).toNat,le_rfl,?_⟩
      · exact congrArg (fun v : P.Geometric ℂ_[p] => v.val a) hz
      · change DiskOrder.LaurentOrder _ _ (expanded D b) _
        rw [hb,←hl]
        exact DiskHecke.numerator_mul_order_quarter _ hR hz₀.choose hr
    rw [Int.toNat_of_nonneg (hE _)] at hk
    exact Int.toNat_le_toNat hk
  have hu := P.pt.valuation_le_one_iff.mp
    ((contract g b).property P.pt (P.off_cusps r).1)
  omega

set_option maxHeartbeats 320000 in
theorem contract_origin (hE : 0 ≤ E) (hf : (fibres D r p).Full E)
    (hb : expanded D b =
      DiskHecke.numerator ((fibres D r p).localize 1 E) * (R : ℂ_[p]⸨X⸩))
    (g : ℂ_[p] →ₗ[ℚ] ℚ) (hn : contract g b ≠ 0) :
    E D.o - E.deg ≤ D.o.ord (contract g b).val := by
  haveI := D.functionField r
  let d := (fibres D r p).localize 1 E
  have hd : 0 ≤ d := Fibres.localize_pos _ hE _
  have hk : d.degree - d (DiskHecke.origin p) = E.deg - E D.o := by
    rw [show d.degree = E.deg from hf.degree]
    exact congrArg (E.deg - ·) ((fibres D r p).localize_at_origin E)
  have h₀ : 0 ≤ E.deg - E D.o := by
    rw [←hk,DiskHecke.degree_sub_origin hd]
    exact Int.natCast_nonneg _
  have hp : PrincipalPart.PoleLE (expanded D b) (E.deg - E D.o).toNat := by
    rw [hb,←hk]
    exact InverseExact.pole_regular (DiskHecke.numerator_pole hd) R
  have hmem := mem_extend.mp ((D.chart r).mem_base.mpr hp) g
  have hne : (contract g b).val ≠ 0 := fun h => hn (Subtype.ext h)
  have hpos := (Curve.Divisor.mem_sections_iff_div_add_nonneg hne).mp
    (show (contract g b).val ∈ D.V (E.deg - E D.o).toNat from hmem) D.o
  rw [Finsupp.add_apply,Curve.div_apply,Finsupp.single_eq_same,Int.toNat_of_nonneg h₀] at hpos
  change 0 ≤ D.o.ord (contract g b).val + (E.deg - E D.o) at hpos
  omega

set_option maxHeartbeats 320000 in
theorem descend (hE : 0 ≤ E) (hf : (fibres D r p).Full E)
    (hs : DiskHecke.small (1 / 4) ((fibres D r p).localize 1 E))
    (hR : DiskLog.Bound (1 / 2) ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2))
    (hu : IsUnit R)
    (hb : expanded D b =
      DiskHecke.numerator ((fibres D r p).localize 1 E) * (R : ℂ_[p]⸨X⸩)) :
    isPrincipal (centered D.o E) := by
  haveI := D.functionField r
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hb
    exact mul_ne_zero (DiskHecke.numerator_ne_zero _)
      (hu.map (HahnSeries.ofPowerSeries ℤ ℂ_[p])).ne_zero hb.symm
  obtain ⟨g,hg⟩ := not_forall.mp (mt contract_zero hn)
  let a := contract g b
  refine ⟨a.val,fun h => hg (Subtype.ext h),Eq.symm (Curve.Divisor.eq_of_le_of_deg_le ?_ ?_)⟩
  · intro Q
    rw [centered,Finsupp.sub_apply,Curve.div_apply]
    by_cases ho : Q = D.o
    · rw [ho,Finsupp.single_eq_same]
      exact contract_origin D r hE hf hb g hg
    rw [Finsupp.single_eq_of_ne ho,sub_zero]
    by_cases hq : Q ∈ E.support
    · obtain ⟨z,hz⟩ := hf.exists_site hq
      have hx := ((mem_fibres D r).mp hz).resolve_left (fun h => ho h.1)
      exact order_contract D r hE hf hs hR hb g hg ⟨Q,hx.2.1⟩ hq
    rw [Finsupp.notMem_support_iff.mp hq]
    exact Q.valuation_le_one_iff.mp (a.property Q ho)
  · rw [degree_centered D.deg_o,deg_div]

end CuspZeros

end
end DiskDescent

section DiskHeckeLogs

/-! Transfer the characteristic-zero integral pairing to the two tested
logarithms used by the contraction. The two sides may have regular unit factors. -/

noncomputable section

open ColemanLog
open scoped Classical LaurentSeries PowerSeries

namespace DiskHecke

variable {ℓ : ℕ} [Fact ℓ.Prime] {ρ δ B : ℝ} {d : Divisor ℓ}
variable {ι : Type*} {T : ι → ℂ_[ℓ]⸨X⸩}

def pairing (a : ℕ → ℂ_[ℓ]) (d : Divisor ℓ) : ℂ_[ℓ] :=
  ∑ x ∈ d.support, d x • primitive a x.val

private theorem split_smul (m : ℤ) (z : ℂ_[ℓ]) :
    m.toNat • z - (-m).toNat • z = m • z := by
  have h : (m.toNat : ℤ) - ((-m).toNat : ℤ) = m := by omega
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, h]

theorem pairing_split (a : ℕ → ℂ_[ℓ]) (d : Divisor ℓ) :
    (∑ x ∈ d.support, (d x).toNat • primitive a x.val) -
      (∑ x ∈ d.support, (-d x).toNat • primitive a x.val) = pairing a d := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => split_smul (d x) (primitive a x.val)

theorem logs_of_pairing (hd : small ρ d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {a : ℕ → ℂ_[ℓ]} (ha : ∀ i, ‖a i‖ ≤ B) (hz : pairing a d = 0) :
    ∃ u : ℂ_[ℓ], DiskLog.HasLog ρ (differential a) (numerator d) u ∧
      DiskLog.HasLog ρ (differential a) (denominator d) u := by
  have he := sub_eq_zero.mp ((pairing_split a d).trans hz)
  have hp := product_log hd ha hρ hρ₁ (fun x => (d x).toNat)
  have hm := product_log hd ha hρ hρ₁ (fun x => (-d x).toNat)
  rw [he] at hp
  exact ⟨_, hp, hm⟩

theorem sameLogs_of_pairing (hd : small ρ d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (ht : ∀ i, ∃ (a : ℕ → ℂ_[ℓ]) (B : ℝ),
      T i = differential a ∧ (∀ k, ‖a k‖ ≤ B) ∧ pairing a d = 0) :
    InverseContract.SameLogs ρ T (numerator d) (denominator d) := by
  intro i
  obtain ⟨a, _, he, ha, hz⟩ := ht i
  rw [he]
  exact logs_of_pairing hd hρ hρ₁ ha hz

/-- The two regular factors may be different, with arbitrary bounds on the tests. -/
theorem logs_with_units (hd : small ρ d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {a : ℕ → ℂ_[ℓ]} (ha : ∀ i, ‖a i‖ ≤ B) (hz : pairing a d = 0)
    {U V : ℂ_[ℓ]⟦X⟧}
    (hU : ∀ n, ‖PowerSeries.coeff n (U - 1)‖ * ρ ^ n ≤ δ)
    (hV : ∀ n, ‖PowerSeries.coeff n (V - 1)‖ * ρ ^ n ≤ δ) (hδ : δ < 1) :
    ∃ u : ℂ_[ℓ],
      DiskLog.HasLog ρ (differential a) ((U : ℂ_[ℓ]⸨X⸩) * numerator d) u ∧
      DiskLog.HasLog ρ (differential a) ((V : ℂ_[ℓ]⸨X⸩) * denominator d) u := by
  obtain ⟨u, hp, hm⟩ := logs_of_pairing hd hρ hρ₁ ha hz
  have hD := differential_bound ha hρ hρ₁
  have hu := DiskLog.HasLog.regular (a := shift a) rfl hρ hU hδ
  have hv := DiskLog.HasLog.regular (a := shift a) rfl hρ hV hδ
  exact ⟨0 + u, hu.mul hp hD, hv.mul hm hD⟩

section Integral

variable {W : Type*} [AddCommGroup W] [Module ℂ_[ℓ] W]
variable (A : W →ₗ[ℂ_[ℓ]] (ℕ → ℂ_[ℓ])) (hA : ∀ v, ∃ B : ℝ, ∀ i, ‖A v i‖ ≤ B)

theorem integral_eq_pairing (d : Divisor ℓ) (v : W) :
    integral A hA d v = pairing (A v) d := by
  have he : (∑ x ∈ d.support, Finsupp.single x (d x)) = d := Finsupp.sum_single d
  calc
    _ = integral A hA (∑ x ∈ d.support, Finsupp.single x (d x)) v := by rw [he]
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun x _ => integral_single A hA x (d x) v

theorem sameLogs_of_integral (hd : small ρ d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (v : ι → W) (hz : ∀ i, integral A hA d (v i) = 0) :
    InverseContract.SameLogs ρ (fun i => differential (A (v i))) (numerator d) (denominator d) := by
  intro i
  obtain ⟨_, ha⟩ := hA (v i)
  exact logs_of_pairing hd hρ hρ₁ ha ((integral_eq_pairing A hA d (v i)).symm.trans (hz i))

/-- All three inputs for the iteration, with the same support threshold. -/
theorem contraction_data (hd : small (δ * ρ) d) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (v : ι → W) (hz : ∀ i, integral A hA d (v i) = 0) :
    InverseContract.SameLogs ρ (fun i => differential (A (v i))) (numerator d) (denominator d) ∧
      DiskLog.Bound ρ (numerator d - 1) δ ∧ DiskLog.Bound ρ (denominator d - 1) δ :=
  ⟨sameLogs_of_integral A hA (hd.mono (mul_le_of_le_one_left hρ.le hδ₁)) hρ hρ₁ v hz,
    hd.bounds hρ hδ hδ₁⟩

end Integral

theorem sameLogs_mul_regular {P Q : ℂ_[ℓ]⸨X⸩} (h : InverseContract.SameLogs ρ T P Q)
    (ht : ∀ i, DiskLog.Bound ρ (T i) 1)
    (hr : ∀ i, ∀ U : ℂ_[ℓ]⟦X⟧, DiskLog.test (T i) (U : ℂ_[ℓ]⸨X⸩) = 0)
    {U V : ℂ_[ℓ]⟦X⟧} (hU : DiskLog.Bound ρ ((U : ℂ_[ℓ]⸨X⸩) - 1) δ)
    (hV : DiskLog.Bound ρ ((V : ℂ_[ℓ]⸨X⸩) - 1) δ) (hδ : δ < 1) :
    InverseContract.SameLogs ρ T (P * (U : ℂ_[ℓ]⸨X⸩)) (Q * (V : ℂ_[ℓ]⸨X⸩)) := by
  intro i
  have reg (G : ℂ_[ℓ]⟦X⟧) (hg : DiskLog.Bound ρ ((G : ℂ_[ℓ]⸨X⸩) - 1) δ) :
      DiskLog.HasLog ρ (T i) (G : ℂ_[ℓ]⸨X⸩) 0 := by
    refine ⟨DiskLog.scaled_bounded hg hδ, ?_⟩
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
    change 0 = DiskLog.test (T i) (DiskLog.scaled ℂ_[ℓ] (ℓ ^ n) (G : ℂ_[ℓ]⸨X⸩))
    have he : (G : ℂ_[ℓ]⸨X⸩) ^ (ℓ ^ n) - 1 =
        ((G ^ (ℓ ^ n) - 1 : ℂ_[ℓ]⟦X⟧) : ℂ_[ℓ]⸨X⸩) := by
      simpa only [PowerSeries.coe_sub, PowerSeries.coe_one] using
        congrArg (fun f : ℂ_[ℓ]⸨X⸩ => f - 1) (PowerSeries.coe_pow G (ℓ ^ n)).symm
    rw [DiskLog.scaled_laurent, he, map_smul, hr, smul_zero]
  obtain ⟨u, hp, hq⟩ := h i
  exact ⟨u + 0, hp.mul (reg U hU) (ht i), hq.mul (reg V hV) (ht i)⟩

end DiskHecke

end
end DiskHeckeLogs

section DiskDetect

/-! Detection at a single nonzero rational parameter in an odd disk.
The word applied to the weight can be commuted through the operator
before evaluating the primitive. -/

open PrincipalPart CuspOperators ColemanLog
open scoped Classical LaurentSeries TensorProduct
noncomputable section
namespace CuspZeros

variable {p ℓ c : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime] {F : Set ℚ⸨X⸩}
    (h : Stable p F) (hF : HasPoles F c) {T : ℚ_[ℓ]}

def diskOf (hT : ‖T‖ < 1) : Disk ℓ :=
  ⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] T,by rwa [norm_algebraMap']⟩

def unitPoint (x : Disk ℓ) : Divisor ℓ := Finsupp.single x 1

def basePoint (x : Disk ℓ) : Divisor ℓ := unitPoint x - unitPoint (origin ℓ)

theorem base_pair (x : Disk ℓ) (v : ℂ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :
    diskPairing hF ℓ (basePoint x) v =
      primitive (CuspOperators.sequence F ℂ_[ℓ] v) x.val := by
  rw [basePoint,map_sub,LinearMap.sub_apply,diskPairing,unitPoint,unitPoint,
    integral_single,integral_single,one_smul,one_smul]
  exact sub_eq_self.mpr (primitive_zero _)

theorem sequence_one (k : Type*) [Field k] [CharZero k] (η : orthogonal F ℚ) (i : ℕ) :
    CuspOperators.sequence F k (1 ⊗ₜ[ℚ] η) i = (η.val i : k) := by
  change (1 : k) * (η.val i : k) = _
  exact one_mul _

theorem pairing_pad (hℓ : 2 < ℓ) (hT : ‖T‖ < 1) (η : orthogonal F ℚ) :
    diskPairing hF ℓ (basePoint (diskOf hT)) (1 ⊗ₜ[ℚ] η) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (OddPrimitive.primitive
        (CuspOperators.sequence F ℚ_[ℓ] (1 ⊗ₜ[ℚ] η)) T) := by
  rw [base_pair]
  have he : CuspOperators.sequence F ℂ_[ℓ] (1 ⊗ₜ[ℚ] η) = fun i =>
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (CuspOperators.sequence F ℚ_[ℓ] (1 ⊗ₜ[ℚ] η) i) := by
    funext i
    rw [sequence_one,sequence_one,map_ratCast]
  rw [he]
  obtain ⟨B,hb⟩ := hF.bounded (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] η)).property
  exact primitive_embed (OddPrimitive.summable_term hℓ hb hT)

theorem zero_of_pairing (hℓ : 2 < ℓ) (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (η : orthogonal F ℚ)
    (hz : ∀ w : Word, diskPairing hF ℓ (basePoint (diskOf hT)) (1 ⊗ₜ[ℚ] h.word ℚ w η) = 0) :
    η = 0 := by
  have hn : (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] η = 0 := by
    apply h.eq_zero_of_word_primitive_tensor hp.out hℓ hF _ hT₀ hT
    intro w
    rw [LinearMap.baseChange_tmul]
    apply (map_eq_zero_iff (algebraMap ℚ_[ℓ] ℂ_[ℓ]) (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective).mp
    rw [←pairing_pad hF hℓ hT]
    exact hz w
  apply Subtype.ext
  funext i
  have h₀ := sequence_one ℚ_[ℓ] η i
  rw [hn,map_zero,Pi.zero_apply] at h₀
  exact Rat.cast_eq_zero.mp h₀.symm

theorem commute_combo (s : Finset Word) (b : Word → ℤ) (w : Word) (η : orthogonal F ℚ) :
    (∑ u ∈ s, b u • h.word ℚ u) (h.word ℚ w η) =
      h.word ℚ w ((∑ u ∈ s, b u • h.word ℚ u) η) := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_zsmul]
  exact Finset.sum_congr rfl fun u _ =>
    congrArg (fun x : orthogonal F ℚ => b u • x)
      (DFunLike.congr_fun (h.word_comm ℚ u w).eq η)

theorem detect_combo (hℓ : 2 < ℓ) (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (s : Finset Word) (b : Word → ℤ)
    (hz : ∀ v, diskPairing hF ℓ (combo p s b (basePoint (diskOf hT))) v = 0) :
    (∑ w ∈ s, b w • h.word ℚ w) = 0 := by
  apply LinearMap.ext
  intro η
  apply zero_of_pairing h hF hℓ hT₀ hT
  intro w
  have he := hz (1 ⊗ₜ[ℚ] h.word ℚ w η)
  rwa [combo_pair h hF,LinearMap.baseChange_tmul,commute_combo] at he

end CuspZeros

end
end DiskDetect

section DiskInverse

/-! A single radius works for all rational degree-zero divisors.
Neither the residue degrees nor the multiplicities enter the contraction. -/

open Curve CuspField CuspOperators PrincipalPart InverseContract
open scoped Classical LaurentSeries TensorProduct
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

theorem denominator_one {d : ColemanLog.Divisor p} (hd : 0 ≤ d) :
    DiskHecke.denominator d = 1 := by
  apply Finset.prod_eq_one
  intro z _
  change DiskLog.factor z.val ^ (-d z).toNat = 1
  rw [Int.toNat_eq_zero.mpr (neg_nonpos.mpr (hd z)),pow_zero]

theorem test_eq (η : orthogonal D.tests ℚ) :
    DiskHecke.differential (CuspOperators.sequence D.tests ℂ_[p] (1 ⊗ₜ[ℚ] η)) =
      differential (InverseSplit.shift p η.val) := by
  rw [DiskHecke.differential_eq,InverseSplit.shift_eq]
  have he : CuspOperators.sequence D.tests ℂ_[p] (1 ⊗ₜ[ℚ] η) =
      fun i => (η.val i : ℂ_[p]) := funext (sequence_one ℂ_[p] η)
  rw [he]

theorem inverse_effective :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ E : Curve.Divisor ℚ K,
      0 ≤ E → (p ^ 2 : ℕ) ≤ E.deg → (fibres D r p).Full E →
      DiskHecke.small ρ ((fibres D r p).localize 1 E) →
      (∀ v, diskPairing (D.hasPoles r) p ((fibres D r p).localize 1 E) v = 0) →
      isPrincipal (centered D.o E) := by
  obtain ⟨C,_,N,η,_,sys⟩ := InverseExact.sys D r
  let δ := min (1/2 : ℝ) (radius C)
  have hδ : 0 < δ := lt_min (by norm_num) (radius_pos _)
  have hδ₁ : δ ≤ 1/2 := min_le_left _ _
  have hq : δ * (1 / 2) ≤ 1 / 4 := by linarith
  refine ⟨δ * (1/2),by positivity,by linarith,?_⟩
  intro E hE hd hf hs hz
  let d := (fibres D r p).localize 1 E
  have hd₀ : 0 ≤ d := Fibres.localize_pos _ hE _
  obtain ⟨hlog,hb,_⟩ := DiskHecke.contraction_data
    (CuspOperators.sequence D.tests ℂ_[p]) (sequence_bounded (D.hasPoles r))
    hs (by norm_num) (by norm_num) hδ.le (hδ₁.trans (by norm_num))
    (fun i : Fin N => (1 : ℂ_[p]) ⊗ₜ[ℚ] η i) (fun i => hz _)
  rw [denominator_one (Fibres.localize_pos (fibres D r p) hE 1)] at hlog
  simp only [test_eq D] at hlog
  have he : d.degree = E.deg := hf.degree
  have hp : PoleLE (DiskHecke.numerator d) E.deg.toNat := by
    intro j hj
    have hu : 0 ≤ d (DiskHecke.origin p) := hd₀ _
    exact DiskHecke.numerator_pole hd₀ j (by omega)
  obtain ⟨R,b,hR,hu,_,heq⟩ := InverseExact.fixed_regular D r sys
    (by omega : p^2 ≤ E.deg.toNat) hp hlog hb (min_le_right _ _)
  exact descend D r hE hf (hs.mono hq) hR hu heq

theorem inverse (hJ : D.e D.x = PhiPrime.JOver ℚ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ E : Curve.Divisor ℚ K,
      E.deg = 0 → (fibres D r p).Full E →
      DiskHecke.small η ((fibres D r p).localize 1 E) →
      (∀ v, diskPairing (D.hasPoles r) p ((fibres D r p).localize 1 E) v = 0) →
      isPrincipal E := by
  haveI := D.functionField r
  obtain ⟨ρ,hρ,hρ',h⟩ := inverse_effective D r
  obtain ⟨η,hη,hη'⟩ := exists_between hρ
  refine ⟨η,hη,hη'.trans hρ',?_⟩
  intro E hd hf hs hz
  obtain ⟨A,B,hAB,ha,hb,hpb,ha',he,hfa,hfb,hsa⟩ :=
    auxiliary_pair D r hJ hd hf hη hη' hρ' hs
  have hpa := h A ha ha' hfa hsa (fun v => by
    have hv := hz v
    rwa [hAB,map_sub,map_sub,LinearMap.sub_apply,effective_zero D r hb hpb hfb,
      sub_zero] at hv)
  rw [center_pair D hAB he]
  exact hpa.sub hpb

end CuspZeros

end
end DiskInverse
