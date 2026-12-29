import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PlaceFibres
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisionTheorem
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalOrders
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalCounts in the Goldbach archive (Apache-2.0).

section DiskCycle

/-! Encoding complete zero multisets by disk divisors. -/

open ColemanLog DiskDivision
open scoped Classical
noncomputable section
namespace CuspZeros

variable {ℓ : ℕ} [Fact ℓ.Prime] {ρ : ℝ} {F : PowerSeries ℂ_[ℓ]}
    {Z : Multiset ℂ_[ℓ]}

def pointOf (x : ℂ_[ℓ]) : Disk ℓ :=
  if h : ‖x‖ < 1 then ⟨x,h⟩ else origin ℓ

theorem pointOf_val {x : ℂ_[ℓ]} (hx : ‖x‖ < 1) :
    (pointOf x).val = x := by rw [pointOf,dif_pos hx]

def cycle (Z : Multiset ℂ_[ℓ]) : ColemanLog.Divisor ℓ :=
  (Z.map fun x => Finsupp.single (pointOf x) (1:ℤ)).sum

@[simp] theorem cycle_zero : cycle (0 : Multiset ℂ_[ℓ]) = 0 := by simp [cycle]

@[simp] theorem cycle_cons (x : ℂ_[ℓ]) (Z : Multiset ℂ_[ℓ]) :
    cycle (x ::ₘ Z) = Finsupp.single (pointOf x) 1 + cycle Z := by
  simp [cycle]

theorem cycle_degree (Z : Multiset ℂ_[ℓ]) : (cycle Z).degree = Z.card := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons x t ih => simp [ih,add_comm]

theorem cycle_apply (hZ : ∀ x ∈ Z, ‖x‖ < 1) (z : Disk ℓ) :
    cycle Z z = (Z.count z.val : ℤ) := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx := hZ x (Multiset.mem_cons_self _ _)
    have he : pointOf x = z ↔ z.val = x := by
      rw [Subtype.ext_iff,pointOf_val hx,eq_comm]
    rw [cycle_cons,Finsupp.add_apply,Finsupp.single_apply,ih
      (fun y hy => hZ y (Multiset.mem_cons_of_mem hy)),Multiset.count_cons]
    rw [if_congr he rfl rfl]
    by_cases h : z.val = x <;> simp [h,add_comm]

theorem cycle_apply_of_zeros (hρ : ρ < 1) (hZ : ZerosOn ρ F Z) (z : Disk ℓ) :
    cycle Z z = (Z.count z.val : ℤ) :=
  cycle_apply (fun x hx => (hZ.inside x hx).trans hρ) z

theorem cycle_support (hρ : ρ < 1) (hZ : ZerosOn ρ F Z) {z : Disk ℓ} (h : z ∈ (cycle Z).support) :
    z.val ∈ Z := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp h
  rw [cycle_apply_of_zeros hρ hZ,Multiset.count_eq_zero_of_notMem hn,Nat.cast_zero]

end CuspZeros

end
end DiskCycle

section DiskCount

/-!
Divisor orders of rational functions on the disk. In both directions
the multiplicity is retained, even if two Hecke branches coincide.
-/

open Curve ColemanLog DiskDivision DiskPoint CuspField CuspEval CuspMove PrincipalPart
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y)
    {n : ℕ} {f : D.o.affineRing} {ρ : ℝ} {Z : Multiset ℂ_[ℓ]}

theorem located_of_zero {z : Disk ℓ} (hz : z.val ≠ 0) (hf : f ≠ 0)
    (he : D.evalAffine r hz z.property f = 0) :
    ∃ Q, located D r Q z := by
  obtain ⟨P,ι,_,ha,_⟩ := evalR_closed D r hz z.property hf he
  refine ⟨P.pt,(located_closed D r P).mpr ⟨hz,fun a => ?_⟩⟩
  rw [←ha,(map_eq_zero_iff ι ι.injective),P.evalA_zero_iff r]

theorem order_regular {z : Disk ℓ} {Q : Place ℚ K} (hQ : located D r Q z)
    (hz : z.val ≠ 0) (hρ : ρ < 1) (hzρ : ‖z.val‖ ≤ ρ)
    (hp : PoleLE (D.e f.val) n) {i : ℕ}
    (ho : HasOrder ρ (clearRat ℓ n (D.e f.val)) z.val i) :
    (i : ℤ) = Q.ord f.val := by
  obtain ⟨hne,_,hk⟩ := located_regular D r hQ hz
  exact ((DiskOrder.hasOrder_clear_iff D r hne (D.evalAffine r hz z.property) hk
    (clearRat ℓ) (fun h => coe_clearRat ℓ h) (D.restricted_clearAffine r ℓ)
    (fun a {_} h => D.diskValue_evalAffine r hz z.property a h) hz hzρ hρ f hp).mp ho).2

theorem order_at_site {z : Disk ℓ} {Q : Place ℚ K} (hQ : located D r Q z)
    (hρ : ρ < 1) (hzρ : ‖z.val‖ ≤ ρ) (hf : f ≠ 0) (hp : PoleLE (D.e f.val) n)
    {i : ℕ} (ho : HasOrder ρ (clearRat ℓ n (D.e f.val)) z.val i) :
    (i : ℤ) = (div ℚ f.val + point D.o n) Q := by
  haveI := D.functionField r
  rw [Finsupp.add_apply,Curve.div_apply,point]
  by_cases hz : z.val = 0
  · have he : z = origin ℓ := Subtype.ext hz
    subst z
    rw [(located_zero D r _).mp hQ,Finsupp.single_eq_same,←D.at_o.order_map]
    exact at_origin ((map_ne_zero_iff _ D.e.injective).mpr
      (fun h => hf (Subtype.ext h))) hp ho
  rw [Finsupp.single_eq_of_ne (located_regular D r hQ hz).1,add_zero]
  exact order_regular D r hQ hz hρ hzρ hp ho

theorem localize_equals_cycle (hρ₀ : 0 < ρ) (hρ : ρ < 1)
    (hf : f ≠ 0) (hp : PoleLE (D.e f.val) n)
    (hZ : ZerosOn ρ (clearRat ℓ n (D.e f.val)) Z) :
    (fibres D r ℓ).localize ρ (div ℚ f.val + point D.o n) = cycle Z := by
  let S := fibres D r ℓ
  apply cycle_ext
  intro z
  by_cases h : ∃ Q, z ∈ S.restrict ρ Q
  · obtain ⟨Q,hQ⟩ := h
    obtain ⟨hQ',hρ'⟩ := Finset.mem_filter.mp hQ
    rw [S.localize_apply _ hQ,cycle_apply_of_zeros hρ hZ]
    exact (order_at_site D r ((mem_fibres D r).mp hQ') hρ hρ'.le hf hp
      (hZ.order z.val hρ'.le)).symm
  rw [S.localize_vanish _ (not_exists.mp h)]
  symm
  by_contra hn
  have hm := cycle_support hρ hZ (Finsupp.mem_support_iff.mpr hn)
  have hzρ := hZ.inside _ hm
  apply h
  suffices hv : ∃ Q, located D r Q z by
    obtain ⟨Q,hQ⟩ := hv
    exact ⟨Q,Finset.mem_filter.mpr ⟨(mem_fibres D r).mpr hQ,hzρ⟩⟩
  by_cases hz : z.val = 0
  · exact ⟨D.o,(located_origin D r z).mpr (Subtype.ext hz)⟩
  have he := (hZ.mem_iff _ hzρ.le).mp hm
  rw [D.diskValue_evalAffine r hz z.property f hp] at he
  exact located_of_zero D r hz hf ((mul_eq_zero.mp he).resolve_left (pow_ne_zero n hz))

theorem count_equals_card (hρ₀ : 0 < ρ) (hρ : ρ < 1) (hf : f ≠ 0)
    (hp : PoleLE (D.e f.val) n) (hZ : ZerosOn ρ (clearRat ℓ n (D.e f.val)) Z) :
    (fibres D r ℓ).count ρ (div ℚ f.val + point D.o n) = Z.card := by
  rw [←Fibres.degree_localize,localize_equals_cycle D r hρ₀ hρ hf hp hZ,cycle_degree]

end CuspZeros

end
end DiskCount

section DiskMoment

/-! Additively extended functions of disk parameters. -/

open ColemanLog DiskDivision
open scoped Classical
noncomputable section
namespace CuspZeros

variable {ℓ : ℕ} [Fact ℓ.Prime]

def moment (g : ℂ_[ℓ] → ℂ_[ℓ]) : Divisor ℓ →ₗ[ℤ] ℂ_[ℓ] :=
  Finsupp.linearCombination ℤ (fun z : Disk ℓ => g z.val)

theorem moment_single (g : ℂ_[ℓ] → ℂ_[ℓ]) (z : Disk ℓ) (n : ℤ) :
    moment g (Finsupp.single z n) = n • g z.val := by
  rw [moment,Finsupp.linearCombination_single]

theorem moment_cycle (g : ℂ_[ℓ] → ℂ_[ℓ]) {Z : Multiset ℂ_[ℓ]}
    (hz : ∀ z ∈ Z, ‖z‖ < 1) : moment g (cycle Z) = (Z.map g).sum := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [cycle_cons,map_add,moment_single,one_smul,pointOf_val (hz x (Multiset.mem_cons_self _ _)),
      ih (fun y hy => hz y (Multiset.mem_cons_of_mem hy)),Multiset.map_cons,Multiset.sum_cons]

theorem moment_primitive {W : Type*} [AddCommGroup W] [Module ℂ_[ℓ] W]
    (A : W →ₗ[ℂ_[ℓ]] (ℕ → ℂ_[ℓ])) (hA : ∀ v, ∃ B : ℝ, ∀ i, ‖A v i‖ ≤ B)
    (d : Divisor ℓ) (v : W) : integral A hA d v = moment (primitive (A v)) d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy,map_add]
  | single z n => rw [integral_single,moment_single]

theorem sum_over_fibre {ι : Type*} [Fintype ι] {s : Finset (Disk ℓ)}
    (e : ι ≃ s) (g : ℂ_[ℓ] → ℂ_[ℓ]) :
    moment g (∑ z ∈ s, Finsupp.single z 1) = ∑ i : ι, g (e i).val.val := by
  simp only [map_sum,moment_single,one_smul]
  exact (Finset.sum_coe_sort s (fun z => g z.val)).symm.trans
    (Equiv.sum_comp e (fun z : s => g z.val.val)).symm

variable {K : Type} [Field K] [Algebra ℚ K] {o : Curve.Place ℚ K} (S : Fibres o ℓ)

theorem moment_localize {g : ℂ_[ℓ] → ℂ_[ℓ]} {E : Curve.Divisor ℚ K} {ρ : ℝ}
    (h : ∀ P ∈ E.support, moment g (S.fibreCycle ρ P) = 0) :
    moment g (S.localize ρ E) = 0 := by
  rw [Fibres.localize,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro P hP
  rw [map_smul,h P hP,smul_zero]

end CuspZeros

end
end DiskMoment
