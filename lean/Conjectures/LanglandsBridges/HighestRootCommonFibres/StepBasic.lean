import Conjectures.LanglandsBridges.HighestRootCommonFibres.Model
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Bruhat

noncomputable section
open scoped Classical
namespace HRC.Step
open EIC (L I Rt Op x ip weyl ht e sign)
open ERL (F O Intg inc tau Level Exact)

variable {k : Type} [Field k] {a b : L} {z u v : F k} {g f : Op (F k)}
    {l : List I}

/-- A torus parameter congruent to one modulo the uniformizer. -/
def Near (z : F k) : Prop := Level 1 (z - 1)

theorem Near.exact (hz : Near z) : Exact 0 z := by
  have h : Level (0 + 1) (z - 1) := hz
  simpa [add_comm] using ERL.exact_one.add_high h

theorem Near.inv (hz : Near z) : Near z⁻¹ := by
  have hi : Intg z⁻¹ := hz.exact.inv.intg_iff.mpr (by omega)
  have he : z⁻¹ - 1 = -(z - 1) * z⁻¹ := by
    rw [neg_mul, sub_mul, mul_inv_cancel₀ hz.exact.ne, one_mul, neg_sub]
  rw [Near, he]
  exact (show Level 1 (z - 1) from hz).neg.mul_intg hi

theorem Near.pow (hz : Near z) (n : ℕ) : Near (z ^ n) := by
  induction n with
  | zero => rw [Near, pow_zero, sub_self]; exact ERL.level_zero _
  | succ n ih =>
    rw [Near, pow_succ, show z ^ n * z - 1 = (z ^ n - 1) * z + (z - 1) by ring]
    exact ((show Level 1 (z ^ n - 1) from ih).mul_intg (hz.exact.intg_iff.mpr le_rfl)).add hz

theorem Near.zpow (hz : Near z) (n : ℤ) : Near (z ^ n) := by
  cases n with
  | ofNat n => simpa using hz.pow n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact (hz.pow (n+1)).inv

theorem near_one_sub (hz : Level 1 z) : Near (1 - z) := by
  rw [Near, sub_right_comm, sub_self, zero_sub]
  exact hz.neg

theorem Near.difference (hz : Near z) (hu : Intg u) : Level 1 (u*z - u) := by
  rw [← mul_sub_one]
  exact hu.mul_level hz

def lift (k : Type) [Field k] : k →+* F k := (inc k).comp PowerSeries.C

theorem lift_intg (u : k) : Intg (lift k u) := ERL.intg_inc _

theorem lift_exact {u : k} (hu : u ≠ 0) : Exact 0 (lift k u) := by
  apply ERL.exact_inc
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  simpa using hu

theorem lift_split (hz : Intg z) : ∃ (u : F k) (c : k), Level 1 u ∧ z = u + lift k c := by
  obtain ⟨f,rfl⟩ := hz
  let c := PowerSeries.constantCoeff f
  have hd : PowerSeries.X ∣ f - PowerSeries.C c := by
    rw [PowerSeries.X_dvd_iff]
    simp [c]
  obtain ⟨g, hg⟩ := hd
  refine ⟨inc k (PowerSeries.X * g), c, ?_, ?_⟩
  · rw [map_mul]
    exact (ERL.exact_tau k).level.mul_intg (ERL.intg_inc _)
  · rw [← hg, map_sub, show lift k c = inc k (PowerSeries.C c) by rfl, sub_add_cancel]

def cx (a : L) (z : k) : Op (F k) := x a (lift k z)

/-- Generators of the first congruence subgroup used in the reduction. -/
def principal (k : Type) [Field k] : Submonoid (Op (F k)) :=
  Submonoid.closure {g | (∃ a, Rt a ∧ ∃ z : F k, Level 1 z ∧ g = x a z) ∨
    (∃ a, Rt a ∧ ∃ z : F k, Near z ∧ g = tor a z)}

theorem principal_x (ha : Rt a) (hz : Level 1 z) : x a z ∈ principal k :=
  Submonoid.subset_closure (Or.inl ⟨a, ha, z, hz, rfl⟩)

theorem principal_tor (ha : Rt a) (hz : Near z) : tor a z ∈ principal k :=
  Submonoid.subset_closure (Or.inr ⟨a, ha, z, hz, rfl⟩)

def upper (k : Type) [Field k] (l : List I) : Submonoid (Op (F k)) :=
  Submonoid.closure {g | ∃ a, Rt a ∧ ht (weyl l a) < 0 ∧ ∃ z : F k, Intg z ∧ g = x a z}

theorem upper_x (ha : Rt a) (hh : ht (weyl l a) < 0) (hz : Intg z) :
    x a z ∈ upper k l :=
  Submonoid.subset_closure ⟨a, ha, hh, z, hz, rfl⟩

theorem upper_le : upper k l ≤ up k l := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨a, ha, hh, z, _, rfl⟩
  exact Submonoid.subset_closure ⟨a, ha, hh, z, rfl⟩

theorem k_x (ha : Rt a) (hz : Intg z) : x a z ∈ Kgrp k :=
  Submonoid.subset_closure ⟨a, ha, z, hz, rfl⟩

theorem intg_sign (a b : L) : Intg (sign (F k) a b) := by
  unfold sign
  split
  · exact ERL.intg_one
  · exact ERL.intg_one.neg

end HRC.Step
