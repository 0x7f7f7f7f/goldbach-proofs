import Conjectures.Goldbach.MomoseSplitCartanIntegrality.InverseMoments
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalDivisors
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskClearing
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.UniformOperator
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.MovingDivisors

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.Transfer in the Goldbach archive (Apache-2.0).

section DiskCombo

/-! Linear combinations on degree-one fibres and on small disks. -/

open Curve ColemanLog CuspOperators PrincipalPart Filter
open scoped Classical TensorProduct Topology LaurentSeries
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {o : Place ℚ K} {Q : Place ℚ K} {z : Disk ℓ} {S : Fibres o ℓ}

theorem site_of_degree_one (hd : Q.deg = 1) (hz : z ∈ S.atPoint Q) : S.atPoint Q = {z} := by
  refine Eq.symm (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz) ?_)
  rw [Finset.card_singleton,←hd]
  exact S.size Q

theorem full_of_rational (hd : Q.deg = 1) (hz : z ∈ S.atPoint Q) (m : ℕ) :
    S.Full (CuspMove.point Q m) := by
  intro P hP
  by_cases he : P = Q
  · rw [he,site_of_degree_one hd hz,hd,Finset.card_singleton]
  exact (Finsupp.mem_support_iff.mp hP (Finsupp.single_eq_of_ne he)).elim

theorem pure_point (hd : Q.deg = 1) (hz : z ∈ S.atPoint Q) (m : ℕ) :
    S.localize 1 (CuspMove.point Q m) = (m : ℤ) • unitPoint z := by
  rw [CuspMove.point,S.localize_single,Fibres.fibreCycle,S.restrict_one,
    site_of_degree_one hd hz,Finset.sum_singleton]
  rfl

theorem centered_point_disk (hd : Q.deg = 1) (hz : z ∈ S.atPoint Q) (m : ℕ) :
    S.localize 1 (centered o (CuspMove.point Q m)) = (m : ℤ) • basePoint z := by
  rw [localize_centered,pure_point hd hz,CuspMove.point_degree hd,basePoint,smul_sub]
  simp only [unitPoint,Finsupp.smul_single,smul_eq_mul,mul_one]

variable (p) (s : Finset Word) (b : Word → ℤ)

theorem combo_act (d : ColemanLog.Divisor ℓ) :
    combo p s b d = ∑ w ∈ s, b w • act p w d := by
  simp only [combo,act_disk]

theorem combo_smul (m : ℤ) (d : ColemanLog.Divisor ℓ) :
    combo p s b (m • d) = m • combo p s b d := by
  rw [combo_act,combo_act,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_comm]

theorem combo_sub (d e : ColemanLog.Divisor ℓ) :
    combo p s b (d - e) = combo p s b d - combo p s b e := by
  simp only [combo_act,map_sub,smul_sub,Finset.sum_sub_distrib]

variable {p}

theorem combo_origin_zero {F : Set ℚ⸨X⸩} {c : ℕ} (hF : HasPoles F c)
    (m : ℤ) (v : ℂ_[ℓ] ⊗[ℚ] (orthogonal F ℚ)) :
    diskPairing hF ℓ (combo p s b (Finsupp.single (origin ℓ) m)) v = 0 := by
  rw [combo_act,map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [map_zsmul,LinearMap.smul_apply,act_origin_single,diskPairing,integral_single]
  simp [origin]

theorem combo_center_zero {F : Set ℚ⸨X⸩} {c : ℕ} (hF : HasPoles F c)
    (d : ColemanLog.Divisor ℓ) (m : ℤ) (h : ∀ v, diskPairing hF ℓ (combo p s b d) v = 0) :
    ∀ v, diskPairing hF ℓ (combo p s b (d - Finsupp.single (origin ℓ) m)) v = 0 := by
  intro v
  rw [combo_sub,map_sub,LinearMap.sub_apply,h,combo_origin_zero,sub_zero]

theorem combo_shrinks (p : ℕ) [hp : Fact p.Prime] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ d : ColemanLog.Divisor p, DiskHecke.small ρ d →
      DiskHecke.small η (combo p s b d) := by
  have h : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ w ∈ s, ρ < η ^ DiskHecke.exponent w := by
    rw [eventually_all_finset]
    exact fun w _ => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pow_pos hη _))
  filter_upwards [h] with ρ hρ d hd
  rw [combo_act]
  apply DiskHecke.small.sum
  intro w hw
  rw [act_word]
  exact (DiskHecke.small.word hp.out w hη (hd.mono (hρ w hw).le)).smul _

end CuspZeros

end
end DiskCombo

section DiskTransfer

/-!
The same operator works on all complete fibres in the level disk. A
rational multiple of the desired point is moved into an arbitrarily
small such fibre, and equality of divisor classes transfers vanishing
to the original disk.
-/

open Curve ColemanLog CuspOperators CuspField.ClassicalJ CuspMove Filter
open scoped Classical Topology
noncomputable section
namespace CuspZeros

variable {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]

def Vanishes (p : ℕ) [Fact p.Prime] (d : ColemanLog.Divisor ℓ) : Prop :=
  ∀ v, diskPairing ((model p).hasPoles (relation p)) ℓ d v = 0

def KillsFibres (p : ℕ) [Fact p.Prime] (s : Finset Word) (b : Word → ℤ) : Prop :=
  ∀ E : Curve.Divisor ℚ (K p), 0 ≤ E → (localFibres p p).Full E →
    Vanishes p (combo p s b ((localFibres p p).localize 1 E))

variable {s : Finset Word} {b : Word → ℤ}

theorem centered_vanish (hk : KillsFibres p s b) {E : Curve.Divisor ℚ (K p)}
    (he : 0 ≤ E) (hf : (localFibres p p).Full E) :
    Vanishes p (combo p s b ((localFibres p p).localize 1 (centered (model p).o E))) := by
  rw [localize_centered]
  exact combo_center_zero s b ((model p).hasPoles (relation p)) _ _ (hk E he hf)

theorem vanish_cancel {m : ℕ} (hm : 0 < m) {d : ColemanLog.Divisor ℓ}
    (h : Vanishes p ((m : ℤ) • d)) : Vanishes p d := by
  intro v
  have hv := h v
  rw [map_zsmul,LinearMap.smul_apply,zsmul_eq_mul,Int.cast_natCast] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem small_link (s : Finset Word) (b : Word → ℤ) {x : Place ℚ (K p)} (hx : x.deg = 1)
    {z : Disk ℓ} (hsite : z ∈ (localFibres p ℓ).atPoint x)
    (hz : z.val ≠ 0) (hsafe : Safe p z) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (R : Curve.Divisor ℚ (K p)), 0 < m ∧ 0 ≤ R ∧ (localFibres p p).Full R ∧
      DiskHecke.small η (combo p s b ((localFibres p p).localize 1 (centered (model p).o R))) ∧
      Linked (localFibres p p) (localFibres p ℓ)
        (combo p s b ((localFibres p p).localize 1 (centered (model p).o R)))
        ((m : ℤ) • combo p s b (basePoint z)) := by
  let S := localFibres p p
  let T := localFibres p ℓ
  have hxo : x ≠ (model p).o := by
    intro he
    rw [he,Fibres.atOrigin,Finset.mem_singleton] at hsite
    exact hz (congrArg Subtype.val hsite)
  obtain ⟨n,hm⟩ := move (model p) (relation p) x hx
  have hpos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,hsmall,m,R,hm₀,hr,hrd,hrc,H⟩ :=
    (hpos.and ((combo_shrinks s b p hη).and hm)).exists
  have hf : S.Full R := full_of_count hr hrc
  refine ⟨m,R,hm₀,hr,hf,?_,?_⟩
  · rw [localize_centered]
    exact hsmall _ (small_center (small_of_count hr hrc) hρ _)
  · have hpr : isPrincipal (centered (model p).o (point x m) - centered (model p).o R) := by
      rw [centered_point hx,centered,hrd]
      exact H
    have hs : SafeSupport p (T.localize 1 (point x m)) := by
      rw [pure_point hx hsite]
      exact (SafeSupport.single hsafe 1).smul _
    have hl := link_combo hr (point_nonneg x m) hf (full_of_rational hx hsite m)
      (Finsupp.single_eq_of_ne hxo.symm) hs hpr s b
    rwa [centered_point_disk hx hsite,combo_smul] at hl

theorem transfer (hk : KillsFibres p s b) {x : Place ℚ (K p)} (hx : x.deg = 1)
    {z : Disk ℓ} (hsite : z ∈ (localFibres p ℓ).atPoint x)
    (hz : z.val ≠ 0) (hsafe : Safe p z) :
    Vanishes p (combo p s b (basePoint z)) := by
  obtain ⟨η,hη,_,hinv⟩ := inverse (model p) (relation p) (expansion_x p)
  obtain ⟨m,R,hm,hr,hf,hs,hl⟩ := small_link s b hx hsite hz hsafe hη
  apply vanish_cancel hm
  refine link_vanish hl ?_
  intro A hd ha he
  apply hinv A hd ha
  · rwa [he]
  rw [he]
  exact centered_vanish hk hr hf

end CuspZeros

end
end DiskTransfer
