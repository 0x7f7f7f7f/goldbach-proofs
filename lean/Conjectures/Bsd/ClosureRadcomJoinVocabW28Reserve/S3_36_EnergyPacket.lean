import Conjectures.Bsd.ClosureLowerWaveFV1.M01C09EnergySkyWeaver
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC07

namespace Z

variable {G : QGroup}

@[simp] lemma t_inv (z : Z G) : z⁻¹.t = -z.t := rfl
@[simp] lemma g_inv (z : Z G) : z⁻¹.g = z.g⁻¹ := rfl
@[simp] lemma tau_g (t : ℝ) : (tau t : Z G).g = 1 := rfl

lemma dist_eq (z w : Z G) : dist z w = max (dist z.t w.t) (dist z.g w.g) := rfl

lemma measurable_mk {ι : Type*} [MeasurableSpace ι] {t : ι → ℝ} {g : ι → G}
    (ht : Measurable t) (hg : Measurable g) : Measurable (fun x ↦ mk (t x) (g x)) :=
  equivProd.symm.continuous.measurable.comp (ht.prodMk hg)

@[simp] lemma s_one : (1 : Z G).s = 1 := by simp [s]

@[simp] lemma s_mul (z w : Z G) : (z*w).s = z.s * w.s := by
  simp [s, add_div, Real.exp_add, mul_smul]
  exact smul_comm ..

@[simp] lemma s_inv (z : Z G) : z⁻¹.s = z.s⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s_mul, inv_mul_cancel, s_one])

lemma norm_s (z : Z G) : ‖z.s‖ = Real.exp (z.t / 2) := by
  simp [s, norm_smul, Real.norm_eq_abs]

lemma norm_s_eq_sqrt (z : Z G) : ‖z.s‖ = Real.sqrt z.R :=
  (norm_s z).trans (Real.exp_half _)

@[simp] lemma norm_s_sq (z : Z G) : ‖z.s‖ ^ 2 = z.R := by
  rw [norm_s_eq_sqrt, Real.sq_sqrt z.R_pos.le]

lemma normSq_s (z : Z G) : Quaternion.normSq z.s = z.R := by
  rw [Quaternion.normSq_eq_norm_mul_self, ← sq, norm_s_sq]

end Z

lemma QGroup.inv_coe_eq_star {G : QGroup} (x : G) : (x : ℍ)⁻¹ = star (x : ℍ) := by
  simp [Quaternion.inv_def]

end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC04

namespace Box

variable {G : QGroup} (B : Box) {U : Set G}

@[simp] lemma sector_univ : B.sector (univ : Set G) = B.profile := by
  refine Profile.ext fun z => ?_; rw [sector_apply _ MeasurableSet.univ, profile_apply, preimage_univ, inter_univ]

lemma lsc_sector (hU : IsOpen U) : (B.sector U).Lsc := by
  intro z b hb
  by_cases hb' : b < 0
  · exact .of_forall fun y => hb'.trans_le ((B.sector U).nonneg y)
  rw [sector_apply _ hU.measurableSet] at hb
  classical
  simp only [indicator] at hb
  split at hb
  · rename_i hz
    filter_upwards [(B.isOpen_strip.inter (hU.preimage Z.continuous_g)).mem_nhds hz] with y hy
    rwa [sector_apply _ hU.measurableSet, indicator_of_mem hy]
  · contradiction

lemma lsc_profile : (B.profile (G := G)).Lsc := by
  rw [← sector_univ]
  exact B.lsc_sector isOpen_univ

end Box

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC08

namespace Intensity

variable {G : QGroup} (i : Intensity G) (B : Box)

lemma integral_profile {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x in B.profile.hypo, f x.1.t ∂i.μ = B.h * ∫ t in Ioo B.lo B.hi, f t := by
  rw [B.hypo_profile]
  calc
    _ = ∫ y in Ioo B.lo B.hi ×ˢ Ico 0 B.h, f y.1
        ∂(i.μ.map (fun x => (x.1.t, x.2))) :=
      (setIntegral_map (measurableSet_Ioo.prod measurableSet_Ico)
        (hf.comp measurable_fst).aestronglyMeasurable
        i.marginal_preserving.measurable.aemeasurable).symm
    _ = _ := by
      rw [i.marginal]
      simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr Ico_subset_Ici_self, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal B.h_nonneg, mul_comm] using
        setIntegral_prod_mul (μ := volume) (ν := volume.restrict (Ici (0 : ℝ)))
          f (fun _ => 1) (Ioo B.lo B.hi) (Ico 0 B.h)

lemma m_profile : i.m B.profile = B.mass := by
  simpa only [m, Box.mass, Band.ell, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le)] using
    i.integral_profile B (f := fun _ => 1) measurable_const

lemma M_profile : i.M B.profile = B.vol := by
  unfold M Z.R
  rw [integral_profile i B Real.measurable_exp,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le B.lo_lt_hi.le, integral_exp]
  rfl

@[simp] lemma M_haar (P : Profile G) : (haar G).M P = P.comass :=
  integral_haar_hypo P Z.continuous_R

end Intensity

end Conjectures.Bsd.SeedC08

namespace Conjectures.Bsd.SeedC04

@[simp] lemma Box.mass_profile {G : QGroup} (B : Box) : (B.profile (G := G)).mass = B.mass := by
  rw [← Intensity.m_haar, Intensity.m_profile]

@[simp] lemma Box.comass_profile {G : QGroup} (B : Box) :
    (B.profile (G := G)).comass = B.vol := by
  rw [← Intensity.M_haar, Intensity.M_profile]

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.LowerWaveFV1
namespace Wave
variable {G : QGroup} (w : Wave)
theorem ext {u v : Wave} (hq : u.q = v.q) (hb : u.b = v.b) (hl : u.left = v.left)
    (hr : u.right = v.right) : u = v := by
  cases u; cases v; cases hq; cases hb; cases hl; cases hr; rfl
lemma left_lt_right : w.left < w.right := by linarith [w.len]
lemma b_nonneg : 0 ≤ w.b := (by positivity : 0 ≤ 8 * ‖w.q‖).trans w.amp
lemma one_lt_L : 1 < w.L := by unfold L; linarith [w.len]
lemma L_pos : 0 < w.L := lt_trans zero_lt_one w.one_lt_L
lemma δ_nonneg : 0 ≤ w.δ := div_nonneg w.b_nonneg (Real.sqrt_nonneg _)
@[simp] lemma q_star : (star w).q = star w.q := rfl
@[simp] lemma b_star : (star w).b = w.b := rfl
@[simp] lemma left_star : (star w).left = -w.right := rfl
@[simp] lemma right_star : (star w).right = -w.left := rfl
@[simp] lemma L_star : (star w).L = w.L := by simp [L]; ring
@[simp] lemma δ_star : (star w).δ = w.δ := by simp [δ]
@[simp] lemma mass_star : (star w).mass = w.comass := rfl
@[simp] lemma comass_star : (star w).comass = w.mass := by simp [comass]
lemma mass_nonneg : 0 ≤ w.mass := by
  have h := Real.exp_lt_exp.mpr
    (show -w.right/2 < -w.left/2 by linarith [w.left_lt_right])
  have := sub_pos.mpr h
  have := w.b_nonneg
  have := w.L_pos
  unfold mass
  positivity
lemma comass_nonneg : 0 ≤ w.comass := (star w).mass_nonneg
@[simp] lemma q_oppo : (w.oppo).q = -w.q := rfl
@[simp] lemma b_oppo : (w.oppo).b = w.b := rfl
@[simp] lemma left_oppo : (w.oppo).left = w.left := rfl
@[simp] lemma right_oppo : (w.oppo).right = w.right := rfl
@[simp] lemma L_oppo : (w.oppo).L = w.L := rfl
@[simp] lemma δ_oppo : (w.oppo).δ = w.δ := rfl
@[simp] lemma mass_oppo : (w.oppo).mass = w.mass := rfl
@[simp] lemma comass_oppo : (w.oppo).comass = w.comass := rfl
lemma star_oppo : star w.oppo = (star w).oppo := by apply Wave.ext <;> simp
section
variable (c : ℝ)
@[simp] lemma q_scale : (w.scale c).q = (max 0 c) • w.q := rfl
@[simp] lemma b_scale : (w.scale c).b = (max 0 c) * w.b := rfl
@[simp] lemma left_scale : (w.scale c).left = w.left := rfl
@[simp] lemma right_scale : (w.scale c).right = w.right := rfl
@[simp] lemma L_scale : (w.scale c).L = w.L := rfl
@[simp] lemma δ_scale : (w.scale c).δ = (max 0 c) * w.δ := by simp [δ, mul_div_assoc]
@[simp] lemma mass_scale : (w.scale c).mass = (max 0 c) * w.mass := by
  simp only [mass, left_scale, right_scale, b_scale, L_scale]; ring
lemma star_scale : star (w.scale c) = (star w).scale c := by apply Wave.ext <;> simp
@[simp] lemma comass_scale : (w.scale c).comass = max 0 c * w.comass := by
  rw [comass, star_scale, mass_scale, mass_star]
end
section
variable (y : Z G)
@[simp] lemma q_rt : (w.rt y).q = w.q * y.s := rfl
@[simp] lemma b_rt : (w.rt y).b = Real.exp (y.t/2) * w.b := rfl
@[simp] lemma left_rt : (w.rt y).left = w.left + y.t := rfl
@[simp] lemma right_rt : (w.rt y).right = w.right + y.t := rfl
@[simp] lemma L_rt : (w.rt y).L = w.L := by simp [L]
@[simp] lemma δ_rt : (w.rt y).δ = Real.exp (y.t/2) * w.δ := by simp [δ, mul_div_assoc]
lemma comass_eq :
    w.comass = 2 * (Real.exp (w.right/2) - Real.exp (w.left/2)) * w.b / w.L := by
  simp [comass, mass]
@[simp] lemma mass_rt : (w.rt y).mass = w.mass := by
  rw [mass, left_rt, right_rt, b_rt, L_rt, mass]
  congr 1
  rw [← mul_assoc, mul_assoc (2 : ℝ), sub_mul, ← Real.exp_add, ← Real.exp_add]
  ring_nf
@[simp] lemma comass_rt : (w.rt y).comass = y.R * w.comass := by
  rw [comass_eq, comass_eq, Z.R, left_rt, right_rt, b_rt, L_rt, add_div, add_div,
    Real.exp_add, Real.exp_add, show Real.exp y.t = Real.exp (y.t/2) * Real.exp (y.t/2) by
      rw [← Real.exp_add, add_halves]]
  ring
end
end Wave
def Wave.packet (w : Wave) : Packet := ({w} : Multiset Wave)
namespace Packet
variable {G : QGroup} {M : Type*} [AddCommMonoid M]
lemma induction {motive : Packet → Prop} (p : Packet)
    (zero : motive 0)
    (wave : ∀ w : Wave, motive w.packet)
    (add : ∀ p t : Packet, motive p → motive t → motive (p + t)) : motive p :=
  Multiset.induction_on (p := motive) p zero fun w s ih => by
    rw [← Multiset.singleton_add]
    exact add w.packet s (wave w) ih
section
variable (f : Wave → M)
@[simp] lemma fold_zero : fold f 0 = 0 := by
  change (Multiset.map f 0).sum = 0
  rw [Multiset.map_zero, Multiset.sum_zero]
@[simp] lemma fold_packet (w : Wave) : fold f w.packet = f w := by
  rw [fold, Wave.packet, Multiset.map_singleton, Multiset.sum_singleton]
@[simp] lemma fold_add (p t : Packet) : fold f (p+t) = fold f p + fold f t := by
  exact (congrArg Multiset.sum (Multiset.map_add f p t)).trans (Multiset.sum_add ..)
end
@[simp] lemma star_packet (w : Wave) : star w.packet = (star w).packet := fold_packet _ _
@[simp] lemma q_zero : q 0 = 0 := fold_zero _
@[simp] lemma q_packet (w : Wave) : w.packet.q = w.q := fold_packet _ _
@[simp] lemma q_add (p t : Packet) : (p+t).q = p.q + t.q :=
  fold_add _ _ _
@[simp] lemma b_zero : b 0 = 0 := fold_zero _
@[simp] lemma b_packet (w : Wave) : w.packet.b = w.b := fold_packet _ _
@[simp] lemma b_add (p t : Packet) : (p+t).b = p.b + t.b :=
  fold_add _ _ _
@[simp] lemma δ_zero : δ 0 = 0 := fold_zero _
@[simp] lemma δ_packet (w : Wave) : w.packet.δ = w.δ := fold_packet _ _
@[simp] lemma δ_add (p t : Packet) : (p+t).δ = p.δ + t.δ :=
  fold_add _ _ _
@[simp] lemma mass_zero : mass 0 = 0 := fold_zero _
@[simp] lemma mass_packet (w : Wave) : w.packet.mass = w.mass := fold_packet _ _
@[simp] lemma mass_add (p t : Packet) : (p+t).mass = p.mass + t.mass :=
  fold_add _ _ _
@[simp] lemma comass_zero : comass 0 = 0 := fold_zero _
@[simp] lemma comass_packet (w : Wave) : w.packet.comass = w.comass := fold_packet _ _
@[simp] lemma comass_add (p t : Packet) : (p+t).comass = p.comass + t.comass :=
  fold_add _ _ _
@[simp] lemma q_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q :=
  map_sum (show Packet →+ ℍ from ⟨⟨q, q_zero⟩, q_add⟩) f s
@[simp] lemma q_star (p : Packet) : (star p).q = star p.q := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma b_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b :=
  map_sum (show Packet →+ ℝ from ⟨⟨b, b_zero⟩, b_add⟩) f s
lemma b_nonneg (p : Packet) : 0 ≤ p.b := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simpa using w.b_nonneg
  | add _ _ ih jh => rw [b_add]; exact add_nonneg ih jh
@[simp] lemma b_star (p : Packet) : (star p).b = p.b := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma δ_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    (∑ i ∈ s, f i).δ = ∑ i ∈ s, (f i).δ :=
  map_sum (show Packet →+ ℝ from ⟨⟨δ, δ_zero⟩, δ_add⟩) f s
lemma δ_nonneg (p : Packet) : 0 ≤ p.δ := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simpa using w.δ_nonneg
  | add _ _ ih jh => rw [δ_add]; exact add_nonneg ih jh
@[simp] lemma δ_star (p : Packet) : (star p).δ = p.δ := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma mass_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum (show Packet →+ ℝ from ⟨⟨mass, mass_zero⟩, mass_add⟩) f s
lemma mass_nonneg (p : Packet) : 0 ≤ p.mass := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simpa using w.mass_nonneg
  | add _ _ ih jh => rw [mass_add]; exact add_nonneg ih jh
@[simp] lemma mass_star (p : Packet) : (star p).mass = p.comass := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma comass_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    (∑ i ∈ s, f i).comass = ∑ i ∈ s, (f i).comass :=
  map_sum (show Packet →+ ℝ from ⟨⟨comass, comass_zero⟩, comass_add⟩) f s
lemma comass_nonneg (p : Packet) : 0 ≤ p.comass := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simpa using w.comass_nonneg
  | add _ _ ih jh => rw [comass_add]; exact add_nonneg ih jh
@[simp] lemma comass_star (p : Packet) : (star p).comass = p.mass := by
  induction p using Packet.induction <;> simp [*]
lemma amp (p : Packet) : 8 * ‖p.q‖ ≤ p.b := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simpa using w.amp
  | add p t ih jh =>
    rw [q_add, b_add]
    linarith [norm_add_le p.q t.q]
def oppo : Packet → Packet := fold (fun w => (w.oppo).packet)
@[simp] lemma oppo_zero : oppo 0 = 0 := fold_zero _
@[simp] lemma oppo_packet (w : Wave) : w.packet.oppo = (w.oppo).packet := fold_packet _ _
@[simp] lemma oppo_add (p t : Packet) : (p+t).oppo = p.oppo + t.oppo :=
  fold_add _ _ _
def scale (c : ℝ) : Packet → Packet := fold (fun w => (w.scale c).packet)
@[simp] lemma scale_zero (c : ℝ) : scale c 0 = 0 := fold_zero _
@[simp] lemma scale_packet (c : ℝ) (w : Wave) : w.packet.scale c = (w.scale c).packet := fold_packet _ _
@[simp] lemma scale_add (c : ℝ) (p t : Packet) : (p+t).scale c = p.scale c + t.scale c :=
  fold_add _ _ _
def rt (y : Z G) : Packet → Packet := fold (fun w => (w.rt y).packet)
@[simp] lemma rt_zero (y : Z G) : rt y 0 = 0 := fold_zero _
@[simp] lemma rt_packet (y : Z G) (w : Wave) : w.packet.rt y = (w.rt y).packet := fold_packet _ _
@[simp] lemma rt_add (y : Z G) (p t : Packet) : (p+t).rt y = p.rt y + t.rt y :=
  fold_add _ _ _
section
variable (p : Packet)
@[simp] lemma q_oppo : (p.oppo).q = -p.q := by
  induction p using Packet.induction <;> simp [*, add_comm]
@[simp] lemma b_oppo : (p.oppo).b = p.b := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma δ_oppo : (p.oppo).δ = p.δ := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma mass_oppo : (p.oppo).mass = p.mass := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma comass_oppo : (p.oppo).comass = p.comass := by
  induction p using Packet.induction <;> simp [*]
end
section
variable (p : Packet) (c : ℝ)
@[simp] lemma q_scale : (p.scale c).q = (max 0 c) • p.q := by
  induction p using Packet.induction <;> simp [*, smul_add]
@[simp] lemma b_scale : (p.scale c).b = (max 0 c) * p.b := by
  induction p using Packet.induction <;> simp [*, mul_add]
@[simp] lemma δ_scale : (p.scale c).δ = (max 0 c) * p.δ := by
  induction p using Packet.induction <;> simp [*, mul_add]
@[simp] lemma mass_scale : (p.scale c).mass = (max 0 c) * p.mass := by
  induction p using Packet.induction <;> simp [*, mul_add]
@[simp] lemma comass_scale : (p.scale c).comass = (max 0 c) * p.comass := by
  induction p using Packet.induction <;> simp [*, mul_add]
end
section
variable (p : Packet) (y : Z G)
@[simp] lemma q_rt : (p.rt y).q = p.q * y.s := by
  induction p using Packet.induction <;> simp [*, add_mul]
@[simp] lemma b_rt : (p.rt y).b = Real.exp (y.t/2) * p.b := by
  induction p using Packet.induction <;> simp [*, mul_add]
@[simp] lemma δ_rt : (p.rt y).δ = Real.exp (y.t/2) * p.δ := by
  induction p using Packet.induction <;> simp [*, mul_add]
@[simp] lemma mass_rt : (p.rt y).mass = p.mass := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma comass_rt : (p.rt y).comass = y.R * p.comass := by
  induction p using Packet.induction <;> simp [*, mul_add]
end
lemma star_oppo (p : Packet) : star p.oppo = (star p).oppo := by
  induction p using Packet.induction <;> simp [Wave.star_oppo, *]
lemma star_scale (p : Packet) (c : ℝ) : star (p.scale c) = (star p).scale c := by
  induction p using Packet.induction <;> simp [Wave.star_scale, *]
end Packet
end Conjectures.Bsd.LowerWaveFV1


