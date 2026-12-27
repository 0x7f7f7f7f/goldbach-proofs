import Mathlib
import Conjectures.Erdos.P89.LimitPoint
import Conjectures.Erdos.P89.MatchEntropy

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- CompactGap -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Coeff (K : Type) := K × Label K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def affineValue (p : Coeff K) (z : Label K) :=
  p.1 + p.2.1 * z.1 + p.2.2.1 * z.2.1 + p.2.2.2 * z.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Thin (P : Measure (Label K)) : Prop :=
  ∀ p : Coeff K, p ≠ 0 → P {z | affineValue p z = 0} < (7:ℝ≥0∞)/8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def AdmissibleStat (P : Measure (Label K)) (p : Coeff K) :=
  (7:ℝ≥0∞)/8 ≤ P {z | ‖affineValue p z‖ ≤ 1}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem affine_smul (c : ℝ) (p : Coeff K) (z : Label K) :
    affineValue (c • p) z = c • affineValue p z := by
  simp only [affineValue,Prod.smul_fst,Prod.smul_snd,smul_add,smul_mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Thin.bounded [IsProbabilityMeasure P] (h : Thin P) :
    ∃ C : ℝ, ∀ p, AdmissibleStat P p → ‖p‖ ≤ C := by
  by_contra! he
  choose p hp hg using fun i : ℕ => he i
  let r := fun i => ‖p i‖⁻¹
  let d := fun i => r i • p i
  have hn (i) : 0 < ‖p i‖ := lt_of_le_of_lt (Nat.cast_nonneg i) (hg i)
  have hr (i) : 0 < r i := inv_pos.mpr (hn i)
  have hd (i) : d i ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (hr i).le]
    exact inv_mul_cancel₀ (hn i).ne'
  obtain ⟨a,ha,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hd
  have hx : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun i => (hg i).le) tendsto_natCast_atTop_atTop)
  have hh := ht.prodMk_nhds (hx.comp hφ.tendsto_atTop)
  let f := fun z : Label K × Coeff K × ℝ => ‖affineValue z.2.1 z.1‖ - z.2.2
  have hf : Continuous f := by unfold f affineValue; fun_prop
  have hw : Weak (atTop : Filter ℕ) (fun _ => P) P := by
    exact ⟨fun _ => inferInstance,inferInstance,tendsto_const_nhds⟩
  have hw' := hw.vary hh hf.measurable (Eventually.of_forall fun _ => hf.continuousAt)
  have hb : (7:ℝ≥0∞)/8 ≤ P {z | affineValue a z = 0} := by
    have hle := hw'.closed_bound (a:=(7:ℝ≥0∞)/8) (s:=Iic 0) isClosed_Iic
    have hm (t : Coeff K × ℝ) : Measurable (fun z => f (z,t)) :=
      hf.measurable.comp measurable_prodMk_right
    simp only [Measure.map_apply (hm _) measurableSet_Iic] at hle
    convert hle _ using 2
    · ext z; simp [f]
    filter_upwards with i
    apply (hp (φ i)).trans
    apply measure_mono
    intro z hz
    change ‖affineValue (p (φ i)) z‖ ≤ 1 at hz
    change ‖affineValue (r (φ i) • p (φ i)) z‖ - r (φ i) ≤ 0
    rw [affine_smul,norm_smul,Real.norm_of_nonneg (hr _).le,sub_nonpos]
    exact mul_le_of_le_one_right (hr _).le hz
  exact (h a (by intro h'; simp [h'] at ha)).not_ge hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_section {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → K) :
    ∃ r : ℝ, 0 < r ∧ (7:ℝ≥0∞)/8 ≤ μ {x | ‖f x‖ ≤ r} := by
  let s := fun n : ℕ => {x | ‖f x‖ ≤ (n:ℝ)+1}
  have hm : Monotone s := fun i j hij x hx =>
    (show ‖f x‖ ≤ (i:ℝ)+1 from hx).trans (add_le_add_left (Nat.cast_le.mpr hij) _)
  have he : ⋃ n, s n = univ := by
    ext x
    simp only [s,mem_iUnion,mem_ofPred_eq,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt ‖f x‖
    exact ⟨n,by linarith⟩
  have ha : (7:ℝ≥0∞)/8 < μ (⋃ n, s n) := by
    rw [he,measure_univ,ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  rw [hm.measure_iUnion,lt_iSup_iff] at ha
  obtain ⟨n,hn⟩ := ha
  exact ⟨n+1,by positivity,hn.le⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def MaximalStat (P : Measure (Label K)) (A : Coeff K → Prop) (g : Coeff K → K) (p : Coeff K) :=
  A p ∧ AdmissibleStat P p ∧ g p ≠ 0 ∧
    ∀ b, A b → AdmissibleStat P b → ‖g b‖ ≤ 2 * ‖g p‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Thin.maximal [IsProbabilityMeasure P] (h : Thin P)
    (A : Coeff K → Prop) (g : Coeff K → K) (hg : ∀ b, ‖g b‖ ≤ ‖b‖)
    (u : K → Coeff K) (f : Label K → K)
    (hu : ∀ r, A (u r)) (he : ∀ r, g (u r) = r)
    (hf : ∀ r z, affineValue (u r) z = r * f z) :
    ∃ p, MaximalStat P A g p := by
  let s := {x | ∃ p, A p ∧ AdmissibleStat P p ∧ ‖g p‖ = x}
  obtain ⟨C,hC⟩ := h.bounded
  have hb : BddAbove s := ⟨C, by
    rintro _ ⟨p,_,hp,rfl⟩
    exact (hg p).trans (hC p hp)⟩
  obtain ⟨r,hr,hm⟩ := large_section P f
  let a := (r : K)⁻¹
  have ha : ‖a‖ = r⁻¹ := by simp [a,abs_of_pos hr]
  have hs : ‖a‖ ∈ s := by
    refine ⟨u a,hu _,hm.trans (measure_mono ?_),by rw [he]⟩
    intro z hz
    change ‖affineValue (u a) z‖ ≤ 1
    rw [hf,norm_mul,ha]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using (show ‖f z‖ ≤ r from hz))
  have hx : 0 < sSup s := lt_of_lt_of_le (by rw [ha];positivity) (le_csSup hb hs)
  obtain ⟨_,⟨p,hp,hp',rfl⟩,ht⟩ := exists_lt_of_lt_csSup ⟨_,hs⟩ (half_lt_self hx)
  refine ⟨p,hp,hp',norm_pos_iff.mp (by linarith),?_⟩
  intro b h₁ h₂
  have hh : ‖g b‖ ≤ sSup s := le_csSup hb ⟨b,h₁,h₂,rfl⟩
  linarith

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

structure Gauge (P : Measure (Label K)) where
  u : Coeff K
  v : Coeff K
  w : Coeff K
  first : MaximalStat P (fun b => b.2.2 = 0) (fun b => b.2.1) u
  second : MaximalStat P (fun b => b.2.2.2 = 0) (fun b => b.2.2.1) v
  last : MaximalStat P (fun _ => True) (fun b => b.2.2.2) w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Thin.gauge [IsProbabilityMeasure P] (h : Thin P) : Nonempty (Gauge P) := by
  obtain ⟨u,hu⟩ := h.maximal (fun b => b.2.2 = 0) (fun b => b.2.1)
    (fun b => by simp [Prod.norm_def]) (fun t => (0,t,0,0)) Prod.fst
    (fun _ => rfl) (fun _ => rfl) (by simp [affineValue])
  obtain ⟨v,hv⟩ := h.maximal (fun b => b.2.2.2 = 0) (fun b => b.2.2.1)
    (fun b => by simp [Prod.norm_def]) (fun t => (0,0,t,0)) (fun z => z.2.1)
    (fun _ => rfl) (fun _ => rfl) (by simp [affineValue])
  obtain ⟨w,hw⟩ := h.maximal (fun _ => True) (fun b => b.2.2.2)
    (fun b => by simp [Prod.norm_def]) (fun t => (0,0,0,t)) (fun z => z.2.2)
    (fun _ => trivial) (fun _ => rfl) (by simp [affineValue])
  exact ⟨u,v,w,hu,hv,hw⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem AdmissibleStat.tail [IsProbabilityMeasure P] {p : Coeff K} (h : AdmissibleStat P p) :
    P.real {z | ‖affineValue p z‖ ≤ 1}ᶜ ≤ 1/8 := by
  have hm : MeasurableSet {z | ‖affineValue p z‖ ≤ 1} :=
    (isClosed_le (by unfold affineValue;fun_prop) continuous_const).measurableSet
  rw [probReal_compl_eq_one_sub hm]
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h
  norm_num [ENNReal.toReal_div] at ht
  unfold Measure.real
  linarith

namespace Gauge

variable (G : Gauge P)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def apply (z : Label K) := (affineValue G.u z,affineValue G.v z,affineValue G.w z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cont : Continuous G.apply := by unfold apply affineValue; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem u0 : G.u.2.2 = 0 := G.first.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v0 : G.v.2.2.2 = 0 := G.second.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem u_ne : G.u.2.1 ≠ 0 := G.first.2.2.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v_ne : G.v.2.2.1 ≠ 0 := G.second.2.2.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem w_ne : G.w.2.2.2 ≠ 0 := G.last.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem anchored [IsProbabilityMeasure P] : Anchored (P.map G.apply) := by
  let s := G.apply ⁻¹' closedBall 0 1
  let B := fun p : Coeff K => {z | ‖affineValue p z‖ ≤ 1}ᶜ
  have hs : sᶜ ⊆ B G.u ∪ B G.v ∪ B G.w := by
    intro z
    simp only [s,mem_compl_iff,mem_preimage,mem_closedBall,dist_zero_right,apply,Prod.norm_def,
      max_le_iff,mem_union,B,mem_ofPred_eq]
    tauto
  have hh := (measureReal_mono (μ:=P) hs).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  have hm : MeasurableSet s := G.cont.measurable measurableSet_closedBall
  rw [probReal_compl_eq_one_sub hm] at hh
  unfold Anchored
  rw [Measure.map_apply G.cont.measurable measurableSet_closedBall,
    ← ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)]
  norm_num [ENNReal.toReal_div]
  change _ ≤ P.real s
  have h₁ : P.real (B G.u) ≤ 1/8 := G.first.2.1.tail
  have h₂ : P.real (B G.v) ≤ 1/8 := G.second.2.1.tail
  have h₃ : P.real (B G.w) ≤ 1/8 := G.last.2.1.tail
  linarith

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem affine_add (a b : Coeff K) (z : Label K) :
    affineValue (a+b) z = affineValue a z + affineValue b z := by
  simp only [affineValue,Prod.fst_add,Prod.snd_add]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem affine_scale (c : K) (a : Coeff K) (z : Label K) :
    affineValue (c • a) z = c * affineValue a z := by
  simp only [affineValue,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem AdmissibleStat.by_stat {r : ℝ} (hr : 0 < r) {p : Coeff K}
    (h : (7:ℝ≥0∞)/8 ≤ P {z | ‖affineValue p z‖ < r}) :
    AdmissibleStat P (r⁻¹ • p) := by
  apply h.trans
  apply measure_mono
  intro z hz
  change ‖affineValue (r⁻¹ • p) z‖ ≤ 1
  rw [affine_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
  exact le_of_lt hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem MaximalStat.blocks {A : Coeff K → Prop} {g : Coeff K → K} {p b : Coeff K}
    (h : MaximalStat P A g p) {a : K} (ha : a ≠ 0)
    (hb : A ((‖a‖/4)⁻¹ • b))
    (he : g ((‖a‖/4)⁻¹ • b) = (‖a‖/4)⁻¹ • (a * g p)) :
    P {z | ‖affineValue b z‖ < ‖a‖/4} ≤ (7:ℝ≥0∞)/8 := by
  have hr := norm_pos_iff.mpr ha
  have hs : 0 < ‖a‖/4 := by positivity
  by_contra! hi
  have hh := h.2.2.2 _ hb (AdmissibleStat.by_stat hs hi.le)
  rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,norm_mul,inv_mul_le_iff₀ hs] at hh
  nlinarith [mul_pos hr (norm_pos_iff.mpr h.2.2.1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem linear_label (f : Label K →ₗ[K] K) (z : Label K) :
    f z = f (1,0,0) * z.1 + f (0,1,0) * z.2.1 + f (0,0,1) * z.2.2 := by
  have he : z.1 • ((1,0,0) : Label K) + z.2.1 • ((0,1,0) : Label K) +
      z.2.2 • ((0,0,1) : Label K) = z := by simp
  simpa only [map_add,map_smul,smul_eq_mul,mul_comm] using congrArg f he.symm

namespace Gauge

variable (G : Gauge P)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mix (a b d c : K) : Coeff K := a • G.u + b • G.v + d • G.w + (-c,0,0,0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_eq (f : Label K →ₗ[K] K) (c : K) (z : Label K) :
    affineValue (G.mix (f (1,0,0)) (f (0,1,0)) (f (0,0,1)) c) z = f (G.apply z)-c := by
  rw [linear_label f (G.apply z)]
  simp only [mix,affine_add,affine_scale,apply]
  simp [affineValue,sub_eq_add_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def radius (a b d : K) := if d ≠ 0 then ‖d‖/4 else if b ≠ 0 then ‖b‖/4 else ‖a‖/4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spread (a b d c : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    P {z | ‖affineValue (G.mix a b d c) z‖ < radius a b d} ≤ (7:ℝ≥0∞)/8 := by
  by_cases hd : d ≠ 0
  · rw [radius,if_pos hd]
    exact G.last.blocks hd trivial (by simp [mix,G.u0,G.v0])
  have hd' := not_not.mp hd
  subst d
  by_cases hb : b ≠ 0
  · rw [radius,if_neg hd,if_pos hb]
    apply G.second.blocks hb
    · simp [mix,G.u0,G.v0]
    simp [mix,G.u0]
  have hb' := not_not.mp hb
  subst b
  rw [radius,if_neg hd,if_neg hb]
  apply G.first.blocks (by simpa using h : a ≠ 0)
  · simp [mix,G.u0]
  simp [mix]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dispersed {m : ℕ → Measure (Label K)} (G : ∀ i, Gauge (m i)) :
    Dispersed (fun i => (m i).map (G i).apply) := by
  intro f hf c
  let a := f (1,0,0)
  let b := f (0,1,0)
  let d := f (0,0,1)
  have hn : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_contra! he
    apply hf
    apply LinearMap.ext
    intro z
    rw [linear_label f z]
    unfold a b d at he
    simp [he.1,he.2.1,he.2.2]
  refine ⟨radius a b d,?_,(7:ℝ≥0∞)/8,?_,?_⟩
  · unfold radius
    split_ifs with hd hb
    · positivity
    · positivity
    exact div_pos (norm_pos_iff.mpr (hn.resolve_right (not_or.mpr ⟨hb,hd⟩))) (by norm_num)
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
  filter_upwards with i
  have hm : MeasurableSet {z | ‖f z - c‖ < radius a b d} :=
    (isOpen_lt (f.continuous_of_finiteDimensional.sub continuous_const).norm
      continuous_const).measurableSet
  rw [Measure.map_apply (G i).cont.measurable hm]
  simpa only [a,b,d,mix_eq,preimage_ofPred_eq] using (G i).spread a b d c hn

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

namespace Gauge

variable (G : Gauge P)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lower : Row K →ₗ[K] Row K where
  toFun r := (G.v.2.2.1 * r.1, G.w.2.2.1 * r.1 + G.w.2.2.2 * r.2)
  map_add' _ _ := by ext1 <;> simp <;> ring
  map_smul' _ _ := by ext1 <;> simp <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lower_injective : Function.Injective G.lower := by
  intro x y h
  have h₁ := mul_left_cancel₀ G.v_ne (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  change G.w.2.2.1 * x.1 + G.w.2.2.2 * x.2 = G.w.2.2.1 * y.1 + G.w.2.2.2 * y.2 at h₂
  change x.1 = y.1 at h₁
  rw [h₁] at h₂
  exact Prod.ext h₁ (mul_left_cancel₀ G.w_ne (add_left_cancel h₂))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shear : Row K := (G.v.2.1,G.w.2.1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shift : Row K := (G.v.1,G.w.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem apply_first (z : Label K) : (G.apply z).1 = G.u.1 + G.u.2.1 * z.1 := by
  simp [apply,affineValue,G.u0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem apply_second (z : Label K) : (G.apply z).2 =
    G.shift + z.1 • G.shear + G.lower z.2 := by
  ext1 <;> simp [apply,affineValue,lower,shear,shift,G.v0] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lift (a : Line K) : Line K :=
  (G.apply a.1,(G.u.2.1 * a.2.1,a.2.1 • G.shear + G.lower a.2.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_cont : Continuous G.lift := by
  have := G.lower.continuous_of_finiteDimensional
  unfold lift
  have hg := G.cont
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_good {a : Line K} (ha : goodLine a) : goodLine (G.lift a) :=
  mul_ne_zero G.u_ne ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_onLine (a : Line K) (t : K) :
    onLine (G.lift a) t = G.apply (onLine a t) := by
  apply Prod.ext
  · rw [apply_first]
    simp only [onLine,lift,Prod.fst_add,Prod.smul_fst,smul_eq_mul,apply_first]
    ring
  rw [apply_second]
  simp only [onLine,lift,Prod.snd_add,Prod.smul_snd,apply_second,smul_add,map_add,map_smul,
    Prod.fst_add,Prod.smul_fst,add_smul,smul_assoc]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def act : Mat K →ₗ[K] Mat K where
  toFun z :=
    let u := G.u.2.1⁻¹ • G.lower z.1
    (u,G.lower z.2 + G.u.1 • u)
  map_add' x y := by ext1 <;> simp [smul_add]; abel
  map_smul' t x := by
    ext1 <;> simp [smul_add,smul_comm G.u.2.1⁻¹ t,smul_comm G.u.1 t]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem act_injective : Function.Injective G.act := by
  intro x y h
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change G.u.2.1⁻¹ • G.lower x.1 = G.u.2.1⁻¹ • G.lower y.1 at hu
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,hu] at hv
  exact Prod.ext (G.lower_injective (smul_right_injective _ (inv_ne_zero G.u_ne) hu))
    (G.lower_injective (add_right_cancel hv))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def equiv : Mat K ≃ₗ[K] Mat K := LinearEquiv.ofBijective G.act
  ⟨G.act_injective,LinearMap.injective_iff_surjective.mp G.act_injective⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def delta : Mat K :=
  let x := -(G.u.2.1⁻¹ • G.shear)
  (x,G.shift + G.u.1 • x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decode_first {a : Line K} (ha : goodLine a) : (decode (G.lift a)).1 =
    G.u.2.1⁻¹ • G.lower (decode a).1 - G.u.2.1⁻¹ • G.shear := by
  simp only [decode,lift,neg_smul,smul_add,map_neg,map_smul,mul_inv,mul_smul,
    inv_smul_smul₀ (show a.2.1 ≠ 0 from ha),smul_neg]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_decode {a : Line K} (ha : goodLine a) :
    decode (G.lift a) = G.equiv (decode a) + G.delta := by
  refine Prod.ext ?_ ?_
  · rw [G.decode_first ha,sub_eq_add_neg]
    rfl
  change (G.apply a.1).2 + (G.apply a.1).1 • (decode (G.lift a)).1 =
    G.lower (a.1.2 + a.1.1 • (decode a).1) +
      G.u.1 • (G.u.2.1⁻¹ • G.lower (decode a).1) + (G.shift + G.u.1 • -(G.u.2.1⁻¹ • G.shear))
  rw [G.decode_first ha,G.apply_second,G.apply_first,add_smul,
    mul_comm G.u.2.1,mul_smul,smul_sub,smul_sub,smul_inv_smul₀ G.u_ne,
    smul_inv_smul₀ G.u_ne,map_add,map_smul,smul_neg,smul_sub]
  abel

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separate.affine {m n : ℕ → Measure (Mat K)}
    [∀ i, IsProbabilityMeasure (m i)] {A B : ℕ → Mat K →ₗ[ℝ] Row K}
    (hs : Separate m A B) (T : ℕ → Mat K ≃ₗ[ℝ] Mat K) (d : ℕ → Mat K)
    (he : ∀ i, n i = (m i).map (fun z => T i z + d i)) :
    Separate n (fun i => (A i).comp (T i).symm.toLinearMap)
      (fun i => (B i).comp (T i).symm.toLinearMap) := by
  let f := fun i (z : Mat K) => T i z + d i
  let shift := fun (L : ℕ → Mat K →ₗ[ℝ] Row K) i (x : Row K) =>
    x + L i ((T i).symm (d i))
  have hm (i) : Measurable (f i) :=
    ((T i).toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
  have hL (l : Mat K →ₗ[ℝ] Row K) := l.continuous_of_finiteDimensional.measurable
  have ha (L : ℕ → Mat K →ₗ[ℝ] Row K) (i) : Measurable (shift L i) :=
    measurable_id.add measurable_const
  have hu (L : ℕ → Mat K →ₗ[ℝ] Row K) (i) (x) :
      (L i).comp (T i).symm.toLinearMap (f i x) = shift L i (L i x) := by
    simp [f,shift]
  let U := fun i => (A i).comp (T i).symm.toLinearMap
  let V := fun i => (B i).comp (T i).symm.toLinearMap
  have h₁ (i) : (n i).map ((U i).prod (V i)) =
      ((m i).map ((A i).prod (B i))).map (Prod.map (shift A i) (shift B i)) := by
    rw [he,Measure.map_map (U i |>.prod (V i)).continuous_of_finiteDimensional.measurable
      (hm i),Measure.map_map ((ha A i).prodMap (ha B i))
        ((A i).prod (B i)).continuous_of_finiteDimensional.measurable]
    congr 1
    exact funext fun x => Prod.ext (hu A i x) (hu B i x)
  have h₂ (i) : ((n i).map (U i)).prod ((n i).map (V i)) =
      (((m i).map (A i)).prod ((m i).map (B i))).map (Prod.map (shift A i) (shift B i)) := by
    rw [he,Measure.map_map (hL _) (hm i),Measure.map_map (hL _) (hm i),
      ← Measure.map_prod_map _ _ (ha A i) (ha B i),Measure.map_map (ha A i) (hL _),
      Measure.map_map (ha B i) (hL _)]
    congr 2
    · exact funext (hu A i)
    exact funext (hu B i)
  change Separate n U V
  unfold Separate
  simp only [h₁,h₂]
  exact Below.map hs (f:=fun i => Prod.map (shift A i) (shift B i))
    (fun i => (ha A i).prodMap (ha B i))

namespace Gauge

variable (G : Gauge P) (M : Measure (Line K × Row K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def redraw := M.map (Prod.map G.lift id)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem redraw_fst : (G.redraw M).fst = M.fst.map G.lift := by
  rw [redraw,Measure.fst,Measure.fst,Measure.map_map measurable_fst
    (G.lift_cont.measurable.prodMap measurable_id),Measure.map_map G.lift_cont.measurable
    measurable_fst]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem redraw_labels : (G.redraw M).map evaluate =
    (M.map evaluate).map (Prod.map G.apply G.apply) := by
  rw [redraw,Measure.map_map evaluate_cont.measurable
    (G.lift_cont.measurable.prodMap measurable_id),
    Measure.map_map (G.cont.measurable.prodMap G.cont.measurable) evaluate_cont.measurable]
  congr 1
  ext1 z
  exact Prod.ext (G.lift_onLine _ _) (G.lift_onLine _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem redraw_decode (h : ∀ᵐ a ∂M.fst, goodLine a) :
    (G.redraw M).fst.map decode =
      (M.fst.map decode).map (fun z => G.equiv z + G.delta) := by
  rw [G.redraw_fst,Measure.map_map decode_meas G.lift_cont.measurable,
    Measure.map_map (show Measurable (fun z => G.equiv z + G.delta) from
      (G.equiv.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable)
      decode_meas]
  exact Measure.map_congr (h.mono fun _ ha => G.lift_decode ha)

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {ν : Measure (Row K)} {A B : ℕ → Mat K →ₗ[ℝ] Row K}

structure NearExtremal (M : ℕ → Measure (Line K × Row K)) (m : ℕ → Measure (Label K))
    (ν : Measure (Row K)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (M i)
  label : ∀ i, IsProbabilityMeasure (m i)
  slope : IsProbabilityMeasure ν
  ac : ν ≪ volume
  valid : ∀ i, ∀ᵐ a ∂(M i).fst, goodLine a
  thin : ∀ i, Thin (m i)
  limit : ∀ G : ∀ i, Gauge (m i), Standardized (fun i => (G i).redraw (M i)) ν
  joint : Below atTop (fun i => (M i).map evaluate) (fun i => (m i).prod (m i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem NearExtremal.coupled (h : NearExtremal M m ν) (G : ∀ i, Gauge (m i)) :
    Coupled (fun i => (G i).redraw (M i)) (fun i => (m i).map (G i).apply) ν := by
  have := h.label
  refine ⟨fun i => map_prob (h.prob i) ((G i).lift_cont.measurable.prodMap measurable_id),
    fun i => map_prob (h.label i) (G i).cont.measurable,h.slope,h.ac,h.limit G,
    Eventually.of_forall fun i => (G i).anchored,?_⟩
  simp only [Gauge.redraw_labels,Measure.map_prod_map _ _ (G _).cont.measurable
    (G _).cont.measurable]
  exact h.joint.map (fun i => (G i).cont.measurable.prodMap (G i).cont.measurable)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem NearExtremal.impossible {c : ℝ≥0∞} (hc : Regular c)
    (h : NearExtremal M m (reference K c))
    (ha : ∀ i, Function.Surjective (A i)) (hb : ∀ i, Function.Surjective (B i))
    (hs : Separate (fun i => (M i).fst.map decode) A B) : False := by
  have := h.label
  have := h.prob
  let G := fun i => (h.thin i).gauge.some
  let T := fun i => (G i).equiv.restrictScalars ℝ
  have hp : ∀ i, IsProbabilityMeasure ((M i).fst.map decode) :=
    fun i => map_prob (by infer_instance) decode_meas
  have ht := hs.affine (n:=fun i => ((G i).redraw (M i)).fst.map decode)
    T (fun i => (G i).delta) (fun i => (G i).redraw_decode _ (h.valid i))
  exact (h.coupled G).impossible hc (Gauge.dispersed G)
    (U:=fun i => (A i).comp (T i).symm.toLinearMap)
    (V:=fun i => (B i).comp (T i).symm.toLinearMap)
    (fun i => (ha i).comp (T i).symm.surjective)
    (fun i => (hb i).comp (T i).symm.surjective) ht

end Erdos89.Pencil

end
end


/- FiniteGap -/
section
noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Law Ω) {m : Ω → Measure X} {ν : Measure Y}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mix (p : Law Ω) (m : Ω → Measure X) : Measure X :=
  ∑ x ∈ p.space, ENNReal.ofReal (p.wt x) • m x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_eval (m : Ω → Measure X) (s : Set X) :
    p.mix m s = ∑ x ∈ p.space, ENNReal.ofReal (p.wt x) * m x s := by
  simp only [mix,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_prob (h : ∀ x ∈ p.space, IsProbabilityMeasure (m x)) :
    IsProbabilityMeasure (p.mix m) := by
  constructor
  rw [mix_eval]
  have he : ∀ x ∈ p.space, ENNReal.ofReal (p.wt x) * m x Set.univ =
      ENNReal.ofReal (p.wt x) := by
    intro x hx
    have := h x hx
    rw [measure_univ,mul_one]
  rw [Finset.sum_congr rfl he,← ENNReal.ofReal_sum_of_nonneg (fun x hx => (p.pos x hx).le),
    p.total,ENNReal.ofReal_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_map (m : Ω → Measure X) {f : X → Y} (hf : Measurable f) :
    (p.mix m).map f = p.mix (fun x => (m x).map f) := by
  ext s hs
  simp only [Measure.map_apply hf hs,mix_eval]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_lintegral (m : Ω → Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ a, f a ∂p.mix m = ∑ x ∈ p.space,
      ENNReal.ofReal (p.wt x) * ∫⁻ a, f a ∂m x := by
  simp only [mix,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_integral (m : Ω → Measure X) (f : X → ℝ)
    (hf : ∀ x ∈ p.space, Integrable f (m x)) :
    ∫ a, f a ∂p.mix m = p.avg (fun x => ∫ a, f a ∂m x) := by
  rw [mix,integral_finsetSum_measure,avg]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [integral_smul_measure,ENNReal.toReal_ofReal (p.pos x hx).le,smul_eq_mul]
  exact fun x hx => (hf x hx).smul_measure ENNReal.ofReal_ne_top

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_prod (m : Ω → Measure X) (ν : Measure Y) [SFinite ν] :
    (p.mix m).prod ν = p.mix (fun x => (m x).prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs,mix_lintegral,mix_eval]
  exact Finset.sum_congr rfl fun _ _ => by rw [Measure.prod_apply hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prod_mix (m : Ω → Measure X) (ν : Measure Y) [SFinite ν] [∀ x, IsProbabilityMeasure (m x)] :
    ν.prod (p.mix m) = p.mix (fun x => ν.prod (m x)) := by
  have := p.mix_prob (m:=m) (fun _ _ => inferInstance)
  ext s hs
  rw [Measure.prod_apply_symm hs,mix_lintegral,mix_eval]
  exact Finset.sum_congr rfl fun _ _ => by rw [Measure.prod_apply_symm hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_congr {m n : Ω → Measure X} (he : ∀ x ∈ p.space, m x = n x) :
    p.mix m = p.mix n :=
  Finset.sum_congr rfl fun x hx => by rw [he _ hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ae_mix {s : X → Prop} (h : ∀ x ∈ p.space, ∀ᵐ a ∂m x, s a) :
    ∀ᵐ a ∂p.mix m, s a := by
  rw [ae_iff,mix_eval]
  exact Finset.sum_eq_zero fun x hx => by rw [ae_iff.mp (h x hx),mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_pair_fst (m : Ω → Measure X) (n : Ω → Measure Y)
    (h : ∀ x ∈ p.space, IsProbabilityMeasure (n x)) :
    (p.mix fun x => (m x).prod (n x)).fst = p.mix m := by
  rw [Measure.fst,mix_map _ _ measurable_fst]
  apply mix_congr
  intro x hx
  have := h x hx
  exact Measure.fst_prod

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mix_pair_map (m : Ω → Measure X) (n : Ω → Measure Y)
    (hm : ∀ x ∈ p.space, IsProbabilityMeasure (m x))
    (h : ∀ x ∈ p.space, IsProbabilityMeasure (n x)) {Z : Type*} [MeasurableSpace Z]
    {f : X → Z} (hf : Measurable f) :
    (p.mix fun x => (m x).prod (n x)).map (Prod.map f id) =
      p.mix (fun x => ((m x).map f).prod (n x)) := by
  rw [mix_map _ _ (hf.prodMap measurable_id)]
  apply mix_congr
  intro x hx
  have := h x hx
  have := hm x hx
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e f : ∀ i, Ω i → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem abs_avg_le {X : Type*} (p : Law X) (f : X → ℝ) :
    |p.avg f| ≤ p.avg (fun x => |f x|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl ?_)
  exact fun x hx => by rw [abs_mul,abs_of_pos (p.pos x hx)]

structure SmallMean (p : ∀ i, Law (Ω i)) (e : ∀ i, Ω i → ℝ) : Prop where
  nonneg : ∀ i, ∀ x ∈ (p i).space, 0 ≤ e i x
  small : Tendsto (fun i => (p i).avg (e i)) atTop (𝓝 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SmallMean.comp (h : SmallMean p e) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    SmallMean (fun i => p (φ i)) (fun i => e (φ i)) :=
  ⟨fun i => h.nonneg (φ i), h.small.comp hφ⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SmallMean.uniform (h : SmallMean p e)
    (hf : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ x : ∀ i, Ω (φ i), (∀ i, x i ∈ (p (φ i)).space) →
      Tendsto (fun i => e (φ i) (x i)) atTop (𝓝 0) →
      Tendsto (fun i => f (φ i) (x i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ x ∈ (p i).space, e i x < δ → |f i x| < ε := by
  simp only [eventually_atTop]
  by_contra! hc
  choose φ hφ x hx he hh using fun j : ℕ =>
    hc (1/((j:ℝ)+1)) (by positivity) j
  have ht := tendsto_atTop_mono hφ tendsto_id
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    (fun i => h.nonneg _ _ (hx i)) (fun i => (he i).le)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (hf φ ht x hx h0) _ hε).exists
  simp only [Real.dist_eq,sub_zero] at hi
  exact (hh i).not_gt hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SmallMean.test (h : SmallMean p e) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ i, ∀ x ∈ (p i).space, |f i x| ≤ B)
    (hf : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ x : ∀ i, Ω (φ i), (∀ i, x i ∈ (p (φ i)).space) →
      Tendsto (fun i => e (φ i) (x i)) atTop (𝓝 0) →
      Tendsto (fun i => f (φ i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => (p i).avg (f i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := h.uniform hf (half_pos hε)
  have ht : Tendsto (fun i => B/δ * (p i).avg (e i)) atTop (𝓝 0) := by
    simpa using h.small.const_mul (B/δ)
  filter_upwards [hd,ht.eventually_lt_const (half_pos hε)] with i hi hi'
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt (abs_avg_le _ _)
  have ha : (p i).avg (fun x => |f i x|) ≤
      (p i).avg (fun x => ε/2 + B/δ * e i x) := by
    apply avg_mono
    intro x hx
    by_cases he : e i x < δ
    · exact (hi x hx he).le.trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hb hδ.le) (h.nonneg i x hx)))
    apply (hB i x hx).trans (le_add_of_nonneg_of_le (half_pos hε).le _)
    exact (div_mul_cancel₀ B hδ.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt he) (div_nonneg hb hδ.le))
  rw [avg_add,avg_const,avg_mul] at ha
  exact ha.trans_lt (by linarith)

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e f : ∀ i, Ω i → ℝ}

open Erdos89.Pencil

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [BorelSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    {m : ∀ i, Ω i → Measure X} {g : ∀ i, Ω i → Measure Y} {μ : Measure X} {ν : Measure Y}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def AtSmall (p : ∀ i, Law (Ω i)) (e : ∀ i, Ω i → ℝ)
    (g : ∀ i, Ω i → Measure Y) (ν : Measure Y) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    ∀ x : ∀ i, Ω (φ i), (∀ i, x i ∈ (p (φ i)).space) →
    Tendsto (fun i => e (φ i) (x i)) atTop (𝓝 0) →
    Weak atTop (fun i => g (φ i) (x i)) ν

omit [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem AtSmall.comp (h : AtSmall p e g ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    AtSmall (fun i => p (φ i)) (fun i => e (φ i)) (fun i => g (φ i)) ν :=
  fun ψ hψ x hx he => h (φ ∘ ψ) (hφ.comp hψ) x hx he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem AtSmall.joint [IsProbabilityMeasure ν] (h : AtSmall p e g ν) (he : SmallMean p e)
    (hg : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (g i x))
    (hm : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (m i x))
    {s : Set X} (hs : IsCompact s) (hx : ∀ i, ∀ x ∈ (p i).space, ∀ᵐ z ∂m i x, z ∈ s)
    (hw : Weak atTop (fun i => (p i).mix (m i)) μ) :
    Weak atTop (fun i => (p i).mix (fun x => (m i x).prod (g i x))) (μ.prod ν) := by
  have := hw.limit
  refine ⟨fun i => (p i).mix_prob ?_,inferInstance,?_⟩
  · intro x h'
    have := hg i x h'
    have := hm i x h'
    exact inferInstanceAs (IsProbabilityMeasure ((m i x).prod (g i x)))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let D := fun i x =>
    (∫ z, f z ∂(m i x).prod (g i x)) - ∫ z, f z ∂(m i x).prod ν
  have hu : ∀ i, ∀ x ∈ (p i).space, |D i x| ≤ ‖f‖+‖f‖ := by
    intro i x h'
    have := hg i x h'
    have := hm i x h'
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_integral_le_norm _)
      (f.norm_integral_le_norm _))
  have hν : Weak (atTop : Filter ℕ) (fun _ => ν) ν :=
    ⟨fun _ => inferInstance,inferInstance,tendsto_const_nhds⟩
  have hD : Tendsto (fun i => (p i).avg (D i)) atTop (𝓝 0) := by
    refine he.test (by positivity) hu ?_
    intro φ hφ x hh he'
    have h' := h φ hφ x hh he'
    apply tendsto_of_subseq_tendsto
    intro ψ hψ
    obtain ⟨ξ,θ,hθ,hξ⟩ := weak_subseq
      (m:=fun i => m (φ (ψ i)) (x (ψ i))) (fun i => hm _ _ (hh _)) hs
      (fun i => hx _ _ (hh _))
    refine ⟨θ,?_⟩
    have ht := (hξ.prod (h'.comp (hψ.comp hθ.tendsto_atTop))).test f
    have ht' := (hξ.prod hν).test f
    rw [← sub_self (∫ z, f z ∂ξ.prod ν)]
    exact ht.sub ht'
  have ht := hD.add ((hw.prod hν).test f)
  rw [zero_add] at ht
  refine ht.congr (fun i => ?_)
  change (p i).avg (D i) + (∫ z, f z ∂((p i).mix (m i)).prod ν) =
    ∫ z, f z ∂(p i).mix (fun x => (m i x).prod (g i x))
  rw [mix_prod,mix_integral,mix_integral]
  · unfold D
    rw [avg_sub,sub_add_cancel]
  · intro x h'
    have := hm i x h'
    have := hg i x h'
    exact f.integrable _
  intro x h'
  have := hm i x h'
  exact f.integrable _

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e : ∀ i, Ω i → ℝ}
    {m : ∀ i, Ω i → Measure (Line K)} {g : ∀ i, Ω i → Measure (Row K)}
    {ν : Measure (Row K)} {P : ℕ → Measure (Label K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def experiment {X : Type*} (p : Law X) (m : X → Measure (Line K)) (g : X → Measure (Row K)) :=
  p.mix (fun x => (m x).prod (g x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pack_line_meas : Measurable (pack : Line K → Record K) :=
  (show Continuous (pack : Line K → Record K) from pack_cont).measurable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem record_law {X : Type*} (q : Law X) (M : X → Measure (Line K)) (G : X → Measure (Row K))
    (hm : ∀ x ∈ q.space, IsProbabilityMeasure (M x))
    (hg : ∀ x ∈ q.space, IsProbabilityMeasure (G x))
    {r : Measure (Label K)} (T : Gauge r) :
    (T.redraw (experiment q M G)).map record =
      q.mix (fun x => ((M x).map (pack ∘ T.lift)).prod (G x)) := by
  unfold Gauge.redraw experiment
  rw [Measure.map_map record_cont.measurable (T.lift_cont.measurable.prodMap measurable_id)]
  exact q.mix_pair_map M G hm hg (pack_line_meas.comp T.lift_cont.measurable)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem standard_law [IsProbabilityMeasure ν] (h : Law.AtSmall p e g ν)
    (he : Law.SmallMean p e)
    (hm : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (m i x))
    (hg : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (g i x))
    (G : ∀ i, Gauge (P i)) :
    Standardized (fun i => (G i).redraw (experiment (p i) (m i) (g i))) ν := by
  intro φ hφ μ hw
  have hf (i) : Measurable (pack ∘ (G i).lift) :=
    pack_line_meas.comp (G i).lift_cont.measurable
  let u : ∀ i, Ω i → Measure (Record K) := fun i x => (m i x).map (pack ∘ (G i).lift)
  have hq (i) : ((G i).redraw (experiment (p i) (m i) (g i))).fst.map pack =
      (p i).mix (u i) := by
    rw [Gauge.redraw_fst,experiment, Law.mix_pair_fst _ _ _ (hg i),
      Measure.map_map pack_line_meas (G i).lift_cont.measurable]
    exact (p i).mix_map _ (hf i)
  simp only [hq] at hw
  simp only [record_law _ _ _ (hm _) (hg _)]
  have hp : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (u i x) :=
    fun i x hx => map_prob (hm i x hx) (hf i)
  have hs (i) (x) : ∀ᵐ z ∂u i x, z ∈ shell (Line K) :=
    (ae_map_iff (hf i).aemeasurable (show IsClosed (shell (Line K)) from shell_closed).measurableSet).mpr
      (Eventually.of_forall fun _ => pack_shell _)
  exact (h.comp hφ.tendsto_atTop).joint (he.comp hφ.tendsto_atTop)
    (fun i => hg (φ i)) (fun i => hp (φ i)) shell_compact (fun i x _ => hs (φ i) x) hw

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Diffuse (m : Measure (Label K)) :=
  ∀ s : Set (Label K), MeasurableSet s →
    (∀ t : K, ∀ᵐ b ∂volume, (t,b) ∉ s) → m s = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def different (K : Type) := {z : Label K × Label K | z.1.1 ≠ z.2.1}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem different_meas : MeasurableSet (different K) :=
  (isOpen_ne_fun continuous_fst.fst continuous_snd.fst).measurableSet

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ae_avoid_eq (p : K → K) (hp : Function.Injective p) :
    ∀ᵐ x ∂volume, p x ≠ 0 := by
  by_cases he : ∃ c, p c = 0
  · obtain ⟨c,hc⟩ := he
    exact (units_ae c).mono (fun x hx h => hx (hp (h.trans hc.symm)))
  exact Eventually.of_forall fun x hx => he ⟨x,hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skip_affine {a : Coeff K} (ha : a.2.2 ≠ 0) (t : K) :
    ∀ᵐ b ∂volume, affineValue a (t,b) ≠ 0 := by
  by_cases h : a.2.2.2 = 0
  · have hn : a.2.2.1 ≠ 0 := fun e => ha (Prod.ext e h)
    have hs := ae_avoid_eq (fun x => a.1+a.2.1*t+a.2.2.1*x)
      (fun _ _ he => mul_left_cancel₀ hn (add_left_cancel he))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with x hx
    simpa [affineValue,h] using hx
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards with x
    exact ae_avoid_eq (fun y => affineValue a (t,(x,y)))
      (fun _ _ he => mul_left_cancel₀ h (add_left_cancel he))
  exact (isOpen_ne_fun (by unfold affineValue; fun_prop) continuous_const).measurableSet

variable {m : Measure (Label K)} [IsProbabilityMeasure m]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_direction (hd : (1:ℝ≥0∞)/2 ≤ m.prod m (different K)) (c : K) :
    m {z | z.1 = c} < (7:ℝ≥0∞)/8 := by
  let s := {z : Label K | z.1 = c}
  have hm : MeasurableSet s := measurableSet_eq_fun measurable_fst measurable_const
  have h : different K ⊆ sᶜ ×ˢ univ ∪ univ ×ˢ sᶜ := by
    intro z hz
    by_cases he : z.1.1 = c
    · exact Or.inr ⟨mem_univ _,fun he' => hz (he.trans (Eq.symm he'))⟩
    exact Or.inl ⟨he,mem_univ _⟩
  have hi := (measureReal_mono (μ:=m.prod m) h).trans (measureReal_union_le _ _)
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_compl_eq_one_sub hm] at hi
  have hu : m.real univ = 1 := by simp [Measure.real]
  rw [hu] at hi
  have hl := ENNReal.toReal_mono (measure_ne_top _ _) hd
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)]
  norm_num [ENNReal.toReal_div] at hl ⊢
  change 1/2 ≤ (m.prod m).real (different K) at hl
  change m.real s < 7/8
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Diffuse.thin (h : Diffuse m) (hd : (1:ℝ≥0∞)/2 ≤ m.prod m (different K)) :
    Thin m := by
  intro a ha
  by_cases he : a.2.2 = 0
  · by_cases hf : a.2.1 = 0
    · have hn : a.1 ≠ 0 := fun e => ha (Prod.ext e (Prod.ext hf he))
      simp [affineValue,he,hf,hn]
    apply lt_of_le_of_lt _ (thin_direction hd (-a.1/a.2.1))
    apply measure_mono
    intro z hz
    simp only [mem_ofPred_eq,affineValue,he,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] at hz
    exact (eq_div_iff hf).mpr (by linear_combination hz)
  rw [h _ (measurableSet_eq_fun (by unfold affineValue;fun_prop) measurable_const)
    (fun t => skip_affine he t)]
  norm_num

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {Ω : ℕ → Type*} {p : ∀ i, Law (Ω i)} {e : ∀ i, Ω i → ℝ}
    {m : ∀ i, Ω i → Measure (Line K)} {g : ∀ i, Ω i → Measure (Row K)}
    {ν : Measure (Row K)} {P : ℕ → Measure (Label K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem experiment_prob {X : Type*} {q : Law X} {M : X → Measure (Line K)}
    {G : X → Measure (Row K)}
    (hm : ∀ x ∈ q.space, IsProbabilityMeasure (M x))
    (hg : ∀ x ∈ q.space, IsProbabilityMeasure (G x)) :
    IsProbabilityMeasure (experiment q M G) := by
  apply Law.mix_prob
  intro x hx
  have := hm x hx
  have := hg x hx
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem experiment_distinct {X : Type*} {q : Law X} {M : X → Measure (Line K)}
    {G : X → Measure (Row K)}
    (hm : ∀ x ∈ q.space, IsProbabilityMeasure (M x))
    (hg : ∀ x ∈ q.space, IsProbabilityMeasure (G x))
    (hv : ∀ x ∈ q.space, ∀ᵐ a ∂M x, goodLine a)
    (hd : ∀ x ∈ q.space, ∀ᵐ z ∂G x, z.1 ≠ z.2) :
    (experiment q M G).map evaluate (different K) = 1 := by
  have := experiment_prob hm hg
  rw [Measure.map_apply evaluate_cont.measurable different_meas,
    ← measure_univ (μ:=experiment q M G)]
  apply measure_congr
  apply q.ae_mix
  intro x hx
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hv x hx),
    Measure.quasiMeasurePreserving_snd.ae (hd x hx)] with z ha ht
  have hne : z ∈ evaluate ⁻¹' different K := by
    intro e
    change z.1.1.1 + z.2.1*z.1.2.1 = z.1.1.1 + z.2.2*z.1.2.1 at e
    exact ht (mul_right_cancel₀ ha (add_left_cancel e))
  exact iff_of_true hne (mem_univ z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Below.asymptotic_thin {M : ℕ → Measure (Label K × Label K)}
    (h : Below atTop M (fun i => (P i).prod (P i)))
    (hp : ∀ i, IsProbabilityMeasure (P i)) (hd : ∀ i, Diffuse (P i))
    (hm : ∀ i, M i (different K) = 1) : ∀ᶠ i in atTop, Thin (P i) := by
  obtain ⟨e,he,hh⟩ := h
  have ht : Tendsto (fun i => (1:ℝ≥0∞)/2 + e i) atTop (𝓝 ((1:ℝ≥0∞)/2)) := by
    simpa using he.const_add ((1:ℝ≥0∞)/2)
  have hs : (1:ℝ≥0∞)/2 < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  filter_upwards [hh,ht.eventually_lt_const hs] with i hi hi'
  apply (hd i).thin
  have hle := hi _ different_meas
  rw [hm i] at hle
  by_contra! hf
  exact hi'.not_ge (hle.trans (add_le_add_left hf.le _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_gap {c : ℝ≥0∞} (hc : Regular c) [IsProbabilityMeasure (reference K c)]
    (h : Law.AtSmall p e g (reference K c)) (he : Law.SmallMean p e)
    (hm : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (m i x))
    (hg : ∀ i, ∀ x ∈ (p i).space, IsProbabilityMeasure (g i x))
    (hv : ∀ i, ∀ x ∈ (p i).space, ∀ᵐ a ∂m i x, goodLine a)
    (hd : ∀ i, ∀ x ∈ (p i).space, ∀ᵐ z ∂g i x, z.1 ≠ z.2)
    (hp : ∀ i, IsProbabilityMeasure (P i)) (hf : ∀ i, Diffuse (P i))
    (hj : Below atTop (fun i => (experiment (p i) (m i) (g i)).map evaluate)
      (fun i => (P i).prod (P i)))
    {A B : ℕ → Mat K →ₗ[ℝ] Row K}
    (ha : ∀ i, Function.Surjective (A i)) (hb : ∀ i, Function.Surjective (B i))
    (hs : Separate (fun i => ((p i).mix (m i)).map decode) A B) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hj.asymptotic_thin hp hf
    (fun i => experiment_distinct (hm i) (hg i) (hv i) (hd i)))
  let φ := fun i : ℕ => i+N
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right hij N
  have ht := hφ.tendsto_atTop
  let M := fun i => experiment (p i) (m i) (g i)
  have hM (i) : (M i).fst = (p i).mix (m i) :=
    (p i).mix_pair_fst _ _ (hg i)
  have hx : NearExtremal (M ∘ φ) (P ∘ φ) (reference K c) := by
    refine ⟨fun i => experiment_prob (hm _) (hg _), fun _ => hp _,inferInstance,
      withDensity_absolutelyContinuous _ _,?_,fun i => hN _ (Nat.le_add_left _ _),
      standard_law (h.comp ht) (he.comp ht) (fun i => hm (φ i)) (fun i => hg (φ i)),
      hj.comp ht⟩
    intro i
    rw [Function.comp_apply,hM]
    exact (p _).ae_mix (hv _)
  have hs' : Separate (fun i => ((M ∘ φ) i).fst.map decode) (A ∘ φ) (B ∘ φ) := by
    simp only [Function.comp_apply,hM]
    exact hs.comp hφ
  exact hx.impossible hc (fun i => ha (φ i)) (fun i => hb (φ i)) hs'

end Erdos89.Pencil

end
end
