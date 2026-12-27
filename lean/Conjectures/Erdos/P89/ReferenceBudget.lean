import Mathlib
import Conjectures.Erdos.P89.GridGap

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- ReferenceBudget -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (t : K) (b : Row K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sectionAt (j : Index ι) : Set (Row K) :=
  ⋂ v ∈ L.bin D.T 0 j, {x | ‖L.frame.symm (x, t • x + (b-v))‖ ≤ (D.R:ℝ)+D.E}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem section_meas (j : Index ι) : MeasurableSet (L.sectionAt D t b j) := by
  have h := L.frame.symm.continuous_of_finiteDimensional
  apply IsClosed.measurableSet
  apply isClosed_biInter
  intro v _
  apply isClosed_le _ continuous_const
  exact (h.comp (show Continuous (fun x : Row K => (x,t • x + (b-v))) by fun_prop)).norm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def prism (j : Index ι) := L.bin D.T 0 j ×ˢ L.sectionAt D t b j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prism_meas (j : Index ι) : MeasurableSet (L.prism D t b j) :=
  (L.bin_meas _ _ _).prod (L.section_meas _ _ _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prism_disjoint {i j : Index ι} (hne : i ≠ j) :
    Disjoint (L.prism D t b i) (L.prism D t b j) := by
  refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
  exact ((L.mem_bin D.Tp).mp hz.1).symm.trans ((L.mem_bin D.Tp).mp hz'.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reflect_volume : MeasurePreserving (fun z : Mat K => (b-normal t z,z.1)) := by
  have hn : MeasurePreserving (fun x : Row K => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hu := ((measurePreserving_add_left volume b).comp hn).prod
    (MeasurePreserving.id (volume : Measure (Row K)))
  rw [← Measure.volume_eq_prod] at hu
  simp only [sub_eq_add_neg]
  exact hu.comp (shift_row t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prism_inside (j : Index ι) :
    (fun z : Mat K => (b-normal t z,z.1)) ⁻¹' L.prism D t b j ⊆ L.cube (D.R+D.E) := by
  intro z hz
  have he := mem_iInter₂.mp hz.2 _ hz.1
  rw [L.mem_cube]
  change ‖L.frame.symm (z.1,t • z.1 + (b-(b-normal t z)))‖ ≤ _ at he
  rwa [sub_sub_cancel,normal_apply,add_sub_cancel] at he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prism_sum (J : Finset (Index ι)) :
    ∑ j ∈ J, volume (L.prism D t b j) ≤ ENNReal.ofReal (exp D.δ * D.V ι) := by
  have hd : (J:Set (Index ι)).PairwiseDisjoint (L.prism D t b) :=
    fun _ _ _ _ h => L.prism_disjoint D t b h
  have hm : MeasurableSet (⋃ j ∈ J, L.prism D t b j) := MeasurableSet.biUnion J.countable_toSet
    (fun j _ => L.prism_meas D t b j)
  have hr : 0 ≤ (D.R:ℝ)+D.E := by unfold Widths.E; positivity
  rw [← measure_biUnion_finset hd (fun _ _ => L.prism_meas D t b _),
    ← (reflect_volume t b).measure_preimage hm.nullMeasurableSet]
  apply le_trans _ ((L.cube_vol hr).le.trans (ENNReal.ofReal_le_ofReal (D.expand L.size)))
  apply measure_mono
  rw [Set.preimage_iUnion₂]
  exact iUnion₂_subset (fun j _ => L.prism_inside D t b j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zero_vol (j : Index ι) :
    volume (L.bin D.T 0 j) = ENNReal.ofReal (D.T^Fintype.card ι) := by
  rw [L.bin_vol D.Tp le_rfl,mul_zero,add_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem section_finite (j : Index ι) : volume (L.sectionAt D t b j) ≠ ∞ := by
  have he := L.prism_sum D t b {j}
  rw [Finset.sum_singleton,prism,Measure.volume_eq_prod,Measure.prod_prod,L.zero_vol] at he
  intro h
  exact (he.trans_lt ENNReal.ofReal_lt_top).ne
    (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.ofReal_pos.mpr (pow_pos D.Tp _)).ne',h⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem section_sum (J : Finset (Index ι)) :
    ∑ j ∈ J, D.T^Fintype.card ι * volume.real (L.sectionAt D t b j) ≤
      exp D.δ * D.V ι := by
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (L.prism_sum D t b J)
  have hp := D.Tp
  have hv := D.Vp ι
  have hf (j) (_ : j ∈ J) : volume (L.prism D t b j) ≠ ∞ := by
    rw [prism,Measure.volume_eq_prod,Measure.prod_prod,L.zero_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L.section_finite D t b j)
  rw [ENNReal.toReal_sum hf,ENNReal.toReal_ofReal (by positivity)] at hu
  apply le_trans _ hu
  apply Finset.sum_le_sum
  intro j _
  rw [prism,Measure.volume_eq_prod (Row K) (Row K),Measure.prod_prod,L.zero_vol,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Measure.real_def]

end ChartGrid

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (t : K) (b : Row K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fog (A : ChartTest K) (y : Tile ι) (z : Mat K) :=
  ENNReal.ofReal (A.wave D.S t (normal t z + L.off t b y)^2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fog_mass (A : ChartTest K) (y : Tile ι) (X : Set (Row K)) :
    ∫⁻ z in X ×ˢ (univ : Set (Row K)), L.fog D t b A y z = volume X := by
  have hm : Measurable (L.fog D t b A y) := by
    unfold fog
    simp only [normal_apply]
    have hw := (A.wave_cont D.S t).measurable
    fun_prop
  rw [Measure.volume_eq_prod (Row K) (Row K),← Measure.prod_restrict,
    Measure.restrict_univ,lintegral_prod _ hm.aemeasurable]
  have he (x : Row K) : ∫⁻ l, L.fog D t b A y (x,l) = 1 := by
    simp only [fog,normal_apply]
    rw [lintegral_sub_right_eq_self
      (fun l => ENNReal.ofReal (A.wave D.S t (l+L.off t b y)^2)) (t • x),
      lintegral_add_right_eq_self (fun l => ENNReal.ofReal (A.wave D.S t l^2)),A.wave_mass D.Sp]
  simp only [he,lintegral_const,Measure.restrict_apply_univ,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fog_le (A : ChartTest K) (y : Tile ι) (F : Finset (Tile ι))
    (X : Set (Row K)) (h : ∀ x ∈ F, ∀ z ∈ L.cells.box (x-y), z.1 ∈ X) :
    ∑ x ∈ F, ∫⁻ z in L.cells.box (x-y), L.fog D t b A y z ≤ volume X := by
  have hd : (F : Set (Tile ι)).PairwiseDisjoint (fun x => L.cells.box (x-y)) :=
    fun _ _ _ _ hn => L.cells.disjoint (fun h' => hn (sub_left_inj.mp h'))
  rw [← lintegral_biUnion_finset hd (fun _ _ => L.cells.meas _),
    ← L.fog_mass D t b A y X]
  apply lintegral_mono_set
  exact iUnion₂_subset fun x hx _ hz => ⟨h x hx _ hz,mem_univ _⟩

variable {L D t b}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shift_cost :
    (D.U:ℝ) + (1 + 100*(D.S*exp (-500*D.k) + D.S*exp (80*D.k)+100*D.T)) ≤ D.E := by
  have hu := D.Uhi
  unfold Widths.S Widths.T Widths.E
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_eq_right (show D.w/4+-500*D.k ≤ D.w/4+80*D.k by linarith [D.kp])]
  simp only [max_eq_left (show 100+D.w/16 ≤ D.w/4+80*D.k+1 by linarith [D.wp,D.high])]
  simp only [max_eq_right (show 0 ≤ 100+(D.w/4+80*D.k+1+1) by linarith [D.wp,D.high])]
  rw [max_eq_left (by linarith [D.wide,D.high])]
  linarith [D.wide,D.high]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fog_diff (ht : ‖t‖ ≤ D.L) {y x : Tile ι} {z : Mat K}
    (hz : z ∈ L.cells.box (x-y)) :
    ‖normal t z + L.off t b y - L.off t b x‖ ≤ D.S*exp (-500*D.k) := by
  rw [show normal t z + L.off t b y - L.off t b x =
    normal t z - normal t (L.center (x-y)) by simp only [off,center_sub,map_sub]; abel]
  exact Coded.cell_error ht hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shift_base (ht : ‖t‖ ≤ D.L) {y x : Tile ι}
    (hx : L.plausible D t b y x) {z : Mat K} (hz : z ∈ L.cells.box (x-y)) :
    z.1 ∈ L.sectionAt D t b (L.key D.T y t) := by
  apply mem_iInter₂.mpr
  intro v hv
  have h₁ := L.same_bin D.Tp ((L.mem_bin D.Tp).mp hv)
  have h₂ := (norm_le_insert (L.off t b x) (normal t z + L.off t b y)).trans
    (add_le_add hx.2 ((norm_sub_rev _ _).le.trans (fog_diff ht hz)))
  have h₃ : ‖normal t z - (b-v)‖ ≤
      D.S*exp (-500*D.k)+D.S*exp (80*D.k)+100*D.T := by
    rw [show normal t z - (b-v) =
      (normal t z + L.off t b y) + (v-normal t (L.center y)) by unfold off; abel]
    exact (norm_add_le _ _).trans (add_le_add (h₂.trans_eq (add_comm _ _)) h₁)
  let z' : Mat K := (z.1,t • z.1+(b-v))
  have h₄ : ‖z-z'‖ = ‖normal t z - (b-v)‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _),normal_apply,sub_sub]
  have h₅ := (norm_le_insert (point (x-y)) (L.frame.symm z)).trans
    (add_le_add hx.1 ((norm_sub_rev _ _).le.trans (L.box_near hz)))
  change ‖L.frame.symm z'‖ ≤ _
  apply (norm_le_insert (L.frame.symm z) _).trans
  rw [← map_sub]
  have h₆ := (L.flo (z-z')).trans (mul_le_mul_of_nonneg_left (h₄.le.trans h₃) (by norm_num))
  linarith only [h₅,h₆,shift_cost (D:=D)]

end ChartGrid

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (t : K) (b : Row K)

variable {L D t b} {A : ChartTest K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem density_fog (ha : A.Ready D) (ht : ‖t‖ ≤ D.L) (b : Row K)
    (y x : Tile ι) :
    ENNReal.ofReal ((exp (6*D.δ))⁻¹*L.density D A t b x) ≤
      ∫⁻ z in L.cells.box (x-y), L.fog D t b A y z := by
  have hh : ∀ z ∈ L.cells.box (x-y),
      ENNReal.ofReal ((exp (6*D.δ))⁻¹*L.density D A t b x) ≤ L.fog D t b A y z := by
    intro z hz
    have hd := fog_diff (b:=b) ht hz
    have hh := ha.compare ht ht (Coded.self ht).fine
      (combined' hd)
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (exp_pos _),density,
      show 6*D.δ = 3*D.δ + 3*D.δ by ring,exp_add,← sq,← mul_pow]
    exact pow_le_pow_left₀ (A.wave_pos D.Sp _ _).le hh _
  have he := setLIntegral_mono' (μ:=volume) (L.cells.meas _) hh
  rwa [lintegral_const,Measure.restrict_apply_univ,L.cells.unit,mul_one] at he
where
  combined' {v w : Row K} (hv : ‖v-w‖ ≤ D.S*exp (-500*D.k)) :
      ‖w-v‖ ≤ D.S*exp (-100*D.k) := by
    rw [norm_sub_rev]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [D.kp])) D.Sp.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slice_bound (ha : A.Ready D) (ht : ‖t‖ ≤ D.L)
    {y : Tile ι} (F : Finset (Tile ι)) (h : ∀ x ∈ F, L.plausible D t b y x) :
    ∑ x ∈ F, L.density D A t b x ≤
      exp (6*D.δ) * volume.real (L.sectionAt D t b (L.key D.T y t)) := by
  rw [← inv_mul_le_iff₀ (exp_pos _),Measure.real_def,
    ← ENNReal.ofReal_le_iff_le_toReal (L.section_finite _ _ _ _),Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg (inv_pos.mpr (exp_pos _)).le (L.density_nn _ _ _ _ _))]
  exact (Finset.sum_le_sum fun _ _ => density_fog ha ht b y _).trans
    (L.fog_le D t b A y F _ (fun x hx _ hz => shift_base ht (h x hx) hz))

end ChartGrid

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω : Type} {L : ChartGrid K ι} {D : Widths}

structure Ticket (L : ChartGrid K ι) (D : Widths) where
  test : Tile ι → ChartTest K
  ready : ∀ y, (test y).Ready D
  cost : Tile ι → K → ℝ
  nn : ∀ y t, 0 ≤ cost y t
  budget : ∀ (t : K) j (F : Finset (Tile ι)),
    (∀ y ∈ F, L.key D.T y t = j) → ∑ y ∈ F, cost y t ≤ D.T ^ Fintype.card ι

namespace Ticket
variable (B : Ticket L D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def earn (y : Tile ι) (t : K) := (B.test y).score t + log (B.cost y t)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weight (y a : Tile ι) := L.energy D (B.test y) a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def refWt (t : K) (b : Row K) (y x : Tile ι) :=
  exp (12*D.δ) * (B.cost y t * L.density D (B.test y) t b x) / D.V ι
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def draw (y : Tile ι) {u : K} (hu : ‖u‖ ≤ D.L) := L.second (B.ready y) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_nn (y a : Tile ι) : 0 ≤ B.weight y a := L.energy_nn _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_budget (y : Tile ι) (F : Finset (Tile ι)) : ∑ a ∈ F, B.weight y a ^ 4 ≤ 1 :=
  L.energy_budget _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_le (y a : Tile ι) : B.weight y a ≤ 1 := by
  have he := B.weight_budget y {a}
  rw [Finset.sum_singleton] at he
  exact le_of_not_gt fun hh => he.not_gt (one_lt_pow₀ hh (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ref_nn (t : K) (b : Row K) (y x : Tile ι) : 0 ≤ B.refWt t b y x :=
  div_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (B.nn y t) (L.density_nn _ _ _ _ _)))
    (D.Vp ι).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem draw_mem {y a : Tile ι} {u : K} {hu : ‖u‖ ≤ D.L}
    (ha : a ∈ (B.draw y hu).space) : a ∈ tileCube ι D.U :=
  (Finset.mem_filter.mp ha).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem step {v a f : Tile ι} {t u : K} (ht : Coded D t u)
    (hv : v ∈ tileCube ι D.R) (ha : a ∈ (B.draw (f+v) ht.rep).space)
    (hp : 0 < B.cost (f+v) t)
    {b : Row K} (hb : ‖L.off t b f‖ ≤ D.S*exp (-500*D.k)) :
    L.plausible D t b (f+v) (f+a) ∧
      exp (B.earn (f+v) t) / D.V ι * (B.draw (f+v) ht.rep).wt a^2 ≤
        B.refWt t b (f+v) (f+a) * (B.weight (f+v) a^3)^2 := by
  refine ⟨ChartGrid.plausible_of_noise (B.ready _) ht ha hb hv,?_⟩
  have he := mul_le_mul_of_nonneg_left (ChartGrid.pulse_estimate (B.ready _) ht ha hb)
    (div_pos hp (D.Vp ι)).le
  rw [earn,exp_add,exp_log hp,refWt,weight,draw]
  exact le_trans (le_of_eq (by ring : _ = _ / _ * (_ * _))) (he.trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exists_good {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c)
    (hA : A.Fits D.L) {p : Law Ω} {X : Ω → Tile ι} {s : Ω → K}
    (h : ∀ x ∈ p.space, L.Regular D (s x)) :
    ∃ B : Ticket L D, (∀ x ∈ p.space, 0 < B.cost (X x) (s x)) ∧
      c ≤ p.ent X/2 + p.avg (fun x => B.earn (X x) (s x)) + D.W/D.L +
        p.info (fun x => (X x).1) (fun x => (X x).2) := by
  let F := L.data D p X s
  obtain ⟨G,hG,hi⟩ := L.gain D (y:=X) h hg
  exact ⟨⟨G,fun y => ⟨A,hG y,hA⟩,F.cost,F.cost_nn,F.cost_budget⟩,
    fun x hx => F.cost_pos (F.obs x hx),hi⟩

end Ticket

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω : Type} {L : ChartGrid K ι} {D : Widths}

namespace Ticket
variable (B : Ticket L D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grouped (t : K) (b : Row K) (F : Finset (Tile ι)) :
    ∑ y ∈ F, B.cost y t * volume.real (L.sectionAt D t b (L.key D.T y t)) ≤
      exp D.δ * D.V ι := by
  let k := fun y => L.key D.T y t
  let J := F.image k
  have hm : ∀ y ∈ F, k y ∈ J := fun y hy => Finset.mem_image_of_mem k hy
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply le_trans _ (L.section_sum D t b J)
  apply Finset.sum_le_sum
  intro j _
  have hh (y) (hy : y ∈ F.filter (fun y => k y = j)) : L.key D.T y t = j :=
    (Finset.mem_filter.mp hy).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (B.budget t j _ hh) measureReal_nonneg)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y hy => by rw [hh _ hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coverage {t : K} (ht : ‖t‖ ≤ D.L) (b : Row K)
    (Y : Finset (Tile ι)) (X : Tile ι → Finset (Tile ι))
    (hp : ∀ y ∈ Y, ∀ x ∈ X y, L.plausible D t b y x) :
    ∑ y ∈ Y, ∑ x ∈ X y, B.refWt t b y x ≤ exp (19*D.δ) := by
  have hs (y) (hy : y ∈ Y) :
      ∑ x ∈ X y, B.refWt t b y x ≤
        (exp (18*D.δ)/D.V ι) * (B.cost y t * volume.real (L.sectionAt D t b (L.key D.T y t))) := by
    simp only [refWt,← Finset.sum_div,← Finset.mul_sum]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ChartGrid.slice_bound (B.ready _) ht (X y) (hp y hy))
        (B.nn y t)) (exp_pos _).le) (D.Vp ι).le)
    rw [show 18*D.δ = 12*D.δ+6*D.δ by ring,exp_add]
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (B.grouped t b Y)
    (div_pos (exp_pos _) (D.Vp ι)).le)
  have hv := D.Vp ι
  rw [show 19*D.δ = 18*D.δ+D.δ by ring,exp_add]
  exact le_of_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reference_sum {t : K} (ht : ‖t‖ ≤ D.L) (b : Row K)
    (F : Finset (Tile ι × Tile ι)) (hp : ∀ z ∈ F, L.plausible D t b z.1 z.2) :
    ∑ z ∈ F, B.refWt t b z.1 z.2 ≤ exp (19*D.δ) := by
  let Y := F.image Prod.fst
  let Z := fun y => F.filter (fun z => z.1 = y)
  let X := fun y => (Z y).image Prod.snd
  have hh (y) (_ : y ∈ Y) (x) (hx : x ∈ X y) : L.plausible D t b y x := by
    obtain ⟨⟨y',x'⟩,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
    rw [← he]
    exact hp _ hz'
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem Prod.fst hz)]
  apply le_trans _ (B.coverage ht b Y X hh)
  apply Finset.sum_le_sum
  intro y _
  have hi : InjOn Prod.snd (Z y : Set (Tile ι × Tile ι)) := by
    intro x hx z hz he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm) he
  rw [show X y = _ from rfl,Finset.sum_image hi]
  exact Finset.sum_le_sum fun z hz => by rw [(Finset.mem_filter.mp hz).2]

end Ticket

end Erdos89.Pencil

end
end


/- ProductChannel -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem path_sum [Fintype γ] [DecidableEq α] (F : Finset Ω) (o : γ → ℕ)
    (c : γ → Ω → α) (g : Ω → γ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ z ∈ F, ∀ w ∈ F, (∀ i, c i z = c i w) → z = w)
    (hs : ∀ (i : γ) (z : Ω), z ∈ F → ∀ E : Finset Ω, E ⊆ F →
      (∀ w ∈ E, ∀ j, o j < o i → c j w = c j z) →
      ∃ f : α → ℝ, (∀ w ∈ E, g w i = f (c i w)) ∧
        (∀ x ∈ E.image (c i), 0 ≤ f x) ∧ ∑ x ∈ E.image (c i), f x ≤ B) :
    ∑ z ∈ F, ∏ i, g z i ≤ B^Fintype.card γ := by
  suffices h : ∀ (s : Finset γ) (E : Finset Ω), E ⊆ F →
      (∀ z ∈ E, ∀ w ∈ E, ∀ j ∉ s, c j z = c j w) →
      ∑ z ∈ E, ∏ i ∈ s, g z i ≤ B^s.card by
    exact h Finset.univ F (Finset.Subset.refl _)
      (fun _ _ _ _ _ h => False.elim (h (Finset.mem_univ _)))
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro E hE h
    rcases s.eq_empty_or_nonempty with rfl|hne
    · have hc : E.card ≤ 1 := Finset.card_le_one.mpr (fun z hz w hw =>
        hi _ (hE hz) _ (hE hw) (fun j => h z hz w hw j (Finset.notMem_empty _)))
      simpa using (show (E.card:ℝ) ≤ 1 by exact_mod_cast hc)
    rcases E.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · rw [Finset.sum_empty]; exact pow_nonneg hB _
    obtain ⟨i,his,ho⟩ := Finset.exists_min_image s o hne
    obtain ⟨f,hf,hf₀,hf₁⟩ := hs i z (hE hz) E hE (fun w hw j hj =>
      h w hw z hz j (fun hm => (ho j hm).not_gt hj))
    have hm (w) (hw : w ∈ E) := Finset.mem_image_of_mem (c i) hw
    rw [← Finset.sum_fiberwise_of_maps_to hm,← Finset.card_erase_add_one his,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right hf₁ (pow_nonneg hB _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    let X := E.filter (fun w => c i w = x)
    have hw : X ⊆ E := Finset.filter_subset _ _
    have h' := ih _ (Finset.erase_ssubset his) X (hw.trans hE) (by
      intro u hu v hv j hj
      by_cases he : j = i
      · subst j; exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      exact h _ (hw hu) _ (hw hv) j (fun hj' => hj (Finset.mem_erase.mpr ⟨he,hj'⟩)))
    apply le_trans _ (mul_le_mul_of_nonneg_left h' (hf₀ _ hx))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw'
    rw [← Finset.mul_prod_erase _ _ his,hf w (hw hw'),(Finset.mem_filter.mp hw').2]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Panel (γ ι : Type) := γ → Tile ι
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Stream (γ ι : Type) := γ → Index ι
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Output (γ ι : Type) := Panel γ ι × Panel γ ι

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sideA (x : Panel γ ι) : Stream γ ι := fun i => (x i).1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sideB (x : Panel γ ι) : Stream γ ι := fun i => (x i).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pick (i : γ) (z : Output γ ι) : Tile ι × Tile ι := (z.1 i,z.2 i)

omit [Fintype γ] [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pick_inj {z w : Output γ ι} (h : ∀ i, pick i z = pick i w) : z = w :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))

omit [Fintype γ] [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sides_inj {x y : Panel γ ι} (h₁ : sideA x = sideA y) (h₂ : sideB x = sideB y) :
    x = y := funext (fun i => Prod.ext (congrFun h₁ i) (congrFun h₂ i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lawPi (p : γ → Law α) : Law (γ → α) where
  space := Fintype.piFinset fun i => (p i).space
  wt z := ∏ i, (p i).wt (z i)
  pos _ hz := Finset.prod_pos fun i _ => (p i).pos _ (Fintype.mem_piFinset.mp hz i)
  total := by
    rw [← Finset.prod_univ_sum (fun i => (p i).space) (fun i => (p i).wt)]
    simp [Law.total]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lawPi_mem {p : γ → Law α} {z : γ → α} :
    z ∈ (lawPi p).space ↔ ∀ i, z i ∈ (p i).space :=
  Fintype.mem_piFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def panels (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) : Finset (Panel γ ι) :=
  Fintype.piFinset fun _ => tileCube ι m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def streams (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) : Finset (Stream γ ι) :=
  Fintype.piFinset fun _ => signedCube ι m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem panels_ne (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) : (panels γ ι m).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ =>
    (signedCube_ne ι m).product (signedCube_ne ι m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem panels_card (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) :
    (panels γ ι m).card = (tileCube ι m).card ^ Fintype.card γ := by
  simp [panels,Fintype.card_piFinset]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem streams_card (γ ι : Type) [Fintype γ] [Fintype ι] (m : ℕ) :
    (panels γ ι m).card = (streams γ ι m).card ^ 2 := by
  simp [panels_card,streams,tileCube,Fintype.card_piFinset,mul_pow,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_panels {y : Panel γ ι} {m : ℕ} :
    y ∈ panels γ ι m ↔ ∀ i, y i ∈ tileCube ι m := Fintype.mem_piFinset

namespace Widths

variable (D : Widths)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def firstLaw (γ ι : Type) [Fintype γ] [Fintype ι] : Law (Panel γ ι) :=
  Law.uniform _ (panels_ne γ ι D.R)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem first_mem {v : Panel γ ι} : v ∈ (D.firstLaw γ ι).space ↔
    ∀ i, v i ∈ tileCube ι D.R := mem_panels

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem entropy (γ ι : Type) [Fintype γ] [Fintype ι] :
    (D.firstLaw γ ι).ent id = Fintype.card γ * log (D.V ι) := by
  rw [firstLaw,Law.ent_uniform,panels_card,Nat.cast_pow,log_pow,V]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ent_sides (γ ι : Type) [Fintype γ] [Fintype ι] :
    (D.firstLaw γ ι).ent id = 2 * log (streams γ ι D.R).card := by
  rw [firstLaw,Law.ent_uniform,streams_card,Nat.cast_pow,log_pow,Nat.cast_ofNat]

end Widths

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {β : Type}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem noise_info (D : Widths) (p : Law Ω)
    (F : Ω → Panel γ ι) (X : Ω → α) (Y : Ω → β)
    (hl : p.Determines X (sideA ∘ F)) (hr : p.Determines Y (sideB ∘ F)) :
    (first p (D.firstLaw γ ι)).info (sideA ∘ y F) (sideB ∘ y F) ≤ p.info X Y := by
  let v := D.firstLaw γ ι
  let q := first p v
  let a : Ω × Panel γ ι → Stream γ ι := fun z => sideA z.2
  let b : Ω × Panel γ ι → Stream γ ι := fun z => sideB z.2
  let l := joint a (fun z => X z.1)
  let r := joint b (fun z => Y z.1)
  have h₁ : q.Determines l (sideA ∘ y F) := by
    intro z hz w hw he
    obtain ⟨ha,he'⟩ := Prod.mk.inj he
    have hx := hl z.1 ((mem_first p v).mp hz).1 w.1 ((mem_first p v).mp hw).1 he'
    change sideA (F z.1) + a z = sideA (F w.1) + a w
    exact congrArg₂ (· + ·) hx ha
  have h₂ : q.Determines r (sideB ∘ y F) := by
    intro z hz w hw he
    obtain ⟨hb,he'⟩ := Prod.mk.inj he
    have hx := hr z.1 ((mem_first p v).mp hz).1 w.1 ((mem_first p v).mp hw).1 he'
    change sideB (F z.1) + b z = sideB (F w.1) + b w
    exact congrArg₂ (· + ·) hx hb
  apply le_trans (q.info_mono h₁ h₂)
  have hs (z) (hz : z ∈ q.space) (i : γ) :=
    Finset.mem_product.mp ((D.first_mem.mp ((mem_first p v).mp hz).2) i)
  have ha : q.ent a ≤ log (streams γ ι D.R).card :=
    q.ent_upper (fun z hz => Fintype.mem_piFinset.mpr fun i => (hs z hz i).1)
  have hb : q.ent b ≤ log (streams γ ι D.R).card :=
    q.ent_upper (fun z hz => Fintype.mem_piFinset.mpr fun i => (hs z hz i).2)
  have hl' : q.ent l ≤ q.ent a + p.ent X :=
    (q.subadd _ _).trans_eq (congrArg _ (ent_first p v X))
  have hr' : q.ent r ≤ q.ent b + p.ent Y :=
    (q.subadd _ _).trans_eq (congrArg _ (ent_first p v Y))
  have he : q.ent (joint l r) = p.ent (joint X Y) + v.ent id := by
    have h := p.entropy_kernel (r:=fun _ => v) (fun _ => v) (joint X Y) (fun _ _ => rfl)
    rw [p.avg_const] at h
    apply Eq.trans _ h
    apply q.ent_congr
    intro z _ w _
    simp only [joint,l,r,a,b,Prod.mk.injEq]
    exact ⟨fun ⟨⟨ha,hx⟩,hb,hy⟩ => ⟨sides_inj ha hb,hx,hy⟩,
      fun ⟨hv,hx,hy⟩ => ⟨⟨congrArg _ hv,hx⟩,congrArg _ hv,hy⟩⟩
  rw [info,info,he,show v.ent id = _ from D.ent_sides γ ι]
  linarith only [hl',hr',ha,hb]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {β : Type} (p : Law Ω) (o : γ → ℕ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def before [Zero α] (i : γ) (z : γ → α) : γ → α :=
  fun j => if o j < o i then z j else 0

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem before_eq [Zero α] {z w : γ → α} {i : γ} :
    before o i z = before o i w ↔ ∀ j, o j < o i → z j = w j := by
  constructor
  · intro h j hj
    simpa [before,hj] using congrFun h j
  intro h
  ext1 j
  unfold before
  split
  · apply h; assumption
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem entropy_chain [Zero α] (ho : Function.Injective o) (Z : Ω → γ → α) :
    ∑ i, p.cond (fun z => Z z i) (before o i ∘ Z) = p.ent Z := by
  let showAt := fun (s : Finset γ) (z : Ω) (i : γ) => if i ∈ s then Z z i else 0
  suffices h : ∀ s : Finset γ, (∀ i ∈ s, ∀ j, o j < o i → j ∈ s) →
      ∑ i ∈ s, p.cond (fun z => Z z i) (before o i ∘ Z) = p.ent (showAt s) by
    simpa only [showAt,Finset.mem_univ,if_true] using h Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp only [Finset.sum_empty,showAt,Finset.notMem_empty,if_false,p.ent_const]
    obtain ⟨i,hi,hm⟩ := s.exists_max_image o hne
    have h' (j) : j ∈ s.erase i ↔ o j < o i := by
      rw [Finset.mem_erase]
      exact ⟨fun ⟨hn,hj⟩ => lt_of_le_of_ne (hm _ hj) (fun h => hn (ho h)),
        fun h => ⟨by rintro rfl; exact lt_irrefl _ h,hs _ hi _ h⟩⟩
    have he : showAt (s.erase i) = before o i ∘ Z := by
      funext z j
      simp only [showAt,before,Function.comp_apply,h']
    rw [← Finset.sum_erase_add _ _ hi,ih _ (Finset.erase_ssubset hi)
      (fun j hj k hk => (h' _).mpr (hk.trans ((h' _).mp hj))),he,← p.chain]
    apply p.ent_congr
    intro z _ w _
    simp only [joint,Prod.mk.injEq,Function.comp_apply,before_eq]
    constructor
    · rintro ⟨ei,e⟩
      ext1 j
      unfold showAt
      split
      · by_cases hji : j = i
        · subst j; exact ei
        exact e j ((h' j).mp (Finset.mem_erase.mpr ⟨hji,by assumption⟩))
      rfl
    intro e
    exact ⟨by simpa [showAt,hi] using congrFun e i,fun j hj => by
      simpa [showAt,hs i hi j hj] using congrFun e j⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem side_entropy [Zero α] [Zero β] (ho : Function.Injective o) (Z : Ω → γ → α)
    (a : α → β) :
    ∑ i, p.cond (fun z => a (Z z i)) (before o i ∘ Z) ≤ p.ent (fun z i => a (Z z i)) := by
  rw [← entropy_chain p o ho (fun z i => a (Z z i))]
  apply Finset.sum_le_sum
  intro i _
  apply p.cond_mono
  intro z _ w _ h
  exact (before_eq o).mpr fun j hj => congrArg a ((before_eq o).mp h j hj)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

structure Policy (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ) where
  table : γ → Panel γ ι → Ticket L D

namespace Policy

variable (B : Policy L D o)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def get (i : γ) (z : Panel γ ι) := B.table i (before o i z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def total (z : Panel γ ι) (t : γ → K) := ∑ i, (B.get i z).earn (z i) (t i)

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem get_eq {z w : Panel γ ι} {i : γ} (h : ∀ j, o j < o i → z j = w j) :
    B.get i z = B.get i w := by rw [get,get,(before_eq o).mpr h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem one_step {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L)
    {p : Law Ω} {s : Ω → K} (hr : ∀ x ∈ p.space, L.Regular D (s x))
    (X : Ω → Tile ι) (Y : Ω → α) :
    ∃ T : α → Ticket L D,
      (∀ x ∈ p.space, 0 < (T (Y x)).cost (X x) (s x)) ∧
      c ≤ p.cond X Y/2 + p.avg (fun x => (T (Y x)).earn (X x) (s x)) + D.W/D.L +
        (p.cond (fun x => (X x).1) Y + p.cond (fun x => (X x).2) Y - p.cond X Y) := by
  have hsub (j : α) : (p.given Y j).space ⊆ p.space := by
    by_cases hj : j ∈ p.values Y
    · rw [p.given_space hj]
      exact Finset.filter_subset _ _
    simp [Law.given,hj]
  choose T ht h using fun j => Ticket.exists_good hg hA (p:=p.given Y j) (X:=X)
    (fun x hx => hr x (hsub j hx))
  refine ⟨T,fun x hx => ht _ x ?_,?_⟩
  · rw [p.given_space (p.val_mem Y hx)]
    exact p.fiber_mem _ hx
  have hu := (p.marginal Y).le_avg (fun j _ => h j)
  simp only [info,Law.avg_add,Law.avg_sub,Law.avg_div,Law.avg_const,p.entropy_given] at hu
  exact le_trans hu (by
    rw [p.avg_given]
    exact le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem choose {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L)
    {p : Law Ω} {s : Ω → γ → K} (hr : ∀ x ∈ p.space, ∀ i, L.Regular D (s x i))
    (ho : Function.Injective o) (X : Ω → Panel γ ι) :
    ∃ B : Policy L D o,
      (∀ x ∈ p.space, ∀ i, 0 < (B.get i (X x)).cost (X x i) (s x i)) ∧
      Fintype.card γ * c ≤ p.ent X/2 + p.avg (fun x => B.total (X x) (s x)) +
        Fintype.card γ * (D.W/D.L) + p.info (sideA ∘ X) (sideB ∘ X) := by
  choose T ht h using fun i => one_step hg hA (p:=p) (fun x hx => hr x hx i)
    (fun x => X x i) (before o i ∘ X)
  refine ⟨⟨T⟩,fun x hx i => ht i x hx,?_⟩
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_div,entropy_chain p o ho X] at hu
  have h₁ := side_entropy p o ho X Prod.fst
  have h₂ := side_entropy p o ho X Prod.snd
  apply hu.trans
  rw [info]
  have hm : joint (sideA ∘ X) (sideB ∘ X) = fun z => (sideA (X z),sideB (X z)) := rfl
  have he : p.ent (joint (sideA ∘ X) (sideB ∘ X)) = p.ent X := by
    apply p.ent_congr
    intro x _ y _
    rw [hm,Prod.mk.injEq]
    exact ⟨fun ⟨a,b⟩ => sides_inj a b,fun h' => by rw [h']; simp⟩
  simp only [total,Law.avg_sum,get,Function.comp_apply,he]
  exact add_le_add le_rfl (sub_le_sub (add_le_add h₁ h₂) le_rfl)

end Policy

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

namespace Policy
variable (B : Policy L D o)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def law {u : γ → K} (hu : ∀ i, ‖u i‖ ≤ D.L) (z : Panel γ ι) : Law (Panel γ ι) :=
  lawPi fun i => (B.get i z).draw (z i) (hu i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def intensity (z : Output γ ι) (f : Panel γ ι) :=
  ∏ i, (B.get i z.1).weight (z.1 i) (z.2 i - f i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def response (t : γ → K) (b : γ → Panel γ ι → Row K) (z : Output γ ι) :=
  ∏ i, (B.get i z.1).refWt (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Possible (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ)
    (t : γ → K) (b : γ → Panel γ ι → Row K) (z : Output γ ι) :=
  ∀ i, L.plausible D (t i) (b i (before o i z.1)) (z.1 i) (z.2 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem intensity_nn (z : Output γ ι) (f : Panel γ ι) : 0 ≤ B.intensity z f :=
  Finset.prod_nonneg fun i _ => (B.get i _).weight_nn _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem intensity_le (z : Output γ ι) (f : Panel γ ι) : B.intensity z f ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (B.get i _).weight_nn _ _)
    (fun i _ => (B.get i _).weight_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem response_nn (t : γ → K) (b : γ → Panel γ ι → Row K) (z : Output γ ι) :
    0 ≤ B.response t b z := Finset.prod_nonneg fun i _ => (B.get i _).ref_nn _ _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem response_budget {t : γ → K} (ht : ∀ i, ‖t i‖ ≤ D.L) (b : γ → Panel γ ι → Row K)
    (F : Finset (Output γ ι)) (h : ∀ z ∈ F, Possible L D o t b z) :
    ∑ z ∈ F, B.response t b z ≤ exp (Fintype.card γ * (19*D.δ)) := by
  rw [exp_nat_mul]
  unfold response
  apply path_sum F o pick _ (exp_pos _).le (fun _ _ _ _ he => pick_inj he)
  intro i z _ E hE hp
  let f := fun w : Tile ι × Tile ι =>
    (B.get i z.1).refWt (t i) (b i (before o i z.1)) w.1 w.2
  have he (w) (hw : w ∈ E) : before o i w.1 = before o i z.1 :=
    (before_eq o).mpr (fun j hj => congrArg Prod.fst (hp w hw j hj))
  refine ⟨f,?_,fun _ _ => (B.get i z.1).ref_nn _ _ _ _,?_⟩
  · intro w hw
    simp only [f,pick,get,he w hw]
  apply (B.get i z.1).reference_sum (ht i) _
  intro x hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  rw [← he w hw]
  exact h w (hE hw) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem draw_bound {u : γ → K} {hu : ∀ i, ‖u i‖ ≤ D.L} {z a : Panel γ ι}
    (h : a ∈ (B.law hu z).space) : a ∈ panels γ ι D.U :=
  mem_panels.mpr fun i => (B.get i z).draw_mem (lawPi_mem.mp h i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem product_step {v a f : Panel γ ι} {t u : γ → K} (h : ∀ i, Coded D (t i) (u i))
    (hv : v ∈ (D.firstLaw γ ι).space)
    (ha : a ∈ (B.law (fun i => (h i).rep) (f+v)).space)
    (hp : ∀ i, 0 < (B.get i (f+v)).cost ((f+v) i) (t i))
    (b : γ → Panel γ ι → Row K)
    (hb : ∀ i, ‖L.off (t i) (b i (before o i (f+v))) (f i)‖ ≤ D.S*exp (-500*D.k)) :
    Possible L D o t b (f+v,f+a) ∧
      exp (B.total (f+v) t - (D.firstLaw γ ι).ent id) *
        (B.law (fun i => (h i).rep) (f+v)).wt a ^ 2 ≤
        B.response t b (f+v,f+a) * (B.intensity (f+v,f+a) f ^ 3)^2 := by
  have hs (i) := (B.get i (f+v)).step (h i) (D.first_mem.mp hv i)
    (lawPi_mem.mp ha i) (hp i) (hb i)
  refine ⟨fun i => (hs i).1,?_⟩
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => mul_nonneg (div_pos (exp_pos _) (D.Vp ι)).le (sq_nonneg _))
    (fun i _ => (hs i).2)
  simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Finset.prod_pow] at hh
  simp only [Widths.entropy,exp_sub,exp_nat_mul,exp_log (D.Vp ι),total,exp_sum,
    law,lawPi,response,intensity,Pi.add_apply,add_sub_cancel_left]
  exact hh

end Policy

end Erdos89.Pencil

end
end
