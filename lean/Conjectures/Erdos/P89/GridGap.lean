import Mathlib
import Conjectures.Erdos.P89.EndpointCells

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- GridGap -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Coord (ι : Type) := ι → ℝ
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Index (ι : Type) := ι → ℤ
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Tile (ι : Type) := Index ι × Index ι
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Block (ι : Type) := Coord ι × Coord ι

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def value (a : Index ι) : Coord ι := fun i => a i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def point (u : Tile ι) : Block ι := (value u.1,value u.2)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem value_sub (a b : Index ι) : value (a-b) = value a - value b := by
  ext i; simp [value]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem value_add (a b : Index ι) : value (a+b) = value a + value b := by
  ext i; simp [value]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem point_sub (a b : Tile ι) : point (a-b) = point a - point b := by
  simp only [point,Prod.fst_sub,Prod.snd_sub,value_sub,Prod.mk_sub_mk]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem point_add (a b : Tile ι) : point (a+b) = point a + point b := by
  simp only [point,Prod.fst_add,Prod.snd_add,value_add,Prod.mk_add_mk]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def voxel (a : Index ι) : Set (Coord ι) :=
  Set.univ.pi (fun i => Set.Ico (value a i) (value a i + 1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem voxel_meas (a : Index ι) : MeasurableSet (voxel a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem voxel_vol (a : Index ι) : volume (voxel a) = 1 := by
  simp [voxel,Real.volume_pi_Ico]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem voxel_close {x : Coord ι} {a : Index ι} (h : x ∈ voxel a) :
    ‖x-value a‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi := Set.mem_univ_pi.mp h i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [hi.1],by linarith [hi.2]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cellId (x : Coord ι) : Index ι := fun i => ⌊x i⌋

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem voxel_index (x : Coord ι) : x ∈ voxel (cellId x) :=
  Set.mem_univ_pi.mpr fun _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem index_of_voxel {x : Coord ι} {a : Index ι} (h : x ∈ voxel a) :
    cellId x = a :=
  funext fun i => Int.floor_eq_iff.mpr (Set.mem_univ_pi.mp h i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def signedCube (ι : Type) [Fintype ι] (m : ℕ) : Finset (Index ι) :=
  Finset.Icc (fun _ => -(m:ℤ)) (fun _ => (m:ℤ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tileCube (ι : Type) [Fintype ι] (m : ℕ) : Finset (Tile ι) :=
  signedCube ι m ×ˢ signedCube ι m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_signedCube {a : Index ι} {m : ℕ} :
    a ∈ signedCube ι m ↔ ‖value a‖ ≤ m := by
  rw [signedCube,Finset.mem_Icc,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  simp only [Pi.le_def,Real.norm_eq_abs,abs_le,value,forall_and]
  norm_cast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_tileCube {x : Tile ι} {m : ℕ} :
    x ∈ tileCube ι m ↔ ‖point x‖ ≤ m := by
  rw [tileCube,Finset.mem_product,mem_signedCube,mem_signedCube,point,Prod.norm_def,max_le_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem signedCube_card (ι : Type) [Fintype ι] (m : ℕ) :
    ((signedCube ι m).card:ℝ) = (2*(m:ℝ)+1)^Fintype.card ι := by
  have he : ((m:ℤ)+1 + (m:ℤ)).toNat = 2*m+1 := by omega
  simp [signedCube,Pi.card_Icc,Int.card_Icc,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tileCube_card (ι : Type) [Fintype ι] (m : ℕ) :
    ((tileCube ι m).card:ℝ) = ((2*(m:ℝ)+1)^Fintype.card ι)^2 := by
  rw [tileCube,Finset.card_product,Nat.cast_mul,signedCube_card,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem signedCube_ne (ι : Type) [Fintype ι] (m : ℕ) : (signedCube ι m).Nonempty :=
  ⟨0,mem_signedCube.mpr (by rw [show value (0:Index ι) = 0 by ext i; simp [value],norm_zero]; positivity)⟩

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

structure ChartGrid (K ι : Type) [RCLike K] [Fintype ι] where
  axes : Coord ι ≃ₗ[ℝ] Row K
  frame : Block ι ≃ₗ[ℝ] Mat K
  avol : MeasurePreserving axes
  fvol : MeasurePreserving frame
  aup : ∀ x, ‖axes x‖ ≤ 100*‖x‖
  alo : ∀ x, ‖axes.symm x‖ ≤ 100*‖x‖
  fup : ∀ x, ‖frame x‖ ≤ 100*‖x‖
  flo : ∀ x, ‖frame.symm x‖ ≤ 100*‖x‖
  size : Fintype.card ι ≤ 4

namespace ChartGrid

variable (L : ChartGrid K ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avol' : MeasurePreserving L.axes.symm :=
  MeasurePreserving.symm L.axes.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.avol

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fvol' : MeasurePreserving L.frame.symm :=
  MeasurePreserving.symm L.frame.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.fvol

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cells : Cells (Tile ι) K where
  box y := L.frame.symm ⁻¹' (voxel y.1 ×ˢ voxel y.2)
  meas y := ((voxel_meas _).prod (voxel_meas _)).preimage L.fvol'.measurable
  unit y := by
    rw [L.fvol'.measure_preimage ((voxel_meas _).prod (voxel_meas _)).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod,voxel_vol,voxel_vol,one_mul]
  disjoint := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro p hp hp'
    exact hyz (Prod.ext ((index_of_voxel hp.1).symm.trans (index_of_voxel hp'.1))
      ((index_of_voxel hp.2).symm.trans (index_of_voxel hp'.2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def atPoint (z : Mat K) : Tile ι := (cellId (L.frame.symm z).1, cellId (L.frame.symm z).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem covers (z : Mat K) : z ∈ L.cells.box (L.atPoint z) :=
  ⟨voxel_index _,voxel_index _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def center (y : Tile ι) : Mat K := L.frame (point y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem center_add (x y : Tile ι) : L.center (x+y) = L.center x + L.center y := by
  rw [center,point_add,map_add]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem center_sub (x y : Tile ι) : L.center (x-y) = L.center x - L.center y := by
  rw [center,point_sub,map_sub]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem from_center (y : Tile ι) : L.frame.symm (L.center y) = point y :=
  L.frame.symm_apply_apply _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box_near {z : Mat K} {y : Tile ι} (hz : z ∈ L.cells.box y) :
    ‖L.frame.symm z - point y‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨voxel_close hz.1,voxel_close hz.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem near_center {z : Mat K} {y : Tile ι} (hz : z ∈ L.cells.box y) :
    ‖z - L.center y‖ ≤ 100 := by
  have h := (L.fup _).trans (mul_le_mul_of_nonneg_left (L.box_near hz) (by norm_num))
  rwa [map_sub,L.frame.apply_symm_apply,mul_one] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def left : Mat K →ₗ[ℝ] Row K :=
  L.axes.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp L.frame.symm.toLinearMap)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def right : Mat K →ₗ[ℝ] Row K :=
  L.axes.toLinearMap.comp ((LinearMap.snd ℝ _ _).comp L.frame.symm.toLinearMap)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem endpoints : L.cells.Endpoints L.left L.right := by
  let M : Index ι → Measure (Row K) := fun i => (volume.restrict (voxel i)).map L.axes
  have hm (i : Index ι) : IsProbabilityMeasure (M i) := by
    constructor
    rw [show M i = _ from rfl,Measure.map_apply L.avol.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,voxel_vol]
  refine ⟨?_,?_,M,M,hm,hm,?_⟩
  · intro z
    refine ⟨L.frame (L.axes.symm z,0),?_⟩
    change L.axes (L.frame.symm _).1 = _
    rw [L.frame.symm_apply_apply,L.axes.apply_symm_apply]
  · intro z
    refine ⟨L.frame (0,L.axes.symm z),?_⟩
    change L.axes (L.frame.symm _).2 = _
    rw [L.frame.symm_apply_apply,L.axes.apply_symm_apply]
  intro y
  have h : (volume.restrict (L.cells.box y)).map L.frame.symm =
      volume.restrict (voxel y.1 ×ˢ voxel y.2) :=
    (L.fvol'.restrict_preimage ((voxel_meas _).prod (voxel_meas _))).map_eq
  change _ = ((volume.restrict _).map L.axes).prod ((volume.restrict _).map L.axes)
  rw [Measure.map_prod_map _ _ L.avol.measurable L.avol.measurable,
    Measure.prod_restrict,← Measure.volume_eq_prod,← h,
    Measure.map_map (L.avol.measurable.prodMap L.avol.measurable) L.fvol'.measurable]
  rfl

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normal_bound (t : K) (z : Mat K) : ‖normal t z‖ ≤ (1+‖t‖)*‖z‖ := by
  change ‖z.2 - t • z.1‖ ≤ _
  rw [add_mul,one_mul]
  exact (norm_sub_le _ _).trans <| add_le_add (norm_snd_le _)
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _)))

namespace ChartGrid

variable (L : ChartGrid K ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cube (r : ℝ) := L.frame.symm ⁻¹' Metric.closedBall 0 r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_cube {z : Mat K} {r : ℝ} : z ∈ L.cube r ↔ ‖L.frame.symm z‖ ≤ r := by
  rw [cube,mem_preimage,mem_closedBall,dist_zero_right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cube_meas (r : ℝ) : MeasurableSet (L.cube r) :=
  measurableSet_closedBall.preimage L.fvol'.measurable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cube_vol {r : ℝ} (hr : 0 ≤ r) :
    volume (L.cube r) = ENNReal.ofReal (((2*r)^Fintype.card ι)^2) := by
  rw [cube,L.fvol'.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    show (0:Block ι) = (0,0) from rfl,← closedBall_prod_same,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_pi_closedBall _ hr,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (2*r)^Fintype.card ι),sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bin (T d : ℝ) (j : Index ι) : Set (Row K) :=
  L.axes.symm ⁻¹' univ.pi (fun i => Ico (T * value j i - d) (T * (value j i + 1) + d))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_meas (T d : ℝ) (j : Index ι) : MeasurableSet (L.bin T d j) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage L.avol'.measurable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_vol {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (j : Index ι) :
    volume (L.bin T d j) = ENNReal.ofReal ((T+2*d)^Fintype.card ι) := by
  rw [bin,L.avol'.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico,ENNReal.ofReal_pow (by positivity : 0 ≤ T+2*d)]
  simp_rw [show ∀ x : ℝ, T * (x+1)+d-(T*x-d) = T+2*d by intro x; ring]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def number (T : ℝ) (x : Row K) : Index ι := cellId (T⁻¹ • L.axes.symm x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_bin {x : Row K} {T : ℝ} {j : Index ι} (hT : 0 < T) :
    x ∈ L.bin T 0 j ↔ L.number T x = j := by
  have he : x ∈ L.bin T 0 j ↔ T⁻¹ • L.axes.symm x ∈ voxel j := by
    rw [bin,mem_preimage,voxel,Set.mem_univ_pi,Set.mem_univ_pi]
    simp only [mem_Ico,sub_zero,add_zero,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hT,
      inv_mul_lt_iff₀ hT]
  rw [he]
  exact ⟨index_of_voxel, fun h => h ▸ voxel_index _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem same_bin {x y : Row K} {T : ℝ} (hT : 0 < T)
    (h : L.number T x = L.number T y) : ‖x-y‖ ≤ 100*T := by
  have hx := (L.mem_bin hT).mpr h
  have hy := (L.mem_bin hT (x:=y)).mpr rfl
  have hb : ‖L.axes.symm (x-y)‖ ≤ T := by
    rw [map_sub]
    apply (pi_norm_le_iff_of_nonneg hT.le).mpr
    intro i
    have hi := Set.mem_univ_pi.mp hx i
    have hj := Set.mem_univ_pi.mp hy i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  exact (L.axes.apply_symm_apply (x-y)) ▸
    ((L.aup _).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem larger_bin {x y : Row K} {T d : ℝ} (hT : 0 < T)
    (h : 100*‖x-y‖ ≤ d) : x ∈ L.bin T d (L.number T y) := by
  have hy := (L.mem_bin hT (x:=y)).mpr rfl
  have ha := (L.alo _).trans h
  rw [map_sub] at ha
  apply Set.mem_univ_pi.mpr
  intro i
  have hj := Set.mem_univ_pi.mp hy i
  have hi := (norm_le_pi_norm _ i).trans ha
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def key (T : ℝ) (y : Tile ι) (t : K) := L.number T (normal t (L.center y))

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

structure Widths where
  k : ℝ
  w : ℝ
  high : 100000 ≤ k
  wide : 10^8 * k ≤ w

namespace Widths

variable (D : Widths)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def δ := exp (-D.k)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def L := exp D.k
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def W := exp (D.k/2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def T := exp (D.w/16)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def S := exp (D.w/4)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def R := ⌈exp (D.w/2)⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def U := ⌈exp (D.w/3)⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def E := exp (2*D.w/5)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def d := exp (3*D.k)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def H (ι : Type) [Fintype ι] := (1+2*D.d/D.T)^Fintype.card ι
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def V (ι : Type) [Fintype ι] := ((tileCube ι D.R).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big : 1000 ≤ D.k := by linarith [D.high]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem kp : 0 < D.k := by linarith [D.high]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wp : 0 < D.w := by linarith [D.high,D.wide]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dp : 0 < D.δ := exp_pos _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dle : D.δ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr D.kp.le)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Lb : 100 ≤ D.L := by
  unfold L
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [D.high]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Wp : 0 < D.W := exp_pos _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tp : 0 < D.T := exp_pos _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Sp : 0 < D.S := exp_pos _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Hp (ι : Type) [Fintype ι] : 0 < D.H ι := by unfold H d T; positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Vp (ι : Type) [Fintype ι] : 0 < D.V ι := by rw [V,tileCube_card]; positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rlo : exp (D.w/2) ≤ D.R := Nat.le_ceil _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ulo : exp (D.w/3) ≤ D.U := Nat.le_ceil _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rhi : Cap D.R (D.w/2+1) := (Cap.unit _).ceil (by linarith [D.wp])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Uhi : Cap D.U (D.w/3+1) := (Cap.unit _).ceil (by linarith [D.wp])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rp : 0 < (D.R:ℝ) := (exp_pos _).trans_le D.Rlo
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Up : 0 < (D.U:ℝ) := (exp_pos _).trans_le D.Ulo

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_le {a : ℝ} (ha : 0 ≤ a) (ha' : 16*a ≤ D.δ)
    (hi : Fintype.card ι ≤ 4) :
    ((1+a)^Fintype.card ι)^2 ≤ exp (D.δ/2) := by
  have hb : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast hi
  rw [← pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) ((add_comm (1:ℝ) a).le.trans (add_one_le_exp a)) _)
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Hle (hi : Fintype.card ι ≤ 4) : (D.H ι)^2 ≤ 1+D.δ := by
  have hb : 16 * (2*D.d/D.T) ≤ D.δ := by
    unfold d T δ
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [D.wide,D.high]
  apply le_trans (D.ratio_le (by unfold d T; positivity) hb hi)
  apply le_trans (exp_bound_div_one_sub_of_interval
    (by linarith [D.dp]) (by linarith [D.dle]))
  rw [div_le_iff₀ (by linarith [D.dle])]
  nlinarith [D.dle,D.dp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem expand (hi : Fintype.card ι ≤ 4) :
    ((2*(D.R+D.E))^Fintype.card ι)^2 ≤ exp D.δ * D.V ι := by
  have hp := D.Rp
  have he : 16*(D.E/D.R) ≤ D.δ := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) D.Rlo) (by norm_num))
    unfold δ
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [D.wide,D.high]
  have h := D.ratio_le (by unfold E; positivity) he hi
  rw [V,tileCube_card,show 2*((D.R:ℝ)+D.E) = (1+D.E/D.R)*(2*D.R) by field_simp,
    mul_pow,mul_pow]
  exact mul_le_mul (h.trans (exp_le_exp.mpr (by linarith [D.dp])))
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) _)
    (by positivity) (exp_pos _).le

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
variable {Ω : Type}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths)

structure Regular (t : K) : Prop where
  norm : ‖t‖ ≤ D.L
  lower : ∀ v : Block ι, v.1 = 0 ∨ v.2 = 0 →
    ‖v‖ ≤ exp (D.k/100)*‖normal t (L.frame v)‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def data (p : Law Ω) (y : Ω → Tile ι) (t : Ω → K) :
    BinData Ω (Tile ι) K (Index ι) where
  p := p
  y := y
  t := t
  key := L.key D.T
  N := D.T^Fintype.card ι
  pos := pow_pos D.Tp _

variable {L D}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Regular.diam {t : K} (h : L.Regular D t) {x y : Tile ι}
    (he : L.key D.T x t = L.key D.T y t) (hf : x.1 = y.1 ∨ x.2 = y.2) :
    ‖point x - point y‖ ≤ exp (D.k/100)*(100*D.T) := by
  refine (h.lower _ ?_).trans ?_
  · rcases hf with hf|hf
    · left; simp [point,hf]
    · right; simp [point,hf]
  rw [map_sub,map_sub]
  exact mul_le_mul_of_nonneg_left (L.same_bin D.Tp he) (exp_pos _).le

variable (L D)

include L in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fiberSize {α : Type} (F : Finset α) (f : α → Index ι)
    (hi : Set.InjOn f (F:Set α))
    (hd : ∀ x ∈ F, ∀ y ∈ F, ‖value (f x) - value (f y)‖ ≤ exp (D.k/100)*(100*D.T)) :
    (F.card:ℝ) ≤ D.W * D.T^Fintype.card ι := by
  have ht := D.Tp
  have hw := D.Wp
  obtain h0|⟨y,hy⟩ := F.eq_empty_or_nonempty
  · simp only [h0,Finset.card_empty,Nat.cast_zero]; positivity
  let r := exp (D.k/100)*(100*D.T)
  have hr : 0 ≤ r := by unfold r; positivity
  have hc : F.card ≤ (signedCube ι ⌈r⌉₊).card := by
    apply Finset.card_le_card_of_injOn (fun x => f x-f y)
    · intro x hx
      apply mem_signedCube.mpr
      rw [value_sub]
      exact (hd x hx y hy).trans (Nat.le_ceil r)
    intro a ha b hb h
    exact hi ha hb (sub_left_inj.mp h)
  have h₁ : 2*(⌈r⌉₊:ℝ)+1 ≤ exp (D.k/10)*D.T := by
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one hr).le (by norm_num : (0:ℝ) ≤ 2)) 1)
    unfold r Widths.T
    rw [← exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    simp only [max_eq_left (show 0 ≤ D.k / 100 + (100 + D.w / 16) by linarith [D.kp,D.wp])]
    rw [max_eq_left (by linarith [D.kp,D.wp])]
    linarith [D.high]
  apply le_trans (Nat.cast_le.mpr hc)
  rw [signedCube_card]
  apply le_trans (pow_le_pow_left₀ (by positivity) h₁ _)
  rw [mul_pow,← exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  have hs : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast L.size
  nlinarith [D.kp]

local instance (priority := 2100) (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem narrow {p : Law Ω} {X : Ω → Tile ι} {t : Ω → K}
    (h : ∀ x ∈ p.space, L.Regular D (t x)) :
    (L.data D p X t).Narrow D.W := by
  intro u hu j F hF
  obtain ⟨z,hz,rfl⟩ := p.mem_values.mp hu
  constructor
  · intro a
    apply L.fiberSize D _ Prod.snd
    · intro x hx y hy hxy
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
    intro x hx y hy
    obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
    exact (norm_snd_le (point x - point y)).trans
      ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inl (ex.trans ey.symm)))
  · intro b
    apply L.fiberSize D _ Prod.fst
    · intro x hx y hy hxy
      exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    intro x hx y hy
    obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
    exact (norm_fst_le (point x - point y)).trans
      ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inr (ex.trans ey.symm)))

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
variable {Ω : Type}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem enlarged_vol (j : Index ι) :
    volume (L.bin D.T D.d j) = ENNReal.ofReal (D.T^Fintype.card ι*D.H ι) := by
  have ht := D.Tp
  rw [L.bin_vol ht (show 0 ≤ D.d from (exp_pos _).le),Widths.H,← mul_pow,
    show D.T * (1+2*D.d/D.T) = D.T+2*D.d by field_simp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_cover {t : K} (ht : ‖t‖ ≤ D.L) {y : Tile ι} {z : Mat K}
    (hz : z ∈ L.cells.box y) : normal t z ∈ L.bin D.T D.d (L.key D.T y t) := by
  apply L.larger_bin D.Tp
  rw [← map_sub]
  apply le_trans (mul_le_mul_of_nonneg_left ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right ht _) (L.near_center hz) (norm_nonneg _)
      (by unfold Widths.L; positivity))) (by norm_num))
  unfold Widths.d Widths.L
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right D.kp.le]
  linarith [D.high]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gain {p : Law Ω} {y : Ω → Tile ι} {t : Ω → K}
    (h : ∀ x ∈ p.space, L.Regular D (t x)) {A : Menu K} {c : ℝ}
    (hg : BlockGap A D.L D.δ c) :
    ∃ G : Tile ι → ChartTest K, (∀ z, (G z).Valid A D.L) ∧
      c ≤ p.ent y/2 + p.avg (fun x => (G (y x)).score (t x) +
        log ((L.data D p y t).cost (y x) (t x))) +
        D.W/D.L + p.info (fun x => (y x).1) (fun x => (y x).2) := by
  apply (L.data D p y t).discrete_gap hg D.Lb (fun x hx => (h x hx).norm)
    (L.narrow D h) L.endpoints (D.Hp ι) (L.bin_meas _ _) (L.enlarged_vol D)
    _ (D.Hle L.size) D.dp.le
  intro a u hu z hz
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp ((L.data D p y t).seen_t hu)
  exact L.bin_cover D (h x hx).norm hz

end ChartGrid

end Erdos89.Pencil

end
end


/- PulseEstimate -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def VolumeTest.Fits (T : VolumeTest K) (R : ℝ) :=
  ∀ z, T.v z ≠ 0 → ‖z‖ ≤ R

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem VolumeTest.fits_large (T : VolumeTest K) : ∀ᶠ R in atTop, T.Fits R := by
  obtain ⟨C,hC⟩ := T.supp.isCompact.isBounded.exists_norm_le
  exact (eventually_ge_atTop C).mono fun R hR z hz =>
    (hC z (subset_tsupport _ hz)).trans hR

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Menu.Fits (A : Menu K) (R : ℝ) := ∀ T, A.allows T → T.Fits R

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem local_gap (K : Type) [RCLike K] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℝ in atTop,
      ∃ A : Menu K, A.Fits (exp k) ∧ BlockGap A (exp k) (exp (-k)) c := by
  let ε : ℕ → ℝ := fun i => 1 / (i+1:ℝ)
  have hp (i) : 0 < ε i := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T hT using fun i => uniform_test K (hp i)
  by_contra hn
  have hc (i : ℕ) : ∃ k : ℝ, i ≤ k ∧ (T i).Fits (exp k) ∧
      ¬ ∃ A : Menu K, A.Fits (exp k) ∧ BlockGap A (exp k) (exp (-k)) (ε i) := by
    have hf := not_eventually.mp (fun h => hn ⟨ε i,hp i,h⟩)
    exact ((((hf.and_eventually (tendsto_exp_atTop.eventually (T i).fits_large))).and_eventually
      (eventually_ge_atTop (i:ℝ))).exists.imp (fun k ⟨⟨a,b⟩,c⟩ => ⟨c,b,a⟩))
  choose k h₁ h₂ h₃ using hc
  let A : ℕ → Menu K := fun i =>
    ⟨fun V => V.Fits (exp (k i)),ε i,hp i,T i,h₂ i,hT i⟩
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono h₁ tendsto_natCast_atTop_atTop
  have hL := tendsto_exp_atTop.comp hk
  have hA : Exhausts A := ⟨he,fun V => hL.eventually V.fits_large⟩
  obtain ⟨c,hc',hg⟩ := income_gap hL hA (tendsto_exp_neg_atTop_nhds_zero.comp hk)
  obtain ⟨i,hi,hi'⟩ := (hg.and (he.eventually (gt_mem_nhds hc'))).exists
  exact h₃ i ⟨A i,fun _ h => h,fun B => hi'.le.trans (hi (exp_pos _).le B)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ChartTest.Ready (A : ChartTest K) (D : Widths) :=
  ∃ B : Menu K, A.Valid B D.L ∧ B.Fits D.L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ChartTest.Ready.supp {A : ChartTest K} {D : Widths} (h : A.Ready D) :
    A.T.Fits D.L := by
  obtain ⟨B,hB,hf⟩ := h
  exact hf _ hB.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ChartTest.Ready.compare {A : ChartTest K} {D : Widths} (h : A.Ready D)
    {t u : K} (ht : ‖t‖ ≤ D.L) (hu : ‖u‖ ≤ D.L) (he : ‖t-u‖ ≤ exp (-100*D.k))
    {x y : Row K} (hd : ‖x-y‖ ≤ D.S*exp (-100*D.k)) :
    A.wave D.S t x ≤ exp (3*D.δ) * A.wave D.S u y := by
  obtain ⟨B,hB,_⟩ := h
  exact ChartTest.Valid.wave_le (k:=D.k) hB D.big D.Sp ht hu he hd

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

variable {D : Widths} {A : ChartTest K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ChartTest.Ready.pullback (h : A.Ready D) {z : Mat K} (hz : ‖A.transform z‖ ≤ D.L) :
    ‖z‖ ≤ exp (30*D.k) := by
  obtain ⟨B,hB,_⟩ := h
  have hs := sqrt_pos.mpr A.scale
  have hu : Cap (√A.r) (15*D.k/2) :=
    (show Cap A.r (15*D.k) from ⟨A.scale.le,ChartTest.Valid.r_bound (k:=D.k) hB⟩).sqrt
  have hv : Cap (√A.r)⁻¹ (15*D.k/2) := by
    rw [← sqrt_inv]
    exact (show Cap A.r⁻¹ (15*D.k) from
      ⟨(inv_pos.mpr A.scale).le,ChartTest.Valid.ri_bound (k:=D.k) hB⟩).sqrt
  have h₁ : ‖z.1‖ ≤ exp (10*D.k) := by
    have he : z.1 = (√A.r)⁻¹ • (A.transform z).1 := (inv_smul_smul₀ hs.ne' _).symm
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hz) (inv_pos.mpr hs).le)
    unfold Widths.L
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [D.kp]
  have h₂ : ‖normal A.b z‖ ≤ exp (10*D.k) := by
    have he : normal A.b z = √A.r • (A.transform z).2 := (smul_inv_smul₀ hs.ne' _).symm
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hz) hs.le)
    unfold Widths.L
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [D.kp]
  rw [Prod.norm_def]
  apply max_le (h₁.trans (exp_le_exp.mpr (by linarith [D.kp])))
  rw [show z.2 = normal A.b z + A.b • z.1 by rw [normal_apply,sub_add_cancel]]
  refine (norm_add_le _ _).trans ((add_le_add h₂ ((norm_smul_le _ _).trans
    (mul_le_mul (ChartTest.Valid.b_bound (k:=D.k) hB) h₁ (norm_nonneg _) (exp_pos _).le))).trans ?_)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right (by linarith [D.kp])]
  linarith [D.high]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ChartTest.Ready.radius (h : A.Ready D) {z : Mat K}
    (hz : A.amplitude D.S z ≠ 0) : ‖z‖ ≤ D.S * exp (30*D.k) := by
  have hp : A.T.v (A.transform (D.S⁻¹ • z)) ≠ 0 := by
    intro he
    exact hz (by rw [amplitude,he,zero_div])
  have hu := h.pullback (h.supp _ hp)
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr D.Sp),inv_mul_le_iff₀ D.Sp] at hu

namespace ChartGrid
variable {L : ChartGrid K ι} {a : Tile ι} {z : Mat K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem in_range (h : A.Ready D) (hz : z ∈ L.cells.box a) (ha : A.amplitude D.S z ≠ 0) :
    ‖L.center a‖ ≤ D.S * exp (40*D.k) := by
  refine (norm_le_insert z _).trans ((add_le_add (h.radius ha) (L.near_center hz)).trans ?_)
  unfold Widths.S
  rw [← exp_add (D.w/4) (40*D.k)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [D.high,D.wp])]
  linarith [D.high]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem in_second (h : A.Ready D) (hz : z ∈ L.cells.box a) (ha : A.amplitude D.S z ≠ 0) :
    a ∈ tileCube ι D.U := by
  rw [mem_tileCube,← L.from_center]
  refine (L.flo _).trans ((mul_le_mul_of_nonneg_left (in_range h hz ha)
    (by norm_num : (0:ℝ) ≤ 100)).trans (le_trans ?_ D.Ulo))
  unfold Widths.S
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [D.high,D.wide]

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

variable {D : Widths} {A : ChartTest K}

structure Coded (D : Widths) (t u : K) : Prop where
  bound : ‖t‖ ≤ D.L
  rep : ‖u‖ ≤ D.L
  close : ‖t-u‖ ≤ exp (-2000*D.k)

namespace Coded

variable {t u : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem self (ht : ‖t‖ ≤ D.L) : Coded D t t :=
  ⟨ht,ht,by rw [sub_self,norm_zero]; exact (exp_pos _).le⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fine (h : Coded D t u) : ‖t-u‖ ≤ exp (-100*D.k) :=
  h.close.trans (exp_le_exp.mpr (by linarith [D.kp]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem change (h : Coded D t u) {z : Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) :
    ‖normal t z - normal u z‖ ≤ D.S*exp (-500*D.k) := by
  rw [normal_apply,normal_apply,sub_sub_sub_cancel_left,← sub_smul]
  refine (norm_smul_le _ _).trans ((mul_le_mul (by rw [norm_sub_rev]; exact h.close : ‖u-t‖ ≤ exp (-2000*D.k))
    ((norm_fst_le _).trans hz) (norm_nonneg _) (exp_pos _).le).trans ?_)
  unfold Widths.S
  rw [← exp_add (D.w/4) (-500*D.k)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [D.kp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem combined {V : Type} [NormedAddCommGroup V] {x y z : V}
    (hx : ‖x-y‖ ≤ D.S*exp (-500*D.k)) (hz : ‖y-z‖ ≤ D.S*exp (-500*D.k)) :
    ‖x-z‖ ≤ D.S*exp (-100*D.k) := by
  refine (norm_sub_le_norm_sub_add_norm_sub x y z).trans ((add_le_add hx hz).trans ?_)
  unfold Widths.S
  rw [← exp_add (D.w/4) (-100*D.k)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self]
  linarith [D.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small : exp (5*D.k) ≤ D.S*exp (-500*D.k) := by
  rw [Widths.S,← exp_add,exp_le_exp]
  linarith [D.wide,D.kp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cell_error {L : ChartGrid K ι} {z : Mat K} {y : Tile ι}
    (ht : ‖t‖ ≤ D.L) (hz : z ∈ L.cells.box y) :
    ‖normal t z - normal t (L.center y)‖ ≤ D.S*exp (-500*D.k) := by
  rw [← map_sub]
  refine (normal_bound _ _).trans ((mul_le_mul (add_le_add_right ht _)
    (L.near_center hz) (norm_nonneg _) (by unfold Widths.L; positivity)).trans (le_trans ?_ small))
  unfold Widths.L
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right D.kp.le]
  linarith [D.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compare_cell (h : Coded D t u) (ha : A.Ready D)
    {L : ChartGrid K ι} {z : Mat K} {y : Tile ι} (hz : z ∈ L.cells.box y)
    (hp : A.amplitude D.S z ≠ 0) :
    A.wave D.S t (normal t z) ≤ exp (3*D.δ)*A.wave D.S u (normal u (L.center y)) :=
  ha.compare h.bound h.rep h.fine
    (combined (cell_error h.bound hz) (h.change (ChartGrid.in_range ha hz hp)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compare_offset (h : Coded D t u) (ha : A.Ready D)
    {z : Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) {x : Row K}
    (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
    A.wave D.S u (normal u z) ≤ exp (3*D.δ)*A.wave D.S t x :=
  ha.compare h.rep h.bound (by rw [norm_sub_rev]; exact h.fine)
    (combined (by rw [norm_sub_rev]; exact h.change hz) hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem near_offset (ht : ‖t‖ ≤ D.L) {z : Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k))
    {x : Row K} (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
    ‖x‖ ≤ D.S*exp (80*D.k) := by
  apply (norm_le_insert (normal t z) x).trans
  apply le_trans (add_le_add ((normal_bound _ _).trans (mul_le_mul (add_le_add_right ht _) hz
    (norm_nonneg _) (by unfold Widths.L; positivity))) hx)
  unfold Widths.S Widths.L
  rw [← exp_add (D.w/4) (80*D.k)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_eq_right D.kp.le]
  rw [max_eq_left (by linarith [D.big])]
  linarith [D.big]

end Coded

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

variable {D : Widths} {A : ChartTest K}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (A : ChartTest K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def energy (a : Tile ι) := √(√(∫ z in L.cells.box a, A.amplitude D.S z ^ 4))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_nn (a : Tile ι) : 0 ≤ L.energy D A a := sqrt_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_pow (a : Tile ι) :
    L.energy D A a ^ 4 = ∫ z in L.cells.box a, A.amplitude D.S z ^ 4 := by
  rw [energy,show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (integral_nonneg (fun _ => by exact pow_nonneg (A.amplitude_nn D.Sp _) _))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_range {a : Tile ι} (hh : 0 < L.energy D A a) :
    ∃ z ∈ L.cells.box a, A.amplitude D.S z ≠ 0 := by
  by_contra! hn
  have hx : (∫ z in L.cells.box a, A.amplitude D.S z ^ 4) =
      ∫ _z in L.cells.box a, (0:ℝ) :=
    setIntegral_congr_fun (L.cells.meas _) (fun z hz => by simp [hn z hz])
  rw [← L.energy_pow,integral_zero] at hx
  exact (pow_pos hh 4).ne' hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_cells {f : Mat K → ℝ} (hf : Integrable f volume) (F : Finset (Tile ι)) :
    ∑ a ∈ F, ∫ z in L.cells.box a, f z = ∫ z in ⋃ a ∈ F, L.cells.box a, f z :=
  (integral_biUnion_finset F (fun _ _ => L.cells.meas _)
    (fun _ _ _ _ he => L.cells.disjoint he) (fun _ _ => hf.integrableOn)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_budget (F : Finset (Tile ι)) : ∑ a ∈ F, L.energy D A a^4 ≤ 1 := by
  simp_rw [L.energy_pow]
  have hi := A.amplitude_int D.Sp (n:=4) (by decide)
  rw [L.sum_cells hi F,← A.amplitude_fourth D.Sp]
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ => pow_nonneg (A.amplitude_nn D.Sp _) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_cubic (a : Tile ι) :
    (∫ z in L.cells.box a, A.amplitude D.S z ^ 3) ≤ L.energy D A a ^ 3 := by
  let v := L.energy D A a
  have hv : 0 ≤ v := L.energy_nn D A a
  have h₃ := (A.amplitude_int D.Sp (n:=3) (by decide)).integrableOn (s:=L.cells.box a)
  have h₄ := (A.amplitude_int D.Sp (n:=4) (by decide)).integrableOn (s:=L.cells.box a)
  have he : v^4 = ∫ z in L.cells.box a, A.amplitude D.S z ^ 4 := L.energy_pow D A a
  rcases hv.eq_or_lt with h|h
  · have hf := (integral_eq_zero_iff_of_nonneg
      (fun z => pow_nonneg (A.amplitude_nn D.Sp z) 4) h₄).mp
      (he.symm.trans (by rw [← h]; norm_num))
    have hg : (fun z => A.amplitude D.S z ^ 3) =ᵐ[volume.restrict (L.cells.box a)] 0 := by
      filter_upwards [hf] with z hz
      have hh : A.amplitude D.S z ^ 4 = 0 := hz
      simp [eq_zero_of_pow_eq_zero hh]
    simp only [integral_congr_ae hg,Pi.zero_apply,integral_zero]
    exact pow_nonneg hv _
  have hc : IntegrableOn (fun _z => v^4) (L.cells.box a) volume :=
    integrableOn_const (by rw [L.cells.unit]; simp)
  have hu : ∀ z, A.amplitude D.S z ^ 3 * (4*v) ≤ 3 * A.amplitude D.S z ^ 4 + v^4 := by
    intro z
    generalize A.amplitude D.S z = x
    linarith only [mul_nonneg (sq_nonneg (x-v))
      (show 0 ≤ 3*x^2+2*x*v+v^2 by nlinarith [sq_nonneg (x+v),sq_nonneg x])]
  have hh := integral_mono (h₃.integrable.mul_const (4*v))
    ((h₄.integrable.const_mul 3).add hc) hu
  simp only [Pi.add_apply,integral_mul_const,integral_add (h₄.integrable.const_mul _) hc,integral_const_mul,
    setIntegral_const,Measure.real_def,L.cells.unit,ENNReal.toReal_one,one_smul,← he] at hh
  apply (mul_le_mul_iff_left₀ (show 0 < 4*v by positivity)).mp
  change _ ≤ v^3*(4*v)
  linarith only [hh]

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

variable {D : Widths} {A : ChartTest K}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (A : ChartTest K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def active := (tileCube ι D.U).filter fun a => 0 < L.energy D A a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pulse (u : K) (a : Tile ι) :=
  L.energy D A a ^ 3 * A.wave D.S u (normal u (L.center a))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pulseMass (u : K) := ∑ a ∈ L.active D A, L.pulse D A u a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pulse_nn (u : K) (a : Tile ι) : 0 ≤ L.pulse D A u a :=
  mul_nonneg (pow_nonneg (L.energy_nn D A a) _) (A.wave_pos D.Sp _ _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pulse_pos (u : K) {a : Tile ι} (ha : a ∈ L.active D A) : 0 < L.pulse D A u a :=
  mul_pos (pow_pos (Finset.mem_filter.mp ha).2 _) (A.wave_pos D.Sp _ _)

variable {D A}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cell_bound (ha : A.Ready D) {t u : K} (h : Coded D t u) (a : Tile ι) :
    (∫ z in L.cells.box a, A.weighted D.S t z) ≤ exp (3*D.δ)*L.pulse D A u a := by
  let B := exp (3*D.δ)*A.wave D.S u (normal u (L.center a))
  have hb : 0 < B := mul_pos (exp_pos _) (A.wave_pos D.Sp _ _)
  have he : ∀ z ∈ L.cells.box a, A.weighted D.S t z ≤ A.amplitude D.S z^3*B := by
    intro z hz
    unfold ChartTest.weighted
    by_cases hp : A.amplitude D.S z = 0
    · simp [hp]
    exact mul_le_mul_of_nonneg_left (h.compare_cell ha hz hp)
      (pow_nonneg (A.amplitude_nn D.Sp _) _)
  apply le_trans (setIntegral_mono_on (A.weighted_int D.Sp t).integrableOn
    ((A.amplitude_int D.Sp (n:=3) (by decide)).mul_const B).integrableOn
    (L.cells.meas _) he)
  rw [integral_mul_const]
  apply le_trans (mul_le_mul_of_nonneg_right (L.energy_cubic D A a) hb.le)
  unfold pulse B
  exact (mul_left_comm _ _ _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pulse_lower (ha : A.Ready D) {t u : K} (h : Coded D t u) :
    A.strength t ≤ exp (3*D.δ)*L.pulseMass D A u := by
  let C := tileCube ι D.U
  have he : ∀ z ∉ ⋃ a ∈ C, L.cells.box a, A.weighted D.S t z = 0 := by
    intro z hz
    have hp : A.amplitude D.S z = 0 := by
      by_contra hp
      exact hz (mem_iUnion.mpr ⟨L.atPoint z,mem_iUnion.mpr
        ⟨in_second ha (L.covers z) hp,L.covers z⟩⟩)
    simp [ChartTest.weighted,hp]
  have hsum : L.pulseMass D A u = ∑ a ∈ C, L.pulse D A u a := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a hx hn
    have hz : L.energy D A a = 0 := le_antisymm (le_of_not_gt
      (fun h' => hn (Finset.mem_filter.mpr ⟨hx,h'⟩))) (L.energy_nn _ _ _)
    simp [pulse,hz]
  rw [← A.weighted_mass D.Sp,← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    ← L.sum_cells (A.weighted_int D.Sp t),hsum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => L.cell_bound ha h _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mass_pos (ha : A.Ready D) {u : K} (hu : ‖u‖ ≤ D.L) : 0 < L.pulseMass D A u :=
  pos_of_mul_pos_right ((A.strength_pos u).trans_le (L.pulse_lower ha (.self hu))) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def second (ha : A.Ready D) {u : K} (hu : ‖u‖ ≤ D.L) : Law (Tile ι) where
  space := L.active D A
  wt a := L.pulse D A u a / L.pulseMass D A u
  pos _ h := div_pos (L.pulse_pos D A u h) (L.mass_pos ha hu)
  total := by rw [← Finset.sum_div]; exact div_self (L.mass_pos ha hu).ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem second_lower (ha : A.Ready D) {t u : K} (h : Coded D t u) {a : Tile ι}
    (hx : a ∈ (L.second ha h.rep).space) :
    A.strength t * (L.second ha h.rep).wt a ≤ exp (3*D.δ)*L.pulse D A u a := by
  apply le_trans (mul_le_mul_of_nonneg_right (L.pulse_lower ha h)
    ((L.second ha h.rep).pos _ hx).le)
  rw [mul_assoc]
  apply le_of_eq
  exact congrArg _ (mul_div_cancel₀ _ (L.mass_pos ha h.rep).ne')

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

variable {D : Widths} {A : ChartTest K}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (A : ChartTest K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def off (t : K) (b : Row K) (x : Tile ι) := normal t (L.center x) - b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def density (t : K) (b : Row K) (x : Tile ι) := A.wave D.S t (L.off t b x) ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def plausible (t : K) (b : Row K) (y x : Tile ι) :=
  ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U ∧ ‖L.off t b x‖ ≤ D.S*exp (80*D.k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem density_nn (t : K) (b : Row K) (x : Tile ι) : 0 ≤ L.density D A t b x :=
  sq_nonneg _

variable {D A L} {u t : K} {a b' : Tile ι} {b : Row K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem off_diff (ha : A.Ready D) (h : Coded D t u)
    (hx : a ∈ (L.second ha h.rep).space)
    (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
    ‖L.center a‖ ≤ D.S*exp (40*D.k) ∧
    ‖normal t (L.center a) - L.off t b (b'+a)‖ ≤ D.S*exp (-500*D.k) := by
  obtain ⟨z,hz,hp⟩ := L.energy_range D A (Finset.mem_filter.mp hx).2
  refine ⟨in_range ha hz hp,?_⟩
  rw [off,L.center_add,map_add,add_comm,add_sub_assoc,sub_add_cancel_left,norm_neg]
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem plausible_of_noise (ha : A.Ready D) (h : Coded D t u)
    (hx : a ∈ (L.second ha h.rep).space)
    (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) {v : Tile ι} (hv : v ∈ tileCube ι D.R) :
    L.plausible D t b (b'+v) (b'+a) := by
  obtain ⟨hz,hd⟩ := off_diff ha h hx hb
  refine ⟨?_,Coded.near_offset h.bound hz hd⟩
  rw [add_sub_add_left_eq_sub,point_sub,norm_sub_rev]
  exact norm_sub_le_of_le (mem_tileCube.mp hv) (mem_tileCube.mp (Finset.mem_filter.mp hx).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pulse_estimate (ha : A.Ready D) (h : Coded D t u)
    (hx : a ∈ (L.second ha h.rep).space)
    (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
    exp (A.score t) * (L.second ha h.rep).wt a ^ 2 ≤
      exp (12*D.δ) * L.density D A t b (b'+a) * (L.energy D A a^3)^2 := by
  obtain ⟨hz,hd⟩ := off_diff ha h hx hb
  have hl := L.second_lower ha h hx
  have hu := h.compare_offset ha hz hd
  have he := L.energy_nn D A a
  rw [A.exp_score,← mul_pow]
  apply le_trans (pow_le_pow_left₀
    (mul_pos (A.strength_pos t) ((L.second ha h.rep).pos _ hx)).le
    (hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (pow_nonneg he 3)) (exp_pos _).le)) 2)
  unfold density
  rw [show 12*D.δ = 4*(3*D.δ) by ring,
    show exp (4*(3*D.δ)) = exp (3*D.δ)^4 by
      rw [← exp_nat_mul]; norm_num]
  exact le_of_eq (by ring)

end ChartGrid

end Erdos89.Pencil

end
end
