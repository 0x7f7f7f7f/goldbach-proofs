import Mathlib
import Conjectures.Erdos.P89.Decode

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- AxisAction -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def diff (a : ι → Coordinate P) (f : ι → ℂ) (x y : ℂ) := along a f x - along a f y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_add (x y : ℂ) : diff a (f+b) x y = diff a f x y + diff a b x y := by
  simp only [diff,along_add]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_sub (x y : ℂ) : diff a (f-b) x y = diff a f x y - diff a b x y := by
  simp only [diff,along_sub]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_smul (x y : ℂ) : diff a (α • f) x y = α * diff a f x y := by
  simp only [diff,along_smul,mul_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_single (l : ι) (x y : ℂ) :
    diff a (Pi.single l α) x y = α * ((a l).val x - (a l).val y) := by
  simp only [diff,along,single_dotProduct,mul_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Conjugate (a : ι → Coordinate P) (f b : ι → ℂ) : Prop :=
  ∀ x y, conj (diff a f x y) = diff a b x y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Reflects (a : ι → Coordinate P) (J : Finset ι) : Prop :=
  ∀ f ∈ rows J, ∃ b ∈ rows J, Conjugate a f b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Pair (a : ι → Coordinate P) (l k : ι) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∀ x y,
    conj ((a l).val x - (a l).val y) = e * ((a k).val x - (a k).val y)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Pair.symm (hp : Pair a l k) : Pair a k l := by
  obtain ⟨e,he,hd⟩ := hp
  have ne := (map_ne_zero (starRingEnd ℂ)).mpr he
  refine ⟨(conj e)⁻¹,inv_ne_zero ne,fun x y => ?_⟩
  apply mul_left_cancel₀ ne
  rw [mul_inv_cancel_left₀ ne,← map_mul,← hd,Complex.conj_conj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.flip (h : Conjugate a f b) : Conjugate a b f := fun x y => by
  rw [← h,Complex.conj_conj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.add (h : Conjugate a f b) (h' : Conjugate a r s) :
    Conjugate a (f+r) (b+s) := fun x y => by
  rw [diff_add,diff_add,map_add,h,h']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.sub (h : Conjugate a f b) (h' : Conjugate a r s) :
    Conjugate a (f-r) (b-s) := fun x y => by
  rw [diff_sub,diff_sub,map_sub,h,h']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.scale (h : Conjugate a f b) (c : ℂ) :
    Conjugate a (c • f) (conj c • b) := fun x y => by
  rw [diff_smul,diff_smul,map_mul,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.width (h : Conjugate a f b) (S : Finset ℂ) : osc a S b = osc a S f := by
  have hv {u v} (ht : Conjugate a u v) : osc a S v ≤ osc a S u := by
    apply osc_le (osc_nonneg ..)
    intro x hx y hy
    change ‖diff a v x y‖ ≤ _
    rw [← ht,Complex.norm_conj]
    exact le_osc a u hx hy
  exact le_antisymm (hv h) (hv h.flip)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def avg (f b : ι → ℂ) := (2:ℂ)⁻¹ • (f+b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.real (h : Conjugate a f b) : RealRow a (avg f b) := by
  intro x y
  change conj (diff a (avg f b) x y) = diff a (avg f b) x y
  unfold avg
  rw [diff_smul,diff_add,map_mul,map_add,h,h.flip,map_inv₀,map_ofNat,add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_add (a : ι → Coordinate P) (S : Finset ℂ) (f b : ι → ℂ) :
    osc a S (f+b) ≤ osc a S f + osc a S b := by
  simp only [osc,map_add]
  exact norm_add_le .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjugate.avg_le (h : Conjugate a f b) (S : Finset ℂ) :
    osc a S (avg f b) ≤ osc a S f := by
  rw [avg,osc_smul,norm_inv,Complex.norm_ofNat]
  have hh := osc_add a S f b
  rw [h.width S] at hh
  linarith

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem single_mem {l : ι} (h : l ∈ J) (α : ℂ) : Pi.single l α ∈ rows J := by
  intro i hi
  exact Pi.single_eq_of_ne (show i ≠ l from fun e => hi (e.symm ▸ h)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Pair.single (hp : Pair a l k) (c : ℂ) : ∃ e, Conjugate a (Pi.single l c) (Pi.single k e) := by
  obtain ⟨e,_,hd⟩ := hp
  refine ⟨conj c * e,fun x y => ?_⟩
  rw [diff_single,diff_single,map_mul,hd,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reflects_of_pairs (hp : ∀ l ∈ J, ∃ k ∈ J, Pair a l k) : Reflects a J := by
  intro f hf
  have hv : ∀ l ∈ J, ∃ s ∈ rows J, Conjugate a (Pi.single l (f l)) s := by
    intro l hl
    obtain ⟨k,hk,hp⟩ := hp l hl
    obtain ⟨c,hc⟩ := hp.single (f l)
    exact ⟨_,single_mem hk c,hc⟩
  choose! s hs hc using hv
  have he : f = ∑ l ∈ J, Pi.single l (f l) := by
    ext1 k
    simp [Finset.sum_apply,Pi.single_apply]
    exact hf _
  refine ⟨∑ l ∈ J, s l,(rows _).sum_mem hs,?_⟩
  conv => lhs; rw [he]
  suffices ∀ I ⊆ J, Conjugate a (∑ l ∈ I, Pi.single l (f l)) (∑ l ∈ I, s l) from
    this _ Subset.rfl
  intro I hi
  induction I using Finset.induction_on with
  | empty => intro x y; simp [diff,along]
  | @insert l I hl ih =>
    rw [sum_insert hl,sum_insert hl]
    exact (hc l (hi (mem_insert_self ..))).add (ih ((subset_insert ..).trans hi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Reflects.extend (h : Reflects a J) (hp : Pair a l k) (hf : f ∈ rows (insert l J)) :
    ∃ b ∈ rows (insert k J), Conjugate a f b := by
  have hr : f - Pi.single l (f l) ∈ rows J :=
    rows_reduce ((rows _).sub_mem hf (single_mem (mem_insert_self ..) _)) (by simp)
  obtain ⟨s,hs,hs'⟩ := h _ hr
  obtain ⟨c,hc⟩ := hp.single (f l)
  exact ⟨_,(rows _).add_mem (rows_mono (subset_insert ..) hs)
    (single_mem (mem_insert_self ..) c),by simpa only [sub_add_cancel] using hs'.add hc⟩

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

open scoped Pointwise

variable {V : Submodule ℂ (ι → ℂ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Optimal (a : ι → Coordinate P) (S : Finset ℂ) (V : Submodule ℂ (ι → ℂ))
    (f : ι → ℂ) : Prop :=
  ∀ (c : ℂ) (b : ι → ℂ), b - c • f ∈ V → ‖c‖ * osc a S f ≤ osc a S b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem minimize (a : ι → Coordinate P) (S : Finset ℂ) (V : Submodule ℂ (ι → ℂ))
    (f : ι → ℂ) : ∃ r ∈ V, Optimal a S V (f - r) := by
  let R := V.map (onPairs a S)
  obtain ⟨x,hx,he⟩ := R.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,R.zero_mem⟩ (onPairs a S f)
  obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨r,hr,?_⟩
  intro c b hb
  by_cases h : c = 0
  · simpa only [h,norm_zero,zero_mul] using osc_nonneg a S b
  have hm : f - c⁻¹ • b ∈ V := by
    have hh := V.sub_mem hr (V.smul_mem c⁻¹ hb)
    rw [smul_sub,inv_smul_smul₀ h] at hh
    convert hh using 1
    abel
  have hh : onPairs a S (f-c⁻¹ • b) ∈ R := Submodule.mem_map.mpr ⟨_,hm,rfl⟩
  have hs := (le_of_eq he.symm).trans (Metric.infDist_le_dist_of_mem hh)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,sub_sub_cancel] at hs
  change osc a S (f-r) ≤ osc a S (c⁻¹ • b) at hs
  rw [osc_smul,norm_inv] at hs
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Optimal.replace (h : Optimal a S V f) (hb : b-f ∈ V) (hw : osc a S b ≤ osc a S f) :
    Optimal a S V b := by
  intro c d hd
  apply (mul_le_mul_of_nonneg_left hw (norm_nonneg c)).trans
  apply h
  simpa only [smul_sub,sub_add_sub_cancel] using V.add_mem hd (V.smul_mem c hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Optimal.scale (h : Optimal a S V f) (c : ℂ) : Optimal a S V (c • f) := by
  intro d b hb
  rw [smul_smul] at hb
  rw [osc_smul,← mul_assoc,← norm_mul]
  exact h _ _ hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Optimal.le (h : Optimal a S V f) (hb : b - f ∈ V) : osc a S f ≤ osc a S b := by
  simpa using h 1 b (by simpa using hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def StableRows (a : ι → Coordinate P) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ f ∈ V, ∃ b ∈ V, Conjugate a f b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem minimize_real (S : Finset ℂ) (hv : StableRows a V) (hf : RealRow a f) :
    ∃ r ∈ V, RealRow a r ∧ RealRow a (f-r) ∧ Optimal a S V (f-r) := by
  obtain ⟨r,hr,hop⟩ := minimize a S V f
  obtain ⟨s,hs,hc⟩ := hv _ hr
  have he : f - avg r s = avg (f-r) (f-s) := by
    unfold avg
    ext1 j
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hm := V.smul_mem ((2:ℂ)⁻¹) (V.add_mem hr hs)
  have hc' := Conjugate.sub (show Conjugate a f f from hf) hc
  refine ⟨avg r s,hm,hc.real,by rw [he];exact hc'.real,hop.replace ?_ ?_⟩
  · rw [sub_sub_sub_cancel_left]
    exact V.sub_mem hr hm
  rw [he]
  exact hc'.avg_le S

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def extendSpace (J : Finset ι) (f : ι → ℂ) := rows J ⊔ Submodule.span ℂ {f}

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extend_mem : b ∈ extendSpace J f ↔ ∃ c : ℂ, b - c • f ∈ rows J := by
  rw [extendSpace,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c,by simpa⟩
  rintro ⟨c,hc⟩
  exact ⟨_,hc,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel ..⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Reflects.stable (h : Reflects a J) (hf : RealRow a f) :
    StableRows a (extendSpace J f) := by
  intro b hb
  obtain ⟨c,hc⟩ := extend_mem.mp hb
  obtain ⟨d,hd,he⟩ := h _ hc
  refine ⟨d + conj c • f,extend_mem.mpr ⟨conj c,by simpa⟩,?_⟩
  simpa only [sub_add_cancel] using he.add ((show Conjugate a f f from hf).scale c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Reflects.real_coeff (h : Reflects a J) (hfid : Faithful a S univ)
    (hf : RealRow a f) (hb : RealRow a b) (he : b ∈ extendSpace J f) :
    ∃ c : ℝ, b - (c:ℂ) • f ∈ rows J := by
  obtain ⟨c,hc⟩ := extend_mem.mp he
  obtain ⟨s,hs,ht⟩ := h _ hc
  have hu := (show Conjugate a b b from hb).sub ((show Conjugate a f f from hf).scale c)
  have hv : s - (b - conj c • f) = 0 := by
    apply hfid _ (rows_iff.mpr (by simp))
    apply le_antisymm _ (osc_nonneg ..)
    apply osc_le le_rfl
    intro x _ y _
    change ‖diff _ _ _ _‖ ≤ _
    rw [diff_sub,← ht,← hu,sub_self,norm_zero]
  rw [sub_eq_zero.mp hv] at hs
  refine ⟨c.re,?_⟩
  have hh : b - (c.re:ℂ) • f = avg (b - c • f) (b - conj c • f) := by
    unfold avg
    rw [sub_add_sub_comm,← add_smul,Complex.add_conj]
    ext1 j
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    push_cast
    ring
  rw [hh]
  exact (rows _).smul_mem _ ((rows _).add_mem hc hs)

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

structure UnitRow (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι)
    (l : ι) (f : ι → ℂ) : Prop where
  off : l ∉ J
  mem : f ∈ rows (insert l J)
  width : osc a S f = 1
  opt : Optimal a S (rows J) f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.ne (h : UnitRow a S J l f) : f l ≠ 0 := by
  intro hz
  have hb := h.opt.le (b:=0) (by rw [zero_sub];exact (rows _).neg_mem (rows_reduce h.mem hz))
  rw [h.width,osc,map_zero,norm_zero] at hb
  exact zero_lt_one.not_ge hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.bound (h : UnitRow a S J l f) (hb : b - α • f ∈ rows J) :
    ‖α‖ ≤ osc a S b := by simpa only [h.width,mul_one] using h.opt α b hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.real_exists (hfid : Faithful a S univ) (h : Reflects a J) (hl : l ∉ J)
    (hr : ∀ x y, conj ((a l).val x - (a l).val y) = (a l).val x - (a l).val y) :
    ∃ f, UnitRow a S J l f ∧ RealRow a f := by
  let u : ι → ℂ := Pi.single l (1:ℂ)
  have hu : RealRow a u := by
    change Conjugate a u u
    intro x y
    unfold u
    rw [diff_single,one_mul,hr]
  obtain ⟨r,hm,_,he,hop⟩ := minimize_real (V:=rows J) S h hu
  have ht : u-r ∈ rows (insert l J) := (rows _).sub_mem
    (single_mem (mem_insert_self ..) _) (rows_mono (subset_insert ..) hm)
  have hn : 0 < osc a S (u-r) := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro hh
    have hb := congrFun (hfid _ (rows_mono (subset_univ _) ht) hh.symm) l
    simp [u,hm l hl] at hb
  let c := (osc a S (u-r))⁻¹
  refine ⟨(c:ℂ) • (u-r),⟨hl,(rows _).smul_mem _ ht,?_,hop.scale _⟩,RealRow.scale he⟩
  rw [osc_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  exact inv_mul_cancel₀ hn.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.exists' (hfid : Faithful a S univ) (hl : l ∉ J) :
    ∃ f, UnitRow a S J l f := by
  obtain ⟨f,hf,hw,hc⟩ := (hfid.mono (subset_univ _)).pivot hl
  refine ⟨f,hl,hf,hw,?_⟩
  intro c b hb
  have hn : f l ≠ 0 := by
    intro e
    obtain ⟨d,hd,he⟩ := hc (Pi.single l 1) (single_mem (mem_insert_self ..) _)
    have hv := hd l hl
    simp [e] at hv
  have hmem : b ∈ rows (insert l J) := by
    simpa using (rows _).add_mem (rows_mono (subset_insert ..) hb)
      ((rows (insert l J)).smul_mem c hf)
  obtain ⟨d,hd,he⟩ := hc _ hmem
  have h₁ := hb l hl
  have h₂ := hd l hl
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at h₁ h₂
  rw [hw,mul_one,mul_right_cancel₀ hn (h₁.symm.trans h₂)]
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.reflect (h : UnitRow a S J l f) (hj : Reflects a J)
    (hk : k ∉ J) (hp : Pair a l k) :
    ∃ b, UnitRow a S J k b ∧ Conjugate a f b := by
  obtain ⟨b,hb,he⟩ := hj.extend hp h.mem
  refine ⟨b,⟨hk,hb,(he.width S).trans h.width,?_⟩,he⟩
  intro c r hr
  obtain ⟨s,hs,hs'⟩ := hj _ hr
  have hc := (hs'.add (he.flip.scale c))
  rw [sub_add_cancel] at hc
  have hh := h.opt (conj c) (s + conj c • f) (by simpa)
  rw [Complex.norm_conj,hc.width S,← he.width S] at hh
  exact hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.phase (h : UnitRow a S J l f) (hc : ‖α‖ = 1) :
    UnitRow a S J l (α • f) :=
  ⟨h.off,(rows _).smul_mem _ h.mem,by rw [osc_smul,hc,one_mul,h.width],h.opt.scale _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem UnitRow.expand (h : UnitRow a S J l f) (hb : b ∈ rows (insert l J)) :
    ∃ c : ℂ, b - c • f ∈ rows J ∧ ‖c‖ ≤ osc a S b := by
  have he : b - (b l / f l) • f ∈ rows J := by
    apply rows_reduce ((rows _).sub_mem hb ((rows _).smul_mem _ h.mem))
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h.ne,sub_self]
  exact ⟨_,he,h.bound he⟩

structure Twins (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι)
    (l k : ι) (f b : ι → ℂ) : Prop where
  left : UnitRow a S J l f
  right : UnitRow a S J k b
  refl : Conjugate a f b
  ne : l ≠ k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twins (hfid : Faithful a S univ) (hj : Reflects a J) (hl : l ∉ J)
    (hk : k ∉ J) (hne : l ≠ k) (hp : Pair a l k) : ∃ f b, Twins a S J l k f b := by
  obtain ⟨f,hf⟩ := UnitRow.exists' hfid hl
  obtain ⟨b,hb,hc⟩ := hf.reflect hj hk hp
  exact ⟨f,b,hf,hb,hc,hne⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.left_zero (h : Twins a S J l k f b) : f k = 0 :=
  h.left.mem _ (by simp [h.ne.symm,h.right.off])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.right_zero (h : Twins a S J l k f b) : b l = 0 :=
  h.right.mem _ (by simp [h.ne,h.left.off])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.phase (h : Twins a S J l k f b) (hc : ‖α‖ = 1) :
    Twins a S J l k (α • f) (conj α • b) :=
  ⟨h.left.phase hc,h.right.phase (by rw [Complex.norm_conj,hc]),h.refl.scale _,h.ne⟩

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def imag (f b : ι → ℂ) := avg ((-Complex.I) • f) (Complex.I • b)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reconstruct (f b : ι → ℂ) :
    avg f b + Complex.I • imag f b = f := by
  ext1 j
  simp only [imag,avg,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (b j - f j) / 2 * Complex.I_mul_I

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reconstruct' (f b : ι → ℂ) :
    avg f b - Complex.I • imag f b = b := by
  ext1 j
  simp only [imag,avg,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (f j - b j) / 2 * Complex.I_mul_I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.rotate (h : Twins a S J l k f b) :
    Twins a S J l k ((-Complex.I) • f) (Complex.I • b) := by
  simpa using h.phase (α:=-Complex.I) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.avg_size (h : Twins a S J l k f b) : osc a S (avg f b) ≤ 1 :=
  (h.refl.avg_le S).trans_eq h.left.width

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.imag_size (h : Twins a S J l k f b) : osc a S (imag f b) ≤ 1 :=
  h.rotate.avg_size

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.avg_real (h : Twins a S J l k f b) : RealRow a (avg f b) := h.refl.real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.imag_real (h : Twins a S J l k f b) : RealRow a (imag f b) := h.rotate.avg_real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.avg_mem (h : Twins a S J l k f b) : avg f b ∈ rows (J ∪ {l,k}) := by
  apply (rows _).smul_mem
  exact (rows _).add_mem (rows_mono (by grind) h.left.mem) (rows_mono (by grind) h.right.mem)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.imag_mem (h : Twins a S J l k f b) : imag f b ∈ rows (J ∪ {l,k}) :=
  h.rotate.avg_mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.expand (h : Twins a S J l k f b) (hr : r ∈ rows (J ∪ {l,k})) :
    ∃ c d : ℂ, r - (c • f + d • b) ∈ rows J := by
  have hj : r ∈ rows (insert l (insert k J)) := rows_mono (by grind) hr
  let c := r l / f l
  have he : r - c • f ∈ rows (insert k J) := by
    apply rows_reduce ((rows _).sub_mem hj ((rows _).smul_mem _ (rows_mono (by grind) h.left.mem)))
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h.left.ne,sub_self]
  obtain ⟨d,hd,_⟩ := h.right.expand he
  exact ⟨c,d,by rw [← sub_sub];exact hd⟩

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem change_pair (f b : ι → ℂ) (c d : ℂ) :
    c • f + d • b = (c+d) • avg f b + ((c-d)*Complex.I) • imag f b := by
  conv => lhs; lhs; arg 2; rw [← reconstruct f b]
  conv => lhs; rhs; arg 2; rw [← reconstruct' f b]
  module

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.span (h : Twins a S J l k f b) (hr : r ∈ rows (J ∪ {l,k})) :
    ∃ c d : ℂ, r - (c • avg f b + d • imag f b) ∈ rows J := by
  obtain ⟨c,d,he⟩ := h.expand hr
  rw [change_pair] at he
  exact ⟨_,_,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.indep (h : Twins a S J l k f b) : imag f b ∉ extendSpace J (avg f b) := by
  intro hm
  obtain ⟨c,hc⟩ := extend_mem.mp hm
  have h₁ := hc l h.left.off
  have h₂ := hc k h.right.off
  simp only [imag,avg,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    h.left_zero,h.right_zero,mul_zero,add_zero,zero_add] at h₁ h₂
  have e₁ : -Complex.I = c := by
    apply mul_right_cancel₀ h.left.ne
    linear_combination 2 * h₁
  have e₂ : Complex.I = c := by
    apply mul_right_cancel₀ h.right.ne
    linear_combination 2 * h₂
  have hv := congrArg Complex.im (e₁.trans e₂.symm)
  norm_num at hv

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Broad (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι) (f : ι → ℂ) : Prop :=
  ∀ (c : ℂ) (b : ι → ℂ), b - c • f ∈ rows J → ‖c‖ ≤ 2 * osc a S b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem broad_of_opt (h : Optimal a S (rows J) (f-r)) (hr : r ∈ rows J)
    (hw : 1/2 ≤ osc a S (f-r)) : Broad a S J f := by
  intro c b hb
  have hm : b - c • (f-r) ∈ rows J := by
    rw [smul_sub,← sub_add]
    exact (rows _).add_mem hb ((rows _).smul_mem _ hr)
  linarith [h c b hm,mul_le_mul_of_nonneg_left hw (norm_nonneg c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.either (h : Twins a S J l k f b) :
    Broad a S J (avg f b) ∨ Broad a S J (imag f b) := by
  obtain ⟨r,hr,hr'⟩ := minimize a S (rows J) (avg f b)
  obtain ⟨s,hs,hs'⟩ := minimize a S (rows J) (imag f b)
  rcases le_or_gt (1/2) (osc a S (avg f b-r)) with he|he
  · exact Or.inl (broad_of_opt hr' hr he)
  refine Or.inr (broad_of_opt hs' hs ?_)
  have ht : avg f b-r + Complex.I • (imag f b-s) - f ∈ rows J := by
    have hh : avg f b-r + Complex.I • (imag f b-s) - f = -(r + Complex.I • s) := by
      rw [smul_sub,sub_add_sub_comm,reconstruct]
      abel
    rw [hh]
    exact (rows _).neg_mem ((rows _).add_mem hr ((rows _).smul_mem _ hs))
  have hh := (h.left.opt.le ht).trans (osc_add ..)
  rw [osc_smul,Complex.norm_I,one_mul,h.left.width] at hh
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.broad (h : Twins a S J l k f b) :
    ∃ u v, Twins a S J l k u v ∧ Broad a S J (avg u v) := by
  rcases h.either with hu|hv
  · exact ⟨f,b,h,hu⟩
  exact ⟨_,_,h.rotate,hv⟩

structure Adapted (a : ι → Coordinate P) (S : Finset ℂ) (J : Finset ι)
    (x y u : ι → ℂ) (t d : ℝ) : Prop where
  broad : Broad a S J x
  size : osc a S x ≤ 1
  shear : |t| ≤ 4
  pos : 0 < d
  le : d ≤ 1
  width : osc a S u = 1
  real : RealRow a u
  vert : Optimal a S (extendSpace J x) u
  rel : y - ((t:ℂ) • x + (d:ℂ) • u) ∈ rows J

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem adapt (hfid : Faithful a S univ) (hj : Reflects a J)
    (hx : RealRow a f) (hy : RealRow a b)
    (h₁ : osc a S f ≤ 1) (h₂ : osc a S b ≤ 1)
    (hw : Broad a S J f) (hne : b ∉ extendSpace J f) :
    ∃ u t d, Adapted a S J f b u t d := by
  obtain ⟨r,hr,hr',hb,ho⟩ := minimize_real S (hj.stable hx) hy
  obtain ⟨t,ht⟩ := hj.real_coeff hfid hx hr' hr
  let d := osc a S (b-r)
  have hp : 0 < d := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro he
    have hh := hfid _ (rows_iff.mpr (by simp)) he.symm
    exact hne ((sub_eq_zero.mp hh).symm ▸ hr)
  have hd : d ≤ 1 := (ho.le (b:=b) (by simpa)).trans h₂
  have ht' := hw _ _ ht
  rw [Complex.norm_real,Real.norm_eq_abs] at ht'
  have hrb := osc_sub a S b (b-r)
  rw [sub_sub_cancel] at hrb
  let u := ((d⁻¹:ℝ):ℂ) • (b-r)
  refine ⟨u,t,d,hw,h₁,by unfold d at hd;linarith,hp,hd,?_,
    RealRow.scale hb,ho.scale _,?_⟩
  · unfold u
    rw [osc_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  unfold u
  rw [Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne'), add_comm,← sub_sub,sub_sub_cancel]
  exact ht

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.point (h : Adapted a S J x y z' τ δ) {j : ι} (hj : j ∉ J) :
    y j = τ * x j + δ * z' j := sub_eq_zero.mp (h.rel j hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.mem (h : Adapted a S J x y z' τ δ) (hj : J ⊆ I)
    (hx : x ∈ rows I) (hy : y ∈ rows I) : z' ∈ rows I := by
  intro j he
  have hh := h.point (fun hh => he (hj hh))
  rw [hy _ he,hx _ he,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr h.pos.ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.coeff (h : Adapted a S J x y z' τ δ)
    (hb : b - (α • x + μ • z') ∈ rows J) :
    ‖α‖ ≤ 4 * osc a S b ∧ ‖μ‖ ≤ osc a S b := by
  have he : b - μ • z' - α • x ∈ rows J := by rw [sub_sub,add_comm];exact hb
  have hm := h.vert μ b (extend_mem.mpr ⟨α,he⟩)
  rw [h.width,mul_one] at hm
  refine ⟨(h.broad _ _ he).trans ?_,hm⟩
  have hh := osc_sub a S b (μ • z')
  rw [osc_smul,h.width,mul_one] at hh
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.expand (h : Adapted a S J x y z' τ δ)
    (hb : b - (α • x + μ • y) ∈ rows J) :
    ∃ c d : ℂ, b - (c • x + d • z') ∈ rows J ∧
      ‖c‖ ≤ 4 * osc a S b ∧ ‖d‖ ≤ osc a S b := by
  have he : b - ((α + μ*τ) • x + (μ*δ) • z') ∈ rows J := by
    intro j hj
    have ht := sub_eq_zero.mp (hb j hj)
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ht,h.point hj]
    ring
  exact ⟨_,_,he,h.coeff he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def EigenPair (a : ι → Coordinate P) (G : Motion → Prop) (l k : ι) : Prop :=
  ∀ g, G g → (a k).slope g = conj ((a l).slope g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def PlaneAction (a : ι → Coordinate P) (J : Finset ι) (g : Motion)
    (x y : ι → ℂ) (c : ℂ) : Prop :=
  ∀ j ∉ J, x j * (a j).slope g = c.re * x j - c.im * y j ∧
    y j * (a j).slope g = c.im * x j + c.re * y j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.act (h : Twins a S J l k f b) (hp : EigenPair a G l k) (hg : G g) :
    PlaneAction a J g (avg f b) (imag f b) ((a l).slope g) := by
  intro j hj
  let c := (a l).slope g
  let u := (a j).slope g
  let x := avg f b j
  let y := imag f b j
  have hf : (x+Complex.I*y)*u = (c.re+c.im*Complex.I)*(x+Complex.I*y) := by
    have he : x + Complex.I*y = f j := congrFun (reconstruct f b) j
    rw [he,Complex.re_add_im]
    by_cases e : j = l
    · subst j;exact mul_comm ..
    rw [h.left.mem _ (by simp [hj,e]),zero_mul,mul_zero]
  have hb : (x-Complex.I*y)*u = (c.re-c.im*Complex.I)*(x-Complex.I*y) := by
    have he : x - Complex.I*y = b j := congrFun (reconstruct' f b) j
    have hc : (c.re:ℂ)-c.im*Complex.I = conj c := by
      simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg] using congrArg (starRingEnd ℂ) (Complex.re_add_im c)
    rw [he,hc,← hp g hg]
    by_cases e : j = k
    · subst j;exact mul_comm ..
    rw [h.right.mem _ (by simp [hj,e]),zero_mul,mul_zero]
  change x*u = c.re*x-c.im*y ∧ y*u = c.im*x+c.re*y
  constructor
  · linear_combination hf/2 + hb/2 + c.im*y*Complex.I_mul_I
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination hf/2 - hb/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def low (c : ℂ) (τ δ : ℝ) := (1+τ^2)*c.im/δ

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PlaneAction.adapt (h : PlaneAction a J g x y α)
    (he : ∀ j ∉ J, y j = τ * x j + δ * z' j) (hp : 0 < δ) :
    ∀ j ∉ J,
      x j * (a j).slope g =
        ((α.re-τ*α.im:ℝ):ℂ)*x j + ((-δ*α.im:ℝ):ℂ)*z' j ∧
      z' j * (a j).slope g =
        (low α τ δ:ℂ)*x j + ((α.re+τ*α.im:ℝ):ℂ)*z' j := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := h j hj
  rw [he j hj] at h₁ h₂
  unfold low
  push_cast
  constructor
  · linear_combination h₁
  have hd : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  linear_combination h₂ - (τ:ℂ) * h₁

end Layers
end Erdos89.Scale

end
end


/- NearLayer -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_scaled (w : κ → ι → ℂ) (c : κ → ℂ) (d : ℂ) :
    combineRows (fun j => d • w j) c = d • combineRows w c := by
  simp only [combineRows,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layer_scaled {D H : ℝ} {b : Motion → κ → κ → ℂ}
    (hs : Fintype.card κ = I.card)
    (hw : ∀ j, w j ∈ rows (J ∪ I))
    (hr : ∀ j, RealRow a (w j))
    (hh : ∀ j, osc a S (w j) ≤ D) (hp : 0 < H) (hd : H*D ≤ L)
    (he : ∀ f ∈ rows (J ∪ I), ∃ c, f - combineRows w c ∈ rows J ∧ ‖c‖ ≤ H * osc a S f)
    (ha : ∀ g, G g → ∀ j, moved a g (w j) - combineRows w (b g j) ∈ rows J)
    (hb : ∀ g, G g → ∀ j, ‖b g j‖ ≤ L) :
    ∃ w', Layer a S G J I L w' b := by
  refine ⟨fun j => (H:ℂ) • w j,hs,fun j => (rows _).smul_mem _ (hw j),
    fun j => RealRow.scale (hr j),?_,?_,?_,hb⟩
  · intro j
    rw [osc_smul,Complex.norm_real,norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left (hh j) hp.le).trans hd
  · intro f hf
    obtain ⟨c,hc,hc'⟩ := he _ hf
    refine ⟨(H:ℂ)⁻¹ • c,?_,?_⟩
    · rw [rows_scaled,combine_smul,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
      exact hc
    rw [norm_smul,norm_inv,Complex.norm_real,norm_of_nonneg hp.le]
    exact (inv_mul_le_iff₀ hp).mpr hc'
  intro g hg j
  rw [move_smul,rows_scaled,← smul_sub]
  exact (rows _).smul_mem _ (ha _ hg j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Layer.weaken {b : Motion → κ → κ → ℂ}
    (h : Layer a S G J I L w b) (hd : L ≤ D) : Layer a S G J I D w b :=
  { h with size := fun j => (h.size j).trans hd
           coeff := fun g hg j => (h.coeff g hg j).trans hd }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def two {X : Type*} (x y : X) (i : Bool) := if i then x else y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem two_left {X : Type*} (x y : X) : two x y true = x := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem two_right {X : Type*} (x y : X) : two x y false = y := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two_norm {X : Type*} [NormedAddCommGroup X] {x y : X}
    (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ H) : ‖two x y‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro (_|_)
  · exact hy
  exact hx

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_two (x y : ι → ℂ) (c d : ℂ) :
    combineRows (two x y) (two c d) = c • x + d • y := by
  rw [combineRows,Fintype.sum_bool]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem matrix_two (b : Bool → Bool → ℂ) (x : Bool → ℝ) (j : Bool) :
    matrix b x j = (b j true).re * x true + (b j false).re * x false := by
  simp [matrix_apply,readings_apply]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two_layer {b : Motion → Bool → Bool → ℂ} (hne : l ≠ k)
    (hx : x ∈ rows (J ∪ {l,k})) (hy : y ∈ rows (J ∪ {l,k}))
    (hx' : RealRow a x) (hy' : RealRow a y)
    (h₁ : osc a S x ≤ D) (h₂ : osc a S y ≤ D)
    (hp : 0 < H) (hd : H*D ≤ L)
    (he : ∀ f ∈ rows (J ∪ {l,k}), ∃ c d : ℂ,
      f - (c • x + d • y) ∈ rows J ∧ ‖c‖ ≤ H * osc a S f ∧ ‖d‖ ≤ H * osc a S f)
    (ha : ∀ g, G g → ∀ j, moved a g (two x y j) -
      (b g j true • x + b g j false • y) ∈ rows J)
    (hb : ∀ g, G g → ∀ j, ‖b g j‖ ≤ L) :
    ∃ w', Layer a S G J {l,k} L w' b := by
  apply layer_scaled (w:=two x y) (by rw [card_pair hne,Fintype.card_bool])
    (fun j => by cases j; exact hy; exact hx)
    (fun j => by cases j; exact hy'; exact hx')
    (fun j => by cases j; exact h₂; exact h₁) hp hd _ _ hb
  · intro f hf
    obtain ⟨c,d,hh,hc,hd⟩ := he _ hf
    exact ⟨_,by rw [combine_two];exact hh,two_norm hc hd⟩
  intro g hg j
  rw [combineRows,Fintype.sum_bool]
  exact ha g hg j

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

structure Tests (e : β → (β → ℝ) → ℂ) : Prop where
  sub : ∀ j x y, e j (x-y) = e j x - e j y
  upper : ∀ j x, ‖e j x‖ ≤ 2 * ‖x‖
  lower : ∀ x r, 0 ≤ r → (∀ j, ‖e j x‖ ≤ r) → ‖x‖ ≤ r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def testReal (i : β) (x : β → ℝ) : ℂ := x i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tests_real : Tests (testReal (β:=β)) where
  sub _ _ _ := by simp [testReal]
  upper j x := by
    rw [testReal,Complex.norm_real];linarith [norm_le_pi_norm x j,norm_nonneg x]
  lower x r hr he := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro j
    simpa only [testReal,Complex.norm_real] using he j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def testComplex (_ : Bool) (x : Bool → ℝ) : ℂ := x true + x false * Complex.I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tests_complex : Tests testComplex where
  sub _ _ _ := by simp [testComplex];ring
  upper _ x := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
    linarith [norm_le_pi_norm x true,norm_le_pi_norm x false]
  lower x r hr he := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    rintro (_|_)
    · simpa [testComplex] using (Complex.abs_im_le_norm _).trans (he true)
    simpa [testComplex] using (Complex.abs_re_le_norm _).trans (he true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Models (e : β → (β → ℝ) → ℂ) (q : ℝ) (c : ℂ) (A : β → β → ℂ) : Prop :=
  ∀ j x, ‖e j (matrix A x) - c * e j x‖ ≤ exp (-level q 110)*‖x‖

variable {e : β → (β → ℝ) → ℂ} {A A' : β → β → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Models.upper (h : Models e q α A) (ht : Tests e)
    (hN : Large N q C) (hc : Band q α) (x : β → ℝ) :
    ‖matrix A x‖ ≤ 3 * exp (level q 1) * ‖x‖ := by
  apply ht.lower _ _ (by positivity)
  intro j
  have hv := norm_le_norm_add_norm_sub (α * e j x) (e j (matrix A x))
  rw [norm_sub_rev,norm_mul] at hv
  have hu := mul_le_mul (hc.relax hN).1 (ht.upper j x) (norm_nonneg _) (exp_pos _).le
  have he : exp (-level q 110) ≤ exp (level q 1) :=
    exp_le_exp.mpr ((neg_nonpos.mpr (level_pos ..).le).trans (level_pos ..).le)
  linarith [h j x,mul_le_mul_of_nonneg_right he (norm_nonneg x)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Models.lower (h : Models e q α A) (ht : Tests e)
    (hN : Large N q C) (hc : Band q α) (x : β → ℝ) :
    ‖x‖ ≤ 3 * exp (level q 1) * ‖matrix A x‖ := by
  have hv : ‖x‖ ≤ exp (level q 1) * (2 * ‖matrix A x‖ + exp (-level q 110) * ‖x‖) := by
    apply ht.lower _ _ (by positivity)
    intro j
    have hm := le_mul_of_one_le_left (norm_nonneg (e j x)) (hc.relax hN).2
    rw [mul_comm ‖α‖,mul_assoc,← norm_mul] at hm
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (ht.upper _ _) (h _ _))
  have he : 3 * exp (level q 1) * exp (-level q 110) ≤ 1 := by
    apply le_trans _ exp_zero.le
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hN.step (show (1:ℝ)+1 ≤ 110 by norm_num),hN.tall (le_refl 1)]
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg x)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Models.close (h : Models e q α A) (h' : Models e q μ A') (ht : Tests e)
    (hN : Large N q C) (hc : ‖α-μ‖ ≤ exp (-level q 90)) (x : β → ℝ) :
    ‖matrix A x - matrix A' x‖ ≤ exp (-level q 89) / 2 * ‖x‖ := by
  apply ht.lower _ _ (by positivity)
  intro j
  have he : e j (matrix A x - matrix A' x) =
      (e j (matrix A x) - α * e j x) - (e j (matrix A' x) - μ * e j x) +
      (α-μ)*e j x := by rw [ht.sub];ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  apply (add_le_add (norm_sub_le_of_le (h _ _) (h' _ _))
    (mul_le_mul hc (ht.upper _ _) (norm_nonneg _) (exp_pos _).le)).trans
  have hh : 8 * exp (-level q 90) ≤ exp (-level q 89) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hN.step (show (89:ℝ)+1 ≤ 90 by norm_num),hN.tall (show (1:ℝ) ≤ 89 by norm_num)]
  have ho := exp_le_exp.mpr (neg_le_neg (hN.level_mono (show (90:ℝ) ≤ 110 by norm_num)))
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg x),
    mul_le_mul_of_nonneg_right ho (norm_nonneg x)]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem local_of_tests {D : Motion → β → β → ℂ} (ht : Tests e)
    (hN : Large P.card q C) (hf : Family P q a S G) (hl : l ∈ I)
    (hh : ∀ g, G g → Models e q ((a l).slope g) (D g)) :
    LocalBounds a G q I D where
  upper g hg := (hh g hg).upper ht hN (hf.band _ hg _)
  lower g hg := (hh g hg).lower ht hN (hf.band _ hg _)
  close g hg g' hg' hc := (hh g hg).close (hh g' hg') ht hN (hc _ hl)

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def line (c : ℂ) (_ _ : Unit) := c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def plane (c : ℂ) : Bool → Bool → ℂ :=
  two (two c.re (-c.im:ℂ)) (two c.im c.re)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem line_models (q : ℝ) (hc : α.im = 0) : Models testReal q α (line α) := by
  intro j x
  have he := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hc)
  simp [testReal,matrix_apply,line,readings_apply,he,show j = default from Subsingleton.elim ..]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plane_models (q : ℝ) (c : ℂ) : Models testComplex q c (plane c) := by
  intro j x
  have he : testComplex j (matrix (plane c) x) = c * testComplex j x := by
    simp only [testComplex,matrix_two,plane,two_left,two_right,Complex.neg_re,Complex.ofReal_re]
    push_cast
    conv => rhs; lhs; rw [← Complex.re_add_im c]
    linear_combination -c.im * x false * Complex.I_mul_I
  rw [he,sub_self,norm_zero]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plane_coeff (c : ℂ) (j : Bool) : ‖plane c j‖ ≤ ‖c‖ := by
  cases j
  · apply two_norm <;> simp [Complex.abs_re_le_norm,Complex.abs_im_le_norm]
  apply two_norm <;> simp [Complex.abs_re_le_norm,Complex.abs_im_le_norm]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PlaneAction.rows (h : PlaneAction a J g x y α) (i : Bool) :
    moved a g (two x y i) - (plane α i true • x + plane α i false • y) ∈ rows J := by
  intro j hj
  obtain ⟨hu,hv⟩ := h j hj
  cases i <;> simp [moved,plane,hu,hv,sub_eq_add_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem line_layer (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : UnitRow a S J l f) (hf : RealRow a f)
    (hr : ∀ g, G g → ((a l).slope g).im = 0) (hp : 1 ≤ p) :
    (∃ w, Layer a S G J {l} (exp (level q p)) w (fun g => line ((a l).slope g))) ∧
    LocalBounds a G q {l} (fun g => line ((a l).slope g)) := by
  refine ⟨⟨fun _ => f,by simp,fun _ => rows_mono (by grind) h.mem,fun _ => hf,
    fun _ => h.width.trans_le (one_le_exp (level_pos ..).le),?_,?_,?_⟩,
    local_of_tests tests_real hN hs.family (mem_singleton_self l)
    (fun g hg => line_models q (hr _ hg))⟩
  · intro b hb
    obtain ⟨c,hc,hw⟩ := h.expand (rows_mono (by grind) hb)
    refine ⟨fun _ => c,?_,?_⟩
    · simpa [combineRows]
    apply (pi_norm_le_iff_of_nonneg (osc_nonneg ..)).mpr
    exact fun _ => hw
  · intro g _ j
    simpa [combineRows,line,residual] using (rows_residual (a:=a) (g:=g) h.mem)
  intro g hg j
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  exact fun _ => ((hs.family.band _ hg l).relax hN).1.trans
    (exp_le_exp.mpr (hN.level_mono hp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exact_plane (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : Twins a S J l k f b) (hp : EigenPair a G l k)
    (ht : 1 ≤ p)
    (he : ∀ r ∈ rows (J ∪ {l,k}), ∃ c d : ℂ,
      r - (c • avg f b + d • imag f b) ∈ rows J ∧
      ‖c‖ ≤ exp (level q p)*osc a S r ∧ ‖d‖ ≤ exp (level q p)*osc a S r) :
    (∃ w, Layer a S G J {l,k} (exp (level q p)) w (fun g => plane ((a l).slope g))) ∧
    LocalBounds a G q {l,k} (fun g => plane ((a l).slope g)) := by
  refine ⟨two_layer h.ne h.avg_mem h.imag_mem h.avg_real h.imag_real h.avg_size
    h.imag_size (exp_pos _) (mul_one _).le he (fun _ hg => (h.act hp hg).rows) ?_,
    local_of_tests tests_complex hN hs.family (mem_insert_self l {k})
      (fun _ _ => plane_models q _)⟩
  intro g hg j
  apply (plane_coeff ..).trans
  exact ((hs.family.band _ hg l).relax hN).1.trans (exp_le_exp.mpr (hN.level_mono ht))

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.flip (h : Twins a S J l k f b) : Twins a S J k l b f :=
  ⟨h.right,h.left,h.refl.flip,h.ne.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.extract (h : Twins a S J l k f b) (hr : r - (α • f + μ • b) ∈ rows J)
    (g : Motion) : ‖α‖ * ‖(a l).slope g - (a k).slope g‖ ≤ osc a S (residual a g k r) := by
  rw [← norm_mul]
  apply h.left.bound
  intro j hj
  have hr' := sub_eq_zero.mp (hr j hj)
  simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,hr']
  by_cases h₁ : j = l
  · subst j;rw [h.right_zero];ring
  rw [h.left.mem _ (by simp [hj,h₁])]
  by_cases h₂ : j = k
  · subst j;ring
  rw [h.right.mem _ (by simp [hj,h₂])]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Twins.weight (h : Twins a S J l k f b) (hr : r - (α • f + μ • b) ∈ rows J)
    (hs : State a univ q S G v) (hN : Large P.card q C)
    (hg : G g) (he : exp (-level q p) ≤ ‖(a l).slope g - (a k).slope g‖) :
    ‖α‖ ≤ exp (level q p + level q 16) * osc a S r := by
  rw [exp_add,mul_assoc,show exp (level q p) = (exp (-level q p))⁻¹ by rw [exp_neg,inv_inv],
    le_inv_mul_iff₀ (exp_pos _)]
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
  exact (h.extract hr g).trans (hs.action hN _ hg _ (rows_iff.mpr (by simp)) k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plane_layer (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : Twins a S J l k f b) (hp : EigenPair a G l k) (hg : G g)
    (hgap : exp (-level q p) ≤ |((a l).slope g).im|) (ht : 16 ≤ p) (hp' : p+1 ≤ L) :
    (∃ w, Layer a S G J {l,k} (exp (level q L)) w (fun g => plane ((a l).slope g))) ∧
    LocalBounds a G q {l,k} (fun g => plane ((a l).slope g)) := by
  apply exact_plane hN hs h hp (by linarith)
  intro r hr
  obtain ⟨c,d,he⟩ := h.expand hr
  have hgap' : exp (-level q p) ≤ ‖(a l).slope g - (a k).slope g‖ := by
    rw [hp g hg,Complex.sub_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [exp_pos (-level q p)]
  have hc := h.weight he hs hN hg hgap'
  rw [add_comm (c • f)] at he
  rw [norm_sub_rev] at hgap'
  have hd := h.flip.weight he hs hN hg hgap'
  have hu : 2 * exp (level q p + level q 16) ≤ exp (level q L) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hN.step hp',hN.tall (show 1 ≤ p by linarith),hN.level_mono ht]
  have hb := mul_le_mul_of_nonneg_right hu (osc_nonneg a S r)
  rw [add_comm (d • b),change_pair] at he
  refine ⟨_,_,he,?_,?_⟩
  · linarith [norm_add_le c d]
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith [norm_sub_le c d]

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

structure Near (q : ℝ) (c : ℂ) (A : Bool → Bool → ℂ) : Prop where
  real : ∀ i j, (A i j).im = 0
  diag : ∀ i, ‖A i i - c‖ ≤ exp (-level q 800)
  top : ‖A true false‖ ≤ exp (-level q 800)
  bot : ‖A false true‖ ≤ exp (-level q 115)

variable {A : Bool → Bool → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Near.est (h : Near q α A) (hN : Large N q C) (i j : Bool) :
    ‖A i j - (if j = i then α else 0)‖ ≤ exp (-level q 115) := by
  have he := exp_le_exp.mpr (neg_le_neg (hN.level_mono (show (115:ℝ) ≤ 800 by norm_num)))
  cases i <;> cases j <;> simp only [if_true,Bool.false_eq_true,Bool.true_eq_false,
    if_false,sub_zero]
  · exact (h.diag _).trans he
  · exact h.bot
  · exact h.top.trans he
  exact (h.diag _).trans he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Near.models (h : Near q α A) (hN : Large N q C) : Models testReal q α A := by
  intro i x
  have hr (j) := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (h.real i j))
  have he : testReal i (matrix A x) - α * testReal i x =
      (A i true - (if true = i then α else 0)) * x true +
      (A i false - (if false = i then α else 0)) * x false := by
    rw [testReal,matrix_two,testReal]
    push_cast
    rw [hr,hr]
    cases i <;> simp <;> ring
  have hu (j) : ‖(A i j - (if j = i then α else 0)) * (x j:ℂ)‖ ≤
      exp (-level q 115) * ‖x‖ := by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (h.est hN _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (exp_pos _).le
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (hu true) (hu false)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self]
  linarith [hN.step (show (110:ℝ)+1 ≤ 115 by norm_num),hN.tall (show (1:ℝ) ≤ 110 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Near.coeff (h : Near q α A) (hc : Band q α) (hN : Large N q C)
    (hp : 2 ≤ p) (i : Bool) : ‖A i‖ ≤ exp (level q p) := by
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro j
  let c := if j = i then α else 0
  have he := norm_le_norm_add_norm_sub c (A i j)
  rw [norm_sub_rev] at he
  have hh : ‖c‖ ≤ exp (level q 1) := by
    unfold c
    split
    · exact (hc.relax hN).1
    rw [norm_zero];positivity
  apply he.trans
  apply (add_le_add hh (h.est hN i j)).trans
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [level_pos q 1,level_pos q 115])]
  linarith [hN.step (show 1+1 ≤ p by linarith),hN.tall (le_refl 1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def skew (q τ δ : ℝ) (c : ℂ) : Bool → Bool → ℂ :=
  two (two ((c.re-τ*c.im:ℝ):ℂ) ((exp (level q 120)*(-δ*c.im):ℝ):ℂ))
      (two ((low c τ δ / exp (level q 120):ℝ):ℂ) ((c.re+τ*c.im:ℝ):ℂ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skew_diag (hN : Large N q C) (ht : |τ| ≤ 4) (hc : |α.im| ≤ exp (-level q 900)) :
    ‖((α.re + τ*α.im:ℝ):ℂ) - α‖ ≤ exp (-level q 800) := by
  have he : ((α.re + τ*α.im:ℝ):ℂ) - α = ((τ:ℂ)-Complex.I)*α.im := by
    push_cast
    linear_combination Complex.re_add_im α
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs : ‖(τ:ℂ)-Complex.I‖ ≤ 5 := by
    apply (norm_sub_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I];linarith
  apply (mul_le_mul hs hc (abs_nonneg _) (by norm_num)).trans
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hN.step (show (800:ℝ)+1 ≤ 900 by norm_num),hN.tall (show (1:ℝ) ≤ 800 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_skew (hN : Large N q C) (ht : |τ| ≤ 4) (hd : |δ| ≤ 1)
    (hc : |α.im| ≤ exp (-level q 900)) (hb : |low α τ δ| ≤ 4 * exp (level q 17)) :
    Near q α (skew q τ δ α) where
  real i j := by cases i <;> cases j <;> simp only [skew,two_left,two_right,Complex.ofReal_im]
  diag i := by
    cases i
    · exact skew_diag hN ht hc
    simpa [skew,sub_eq_add_neg] using
      skew_diag hN (show |-τ| ≤ 4 by rwa [abs_neg]) hc
  top := by
    rw [skew,two_left,two_right,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_mul,abs_neg,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hd hc (abs_nonneg _) zero_le_one)
      (exp_pos _).le).trans
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hN.step (show (800:ℝ)+1 ≤ 900 by norm_num),
      hN.level_mono (show (120:ℝ) ≤ 800 by norm_num),level_pos q 800]
  bot := by
    rw [skew,two_right,two_left,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (exp_pos _)]
    apply (div_le_div_of_nonneg_right hb (exp_pos _).le).trans
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hN.step (show (115:ℝ)+1 ≤ 120 by norm_num),
      hN.level_mono (show (17:ℝ) ≤ 115 by norm_num),hN.tall (show (1:ℝ) ≤ 115 by norm_num)]

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

variable {r s d : ι → ℂ} {l k : ι} {α μ : ℂ} {N : ℕ}

variable {x y z' : ι → ℂ} {τ δ H : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.low_bound (h : Adapted a S J x y z' τ δ)
    (hs : State a univ q S G v) (hN : Large P.card q C)
    (ha : PlaneAction a J g x y α) (hg : G g) :
    |low α τ δ| ≤ 4 * exp (level q 17) := by
  have hm : moved a g z' - ((low α τ δ:ℂ) • x +
      ((α.re+τ*α.im:ℝ):ℂ) • z') ∈ rows J := by
    intro j hj
    exact sub_eq_zero.mpr ((ha.adapt (fun _ => h.point) h.pos _ hj).2)
  have ht := (h.coeff hm).1
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := (hs.action hN).bound hN (hs.family.band g hg) hg
    (f:=z') (rows_iff.mpr (by simp))
  rwa [h.width,mul_one] at hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.skew_action (h : Adapted a S J x y z' τ δ)
    (ha : PlaneAction a J g x y α) (q : ℝ) (i : Bool) :
    moved a g (two ((exp (level q 120):ℂ) • x) z' i) -
      (skew q τ δ α i true • (exp (level q 120):ℂ) • x +
       skew q τ δ α i false • z') ∈ rows J := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := ha.adapt (fun _ => h.point) h.pos j hj
  rw [Pi.sub_apply, sub_eq_zero]
  have hp := Complex.ofReal_ne_zero.mpr (exp_pos (level q 120)).ne'
  cases i
  · simp only [moved,two_right,skew,two_left,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₂]
    rw [Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ hp]
  simp only [moved,two_right,skew,two_left,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_assoc,h₁,Complex.ofReal_mul (exp _)]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Adapted.skew_expand (h : Adapted a S J x y z' τ δ)
    (hb : b - (α • x + μ • y) ∈ rows J) (q : ℝ) :
    ∃ c d : ℂ, b - (c • (exp (level q 120):ℂ) • x + d • z') ∈ rows J ∧
      ‖c‖ ≤ 4 * osc a S b ∧ ‖d‖ ≤ 4 * osc a S b := by
  obtain ⟨c,d,he,hc,hd⟩ := h.expand hb
  let F := exp (level q 120)
  refine ⟨c/F,d,?_,?_,by linarith [osc_nonneg a S b]⟩
  · rwa [smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')]
  rw [norm_div,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
  exact (div_le_self (norm_nonneg _) (one_le_exp (level_pos ..).le)).trans hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skew_layer (hN : Large P.card q C) (hs : State a univ q S G v)
    (h : Twins a S J l k f b) (hp : EigenPair a G l k) (hj : Reflects a J)
    (hc : ∀ g, G g → |((a l).slope g).im| ≤ exp (-level q 900)) (ht : 121 ≤ p) :
    ∃ w B, Layer a S G J {l,k} (exp (level q p)) w B ∧ LocalBounds a G q {l,k} B ∧
      ∀ g, G g → Near q ((a l).slope g) (B g) := by
  obtain ⟨u,v,hu,hw⟩ := h.broad
  obtain ⟨z,τ,δ,ha⟩ := adapt hs.faithful hj hu.avg_real hu.imag_real
    hu.avg_size hu.imag_size hw hu.indep
  let B := fun g => skew q τ δ ((a l).slope g)
  have he (g) (hg : G g) : Near q ((a l).slope g) (B g) :=
    near_skew hN ha.shear (by rw [abs_of_pos ha.pos];exact ha.le) (hc _ hg)
      (ha.low_bound hs hN (hu.act hp hg) hg)
  have h₁ : osc a S ((exp (level q 120):ℂ) • avg u v) ≤ exp (level q 120) := by
    rw [osc_smul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le hu.avg_size
  have h₂ : osc a S z ≤ exp (level q 120) :=
    ha.width.trans_le (one_le_exp (level_pos ..).le)
  have hd : 4 * exp (level q 120) ≤ exp (level q p) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hN.step (show 120+1 ≤ p by linarith),hN.tall (show (1:ℝ) ≤ 120 by norm_num)]
  have hm : ∃ w, Layer a S G J {l,k} (exp (level q p)) w B := by
    apply two_layer hu.ne ((rows _).smul_mem _ hu.avg_mem)
      (ha.mem subset_union_left hu.avg_mem hu.imag_mem)
      (RealRow.scale hu.avg_real) ha.real h₁ h₂ (by norm_num) hd _
      (fun g hg => ha.skew_action (hu.act hp hg) q)
      (fun g hg => (he _ hg).coeff (hs.family.band _ hg l) hN (by linarith))
    intro r hr
    obtain ⟨c,d,ht⟩ := hu.span hr
    exact ha.skew_expand ht q
  obtain ⟨w,hwm⟩ := hm
  exact ⟨w,B,hwm,local_of_tests tests_real hN hs.family (mem_insert_self l {k})
    (fun g hg => (he _ hg).models hN),he⟩

end Layers
end Erdos89.Scale

end
end
