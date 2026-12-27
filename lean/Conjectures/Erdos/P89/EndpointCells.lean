import Mathlib
import Conjectures.Erdos.P89.FitPosterior

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- EndpointCells -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

variable {Ω α β γ δ : Type*} (p : Law Ω)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def marginal (X : Ω → α) : Law α :=
  ⟨p.values X,p.mass X,fun _ h => p.mass_pos h,p.mass_total X⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_marginal (X : Ω → α) (f : α → ℝ) :
    (p.marginal X).avg f = p.avg (fun z => f (X z)) :=
  (p.avg_factors X f).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem marginal_id_mass (X : Ω → α) (i : α) :
    (p.marginal X).mass id i = p.mass X i := by
  rw [mass_indicator,avg_marginal,← mass_indicator]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem marginal_mass (X : Ω → α) (Y : α → β) (j : β) :
    (p.marginal X).mass Y j = p.mass (fun z => Y (X z)) j := by
  rw [mass_indicator,avg_marginal,← mass_indicator]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem marginal_ent (X : Ω → α) (Y : α → β) :
    (p.marginal X).ent Y = p.ent (fun z => Y (X z)) := by
  simp only [ent,avg_marginal,marginal_mass]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def given (Y : Ω → β) (j : β) : Law Ω :=
  if h : j ∈ p.values Y then
    { space := p.fiber Y j
      wt := fun z => p.wt z / p.mass Y j
      pos := fun _ hz => div_pos (p.pos _ (p.mem_fiber.mp hz).1) (p.mass_pos h)
      total := by
        rw [← Finset.sum_div]
        exact div_self (p.mass_pos h).ne' }
  else p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem given_space {Y : Ω → β} {j : β} (h : j ∈ p.values Y) :
    (p.given Y j).space = p.fiber Y j := by simp [given,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem given_wt {Y : Ω → β} {j : β} (h : j ∈ p.values Y) (z : Ω) :
    (p.given Y j).wt z = p.wt z / p.mass Y j := by simp [given,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem given_mass {Y : Ω → β} {j : β} (h : j ∈ p.values Y) (X : Ω → α) (i : α) :
    (p.given Y j).mass X i = p.mass (joint X Y) (i,j) / p.mass Y j := by
  simp only [mass,fiber,given_space _ h,given_wt _ h,← sum_div,filter_filter,joint,
    Prod.mk.injEq,and_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem given_values {Y : Ω → β} {j : β} (h : j ∈ p.values Y) (X : Ω → α) :
    (p.given Y j).values X = p.after X Y j := by rw [values,given_space _ h]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_given (Y : Ω → β) (f : β → Ω → ℝ) :
    (p.marginal Y).avg (fun j => (p.given Y j).avg (f j)) = p.avg (fun z => f (Y z) z) := by
  unfold avg marginal
  dsimp only
  rw [← p.sum_fibers Y (fun z => p.wt z * f (Y z) z)]
  apply sum_congr rfl
  intro j hj
  rw [given_space _ hj,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [given_wt _ hj,(p.mem_fiber.mp hz).2,← mul_assoc,mul_div_cancel₀ _ (p.mass_pos hj).ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem avg_posterior (X : Ω → α) (Y : Ω → β) (g : β → α → ℝ) :
    (p.marginal Y).avg (fun j => ((p.given Y j).marginal X).avg (g j)) =
      p.avg (fun z => g (Y z) (X z)) := by
  simp only [avg_marginal (p.given _ _)]
  exact p.avg_given Y (fun j z => g j (X z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem entropy_given (X : Ω → α) (Y : Ω → β) :
    (p.marginal Y).avg (fun j => (p.given Y j).ent X) = p.cond X Y := by
  unfold cond ent
  rw [p.avg_given,← p.avg_sub]
  apply p.avg_congr
  intro z hz
  rw [p.given_mass (p.val_mem Y hz),log_div (show p.mass (joint X Y) (X z,Y z) ≠ 0 from (p.observed (joint X Y) hz).ne') (p.observed Y hz).ne']
  unfold joint
  ring

end Erdos89.Law

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

variable {Ω α β γ δ : Type*} (p : Law Ω)

variable (X : Ω → α) (Y : Ω → β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def productMass (z : α × β) := p.mass X z.1 * p.mass Y z.2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def infoRatio (z : α × β) := p.productMass X Y z / p.mass (joint X Y) z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem joint_subset :
    p.values (joint X Y) ⊆ p.values X ×ˢ p.values Y := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hz
  exact mem_product.mpr ⟨p.val_mem X hx,p.val_mem Y hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem productMass_nn (z : α × β) : 0 ≤ p.productMass X Y z :=
  mul_nonneg (p.mass_nonneg _ _) (p.mass_nonneg _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem productMass_pos {z : α × β} (hz : z ∈ p.values (joint X Y)) :
    0 < p.productMass X Y z := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (p.joint_subset X Y hz)
  exact mul_pos (p.mass_pos h₁) (p.mass_pos h₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_pos {z : α × β} (hz : z ∈ p.values (joint X Y)) :
    0 < p.infoRatio X Y z := div_pos (p.productMass_pos X Y hz) (p.mass_pos hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cancel_ratio {z : α × β} (hz : z ∈ p.values (joint X Y)) :
    p.mass (joint X Y) z * p.infoRatio X Y z = p.productMass X Y z :=
  mul_div_cancel₀ _ (p.mass_pos hz).ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_mean :
    (p.marginal (joint X Y)).avg (p.infoRatio X Y) ≤ 1 := by
  unfold avg marginal
  dsimp only
  rw [sum_congr rfl (fun _ hz => p.cancel_ratio X Y hz)]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=p.productMass X Y)
    (p.joint_subset X Y) (fun i _ _ => p.productMass_nn X Y i)
  simp only [sum_product,productMass,← mul_sum,p.mass_total,mul_one] at hs
  exact hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_log :
    (p.marginal (joint X Y)).avg (fun z => log (p.infoRatio X Y z)) = -p.info X Y := by
  rw [avg_marginal,info,ent,ent,ent,← avg_add,← avg_sub,← avg_neg]
  apply p.avg_congr
  intro z hz
  rw [infoRatio,log_div (p.productMass_pos X Y (p.val_mem (joint X Y) hz)).ne'
    (p.observed (joint X Y) hz).ne',productMass]
  simp only [joint,log_mul (p.observed X hz).ne' (p.observed Y hz).ne']
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_slack :
    (p.marginal (joint X Y)).avg (fun z => slack (p.infoRatio X Y z)) ≤ p.info X Y := by
  unfold slack
  rw [avg_sub,p.ratio_log,avg_sub,avg_const]
  linarith only [p.ratio_mean X Y]

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable {α β : Type*} (p : Law Ω) (A : Ω → α) (B : Ω → β)
    (M : α → Measure X) (N : β → Measure Y)
    [∀ i, IsProbabilityMeasure (M i)] [∀ j, IsProbabilityMeasure (N j)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_product (s : Set (X × Y)) :
    ((p.marginal A).mix M).prod ((p.marginal B).mix N) s =
      ∑ z ∈ p.values A ×ˢ p.values B,
        ENNReal.ofReal (p.productMass A B z) * (M z.1).prod (N z.2) s := by
  have := (p.marginal B).mix_prob (m:=N) (fun _ _ => inferInstance)
  rw [mix_prod,mix_eval,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [prod_mix,mix_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [productMass,ENNReal.ofReal_mul (p.mass_nonneg _ _),mul_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_independent (s : Set (X × Y)) :
    ((p.marginal (joint A B)).mix (fun z => (M z.1).prod (N z.2))) s ≤
      ((p.marginal A).mix M).prod ((p.marginal B).mix N) s +
        ENNReal.ofReal (2 * √(p.info A B)) := by
  have h := (p.marginal (joint A B)).mix_slack
    (m:=fun z => (M z.1).prod (N z.2)) (fun _ _ => inferInstance)
    (w:=p.infoRatio A B) (fun _ hz => p.ratio_pos _ _ hz) s
  rw [mix_product]
  refine h.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (p.ratio_slack A B)) (by norm_num))))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (p.joint_subset A B))
  exact le_of_eq (Finset.sum_congr rfl fun z hz => by
    dsimp only [marginal]
    rw [p.cancel_ratio _ _ hz])

omit [∀ j, IsProbabilityMeasure (N j)] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_marginal {γ : Type*} (Z : Ω → γ) (f : γ → α) :
    (p.marginal Z).mix (fun z => M (f z)) = (p.marginal (fun z => f (Z z))).mix M := by
  ext s _
  rw [mix_eval,mix_eval]
  have he := (p.marginal Z).avg_factors f (fun i => (M i).real s)
  have hs : (p.marginal Z).values f = p.values (fun z => f (Z z)) := by
    simp only [marginal,values,Finset.image_image,Function.comp_def]
  rw [hs] at he
  simp only [marginal_mass] at he
  have hh := congrArg ENNReal.ofReal he
  rw [avg,ENNReal.ofReal_sum_of_nonneg (fun _ hz =>
    mul_nonneg ((p.marginal Z).pos _ hz).le measureReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (p.mass_nonneg _ _) measureReal_nonneg)] at hh
  simpa only [marginal,ENNReal.ofReal_mul (p.mass_nonneg _ _),
    Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

namespace Cells

variable {α β Ω : Type} {C : Cells (α × β) K}
    {U V : Mat K →ₗ[ℝ] Row K}

structure Endpoints (C : Cells (α × β) K) (U V : Mat K →ₗ[ℝ] Row K) : Prop where
  left : Function.Surjective U
  right : Function.Surjective V
  split : ∃ (M : α → Measure (Row K)) (N : β → Measure (Row K)),
    (∀ i, IsProbabilityMeasure (M i)) ∧ (∀ j, IsProbabilityMeasure (N j)) ∧
    ∀ z, (volume.restrict (C.box z)).map (U.prod V) = (M z.1).prod (N z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Endpoints.control (h : C.Endpoints U V) (p : Law Ω) (X : Ω → α) (Y : Ω → β) :
    EndpointBound (C.cloud (p.marginal (Law.joint X Y))) U V (p.info X Y) := by
  obtain ⟨M,N,hM,hN,he⟩ := h.split
  let μ := C.cloud (p.marginal (Law.joint X Y))
  have hm := (U.prod V).continuous_of_finiteDimensional.measurable
  have hj : μ.map (U.prod V) =
      (p.marginal (Law.joint X Y)).mix (fun z => (M z.1).prod (N z.2)) := by
    unfold μ cloud
    rw [Law.mix_map _ _ hm]
    exact Law.mix_congr _ fun z _ => he z
  have hl : μ.map U = (p.marginal X).mix M := by
    change μ.map (Prod.fst ∘ (U.prod V)) = _
    rw [← Measure.map_map measurable_fst hm,hj,Law.mix_map _ _ measurable_fst]
    simp only [Measure.map_fst_prod,measure_univ,one_smul]
    exact p.mix_marginal M (Law.joint X Y) Prod.fst
  have hr : μ.map V = (p.marginal Y).mix N := by
    change μ.map (Prod.snd ∘ (U.prod V)) = _
    rw [← Measure.map_map measurable_snd hm,hj,Law.mix_map _ _ measurable_snd]
    simp only [Measure.map_snd_prod,measure_univ,one_smul]
    exact p.mix_marginal N (Law.joint X Y) Prod.snd
  intro s _
  change μ.map (U.prod V) s ≤ (μ.map U).prod (μ.map V) s + _
  rw [hj,hl,hr]
  exact p.mix_independent X Y M N s

end Cells

end Erdos89.Pencil

end
end


/- BinnedGap -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

structure BinData (Ω X K J : Type) where
  p : Law Ω
  y : Ω → X
  t : Ω → K
  key : X → K → J
  N : ℝ
  pos : 0 < N

namespace BinData

variable (B : BinData Ω X K J)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bin (x : Ω) := B.key (B.y x) (B.t x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def label := joint B.bin B.t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def prior := B.p.marginal B.y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def post (y : X) := (B.p.given B.y y).marginal B.t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weight (y : X) (t : K) := B.p.mass (joint B.t B.y) (t,y)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def density (k : J) (t : K) := B.p.mass B.label (k,t) / B.N
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def raw (y : X) (t : K) :=
  B.density (B.key y t) t * √(B.prior.wt y) / B.weight y t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cost (y : X) (t : K) := B.weight y t / B.density (B.key y t) t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def seen (y : X) (t : K) := (t,y) ∈ B.p.values (joint B.t B.y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem density_nn (k : J) (t : K) : 0 ≤ B.density k t :=
  div_nonneg (B.p.mass_nonneg _ _) B.pos.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_nn (y : X) (t : K) : 0 ≤ B.weight y t := B.p.mass_nonneg _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_nn (y : X) (t : K) : 0 ≤ B.cost y t :=
  div_nonneg (B.weight_nn _ _) (B.density_nn _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem after_seen {y : X} (hy : y ∈ B.prior.space) {t : K} :
    t ∈ (B.post y).space ↔ B.seen y t := by
  change t ∈ (B.p.given B.y y).values B.t ↔ _
  rw [B.p.given_values hy,B.p.mem_after,seen,B.p.mem_values]
  simp only [joint,Prod.mk.injEq,and_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem seen_y {y : X} {t : K} (h : B.seen y t) : y ∈ B.prior.space :=
  (Finset.mem_product.mp (B.p.joint_subset _ _ h)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem seen_t {y : X} {t : K} (h : B.seen y t) : t ∈ B.p.values B.t :=
  (Finset.mem_product.mp (B.p.joint_subset _ _ h)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem obs (x : Ω) (hx : x ∈ B.p.space) : B.seen (B.y x) (B.t x) :=
  B.p.val_mem (joint B.t B.y) hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem seen_bin {y : X} {t : K} (h : B.seen y t) :
    B.key y t ∈ B.p.after B.bin B.t t := by
  obtain ⟨x,hx,he⟩ := B.p.mem_values.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.t x,B.y x) = (t,y) from he)
  exact B.p.mem_after.mpr ⟨x,hx,rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_pos {y : X} {t : K} (h : B.seen y t) : 0 < B.weight y t :=
  B.p.mass_pos h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem density_pos {y : X} {t : K} (h : B.seen y t) :
    0 < B.density (B.key y t) t := by
  obtain ⟨x,hx,he⟩ := B.p.mem_values.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.t x,B.y x) = (t,y) from he)
  exact div_pos (B.p.observed B.label hx) B.pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem raw_pos {y : X} {t : K} (h : B.seen y t) : 0 < B.raw y t :=
  div_pos (mul_pos (B.density_pos h) (sqrt_pos.mpr (B.prior.pos _ (B.seen_y h))))
    (B.weight_pos h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_pos {y : X} {t : K} (h : B.seen y t) : 0 < B.cost y t :=
  div_pos (B.weight_pos h) (B.density_pos h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem raw_identity {y : X} {t : K} (h : B.seen y t) :
    √(B.prior.wt y) * ((B.post y).wt t * B.raw y t) = B.density (B.key y t) t := by
  have hp := B.prior.pos _ (B.seen_y h)
  have hw := B.weight_pos h
  have he : (B.post y).wt t = B.weight y t / B.prior.wt y := B.p.given_mass (B.seen_y h) B.t t
  rw [he,raw]
  field_simp
  rw [Real.sq_sqrt hp.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_identity {y : X} {t : K} (h : B.seen y t) :
    log (B.cost y t) - log (B.prior.wt y)/2 = -log (B.raw y t) := by
  have hp := B.prior.pos _ (B.seen_y h)
  have hw := B.weight_pos h
  have hd := B.density_pos h
  rw [cost,raw,log_div hw.ne' hd.ne',
    log_div (mul_pos hd (sqrt_pos.mpr hp)).ne' hw.ne',
    log_mul hd.ne' (sqrt_pos.mpr hp).ne',log_sqrt hp.le]
  ring

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω X K J)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mass_bin (k : J) (t : K) :
    ∑ y ∈ B.p.after B.y B.label (k,t), B.weight y t = B.p.mass B.label (k,t) := by
  rw [← B.p.total_after B.y B.label (k,t)]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a,ha,he,rfl⟩ := B.p.mem_after.mp hy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.bin a,B.t a) = (k,t) from he)
  unfold weight mass
  congr 1
  ext z
  simp only [mem_fiber,joint,label,Prod.mk.injEq,bin]
  constructor
  · rintro ⟨hz,ht,hy⟩
    exact ⟨hz,hy,by rw [hy,ht],ht⟩
  exact fun ⟨hz,hy,_,ht⟩ => ⟨hz,ht,hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_budget (t : K) (k : J) (E : Finset X)
    (hk : ∀ y ∈ E, B.key y t = k) :
    ∑ y ∈ E, B.cost y t ≤ B.N := by
  have hs : ∑ y ∈ E, B.weight y t ≤ B.p.mass B.label (k,t) := by
    rw [← B.mass_bin]
    rw [← Finset.sum_filter_ne_zero E]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro y hym
      obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hym
      have hne : (B.p.fiber (joint B.t B.y) (t,y)).Nonempty := by
        by_contra! hempty
        exact hn (by simp [weight,mass,hempty])
      obtain ⟨z,hz⟩ := hne
      obtain ⟨hz,he⟩ := B.p.mem_fiber.mp hz
      obtain ⟨ht,hy'⟩ := Prod.mk.inj (show (B.t z,B.y z) = (t,y) from he)
      exact B.p.mem_after.mpr ⟨z,hz,Prod.ext (by
        change B.key (B.y z) (B.t z) = k
        rw [ht,hy',hk _ hy]) ht,hy'⟩
    exact fun _ _ _ => B.weight_nn _ _
  have he (y) (hy : y ∈ E) : B.cost y t = B.weight y t / B.density k t := by
    rw [cost,hk _ hy]
  rw [Finset.sum_congr rfl he,← Finset.sum_div]
  rcases (B.density_nn k t).eq_or_lt with h|h
  · rw [← h,div_zero]; exact B.pos.le
  rw [div_le_iff₀ h,density,mul_div_cancel₀ _ B.pos.ne']
  exact hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem score_identity (W : X → K → ℝ) :
    B.p.ent B.y / 2 +
      B.p.avg (fun z => W (B.y z) (B.t z) + log (B.cost (B.y z) (B.t z))) =
      B.prior.avg (fun y => (B.post y).avg (fun t => W y t - log (B.raw y t))) := by
  unfold prior post
  rw [B.p.avg_posterior B.t B.y (fun y t => W y t - log (B.raw y t)),ent,← avg_div,← avg_add]
  apply B.p.avg_congr
  intro z hz
  have he := B.log_identity (B.obs z hz)
  change _ - log (B.p.mass B.y (B.y z))/2 = _ at he
  linarith only [he]

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω X K J) (E : J → Set (Row K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def overlay (t : K) (x : Row K) :=
  ∑ k ∈ B.p.after B.bin B.t t, (E k).indicator
    (fun _ => ENNReal.ofReal (B.density k t)) x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlay_meas (hm : ∀ j, MeasurableSet (E j)) (t : K) :
    Measurable (B.overlay E t) :=
  Finset.measurable_sum _ fun j _ => measurable_const.indicator (hm j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlay_integral {H : ℝ} (hp : 0 < H)
    (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) (t : K) :
    ∫⁻ x, B.overlay E t x = ENNReal.ofReal (B.p.mass B.t t * H) := by
  rw [← B.p.total_after B.bin B.t t,Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (B.p.mass_nonneg _ _) hp.le)]
  unfold overlay
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hm j))]
  apply Finset.sum_congr rfl
  intro k _
  rw [lintegral_indicator (hm k),setLIntegral_const,hv,
    ← ENNReal.ofReal_mul (B.density_nn _ _),density,← mul_assoc,
    div_mul_cancel₀ _ B.pos.ne']
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def envelope {H : ℝ} (hp : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) : LabelDensity K where
  slopes := B.p.values B.t
  f := B.overlay E
  meas := B.overlay_meas E hm
  finite t := by rw [B.overlay_integral E hp hm hv]; exact ENNReal.ofReal_lt_top

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem envelope_total {H : ℝ} (hp : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) :
    (B.envelope E hp hm hv).labelLaw univ = ENNReal.ofReal H := by
  rw [LabelDensity.total]
  simp only [envelope,B.overlay_integral E hp hm hv]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (B.p.mass_nonneg _ _) hp.le),
    ← Finset.sum_mul,B.p.mass_total,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem envelope_covers {H : ℝ} (hp : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (B.N*H)) {C : Cells X K}
    (he : ∀ y t, B.seen y t → ∀ z ∈ C.box y, normal t z ∈ E (B.key y t))
    {y : X} (hy : y ∈ B.prior.space) {D : Posterior K}
    (hd : D.p = B.post y) (ha : ∀ t, D.a t ≤ B.raw y t) :
    (B.envelope E hp hm hv).Covers D (C.box y) (B.prior.wt y) := by
  constructor
  · rw [hd]
    exact fun t ht => B.seen_t ((B.after_seen hy).mp ht)
  intro t ht z hz
  have h := (B.after_seen hy).mp (hd ▸ ht)
  have hh : D.coef t ≤ (B.post y).wt t * B.raw y t := by
    unfold Posterior.coef
    rw [hd]
    exact mul_le_mul_of_nonneg_left (ha t) ((B.post y).pos t ((B.after_seen hy).mpr h)).le
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh
    (sqrt_nonneg _))) ?_
  rw [B.raw_identity h]
  have hf := Finset.single_le_sum (f:=fun k => (E k).indicator
    (fun _ => ENNReal.ofReal (B.density k t)) (normal t z))
    (fun _ _ => bot_le) (B.seen_bin h)
  rw [indicator_of_mem (he _ _ h z hz)] at hf
  exact hf

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω (α × γ) K J)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def left (x : Ω) := (B.y x).1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def right (x : Ω) := (B.y x).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Narrow (W : ℝ) :=
  ∀ t ∈ B.p.values B.t, ∀ k : J, ∀ F : Finset (α × γ),
    (∀ y ∈ F, B.key y t = k) →
    (∀ a : α, ((F.filter (fun y => y.1 = a)).card:ℝ) ≤ W * B.N) ∧
    (∀ b : γ, ((F.filter (fun y => y.2 = b)).card:ℝ) ≤ W * B.N)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_weight {ι ρ : Type} (p : Law Ω) (X : Ω → ι) (F : Finset ρ) (v : ρ → ι)
    (h : ∀ y ∈ F, v y ∈ p.values X) {M : ℝ}
    (hc : ∀ i, ((F.filter (fun y => v y = i)).card:ℝ) ≤ M) :
    ∑ y ∈ F, p.mass X (v y) ≤ M := by
  rw [← Finset.sum_fiberwise_of_maps_to h,← mul_one M,← p.mass_total X,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : ∑ y ∈ F.filter (fun y => v y = i), p.mass X (v y) =
      ∑ _y ∈ F.filter (fun y => v y = i), p.mass X i := by
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (p.mass_nonneg _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_pair {F : Finset (α × γ)} {k : J} {t : K} {W : ℝ}
    (hc : B.Narrow W) (ht : t ∈ B.p.values B.t)
    (hf : ∀ y ∈ F, B.seen y t ∧ B.key y t = k) :
    ∑ y ∈ F, √(B.p.productMass B.left B.right y) ≤ W * B.N := by
  obtain ⟨ha,hb⟩ := hc t ht k F fun y hy => (hf y hy).2
  have hm (y) (hy : y ∈ F) : y ∈ B.p.values (joint B.left B.right) := B.seen_y (hf y hy).1
  have h₁ := count_weight B.p B.left F Prod.fst (fun y hy =>
    (Finset.mem_product.mp (B.p.joint_subset _ _ (hm y hy))).1) ha
  have h₂ := count_weight B.p B.right F Prod.snd (fun y hy =>
    (Finset.mem_product.mp (B.p.joint_subset _ _ (hm y hy))).2) hb
  calc
    _ ≤ ∑ y ∈ F, (B.p.mass B.left y.1 + B.p.mass B.right y.2)/2 := by
      apply Finset.sum_le_sum
      intro y _
      rw [productMass,Real.sqrt_mul (B.p.mass_nonneg _ _)]
      linarith only [sq_nonneg (√(B.p.mass B.left y.1) - √(B.p.mass B.right y.2)),
        Real.sq_sqrt (B.p.mass_nonneg B.left y.1),Real.sq_sqrt (B.p.mass_nonneg B.right y.2)]
    _ ≤ _ := by rw [← Finset.sum_div,Finset.sum_add_distrib]; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_all {W : ℝ} (hc : B.Narrow W) :
    ∑ z ∈ B.p.values (joint B.t B.y), B.density (B.key z.2 z.1) z.1 *
      √(B.p.productMass B.left B.right z.2) ≤ W := by
  let f := fun z : K × (α × γ) => (B.key z.2 z.1,z.1)
  let S := B.p.values (joint B.t B.y)
  have hf : ∀ z ∈ S, f z ∈ B.p.values B.label := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := B.p.mem_values.mp hz
    exact B.p.val_mem B.label hx
  rw [← Finset.sum_fiberwise_of_maps_to hf,← one_mul W,← B.p.mass_total B.label,
    Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  rintro ⟨k,t⟩ hk
  let G := S.filter (fun z => f z = (k,t))
  have he (z) (hz : z ∈ G) : z.1 = t ∧ B.key z.2 z.1 = k := by
    have ⟨h₁,h₂⟩ := Prod.mk.inj (Finset.mem_filter.mp hz).2
    exact ⟨h₂,h₁⟩
  let F := G.image Prod.snd
  have hi : InjOn Prod.snd (G : Set (K × (α × γ))) :=
    fun x hx y hy h => Prod.ext ((he x hx).1.trans (he y hy).1.symm) h
  have hm (y) (hy : y ∈ F) : B.seen y t ∧ B.key y t = k := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [← (he z hz).1]
    exact ⟨(Finset.mem_filter.mp hz).1,(he z hz).2⟩
  have ht := (Finset.mem_product.mp (B.p.joint_subset _ _ hk)).2
  have ha := B.count_pair hc ht hm
  unfold F at ha
  rw [Finset.sum_image hi] at ha
  have hb := mul_le_mul_of_nonneg_left ha (B.density_nn k t)
  rw [Finset.mul_sum,mul_comm W,← mul_assoc,density,div_mul_cancel₀ _ B.pos.ne'] at hb
  refine le_trans ?_ hb
  exact le_of_eq (Finset.sum_congr rfl fun z hz => by
    rw [(he _ hz).2,(he _ hz).1,density])

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type}

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clipped_log {a L r : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r) :
    log a - log (min L a) ≤ a*√r/L + Law.slack r/2 := by
  rcases le_total a L with h|h
  · rw [min_eq_right h,sub_self]
    have := Law.slack_nn hr
    positivity
  rw [min_eq_left h]
  have hs := sqrt_pos.mpr hr
  have he := log_le_sub_one_of_pos (div_pos (mul_pos ha hs) hL)
  rw [log_div (mul_pos ha hs).ne' hL.ne',log_mul ha.ne' hs.ne',log_sqrt hr.le] at he
  unfold Law.slack
  linarith

namespace BinData

variable (B : BinData Ω (α × γ) K J)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ratio (y : α × γ) := B.p.infoRatio B.left B.right y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def info := B.p.info B.left B.right

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem info_nn : 0 ≤ B.info := B.p.info_nonneg _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_positive {y : α × γ} (hy : y ∈ B.prior.space) : 0 < B.ratio y :=
  B.p.ratio_pos _ _ hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem info_bound :
    B.p.avg (fun x => Law.slack (B.ratio (B.y x))) ≤ B.info := by
  rw [← avg_marginal B.p B.y (fun y => Law.slack (B.ratio y))]
  exact B.p.ratio_slack B.left B.right

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem adjust_ratio {y : α × γ} (hy : y ∈ B.prior.space) :
    √(B.prior.wt y)*√(B.ratio y) = √(B.p.productMass B.left B.right y) := by
  rw [← sqrt_mul (B.prior.pos _ hy).le]
  exact congrArg Real.sqrt (B.p.cancel_ratio B.left B.right hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_adjusted {W : ℝ} (hc : B.Narrow W) :
    B.p.avg (fun x => B.raw (B.y x) (B.t x) * √(B.ratio (B.y x))) ≤ W := by
  refine le_trans (B.p.avg_factors (joint B.t B.y)
    (fun z => B.raw z.2 z.1 * √(B.ratio z.2))).le ?_
  apply le_trans _ (B.count_all hc)
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro ⟨t,y⟩ h
  change B.weight y t * (B.raw y t * √(B.ratio y)) = _
  rw [raw,← mul_assoc,mul_div_cancel₀ _ (B.weight_pos h).ne',mul_assoc,B.adjust_ratio (B.seen_y h)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clip_bound {W L : ℝ} (hc : B.Narrow W) (hL : 0 < L) :
    B.prior.avg (fun y => (B.post y).avg (fun t => log (B.raw y t) - log (min L (B.raw y t))))
      ≤ W / L + B.info / 2 := by
  unfold prior post
  rw [B.p.avg_posterior B.t B.y (fun y t => log (B.raw y t) - log (min L (B.raw y t)))]
  refine le_trans (B.p.avg_mono fun x hx => clipped_log (B.raw_pos (B.obs x hx)) hL
    (B.ratio_positive (B.seen_y (B.obs x hx)))) ?_
  rw [avg_add,avg_div,avg_div]
  exact add_le_add (div_le_div_of_nonneg_right (B.count_adjusted hc) hL.le)
    (div_le_div_of_nonneg_right B.info_bound (by norm_num))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem score_clipped {W L : ℝ} (hc : B.Narrow W) (hL : 0 < L) (F : α × γ → K → ℝ) :
    B.prior.avg (fun y => (B.post y).avg (fun t => F y t - log (min L (B.raw y t)))) ≤
      B.p.ent B.y/2 + B.p.avg (fun x => F (B.y x) (B.t x) + log (B.cost (B.y x) (B.t x))) +
      (W/L + B.info/2) := by
  rw [B.score_identity]
  refine le_trans ?_ (add_le_add_right (B.clip_bound hc hL) _)
  rw [← avg_add]
  apply B.prior.avg_mono
  intro y _
  rw [← avg_add]
  exact (B.post y).avg_mono fun t _ => by linarith

end BinData

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

open Law
variable {Ω X J α γ : Type}

namespace BinData

variable (B : BinData Ω X K J) {c L W H δ : ℝ} {A : Menu K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Bounded (L : ℝ) := ∀ x ∈ B.p.space, ‖B.t x‖ ≤ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prepare (hA : Menu K) (hL : 100 ≤ L) (hB : B.Bounded L) :
    ∃ (D : X → Posterior K) (T : X → VolumeTest K),
      (∀ y, ((D y).test (T y)).Valid hA L) ∧
      ∀ y ∈ B.prior.space, (D y).p = B.post y ∧
        (D y).a = (fun t => min L (B.raw y t)) ∧ (D y).Fit hA L (T y) := by
  have hx (y) (hy : y ∈ B.prior.space) :=
    Posterior.fit_exists hA (B.post y) (fun t => min L (B.raw y t)) hL
      (fun _ ht => lt_min (by linarith) (B.raw_pos ((B.after_seen hy).mp ht)))
      (fun _ _ => min_le_left _ _) (fun t ht => by
        obtain ⟨x,hx,rfl⟩ := B.p.mem_values.mp (B.seen_t ((B.after_seen hy).mp ht))
        exact hB x hx)
  obtain ⟨z,hz⟩ := B.prior.nonempty
  let v : X → X := fun y => if y ∈ B.prior.space then y else z
  have hv (y) : v y ∈ B.prior.space := by unfold v; split <;> assumption
  choose D T h using fun y => hx (v y) (hv y)
  refine ⟨D,T,fun y => (h y).2.2.valid,?_⟩
  intro y hy
  simpa only [v,if_pos hy] using h y

variable (F : BinData Ω (α × γ) K J)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem discrete_gap (h : BlockGap A L δ c) (hL : 100 ≤ L) (hB : F.Bounded L)
    (hn : F.Narrow W) {C : Cells (α × γ) K} {U V : Mat K →ₗ[ℝ] Row K}
    (he : C.Endpoints U V)
    {E : J → Set (Row K)} (hH : 0 < H) (hm : ∀ j, MeasurableSet (E j))
    (hv : ∀ j, volume (E j) = ENNReal.ofReal (F.N*H))
    (hf : ∀ y t, F.seen y t → ∀ z ∈ C.box y, normal t z ∈ E (F.key y t))
    (hd : H^2 ≤ 1+δ) (hδ : 0 ≤ δ) :
    ∃ G : α × γ → ChartTest K, (∀ y, (G y).Valid A L) ∧
      c ≤ F.p.ent F.y/2 +
        F.p.avg (fun x => (G (F.y x)).score (F.t x) + log (F.cost (F.y x) (F.t x))) +
        W/L + F.info := by
  obtain ⟨D,T,hg,hf'⟩ := F.prepare A hL hB
  let G := fun y => (D y).test (T y)
  refine ⟨G,hg,?_⟩
  have hr (y) (hy : y ∈ F.prior.space) :
      (F.envelope E hH hm hv).Covers (D y) (C.box y) (F.prior.wt y) := by
    obtain ⟨ha,hb,_⟩ := hf' y hy
    exact F.envelope_covers E hH hm hv hf hy ha (fun t => by rw [hb]; exact min_le_right _ _)
  have hs := h.cells (T:=T) (fun y hy => (hf' y hy).2.2) hr
    (F.envelope_total E hH hm hv) hH hd hδ he.left he.right F.info_nn
    (he.control F.p F.left F.right)
  have hh := F.score_clipped hn (by linarith : 0 < L) (fun y => (G y).score)
  have hx : F.prior.avg (fun y => (D y).p.avg (fun t =>
      ((D y).test (T y)).score t - log ((D y).a t))) =
      F.prior.avg (fun y => (F.post y).avg (fun t =>
        (G y).score t - log (min L (F.raw y t)))) := by
    apply F.prior.avg_congr
    intro y hy
    rw [(hf' y hy).1,(hf' y hy).2.1]
  rw [hx] at hs
  linarith only [hs,hh]

end BinData

end Erdos89.Pencil

end
end


/- WaveStability -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace ChartTest

variable (A : ChartTest K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def q (t : K) := gaugeQ A.b A.r t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def dir (t : K) := unitDir (angle A.b A.r t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem q_pos (t : K) : 0 < A.q t := gaugeQ_pos _ A.scale _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def transform (z : Mat K) : Mat K :=
  (√A.r • z.1, (√A.r)⁻¹ • normal A.b z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transform_cont : Continuous A.transform := by
  unfold transform
  simp only [normal_apply]
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transform_preserves : MeasurePreserving A.transform volume volume := by
  let a := (↑(√A.r) : K)
  have hn : a ≠ 0 := RCLike.ofReal_ne_zero.mpr (sqrt_pos.mpr A.scale).ne'
  have he : A.transform = block (E:=Row K) a 0 (-(a⁻¹ * A.b)) a⁻¹ := by
    ext1 z
    simp only [transform,normal_apply,block,a,zero_smul,zero_add,neg_smul,
      ← RCLike.ofReal_inv,mul_smul,← RCLike.algebraMap_eq_ofReal,algebraMap_smul,
      smul_add,sub_eq_add_neg,smul_neg,add_comm]
  rw [he]
  apply blockVolume (n:=2*dim K) scale_row
  rw [zero_mul,sub_zero,mul_inv_cancel₀ hn,norm_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transformed_normal (t : K) (z : Mat K) :
    normalRow (A.dir t) (A.transform z) = (√(A.q t))⁻¹ • normal t z := by
  let s := angle A.b A.r t
  have hr := A.scale
  have hp := sqrt_pos.mpr hr
  have he : normal s (A.transform z) = (√A.r)⁻¹ • normal t z := by
    have hx : A.r • s = t - A.b := smul_inv_smul₀ hr.ne' _
    simp only [normal_apply,transform]
    rw [← smul_right_inj (show √A.r ≠ 0 from hp.ne'),smul_inv_smul₀ hp.ne',
      smul_sub,smul_inv_smul₀ hp.ne',smul_comm s,smul_smul,
      ← sq,sq_sqrt hr.le,← smul_assoc,hx,sub_smul]
    abel
  have hz : A.q t = A.r * (1+‖s‖^2) := gaugeQ_shift A.b hr t
  have hn : normalRow (unitDir s) (A.transform z) =
      (√(1+‖s‖^2))⁻¹ • normal s (A.transform z) := by
    simp only [normalRow,unitDir,Prod.smul_fst,Prod.smul_snd,smul_assoc,one_smul,
      normal_apply,smul_sub]
  rw [dir,hn,he,hz,sqrt_mul hr.le,mul_inv,smul_smul,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def profile (t : K) (x : Row K) := rowKernel ((√(A.q t))⁻¹ • x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem profile_pos (t : K) (x : Row K) : 0 < A.profile t x := rowKernel_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem profile_cont (t : K) : Continuous (A.profile t) :=
  by have hr := rowKernel_cont (K:=K); unfold profile; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem profile_apply (t : K) (x : Row K) :
    A.profile t x = (A.q t / (A.q t + rowSq x)) ^ dim K := by
  have hp := A.q_pos t
  have hs := rowSq_nn x
  rw [profile,rowKernel,Real.rpow_neg (add_nonneg zero_le_one (rowSq_nn _)),beta,
    Real.rpow_natCast,rowSq_smul,inv_pow,Real.sq_sqrt hp.le,← inv_pow]
  congr 1
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem profile_normal (t : K) (z : Mat K) (S : ℝ) :
    A.profile t (S⁻¹ • normal t z) =
      kernelAt (A.dir t) (A.transform (S⁻¹ • z)) := by
  rw [kernelAt,transformed_normal,profile]
  congr 2
  simp only [normal_apply,Prod.smul_snd,Prod.smul_fst,smul_sub,smul_comm t S⁻¹]

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem row_rank (K : Type) [RCLike K] :
    Module.finrank ℝ (Row K) = 2*dim K := by
  rw [Module.finrank_prod,two_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mat_rank (K : Type) [RCLike K] :
    Module.finrank ℝ (Mat K) = 4*dim K := by
  rw [Module.finrank_prod,row_rank]
  omega

namespace ChartTest

variable (A : ChartTest K) {S : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def normalizer (t : K) := √(A.q t ^ dim K * offsetMass K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normalizer_pos (t : K) : 0 < A.normalizer t :=
  sqrt_pos.mpr (mul_pos (pow_pos (A.q_pos _) _) (offset_pos _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def wave (S : ℝ) (t : K) (x : Row K) :=
  A.profile t (S⁻¹ • x) / (S^dim K * A.normalizer t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wave_cont (S : ℝ) (t : K) : Continuous (A.wave S t) := by
  have hp := A.profile_cont t
  unfold wave
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wave_pos (hs : 0 < S) (t : K) (x : Row K) : 0 < A.wave S t x :=
  div_pos (A.profile_pos _ _) (mul_pos (pow_pos hs _) (A.normalizer_pos _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem profile_int (t : K) :
    Integrable (fun x => A.profile t x ^ 2) volume :=
  (kernel_norm K).1.comp_smul (inv_ne_zero (sqrt_pos.mpr (A.q_pos t)).ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem profile_sq (t : K) : ∫ x, A.profile t x ^ 2 = A.normalizer t ^ 2 := by
  have hp := A.q_pos t
  unfold profile normalizer
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x : Row K => rowKernel x^2) _
    (hR:=(inv_pos.mpr (sqrt_pos.mpr hp)).le),row_rank,smul_eq_mul,inv_pow,inv_inv,pow_mul,
    sq_sqrt hp.le,(kernel_norm K).2,sq_sqrt (mul_nonneg (pow_nonneg hp.le _) (offset_pos _).le)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wave_int (hs : 0 < S) (t : K) :
    Integrable (fun x => A.wave S t x ^ 2) volume := by
  simp only [wave,div_pow]
  exact ((A.profile_int t).comp_smul (inv_ne_zero hs.ne')).div_const _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wave_sq (hs : 0 < S) (t : K) : ∫ x, A.wave S t x ^ 2 = 1 := by
  have hp := A.normalizer_pos t
  simp only [wave,div_pow]
  rw [integral_div,Measure.integral_comp_smul_of_nonneg volume (fun x => A.profile t x^2)
    S⁻¹ (hR:=(inv_pos.mpr hs).le),row_rank,smul_eq_mul,inv_pow,inv_inv,
    A.profile_sq,mul_comm 2 (dim K),pow_mul,mul_pow,div_self (by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wave_mass (hs : 0 < S) (t : K) :
    ∫⁻ x, ENNReal.ofReal (A.wave S t x ^ 2) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (A.wave_int hs t)
    (Eventually.of_forall fun _ => sq_nonneg _),A.wave_sq hs,ENNReal.ofReal_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def amplitude (S : ℝ) (z : Mat K) :=
  A.T.v (A.transform (S⁻¹ • z)) / (S^dim K * √(√A.T.mass))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem amplitude_cont (S : ℝ) : Continuous (A.amplitude S) := by
  have := A.T.cont
  have ha := A.transform_cont
  unfold amplitude
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem amplitude_nn (hs : 0 < S) (z : Mat K) : 0 ≤ A.amplitude S z :=
  div_nonneg (A.T.nn _) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transform_integral {f : Mat K → ℝ} (hf : Continuous f) (hs : 0 < S) :
    ∫ z : Mat K, f (A.transform (S⁻¹ • z)) = (S^dim K)^4 * ∫ z, f z := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => f (A.transform z)) _
    (hR:=(inv_pos.mpr hs).le),mat_rank,inv_pow,inv_inv,mul_comm 4,pow_mul,smul_eq_mul,
    ← integral_map A.transform_preserves.measurable.aemeasurable hf.aestronglyMeasurable,
    A.transform_preserves.map_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem amplitude_fourth (hs : 0 < S) : ∫ z, A.amplitude S z ^ 4 = 1 := by
  have hm := A.T.mass_pos
  simp only [amplitude,div_pow]
  rw [integral_div,A.transform_integral (f:=fun x => A.T.v x ^ 4) (A.T.cont.pow 4) hs,mul_pow]
  change ((S^dim K)^4 * A.T.mass) / _ = _
  rw [show (√(√A.T.mass))^4 = A.T.mass by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hm.le]]
  exact div_self (by positivity)

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace ChartTest

variable (A : ChartTest K) {S : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def strength (t : K) := A.T.signal (A.dir t) /
  ((√(√A.T.mass))^3 * A.normalizer t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weighted (S : ℝ) (t : K) (z : Mat K) :=
  A.amplitude S z ^ 3 * A.wave S t (normal t z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem strength_pos (t : K) : 0 < A.strength t :=
  div_pos (A.T.signal_pos _) (mul_pos
    (pow_pos (sqrt_pos.mpr (sqrt_pos.mpr A.T.mass_pos)) _) (A.normalizer_pos _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem amplitude_int (hs : 0 < S) {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun z => A.amplitude S z ^ n) volume := by
  simp only [amplitude,div_pow]
  exact ((A.transform_preserves.integrable_comp_of_integrable
    (A.T.integrable_pow hn)).comp_smul (inv_ne_zero hs.ne')).div_const _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighted_nn (hs : 0 < S) (t : K) (z : Mat K) : 0 ≤ A.weighted S t z :=
  mul_nonneg (pow_nonneg (A.amplitude_nn hs _) _) (A.wave_pos hs _ _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighted_formula (S : ℝ) (t : K) (z : Mat K) :
    A.weighted S t z =
      (A.T.v (A.transform (S⁻¹ • z))^3 *
        kernelAt (A.dir t) (A.transform (S⁻¹ • z))) /
        ((S^dim K)^4 * ((√(√A.T.mass))^3 * A.normalizer t)) := by
  rw [weighted,amplitude,wave,profile_normal,div_pow,div_mul_div_comm,mul_pow]
  congr 1
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighted_int (hs : 0 < S) (t : K) :
    Integrable (A.weighted S t) volume := by
  simp only [funext (A.weighted_formula S t)]
  exact ((A.transform_preserves.integrable_comp_of_integrable
    (capture_int (A.T.integrable_pow (n:=3) (by decide)) (A.dir t))).comp_smul
      (inv_ne_zero hs.ne')).div_const _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighted_mass (hs : 0 < S) (t : K) :
    ∫ z, A.weighted S t z = A.strength t := by
  have hc : Continuous (fun z => A.T.v z ^ 3 * kernelAt (A.dir t) z) :=
    (A.T.cont.pow 3).mul (kernelAt_right _)
  simp only [A.weighted_formula]
  rw [integral_div,A.transform_integral hc hs,mul_div_mul_left _ _ (by positivity)]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem score_log (t : K) : A.score t = 2 * log (A.strength t) := by
  have hp := A.T.mass_pos
  have hq := pow_pos (A.q_pos t) (dim K)
  have ho := offset_pos K
  have hb : 0 < beta K+1 := by linarith [beta_pos K]
  have he : log (jointMass K) = log (beta K+1) + 2*log (offsetMass K) := by
    rw [joint_offset,log_mul hb.ne' (sq_pos_of_pos ho).ne',log_pow]
    norm_num
  rw [score,strength,log_div (A.T.signal_pos _).ne'
    (mul_pos (by positivity) (A.normalizer_pos t)).ne',
    log_mul (by positivity) (A.normalizer_pos t).ne',log_pow _ 3,log_sqrt (sqrt_nonneg _),
    log_sqrt hp.le,normalizer,log_sqrt (mul_pos hq ho).le,log_mul hq.ne' ho.ne']
  unfold VolumeTest.value VolumeTest.gain dir q
  rw [he]
  push_cast
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exp_score (t : K) : exp (A.score t) = A.strength t ^ 2 := by
  rw [score_log,← show ((2:ℕ):ℝ) = 2 by norm_num,exp_nat_mul,exp_log (A.strength_pos _)]

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
private theorem norm_shift {U : Type} [NormedAddCommGroup U] {a b : U}
    {η d : ℝ} (hη : 0 < η) (hd : ‖a-b‖ ≤ d) :
    ‖a‖^2 ≤ (1+η)*‖b‖^2 + (1+η⁻¹)*d^2 := by
  have hp := (norm_nonneg _).trans hd
  have hm : 2*‖b‖*d ≤ η*‖b‖^2+η⁻¹*d^2 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    rw [mul_add,← mul_assoc η η⁻¹,mul_inv_cancel₀ hη.ne']
    linarith only [sq_nonneg (η*‖b‖-d)]
  have hb := (norm_le_insert b a).trans (add_le_add_right
    ((norm_sub_rev b a).le.trans hd) ‖b‖)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem row_shift {x y : Row K} {η d : ℝ} (hη : 0 < η) (hd : ‖x-y‖ ≤ d) :
    rowSq x ≤ (1+η)*rowSq y + 2*(1+η⁻¹)*d^2 := by
  rw [Prod.norm_def] at hd
  unfold rowSq
  linarith only [norm_shift (a:=x.1) (b:=y.1) hη (le_of_max_le_left hd),
    norm_shift (a:=x.2) (b:=y.2) hη (le_of_max_le_right hd)]

namespace ChartTest

variable {A : ChartTest K} {B : Menu K} {k : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.b_bound (h : A.Valid B (exp k)) : ‖A.b‖ ≤ exp (15*k) := by
  simpa only [← exp_nat_mul,Nat.cast_ofNat] using h.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.r_bound (h : A.Valid B (exp k)) : A.r ≤ exp (15*k) := by
  simpa only [← exp_nat_mul,Nat.cast_ofNat] using h.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.ri_bound (h : A.Valid B (exp k)) : A.r⁻¹ ≤ exp (15*k) := by
  simpa only [← exp_nat_mul,Nat.cast_ofNat] using h.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.q_lower (h : A.Valid B (exp k)) (t : K) :
    exp (-(15*k)) ≤ A.q t := by
  rw [exp_neg]
  exact (inv_le_of_inv_le₀ A.scale h.ri_bound).trans (gaugeQ_ge _ A.scale _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.q_delta (h : A.Valid B (exp k)) (hk : 1000 ≤ k)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
    A.q t ≤ A.q u + exp (-50*k) := by
  have hb := h.b_bound
  have hr := h.ri_bound
  have h₁ := (norm_sub_le t A.b).trans (add_le_add ht hb)
  have h₂ := (norm_sub_le u A.b).trans (add_le_add hu hb)
  have hd : ‖t-A.b‖ - ‖u-A.b‖ ≤ exp (-100*k) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rwa [sub_sub_sub_cancel_right]
  apply sub_le_iff_le_add'.mp
  rw [q,q,gaugeQ,gaugeQ,add_sub_add_left_eq_sub,← mul_sub,sq_sub_sq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (inv_pos.mpr A.scale).le)
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
    (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_eq_right (show k ≤ 15*k by linarith),max_self]
  linarith

end ChartTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

namespace ChartTest

variable {A : ChartTest K} {B : Menu K} {k S : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.total_shift (h : A.Valid B (exp k)) (hk : 1000 ≤ k)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
    {x y : Row K} (hd : ‖x-y‖ ≤ exp (-100*k)) :
    A.q t + rowSq x ≤ exp (exp (-k)) * (A.q u + rowSq y) := by
  have hh : exp (-50*k) + 2*(1+(exp (-k))⁻¹)*exp (-100*k)^2 ≤
      exp (-k) * A.q u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.q_lower _) (exp_pos _).le)
    rw [← exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    simp only [neg_neg,max_eq_right (show 0 ≤ k by linarith)]
    rw [max_eq_left (by linarith)]
    linarith
  have hy := mul_le_mul_of_nonneg_right (add_one_le_exp (exp (-k)))
    (add_nonneg (A.q_pos u).le (rowSq_nn y))
  linarith only [hh,hy,h.q_delta hk ht hu he,row_shift (exp_pos (-k)) hd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.q_log (h : A.Valid B (exp k)) (hk : 1000 ≤ k)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k)) :
    log (A.q t) ≤ exp (-k) + log (A.q u) := by
  have hh := h.total_shift hk ht hu he (x:=0) (y:=0) (by simpa using (exp_pos (-100*k)).le)
  have hz : rowSq (0 : Row K) = 0 := by simp [rowSq]
  rw [hz,add_zero,add_zero] at hh
  have hl := log_le_log (A.q_pos _) hh
  rwa [log_mul (exp_pos _).ne' (A.q_pos _).ne',log_exp] at hl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wave_log (A : ChartTest K) (hS : 0 < S) (t : K) (x : Row K) :
    log (A.wave S t x) = beta K / 2 * log (A.q t) -
      beta K * log (A.q t + rowSq (S⁻¹ • x)) - beta K * log S - log (offsetMass K)/2 := by
  have hp := A.q_pos t
  have hn := A.normalizer_pos t
  have hr := rowSq_nn (S⁻¹ • x)
  have ho := offset_pos K
  rw [wave,log_div (A.profile_pos _ _).ne' (mul_pos (pow_pos hS _) hn).ne',
    profile_apply,log_pow,log_div hp.ne' (by positivity),
    log_mul (pow_pos hS _).ne' hn.ne',log_pow,normalizer,log_sqrt (by positivity),
    log_mul (pow_pos hp _).ne' ho.ne',log_pow,beta]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.wave_le (h : A.Valid B (exp k)) (hk : 1000 ≤ k) (hS : 0 < S)
    {t u : K} (ht : ‖t‖ ≤ exp k) (hu : ‖u‖ ≤ exp k) (he : ‖t-u‖ ≤ exp (-100*k))
    {x y : Row K} (hd : ‖x-y‖ ≤ S*exp (-100*k)) :
    A.wave S t x ≤ exp (3*exp (-k)) * A.wave S u y := by
  have hh : ‖S⁻¹ • y - S⁻¹ • x‖ ≤ exp (-100*k) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS),norm_sub_rev,
      inv_mul_le_iff₀ hS]
    exact hd
  have ha := h.total_shift hk hu ht (by rwa [norm_sub_rev]) hh
  have hb := h.q_log hk ht hu he
  have hl := log_le_log (add_pos_of_pos_of_nonneg (A.q_pos _) (rowSq_nn _)) ha
  rw [log_mul (exp_pos _).ne' (add_pos_of_pos_of_nonneg (A.q_pos _) (rowSq_nn _)).ne',
    log_exp] at hl
  rw [← log_le_log_iff (A.wave_pos hS t x) (mul_pos (exp_pos _) (A.wave_pos hS u y)),
    log_mul (exp_pos _).ne' (A.wave_pos hS _ _).ne',log_exp,
    A.wave_log hS,A.wave_log hS]
  rcases beta_cases K with he'|he' <;> rw [he'] <;> linarith only [hb,hl,exp_pos (-k)]

end ChartTest

end Erdos89.Pencil

end
end
