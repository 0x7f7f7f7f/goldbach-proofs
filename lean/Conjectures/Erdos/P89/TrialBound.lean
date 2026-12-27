import Mathlib
import Conjectures.Erdos.P89.ReferenceBudget

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- TrialBound -/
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

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

namespace Widths

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem expanded_card (D : Widths) (hi : Fintype.card ι ≤ 4) :
    ((tileCube ι (D.R + 2*D.U)).card:ℝ) ≤ exp D.δ * D.V ι := by
  have he : 4*(D.U:ℝ) + 1 ≤ D.E := by
    have h := D.Uhi
    unfold E
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [D.wp])]
    linarith [D.wide,D.high]
  have hp : 0 < D.E := exp_pos _
  apply le_trans _ (D.expand hi)
  rw [tileCube_card]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) _

end Widths

namespace Ticket

variable (B : Ticket L D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem narrow_weight {y x f : Tile ι} (he : ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U)
    (hp : B.weight y (x-f) ^ 4 ≠ 0) :
    y-f ∈ tileCube ι (D.R + 2*D.U) := by
  have hh := (B.weight_nn y (x-f)).lt_of_ne fun hz => hp (by rw [← hz]; norm_num)
  obtain ⟨z,hz,h₀⟩ := L.energy_range D (B.test y) hh
  have hu := mem_tileCube.mp (ChartGrid.in_second (B.ready y) hz h₀)
  rw [mem_tileCube,show y-f = (x-f)-(x-y) by abel,point_sub]
  push_cast
  exact (norm_sub_le_of_le hu he).trans (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fourth (f : Tile ι) (F : Finset (Tile ι × Tile ι))
    (hf : ∀ z ∈ F, ‖point (z.2-z.1)‖ ≤ (D.R:ℝ)+D.U) :
    ∑ z ∈ F, B.weight z.1 (z.2-f)^4 ≤ exp D.δ * D.V ι := by
  let E := F.filter fun z => z.1-f ∈ tileCube ι (D.R+2*D.U)
  have he : ∑ z ∈ E, B.weight z.1 (z.2-f)^4 = ∑ z ∈ F, B.weight z.1 (z.2-f)^4 :=
    Finset.sum_filter_of_ne (fun z hz h => B.narrow_weight (hf z hz) h)
  let Y := E.image Prod.fst
  have hc : Y.card ≤ (tileCube ι (D.R+2*D.U)).card := by
    apply Finset.card_le_card_of_injOn (fun y => y-f)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hz).2
    exact fun _ _ _ _ h => sub_left_inj.mp h
  rw [← he,← Finset.sum_fiberwise_of_maps_to
    (show ∀ z ∈ E, z.1 ∈ Y from fun z hz => Finset.mem_image_of_mem Prod.fst hz)]
  apply le_trans _ ((Nat.cast_le.mpr hc).trans (D.expanded_card L.size))
  conv_rhs => rw [← mul_one (Y.card:ℝ),← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  let Z := E.filter fun z => z.1 = y
  let g := fun z : Tile ι × Tile ι => z.2-f
  have hi : InjOn g (Z:Set (Tile ι × Tile ι)) := by
    intro z hz w hw h
    exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
      (sub_left_inj.mp h)
  apply le_trans _ (B.weight_budget y (Z.image g))
  rw [Finset.sum_image hi]
  exact Finset.sum_le_sum fun z hz => by rw [(Finset.mem_filter.mp hz).2]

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
variable {Ω γ α : Type}

open Law.Noise
variable [Fintype γ]

variable {L : ChartGrid K ι} {D : Widths} {o : γ → ℕ}

namespace Policy
variable (B : Policy L D o)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem intensity_budget (f : Panel γ ι) (F : Finset (Output γ ι))
    (h : ∀ z ∈ F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U) :
    ∑ z ∈ F, B.intensity z f^4 ≤ exp ((D.firstLaw γ ι).ent id + Fintype.card γ*D.δ) := by
  have hp := D.Vp ι
  have he : exp ((D.firstLaw γ ι).ent id + Fintype.card γ*D.δ) =
      (exp D.δ * D.V ι)^Fintype.card γ := by
    rw [D.entropy,add_comm,exp_add,exp_nat_mul,exp_nat_mul,exp_log hp,mul_pow]
  rw [he]
  simp only [intensity,← Finset.prod_pow]
  apply path_sum F o pick _ (by positivity) (fun _ _ _ _ he' => pick_inj he')
  intro i z _ E hE hx
  let g := fun w : Tile ι × Tile ι => (B.get i z.1).weight w.1 (w.2-f i)^4
  refine ⟨g,?_,fun _ _ => pow_nonneg ((B.get i z.1).weight_nn _ _) _,?_⟩
  · intro w hw
    rw [B.get_eq (z:=w.1) (w:=z.1) (fun j hj => congrArg Prod.fst (hx w hw j hj))]
    rfl
  apply (B.get i z.1).fourth (f i)
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact h w (hE hw) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def clipped (N : ℕ) (z : Output γ ι) (f : Panel γ ι) :=
  max (exp (-(N:ℝ))) (B.intensity z f)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clipped_range (N : ℕ) (z : Output γ ι) (f : Panel γ ι) :
    exp (-(N:ℝ)) ≤ B.clipped N z f ∧ B.clipped N z f ≤ exp (-(N:ℝ))*exp N := by
  rw [← exp_add,neg_add_cancel,exp_zero]
  exact ⟨le_max_left _ _,max_le (exp_le_one_iff.mpr (by simp)) (B.intensity_le _ _)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clipped_budget (f : Panel γ ι) (F : Finset (Output γ ι))
    (h : ∀ z ∈ F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
    {N : ℕ} (hN : (F.card:ℝ) ≤ exp N) :
    ∑ z ∈ F, B.clipped N z f^4 ≤
      exp ((D.firstLaw γ ι).ent id + (1+Fintype.card γ*D.δ)) := by
  have hs (z : Output γ ι) : B.clipped N z f ^ 4 ≤
      exp (-(N:ℝ))^4 + B.intensity z f^4 := by
    unfold clipped
    rcases max_choice (exp (-(N:ℝ))) (B.intensity z f) with he|he <;> rw [he] <;>
      linarith only [pow_nonneg (B.intensity_nn z f) 4,pow_nonneg (exp_pos (-(N:ℝ))).le 4]
  have hc : (F.card:ℝ)*exp (-(N:ℝ))^4 ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right hN (by positivity))
    rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  apply le_trans (Finset.sum_le_sum fun z _ => hs z)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  apply le_trans (add_le_add hc (B.intensity_budget f F h))
  rw [show ∀ x y : ℝ, x + (1+y) = 1+(x+y) by intros; ring,exp_add 1]
  have hu := one_le_exp_iff.mpr (add_nonneg ((D.firstLaw γ ι).ent_nonneg id)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ)) D.dp.le))
  nlinarith only [hu,Real.exp_one_gt_d9]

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

open Motion
variable {β : Type} {p : Law Comparison} {f : ℂ → Stream γ ι}
    {t : Motion → γ → K} {V : Comparison → β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def paired (f : ℂ → Stream γ ι) (a : Segment) : Panel γ ι :=
  fun i => (f a.1 i, f a.2 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fine (f : ℂ → Stream γ ι) (x : Comparison) := paired f (left x)

structure Trial (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ) (p : Law Comparison)
    (f : ℂ → Stream γ ι) (t : Motion → γ → K) (V : Comparison → β) : Prop where
  ordered : Function.Injective o
  regular : ∀ x ∈ p.space, ∀ i, L.Regular D (t (ofPair x) i)
  code : ∀ x ∈ p.space, ∀ z ∈ p.space, V x = V z →
    ∀ i, ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*D.k)
  motion : ∀ x ∈ p.space, ∀ z ∈ p.space, ofPair x = ofPair z →
    ∀ i, (∀ j, o j < o i → ‖point (fine f x j - fine f z j)‖ ≤ 2*D.R) →
      ‖normal (t (ofPair x) i) (L.center (fine f x i - fine f z i))‖ ≤ exp (5*D.k)

namespace Trial

variable (h : Trial L D o p f t V)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem representatives :
    ∃ u : β → γ → K, (∀ j i, ‖u j i‖ ≤ D.L) ∧
      ∀ z ∈ p.space, ∀ i, Coded D (t (ofPair z) i) (u (V z) i) := by
  have he (j : β) : ∃ u : γ → K, (∀ i, ‖u i‖ ≤ D.L) ∧
      ∀ z ∈ p.space, V z = j → ∀ i, Coded D (t (ofPair z) i) (u i) := by
    by_cases hj : j ∈ p.values V
    · obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
      exact ⟨t (ofPair x),fun i => (h.regular x hx i).norm,fun z hz he i =>
        ⟨(h.regular _ hz i).norm,(h.regular _ hx i).norm,h.code _ hz _ hx he i⟩⟩
    exact ⟨0,fun i => by rw [Pi.zero_apply,norm_zero]; exact (exp_pos _).le,
      fun z hz he => False.elim (hj (p.mem_values.mpr ⟨z,hz,he⟩))⟩
  choose u hu he' using he
  exact ⟨u,hu,fun z hz => he' _ z hz rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem predict :
    ∃ b : Motion → γ → Panel γ ι → Row K,
      ∀ z ∈ (first p (D.firstLaw γ ι)).space, ∀ i,
      ‖L.off (t (ofPair z.1) i) (b (ofPair z.1) i (before o i (y (fine f) z)))
        (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k) := by
  let q := first p (D.firstLaw γ ι)
  let obs := fun (i : γ) (z : Comparison × Panel γ ι) => before o i (y (fine f) z)
  have aux (g : Motion) (i : γ) (a : Panel γ ι) : ∃ b : Row K,
      ∀ z ∈ q.space, ofPair z.1 = g → obs i z = a →
      ‖L.off (t (ofPair z.1) i) b (fine f z.1 i)‖ ≤ D.S*exp (-500*D.k) := by
    let P := fun z : Comparison × Panel γ ι =>
      z ∈ q.space ∧ ofPair z.1 = g ∧ obs i z = a
    by_cases hv : ∃ w, P w
    · obtain ⟨w,hw,rfl,rfl⟩ := hv
      obtain ⟨hw,hv⟩ := (mem_first p (D.firstLaw γ ι)).mp hw
      refine ⟨normal (t (ofPair w.1) i) (L.center (fine f w.1 i)),?_⟩
      intro z hz he hu
      obtain ⟨hz,hv'⟩ := (mem_first p (D.firstLaw γ ι)).mp hz
      rw [ChartGrid.off,← he,← map_sub,← L.center_sub]
      apply le_trans (h.motion _ hz _ hw he i _) Coded.small
      intro j hj
      have hh : fine f z.1 j + z.2 j = fine f w.1 j + w.2 j :=
        (before_eq o).mp hu j hj
      rw [show fine f z.1 j - fine f w.1 j = w.2 j - z.2 j by
        apply sub_eq_sub_iff_add_eq_add.mpr; rw [hh,add_comm],point_sub,two_mul]
      exact norm_sub_le_of_le (mem_tileCube.mp (D.first_mem.mp hv j))
        (mem_tileCube.mp (D.first_mem.mp hv' j))
    exact ⟨0,fun z hz hg ha => False.elim (hv ⟨z,hz,hg,ha⟩)⟩
  choose b hb using aux
  exact ⟨b,fun z hz i => hb _ _ _ z hz rfl rfl⟩

end Trial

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

open Motion
variable {β : Type} {p : Law Comparison} {f : ℂ → Stream γ ι}
    {t : Motion → γ → K} {V : Comparison → β}

namespace Trial
variable (h : Trial L D o p f t V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Capacity (D : Widths) (p : Law Comparison) (f : ℂ → Stream γ ι) (N : ℕ) :=
  ∀ F : Finset (Output γ ι),
    (∀ z ∈ F, ∃ x ∈ p.space, ∃ v ∈ panels γ ι D.R, ∃ a ∈ panels γ ι D.U,
      z = (fine f x+v, fine f x+a)) → (F.card:ℝ) ≤ exp N

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem aggregate (B : Policy L D o) (P : Finset ℂ) (F : Finset (Output γ ι))
    {N : ℕ} (hN : (F.card:ℝ) ≤ exp N)
    (hh : ∀ z ∈ F, ∀ i, ‖point (z.2 i-z.1 i)‖ ≤ (D.R:ℝ)+D.U)
    (f : ℂ → Stream γ ι) :
    ∑ z ∈ F, fourth P (fun a => B.clipped N z (paired f a)) ≤
      P.card^2 * exp ((D.firstLaw γ ι).ent id + (1+Fintype.card γ*D.δ)) := by
  simp only [fourth]
  rw [Finset.sum_comm]
  have hh' := Finset.sum_le_card_nsmul (P ×ˢ P) _ _
    (fun a _ => B.clipped_budget (paired f a) F hh hN)
  rwa [Finset.card_product,nsmul_eq_mul,Nat.cast_mul,← sq] at hh'

include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lower {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L) :
    ∃ B : Policy L D o,
      (∀ z ∈ (first p (D.firstLaw γ ι)).space, ∀ i,
        0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) ∧
      Fintype.card γ * c ≤
        (first p (D.firstLaw γ ι)).ent (y (fine f))/2 +
        (first p (D.firstLaw γ ι)).avg (fun z => B.total (y (fine f) z) (t (ofPair z.1))) +
        Fintype.card γ * (D.W/D.L) + p.info Scale.Sample.source Scale.Sample.target := by
  obtain ⟨B,h₁,h₂⟩ := Policy.choose hg hA (p:=first p (D.firstLaw γ ι))
    (s:=fun z => t (ofPair z.1))
    (fun z hz => h.regular _ ((mem_first _ _).mp hz).1) h.ordered (y (fine f))
  refine ⟨B,h₁,h₂.trans (add_le_add le_rfl ?_)⟩
  exact noise_info D p (fine f) _ _ (fun _ _ _ _ he => congrArg f he)
    (fun _ _ _ _ he => congrArg f he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem upper {P : Finset ℂ} {H C d : ℝ} {N : ℕ}
    (hC : SparseCount C) (hc : 0 < C) (hh : 2 ≤ H) (hn : 0 < P.card)
    (hz : p.space ⊆ Motion.all P) (ha : ∀ x ∈ p.space, Middle P H (ofPair x))
    (hn' : exp (6*(N:ℝ)) ≤ H) (hN : Capacity D p f N)
    {α : Type} (J : Comparison → α)
    (hd : (first p (D.firstLaw γ ι)).cond (y (fine f)) (fun z => J z.1) ≤
      p.cond (fine f) (joint J V) + d)
    (B : Policy L D o) (hB : ∀ z ∈ (first p (D.firstLaw γ ι)).space, ∀ i,
        0 < (B.get i (y (fine f) z)).cost (y (fine f) z i) (t (ofPair z.1) i)) :
    (first p (D.firstLaw γ ι)).ent (y (fine f))/2 +
        (first p (D.firstLaw γ ι)).avg (fun z => B.total (y (fine f) z) (t (ofPair z.1))) ≤
      loss P.card N C (p.ent id) + Fintype.card γ * (19*D.δ) + d/2 +
        3*(1+Fintype.card γ*D.δ)/2 := by
  obtain ⟨u,hu,hc'⟩ := h.representatives
  obtain ⟨b,hb⟩ := h.predict
  let Q := fun j => B.law (hu j)
  let v := D.firstLaw γ ι
  let F := fine f
  let r := second p F v Q V
  let s := fun z => B.total (y F z) (t (ofPair z.1))
  let R := fun z g => B.response (t g) (b g) z
  have step (z) (h' : z ∈ r.space) :
      Policy.Possible L D o (t (ofPair z.1.1)) (b (ofPair z.1.1)) (out F z) ∧
      exp (s z.1 - v.ent id) * (kernel F Q V z.1).wt z.2 ^ 2 ≤
        R (out F z) (ofPair z.1.1) * (B.intensity (out F z) (F z.1.1)^3)^2 := by
    obtain ⟨hy,hk⟩ := (mem_second p F v Q V).mp h'
    obtain ⟨hx,hv⟩ := (mem_first p v).mp hy
    exact B.product_step (hc' _ hx) hv hk (hB _ hy) _ (hb _ hy)
  apply hC.integrated (N:=N) (V:=V) (J:=J) (s:=s) (Q:=Q) (R:=R)
    (u:=fun z a => B.clipped N z (paired f a)) hc hh hn hz ha hn' (exp_pos (-(N:ℝ))) hd
  · exact fun _ _ _ _ => B.clipped_range _ _ _
  · apply aggregate B P _ (hN _ ?_) _ f
    · intro z hz'
      obtain ⟨w,hw,rfl⟩ := r.mem_values.mp hz'
      obtain ⟨hy,hk⟩ := (mem_second p F v Q V).mp hw
      obtain ⟨hx,hv⟩ := (mem_first p v).mp hy
      exact ⟨_,hx,_,hv,_,B.draw_bound (hu:=hu (V w.1.1)) (z:=y F w.1) hk,rfl⟩
    intro z hz' i
    obtain ⟨w,hw,rfl⟩ := r.mem_values.mp hz'
    exact ((step w hw).1 i).1
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hg
    apply B.response_budget (fun i => (h.regular x hx i).norm)
    intro z hz'
    obtain ⟨w,hw,he,rfl⟩ := r.mem_after.mp hz'
    rw [← he]
    exact (step w hw).1
  · intro z hz'
    apply (step z hz').2.trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (B.intensity_nn _ _) _)
        (pow_le_pow_left₀ (B.intensity_nn _ _) (le_max_right _ _) _) _)
      (B.response_nn _ _ _)

end Trial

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
theorem int_diameter (F : Finset ℤ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ F, ∀ b ∈ F, (a:ℝ)-b ≤ r) : (F.card:ℝ) ≤ r+1 := by
  rcases F.eq_empty_or_nonempty with rfl|hn
  · rw [Finset.card_empty,Nat.cast_zero]; linarith
  obtain ⟨a,ha,h₁⟩ := F.exists_min_image id hn
  obtain ⟨b,hb,h₂⟩ := F.exists_max_image id hn
  have hs : F ⊆ Finset.Icc a b := fun x hx => Finset.mem_Icc.mpr ⟨h₁ x hx,h₂ x hx⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hs))
  have he : (((Finset.Icc a b).card:ℤ):ℝ) = ((b+1-a:ℤ):ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) (Int.card_Icc_of_le a b ((h₁ _ hb).trans (by simp)))
  push_cast at he
  linarith only [he,h b hb a ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_axes (F : Finset α) (p : α → ι → ℤ) (hi : Function.Injective p)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∀ i, (p x i:ℝ)-p y i ≤ r) :
    (F.card:ℝ) ≤ (r+1)^Fintype.card ι := by
  let S := fun i => F.image fun z => p z i
  have hc : F.card ≤ (Fintype.piFinset S).card :=
    Finset.card_le_card_of_injOn p
      (fun _ hz => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hz) hi.injOn
  apply le_trans (Nat.cast_le.mpr hc)
  rw [Fintype.card_piFinset,Nat.cast_prod,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  apply int_diameter _ hr
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact h _ hx _ hy i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def axesCount (γ ι : Type) [Fintype γ] [Fintype ι] := Fintype.card γ * (2 * Fintype.card ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def flatten (z : Panel γ ι) (i : γ × (ι ⊕ ι)) : ℤ :=
  Sum.elim (z i.1).1 (z i.1).2 i.2

omit [Fintype γ] [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem flatten_inj : Function.Injective (flatten (γ:=γ) (ι:=ι)) := by
  intro z w h
  exact funext fun i => Prod.ext (funext fun j => congrFun h (i,.inl j))
    (funext fun j => congrFun h (i,.inr j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem panel_count {F : Finset (Panel γ ι)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ F, ∀ y ∈ F, ∀ i, ‖point (x i - y i)‖ ≤ r) :
    (F.card:ℝ) ≤ (r+1)^axesCount γ ι := by
  rw [show axesCount γ ι = Fintype.card (γ × (ι ⊕ ι)) by
    rw [axesCount,Fintype.card_prod,Fintype.card_sum,two_mul]]
  apply many_axes F _ flatten_inj hr
  rintro x hx y hy ⟨i,j|j⟩
  · have hu := (norm_le_pi_norm (value (x i - y i).1) j).trans
      ((norm_fst_le (point (x i - y i))).trans (h x hx y hy i))
    simp only [Real.norm_eq_abs,value,Prod.fst_sub,Pi.sub_apply,Int.cast_sub] at hu
    exact (le_abs_self _).trans hu
  have hu := (norm_le_pi_norm (value (x i - y i).2) j).trans
    ((norm_snd_le (point (x i - y i))).trans (h x hx y hy i))
  simp only [Real.norm_eq_abs,value,Prod.snd_sub,Pi.sub_apply,Int.cast_sub] at hu
  exact (le_abs_self _).trans hu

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
theorem jitter_diameter {v w f g : Tile ι} {m : ℕ}
    (hv : v ∈ tileCube ι m) (hw : w ∈ tileCube ι m)
    {r : ℝ} (h : ‖point (f-g)‖ ≤ r) :
    ‖point ((f+v)-(g+w))‖ ≤ r+2*m := by
  rw [add_sub_add_comm,point_add,point_sub v w,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h
    (norm_sub_le_of_le (mem_tileCube.mp hv) (mem_tileCube.mp hw)))

namespace Widths

variable (D : Widths)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem budget :
    exp D.w + 1 + 2*(D.R:ℝ) + 1 ≤ exp (D.w+D.δ) := by
  have hr := D.Rhi
  have h : 2*(D.R:ℝ)+2 ≤ exp D.w * D.δ := by
    rw [δ,← exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [D.wp])]
    linarith [D.wide,D.high]
  rw [exp_add]
  linarith only [h,mul_le_mul_of_nonneg_left (add_one_le_exp D.δ) (exp_pos D.w).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem jitter_cost {p : Law Ω} {X : Ω → Panel γ ι} {J : Ω → α}
    (h : ∀ x ∈ p.space, ∀ z ∈ p.space, J x = J z →
      ∀ i, ‖point (X x i - X z i)‖ ≤ exp D.w+1) :
    (first p (D.firstLaw γ ι)).cond (y X) (fun z => J z.1) ≤
      axesCount γ ι*(D.w+D.δ) := by
  let q := first p (D.firstLaw γ ι)
  apply le_trans (q.cond_card (exp_pos (axesCount γ ι*(D.w+D.δ))) _) (log_exp _).le
  intro j _
  rw [exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) D.budget _)
  apply panel_count (by positivity)
  intro a ha b hb i
  obtain ⟨x,hx,ex,rfl⟩ := q.mem_after.mp ha
  obtain ⟨z,hz,ez,rfl⟩ := q.mem_after.mp hb
  obtain ⟨hx,hv⟩ := (mem_first p (D.firstLaw γ ι)).mp hx
  obtain ⟨hz,hw⟩ := (mem_first p (D.firstLaw γ ι)).mp hz
  exact jitter_diameter (D.first_mem.mp hv i) (D.first_mem.mp hw i)
    (h _ hx _ hz (ex.trans ez.symm) i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem U_le : D.U ≤ D.R :=
  Nat.ceil_mono (exp_le_exp.mpr (by linarith [D.wp]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big_budget {M : ℝ} (hm : D.w ≤ M) :
    exp M + 1 + 2*(D.R:ℝ)+1 ≤ exp (M+200) := by
  have hr := D.Rhi
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_eq_left (show 0 ≤ M by linarith [D.wp])]
  simp only [max_eq_left (show 100+(D.w/2+1) ≤ M+1 by linarith [D.high,D.wide])]
  rw [max_eq_left (by linarith [D.wp])]
  linarith

end Widths

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem capacity_of_diameter {D : Widths} {p : Law Comparison}
    {f : ℂ → Stream γ ι} {M : ℝ} {N : ℕ} (hm : D.w ≤ M)
    (hh : ∀ x ∈ p.space, ∀ z ∈ p.space, ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp M+1)
    (hN : 2*axesCount γ ι*(M+200) ≤ (N:ℝ)) : Trial.Capacity D p f N := by
  intro F hF
  have count (g : Output γ ι → Panel γ ι) (m : ℕ) (h : m ≤ D.R)
      (hg : ∀ z ∈ F, ∃ x ∈ p.space, ∃ v ∈ panels γ ι m, g z = fine f x+v) :
      ((F.image g).card:ℝ) ≤ exp (axesCount γ ι*(M+200)) := by
    rw [exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (D.big_budget hm) _)
    apply panel_count (by positivity)
    intro u hu v hv i
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a,ha,u,hu,eu⟩ := hg _ hz
    obtain ⟨b,hb,v,hv,ev⟩ := hg _ hw
    rw [eu,ev]
    apply le_trans (jitter_diameter (mem_panels.mp hu i) (mem_panels.mp hv i) (hh a ha b hb i))
    gcongr
  have h₁ := count Prod.fst D.R le_rfl (by
    intro z hz
    obtain ⟨x,hx,v,hv,a,_,rfl⟩ := hF _ hz
    exact ⟨_,hx,_,hv,rfl⟩)
  have h₂ := count Prod.snd D.U D.U_le (by
    intro z hz
    obtain ⟨x,hx,v,_,a,ha,rfl⟩ := hF _ hz
    exact ⟨_,hx,_,ha,rfl⟩)
  have hs : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun z hz =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hs))
  rw [Finset.card_product,Nat.cast_mul]
  apply le_trans (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  rw [← exp_add,exp_le_exp]
  linarith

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

open Motion
variable {β : Type} {p : Law Comparison} {f : ℂ → Stream γ ι}
    {t : Motion → γ → K} {V : Comparison → β}

namespace Trial
variable (h : Trial L D o p f t V)

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bound {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c) (hA : A.Fits D.L)
    {P : Finset ℂ} {H C : ℝ} {N : ℕ}
    (hC : SparseCount C) (hc : 0 < C) (hh : 2 ≤ H) (hn : 0 < P.card)
    (hz : p.space ⊆ Motion.all P) (ha : ∀ x ∈ p.space, Middle P H (ofPair x))
    (hn' : exp (6*(N:ℝ)) ≤ H) (hN : Capacity D p f N)
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ p.space, ∀ z ∈ p.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp D.w+1)
    (hd : axesCount γ ι * D.w - 1 ≤ p.cond (fine f) (joint J V)) :
    Fintype.card γ * (c - (30*D.δ + D.W/D.L)) ≤
      loss P.card N C (p.ent id) + p.info Scale.Sample.source Scale.Sample.target + 2 := by
  obtain ⟨B,hB,hl⟩ := h.lower hg hA
  have hu := h.upper hC hc hh hn hz ha hn' hN J (d:=1+axesCount γ ι * D.δ)
    ((D.jitter_cost hJ).trans (by linarith only [hd])) B hB
  have hn'' : (axesCount γ ι:ℝ) ≤ Fintype.card γ * 8 := by
    rw [axesCount,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    gcongr
    exact_mod_cast (show 2*Fintype.card ι ≤ 8 by have := L.size; omega)
  linarith only [hl,hu,mul_le_mul_of_nonneg_right hn'' D.dp.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ)) D.dp.le]

end Trial

end Erdos89.Pencil

end
end


/- GridTrial -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Large.widths (h : Large n q C) : Widths where
  k := level q 10
  w := level q 30
  high := by linarith [h.tall (show (1:ℝ) ≤ 10 by norm_num)]
  wide := by linarith [h.step (show (10:ℝ)+1 ≤ 30 by norm_num),level_pos q 10]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def GapAt (K : Type) [RCLike K] (q : ℝ) :=
  ∃ A : Menu K, A.Fits (exp (level q 10)) ∧
    BlockGap A (exp (level q 10)) (exp (-level q 10))
      (1/q + (30*exp (-level q 10)+exp (-(level q 10/2))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gap_eventually (K : Type) [RCLike K] : ∀ᶠ q in atTop, GapAt K q := by
  obtain ⟨c,hc,h⟩ := local_gap K
  have hk : Tendsto (fun q => level q 10) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_id : Tendsto (id:ℝ → ℝ) atTop atTop).const_mul_atTop
      (show (0:ℝ) < 10 by norm_num)).atTop_div_const (by norm_num : (0:ℝ)<10000))
  have he : Tendsto (fun q => 1/q + (30*exp (-level q 10)+exp (-(level q 10/2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,one_div,mul_zero,add_zero] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).add
        (((tendsto_exp_neg_atTop_nhds_zero.comp hk).const_mul 30).add
          (tendsto_exp_neg_atTop_nhds_zero.comp (hk.atTop_div_const (by norm_num : (0:ℝ)<2))))
  filter_upwards [hk.eventually h,he.eventually (gt_mem_nhds hc)] with q hq hq'
  obtain ⟨A,hA,hA'⟩ := hq
  exact ⟨A,hA,fun B => hq'.le.trans (hA' B)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem GapAt.get (g : GapAt K q) (h : Large n q C) :
    ∃ A : Menu K, A.Fits h.widths.L ∧
      BlockGap A h.widths.L h.widths.δ (1/q + (30*h.widths.δ+h.widths.W/h.widths.L)) := by
  have he : h.widths.W / h.widths.L = exp (-(level q 10/2)) := by
    rw [Widths.W,Widths.L,← exp_sub]
    change exp (level q 10/2-level q 10) = _
    congr 1; ring
  rw [he]
  exact g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def binLimit (q : ℝ) := ⌈exp (2*q)⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Large.binLimit_cap (h : Large n q C) : Cap (binLimit q) (2*q+1) :=
  (Cap.unit _).ceil (by linarith [h.ge])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Large.limit_middle (h : Large n q C) : exp (6*(binLimit q:ℝ)) ≤ middle q := by
  have := h.binLimit_cap
  rw [middle,exp_le_exp]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Large.charge (h : Large n q C) {a : ℝ} (hc : 0 < C)
    (ha : 3*Real.log n-q ≤ a) : loss n (binLimit q) C a ≤ 302*q := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  have hb := h.binLimit_cap
  have he := h.const
  have hf : fee n (binLimit q) C ≤ exp (150*q) := by
    rw [fee,h.log]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.ge])]
    linarith [h.size]
  have hf' : 0 < fee n (binLimit q) C := by rw [fee,h.log]; positivity
  have hg : 16*C*(n:ℝ)^3*L n ≤ exp (150*q+3*Real.log n) := by
    rw [h.log]
    have := h.num
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  have hg' : 0 < 16*C*(n:ℝ)^3*L n := by rw [h.log]; positivity
  unfold loss
  linarith only [ha,log_le_log hf' hf,log_le_log hg' hg,log_exp (150*q),log_exp (150*q+3*Real.log n)]

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

omit [Fintype β] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Sample.impossible {L : ChartGrid K ι} {o : γ → ℕ}
    {f : ℂ → Pencil.Stream γ ι} {t : Motion → γ → K} {V : Comparison → β}
    (s : Sample P E q A R) (h : Regime P q C) (hc : 0 < C)
    (hE : E ⊆ P) (hA : ∀ g ∈ A, Middle P (middle q) g)
    (hg : GapAt K q) (hb : Places.count P.card ≤ Fintype.card γ)
    (hp : Trial L h.widths o s.law f t V)
    (hN : Trial.Capacity h.widths s.law f (binLimit q))
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ s.law.space, ∀ z ∈ s.law.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
    (hd : axesCount γ ι * level q 30 - 1 ≤ s.law.cond (fine f) (joint J V)) :
    False := by
  obtain ⟨B,hB,hg'⟩ := hg.get h.toLarge
  have ht := hp.bound hg' hB h.incidences hc h.middle_ge h.pos
    (s.all_mem.trans (comparisons_mono (Finset.offDiag_mono hE) _))
    (fun x hx => hA _ (s.motions x hx)) h.limit_middle hN J hJ hd
  rw [add_sub_cancel_right] at ht
  have hu := h.charge hc (a:=s.law.ent id)
    (by rw [Sample.law,Law.ent_uniform]; exact s.full h.toLarge)
  have hl : (100*q)^2 ≤ (Fintype.card γ:ℝ) := by
    have hw : W P.card = 100*q := by rw [W,h.log,log_exp]
    rw [← hw]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have h₁ : 10000*q ≤ Fintype.card γ * (1/q) := by
    rw [← mul_div_assoc,le_div_iff₀ h.posq]
    linarith only [hl]
  linarith only [ht,hu,h₁,s.dependence h.toLarge hE,h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Large.limit_size (h : Large n q C) {r : ℝ} (hr : r ≤ level q 2300)
    (hd : (axesCount γ ι:ℝ) ≤ level q 2) :
    2*axesCount γ ι*(3*r+200) ≤ (binLimit q:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 3)) 200) (by positivity))
  have hc : Cap (axesCount γ ι) (2*q/10000) := ⟨Nat.cast_nonneg _,hd⟩
  unfold level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [h.ge])]
  linarith [h.size]

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def components (t : Motion → γ → K) (x : Comparison) (i : γ × Bool) :=
  if i.2 then RCLike.re (t (ofPair x) i.1) else RCLike.im (t (ofPair x) i.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slopeCode (q : ℝ) (t : Motion → γ → K) :=
  Mesh.bin (level q 20) 0 ∘ components t

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem component_bound (t : Motion → γ → K) (x : Comparison) (i : γ × Bool) :
    |components t x i| ≤ ‖t (ofPair x) i.1‖ := by
  unfold components
  split
  · exact RCLike.abs_re_le_norm _
  exact RCLike.abs_im_le_norm _

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_approx (h : Large n q C) {t : Motion → γ → K} {x z : Comparison}
    (he : slopeCode q t x = slopeCode q t z) (i : γ) :
    ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*level q 10) := by
  have hb (j : Bool) := Mesh.same_bin (u:=components t x) (v:=components t z)
    (t:=level q 20) (a:=0) he (i,j)
  let w := t (ofPair x) i - t (ofPair z) i
  have hr : |RCLike.re w| ≤ exp (-level q 20) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    simpa [w,components,map_sub] using hb true
  have hi : |RCLike.im w| ≤ exp (-level q 20) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    simpa [w,components,map_sub] using hb false
  have hu : ‖w‖ ≤ 2 * exp (-level q 20) := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at h₁ h₂
    nlinarith only [h₁,h₂,RCLike.norm_sq_eq_def (z:=w),sq_nonneg (exp (-level q 20)),
      norm_nonneg w,exp_pos (-level q 20)]
  apply hu.trans
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.step (show (10:ℝ)+1 ≤ 20 by norm_num),h.tall (show (1:ℝ) ≤ 10 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_entropy (h : Large n q C) (hd : (Fintype.card γ:ℝ) ≤ level q 2)
    {p : Law Comparison} {t : Motion → γ → K}
    (ht : ∀ x ∈ p.space, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
    p.ent (slopeCode q t) ≤ level q 40 := by
  have hb (x) (hx : x ∈ p.space) (z) (hz : z ∈ p.space) (i : γ × Bool) :
      exp (level q 20) * |components t x i - components t z i| ≤ exp (level q 21) := by
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add ((component_bound t x i).trans (ht _ hx _))
        ((component_bound t z i).trans (ht _ hz _)))) (exp_pos _).le).trans ?_
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_self]
    linarith [h.level_mono (show (10:ℝ) ≤ 20 by norm_num),
      h.step (show (20:ℝ)+1 ≤ 21 by norm_num),h.tall (show (1:ℝ) ≤ 20 by norm_num)]
  apply le_trans (Mesh.bound (level_pos q 21).le hb 0)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have hc : Cap (Fintype.card γ) (2*q/10000) := ⟨Nat.cast_nonneg _,hd⟩
  unfold level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [h.size])]
  linarith [h.size]

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

variable {X : Type} (e : γ × ι ≃ X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rowAt (x : X → ℝ) (i : γ) : Coord ι := fun j => x (e (i,j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tags (z : ℂ → X → ℝ) (s b : ℝ) (a : ℂ) : Pencil.Stream γ ι :=
  fun i j => Mesh.bin s b (z a) (e (i,j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def joined (z : ℂ → X → ℝ) (x : Comparison) :=
  Sum.elim (z (Sample.source x)) (z (Sample.target x))

omit [Fintype γ] [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tags_eq {z : ℂ → X → ℝ} {s b : ℝ} {x y : Comparison} :
    fine (tags e z s b) x = fine (tags e z s b) y ↔
    (Mesh.bin s b ∘ joined z) x = (Mesh.bin s b ∘ joined z) y := by
  constructor
  · intro h
    ext1 k
    cases k with
    | inl l =>
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
      exact congrFun (congrArg Prod.fst (congrFun h i)) j
    | inr l =>
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
      exact congrFun (congrArg Prod.snd (congrFun h i)) j
  intro h
  exact funext fun i => Prod.ext (funext fun j => congrFun h (.inl (e (i,j))))
    (funext fun j => congrFun h (.inr (e (i,j))))

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tags_round (z : ℂ → X → ℝ) (s b : ℝ) (x y : ℂ) (i : γ) :
    ‖value (tags e z s b x i - tags e z s b y i) -
      rowAt e (exp s • (z x - z y)) i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  let k := e (i,j)
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le,value,Int.cast_sub,tags,rowAt,
    Mesh.bin,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith only [Int.floor_le (exp s*z x k+b),Int.floor_le (exp s*z y k+b),
    Int.lt_floor_add_one (exp s*z x k+b),Int.lt_floor_add_one (exp s*z y k+b)]

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_round (z : ℂ → X → ℝ) (s b : ℝ) (x y : Comparison) (i : γ) :
    ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i) -
      (rowAt e (exp s • (z (Sample.source x) - z (Sample.source y))) i,
       rowAt e (exp s • (z (Sample.target x) - z (Sample.target y))) i)‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨tags_round e z s b _ _ _,tags_round e z s b _ _ _⟩

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tags_gap {z : ℂ → X → ℝ} {s b r : ℝ} {x y : Comparison}
    (hr : 0 ≤ r) (hh : ∀ k, exp s * |joined z x k - joined z y k| ≤ r) (i : γ) :
    ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i)‖ ≤ r+1 := by
  rw [Prod.norm_def,max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ r+1)).mpr
  · intro j
    rw [Real.norm_eq_abs]
    exact (Mesh.gap (joined z x) (joined z y) (.inl (e (i,j))) s b).trans
      (add_le_add_left (hh _) 1)
  intro j
  rw [Real.norm_eq_abs]
  exact (Mesh.gap (joined z x) (joined z y) (.inr (e (i,j))) s b).trans
    (add_le_add_left (hh _) 1)

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

variable {X : Type} {e : γ × ι ≃ X} {o : γ → ℕ}
    {t : Motion → γ → K} {L : ChartGrid K ι}

variable [Fintype X] in

structure GraphChart (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ)
    (e : γ × ι ≃ X) (T : ℝ) (t : γ → K) (M : Module.End ℝ (X → ℝ)) :
    Prop where
  regular : ∀ i, L.Regular D (t i)
  graph : ∀ x, ‖x‖ ≤ exp (3*T) →
    ∀ i, (∀ j, o j < o i → ‖rowAt e x j‖ ≤ exp D.w) →
    ‖normal (t i) (L.frame (rowAt e x i,rowAt e (M x) i))‖ ≤ 1

namespace GraphChart

variable [Fintype X] {T : ℝ} {D : Widths} {M : Module.End ℝ (X → ℝ)}
    {u : γ → K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scales (D : Widths) : 2*(D.R:ℝ)+1 ≤ exp D.w := by
  have := D.Rhi
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [D.wp])]
  linarith [D.high,D.wide]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rounded (h : GraphChart L D o e T u M)
    {a : X → ℝ} (ha : ‖a‖ ≤ exp (3*T)) {v : Panel γ ι}
    (hv : ∀ i, ‖point (v i) - (rowAt e a i,rowAt e (M a) i)‖ ≤ 1)
    (i : γ) (hp : ∀ j, o j < o i → ‖point (v j)‖ ≤ 2*D.R) :
    ‖normal (u i) (L.center (v i))‖ ≤ exp (5*D.k) := by
  let Z := fun j => (rowAt e a j,rowAt e (M a) j)
  have hz (j) (hj : o j < o i) : ‖rowAt e a j‖ ≤ exp D.w :=
    (norm_fst_le (Z j)).trans (((norm_le_insert (point (v j)) _).trans
      (add_le_add (hp j hj) (hv j))).trans (scales D))
  have hh := h.graph a ha i hz
  have hg : ‖L.frame (Z i) - L.center (v i)‖ ≤ 100 := by
    rw [ChartGrid.center,norm_sub_rev,← map_sub]
    exact (L.fup _).trans (by linarith only [show ‖point (v i) - Z i‖ ≤ 1 from hv i])
  apply (norm_le_insert (normal (u i) (L.frame (Z i))) _).trans
  rw [← map_sub]
  apply le_trans (add_le_add hh ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right (h.regular i).norm _) hg (norm_nonneg _)
      (by unfold Widths.L; positivity))))
  unfold Widths.L
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_eq_right D.kp.le]
  rw [max_eq_right (by linarith [D.kp])]
  linarith [D.big]

end GraphChart

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace RealGrid
variable (D : RealGrid P q) {o : γ → ℕ} {e : γ × ι ≃ D.Space}
    {t : Motion → γ → K} {L : ChartGrid K ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shape_limits (h : Large P.card q C) :
    level q 400 ≤ D.T ∧ D.T ≤ level q 2300 := by
  rw [D.resolution]
  exact ⟨h.level_mono (by linarith [D.shape.bounds.1]),
    h.level_mono (by linarith [D.shape.bounds.2])⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem axes_limit (h : Large P.card q C) :
    (Fintype.card (D.Space ⊕ D.Space):ℝ) ≤ level q 2 := by
  rw [Fintype.card_sum,Nat.cast_add]
  have hn : (Fintype.card D.Space:ℝ) ≤ level q 1 := Layers.Size_level D.size
  linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),level_pos q 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem axes_equal (e : γ × ι ≃ D.Space) :
    axesCount γ ι = Fintype.card (D.Space ⊕ D.Space) := by
  rw [axesCount,Fintype.card_sum,← Fintype.card_congr e,Fintype.card_prod]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem endpoint_gap (s : Sample P D.E q D.A R)
    (x) (hx : x ∈ s.law.space) (z) (hz : z ∈ s.law.space) (i) :
    |D.point x i - D.point z i| ≤ exp (D.T/level q 100) := by
  have hx' := Finset.mem_product.mp (s.left_mem hx)
  have hz' := Finset.mem_product.mp (s.left_mem hz)
  rw [← Real.norm_eq_abs]
  cases i with
  | inl j =>
    exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.1 _ hz'.1)
  | inr j =>
    exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.2 _ hz'.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem room (h : Large P.card q C) {d : ℝ} (hd : d < D.T) :
    exp (d+level q 30) * exp (D.T/level q 100) ≤ exp (3*D.T) := by
  have ht := (level_pos ..).trans_le (D.shape_limits h).1
  have h₁ := h.level_mono (show (30:ℝ) ≤ 400 by norm_num)
  have h₂ : D.T/level q 100 ≤ D.T := div_le_self ht.le
    (by linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num)])
  rw [← exp_add,exp_le_exp]
  linarith [(D.shape_limits h).1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem encoded_step [Nonempty ι] (h : Large P.card q C) (s : Sample P D.E q D.A R)
    (e : γ × ι ≃ D.Space) (ht : ∀ x ∈ R, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
    ∃ d a b, Mesh.GoodStep s.law D.point (slopeCode q t) D.T (level q 30) d a b := by
  have hγ : (Fintype.card γ:ℝ) ≤ level q 2 := by
    apply le_trans _ (D.axes_limit h)
    rw [← D.axes_equal e,axesCount]
    exact_mod_cast Nat.le_mul_of_pos_right _ (by have := Fintype.card_pos (α:=ι); omega)
  exact Mesh.choose_step h (D.shape_limits h).1 (D.axes_limit h)
    (D.endpoint_gap s) (code_entropy h hγ (p:=s.law) ht) (D.terminal_entropy h s)

end RealGrid

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace RealGrid
variable (D : RealGrid P q) {o : γ → ℕ} {e : γ × ι ≃ D.Space}
    {t : Motion → γ → K} {L : ChartGrid K ι}

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_range (h : Large P.card q C) (s : Sample P D.E q D.A R)
    (e : γ × ι ≃ D.Space) {d : ℝ} (hd : d < D.T) (b : ℝ)
    (x) (hx : x ∈ s.law.space) (z) (hz : z ∈ s.law.space) (i : γ) :
    ‖Pencil.point (fine (tags e D.z (d+level q 30) b) x i -
      fine (tags e D.z (d+level q 30) b) z i)‖ ≤ exp (3*D.T)+1 :=
  tags_gap e (exp_pos _).le (fun k =>
    (mul_le_mul_of_nonneg_left (D.endpoint_gap s x hx z hz k) (exp_pos _).le).trans
      (D.room h hd)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_trial (h : Large P.card q C) (s : Sample P D.E q D.A R)
    (ho : Function.Injective o)
    (hg : ∀ x ∈ R, GraphChart L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x)))
    {d : ℝ} (hd : d < D.T) (b : ℝ) :
    Trial L h.widths o s.law (tags e D.z (d+level q 30) b) t (slopeCode q t) := by
  refine ⟨ho,fun x hx => (hg _ hx).regular,fun _ _ _ _ hc => code_approx h hc,?_⟩
  intro x hx z hz he i hp
  let r := d+level q 30
  let X := exp r • (D.z (Sample.source x) - D.z (Sample.source z))
  have hb : ‖X‖ ≤ exp (3*D.T) := by
    have hu := D.diameter _ (Finset.mem_product.mp (s.left_mem hx)).1
      _ (Finset.mem_product.mp (s.left_mem hz)).1
    rw [show X = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (D.room h hd)
  have hm : D.M (ofPair x) X = exp r • (D.z (Sample.target x) - D.z (Sample.target z)) := by
    unfold X
    rw [map_smul]
    have hx' := Motion.left_mem (s.all_mem hx)
    have hz' := Motion.left_mem (s.all_mem hz)
    rw [← he] at hz'
    exact congrArg (exp r • ·) ((D.acts _ (s.motions _ hx)).diff _ hx' _ hz').symm
  let f := tags e D.z r b
  let v : Panel γ ι := fine f x - fine f z
  have hv (j : γ) : ‖Pencil.point (v j) -
      (rowAt e X j,rowAt e (D.M (ofPair x) X) j)‖ ≤ 1 := by
    rw [hm]
    exact pair_round e D.z r b x z j
  exact (hg x hx).rounded hb hv i hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exclude [Nonempty ι] (h : Regime P q C) (hc : 0 < C) (g : GapAt K q)
    (s : Sample P D.E q D.A R) (hn : Places.count P.card ≤ Fintype.card γ)
    (ho : Function.Injective o)
    (hg : ∀ x ∈ R, GraphChart L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x))) :
    False := by
  obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩ := D.encoded_step h.toLarge s e (t:=t)
    (fun x hx i => ((hg x hx).regular i).norm)
  let w := level q 30
  let f := tags e D.z (d+w) b
  let J := Mesh.bin d a ∘ D.point
  have hs := D.tag_trial h.toLarge s ho hg hd b
  have h₁ : Trial.Capacity h.widths s.law f (binLimit q) := by
    apply capacity_of_diameter (M:=3*D.T) _ (D.tag_range h.toLarge s e hd b)
    · apply h.limit_size (D.shape_limits h.toLarge).2
      rw [D.axes_equal e]; exact D.axes_limit h.toLarge
    change level q 30 ≤ 3*D.T
    linarith [(D.shape_limits h.toLarge).1,
      h.level_mono (show (30:ℝ) ≤ 400 by norm_num),level_pos q 30]
  refine s.impossible h hc D.sub D.mid g hn hs h₁ J ?_ ?_
  · intro x _ z _ he i
    apply tags_gap e (exp_pos _).le _ i
    intro j
    rw [exp_add,mul_comm (exp d),mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Mesh.same_bin (t:=d) (a:=a) (u:=D.point x) (v:=D.point z) he j)
  rw [D.axes_equal e]
  apply hk.trans_eq
  exact s.law.cond_congr (fun _ _ _ _ _ => (tags_eq e).symm)

end RealGrid

end Erdos89.Scale

end
end
