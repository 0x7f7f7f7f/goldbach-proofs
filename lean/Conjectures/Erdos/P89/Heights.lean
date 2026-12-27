import Mathlib
import Conjectures.Erdos.P89.Scale

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Heights -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def level (q j : ℝ) := exp (j*q/10000)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mesh (q : ℝ) := exp (level q 22)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def growth (q : ℝ) := exp (level q 5)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def actionBound (q : ℝ) := exp (level q 16)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def detection (q : ℝ) := exp (level q 14)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def expense (q : ℝ) (P : Finset ℂ) := exp (-16*q)*P.card^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def toll (P : Finset ℂ) := (P.card:ℝ)^3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Limit (P : Finset ℂ) (q v : ℝ) := v ≤ exp (26*q) * toll P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem level_pos (q j : ℝ) : 0 < level q j := exp_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem level_add (q i j : ℝ) : level q (i+j) = level q i * level q j := by
  unfold level;rw [← exp_add];ring_nf

variable {j k : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.very_small (h : Large N q C) : Cap q (q/1000000) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/1000000 = q/2000000 + q/2000000 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/2000000)
  nlinarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.next (h : Large N q C) (j : ℝ) :
    10^12 * level q j ≤ level q (j+1) := by
  unfold level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.level_mono (h : Large N q C) (hj : j ≤ k) : level q j ≤ level q k :=
  Real.exp_le_exp.mpr (by gcongr; exact h.posq.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.level_ge (h : Large N q C) (hj : 1 ≤ j) : 10^12 * q ≤ level q j := by
  apply le_trans _ (h.level_mono hj)
  have := h.very_small
  unfold level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.step (h : Large N q C) (hj : j+1 ≤ k) :
    10^12*level q j ≤ level q k := (h.next j).trans (h.level_mono hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.level_range (h : Large N q C) (hj : 1 ≤ j) (hk : j ≤ 10000) :
    Range q (level q j) := by
  have hq := h.very_small
  constructor
  · unfold firstLevel level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.ge,h.size,mul_le_mul_of_nonneg_right hj h.posq.le]
  unfold level
  rw [exp_le_exp];linarith [mul_le_mul_of_nonneg_right hk h.posq.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.first_small (h : Large N q C) : 10000*firstLevel q ≤ level q 1 := by
  have hq := h.very_small
  unfold firstLevel level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.growth_ge (h : Large N q C) : factor q ≤ growth q := by
  unfold growth factor
  rw [exp_le_exp]
  linarith [h.ge,h.level_ge (show (1:ℝ) ≤ 5 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.two_factor (h : Large N q C) : 2 ≤ factor q := by
  unfold factor
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.supply_small (h : Large P.card q C) (hp : ratio P ≤ 1)
    (hv : Limit P q v) (hv' : Limit P q v') :
    (P.card:ℝ) + 2*expense q P + Real.sqrt ((distinctDistances P:ℝ)*(2*v+v')) ≤
      exp (-11*q)*P.card^2 := by
  have hd := h.distances hp
  have hn := h.num
  have hh : 2*v+v' ≤ 2*(exp (26*q)*toll P) + exp (26*q)*toll P := add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hv'
  apply le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))))
  unfold expense toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.small (h : Supply S G (expense q P) v) (hr : Regime P q C)
    (hs : S ⊆ P) (hv : Limit P q v) (hv' : Limit P q v')
    {A : Finset Segment} (ha : A ⊆ S ×ˢ S)
    (hh : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ A ∧ z.2 ∈ A ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    (A.card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  have hn : 0 ≤ v := by
    obtain ⟨E,_,ht⟩ := h
    simpa using ht ∅ (empty_subset _) (by simp)
  apply (h.test hs ha hh).trans
  apply le_trans _ (hr.supply_small hr.ratio_le hv hv')
  have : 0 ≤ expense q P := by unfold expense;positivity
  gcongr <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.limit_toll (h : Large P.card q C) : Limit P q (toll P) := by
  apply le_mul_of_one_le_left (by unfold toll;positivity)
  apply Real.one_le_exp_iff.mpr
  linarith [h.ge]

end Erdos89.Scale
end
end


/- UniformCost -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.prune_cost (h : Large N q C) (hb : Cap b (level q 3)) :
    2*factor q*(96*b*C*L N) ≤ growth q := by
  have hc := h.const
  rw [h.log,growth,factor]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 5 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.uniform_cost (h : Large P.card q C) (hb : Cap b (level q 3)) :
    Limit P q (1*(304*b^3*C*L P.card*P.card^3)/growth q) := by
  have hn := h.num
  have hc := h.const
  rw [h.log,Limit,toll,growth]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 5 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.poor (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G)) :
    ((d.poor P (growth q)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  obtain ⟨A,ha,hcov⟩ := h.cover he
  apply (hcov.poor_le hr.incidences hr.const.nonneg
    (by linarith [hr.two_factor,hr.growth_ge]) hb' hr.pos hd).trans
  exact (add_le_add (add_le_add le_rfl ha) le_rfl).trans
    (hr.supply_small hr.ratio_le hv (hr.uniform_cost hb))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.retain (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : P.card ≤ 2*d.U.card) :
    ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card ∧
    Uniform P (d.retain P (growth q)) d.X (growth q) := by
  have hp := h.poor hr hd hv hb hb' he
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (d.retention_loss P (growth q))
  push_cast at hl
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hr.pos
  have hu' : (P.card:ℝ) ≤ 2*d.U.card := by exact_mod_cast hu
  have ht : ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card := by
    have hh : 8*exp (-11*q) ≤ exp (-10*q) := by ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [hr.size]
    apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_left hu'
      (Nat.cast_nonneg (d.U \ d.retain P (growth q)).card : (0:ℝ) ≤ _),
      hl,hp,mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ))]
  refine ⟨ht,uniform_of_retain hd hu hr.pos ?_⟩
  have hh : 4*exp (-10*q) ≤ 1 := by
    rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [hr.size]
  rw [card_sdiff_of_subset (d.retain_sub _ _),
    Nat.cast_sub (card_le_card (d.retain_sub _ _))] at ht
  have ht' : (P.card:ℝ) ≤ 4*(d.retain P (growth q)).card := by
    linarith [mul_le_mul_of_nonneg_right hh hn.le]
  exact_mod_cast ht'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.uniform (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : P.card ≤ 2*d.U.card)
    (hready : ∀ z ∈ all d.U, G (ofPair z) → d.Ready P b (growth q) (ofPair z)) :
    ∃ E ⊆ d.U, ((d.U \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E d.X (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E d.X q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  obtain ⟨hl,hm⟩ := h.retain hr hd hv hb hb' he hu
  have ht : 2 ≤ growth q := hr.two_factor.trans hr.growth_ge
  have hm' : b ≤ growth q := hb.out (hr.level_mono (by norm_num))
  have hx := ((h.screen hr Subset.rfl hd (by linarith) hb' (exp_pos _)
    (hr.prune_cost hb) hready).occurs.mono (d.retain_sub P (growth q)) (fun _ hg => hg)
      le_rfl le_rfl).visible hr ((d.retain_sub _ _).trans hd)
  rw [show v+P.card^3+P.card^3 = v+2*toll P by unfold toll;ring] at hx
  refine ⟨_,d.retain_sub P (growth q),hl,hm,_,?_,hx⟩
  rintro g ⟨⟨⟨hg,he⟩,z,hz,rfl⟩,hh⟩
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  exact ⟨hg,covers_of_retain ht hm' hr.growth_ge hd hr.pos (Nat.cast_pos.mpr (by omega))
    (hready z hz hg).1 he,hh⟩

end Erdos89.Scale
end
end


/- FrameSize -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Size (q : ℝ) (ι : Type*) [Fintype ι] := Cap (Fintype.card ι) (q/10000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.sub (h : Size q ι) (I : Finset ι) : Cap I.card (q/10000) :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_univ I)).trans (Cap.le h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.dim (h : Size q ι) : (Fintype.card ι:ℝ) ≤ level q 1 := by
  simpa [level] using Cap.le h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.pow (h : Size q ι) (hl : Large N q C) (I : Finset ι)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap (x^I.card) (level q 2) := by
  have hn := h.sub I
  apply ((Cap.small hx hx').pow I.card).mono
  unfold level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hl.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.power (h : Size q ι) (_hl : Large N q C) (I : Finset ι) (j : ℝ) :
    Cap (exp (level q j)^I.card) (level q (j+1)) := by
  have hn := h.sub I
  apply ((Cap.unit _).pow I.card).mono
  unfold level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.frame_error (h : Large N q C) (hs : Size q ι) (I : Finset ι) :
    Fintype.card ι * (3^I.card * actionBound q) * (2*exp (level q 1)) ≤ mesh q := by
  have hm := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold Size at hs
  unfold actionBound mesh
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.level_mono (show (1:ℝ) ≤ 2 by norm_num),h.level_mono (show (2:ℝ) ≤ 16 by norm_num),
    h.step (show (16:ℝ)+1 ≤ 22 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.frame_radius (h : Large N q C) :
    2*(2*exp (level q 1))+4 ≤ exp (level q (3/2)) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);rw [max_def]
  have ht : 1000*level q 1 ≤ level q (3/2) := by
    unfold level;((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  split <;> linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.grid_count (h : Size q ι) (hl : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    Cap (gridCount (ι × Bool) ⌈exp (level q j)⌉₊) (level q (j+3/2)) := by
  have ha := (Cap.unit (level q j)).ceil (level_pos _ _).le
  have hb : Cap (2*(⌈exp (level q j)⌉₊:ℝ)+1) (2*level q j) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [hl.size,hl.level_ge hj]
  rw [gridCount,Fintype.card_prod,Fintype.card_bool]
  apply (hb.pow _).mono
  push_cast
  unfold level Size at *
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hl.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.count (hf : Frame a S I G B (mesh q) w)
    (h : Large N q C) (hs : Size q ι) :
    Cap ((complexAxes ι).data S (samples a w) (samples a w)).rows.card (level q (24+3/2)) := by
  have hh := hs.grid_count h (show (1:ℝ) ≤ 24 by norm_num)
  refine ⟨Nat.cast_nonneg _,le_trans (grid_card ?_) hh.le⟩
  intro t ht s hs' j
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs'
  apply le_trans ((complexAxes ι).gap _ _ j)
  apply le_trans _ (Nat.le_ceil _)
  have hu : ‖samples a w x - samples a w y‖ ≤ (mesh q)^I.card :=
    (pi_norm_le_iff_of_nonneg (by unfold mesh; positivity)).mpr
      fun k => (le_osc a (w k) hx hy).trans (hf.size k)
  apply (add_le_add hu le_rfl).trans
  have he : Cap ((mesh q)^I.card) (level q 23) := by
    convert hs.power h I 22 using 1
    all_goals norm_num [mesh]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (level_pos _ _).le]
  linarith [h.level_ge (show (1:ℝ) ≤ 23 by norm_num),h.step (show (23:ℝ)+1 ≤ 24 by norm_num),h.size]

end Erdos89.Scale
end
end


/- MeshTest -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def labelsOf (a : ι → Coordinate P) (w : ι → ι → ℂ) :=
  (complexAxes ι).cell ∘ samples a w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.uniform (hf : Frame a S I G (actionBound q) (mesh q) w)
    (h : Regime P q C) (hs : Size q ι) (ha : Family P q a S G)
    (hu : P.card ≤ 2*S.card) (hv : Limit P q v) (hg : Supply S G (expense q P) v) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E (labelsOf a w) (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  let d := (complexAxes ι).data S (samples a w) (samples a w)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount (ι × Bool) m
  let J := exp (level q 1)
  have hb : Cap b (level q 3) :=
    (hs.grid_count h.toLarge (show (1:ℝ) ≤ 3/2 by norm_num)).mono
      (h.level_mono (by norm_num))
  have he := hf.count h.toLarge hs
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    change Cap (d.rows.card:ℝ) (level q (24+3/2)) at he
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    have h₁ : level q (24+3/2) * 100 ≤ exp (8*q) := by
      unfold level
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 24+3/2 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 24+3/2 by norm_num),level_pos q 3]
  have hh (g) (hg : G g) (i) : ‖(a i).slope g‖ ≤ J ∧ 1 ≤ ‖(a i).slope g‖ * J := by
    have hj : exp (1000*firstLevel q) ≤ J := by
      apply exp_le_exp.mpr
      linarith [h.first_small,large_level h.size (le_refl (firstLevel q)),h.ge]
    exact ⟨(ha.band _ hg i).1.trans hj,(ha.band _ hg i).2.trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))⟩
  have hj : 1 ≤ J := one_le_exp_iff.mpr (level_pos ..).le
  obtain ⟨F,hF⟩ := hf.actions ha.sub (exp_pos _) hj hh (h.frame_error hs _)
  have hm : 2*(2*J)+4 ≤ m := h.frame_radius.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (z) (hz : z ∈ all S) (hgz : G (ofPair z)) :
      d.Ready P b (growth q) (ofPair z) :=
    ⟨(hF z hz hgz).1.valence (m:=m) (complexAxes ι) (by linarith only [hm]),h₀ _ hgz⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=samples a w) (w:=samples a w)
      (filter_subset _ _) F
      (fun z hz => hF z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1) (complexAxes ι) hm ?_
    intro z hz g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  exact hg.uniform (d:=d) h ha.sub hv hb (gridCount_one _ _) hq hu hr

end Erdos89.Scale
end
end


/- CellError -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Accurate {α : Type*} [Sub α] (X : ℂ → α) (z : ℂ → ℂ) :=
  ∀ x y s t : ℂ, X x - X y = X s - X t → ‖(z x - z y) - (z s - z t)‖ ≤ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cell_error {V κ : Type*} [NormedAddCommGroup V] (e : Axes V κ)
    {x y s t : V} (h : e.cell x - e.cell y = e.cell s - e.cell t) :
    ‖(x-y) - (s-t)‖ ≤ 4 := by
  apply le_trans (e.norm _ 2 (by norm_num) ?_) (by norm_num)
  intro j
  have hj := congrFun h j
  simp only [Pi.sub_apply,Axes.cell] at hj
  have ht := congrArg (fun m : ℤ => (m:ℝ)) hj
  push_cast at ht
  simp only [map_sub,abs_le]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord j y),Int.floor_le (e.coord j y),
    Int.lt_floor_add_one (e.coord j x),Int.floor_le (e.coord j x),
    Int.lt_floor_add_one (e.coord j s),Int.floor_le (e.coord j s),
    Int.lt_floor_add_one (e.coord j t),Int.floor_le (e.coord j t)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.accurate (hf : Frame a S I G B (mesh q) w) (h : Large N q C)
    (hs : Size q ι) (hb : b ∈ rows I) (hu : osc a S b ≤ exp (level q 20)) :
    Accurate (labelsOf a w) (along a b) := by
  obtain ⟨c,_,hc,he⟩ := hf.expand _ hb
  have ht : Fintype.card ι * ‖c‖ * 4 ≤ 1 := by
    have ht : Fintype.card ι * (3^I.card * osc a S b) * 4 ≤ mesh q := by
      have h₁ := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
      have h₂ : Cap (osc a S b) (level q 20) := ⟨osc_nonneg ..,hu⟩
      unfold Size at hs
      unfold mesh
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
        h.level_mono (show (2:ℝ) ≤ 20 by norm_num),h.step (show (20:ℝ)+1 ≤ 22 by norm_num)]
    apply le_of_mul_le_mul_left _ (show 0 < mesh q from exp_pos _)
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _),ht]
  intro x y s t hx
  have hm : ‖(samples a w x-samples a w y)-(samples a w s-samples a w t)‖ ≤ 4 :=
    cell_error (complexAxes ι) hx
  unfold Describes at hc
  simp only [hc,← dotProduct_sub]
  exact (dot_norm ..).trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ht)

end Erdos89.Scale
end
end


/- ProjectionCount -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def squares (z : ℂ → ℂ) := Axes.plane.cell ∘ z
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def occupied (S : Finset ℂ) (z : ℂ → ℂ) := ((S.image (squares z)).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Uniform.project (hh : Uniform P E X T) (h : Accurate X z)
    (hy : S ⊆ E) (F : ℂ → β) (hf : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ 2) :
    occupied E z * (S.image X).card ≤
      64*T^80*(E.image X).card*((S.image F).card:ℝ)*121 := by
  obtain ⟨A,ha,h₁,hi⟩ := representatives E (squares z)
  obtain ⟨B,hb,h₂,hj⟩ := representatives S X
  let p : Segment → α × β := fun r => (X r.1 - X r.2,F r.2)
  let D := (E.image X - E.image X) ×ˢ (S.image F)
  have hu (r) (hr : r ∈ A ×ˢ B) : p r ∈ D := by
    obtain ⟨hx,hy'⟩ := mem_product.mp hr
    exact mem_product.mpr ⟨sub_mem_sub (mem_image_of_mem X (ha hx))
      (mem_image_of_mem X (hy (hb hy'))),mem_image_of_mem F (hb hy')⟩
  unfold occupied
  rw [← h₁,← h₂,← Nat.cast_mul,← card_product]
  apply le_trans (b := (D.card:ℝ)*121)
  · apply fibers hu
    intro d _
    let Z := (A ×ˢ B).filter fun r => p r = d
    have hf' (r) (hr : r ∈ Z) (s) (hs : s ∈ Z) :
        X r.1 - X r.2 = X s.1 - X s.2 ∧ F r.2 = F s.2 :=
      Prod.mk.inj ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm : p r = p s)
    have he : Set.InjOn (Axes.plane.cell ∘ (fun r : Segment => z r.1)) ↑Z := by
      intro r hr s hs he
      obtain ⟨hx,hy'⟩ := mem_product.mp (mem_filter.mp hr).1
      obtain ⟨hx',hy''⟩ := mem_product.mp (mem_filter.mp hs).1
      have e := hi hx hx' he
      have hh := (hf' _ hr _ hs).1
      rw [e] at hh
      exact Prod.ext e (hj hy' hy'' (sub_right_injective hh))
    rw [← card_image_iff.mpr he]
    apply planar_fiber
    intro r hr s hs
    obtain ⟨h₁,h₂⟩ := hf' _ hr _ hs
    have h₃ := hf _ (hb (mem_product.mp (mem_filter.mp hr).1).2)
      _ (hb (mem_product.mp (mem_filter.mp hs).1).2) h₂
    have h₄ := h _ _ _ _ h₁
    have ht : z r.1-z s.1 = (z r.1-z r.2-(z s.1-z s.2))+(z r.2-z s.2) := by abel
    rw [ht]
    exact (norm_add_le ..).trans (by linarith)
  unfold D
  rw [card_product,Nat.cast_mul]
  gcongr
  exact hh.growth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Covers.count (hh : Uniform P E X T) (he : E.Nonempty)
    (ht : 1 ≤ T) (h : Accurate X z) (hg : Covers P E X q T g)
    (hy : S ⊆ E) (hm : mass P g ≤ factor q * pop (S ×ˢ E) g)
    (F : ℂ → β) (hf : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*T^102 * (S.image F).card := by
  have hx : (0:ℝ) < (E.image X).card := Nat.cast_pos.mpr (card_pos.mpr (he.image _))
  have h₁ := hg S hy hm
  have h₂ := hh.project h hy F hf
  have h₃ : 0 ≤ occupied E z := Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h₁ h₃,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T^22 by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Covers.initial (hh : Uniform P E X T) (he : E.Nonempty)
    (ht : 1 ≤ T) (h : Accurate X z) (hg : Covers P E X q T g)
    (hy : S ⊆ E) (hm : mass P g ≤ factor q * pop (S ×ˢ E) g)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*T^102 := by
  apply (hg.count hh he ht h hy hm (fun _ => ()) (fun _ hx _ hy _ => hf _ hx _ hy)).trans
  apply mul_le_of_le_one_right (by positivity)
  exact_mod_cast (card_le_univ (S.image fun _ => ()))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Covers.step {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f : ι → ℂ}
    (hh : Uniform P E X T) (he : E.Nonempty) (hp : E ⊆ P)
    (ht : 1 ≤ T) (h : Accurate X (along a (moved a g f))) (hg : Covers P E X q T g)
    (hv : Visible P E q g) :
    occupied E (along a (moved a g f)) ≤ 7744*T^102 * occupied E (along a f) := by
  let S := domain E g
  have hs : S ⊆ E := filter_subset _ _
  have hx (x) (hx : x ∈ S) : g.act x ∈ E := (mem_filter.mp hx).2
  have hj (x) (hx' : x ∈ S) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr ⟨hp (hs hx'),hp (hx _ hx')⟩,rfl⟩
  have heq : matchesOf (S ×ˢ E) g = matchesOf (E ×ˢ E) g := by
    ext t
    simp only [mem_matchesOf,mem_product,S,domain,mem_filter]
    grind
  have hm : mass P g ≤ factor q * pop (S ×ˢ E) g := by
    rw [Visible,← pop_full E] at hv
    unfold pop; rw [heq];exact hv
  apply (hg.count hh he ht h hs hm (squares (along a f) ∘ g.act) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    rw [← image_image]
    exact card_le_card (image_mono _ (image_subset_iff.mpr hx))
  intro x hx' y hy' hxy
  have hu := along_moved (a:=a) (f:=f) (hj x hx') (hj y hy')
  exact hu ▸ Axes.plane.near hxy

end Erdos89.Scale
end
end


/- Selection -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {α : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select_rows (A : Finset α) (f : α → ι → ℂ) (I : Finset ι)
    (hf : ∀ x ∈ A, f x ∈ rows I) :
    ∃ B ⊆ A, B.card ≤ I.card ∧
      ∀ (t : ι → ℂ) (r : ℝ), 0 ≤ r → (∀ x ∈ B, ‖f x ⬝ᵥ t‖ ≤ r) →
        ∀ x ∈ A, ‖f x ⬝ᵥ t‖ ≤ 3^I.card * r := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨∅,empty_subset _,le_rfl,?_⟩
    intro t r hr _ x hx
    simp [rows_empty (hf x hx),hr]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty A with he|hn
    · subst A;exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨p,hp,hm⟩ := A.exists_max_image (fun x => ‖f x i‖) hn
    let c := fun x => f x i / f p i
    have hb (x) (hx : x ∈ A) : ‖c x‖ ≤ 1 := by
      unfold c; rw [norm_div]
      exact div_le_one_of_le₀ (hm x hx) (norm_nonneg _)
    let g := fun x => f x - c x • f p
    have hg (x) (hx : x ∈ A) : g x ∈ rows I := by
      apply rows_reduce ((rows _).sub_mem (hf _ hx) ((rows _).smul_mem _ (hf _ hp)))
      by_cases he : f p i = 0
      · have h₀ : f x i = 0 := norm_le_zero_iff.mp (by simpa [he] using hm x hx)
        simp [he,h₀]
      simp [c,div_mul_cancel₀ _ he]
    obtain ⟨B,hB,hk,ht⟩ := ih g hg
    refine ⟨insert p B,insert_subset hp hB,(card_insert_le _ _).trans (by omega),?_⟩
    intro t r hr hs x hx
    have h₁ : ‖f p ⬝ᵥ t‖ ≤ r := hs p (mem_insert_self ..)
    have h₂ (y) (hy : y ∈ A) : ‖(c y • f p) ⬝ᵥ t‖ ≤ r := by
      rw [smul_dotProduct,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb y hy)).trans h₁
    have h₃ : ∀ y ∈ B, ‖g y ⬝ᵥ t‖ ≤ r+r := by
      intro y hy
      unfold g; rw [sub_dotProduct]
      exact norm_sub_le_of_le (hs y (mem_insert_of_mem hy)) (h₂ y (hB hy))
    have hu := ht t (r+r) (by positivity) h₃ x hx
    have he : f x ⬝ᵥ t = g x ⬝ᵥ t + (c x • f p) ⬝ᵥ t := by
      unfold g; rw [sub_dotProduct,sub_add_cancel]
    rw [he,pow_succ]
    exact (norm_add_le ..).trans (by
      linarith only [hu,h₂ _ hx,le_mul_of_one_le_left hr
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=I.card))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select_along (a : ι → Coordinate P) (A : Finset (ι → ℂ)) (I : Finset ι)
    (hf : ∀ x ∈ A, x ∈ rows I) :
    ∃ B ⊆ A, B.card ≤ I.card ∧
      ∀ (x y : ℂ) (r : ℝ), 0 ≤ r → (∀ f ∈ B, ‖along a f x - along a f y‖ ≤ r) →
        ∀ f ∈ A, ‖along a f x - along a f y‖ ≤ 3^I.card * r := by
  obtain ⟨B,hb,hc,ht⟩ := select_rows A id I hf
  refine ⟨B,hb,hc,?_⟩
  intro x y
  simp only [along,← dotProduct_sub]
  exact ht _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem union_bound {β : Type*} [DecidableEq β] (A : Finset α) (F : α → Finset β)
    {r : ℝ} (h : ∀ i ∈ A, ((F i).card:ℝ) ≤ r) :
    ((A.biUnion F).card:ℝ) ≤ A.card * r := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Nearly (a : ι → Coordinate P) (S : Finset ℂ) (δ u : ℝ) (f : ι → ℂ) :=
  ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ δ ∧ osc a U f ≤ u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_finite (A : Finset (ι → ℂ)) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : ∀ f ∈ A, f ∈ rows I ∧ Nearly a S δ u f) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ I.card * δ ∧ ∀ f ∈ A, osc a U f ≤ 3^I.card * u := by
  obtain ⟨B,hb,hk,ht⟩ := select_along a A I (fun _ hf => (hA _ hf).1)
  choose! V hv hd' hu' using fun f hf => (show Nearly a S δ u f from (hA f (hb hf)).2)
  let U := S \ B.biUnion fun f => S \ V f
  have hs : U ⊆ S := sdiff_subset
  have hp (f) (hf : f ∈ B) : U ⊆ V f := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    exact by_contra fun he' => he (mem_biUnion.mpr ⟨f,hf,mem_sdiff.mpr ⟨hx,he'⟩⟩)
  refine ⟨U,hs,?_,?_⟩
  · have hh : S \ U ⊆ B.biUnion (fun f => S \ V f) := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      exact by_contra fun he' => he (mem_sdiff.mpr ⟨hx,he'⟩)
    exact (Nat.cast_le.mpr (card_le_card hh)).trans ((union_bound _ _ hd').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd))
  intro f hf
  apply osc_le (by positivity)
  intro x hx y hy
  exact ht x y u hu (fun b h => (le_osc _ _ (hp b h hx) (hp b h hy)).trans (hu' b h)) _ hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine (A : (ι → ℂ) → Prop) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : ∀ f, A f → f ∈ rows I ∧ Nearly a S δ u f) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ I.card * δ ∧ ∀ f, A f → osc a U f ≤ 3^I.card * u := by
  let D := S.powerset.filter fun U => ((S \ U).card:ℝ) ≤ I.card * δ
  by_contra! h
  have he (U) (hU : U ∈ D) : ∃ f, A f ∧ 3^I.card * u < osc a U f := by
    obtain ⟨hs,hk⟩ := mem_filter.mp hU
    exact h U (mem_powerset.mp hs) hk
  choose! f hf hh using he
  have hb (b) (hb : b ∈ D.image f) : A b := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hb
    exact hf U hU
  obtain ⟨U,hU,h₁,h₂⟩ := combine_finite _ hd hu (fun b h => hA _ (hb b h))
  have ht : U ∈ D := mem_filter.mpr ⟨mem_powerset.mpr hU,h₁⟩
  exact (hh U ht).not_ge (h₂ _ (mem_image_of_mem f ht))

end Erdos89.Scale
end
end


/- RowWords -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def words (a : ι → Coordinate P) (A : Finset Motion) (f : ι → ℂ) :
    ℕ → Finset (ι → ℂ)
  | 0 => {f}
  | j+1 => words a A f j ∪ A.biUnion fun g => (words a A f j).image (moved a g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem word_self (a : ι → Coordinate P) (A : Finset Motion) (f : ι → ℂ) (j : ℕ) :
    f ∈ words a A f j := by
  induction j with
  | zero => simp [words]
  | succ j ih => rw [words];exact mem_union_left _ ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem word_step : b ∈ words a A f (j+1) ↔
    b ∈ words a A f j ∨ ∃ g ∈ A, ∃ u ∈ words a A f j, moved a g u = b := by
  simp only [words,mem_union,mem_biUnion,mem_image]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem word_support (hf : f ∈ rows I) (hb : b ∈ words a A f j) : b ∈ rows I := by
  induction j generalizing b with
  | zero => simp [words] at hb; exact hb.symm ▸ hf
  | succ j ih =>
    rcases word_step.mp hb with h|⟨g,_,t,ht,rfl⟩
    · exact ih h
    exact rows_moved (ih ht)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moved_residual (a : ι → Coordinate P) (g k : Motion) (i : ι) (f : ι → ℂ) :
    moved a k (residual a g i f) = residual a g i (moved a k f) := by
  ext1 j
  simp only [moved,residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem word_residual (hb : b ∈ words a A (residual a g i f) j) :
    ∃ u ∈ words a A f j, residual a g i u = b := by
  induction j generalizing b with
  | zero =>
    simp only [words,mem_singleton] at hb ⊢
    exact ⟨f,rfl,hb.symm⟩
  | succ j ih =>
    rcases word_step.mp hb with h|⟨k,hk,t,ht,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := ih h
      exact ⟨u,word_step.mpr (.inl hu),rfl⟩
    obtain ⟨u,hu,rfl⟩ := ih ht
    exact ⟨moved a k u,word_step.mpr (.inr ⟨k,hk,u,hu,rfl⟩),(moved_residual ..).symm⟩

variable {α : Type*} {F : ℂ → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Tracks (a : ι → Coordinate P) (E : Finset ℂ) (A : Finset Motion) (F : ℂ → α)
    (f : ι → ℂ) (j : ℕ) (D : ℝ) :=
  ∀ b ∈ words a A f j, ∀ x ∈ E, ∀ y ∈ E, F x = F y → ‖along a b x - along a b y‖ ≤ D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Tracks.residual (h : Tracks a E A F f (j+1) D) (hg : g ∈ A)
    (hi : ‖(a i).slope g‖ ≤ B) :
    Tracks a E A F (Scale.residual a g i f) j ((1+B)*D) := by
  intro b hb x hx y hy he
  obtain ⟨u,hu,rfl⟩ := word_residual hb
  have h₁ := h _ (word_step.mpr (.inl hu)) _ hx _ hy he
  have h₂ := h _ (word_step.mpr (.inr ⟨g,hg,u,hu,rfl⟩)) _ hx _ hy he
  rw [Scale.residual,along_sub,along_sub,along_smul,along_smul,sub_sub_sub_comm,← mul_sub, add_mul,one_mul]
  exact norm_sub_le_of_le h₂ ((norm_mul ..).le.trans (mul_le_mul hi h₁ (norm_nonneg _)
    ((norm_nonneg _).trans hi)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem track_words (h : Large N q C) (hs : Size q ι) (hf : f ∈ rows I)
    (hh : ∀ b ∈ words a A f I.card, Cap (occupied E (along a b)) (level q 8)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 9) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  obtain ⟨B,hB,hk,ht⟩ := select_along a _ I (fun b hb => word_support hf
    (show b ∈ words a A f I.card from hb))
  let X := fun b : B => squares (along a b.val)
  let F := fun x b => X b x
  refine ⟨B,F,?_,?_⟩
  · have hu : E.image F ⊆ Fintype.piFinset (fun b : B => E.image (X b)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_card hu)).trans ?_⟩
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (b := ∏ _b : B, exp (level q 8))
    · exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun b _ => (hh _ (hB b.property)).le)
    rw [prod_const,card_univ,Fintype.card_coe]
    apply (pow_le_pow_right₀ (one_le_exp_iff.mpr (level_pos _ _).le) hk).trans
    exact (hs.power h I 8).out (h.level_mono (by norm_num))
  intro b hb x _ y _ he
  exact ht _ _ 2 (by norm_num) (fun u hu => Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb

end Erdos89.Scale
end
end


/- WordCost -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Band.relax {c : ℂ} (hb : Band q c) (h : Large N q C) :
    ‖c‖ ≤ exp (level q 1) ∧ 1 ≤ ‖c‖ * exp (level q 1) := by
  have hu : exp (1000*firstLevel q) ≤ exp (level q 1) := by
    apply exp_le_exp.mpr
    linarith [h.first_small,level_pos q 1]
  exact ⟨hb.1.trans hu,hb.2.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Action.bound (hb : Action a S I G (actionBound q)) (h : Large N q C)
    (hh : ∀ i, Band q ((a i).slope g)) (hg : G g) (hf : f ∈ rows I) :
    osc a S (moved a g f) ≤ exp (level q 17) * osc a S f := by
  rcases eq_empty_or_nonempty I with he|⟨i,_⟩
  · subst I
    obtain rfl := rows_empty hf
    have h₀ : moved a g 0 = 0 := by ext1; simp [moved]
    simp [h₀,osc]
  have hr := hb _ hg _ hf i
  have hl := osc_nonneg a S f
  have he : osc a S (moved a g f) ≤ osc a S (residual a g i f) +
      ‖(a i).slope g‖ * osc a S f := by
    rw [← osc_smul]
    unfold osc residual
    rw [map_sub]
    exact le_trans (by rw [sub_add_cancel]) (norm_add_le
      (onPairs a S (moved a g f)-onPairs a S ((a i).slope g • f)) (onPairs a S ((a i).slope g • f)))
  apply (he.trans (add_le_add hr
    (mul_le_mul_of_nonneg_right ((hh i).relax h).1 hl))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  unfold actionBound
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (h.level_mono (by norm_num))]
  linarith [h.step (show (16:ℝ)+1 ≤ 17 by norm_num),h.level_ge (show (1:ℝ) ≤ 16 by norm_num),
    h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem word_bound {F : (ι → ℂ) → ℝ} {j : ℕ} (hk : 1 ≤ B)
    (hb : b ∈ words a A f j) (hn : ∀ c, 0 ≤ F c)
    (he : ∀ g ∈ A, ∀ c ∈ words a A f j, F (moved a g c) ≤ B*F c) :
    F b ≤ B^j * F f := by
  induction j generalizing b with
  | zero => simp [words] at hb; simp [hb]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    have ht (u) (hu : u ∈ words a A f j) :=
      ih hu fun g hg c hc => he g hg c (word_step.mpr (Or.inl hc))
    rcases word_step.mp hb with h|⟨g,hg,c,hc,rfl⟩
    · exact (le_mul_of_one_le_left (hn b) hk).trans
        (mul_le_mul_of_nonneg_left (ht b h) (by linarith))
    exact (he _ hg _ (word_step.mpr (Or.inl hc))).trans
      (mul_le_mul_of_nonneg_left (ht _ hc) (by linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Action.word (hb : Action a S I G (actionBound q)) (h : Large N q C)
    (hs : Size q ι) (hh : ∀ g ∈ A, ∀ i, Band q ((a i).slope g))
    (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I) (hu : osc a S f ≤ exp (level q 19))
    (he : b ∈ words a A f I.card) : osc a S b ≤ exp (level q 20) := by
  have hk : 1 ≤ exp (level q 17) := one_le_exp_iff.mpr (level_pos ..).le
  apply (word_bound hk he (osc_nonneg a S) (fun g ht _ hm =>
    hb.bound h (hh g ht) (hg g ht) (word_support hf hm))).trans
  have ht := hs.power h I 17
  have hv : Cap (osc a S f) (level q 19) := ⟨osc_nonneg ..,hu⟩
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_mono (show 17+1 ≤ (19:ℝ) by norm_num),
    h.step (show (19:ℝ)+1 ≤ 20 by norm_num),level_pos q 19]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.growth_cost (h : Large N q C) :
    7744*growth q^102 ≤ exp (level q 6) := by
  unfold growth
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 5 by norm_num),
    h.step (show (5:ℝ)+1 ≤ 6 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.tracked (hw : Frame a S I G (actionBound q) (mesh q) w)
    (hb : Action a S I G (actionBound q)) (h : Large N q C) (hs : Size q ι)
    (ha : Family P q a S G)
    (he : E.Nonempty) (hu : E ⊆ S) (hd : Uniform P E (labelsOf a w) (growth q))
    (hg : ∀ g ∈ A, G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g)
    (hf : f ∈ rows I) (h₁ : osc a S f ≤ exp (level q 19))
    (h₂ : occupied E (along a f) ≤ exp (level q 6)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 9) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  have hc : 1 ≤ growth q := one_le_exp_iff.mpr (level_pos ..).le
  have hz : 1 ≤ exp (level q 6) := one_le_exp_iff.mpr (level_pos ..).le
  have hn (b) : 0 ≤ occupied E (along a b) := Nat.cast_nonneg _
  apply track_words h hs hf
  intro b ht
  refine ⟨hn _,?_⟩
  apply (word_bound (F:=fun b => occupied E (along a b)) hz ht hn ?_).trans
  · have hp := hs.power h I 6
    have hh : Cap (occupied E (along a f)) (level q 6) := ⟨hn _,h₂⟩
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (6:ℝ) ≤ 6+1 by norm_num),
      h.step (show (6:ℝ)+1+1 ≤ 8 by norm_num),level_pos q 6]
  intro g hg' c hx
  have hy := (hb.bound h (ha.band _ (hg _ hg').1) (hg _ hg').1 (word_support hf hx))
  have hj : osc a S (moved a g c) ≤ exp (level q 20) := by
    apply hy.trans
    have hk : 1 ≤ exp (level q 17) := one_le_exp_iff.mpr (level_pos ..).le
    have hv := word_bound hk hx (osc_nonneg a S) (fun k ht _ hm =>
      hb.bound h (ha.band _ (hg _ ht).1) (hg _ ht).1 (word_support hf hm))
    apply (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans
    have hp := hs.power h I 17
    have hu' : Cap (osc a S f) (level q 19) := ⟨osc_nonneg ..,h₁⟩
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (17:ℝ) ≤ 17+1 by norm_num),
      h.level_mono (show (17:ℝ)+1 ≤ 19 by norm_num),
      h.step (show (19:ℝ)+1 ≤ 20 by norm_num),level_pos q 19]
  have hh := hw.accurate h hs (rows_moved (word_support hf hx)) hj
  exact ((hg _ hg').2.1.step hd he (hu.trans ha.sub) hc hh (hg _ hg').2.2).trans
    (mul_le_mul_of_nonneg_right h.growth_cost (hn _))

end Erdos89.Scale
end
end


/- LongRows -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close_ratios {x x' y y' z₁ z₂ : ℂ} {D H u L n : ℝ}
    (hl : 0 < L) (hL : L ≤ ‖x‖) (hn : 0 ≤ n)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ u) (hy : ‖y-y'‖ ≤ u)
    (h₃ : ‖z₂‖ ≤ H) (h₄ : 1 ≤ ‖z₂‖*H)
    (hk : n*H*(D+u+D+H*u) ≤ L) :
    n * ‖z₁/z₂ - 1‖ ≤ 1 := by
  have hp : 0 < ‖z₂‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he
    rw [← he,zero_mul] at h₄
    norm_num at h₄
  have hh : 0 ≤ H := hp.le.trans h₃
  have hd : ‖z₁-z₂‖*‖x‖ ≤ D+u+D+H*u := by
    rw [← norm_mul,show (z₁-z₂)*x = ((z₁*x-y)+(y-y')) + (y'-z₂*x') - z₂*(x-x') by ring]
    rw [norm_sub_rev] at h₁
    apply norm_sub_le_of_le (by exact (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add h₁ hy)) h₂))
    rw [norm_mul]
    exact mul_le_mul h₃ hx (norm_nonneg _) hh
  have ht := (mul_le_mul_of_nonneg_left hd (mul_nonneg hn hh)).trans (hk.trans hL)
  have hu : n * ‖z₁-z₂‖ * H ≤ 1 := by
    apply le_of_mul_le_mul_right _ (hl.trans_le hL)
    linarith only [ht]
  rw [div_sub_one (norm_ne_zero_iff.mp hp.ne'),norm_div,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  apply le_of_mul_le_mul_right (hu.trans h₄)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.compare_scale (h : Large N q C) (hy : Range q y) (ht : level q 1 ≤ y) (hd : 1 ≤ D) :
    32*(precision y:ℝ)*exp (level q 1) *
      (D+2*exp y+D+exp (level q 1)*(2*exp y)) ≤ exp (1000*y)*D := by
  · have hu : 1 ≤ y := by linarith [h.size,large_level h.size hy.1]
    have he := prec_high hu
    let R := exp (level q 1)
    have h₀ : 32*(precision y:ℝ)*R*(1+2*exp y+1+R*(2*exp y)) ≤ exp (1000*y) := by
      unfold R
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      simp only [max_def]
      split_ifs <;> linarith [h.size,large_level h.size hy.1]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (by linarith))
    rw [mul_assoc (32*_ * R),add_mul,add_mul,add_mul,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (add_le_add (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) hd)) le_rfl)
      (le_mul_of_one_le_right (by positivity) hd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def gapFactor (q : ℝ) := exp (1000*level q 10)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem long_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : gapFactor q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 10)) (hy : ‖y-y'‖ ≤ 2*exp (level q 10))
    (h₃ : Band q z₂) :
    32*(precision (level q 10):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)

end Erdos89.Scale
end
end


/- LongCount -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

variable {α : Type*} [DecidableEq α] {F : ℂ → α} {R : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def code (F : ℂ → α) (z : Comparison) :=
  ((F z.1.1,F z.1.2),(F z.2.1,F z.2.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_count (hr : R ⊆ all S) (F : ℂ → α) :
    (R.image (code F)).card ≤ (S.image F).card ^ 4 := by
  let T := S.image F ×ˢ S.image F
  have hm (p) (hp : p ∈ S.offDiag) : (F p.1,F p.2) ∈ T :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp hp).1,
      mem_image_of_mem _ (mem_offDiag.mp hp).2.1⟩
  have hh : R.image (code F) ⊆ T ×ˢ T := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hr hz)
    exact mem_product.mpr ⟨hm _ h₁,hm _ h₂⟩
  apply (card_le_card hh).trans
  unfold T;rw [card_product,card_product];exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def delta (z : ℂ → ℂ) (p : Segment) := z p.1 - z p.2

omit [DecidableEq α] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem delta_close {r s : Segment}
    (h : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hr : r ∈ S.offDiag) (hs : s ∈ S.offDiag)
    (he : (F r.1,F r.2) = (F s.1,F s.2)) :
    ‖delta z r - delta z s‖ ≤ 2*exp (level q 10) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hr
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hs
  rw [delta,delta,sub_sub_sub_comm,two_mul]
  exact norm_sub_le_of_le (h _ hx _ hu (Prod.mk.inj he).1)
    (h _ hy _ hv (Prod.mk.inj he).2)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.long_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, gapFactor q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 10
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    unfold y;linarith [h.level_mono (show (9:ℝ) ≤ 10 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),long_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (delta_close ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (delta_close ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.mono (ha : Family P q a S G) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Family P q a U G' where
  sub := hs.trans ha.sub
  bounded := fun i _ hx => ha.bounded i _ (hs hx)
  disk := fun i y hy c => lt_of_le_of_lt (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hs))) (ha.disk i y hy c)
  slopes := fun i y hy => (ha.slopes i y hy).mono hs le_rfl
  mid := fun g h => ha.mid g (hg g h)
  sep := fun g h => ha.sep g (hg g h)
  band := fun g h => ha.band g (hg g h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def longEdges (S : Finset ℂ) (z : ℂ → ℂ) (r : ℝ) :=
  (S ×ˢ S).filter fun p => r ≤ ‖delta z p‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.long_edges (ha : Family P q a S G) (h : Regime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 10))
    (hu : U ⊆ S) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (gapFactor q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  apply hs.small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.long_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)

end Erdos89.Scale
end
end


/- Crop -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem loss_trans {V : Finset ℂ} (hu : U ⊆ S) (hv : V ⊆ U)
    (h : ((S \ U).card:ℝ) ≤ u) (h' : ((U \ V).card:ℝ) ≤ v) :
    ((S \ V).card:ℝ) ≤ u+v := by
  have he : (S \ V).card = (S \ U).card + (U \ V).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hv
    have := card_sdiff_add_card_eq_card (hv.trans hu)
    omega
  rw [he,Nat.cast_add];exact add_le_add h h'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem crop (hd : 0 ≤ D) (hu : 0 ≤ u)
    (he : ((longEdges S (along a f) D).card:ℝ) ≤ u^2) :
    Nearly a S u (2*D) f := by
  by_cases hh : (S.card:ℝ) ≤ u
  · exact ⟨∅,empty_subset _,by simpa using hh,osc_le (by positivity) (by simp)⟩
  let E := longEdges S (along a f) D
  have hn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (hu.trans_lt (lt_of_not_ge hh)))
  have hm : ∀ t ∈ E, t.1 ∈ S :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  have hs : (E.card:ℝ) ≤ S.card * u :=
    he.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_not_ge hh) hu)
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=E) (t:=S) hm,Nat.cast_sum,← nsmul_eq_mul,← sum_const] at hs
  obtain ⟨x,hx,ht⟩ := exists_le_of_sum_le hn hs
  let U := S.filter fun y => ‖along a f x - along a f y‖ < D
  refine ⟨U,filter_subset _ _,?_,osc_le (by positivity) ?_⟩
  · apply le_trans _ ht
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy,he⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,le_of_not_gt
        (fun h => he (mem_filter.mpr ⟨hy,h⟩))⟩,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  intro y hy z hz
  have hy' := (mem_filter.mp hy).2.le
  have hz' := (mem_filter.mp hz).2.le
  rw [two_mul,show along a f y - along a f z =
    (along a f x - along a f z) - (along a f x - along a f y) by abel]
  exact norm_sub_le_of_le hz' hy'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cropCost (q : ℝ) (P : Finset ℂ) (h : 0 ≤ q) :
    exp (-11*q)*(P.card:ℝ)^2 ≤ (exp (-5*q)*P.card)^2 := by
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  push_cast
  linarith

end Erdos89.Scale
end
end


/- Diameter -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

variable {α : Type*} [DecidableEq α] {F : ℂ → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def multiplierCost (q : ℝ) := 1+exp (level q 1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def diameterCost (q : ℝ) (ι : Type*) [Fintype ι] :=
  (3:ℝ)^(Fintype.card ι)*2*gapFactor q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diameter_ge (q : ℝ) (ι : Type*) [Fintype ι] : 1 ≤ diameterCost q ι :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (level_pos ..).le))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.propagate (ha : Family P q a E G) (h : Regime P q C)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 9))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 10)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ diameterCost q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := diameterCost q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (diameter_ge ..)
    have hm' : D ≤ exp (level q 10) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(gapFactor q*d)) f := by
      have hp : 0 < gapFactor q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      apply ha.long_edges h hs hv hc _ hu hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < gapFactor q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(gapFactor q*d)) =
      diameterCost q ι * diameterCost q ι ^ I.card by unfold d diameterCost;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.tracking_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    multiplierCost q ^ I.card * (3^I.card * 2) ≤ exp (level q 10) := by
  have h₁ : multiplierCost q ≤ exp (level q 3) := by
    unfold multiplierCost
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_right (level_pos ..).le]
    linarith [h.step (show (1:ℝ)+1 ≤ 3 by norm_num),h.size,
      h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]
  have h₂ := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₃ := hs.power h I 3
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold multiplierCost; positivity) h₁ I.card) (by positivity))
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 3+1 by norm_num),
    h.step (show (3:ℝ)+1+1 ≤ 10 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.diameter_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    diameterCost q ι ^ I.card ≤ exp (level q 12) := by
  have h₁ : diameterCost q ι ≤ exp (level q 11) := by
    have h₂ := hs.pow h univ (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    rw [card_univ] at h₂
    unfold diameterCost gapFactor
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
      h.level_mono (show (2:ℝ) ≤ 10 by norm_num),
      h.step (show (10:ℝ)+1 ≤ 11 by norm_num)]
  exact (pow_le_pow_left₀ (zero_le_one.trans (diameter_ge ..)) h₁ I.card).trans
    ((hs.power h I 11).out (h.level_mono (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.crop_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    (I.card:ℝ)*(Fintype.card ι * (exp (-5*q)*P.card)) ≤ exp (-4*q)*P.card := by
  rw [← mul_assoc (Fintype.card ι:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht := hs.sub I
  unfold Size at hs
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

end Erdos89.Scale
end
end


/- RichProjection -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Probe (P E : Finset ℂ) (G : Motion → Prop) (q : ℝ) (Y : Finset ℂ) :=
  (P.card:ℝ) ≤ growth q^6 * Y.card ∨
    ∃ g, G g ∧ mass P g ≤ factor q * pop (Y ×ˢ E) g

open scoped Pointwise

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Probe.initial {α : Type*} [AddCommGroup α] [DecidableEq α] {X : ℂ → α}
    (hp : Probe P E G q U) (hh : Uniform P E X (growth q)) (he : E.Nonempty)
    (ht : 1 ≤ growth q) (hn : 0 < P.card) (h : Accurate X z)
    (hg : ∀ g, G g → Covers P E X q (growth q) g) (hy : U ⊆ E)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*growth q^102 := by
  rcases hp with hm|⟨g,hg',hm⟩
  · have hx : (0:ℝ) < (E.image X).card := Nat.cast_pos.mpr (card_pos.mpr (he.image _))
    have h₁ : ((E.image X).card:ℝ) * U.card ≤
        (U.image X).card * (growth q^16 * P.card) := by
      rw [card_eq_sum_card_fiberwise (s:=U) (t:=U.image X) (f:=X) (fun _ h => mem_image_of_mem _ h),
        Nat.cast_sum,mul_sum,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hh.flat i (image_mono _ hy hi))
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)
    have h₂ : ((E.image X).card:ℝ) ≤ growth q^22 * (U.image X).card := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
      linarith only [mul_le_mul_of_nonneg_left hm hx.le,
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ growth q^6 by positivity)]
    have h₃ := hh.project h hy (fun _ => ()) (fun _ hx _ hy _ => hf _ hx _ hy)
    have h₄ : ((U.image fun _ => ()).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_univ (U.image fun _ => ()))
    have h₅ : 0 ≤ occupied E z := Nat.cast_nonneg _
    apply le_of_mul_le_mul_right _ hx
    have hg : 0 < growth q := exp_pos _
    linarith only [mul_le_mul_of_nonneg_left h₂ h₅,
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ growth q^22 by positivity),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ growth q^102*(E.image X).card by positivity)]
  exact (hg _ hg').initial hh he ht h hy hm hf

structure Calibrated (a : ι → Coordinate P) (I : Finset ι) (q C : ℝ)
    (S E : Finset ℂ) (G G' : Motion → Prop) (v : ℝ) (w : ι → ι → ℂ) : Prop where
  reg : Regime P q C
  dim : Size q ι
  fam : Family P q a S G
  frame : Frame a S I G (actionBound q) (mesh q) w
  act : Action a S I G (actionBound q)
  sub : E ⊆ S
  ne : E.Nonempty
  uniform : Uniform P E (labelsOf a w) (growth q)
  nice : ∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g
  occurs : ∀ g, G' g → Occurs E g
  supply : Supply E G' (expense q P) v
  lim : Limit P q v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Calibrated.nearly (h : Calibrated a I q C S E G G' v w) (hf : f ∈ rows I)
    (h₁ : osc a S f ≤ exp (level q 19))
    (ht : U ⊆ E) (hu : Probe P E G' q U) (h₂ : osc a U f ≤ 1) :
    Nearly a E (exp (-4*q)*P.card) (exp (level q 12)) f := by
  have hr := h.reg.toLarge
  have he := h.frame.accurate hr h.dim hf
    (h₁.trans (exp_le_exp.mpr (hr.level_mono (by norm_num))))
  have hh := hu.initial h.uniform h.ne (by linarith [hr.two_factor,hr.growth_ge])
    hr.pos he (fun _ hg => (h.nice _ hg).2.1) ht
    (fun _ hx _ hy => (le_osc a f hx hy).trans (h₂.trans (by norm_num)))
  let A := ((all E).image ofPair).filter G'
  have ha : ∀ g, G' g → g ∈ A := by
    intro g hg
    obtain ⟨z,hz,he⟩ := h.occurs _ hg
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z,hz,he⟩,hg⟩
  obtain ⟨B,F,hF,hb⟩ := h.frame.tracked h.act hr h.dim h.fam h.ne h.sub h.uniform
    (A:=A) (fun _ hg => h.nice _ (mem_filter.mp hg).2) hf h₁ (hh.trans hr.growth_cost)
  have hfam := h.fam.mono h.sub (fun g hg => (h.nice g hg).1)
  obtain ⟨V,hv,hl,hh⟩ := hfam.propagate h.reg h.supply h.lim hF ha (by positivity)
    (h.dim.tracking_cost hr I)
  exact ⟨V,hv,hl.trans (h.dim.crop_cost hr I),(hh f hf hb).trans (h.dim.diameter_cost hr I)⟩

end Erdos89.Scale
end
end
