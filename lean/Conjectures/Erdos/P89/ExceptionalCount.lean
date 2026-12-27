import Mathlib
import Conjectures.Erdos.P89.TwoDirections

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- ExceptionalCount -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def testLevel (u : ℂ) (b : ℝ) := max b ((bin u:ℝ)/2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem test_upper (hu : Limited F u H) (hb : b ≤ H) : testLevel u b ≤ H :=
  max_le hb (by linarith [bin_le u, log_den_le hu, limited_lower hu])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem test_fail (hb : 10 ≤ b) (hs : ¬Limited F u b) :
    ¬Limited F u (testLevel u b) := by
  intro he
  by_cases h : (bin u:ℝ)/2 ≤ b
  · rw [testLevel,max_eq_left h] at he
    exact hs he
  rw [testLevel,max_eq_right (le_of_not_ge h)] at he
  linarith [bin_le u,log_den_le he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem test_saving (u : ℂ) (b : ℝ) :
    b/8 + (bin u:ℝ)/16 ≤ testLevel u b/4 := by
  unfold testLevel
  linarith [le_max_left b ((bin u:ℝ)/2), le_max_right b ((bin u:ℝ)/2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_fee (hz : 0 ≤ X) (hp : 0 ≤ N)
    (hx : X ≤ exp (d-b/8-(bin u:ℝ)/16)*N)
    (hc : X * (rest m u:ℝ)^2 ≤ exp d * N) :
    X ≤ exp (d-b/32) * N * fee m u := by
  have hn : (0:ℝ) < rest m u := by exact_mod_cast rest_pos .. 
  have he : weight (rest m u)^4 = (((rest m u:ℝ)^2)^3)⁻¹ := by
    rw [weight,← Real.rpow_mul_natCast hn.le,← pow_mul]
    norm_num
  apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide)
    (mul_nonneg (mul_nonneg (exp_pos _).le hp) (fee_nonneg ..))
  rw [fee,mul_pow,mul_pow,mul_pow,he,← mul_assoc]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = X * (X * (rest m u:ℝ)^2)^3 := by ring
    _ ≤ (exp (d-b/8-(bin u:ℝ)/16)*N) * (exp d*N)^3 := by gcongr
    _ = _ := by
      rw [mul_pow,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul]
      rw [mul_mul_mul_comm, mul_right_comm (exp _) (N^4), ← exp_add, ← exp_add]
      congr 1 <;> ring_nf
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

structure Setup (P U : Finset ℂ) (F : StableField) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H K a Z b : ℝ) where
  chart : Chart P ι
  pivot : Project.Model F chart.β chart.M a Z
  o : ι
  long : o ∉ short chart.M Z
  k : ℕ
  small : Additive.Small P k
  doubling : (k:ℝ) ≤ K
  rank : (Fintype.card ι:ℝ) ≤ K
  offsets : (chart.A.card:ℝ) ≤ exp K
  size : (chart.U.card:ℝ) ≤ exp K * P.card
  G : StableField
  J : ℝ
  Y : ℝ
  roster : Roster G U H J K Y
  height : ∀ u ∈ U, Limited F u H
  level : 10 ≤ b
  cut : b ≤ H
  wide : H ≤ Z
  enough : 21 ≤ a
  enough' : H+9 ≤ a
  solving : H + (shiftCost F H+(shiftCost F H+5))+1 ≤ a
  factor : F.degree*pivotPrice (Fintype.card ι) a Z ≤ Y
  price : projPrice F (Fintype.card ι) a Z ≤ Y

namespace Setup
variable (q : Setup P U F ι H K a Z b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def line := Ray F q.chart.β q.chart.M a Z q.o

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def label (x : ℂ) := (q.chart.label x,q.pivot.tag (q.chart.coeff x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def accepts (d : ℂ × (ι → F.K)) :=
  q.line ∧ ∃ h : Express F q.chart.β q.chart.M (shiftCost F H) d.1,
    h.shift.center q.pivot + d.2 = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def paired (x y : ℂ) := q.accepts (q.label x - q.label y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fails (z v : ℂ) :=
  ∃ x ∈ rect q.chart.M 4, v = z + form q.chart.β x ∧ ¬q.accepts (z,q.pivot.tag x)

structure Exceptional (z t u v : ℂ) : Prop where
  rot : u ∈ U
  high : ¬Limited F u b
  source : v ∈ P-P
  target : u*v ∈ P-P
  excluded : q.fails z v
  partner : Rep q.chart.β q.chart.M t (u*v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Exceptional.rep {q : Setup P U F ι H K a Z b} (h : q.Exceptional z t u v) :
    Rep q.chart.β q.chart.M z v := by
  obtain ⟨x,hx,he,_⟩ := h.excluded
  exact ⟨x,rect_four.mp hx,he⟩

include q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem K_one : 1 ≤ K := by
  exact le_trans (by exact_mod_cast q.small.pos : (1:ℝ) ≤ q.k) q.doubling

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem H_nonneg : 0 ≤ H := q.roster.Hpos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Z_nonneg : 0 ≤ Z := q.H_nonneg.trans q.wide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem a_nonneg : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 21).trans q.enough
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem b_nonneg : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 10).trans q.level

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shift_bound : shiftCost F H+5 ≤ a := by
  have := q.H_nonneg
  have hs : 0 ≤ shiftCost F H := by unfold shiftCost initialCost; positivity
  linarith [q.solving]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem wide_all {i : ι} (hi : i ∉ short q.chart.M Z) : exp H ≤ q.chart.M i :=
  (exp_le_exp.mpr q.wide).trans (le_of_not_gt (mt mem_short.mpr hi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem test_width (h : u ∈ U) : exp (testLevel u b/4) ≤ q.chart.M q.o := by
  refine (exp_le_exp.mpr ?_).trans (q.wide_all q.long)
  linarith [test_upper (q.height _ h) q.cut,q.H_nonneg]

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fixed (hu : u ∈ U) (hh : ¬Limited F u b)
    (hv : ∀ v ∈ V, q.Exceptional z t u v) :
    (V.card:ℝ) ≤ exp (53*K-b/8-(bin u:ℝ)/16)*P.card := by
  have he := diff_overlap q.small (chart_run q.chart q.o)
    (V := V) (v := 0) (fun v h => (hv v h).source)
    (fun v h => by rw [add_zero]; exact (hv v h).target)
    (q.height _ hu).mem (nz_of_unit (q.roster.unit _ hu))
    (q.level.trans (le_max_left ..)) (q.test_width hu) (test_fail q.level hh)
  refine he.trans ?_
  gcongr exp ?_ * _
  have hs := test_saving u b
  unfold testLevel at hs
  linarith [q.doubling]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem off_line (hr : ¬q.line) (hu : u ∈ U) (hv : ∀ v ∈ V, q.Exceptional z t u v) :
    (V.card:ℝ) * (rest q.pivot.badInteger u:ℝ)^2 ≤ exp (53*K)*P.card := by
  have hh := q.height u hu
  have hw : ∀ i ∉ short q.chart.M Z, den u ≤ q.chart.M i := by
    intro i hi
    exact_mod_cast (den_spec hh).2.trans (q.wide_all hi)
  have he := q.pivot.packing q.long (q.chart.proper.nonzero q.o) hr hh q.enough'
    (den_pos u) (den_clear hh) hw (fun n => q.pivot.den_le hh)
    (fun v h => ⟨(hv v h).rep,(hv v h).partner⟩ : ∀ v ∈ V,
      Rep q.chart.β q.chart.M z v ∧ Rep q.chart.β q.chart.M t (u*v))
  have hs := rect_bound q.chart.proper (by decide : 0 < 5)
  have he' : (V.card:ℝ) * (rest q.pivot.badInteger u:ℝ)^2 ≤ (rect q.chart.M 5).card :=
    by exact_mod_cast he
  refine he'.trans (hs.trans ((mul_le_mul_of_nonneg_left q.size (exp_pos _).le).trans ?_))
  rw [← mul_assoc,← exp_add]
  gcongr
  norm_num; linarith [q.rank,q.K_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_directions (hr : ¬q.line)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  have hm := q.pivot.bad_pos
  have hy := (log_le_iff_le_exp (by exact_mod_cast hm)).mpr
    ((q.pivot.bad_bound q.a_nonneg q.Z_nonneg).trans (exp_le_exp.mpr q.factor))
  refine (q.roster.pay hm hy (by positivity : 0 ≤ exp (53*K-b/32)*P.card)
    (fun x h => (ha x h).rot) ?_).trans ?_
  · intro u hu V hn hv
    obtain ⟨v,hv'⟩ := hn
    exact mix_fee (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (q.fixed hu (ha _ (hv _ hv')).high (fun v h => ha _ (hv _ h)))
      (q.off_line hr hu (fun v h => ha _ (hv _ h)))
  rw [mul_right_comm,← exp_add]
  gcongr
  linarith [q.K_one]

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rejected_class
    (s₀ : Shift F q.chart.β q.chart.M (shiftCost F H) z)
    (t₀ : Shift F q.chart.β q.chart.M (shiftCost F H) t)
    (hn : v₀ ≠ 0)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2 ∧ s₀.Has q.pivot v₀ x.2) :
    (A₀.card:ℝ) ≤ exp (160*K-b/32)*q.pivot.pieces.card := by
  rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp; positivity
  obtain ⟨m,hm,hM,hc⟩ := s₀.common_integer t₀ q.pivot q.a_nonneg q.Z_nonneg
    (by linarith [q.solving,q.H_nonneg]) hn (ha x hx).2
  have hy := (log_le_iff_le_exp (by exact_mod_cast hm)).mpr
    (hM.trans (exp_le_exp.mpr q.price))
  refine (q.roster.pay hm hy (by positivity : 0 ≤ exp (150*K-b/32)*q.pivot.pieces.card)
    (fun x h => (ha x h).1.rot) ?_).trans ?_
  · intro u hu V hv hg
    obtain ⟨v,hv⟩ := hv
    obtain ⟨he,hf⟩ := ha (u,v) (hg v hv)
    have hl := q.height u hu
    have h₁ := hc u _ (s₀.partners t₀ q.pivot hl q.solving hf he.partner)
    have h₂ := rest_one (den_dvd_clear hl h₁)
    rw [fee,h₂, weight,Nat.cast_one,Real.one_rpow,mul_one,mul_right_comm,← exp_add]
    have hh := s₀.overlap q.pivot q.long q.chart.proper q.enough
      (by linarith [q.solving]) hl (nz_of_unit (q.roster.unit _ hu))
      (q.level.trans (le_max_left ..)) (q.test_width hu) (test_fail q.level he.high)
      (fun v h => ⟨(ha (u,v) (hg v h)).2,(ha (u,v) (hg v h)).1.partner⟩) t₀
    refine hh.trans ?_
    gcongr exp ?_ * _
    have hs := test_saving u b
    unfold testLevel at hs
    linarith [q.rank,q.K_one,q.level,Nat.cast_nonneg (α := ℝ) (bin u)]
  rw [mul_right_comm,← exp_add]
  gcongr
  linarith [q.K_one]

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rejected_twin (hl : q.line)
    (ht : Twin F q.chart.β q.chart.M H z t)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  obtain ⟨hz,ht⟩ := ht.solve
  let s₀ := hz.shift
  let t₀ := ht.shift
  choose! f hf hv he using fun x h => (ha x h).excluded
  have h1 : ∀ x ∈ A₀, q.pivot.tag (f x) ∈ q.pivot.tags :=
    fun x h => q.pivot.tags_mem (hf x h)
  refine (Spatial.count_by (f := fun x => q.pivot.tag (f x)) h1 le_rfl
    (by positivity : 0 ≤ exp (160*K-b/32)*q.pivot.pieces.card) ?_).trans ?_
  · intro A hA hh
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp; positivity
    have hn : s₀.point q.pivot (f x) ≠ 0 :=
      fun e => he x (hA hx) ⟨hl,hz,e⟩
    apply q.rejected_class s₀ t₀ hn
    intro y hy
    exact ⟨ha y (hA hy), f y, rect_four.mp (hf y (hA hy)),hv y (hA hy),
      congrArg (s₀.center q.pivot + ·) (hh y hy x hx)⟩
  rw [mul_left_comm]
  have h2 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card q.pivot.pieces_sub))
    (Nat.cast_nonneg (α := ℝ) q.pivot.tags.card)).trans (q.pivot.piece_bound q.enough q.chart.proper)
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left q.size
    (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  gcongr
  linarith [q.rank,q.K_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem single_rotation (ht : ¬Twin F q.chart.β q.chart.M H z t)
    (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp; positivity
  have hw : ∀ y ∈ A₀, Witness F q.chart.β q.chart.M H z t y.1 :=
    fun y hy => ⟨q.height _ (ha y hy).rot,y.2,(ha y hy).rep,(ha y hy).partner⟩
  have he : ∀ y ∈ A₀, y.1 = x.1 :=
    fun y hy => Classical.byContradiction fun h => ht ⟨y.1,x.1,h,hw y hy,hw x hx⟩
  have hi : Set.InjOn Prod.snd (A₀ : Set (ℂ × ℂ)) :=
    fun y hy v hv h => Prod.ext ((he y hy).trans (he v hv).symm) h
  rw [← card_image_of_injOn hi]
  refine (q.fixed (ha _ hx).rot (ha _ hx).high (z := z) (t := t) ?_).trans ?_
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    rw [← he y hy]
    exact ha y hy
  gcongr exp ?_ * _
  linarith [q.K_one,q.level,Nat.cast_nonneg (α := ℝ) (bin x.1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rejected (ha : ∀ x ∈ A₀, q.Exceptional z t x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (200*K-b/32)*P.card := by
  by_cases hl : q.line
  · by_cases ht : Twin F q.chart.β q.chart.M H z t
    · exact q.rejected_twin hl ht ha
    exact q.single_rotation ht ha
  exact q.many_directions hl ha

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def change (s : Segment) := q.chart.label s.2-q.chart.label s.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def diff (s : Segment) := q.chart.coeff s.2-q.chart.coeff s.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem offset_mem (h : s ∈ P ×ˢ P) : q.change s ∈ q.chart.A-q.chart.A :=
  mem_sub.mpr ⟨_,q.chart.mem _ (mem_product.mp h).2,_,q.chart.mem _ (mem_product.mp h).1,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem offset_bound : ((q.chart.A-q.chart.A).card:ℝ) ≤ exp (2*K) := by
  rw [two_mul, exp_add]
  have hh : ((q.chart.A-q.chart.A).card:ℝ) ≤ (q.chart.A.card:ℝ)*q.chart.A.card :=
    by exact_mod_cast card_sub_le
  exact hh.trans (mul_self_le_mul_self (Nat.cast_nonneg _) q.offsets)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diff_mem (h : s ∈ P ×ˢ P) : q.diff s ∈ rect q.chart.M 4 := by
  apply rect_four.mpr
  intro i
  rw [diff, Pi.sub_apply, Int.cast_sub]
  refine (abs_sub _ _).trans ?_
  linarith [q.chart.bound _ (mem_product.mp h).1 i, q.chart.bound _ (mem_product.mp h).2 i]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem change_eq (h : s ∈ P ×ˢ P) :
    vec s = q.change s + form q.chart.β (q.diff s) := by
  rw [change,diff,form_sub,vec]
  linear_combination q.chart.value _ (mem_product.mp h).2 - q.chart.value _ (mem_product.mp h).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem labels (s : Segment) :
    q.label s.2 - q.label s.1 = (q.change s, q.pivot.tag (q.diff s)) := by
  rw [diff, Pivot.tag_sub]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem paired_good (h : s ∈ P ×ˢ P) (hp : q.paired s.2 s.1) : q.pivot.Good (vec s) := by
  rw [paired,q.labels] at hp
  obtain ⟨hl,he,he'⟩ := hp
  rw [q.change_eq h]
  exact he.shift.good q.pivot q.shift_bound (rect_four.mp (q.diff_mem h)) he'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem not_paired (h : s ∈ P ×ˢ P) (hp : ¬q.paired s.2 s.1) :
    q.fails (q.change s) (vec s) := by
  rw [paired, q.labels] at hp
  exact ⟨_,q.diff_mem h,q.change_eq h,hp⟩

end Setup

end Project
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Setup
variable (q : Setup P U F ι H K a Z b) {A₀ : Finset (ℂ × ℂ)} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def counted (u v : ℂ) := ∃ z ∈ q.chart.A-q.chart.A, ∃ t ∈ q.chart.A-q.chart.A, q.Exceptional z t u v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exceptional_count (h : ∀ x ∈ A₀, q.counted x.1 x.2) :
    (A₀.card:ℝ) ≤ exp (204*K-b/32)*P.card := by
  choose! f hf g hg he using show ∀ x ∈ A₀,
    ∃ z ∈ q.chart.A-q.chart.A, ∃ t ∈ q.chart.A-q.chart.A, q.Exceptional z t x.1 x.2 from h
  refine (Spatial.count_by hf q.offset_bound
    (by positivity : 0 ≤ exp (2*K)*(exp (200*K-b/32)*P.card)) ?_).trans ?_
  · intro B hB hh
    refine Spatial.count_by (f := g) (fun x hx => hg x (hB hx)) q.offset_bound (by positivity) ?_
    intro A hA hi
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp; positivity
    apply q.rejected (z := f x) (t := g x)
    intro y hy
    rw [hh _ (hA hx) _ (hA hy),hi _ hx _ hy]
    exact he y (hB (hA hy))
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  exact le_of_eq (by ring_nf)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem register {s' : Segment} (hs : s ∈ P ×ˢ P) (ht : s' ∈ P ×ˢ P)
    (hu : u ∈ U) (hh : ¬Limited F u b) (he : u*vec s = vec s')
    (hp : ¬q.paired s.2 s.1) : q.counted u (vec s) := by
  refine ⟨_,q.offset_mem hs,_,q.offset_mem ht,hu,hh,?_,?_,q.not_paired hs hp,?_⟩
  · exact mem_sub.mpr ⟨_,(mem_product.mp hs).2,_,(mem_product.mp hs).1,rfl⟩
  · rw [he]
    exact mem_sub.mpr ⟨_,(mem_product.mp ht).2,_,(mem_product.mp ht).1,rfl⟩
  rw [he]
  exact ⟨_,rect_four.mp (q.diff_mem ht),q.change_eq ht⟩

end Setup

end Project
end Erdos89.Rotation

end
end


/- GraphCoverage -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

variable {S₁ S₂ : Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def hits (D E : Finset Segment) : ℝ := (D ∩ E).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Upper (P : Finset ℂ) (D : Finset Segment) (ω C ε : ℝ) :=
  ∀ A ⊆ P, ∀ B ⊆ P,
    hits D (A ×ˢ B) ≤ ω * (C*A.card*B.card + ε*P.card*(A.card+B.card))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Lower (P : Finset ℂ) (D : Finset Segment) (ω c ε : ℝ) :=
  ∀ A ⊆ P, ∀ B ⊆ P,
    ω * (c*A.card*B.card) ≤ hits D (A ×ˢ B) + ω*(ε*P.card*(A.card+B.card))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_nonneg (D E : Finset Segment) : 0 ≤ hits D E := Nat.cast_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_le (D E : Finset Segment) : hits D E ≤ E.card :=
  Nat.cast_le.mpr (card_le_card (inter_subset_right ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_mono (D : Finset Segment) (h : S₁ ⊆ S₂) : hits D S₁ ≤ hits D S₂ :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_full (h : D ⊆ E) : hits D E = D.card := by rw [hits,inter_eq_left.mpr h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def block (A : Finset ℂ) (f : ℂ → α) (i : α) := A.filter fun x => f x = i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def target (B : Finset ℂ) (R₀ : α → ℂ → Prop) (i : α) := B.filter (R₀ i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def graph (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :=
  (A ×ˢ B).filter fun s => R₀ (f s.1) s.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_mem : s ∈ graph A B f R₀ ↔ (s.1 ∈ A ∧ s.2 ∈ B) ∧ R₀ (f s.1) s.2 :=
  mem_filter.trans (and_congr_left' mem_product)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem block_sub (A : Finset ℂ) (f : ℂ → α) (i : α) : block A f i ⊆ A := filter_subset .. 
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem target_sub (B : Finset ℂ) (R₀ : α → ℂ → Prop) (i : α) : target B R₀ i ⊆ B := filter_subset .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_filter (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) (i : α) :
    (graph A B f R₀).filter (fun s => f s.1 = i) = block A f i ×ˢ target B R₀ i := by
  ext s
  simp only [mem_filter, graph_mem,mem_product,block,target]
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_blocks (h : ∀ x ∈ A, f x ∈ I₀) :
    ∑ i ∈ I₀, ((block A f i).card:ℝ) = A.card := by
  unfold block
  exact_mod_cast (card_eq_sum_card_fiberwise (f := f) (t := I₀)
    (show Set.MapsTo f ↑A ↑I₀ from fun _ hx => h _ hx)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_size (h : ∀ x ∈ A, f x ∈ I₀) (B : Finset ℂ) (R₀ : α → ℂ → Prop) :
    ((graph A B f R₀).card:ℝ) =
      ∑ i ∈ I₀, ((block A f i).card:ℝ)*(target B R₀ i).card := by
  have he : Set.MapsTo (fun s : Segment => f s.1) ↑(graph A B f R₀) ↑I₀ :=
    fun _ hs => h _ (graph_mem.mp hs).1.1
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [graph_filter,card_product,Nat.cast_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_hits (h : ∀ x ∈ A, f x ∈ I₀) (D : Finset Segment) (B : Finset ℂ)
    (R₀ : α → ℂ → Prop) :
    hits D (graph A B f R₀) =
      ∑ i ∈ I₀, hits D (block A f i ×ˢ target B R₀ i) := by
  have he : Set.MapsTo (fun s : Segment => f s.1) ↑(D ∩ graph A B f R₀) ↑I₀ :=
    fun _ hs => h _ (graph_mem.mp (mem_inter.mp hs).2).1.1
  rw [hits,card_eq_sum_card_fiberwise he,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hits,← graph_filter]
  congr 2
  ext s; simp; tauto

end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rows (B : Finset ℂ) (I₀ : Finset α) (R₀ : α → ℂ → Prop) :=
  ∑ i ∈ I₀, ((target B R₀ i).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rows_le (h : ∀ y ∈ B, ((I₀.filter (fun i => R₀ i y)).card:ℝ) ≤ X) :
    rows B I₀ R₀ ≤ X*B.card := by
  have he : rows B I₀ R₀ = ∑ y ∈ B, ((I₀.filter (fun i => R₀ i y)).card:ℝ) := by
    simp only [rows,target,← sum_boole]
    rw [sum_comm]
  rw [he]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rows_trivial (B : Finset ℂ) (I₀ : Finset α) (R₀ : α → ℂ → Prop) :
    rows B I₀ R₀ ≤ I₀.card*(B.card:ℝ) :=
  rows_le fun _ _ => Nat.cast_le.mpr (card_filter_le ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Upper.graph_le (hu : Upper P D ω C ε)
    (ha : A ⊆ P) (hb : B ⊆ P) (h : ∀ x ∈ A, f x ∈ I₀) (R₀ : α → ℂ → Prop) :
    hits D (graph A B f R₀) ≤ ω * (C*(graph A B f R₀).card +
      ε*P.card*(A.card+rows B I₀ R₀)) := by
  rw [graph_hits h]
  refine (sum_le_sum (fun i _ => hu _ ((block_sub A f i).trans ha)
    _ ((target_sub B R₀ i).trans hb))).trans ?_
  simp only [← mul_sum, sum_add_distrib,mul_assoc C]
  rw [sum_blocks h, graph_size h]
  exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Lower.graph_le (hu : Lower P D ω C ε)
    (ha : A ⊆ P) (hb : B ⊆ P) (h : ∀ x ∈ A, f x ∈ I₀) (R₀ : α → ℂ → Prop) :
    ω * (C*(graph A B f R₀).card) ≤ hits D (graph A B f R₀) +
      ω*(ε*P.card*(A.card+rows B I₀ R₀)) := by
  have he := sum_le_sum (s := I₀) (fun i _ => hu _ ((block_sub A f i).trans ha)
    _ ((target_sub B R₀ i).trans hb))
  simp only [← mul_sum, sum_add_distrib,mul_assoc C] at he
  rw [sum_blocks h] at he
  rw [graph_size h, graph_hits h]
  exact he

end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

variable {i₀ : α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def light (P : Finset ℂ) (f : ℂ → α) (δ : ℝ) :=
  P.filter fun x => ((block P f (f x)).card:ℝ) ≤ δ*P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem light_sub (P : Finset ℂ) (f : ℂ → α) (δ : ℝ) : light P f δ ⊆ P := filter_subset ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem light_size (hδ : 0 ≤ δ) (P : Finset ℂ) (f : ℂ → α) (i : α) :
    ((block (light P f δ) f i).card:ℝ) ≤ δ*P.card := by
  rcases (block (light P f δ) f i).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (light_sub ..)))).trans
    (mem_filter.mp hx').2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem light_area (hδ : 0 ≤ δ) (P : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph (light P f δ) P f R₀).card:ℝ) ≤ δ*P.card*rows P (P.image f) R₀ := by
  rw [graph_size (I₀ := P.image f) (fun x h => mem_image_of_mem _ (light_sub _ _ _ h)),rows,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (light_size hδ ..) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem heavy_block (hi : i₀ ∈ (P \ light P f δ).image f) :
    δ*P.card ≤ ((block (P \ light P f δ) f i₀).card:ℝ) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hh : ¬ ((block P f (f x)).card:ℝ) ≤ δ*P.card := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
  refine (le_of_not_ge hh).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,?_⟩,he⟩
  intro h
  exact hh (by simpa [he] using (mem_filter.mp h).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem heavy_rows (hδ : 0 ≤ δ) (P : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    δ * (((P \ light P f δ).card:ℝ) + rows P ((P \ light P f δ).image f) R₀) ≤
      (δ+1)*P.card := by
  let A := P \ light P f δ
  have he : (((A.image f).card:ℝ)) * (δ*P.card) ≤ A.card := by
    have hf := sum_blocks (A := A) (f := f) (I₀ := A.image f)
      (fun x hx => mem_image_of_mem _ hx)
    have hg := sum_le_sum (s := A.image f) (fun i hi => heavy_block hi)
    rwa [sum_const, nsmul_eq_mul,hf] at hg
  have ha : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hr := mul_le_mul_of_nonneg_left (rows_trivial P (A.image f) R₀) hδ
  change δ * ((A.card:ℝ)+_) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left ha hδ]

end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def complement (R₀ : α → ℂ → Prop) (i : α) (y : ℂ) := ¬R₀ i y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_sub (ha : A ⊆ P) (hb : B ⊆ Q) :
    graph A B f R₀ ⊆ graph P Q f R₀ := by
  intro s hs
  obtain ⟨⟨hx,hy⟩,he⟩ := graph_mem.mp hs
  exact graph_mem.mpr ⟨⟨ha hx,hb hy⟩,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_neg (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    graph A B f (complement R₀) = (A ×ˢ B) \ graph A B f R₀ := by
  ext s
  simp only [Finset.mem_sdiff,mem_product,graph_mem,complement]; tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_add (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph A B f R₀).card:ℝ) + (graph A B f (complement R₀)).card = A.card*(B.card:ℝ) := by
  have hh : graph A B f R₀ ⊆ A ×ˢ B := filter_subset ..
  rw [graph_neg, ← Nat.cast_add, Nat.add_comm,card_sdiff_add_card_eq_card hh,card_product,Nat.cast_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_split (D : Finset Segment) (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    hits D (A ×ˢ B) = hits D (graph A B f R₀) + hits D (graph A B f (complement R₀)) := by
  have hh : D ∩ graph A B f R₀ ⊆ D ∩ (A ×ˢ B) :=
    inter_subset_inter (Subset.refl _) (filter_subset ..)
  have he : D ∩ graph A B f (complement R₀) = (D ∩ (A ×ˢ B)) \ (D ∩ graph A B f R₀) := by
    ext s; rw [graph_neg]; simp only [Finset.mem_sdiff,mem_inter]; tauto
  unfold hits
  rw [he, ← Nat.cast_add, Nat.add_comm,card_sdiff_add_card_eq_card hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_split (ha : A ⊆ P) (B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph P B f R₀).card:ℝ) = (graph A B f R₀).card + ((graph (P \ A) B f R₀).card:ℝ) := by
  have he : graph (P \ A) B f R₀ = graph P B f R₀ \ graph A B f R₀ := by
    ext s; simp only [graph_mem,Finset.mem_sdiff]; tauto
  rw [he,← Nat.cast_add,Nat.add_comm, card_sdiff_add_card_eq_card
    (graph_sub ha (Subset.refl _))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_card_le (A B : Finset ℂ) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ((graph A B f R₀).card:ℝ) ≤ A.card*(B.card:ℝ) := by
  rw [← Nat.cast_mul,← card_product]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))

end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Upper.subgraph (hu : Upper P D ω C ε) (hω : 0 ≤ ω) (hε : 0 ≤ ε)
    (ha : A ⊆ P) (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    hits D (graph A P f R₀) ≤ ω * (C*(graph A P f R₀).card + ε*(1+X)*(P.card:ℝ)^2) := by
  refine (hu.graph_le ha (Subset.refl P) (fun x hx => mem_image_of_mem f (ha hx)) R₀).trans ?_
  have he := add_le_add (Nat.cast_le.mpr (card_le_card ha) : (A.card:ℝ) ≤ P.card) hr
  apply mul_le_mul_of_nonneg_left _ hω
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Upper.light (hu : Upper P D ω C (δ*δ)) (hω : 0 ≤ ω)
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hx : 0 ≤ X)
    (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    hits D (graph (light P f δ) P f R₀) ≤ ω*(δ*(C*X+(1+X))*(P.card:ℝ)^2) := by
  have he := (light_area hδ P f R₀).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  refine (hu.subgraph hω (by positivity) (light_sub ..) hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ hω
  refine (add_le_add (mul_le_mul_of_nonneg_left he hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hδ hd) (by positivity : 0 ≤ 1+X))
        (sq_nonneg (P.card:ℝ)))).trans ?_
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem light_loss (hu : Upper P D ω C (δ*δ)) (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    ω*(c₀*(graph (light P f δ) P f (complement R₀)).card) ≤
      hits D (graph P P f (complement R₀)) + ω*(δ*(C*X+(1+X)+2)*(P.card:ℝ)^2) := by
  have ha := light_sub P f δ
  have hp := hl _ ha P (Subset.refl _)
  rw [hits_split _ _ _ f R₀] at hp
  have h1 := hu.light hω hc hδ hd hx hr
  have h2 := hits_mono D (graph_sub (f := f) (R₀ := complement R₀) ha (Subset.refl P))
  have h3 : ω * (δ*δ*P.card*((light P f δ).card+(P.card:ℝ))) ≤
      ω*(δ*P.card*((P.card:ℝ)+P.card)) := by
    have hδ' := mul_le_of_le_one_right hδ hd
    have ha' : ((light P f δ).card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card ha)
    gcongr
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (graph_card_le (light P f δ) P f (complement R₀)) hc₀) hω
  linarith only [hp,h1,h2,h3,h4]

end Passing
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

namespace Passing
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Lower.heavy (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hd : δ ≤ 1) (f : ℂ → α) (R₀ : α → ℂ → Prop) :
    ω*(c₀*(graph (P \ light P f δ) P f R₀).card) ≤
      hits D (graph P P f R₀) + ω*(δ*2*(P.card:ℝ)^2) := by
  let A := P \ light P f δ
  have ha : A ⊆ P := sdiff_subset
  have he := hl.graph_le ha (Subset.refl _) (I₀ := A.image f)
    (fun x hx => mem_image_of_mem _ hx) R₀
  refine he.trans (add_le_add (hits_mono _ (graph_sub ha (Subset.refl _))) ?_)
  apply mul_le_mul_of_nonneg_left _ hω
  have hh : (δ+1)*(P.card:ℝ) ≤ 2*P.card := by gcongr; linarith
  have h := mul_le_mul_of_nonneg_left ((heavy_rows hδ P f R₀).trans hh)
    (by positivity : 0 ≤ δ*P.card)
  unfold A
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem graph_coverage (hu : Upper P D ω C (δ*δ)) (hl : Lower P D ω c₀ (δ*δ))
    (hω : 0 ≤ ω) (hc : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hx : 0 ≤ X) (hr : rows P (P.image f) R₀ ≤ X*P.card) :
    ω*(c₀*(graph P P f (complement R₀)).card) ≤
      2*hits D (graph P P f (complement R₀)) + ω*(δ*(C*X+X+5)*(P.card:ℝ)^2) := by
  have h1 := light_loss hu hl hω hc hc₀ hδ hd hx hr
  have h2 := hl.heavy hω hδ hd f (complement R₀)
  rw [graph_split (light_sub P f δ)]
  linarith only [h1,h2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Upper.fine (hu : Upper P D ω C ε)
    (hω : 0 ≤ ω) (hε : 0 ≤ ε) (ha : A ⊆ P) (R₀ : α → ℂ → Prop)
    (hf : ((P.image f).card:ℝ) ≤ X) :
    hits D (graph A A f R₀) ≤ ω * (C*(graph A A f R₀).card +
      ε*(1+X)*P.card*A.card) := by
  refine (hu.graph_le ha ha (fun x hx => mem_image_of_mem f (ha hx)) R₀).trans ?_
  apply mul_le_mul_of_nonneg_left _ hω
  apply add_le_add le_rfl
  have he := (rows_trivial A (P.image f) R₀).trans
    (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Passing
end Erdos89.Rotation

end
end
