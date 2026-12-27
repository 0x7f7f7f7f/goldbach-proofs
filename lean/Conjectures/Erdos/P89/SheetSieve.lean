import Mathlib
import Conjectures.Erdos.P89.BoxSieve

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SheetSieve -/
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

structure Room (P : Finset ℂ) (F : StableField) (H : ℝ) where
  min : 100 ≤ H
  dim : (F.degree:ℝ) ≤ H
  disc : delta F.K ≤ H
  den : ℂ → ℕ
  pos : ∀ x ∈ P, 0 < den x
  den_le : ∀ x ∈ P, (den x:ℝ) ≤ exp H
  ok : ∀ x ∈ P, IsIntegral ℤ ((den x:ℂ)*x)
  cap : ∀ x ∈ P, Capped F x (radius F H (L P.card))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Ample (P : Finset ℂ) (H : ℝ) := 10000000 * H^4 ≤ L P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def High (H Y : ℝ) := 100 * H^4 ≤ Y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Range (S₀ : Finset (Place F.K)) (Λ Y : ℝ) :=
  ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Range.mono (h : Range S₀ Λ Y) (hs : T₀ ⊆ S₀) : Range T₀ Λ Y :=
  fun _ hp => h _ (hs hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem High.large (h : High H Y) (hh : 100 ≤ H) : 1000000*H^2 ≤ Y := by
  unfold High at h
  nlinarith [mul_le_mul_of_nonneg_right (show 10000 ≤ H^2 by nlinarith) (sq_nonneg H)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem High.lower (h : High H Y) (hh : 100 ≤ H) : 1000 ≤ Y := by
  nlinarith [h.large hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem High.mono (h : High H Y) (hy : Y ≤ T) : High H T := le_trans h hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prime_norm_log (p : Place F.K) :
    log (primeSize p) ≤ (F.degree:ℝ)*log (prime p) := by
  have hp : 0 < (prime p:ℝ) := Nat.cast_pos.mpr (natPrime p).pos
  rw [← log_pow]
  exact log_le_log (primeSize_pos _) (by unfold primeSize StableField.degree; exact_mod_cast Levels.norm_le_prime_pow p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_length (hn : 0 < n) : exp (L n) = 2*n :=
  exp_log (by positivity)

namespace Room
variable (rm : Room P F H)

include rm
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem field (hx : x ∈ P) : x ∈ F.K := (rm.cap x hx).mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lower : 0 < H := by linarith [rm.min]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem span (h : Ample P H) : Span F (4*H) (L P.card) := by
  refine ⟨by linarith [rm.min],by linarith [rm.disc,rm.min],by linarith [rm.dim,rm.min],?_⟩
  unfold Ample at h
  linarith [show 0 ≤ H^4 from by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem populated (h : Ample P H) : 0 < P.card := by
  by_contra! hn
  have hl := (rm.span h).large
  have hz : P.card = 0 := by omega
  norm_num [L,hz] at hl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem threshold (hy : High H Y) : PrimeMass.threshold F (delta F.K) ≤ Y := by
  apply le_trans _ hy
  unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
  have hm := rm.min
  have hh : 0 ≤ H := rm.lower.le
  calc
    _ ≤ H * (H + 2 + H*(3*H+10)) := by
      refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) F.degree)).trans
        (mul_le_mul_of_nonneg_right rm.dim (by positivity : 0 ≤ H + 2 + H*(3*H+10)))
      · apply add_le_add (by linarith [rm.dim])
        exact (mul_le_mul_of_nonneg_left (by linarith [rm.disc] : 3*delta F.K+10 ≤ 3*H+10)
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right rm.dim (by positivity))
    _ ≤ _ := by
      have hl : H^3 ≤ H^4 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      have hk : H^2 ≤ H^3 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem interval (hy : High H Y) (hr : Range S₀ Λ Y) : Interval S₀ Λ Y :=
  ⟨hy.lower rm.min,rm.threshold hy,hr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high_unit (hy : High H Y) (hp : Y < log (primeSize p₀)) :
    exp (3*H) < (prime p₀:ℝ) := by
  apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (natPrime p₀).pos)).mp
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) F.degree)
  nlinarith [hy.large rm.min,rm.min,rm.dim,prime_norm_log p₀]
end Room

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def dil (n : ℕ) (x : ℂ) := (n:ℂ)*x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dil_inj (hn : 0 < n) : Function.Injective (dil n) :=
  fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Room.cleared (rm : Room P F H) (hx : x ∈ P) (hd : rm.den x ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) : Whole F (dil n x) (radius F (4*H) (L P.card)) := by
  refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
  · obtain ⟨k,rfl⟩ := hd
    rw [dil,Nat.cast_mul,mul_comm (rm.den x:ℂ),mul_assoc]
    exact (isIntegral_natCast k).mul (rm.ok _ hx)
  · apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    simp only [radius]
    rw [← exp_add,exp_le_exp]; linarith

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_nat (p : Place F.K) (hm : 0 < m) :
    Descent.step F (m:ℂ) p = ↑(ord p (principal (m:𝓞 F.K))) := by
  simpa only [map_natCast] using step_eval (F := F) (Nat.cast_ne_zero.mpr hm.ne' :
    (m : 𝓞 F.K) ≠ 0) p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nat_unit (hm : 0 < m) (hu : m < prime p₀) : Descent.step F (m:ℂ) p₀ = 0 := by
  rw [step_nat _ hm]
  have h : ¬1 ≤ ord p₀ (principal (m:𝓞 F.K)) :=
    mt (natural_order p₀ hm.ne').mp (fun h => (not_le.mpr hu) (Nat.le_of_dvd hm h))
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_step (hx : x ∈ F.K) (hn : x ≠ 0) (hm : 0 < m) (hu : m < prime p₀) :
    Descent.step F (dil m x) p₀ = Descent.step F x p₀ := by
  rw [dil,step_mul (show (m:ℂ) ∈ F.K by simp) hx (Nat.cast_ne_zero.mpr hm.ne') hn,
    nat_unit hm hu,zero_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Hit (F : StableField) (s : Segment) (p : Place F.K) : Prop :=
  vec s = 0 ∨ 1 ≤ Descent.step F (vec s) p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mark (F : StableField) (s : Segment) (p : Place F.K) : ℝ :=
  if Hit F s p then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def value (F : StableField) (a : ℝ) (S : Finset (Place F.K)) (s : Segment) :=
  survive a S (mark F s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ S, ¬Hit F s p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def kept (F : StableField) (S : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (Pass F S)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pass (F : StableField) (S : Finset (Place F.K)) (P : Finset ℂ) :=
  kept F S (P ×ˢ P)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem value_pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :
    value F 1 S s = if Pass F S s then 1 else 0 := by
  have e (p : Place F.K) : (1 - 1 * mark F s p) = if ¬Hit F s p then 1 else 0 := by
    unfold mark; split <;> simp_all
  unfold value survive Bonferroni.avoid Bonferroni.scale
  simp_rw [e]
  rw [prod_boole]; exact if_congr Iff.rfl rfl rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem label_mark (hx : x ∈ integral F) (hy : y ∈ integral F) (p : Place F.K) :
    reprZ F x - reprZ F y ∈ p.asIdeal ↔ Hit F (x,y) p := by
  have e : (packet {p} 1).val = p.asIdeal := by simp [packet_val]
  rw [← e,← Ideal.Quotient.eq,eq_comm]
  change Signal.label F 1 {p} y = Signal.label F 1 {p} x ↔ y-x = 0 ∨ 1 ≤ Descent.step F (y-x) p
  by_cases he : y = x
  · simp [he]
  rw [single_one hy hx he,mem_supp ((integral F).sub_mem hy hx) (sub_ne_zero.mpr he),
    or_iff_right (sub_ne_zero.mpr he)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sample_scale (hx : x ∈ F.K) (hy : y ∈ F.K)
    (hx' : dil m x ∈ integral F) (hy' : dil m y ∈ integral F)
    (hm : 0 < m) (hu : m < prime p₀) :
    sample F (dil m) (dil m) (x,y) p₀ = mark F (x,y) p₀ := by
  have e : Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀ := by
    unfold Hit vec
    simp only [dil,← mul_sub]
    by_cases he : y-x = 0
    · simp [he]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [or_iff_right (mul_ne_zero h he),or_iff_right he]
    rw [show (m:ℂ)*(y-x) = dil m (y-x) from rfl,scale_step (F.K.sub_mem hy hx) he hm hu]
  unfold sample mark
  simp only [label_mark hx' hy',e]

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Estimate.collect {ι α : Type} [DecidableEq ι] {I : Finset ι} {U : Finset α}
    {g : α → ι} {f e : α → ℝ} (hg : ∀ x ∈ U, g x ∈ I)
    (h : ∀ i ∈ I, Estimate (∑ x ∈ U with g x = i, f x) (∑ x ∈ U with g x = i, e x) μ ε) :
    Estimate (∑ x ∈ U, f x) (∑ x ∈ U, e x) μ (I.card*ε) := by
  unfold Estimate at *
  rw [← sum_fiberwise_of_maps_to hg f,← sum_fiberwise_of_maps_to hg e,sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def names (H : ℝ) := Icc 1 ⌊exp H⌋₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem names_le (H : ℝ) : ((names H).card:ℝ) ≤ exp H := by
  simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem names_prop (h : m ∈ names H) : 0 < m ∧ (m:ℝ) ≤ exp H :=
  ⟨(mem_Icc.mp h).1, (Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩

namespace Room
variable (rm : Room P F H)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sheet (U : Finset ℂ) (m : ℕ) := U.filter (rm.den · = m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tag (s : Segment) := (rm.den s.1,rm.den s.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def common (s : Segment) := rm.den s.1 * rm.den s.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def clearedVec (s : Segment) := dil (rm.common s) (vec s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def integer (s : Segment) := reprZ F (rm.clearedVec s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def test (I₀ : NZ F.K) (s : Segment) : ℝ := if rm.integer s ∈ I₀.val then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_nonneg (I₀ : NZ F.K) (s : Segment) : 0 ≤ rm.test I₀ s := by
  unfold test; split <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem name (hx : x ∈ P) : rm.den x ∈ names H :=
  mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_name (hx : s ∈ P ×ˢ P) : rm.tag s ∈ names H ×ˢ names H :=
  mem_product.mpr ⟨rm.name (mem_product.mp hx).1,rm.name (mem_product.mp hx).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem range_sheet (U : Finset ℂ) (m : ℕ) : rm.sheet U m ⊆ U := filter_subset _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tag_split (U V : Finset ℂ) (i : ℕ × ℕ) :
    ((U ×ˢ V).filter fun s => rm.tag s = i) = rm.sheet U i.1 ×ˢ rm.sheet V i.2 := by
  ext s
  simp only [sheet,tag,mem_filter,mem_product,Prod.ext_iff]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sheet_whole (hu : U ⊆ P) (hx : x ∈ rm.sheet U m) (hd : m ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) :
    Whole F (dil n x) (radius F (4*H) (L P.card)) :=
  rm.cleared (hu (mem_filter.mp hx).1) (by rwa [(mem_filter.mp hx).2]) hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem common_pos (hs : s ∈ P ×ˢ P) : 0 < rm.common s :=
  Nat.mul_pos (rm.pos _ (mem_product.mp hs).1) (rm.pos _ (mem_product.mp hs).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem common_le (hs : s ∈ P ×ˢ P) : (rm.common s:ℝ) ≤ exp (2*H) := by
  rw [common,Nat.cast_mul,two_mul,exp_add]
  exact mul_le_mul (rm.den_le _ (mem_product.mp hs).1) (rm.den_le _ (mem_product.mp hs).2)
    (Nat.cast_nonneg _) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sample_clear (hy : High H Y) (hr : Range S₀ Λ Y) (hx : x ∈ P) (hy' : y ∈ P)
    (h₁ : rm.den x ∣ n) (h₂ : rm.den y ∣ n) (hn : 0 < n) (hl : (n:ℝ) ≤ exp (3*H))
    (a : ℝ) :
    survive a S₀ (sample F (dil n) (dil n) (x,y)) = value F a S₀ (x,y) := by
  apply prod_congr rfl
  intro p hp
  have hs : n < prime p := by exact_mod_cast hl.trans_lt (rm.high_unit hy (hr p hp).1)
  rw [Bonferroni.scale,Bonferroni.scale,sample_scale (rm.field hx) (rm.field hy')
    (whole_in (rm.cleared hx h₁ hl)) (whole_in (rm.cleared hy' h₂ hl)) hn hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_eq (hs : s ∈ P ×ˢ P) (hn : rm.common s = n) (I₀ : NZ F.K) :
    rm.test I₀ s = collision I₀ (dil n) (dil n) s := by
  subst n
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have ht : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.lower]))
  have xh := whole_in (rm.cleared hx (dvd_mul_right _ _) ht)
  have yh := whole_in (rm.cleared hy (dvd_mul_left _ _) ht)
  change dil (rm.common s) s.1 ∈ integral F at xh
  change dil (rm.common s) s.2 ∈ integral F at yh
  have e : rm.integer s = -(reprZ F (dil (rm.common s) s.1) -
      reprZ F (dil (rm.common s) s.2)) := by
    apply F.evalC_injective
    rw [integer,clearedVec,vec,dil,mul_sub]
    rw [map_neg,map_sub,eval_rep xh,eval_rep yh,neg_sub]
    exact eval_rep ((integral F).sub_mem yh xh)
  unfold test collision
  rw [e,Submodule.neg_mem_iff]
end Room

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Room
variable (rm : Room P F H)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    let D := (U ×ˢ V).filter fun s => rm.tag s = i
    Estimate (∑ s ∈ D, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ D, rm.test I₀ s) (model a S₀)
      (exp (-Y/2)*((sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2) *
        (√(U.card:ℝ) * √(V.card:ℝ))))) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hv hx ha₂ hl)
  have hs := hb.sieve (rm.interval hy hr) hf hi ha ha'
  let D := rm.sheet U i.1 ×ˢ rm.sheet V i.2
  have he (s : Segment) (hs : s ∈ D) :
      rm.test I₀ s = collision I₀ (dil n) (dil n) s ∧
      value F a S₀ s = survive a S₀ (sample F (dil n) (dil n) s) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hs
    obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
    obtain ⟨ht,ht'⟩ := mem_filter.mp h₂
    exact ⟨rm.test_eq (mem_product.mpr ⟨hu hx,hv ht⟩) (by rw [common,hx',ht']) _,
      (rm.sample_clear hy hr (hu hx) (hv ht) (by rwa [hx']) (by rwa [ht']) hp hl a).symm⟩
  have he₁ : (∑ s ∈ D, rm.test I₀ s * value F a S₀ s) =
      measure D (sample F (dil n) (dil n)) S₀ a (collision I₀ (dil n) (dil n)) :=
    sum_congr rfl fun s hs => congrArg₂ (· * ·) (he s hs).1 (he s hs).2
  have he₂ : (∑ s ∈ D, rm.test I₀ s) =
      ∑ s ∈ D, collision I₀ (dil n) (dil n) s :=
    sum_congr rfl fun s hs => (he s hs).1
  rw [tag_split]
  dsimp only
  rw [he₁,he₂]
  apply hs.weaken (model_pos _ _).le
  have := sizeI_pos I₀
  gcongr
  · exact rm.range_sheet _ _
  · exact rm.range_sheet _ _

include rm in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_error (hh : Ample P H) (hy : High H Y) :
    (((names H ×ˢ names H).card:ℝ)*exp (-Y/2))*exp (L P.card+4*(4*H)^2)
      ≤ exp (-Y/3)*P.card := by
  have hn := (rm.span hh).large
  rw [card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*exp (-Y/2)*exp (4*(4*H)^2)*2 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp (-Y/2)*exp (4*(4*H)^2)*exp 1)
    · have hnames := names_le H
      have hconst : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
      gcongr <;> assumption
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extra_sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ U ×ˢ V, rm.test I₀ s) (model a S₀)
      (exp (-Y/3)*P.card*((sizeI I₀)⁻¹ * (√(U.card:ℝ) * √(V.card:ℝ)))) := by
  apply (Estimate.collect (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
    (fun _ h => rm.fixed hh hy hr ha ha' hf hi hu hv h)).weaken (model_pos _ _).le
  have := sizeI_pos I₀
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (rm.pair_error hh hy) (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one (s : Segment) : rm.test 1 s = 1 := by
  unfold test
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]

include rm in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, value F a S₀ s) (U.card*V.card) (model a S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  have hi : logN (1 : NZ F.K).val ≤ L P.card/32 := by
    change logN (1 : Ideal (𝓞 F.K)) ≤ _
    rw [logN,map_one,Nat.cast_one,log_one]
    linarith [(rm.span hh).large]
  simpa only [rm.one,one_mul,sum_const,nsmul_eq_mul,mul_one,sizeI_one,inv_one,
    card_product,Nat.cast_mul] using rm.extra_sieve hh hy hr ha ha' (free_unit _) hi hu hv

end Room

end Wide

end Signal
end Erdos89.Rotation

end
end


/- HighSieve -/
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def legs (F : StableField) (S₀ T₀ : Finset (Place F.K)) (t : Segment × ℂ) :=
  value F 1 S₀ (t.1.1,t.2) * value F 1 T₀ (t.1.2,t.2)

namespace Room
variable (rm : Room P F H)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def triple (x : Segment × ℂ) := (rm.tag x.1,rm.den x.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def labels (H : ℝ) := (names H ×ˢ names H) ×ˢ names H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem triple_mem (he : E ⊆ P ×ˢ P) (hu : U ⊆ P)
    {t : Segment × ℂ} (ht : t ∈ E ×ˢ U) : rm.triple t ∈ labels H :=
  mem_product.mpr ⟨rm.pair_name (he (mem_product.mp ht).1),rm.name (hu (mem_product.mp ht).2)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem triple_eq (E : Finset Segment) (U : Finset ℂ) (i : (ℕ × ℕ) × ℕ) :
    ((E ×ˢ U).filter fun t => rm.triple t = i) =
      (E.filter (fun s => rm.tag s = i.1)) ×ˢ rm.sheet U i.2 := by
  ext t
  simp only [triple,sheet,mem_filter,mem_product,Prod.ext_iff]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_sample (hh : Ample P H) (hu : U ⊆ P) (m : ℕ) :
    ((rm.sheet U m).card:ℝ) ≤ exp (L P.card) := by
  rw [exp_length (rm.populated hh)]
  have hc : ((rm.sheet U m).card:ℝ) ≤ P.card :=
    Nat.cast_le.mpr (card_le_card ((rm.range_sheet _ _).trans hu))
  linarith [Nat.cast_nonneg (α := ℝ) P.card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_three (hh : Ample P H) (hy : High H Y) (hr : Range (S₀ ∪ T₀) (L P.card) Y)
    (hd : Disjoint S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P)
    {i : (ℕ × ℕ) × ℕ} (hi : i ∈ labels H) :
    let D := (E ×ˢ U).filter fun t => rm.triple t = i
    Estimate (∑ t ∈ D, legs F S₀ T₀ t) (∑ _ ∈ D, (1:ℝ)) (model 1 (S₀ ∪ T₀))
      (exp (-Y/2)*exp (3*L P.card+6*(4*H)^2)) := by
  obtain ⟨hi',hi₃⟩ := mem_product.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi'
  let n := i.1.1*i.1.2*i.2
  have hp : 0 < n := Nat.mul_pos (Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1)
    (names_prop hi₃).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; push_cast
    rw [show 3*H = H+H+H by ring,exp_add,exp_add]
    gcongr <;> first | exact (names_prop hi₁).2 | exact (names_prop hi₂).2 | exact (names_prop hi₃).2
  have ha₁ : i.1.1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ha₂ : i.1.2 ∣ n := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ha₃ : i.2 ∣ n := dvd_mul_left _ _
  let E' := E.filter (fun s => rm.tag s = i.1)
  have hsub : E' ⊆ rm.sheet P i.1.1 ×ˢ rm.sheet P i.1.2 := by
    rw [← rm.tag_split]
    exact filter_subset_filter _ he
  have hb := (rm.span hh).split_test (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl _) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl _) hx ha₂ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₃ hl) hsub hd (rm.interval hy hr)
    (rm.card_sample hh (Subset.refl _) _) (rm.card_sample hh (Subset.refl _) _)
    (rm.card_sample hh hu _)
  rw [triple_eq]
  dsimp only
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
  refine Eq.mpr (congrArg (fun z => Estimate z _ _ _) ?_) hb
  apply sum_congr rfl
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  obtain ⟨h₃,h₄⟩ := mem_product.mp (hsub h₁)
  obtain ⟨hz,hz'⟩ := mem_filter.mp h₂
  obtain ⟨hx,hx'⟩ := mem_filter.mp h₃
  obtain ⟨hy',hy''⟩ := mem_filter.mp h₄
  exact congrArg₂ (· * ·)
    (rm.sample_clear hy (hr.mono subset_union_left) hx (hu hz) (by rwa [hx']) (by rwa [hz']) hp hl 1).symm
    (rm.sample_clear hy (hr.mono subset_union_right) hy' (hu hz) (by rwa [hy'']) (by rwa [hz']) hp hl 1).symm

include rm in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem three (hh : Ample P H) (hy : High H Y) (hr : Range (S₀ ∪ T₀) (L P.card) Y)
    (hd : Disjoint S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P) :
    Estimate (∑ t ∈ E ×ˢ U, legs F S₀ T₀ t) (E.card*U.card) (model 1 (S₀ ∪ T₀))
      (exp (-Y/3)*P.card^3) := by
  have hb := Estimate.collect (f := legs F S₀ T₀) (e := fun _ => (1:ℝ))
    (fun _ ht => rm.triple_mem he hu ht) (fun _ h => rm.fixed_three hh hy hr hd he hu h)
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul] at hb
  apply hb.weaken (model_pos _ _).le
  rw [labels,card_product,card_product,Nat.cast_mul,Nat.cast_mul,exp_add (3*L P.card),
    show 3*L P.card = (↑(3:ℕ):ℝ)*L P.card by norm_num,exp_nat_mul,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*(names H).card*exp (-Y/2)*exp (6*(4*H)^2)*8 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp H * exp (-Y/2)*exp (6*(4*H)^2)*exp 8)
    · have hnames := names_le H
      have hconst : (8:ℝ) ≤ exp 8 := by linarith only [add_one_le_exp 8]
      gcongr <;> assumption
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (P.card:ℝ)^3)]
end Room

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem omega_pos (T : Finset (Place L₀)) : 0 < passingRate T := exp_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem omega_le (T : Finset (Place L₀)) : passingRate T ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (volume_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_kept : s ∈ kept F S₀ E ↔ s ∈ E ∧ Pass F S₀ s := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_pass : s ∈ pass F S₀ P ↔ s ∈ P ×ˢ P ∧ Pass F S₀ s := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_subset (F : StableField) (S₀ : Finset (Place F.K)) (P : Finset ℂ) :
    pass F S₀ P ⊆ P ×ˢ P := filter_subset _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kept_mono (hs : T₀ ⊆ S₀) (he : E ⊆ D) :
    kept F S₀ E ⊆ kept F T₀ D := fun s h => by
  obtain ⟨ht,hh⟩ := mem_kept.mp h
  exact mem_kept.mpr ⟨he ht,fun _ hp => hh _ (hs hp)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_inter (hs : E ⊆ P ×ˢ P) : pass F S₀ P ∩ E = kept F S₀ E := by
  ext x
  rw [mem_inter,mem_pass,mem_kept]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem value_sum (F : StableField) (S₀ : Finset (Place F.K)) (E : Finset Segment) :
    ∑ s ∈ E, value F 1 S₀ s = ((kept F S₀ E).card:ℝ) := by
  simp only [value_pass,sum_boole,kept]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sqrt_le_add (m n : ℕ) : √(m:ℝ)*√(n:ℝ) ≤ m+n := by
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), sq_nonneg (√(m:ℝ)-√(n:ℝ)),
    Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

namespace Room
variable (rm : Room P F H)
include rm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rectangle (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate ((kept F S₀ (U ×ˢ V)).card:ℝ) (U.card*V.card) (passingRate S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  simpa only [value_sum,model,one_mul,passingRate] using
    (sieve (rm := rm) hh hy hr zero_le_one le_rfl hu hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plain (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) (hu : U ⊆ P) :
    Estimate ((pass F S₀ U).card:ℝ) (U.card^2) (passingRate S₀)
      (exp (-Y/3)*P.card*U.card) := by
  have h := rectangle (rm := rm) hh hy hr hu hu
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _),← sq] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bounds (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) :
    Passing.Upper P (pass F S₀ P) (passingRate S₀) 2 (exp (-Y/3)) ∧
    Passing.Lower P (pass F S₀ P) (passingRate S₀) (1/2) (exp (-Y/3)) := by
  have hm := omega_pos S₀
  have e (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      Estimate (Passing.hits (pass F S₀ P) (U ×ˢ V)) (U.card*V.card) (passingRate S₀)
        (exp (-Y/3)*P.card*(U.card+V.card)) := by
    rw [Passing.hits,pass_inter (product_subset_product hu hv)]
    exact (rectangle (rm := rm) hh hy hr hu hv).weaken hm.le
      (mul_le_mul_of_nonneg_left (sqrt_le_add _ _) (by positivity))
  constructor
  · intro U hu V hv
    exact (e U V hu hv).upper.trans
      (by linarith [show 0 ≤ passingRate S₀ * U.card * V.card by positivity])
  · intro U hu V hv
    linarith [(e U V hu hv).lower,show 0 ≤ passingRate S₀ * U.card * V.card by positivity]
end Room

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def raiseTo (S₀ : Finset (Place L₀)) (Z : ℝ) :=
  S₀.filter fun p => Z < log (primeSize p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem above_range (h : Range S₀ Λ Y) (Z : ℝ) :
    Range (raiseTo S₀ Z) Λ Z :=
  fun _ hp => ⟨(mem_filter.mp hp).2,(h _ (mem_filter.mp hp).1).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem vol_interval (hd : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hy : 1 ≤ Y) (hz : Y ≤ Z)
    (h : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z) :
    volume S₀ ≤ log (Z/Y) + 13 := by
  simpa only [volume,chance,one_div] using PrimeMass.mertens le_rfl hy hd hz h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raise_bound (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    passingRate (raiseTo S₀ Z) ≤ passingRate S₀ * (exp 13 * (Z/Y)) := by
  have hl : 1 ≤ Y := by linarith [hi.start]
  have hm : ∀ p ∈ S₀ \ raiseTo S₀ Z, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact ⟨(hi.range _ h).1.le,not_lt.mp fun he => h' (mem_filter.mpr ⟨h,he⟩)⟩
  have hv := vol_interval hi.good hl hz hm
  have he : volume (S₀ \ raiseTo S₀ Z) = volume S₀ - volume (raiseTo S₀ Z) :=
    sum_sdiff_eq_sub (filter_subset _ _)
  have hp : 0 < Z/Y := div_pos (by linarith) (by linarith)
  rw [he] at hv
  unfold passingRate
  rw [← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  linarith

namespace Room
variable (rm : Room P F H)
include rm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dense_pass (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hx : 0 ≤ X) (hd : P.card*exp (-X) ≤ U.card) :
    ((pass F S₀ U).card:ℝ) ≤ passingRate S₀ * (exp 16 * (1 + X/Y)) * U.card^2 := by
  let Z := Y + 3*X
  have hz : Y ≤ Z := by unfold Z; linarith
  have hd' := plain (rm := rm) hh (hy.mono hz) (above_range hr _) hu
  have hs : exp (-Z/3)*P.card ≤ U.card := by
    rw [mul_comm]
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    unfold Z
    linarith [hy.lower rm.min]
  have h₁ : pass F S₀ U ⊆ pass F (raiseTo S₀ Z) U :=
    kept_mono (filter_subset _ _) (Subset.refl _)
  have h₂ : 1.05*(U.card:ℝ)^2+exp (-Z/3)*P.card*U.card ≤ 3*U.card^2 := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) U.card),
      sq_nonneg (U.card:ℝ)]
  apply (Nat.cast_le.mpr (card_le_card h₁)).trans
  apply hd'.upper.trans
  have hy' : 0 < Y := by linarith [hy.lower rm.min]
  have hz' : 0 < Z := hy'.trans_le hz
  apply (mul_le_mul (raise_bound (rm.interval hy hr) hz) h₂ (by positivity)
    (mul_nonneg (omega_pos _).le (by positivity))).trans
  have he : 9*exp 13 ≤ exp 16 := by
    have h9 : (9:ℝ) ≤ exp 3 := by
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.5)
        (by linarith [exp_one_gt_d9] : (2.5:ℝ) ≤ exp 1) 3
      rw [← exp_nat_mul] at ht
      norm_num at ht
      linarith
    rw [show (16:ℝ) = 3+13 by norm_num,exp_add]
    gcongr
  have h₃ : exp 13*(Z/Y)*3 ≤ exp 16*(1+X/Y) := by
    rw [show Z/Y = 1+3*(X/Y) by unfold Z; field_simp]
    linarith [mul_le_mul_of_nonneg_right he (div_nonneg hx hy'.le),exp_pos 13]
  linarith [mul_le_mul_of_nonneg_right h₃ (mul_nonneg (omega_pos S₀).le (sq_nonneg (U.card:ℝ)))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_pass (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hx : 0 ≤ X) (hd : (U.card:ℝ) ≤ P.card*exp (-X)) :
    ((pass F S₀ U).card:ℝ) ≤ passingRate S₀ * exp (18-X/2) * P.card * U.card := by
  by_cases hc : U.card = 0
  · have h0 := card_eq_zero.mp hc
    simp [h0,pass,kept]
  have hn := rm.populated hh
  have hu' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  let Z := log (P.card/U.card:ℝ)
  have hp : 0 < (P.card/U.card:ℝ) := by positivity
  have he : (P.card:ℝ)*exp (-Z) = U.card := by
    unfold Z; rw [exp_neg,exp_log hp]; field_simp
  have hz : X ≤ Z := by
    rw [← neg_le_neg_iff,← exp_le_exp]
    exact le_of_mul_le_mul_left (he.le.trans hd) (Nat.cast_pos.mpr hn)
  have hy' := hy.lower rm.min
  have ha : (1+Z/Y)*exp 16*exp (-Z) ≤ exp (18-X/2) := by
    have hh : 1+Z/Y ≤ 2*exp (Z/2) := by
      linarith [div_le_self (hx.trans hz) (by linarith : 1 ≤ Y),add_one_le_exp (Z/2)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (exp_pos _).le) (exp_pos _).le).trans
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2] : 2 ≤ exp 2)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  refine (dense_pass (rm := rm) hh hy hr hu (hx.trans hz) he.le).trans ?_
  have hh' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ passingRate S₀ * P.card * U.card by have := omega_pos S₀; positivity)
  linarith [congrArg (fun z => passingRate S₀ * (1+Z/Y)*exp 16*U.card*z) he]
end Room

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Interval.volume_le (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) :
    volume S₀ ≤ log Λ - log Y + 13 := by
  have hy : 0 < Y := by linarith [hi.start]
  rw [← log_div (hy.trans_le hl).ne' hy.ne']
  exact vol_interval hi.good (by linarith [hi.start]) hl (fun p hp =>
    ⟨(hi.range p hp).1.le,(hi.range p hp).2.trans (by unfold limit; linarith)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_density (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) (hf : Half F S₀ T₀) :
    exp (log Y/2 - 7) ≤ passingRate T₀ * √Λ := by
  have hy : 0 < Y := by linarith [hi.start]
  have hp := hy.trans_le hl
  have hm := omega_pos T₀
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul hm.ne'
    (Real.sqrt_pos.mpr hp).ne',passingRate,log_exp,log_sqrt hp.le]
  linarith [hi.volume_le hl,hf.balance]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_model (hf : Half F S₀ T₀) : model 1 S₀ = passingRate T₀ ^ 2 := by
  rw [model,one_mul,hf.balance,passingRate,sq,← exp_add]; congr 1; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_cost (F : StableField) (S : Finset (Place F.K)) (s : Segment) :
    0 ≤ value F 1 S s := by rw [value_pass]; split <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem value_mem (F : StableField) (S : Finset (Place F.K)) (P : Finset ℂ) (hs : s ∈ P ×ˢ P) :
    value F 1 S s = if s ∈ pass F S P then 1 else 0 := by
  simp [value_pass,mem_pass,hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tiny_error (hy : 1000 ≤ Y) : exp (-Y/3) ≤ 1/100 := by
  rw [show -Y/3 = -(Y/3) by ring,exp_neg,inv_eq_one_div]
  gcongr
  linarith [add_one_le_exp (Y/3)]

namespace Room
variable (rm : Room P F H)
include rm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem total (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) :
    0.9*passingRate S₀*P.card^2 ≤ ((pass F S₀ P).card:ℝ) ∧
      ((pass F S₀ P).card:ℝ) ≤ 1.1*passingRate S₀*P.card^2 := by
  have h := plain (rm := rm) hh hy hr (Subset.refl _)
  have hp : 0 ≤ passingRate S₀*P.card^2 := by have := omega_pos S₀; positivity
  have he := mul_le_mul_of_nonneg_right (tiny_error (hy.lower rm.min)) hp
  constructor <;> linarith [h.lower,h.upper]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def centers (F : StableField) (S₀ T₀ : Finset (Place F.K)) (U : Finset ℂ) (s : Segment) :=
  U.filter fun z => Pass F S₀ (s.1,z) ∧ Pass F T₀ (s.2,z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem common_sum (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Half F S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P) :
    let B := T₀.image F.mirror.act
    Estimate (∑ s ∈ E, ((centers F T₀ B U s).card:ℝ))
      (E.card*U.card) (passingRate T₀ ^ 2) (exp (-Y/3)*P.card^3) := by
  have hr' := hr
  rw [hf.full] at hr'
  have h := three (rm := rm) hh hy hr' hf.separate he hu
  rw [← hf.full,half_model hf,sum_product] at h
  have e (s : Segment) :
      (∑ z ∈ U, legs F T₀ (T₀.image F.mirror.act) (s,z)) =
        ((centers F T₀ (T₀.image F.mirror.act) U s).card:ℝ) := by
    unfold centers
    rw [← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    simp only [legs,value_pass]
    split_ifs <;> simp_all
  simpa only [e] using h
end Room

end Wide

end Signal
end Erdos89.Rotation

end
end


/- SmoothException -/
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def below (K : Type) [Field K] [NumberField K] (Y : ℝ) :=
  places K (exp Y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem below_iff {p : Place L₀} : p ∈ below L₀ Y ↔ log (primeSize p) ≤ Y :=
  mem_places.trans (log_le_iff_le_exp (primeSize_pos p)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) := Supported (below L₀ Y) I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def part (Y : ℝ) (I : Ideal (𝓞 L₀)) := prescribed (below L₀ Y) (fun p => ord p I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_ord (Y : ℝ) (I : Ideal (𝓞 L₀)) (p : Place L₀) :
    ord p (part Y I).val = if log (primeSize p) ≤ Y then ord p I else 0 := by
  rw [part,prescribed_order]; simp only [below_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) : smooth Y (part Y I).val := by
  refine ⟨nonZeroDivisors.ne_zero (part Y I).property,?_⟩
  intro p hp
  by_contra h
  have hz : ord p (part Y I).val = 0 := by rw [part_ord,if_neg (mt below_iff.mpr h)]
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_prime_left p.prime (mem_nonZeroDivisors_iff_ne_zero.mp (part Y I).property))).mp hz hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coprime_places {p q : Place L₀} (hp : p ≠ q) : IsCoprime p.asIdeal q.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal
    (fun he => hp (IsDedekindDomain.HeightOneSpectrum.ext he)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_dvd (Y : ℝ) (I : Ideal (𝓞 L₀)) : (part Y I).val ∣ I := by
  rw [← (part_smooth Y I : Supported _ _).fact]
  refine prod_dvd_of_coprime (fun _ _ _ _ he => (coprime_places he).pow) ?_
  intro p hp
  rw [part_ord,if_pos (below_iff.mp hp)]
  exact pow_multiplicity_dvd _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem smooth.sub (hs : smooth Y I) (hj : J ∣ I) : smooth Y J :=
  ⟨ne_zero_of_dvd_ne_zero hs.1 hj,fun p hp => hs.2 p (hp.trans hj)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem smooth.free (hs : smooth Y I₀.val) (hr : Range S₀ Λ Y) : Free I₀ S₀ := by
  intro p hp
  have hh : p ∉ below F.K Y := mt below_iff.mp (not_le.mpr (hr p hp).1)
  rw [← (hs : Supported _ _).fact]
  exact IsCoprime.prod_left fun q hq => (coprime_places (by rintro rfl; contradiction)).pow_left

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem smooth.divisor (hs : smooth Y I) (hy : 0 ≤ Y) (hz : 0 < Z) (hb : Z ≤ logN I) :
    ∃ J₀ : NZ F.K, J₀.val ∣ I ∧ smooth Y J₀.val ∧ Z ≤ logN J₀.val ∧ logN J₀.val ≤ Z+Y := by
  induction hN : Ideal.absNorm I using Nat.strongRecOn generalizing I with
  | ind n ih =>
    by_cases ha : logN I ≤ Z+Y
    · exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hs.1⟩,dvd_refl I,hs,hb,ha⟩
    have hd : ∃ p ∈ below F.K Y, p.asIdeal ∣ I := by
      by_contra! hu
      have h : logN I = 0 := by
        rw [(hs : Supported _ _).cost]
        exact sum_eq_zero fun p hp => by rw [ord,multiplicity_eq_zero_of_not_dvd (hu p hp)]; simp
      linarith
    obtain ⟨p,hp,J,hj⟩ := hd
    have hdiv : J ∣ I := hj.symm ▸ dvd_mul_left J p.asIdeal
    have ht := hs.sub hdiv
    have hv : logN I = log (primeSize p)+logN J := by
      rw [hj,logN_mul p.prime.ne_zero ht.1]; rfl
    have hu : Ideal.absNorm J < n := by
      rw [← hN]
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [← exp_logN hs.1,← exp_logN ht.1,exp_lt_exp]; linarith [log_prime p]
    obtain ⟨K',h₁,h₂,h₃,h₄⟩ := ih _ hu ht (by linarith [below_iff.mp hp]) rfl
    exact ⟨K',h₁.trans hdiv,h₂,h₃,h₄⟩

end Terminal

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rankin_debt {p : Place L₀} (hy : 2 ≤ Y) (hp : p ∈ below L₀ Y) :
    debt (1-1/Y) p ≤ 15*(prime p:ℝ)⁻¹ := by
  let x := (1-1/Y)*log (primeSize p)
  have hy' : 0 < Y := by linarith
  have ha : 1/2 ≤ 1-1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hx : 1/4 ≤ x := by unfold x; nlinarith [log_prime p]
  have ht : 5/4 ≤ exp x := by linarith [add_one_le_exp x]
  have hx' : log (primeSize p) ≤ 1 + x := by
    unfold x
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(div_le_one hy').mpr (below_iff.mp hp)]
  have hq : primeSize p ≤ 3 * exp x := by
    apply le_trans ((log_le_iff_le_exp (primeSize_pos _)).mp hx')
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le
  change 1/(exp x-1) ≤ _
  rw [← div_eq_mul_inv,(div_le_div_iff₀ (by linarith : 0 < exp x - 1) (rat_pos p))]
  linarith [rat_size p]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem smooth_sum (hy : 2 ≤ Y) (hs : ∀ I ∈ 𝒜, smooth Y I.val)
    (hz : ∀ I ∈ 𝒜, Z ≤ logN I.val) :
    ∑ I ∈ 𝒜, (sizeI I)⁻¹ ≤ exp (15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 0 < Y := by linarith
  have ha : 0 < 1 - 1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hp : ∀ p ∈ below F.K Y, log (prime p) ≤ Y := fun p hp =>
    (log_le_log (rat_pos _) (rat_size _)).trans (below_iff.mp hp)
  have h1 : ∑ p ∈ below F.K Y, debt (1-1/Y) p ≤ 15*((12+8*log (Y+1))*deg F.K) := by
    apply (sum_le_sum (fun p h => rankin_debt hy h)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (prime_sum hy'.le hp) (by norm_num)
  let A := 𝒜.image Subtype.val
  have hA : ∀ I ∈ A, Supported (below F.K Y) I := by
    intro I h
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
    exact hs _ hJ
  have h2 := (harmonic_bound hA ha).trans (exp_le_exp.mpr h1)
  unfold A at h2
  rw [sum_image Subtype.val_injective.injOn] at h2
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  apply le_trans _ h2
  refine sum_le_sum fun I hI => ?_
  have e : exp (logN I.val) = sizeI I := exp_logN (nz I)
  rw [← e,← exp_neg,← exp_add,exp_le_exp]
  rw [neg_mul,sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [div_le_div_of_nonneg_right (hz I hI) hy'.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem smooth_count (hy : 0 ≤ Y) (hs : ∀ I ∈ 𝒜, logN I.val ≤ Y) :
    (𝒜.card:ℝ) ≤ exp (Y+bonus F.K Y) := by
  have hb : ∀ I ∈ 𝒜.image Subtype.val, I ≠ 0 ∧ logN I ≤ Y := by
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hI
    exact ⟨nz J,hs J hJ⟩
  simpa only [card_image_of_injective _ Subtype.val_injective] using ideal_count hy hb

end Terminal

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s ≤
      (sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2)*P.card) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₂ hl)
  have hs := hb.incidence_bound (I₀ := I₀) (by linarith [(rm.span hh).large])
  have ht : ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s =
      incidence I₀ (rm.sheet P i.1) (dil n) (rm.sheet P i.2) (dil n) := by
    rw [incidence,← rm.tag_split]
    refine sum_congr rfl fun s h => rm.test_eq (mem_filter.mp h).1 ?_ _
    exact congrArg (fun t => t.1*t.2) (mem_filter.mp h).2
  rw [ht]
  apply hs.trans
  have := sizeI_pos I₀
  have hh' : (P.card:ℝ) = √(P.card:ℝ)*√(P.card:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
  conv_rhs => rw [hh']
  gcongr <;> exact rm.range_sheet _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) :
    ∑ s ∈ P ×ˢ P, rm.test I₀ s ≤
      exp (70*H^2)*P.card^2*(sizeI I₀)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (g := rm.tag) (fun _ h => rm.pair_name h)]
  apply (sum_le_sum (fun i hi' => fixed_test rm hh hi hi')).trans
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have h : ((names H).card:ℝ)*(names H).card*exp (4*(4*H)^2)*2 ≤ exp (70*H^2) := by
    apply le_trans (b := exp H * exp H * exp (4*(4*H)^2)*exp 1)
    · have hnames := names_le H
      have hconst : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
      gcongr <;> assumption
    simp only [← exp_add,exp_le_exp]
    nlinarith [rm.min]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (P.card:ℝ)^2*(sizeI I₀)⁻¹)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_test (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hi : logN I₀.val ≤ L P.card/32) (hf : Free I₀ S₀) :
    ∑ s ∈ pass F S₀ P, rm.test I₀ s ≤
      (passingRate S₀*P.card^2) * exp (71*H^2) * (sizeI I₀)⁻¹ := by
  have hs := (rm.extra_sieve hh hy hr zero_le_one le_rfl hf hi
    (Subset.refl _) (Subset.refl _)).upper
  have e : ∑ s ∈ P ×ˢ P, rm.test I₀ s * value F 1 S₀ s =
      ∑ s ∈ pass F S₀ P, rm.test I₀ s := by
    simp only [value_pass,mul_ite,mul_one,mul_zero,pass,kept,sum_filter]
  rw [e,model,one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  have hp : 0 ≤ passingRate S₀ := (omega_pos _).le
  change _ ≤ passingRate S₀ * _ at hs
  apply hs.trans
  have h : 1.05*exp (70*H^2) + exp (-Y/3) ≤ exp (71*H^2) := by
    rw [show 71*H^2 = H^2+70*H^2 by ring,exp_add]
    have he : 3 ≤ exp (H^2) := by nlinarith [rm.min,add_one_le_exp (H^2)]
    have he' : 1 ≤ exp (70*H^2) := one_le_exp_iff.mpr (by positivity)
    nlinarith [tiny_error (hy.lower rm.min)]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_left (all_test rm hh hi) hp,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ passingRate S₀*P.card^2*(sizeI I₀)⁻¹)]

end Terminal

end Wide

end Signal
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

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def low (rm : Room P F H) (Y : ℝ) (s : Segment) := part Y (principal (rm.integer s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bad_support (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hs : D ⊆ pass F S₀ P) (hb : ∀ s ∈ D, Z ≤ logN (low rm Y s).val) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 *
      exp (71*H^2 + 15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 2 ≤ Y := by linarith [hy.lower rm.min]
  have he (s : D) := (part_smooth Y (principal (rm.integer s.val))).divisor
    (by linarith) hz (hb s.val s.property)
  choose f hf using he
  let 𝒜 := D.attach.image f
  have ok (I) (hi : I ∈ 𝒜) : smooth Y I.val ∧ Z ≤ logN I.val ∧ logN I.val ≤ Z+Y := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    exact (hf s).2
  have all (s) (h : s ∈ D) : ∃ I ∈ 𝒜, rm.test I s = 1 := by
    let x : D := ⟨s,h⟩
    have hi : (f x).val ∣ principal (rm.integer s) := (hf x).1.trans (part_dvd Y _)
    exact ⟨f x,mem_image_of_mem f (mem_attach D x),
      if_pos (Ideal.dvd_span_singleton.mp hi)⟩
  let R := passingRate S₀ * P.card^2
  apply le_trans (b := ∑ I ∈ 𝒜, R * exp (71*H^2) * (sizeI I)⁻¹)
  · apply cover_sum (fun s I => rm.test I s = 1) all
    intro I hI D' hD' hd'
    obtain ⟨hi,_,hk⟩ := ok I hI
    have hd : (D'.card:ℝ) = ∑ s ∈ D', rm.test I s := by
      rw [sum_congr rfl hd',sum_const,nsmul_eq_mul,mul_one]
    rw [hd]
    exact (sum_le_sum_of_subset_of_nonneg (hD'.trans hs)
      (fun s _ _ => rm.test_nonneg I s)).trans (pass_test rm hh hy hr (hk.trans hl) (hi.free hr))
  rw [← mul_sum,sub_eq_add_neg,add_assoc,exp_add (71*H^2),← mul_assoc]
  have h0 : 0 ≤ R := mul_nonneg (omega_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left
    (smooth_sum hy' (fun I hi => (ok I hi).1) (fun I hi => (ok I hi).2.1)) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_orders (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hgain : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y) :
    ((pass F S₀ P).filter (fun s => Z < logN (low rm Y s).val)).card ≤
      passingRate S₀*P.card^2 * exp (-X) := by
  refine (bad_support rm hh hy hr hz hl (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.le)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg (omega_pos _).le (by positivity))

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end
