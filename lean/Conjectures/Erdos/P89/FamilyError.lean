import Mathlib
import Conjectures.Erdos.P89.LastScale

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FamilyError -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

structure Phase (A : AddSubgroup ℂ) (φ : ℂ → ℂ) : Prop where
  unit : ∀ z, ‖φ z‖ = 1
  add : ∀ x ∈ A, ∀ y ∈ A, φ (x+y) = φ x*φ y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem two_term {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*(s*u)*(t*v) ≤ s*u^2*t+t*v^2*s := by
  linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u-v))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem schur_sum {K : ι₀ → ι₀ → ℝ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hn : ∀ i ∈ Q₀, ∀ j ∈ Q₀, 0 ≤ K i j)
    (hs : ∀ i ∈ Q₀, ∀ j ∈ Q₀, K i j = K j i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * K i j ≤ C)
    (v : ι₀ → ℝ) :
    ∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j ≤
      C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
  let g i j := W₀ i*(v i)^2 * (W₀ j*K i j)
  have h₀ : ∑ i ∈ Q₀, ∑ j ∈ Q₀, g i j ≤ C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    unfold g
    rw [← Finset.mul_sum,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hr _ hi) (mul_nonneg (hw _ hi) (sq_nonneg _))
  have h₁ : 2 * (∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j) ≤
      ∑ i ∈ Q₀, ∑ j ∈ Q₀, (g i j + g j i) := by
    simp only [Finset.mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold g
    rw [hs j hj i hi]
    linarith only [mul_le_mul_of_nonneg_right
      (two_term (u := v i) (v := v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
  simp only [sum_add_distrib] at h₁
  have he := sum_comm (s := Q₀) (t := Q₀) (f := g)
  linarith only [h₀,h₁,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def corr {α : Type} (G : Finset α) (f g : α → ℂ) :=
  ∑ x ∈ G, f x * conj (g x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem corr_swap {f g : α → ℂ} (G : Finset α) :
    ‖corr G f g‖ = ‖corr G g f‖ := by
  rw [← Complex.norm_conj (corr G f g)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Energy (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) :=
  ∑ i ∈ Q, W i * ‖a i‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def blend (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) (f : ι₀ → α → ℂ) (x : α) :=
  ∑ i ∈ Q, W i * a i * f i x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem schur {T : Finset α} {f : ι₀ → α → ℂ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * ‖corr T (f i) (f j)‖ ≤ C) (a : ι₀ → ℂ) :
    ∑ x ∈ T, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a := by
  have he := Beat.gram_sum Q₀ T (fun x i => f i x) (fun i => (W₀ i:ℂ)*a i)
  unfold blend
  rw [← abs_of_nonneg (by positivity : 0 ≤ ∑ x ∈ T, ‖∑ i ∈ Q₀, (W₀ i:ℂ)*a i*f i x‖^2),
    ← Real.norm_eq_abs,← Complex.norm_real,he]
  refine (norm_sum_le ..).trans (le_trans ?_ (schur_sum (K := fun i j => ‖corr T (f i) (f j)‖)
    hw (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ _ => corr_swap _) hr (fun i => ‖a i‖)))
  refine sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real, Real.norm_of_nonneg (hw i hi),
    Real.norm_of_nonneg (hw j hj)]
  exact le_rfl

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Phase.zero (h : Phase A₀ Ξ) : Ξ 0 = 1 := by
  have ht := h.add _ A₀.zero_mem _ A₀.zero_mem
  rw [zero_add] at ht
  exact (mul_left_cancel₀ (show Ξ 0 ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
    (ht.symm.trans (mul_one _).symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Phase.neg (h : Phase A₀ Ξ) (hx : x ∈ A₀) : Ξ (-x) = conj (Ξ x) := by
  apply mul_left_cancel₀ (show Ξ x ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  rw [← h.add _ hx _ (A₀.neg_mem hx),add_neg_cancel,h.zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h.unit]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Phase.sub (h : Phase A₀ Ξ) (hx : x ∈ A₀) (hy : y ∈ A₀) :
    Ξ (x-y) = Ξ x * conj (Ξ y) := by
  rw [sub_eq_add_neg,h.add _ hx _ (A₀.neg_mem hy),h.neg hy]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Phase.pairs (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) :
    Phase A₀ (fun z => Ξ z * conj (Ψ z)) :=
  ⟨fun z => by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
    fun x hx y hy => by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def walk (t : Fin m → B) := ∑ i, (t i).val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem walk_mem (t : Fin m → B) : walk t ∈ m • B :=
  mem_nsmul.mpr ⟨t,List.sum_ofFn⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem walk_in (hb : ∀ z ∈ B, z ∈ A₀) (t : Fin m → B) :
    walk t ∈ A₀ := A₀.sum_mem fun i _ => hb _ (t i).property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Phase.sum (h : Phase A₀ Ξ) {T : Finset α} {f : α → ℂ}
    (hf : ∀ i ∈ T, f i ∈ A₀) :
    Ξ (∑ i ∈ T, f i) = ∏ i ∈ T, Ξ (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem walk_sum (m : ℕ) (h : Phase A₀ Ξ) (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ∑ t : Fin m → B, Ξ (y+walk t) = Ξ y * (∑ z ∈ B, Ξ z)^m := by
  have he (t : Fin m → B) : Ξ (y+walk t) = Ξ y * ∏ i, Ξ (t i).val := by
    rw [h.add _ hy _ (walk_in hb t),walk,h.sum (fun i _ => hb _ (t i).property)]
  simp_rw [he]
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun _ : Fin m => fun t : B => Ξ t.val),
    prod_const,card_univ,Fintype.card_fin,sum_coe_sort]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem walk_corr (m : ℕ) (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ‖corr (univ : Finset (Fin m → B)) (fun t => Ξ (y+walk t)) (fun t => Ψ (y+walk t))‖ =
      ‖corr B Ξ Ψ‖^m := by
  have he := walk_sum m (h.pairs h') hb hy
  simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Synthesis (P : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ)
    (f : ι₀ → ℂ → ℂ) (C : ℝ) :=
  ∀ a, ∑ x ∈ P, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Tested (B : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ) (f : ι₀ → ℂ → ℂ)
    (m : ℕ) (C : ℝ) :=
  ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * (‖corr B (f i) (f j)‖ / B.card)^m ≤ C

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem in_sumset (hb : ∀ z ∈ B, z ∈ A₀) (hx : x ∈ m • B) : x ∈ A₀ := by
  obtain ⟨t,ht⟩ := mem_nsmul.mp hx
  rw [List.sum_ofFn] at ht
  exact ht ▸ A₀.sum_mem fun i _ => hb _ (t i).property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gain_shift (t : Fin m → B) (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) (P : Finset ℂ) :
    ∑ x ∈ P, f x ≤ ∑ y ∈ P - m • B, f (y+walk t) := by
  let g (x : ℂ) := x - walk t
  have h : P.image g ⊆ P - m • B := by
    exact image_subset_iff.mpr (fun x hx => sub_mem_sub hx (walk_mem t))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hf _))
  rw [sum_image (show Set.InjOn g ↑P from fun _ _ _ _ h => sub_left_inj.mp h)]
  simp [g]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tested.lift (h : Tested B Q₀ W₀ f₀ m C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (he : ∀ i ∈ Q₀, Phase A₀ (f₀ i))
    (hn : B.Nonempty) (hb : ∀ z ∈ B, z ∈ A₀) (hp : ∀ z ∈ P, z ∈ A₀) :
    Synthesis P Q₀ W₀ f₀ ((P - m • B).card * C) := by
  have ht : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hn
  intro a
  let T := (univ : Finset (Fin m → B))
  let D := P - m • B
  let g x := ‖blend Q₀ W₀ a f₀ x‖^2
  have hg : ∀ x, 0 ≤ g x := fun _ => sq_nonneg _
  have hc (y) (hy : y ∈ D) :
      ∑ t ∈ T, g (y+walk t) ≤ (C * (B.card:ℝ)^m) * Energy Q₀ W₀ a := by
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_sub.mp hy
    have hs := A₀.sub_mem (hp _ hx) (in_sumset hb hz)
    refine schur (f := fun i t => f₀ i (x-z+walk t)) hw ?_ a
    intro i hi
    have hmul := mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg ht.le m)
    rw [Finset.sum_mul] at hmul
    refine le_trans ?_ hmul
    refine sum_le_sum fun j hj => ?_
    rw [walk_corr m (he _ hi) (he _ hj) hb hs,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
  apply le_of_mul_le_mul_left _ (pow_pos ht m)
  change (B.card:ℝ)^m * (∑ x ∈ P, g x) ≤ _
  calc
    _ = ∑ _ ∈ T, ∑ x ∈ P, g x := by
      simp [T,nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, ∑ y ∈ D, g (y+walk t) := sum_le_sum fun t _ => gain_shift t g hg P
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
      rw [nsmul_eq_mul]; unfold D; ring

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Energy.nonneg (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (a : ι₀ → ℂ) :
    0 ≤ Energy Q₀ W₀ a :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pairing {d : ℂ → ℂ}
    (a : ι₀ → ℂ) (ha : ∀ i, a i = conj (∑ x ∈ V, d x * f₀ i x)) :
    ∑ x ∈ V, d x * blend Q₀ W₀ a f₀ x = (Energy Q₀ W₀ a : ℂ) := by
  simp only [blend,Finset.mul_sum,Energy, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (d _) ((W₀ i:ℂ) * a i)]
  rw [← Finset.mul_sum,ha,mul_assoc, mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Synthesis.dual (h : Synthesis P Q₀ W₀ f₀ C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (hc : 0 ≤ C) (hv : V ⊆ P) (d : ℂ → ℂ) :
    ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 ≤ C * ∑ x ∈ V, ‖d x‖^2 := by
  let a i := conj (∑ x ∈ V, d x * f₀ i x)
  have hp := pairing (V := V) (W₀ := W₀) (Q₀ := Q₀) (f₀ := f₀) (d := d) a (fun i => rfl)
  have he : Energy Q₀ W₀ a = ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 := by
    simp only [Energy,a,Complex.norm_conj]
  have hn := Energy.nonneg hw a
  have hl : Energy Q₀ W₀ a ≤ ∑ x ∈ V, ‖d x‖ * ‖blend Q₀ W₀ a f₀ x‖ := by
    rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← hp]
    simpa only [norm_mul] using norm_sum_le V (fun x => d x * blend Q₀ W₀ a f₀ x)
  rw [← he]
  by_cases hz : Energy Q₀ W₀ a = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
  rw [← sq]
  refine (pow_le_pow_left₀ hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hv (fun x _ _ => sq_nonneg _)).trans (h a))
    (sum_nonneg fun x _ => sq_nonneg _)

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def hits {α : Type} (r : ℂ → α) (V U : Finset ℂ) :=
  (V ×ˢ U).filter fun z => r z.1 = r z.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def q (Γ : Type) [Fintype Γ] : ℝ := Fintype.card Γ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem qp (Γ : Type) [AddCommGroup Γ] [Fintype Γ] : 0 < q Γ :=
  Nat.cast_pos.mpr Fintype.card_pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def active (Γ : Type) [AddCommGroup Γ] [Fintype Γ] :=
  (univ : Finset (AddChar Γ ℂ)).erase 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem full_orth (x y : Γ) :
    ∑ ψ : AddChar Γ ℂ, ψ x * conj (ψ y) = if x = y then (q Γ:ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def coef (r : ℂ → Γ) (V : Finset ℂ) (ψ : AddChar Γ ℂ) := ∑ x ∈ V, ψ (r x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_sum (r : ℂ → Γ) (V U : Finset ℂ) :
    ∑ ψ, coef r V ψ * conj (coef r U ψ) = ((hits r V U).card:ℂ) * q Γ := by
  simp only [coef,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  rw [hits,← sum_boole,Finset.sum_mul,sum_product]
  rw [sum_comm (s := V) (t := U)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp_rw [full_orth]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_err (r : ℂ → Γ) (V U : Finset ℂ) :
    |((hits r V U).card:ℝ) - V.card * U.card / q Γ| ≤
      ∑ ψ ∈ active Γ, (q Γ)⁻¹ * ((‖coef r V ψ‖^2 + ‖coef r U ψ‖^2)/2) := by
  have he := hits_sum r V U
  rw [← sum_erase_add _ _ (mem_univ 1)] at he
  have h₁ (V) : coef r V 1 = (V.card:ℂ) := by simp [coef]
  rw [h₁,h₁,map_natCast] at he
  have hp := qp Γ
  rw [← Finset.mul_sum,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  rw [← mul_div_cancel_right₀ ((hits r V U).card:ℂ) (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← sub_div,← eq_sub_of_add_eq he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le ..).trans (sum_le_sum fun ψ hψ => ?_)
  rw [norm_mul,Complex.norm_conj]
  linarith only [sq_nonneg (‖coef r V ψ‖ - ‖coef r U ψ‖)]

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tone (r : ℂ → Γ) (ψ : AddChar Γ ℂ) (x : ℂ) := ψ (r x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Admits (A : AddSubgroup ℂ) (r : ℂ → Γ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, r (x+y) = r x + r y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Admits.phase (ha : Admits A₀ r₀) (ψ : AddChar Γ ℂ) : Phase A₀ (tone r₀ ψ) :=
  ⟨fun _ => ψ.norm_apply _,fun x hx y hy => by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem full_energy (h : Phase A₀ Ξ) (r : ℂ → Γ) (B : Finset ℂ) :
    ∑ ψ, ‖corr B Ξ (tone r ψ)‖^2 ≤ ((hits r B B).card:ℝ) * q Γ := by
  have he := Beat.gram_sum B (univ : Finset (AddChar Γ ℂ)) (fun ψ x => conj (ψ (r x))) Ξ
  simp only [starRingEnd_self_apply] at he
  rw [← abs_of_nonneg (by positivity : 0 ≤ ∑ ψ, ‖corr B Ξ (tone r ψ)‖^2),← Real.norm_eq_abs,
    ← Complex.norm_real]
  unfold corr tone
  rw [he]
  refine (norm_sum_le ..).trans ?_
  rw [hits,← sum_boole,Finset.sum_mul,sum_product]
  refine sum_le_sum fun x _ => (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  simp only [show ∀ ψ : AddChar Γ ℂ, conj (ψ (r x)) * ψ (r y) = ψ (r y)*conj (ψ (r x)) from fun _ => mul_comm _ _,full_orth,norm_mul,Complex.norm_conj,h.unit,
    one_mul]
  by_cases hs : r x = r y <;> simp [hs,Ne.symm,Complex.norm_real,abs_of_pos (qp Γ)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def overlap (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) := ‖corr B Ξ Ψ‖ / B.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_le (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) (B : Finset ℂ) :
    overlap B Ξ Ψ ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,h'.unit]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_nonneg (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) : 0 ≤ overlap B Ξ Ψ := by
  unfold overlap; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_energy (h : Phase A₀ Ξ) (r : ℂ → Γ) (B : Finset ℂ) :
    ∑ ψ ∈ active Γ, (q Γ)⁻¹ * overlap B Ξ (tone r ψ)^2 ≤
      ((hits r B B).card:ℝ) / (B.card:ℝ)^2 := by
  have hp := qp Γ
  simp only [overlap,div_pow,← Finset.mul_sum,← Finset.sum_div]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [inv_mul_le_iff₀ hp, mul_comm (q Γ)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)).trans
    (full_energy h r B)

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Family (Δ : ι₀ → Type) [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)] (I : Finset ι₀) :=
  I.sigma fun i => active (Δ i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weight (z : Σ i, AddChar (Δ i) ℂ) := (q (Δ z.1))⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sound (r : ∀ i, ℂ → Δ i) (z : Σ i, AddChar (Δ i) ℂ) := tone (r z.1) z.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_nonneg (z : Σ i, AddChar (Δ i) ℂ) : 0 ≤ weight z :=
  inv_nonneg.mpr (qp _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sound_phase (ha : ∀ i ∈ I, Admits A₀ (res i)) {z} (hz : z ∈ Family Δ I) :
    Phase A₀ (sound res z) := (ha _ (mem_sigma.mp hz).1).phase _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem family_energy (hs : Synthesis P (Family Δ I) weight (sound res) C)
    (hc : 0 ≤ C) (hv : V ⊆ P) :
    ∑ i ∈ I, ∑ ψ ∈ active (Δ i), (q (Δ i))⁻¹ * ‖coef (res i) V ψ‖^2 ≤ C * V.card := by
  have hh := hs.dual (fun _ _ => weight_nonneg _) hc hv (fun _ => 1)
  simp only [Family,sum_sigma,weight,sound,tone,one_mul,norm_one,one_pow,sum_const,nsmul_one] at hh
  exact hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def discrepancy (r : ℂ → Γ) (V U : Finset ℂ) : ℝ :=
  |((hits r V U).card:ℝ) - V.card * U.card / q Γ|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem family_err (hs : Synthesis P (Family Δ I) weight (sound res) C)
    (hc : 0 ≤ C) (hv : V ⊆ P) (hu : U ⊆ P) :
    ∑ i ∈ I, discrepancy (res i) V U ≤ C * P.card := by
  refine (sum_le_sum fun i _ => hits_err (res i) V U).trans ?_
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  have hv' := (family_energy hs hc hv).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv)) hc)
  have hu' := (family_energy hs hc hu).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) hc)
  linarith only [hv',hu']

end Signal
end Erdos89.Rotation

end
end


/- TestRows -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {H₀ : Finset Γ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem saturated (h₀ : 0 ∈ H₀) (hs : ∀ x ∈ H₀, -x ∈ H₀)
    (he : AddSubgroup.closure (H₀ : Set Γ) = ⊤)
    (hn : (n+1) • H₀ ⊆ n • H₀) : n • H₀ = univ := by
  rw [succ_nsmul] at hn
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ AddSubgroup.closure (H₀ : Set Γ) := he.symm ▸ AddSubgroup.mem_top _
  have ht : ∀ y ∈ n • H₀, y+x ∈ n • H₀ ∧ y+(-x) ∈ n • H₀ := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      exact fun y hy => ⟨hn (add_mem_add hy hx), hn (add_mem_add hy (hs x hx))⟩
    | zero => simp
    | add a b _ _ ha hb =>
      intro y hy
      rw [← add_assoc,neg_add,← add_assoc]
      exact ⟨(hb _ (ha _ hy).1).1,(hb _ (ha _ hy).2).2⟩
    | neg a _ ha => simp only [neg_neg]; exact fun y hy => (ha _ hy).symm
  have hz : (0:Γ) ∈ n • H₀ :=
    Finset.nsmul_subset_nsmul_right h₀ (Nat.zero_le n) (by simp)
  simpa using (ht _ hz).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grows_three (h₀ : 0 ∈ H₀) (hs : ∀ x ∈ H₀, -x ∈ H₀)
    (he : AddSubgroup.closure (H₀ : Set Γ) = ⊤)
    (hn : (n+3) • H₀ ≠ univ) :
    (n • H₀).card + H₀.card ≤ ((n+3) • H₀).card := by
  have htt : ¬ ((n+2) • H₀ ⊆ (n+1) • H₀) := by
    intro ht
    have hu := saturated h₀ hs he ht
    apply hn
    exact eq_univ_of_forall fun x => nsmul_subset_nsmul_right h₀
      (show n+1 ≤ n+3 by omega) (by rw [hu]; exact mem_univ x)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp htt
  have hd : Disjoint (n • H₀) (x +ᵥ H₀) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp hy'
    apply hx'
    rw [succ_nsmul]
    simpa only [vadd_eq_add,add_neg_cancel_right] using add_mem_add hy (hs _ hz)
  rw [← card_vadd_finset x H₀,← card_union_of_disjoint hd]
  apply card_le_card
  apply union_subset (nsmul_subset_nsmul_right h₀ (by omega))
  rw [show n+3 = (n+2)+1 from rfl,succ_nsmul]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp hy
  exact add_mem_add hx hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grows (h₀ : 0 ∈ H₀) (hs : ∀ x ∈ H₀, -x ∈ H₀)
    (he : AddSubgroup.closure (H₀ : Set Γ) = ⊤)
    (hn : (3*n) • H₀ ≠ univ) :
    n * H₀.card ≤ ((3*n) • H₀).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ] at hn ⊢
    rw [Nat.succ_mul]
    have hn' : (3*n) • H₀ ≠ univ := by
      intro h
      exact hn (eq_univ_of_forall fun x =>
        nsmul_subset_nsmul_right h₀ (show 3*n ≤ 3*n+3 by omega)
          (by rw [h]; exact mem_univ x))
    exact (Nat.add_le_add_right (ih hn') _).trans (grows_three h₀ hs he hn)

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Rough (Γ : Type) [Fintype Γ] (n : ℕ) :=
  ∀ m : ℕ, m ∣ Fintype.card Γ → 1 < m → n ≤ m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rough.small (hr : Rough Γ n) {H : Finset Γ}
    (he : AddSubgroup.closure (H : Set Γ) ≠ ⊤) : n * H.card ≤ Fintype.card Γ := by
  let L := AddSubgroup.closure (H : Set Γ)
  have hd : L.index ∣ Fintype.card Γ := by simpa using L.index_dvd_card
  have hn := hr _ hd (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨(Nat.pos_of_dvd_of_pos hd Fintype.card_pos).ne', mt AddSubgroup.index_eq_one.mp he⟩)
  let f : ↥H → L := fun x => ⟨x.val, AddSubgroup.subset_closure x.property⟩
  have hi : H.card ≤ Nat.card L := by
    have h := Nat.card_le_card_of_injective f
      (fun a b h' => Subtype.ext (congrArg (fun x : L => x.val) h'))
    simpa using h
  have hm := L.index_mul_card
  rw [Nat.card_eq_fintype_card (α := Γ)] at hm
  exact (Nat.mul_le_mul hn hi).trans_eq hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def arc (ψ : AddChar Γ ℂ) (δ : ℝ) := univ.filter fun x => ‖ψ x - 1‖ ≤ δ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_mem {x : Γ} : x ∈ arc ψ δ ↔ ‖ψ x - 1‖ ≤ δ := by simp [arc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_zero (ψ : AddChar Γ ℂ) (hd : 0 ≤ δ) : (0:Γ) ∈ arc ψ δ := by
  simpa [arc,AddChar.map_zero_eq_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_neg (ψ : AddChar Γ ℂ) (δ : ℝ) : ∀ x ∈ arc ψ δ, -x ∈ arc ψ δ := by
  intro x hx
  rw [arc_mem,AddChar.map_neg_eq_conj,← map_one (conj : ℂ →+* ℂ),← map_sub,Complex.norm_conj]
  exact arc_mem.mp hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_sub (ψ : AddChar Γ ℂ) (x y : Γ) :
    ‖ψ (x-y) - 1‖ = ‖ψ x - ψ y‖ := by
  rw [← one_mul ‖_‖,← ψ.norm_apply y,← norm_mul,mul_sub,
    ← AddChar.map_add_eq_mul,add_sub_cancel,mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_sum (ψ : AddChar Γ ℂ) (δ : ℝ) (m : ℕ) :
    ∀ x ∈ m • arc ψ δ, ‖ψ x-1‖ ≤ m * δ := by
  induction m with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ m ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ b) _).trans ?_
    rw [← arc_sub,add_sub_cancel_right,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih a ha) (arc_mem.mp hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_proper (hp : ψ ≠ 1) (hm : m * δ < 1) : m • arc ψ δ ≠ univ := by
  intro he
  have ho := AddChar.sum_eq_zero_of_ne_one hp
  have hl := arc_sum ψ δ m
  rw [he] at hl
  have hs := (norm_sum_le univ (fun x => ψ x - 1)).trans (sum_le_card_nsmul _ _ _ hl)
  simp [sum_sub_distrib,ho,nsmul_eq_mul] at hs
  exact (not_lt_of_ge hs) (mul_lt_of_lt_one_right (by positivity) hm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_size (hr : Rough Γ n) (hp : ψ ≠ 1) (hd : 0 ≤ δ) (hm : 3 * n * δ < 1) :
    n * (arc ψ δ).card ≤ Fintype.card Γ := by
  by_cases he : AddSubgroup.closure (arc ψ δ : Set Γ) = ⊤
  · exact (grows (arc_zero _ hd) (arc_neg _ _) he
      (arc_proper hp (by push_cast; exact hm))).trans (card_le_univ _)
  exact hr.small he

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pop {α : Type} (r : ℂ → α) (V : Finset ℂ) : ℝ := (V.image r).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_nonneg (r : ℂ → α) (V : Finset ℂ) : 0 ≤ pop r V := Nat.cast_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_pos (r : ℂ → α) (hv : V.Nonempty) : 0 < pop r V :=
  Nat.cast_pos.mpr (card_pos.mpr (hv.image _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_le (r : ℂ → Γ) (V : Finset ℂ) : pop r V ≤ q Γ :=
  Nat.cast_le.mpr (card_le_univ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_surj (hs : V.image r₀ = univ) : pop r₀ V = q Γ := by
  simp only [pop,hs,card_univ,q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_mono (r : ℂ → α) (hs : U ⊆ V) : pop r U ≤ pop r V :=
  Nat.cast_le.mpr (card_le_card (image_mono _ hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_mul (ha : Admits A₀ r₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (hv : ∀ x ∈ V, x ∈ A₀) (hs : B ⊆ U) (he : ∀ x ∈ B, ∀ y ∈ B, r₀ x = r₀ y) :
    (B.card:ℝ) * pop r₀ V ≤ (U+V).card := by
  obtain ⟨W,hw,hi,hf⟩ := exists_subset_injOn_image_eq_of_surjOn (f := r₀) (V : Set ℂ) (V.image r₀)
    (by rw [coe_image]; exact Set.surjOn_image ..)
  have hj : (B+W).card = B.card * W.card := by
    apply card_add_iff.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,t⟩ ⟨hz,ht⟩ (h : x+y=z+t)
    have hl : r₀ x + r₀ y = r₀ z + r₀ t := by
      rw [← ha _ (hu _ (hs hx)) _ (hv _ (hw hy)),h,
        ha _ (hu _ (hs hz)) _ (hv _ (hw ht))]
    rw [he _ hx _ hz] at hl
    have hy' := hi hy ht (add_left_cancel hl)
    exact Prod.ext (add_right_cancel (h.trans (congrArg (z+·) hy'.symm))) hy'
  unfold pop
  rw [← hf,card_image_of_injOn hi,← Nat.cast_mul,← hj]
  exact Nat.cast_le.mpr (card_le_card (add_subset_add hs hw))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pop_upper (ha : Admits A₀ r₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (hv : ∀ x ∈ V, x ∈ A₀) (hn : U.Nonempty)
    (hc : ((U+V).card:ℝ) ≤ C * U.card) :
    pop r₀ V ≤ C * pop r₀ U := by
  have hp := pop_pos r₀ hn
  obtain ⟨B,hb,hh,he⟩ := popular_fiber (f := r₀) (J := U.image r₀)
    (fun x hx => mem_image_of_mem _ hx) hp le_rfl
    (by positivity : (0:ℝ) ≤ U.card/pop r₀ U) (div_mul_cancel₀ _ hp.ne').le
  have hw := (mul_le_mul_of_nonneg_right hh (pop_nonneg r₀ V)).trans
    ((pop_mul ha hu hv hb he).trans hc)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hw
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ) < U.card)
  exact hw.trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_count (V U : Finset ℂ) (p : ℂ → ℂ → Prop) [DecidableRel p] :
    (((V ×ˢ U).filter fun z => p z.1 z.2).card:ℝ) =
      ∑ y ∈ U, ((V.filter fun x => p x y).card:ℝ) := by
  rw [← sum_boole,sum_product,sum_comm]
  simp only [sum_boole]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hits_upper (ha : Admits A₀ r₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (hv : ∀ x ∈ V, x ∈ A₀) (hs : B ⊆ U) (P : Finset ℂ) :
    ((hits r₀ B P).card:ℝ) * pop r₀ V ≤ P.card * ((U+V).card:ℝ) := by
  unfold hits
  rw [pair_count B P (fun x y => r₀ x = r₀ y),Finset.sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => pop_mul ha hu hv ((filter_subset _ B).trans hs) ?_
  exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def near (Ξ : ℂ → ℂ) (B : Finset ℂ) (δ : ℝ) :=
  (B ×ˢ B).filter fun z => ‖Ξ z.1 - Ξ z.2‖ ≤ δ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem arc_fiber (ha : Admits A₀ r₀) (hb : ∀ x ∈ B, x ∈ A₀)
    (he : B.image r₀ = univ) (hr : Rough Γ n)
    (hp : ψ ≠ 1) (hd : 0 ≤ δ) (hm : 3*n*δ < 1) (y : ℂ) :
    (n:ℝ) * (B.filter fun x => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ).card ≤
      (B+B).card := by
  let L := B.filter fun x => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ
  have hq := qp Γ
  have h : (L.card:ℝ) ≤ ((arc ψ δ).card:ℝ) * ((B+B).card / q Γ) := by
    refine count_by (f := fun x => r₀ x - r₀ y) (I := arc ψ δ) ?_ le_rfl (by positivity) ?_
    · intro x hx
      rw [arc_mem,arc_sub]
      exact (mem_filter.mp hx).2
    intro U hu hi
    rw [le_div_iff₀ hq,← pop_surj he]
    exact pop_mul ha hb hb (hu.trans (filter_subset ..))
      fun x hx z hz => sub_left_inj.mp (hi _ hx _ hz)
  have ht : (n:ℝ) * (arc ψ δ).card ≤ q Γ := by
    unfold q; exact_mod_cast arc_size hr hp hd hm
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (mul_div_cancel₀ _ hq.ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem near_le (ha : Admits A₀ r₀) (hb : ∀ x ∈ B, x ∈ A₀)
    (he : B.image r₀ = univ) (hr : Rough Γ n)
    (hp : ψ ≠ 1) (hd : 0 ≤ δ) (hm : 3*n*δ < 1) :
    (n:ℝ) * (near (tone r₀ ψ) B δ).card ≤ B.card * ((B+B).card:ℝ) := by
  unfold near
  rw [pair_count B B (fun x y => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ),Finset.mul_sum,
    ← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => arc_fiber ha hb he hr hp hd hm y

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_boundary (h : Phase A₀ Ξ) (hu : U ⊆ V) :
    ‖(∑ x ∈ V, Ξ x) - ∑ x ∈ U, Ξ x‖ ≤ (V.card:ℝ) - U.card := by
  rw [← eq_sub_of_add_eq (sum_sdiff (f := Ξ) hu)]
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem phase_move (h : Phase A₀ Ξ) (hb : ∀ x ∈ B, x ∈ A₀) (hu : 0 ∈ U)
    (hy : y ∈ U) (hy' : y ∈ A₀) :
    ‖Ξ y - 1‖ * ‖∑ x ∈ B, Ξ x‖ ≤ 2 * (((B+U).card:ℝ) - B.card) := by
  have h₀ : B ⊆ B+U := fun x hx => by simpa using add_mem_add hx hu
  let T := B.image (fun x => y+x)
  have hi : Set.InjOn (fun x => y+x) (B : Set ℂ) := fun _ _ _ _ h => add_left_cancel h
  have ht : T ⊆ B+U :=
    image_subset_iff.mpr fun x hx => by rw [add_comm B]; exact Finset.add_mem_add hy hx
  have hm : Ξ y * (∑ x ∈ B, Ξ x) = ∑ x ∈ T, Ξ x := by
    rw [Finset.mul_sum,sum_image hi]
    exact sum_congr rfl fun x hx => (h.add y hy' x (hb x hx)).symm
  rw [← norm_mul,sub_mul,hm,one_mul,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x ∈ B+U, Ξ x) _).trans ?_
  rw [norm_sub_rev (∑ x ∈ T, _)]
  refine add_le_add ?_ (sum_boundary h h₀)
  simpa only [T,card_image_of_injOn hi] using sum_boundary h ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem close_motion (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : 0 ∈ U) (hy : y ∈ U) (hy' : y ∈ A₀) :
    ‖Ξ y - Ψ y‖ * ‖corr B Ξ Ψ‖ ≤ 2 * (((B+U).card:ℝ) - B.card) := by
  have he : ‖Ξ y - Ψ y‖ = ‖Ξ y * conj (Ψ y) - 1‖ := by
    rw [← mul_one ‖_‖,← h'.unit y,← Complex.norm_conj (Ψ y),← norm_mul,sub_mul,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,h'.unit,one_pow,Complex.ofReal_one]
  rw [he,corr]
  exact phase_move (B:=B) (U:=U) (y:=y) (Ξ:=fun z => Ξ z * conj (Ψ z))
    (h.pairs h') hb hu hy hy'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Smooth (B U : Finset ℂ) (n : ℕ) :=
  16*(n:ℝ)^2 * (((B+U).card:ℝ) - B.card) ≤ B.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Smooth.compare (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) :
    ((B+U).card:ℝ) ≤ 2 * B.card := by
  unfold Smooth at hs
  by_cases hh : (B.card:ℝ) ≤ (B+U).card
  · have h : (1:ℝ) ≤ 16*(n:ℝ)^2 := by nlinarith
    linarith only [hs, le_mul_of_one_le_left (sub_nonneg.mpr hh) h]
  linarith only [hh,Nat.cast_nonneg (α := ℝ) B.card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem close_on (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ))
    (hb : ∀ x ∈ B, x ∈ A₀) (hb' : B.Nonempty)
    (hu : 0 ∈ U) (hu' : ∀ x ∈ U, x ∈ A₀)
    (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hc : 1 ≤ n * overlap B Ξ Ψ) (hy : y ∈ U) :
    ‖Ξ y - Ψ y‖ ≤ 1 / (8*n) := by
  have hp : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hb')
  have ht : (0:ℝ) < n := by linarith
  unfold overlap at hc
  rw [← mul_div_assoc,le_div_iff₀ hp,one_mul] at hc
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  unfold Smooth at hs
  linarith only [hs,mul_le_mul_of_nonneg_left
    (close_motion h h' hb hu hy (hu' _ hy)) (by positivity : (0:ℝ) ≤ 8*(n:ℝ)^2),
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ ‖Ξ y - Ψ y‖ * (8*n))]

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def off {α : Type} (r : ℂ → α) (U : Finset ℂ) :=
  (hits r U U).filter fun z => z.1 ≠ z.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Chips (r : ∀ i, ℂ → Δ i) (I : Finset ι₀) (U : Finset ℂ) (d : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ((I.filter fun i => r i x = r i y).card:ℝ) ≤ d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chips.mono (h : Chips res I U d) {I' : Finset ι₀} (hi : I' ⊆ I)
    (hv : V ⊆ U) : Chips res I' V d := by
  intro x hx y hy he
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))).trans
    (h _ (hv hx) _ (hv hy) he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem off_diag (r : ℂ → α) (U : Finset ℂ) :
    ((hits r U U).card:ℝ) = (off r U).card + (U.card:ℝ) := by
  have he : ((hits r U U).filter fun z => z.1 = z.2) = U.diag := by
    ext ⟨x,y⟩
    simp only [hits,mem_filter,mem_product,mem_diag]
    grind
  have h := card_filter_add_card_filter_not (s := hits r U U) (fun z => z.1 = z.2)
  rw [he,diag_card,add_comm] at h
  exact_mod_cast h.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pay_off (r : ℂ → α) (hu : U.Nonempty)
    (hp : 2 * pop r U ≤ U.card) :
    (pop r U)⁻¹ ≤ 2 * (off r U).card / (U.card:ℝ)^2 := by
  have hm : (U.card:ℝ)^2 ≤ pop r U * (hits r U U).card := by
    unfold pop hits
    exact_mod_cast comparisons_cs (S := U) (B := U.image r) (f := r)
      (fun _ h => mem_image_of_mem _ h)
  rw [off_diag] at hm
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) _),inv_mul_le_iff₀ (pop_pos r hu)]
  linarith only [hm,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg U.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chips.total (h : Chips res I U d) (hd : 0 ≤ d)
    (he : ∀ i ∈ I, off (res i) U ⊆ E) :
    ∑ i ∈ I, ((off (res i) U).card:ℝ) ≤ E.card * d := by
  have hb : ∀ i ∈ I, off (res i) U = E.filter fun z => z ∈ off (res i) U := by
    exact fun i hi => (filter_mem_eq_inter ..).trans (inter_eq_right.mpr (he _ hi)) |>.symm
  rw [sum_congr rfl (fun i hi => congrArg (fun W : Finset Segment => (W.card:ℝ)) (hb i hi)),← nsmul_eq_mul,← sum_const]
  simp_rw [← sum_boole (fun z => z ∈ off _ U) E]
  rw [sum_comm]
  simp_rw [sum_boole]
  refine sum_le_sum fun z _ => ?_
  by_cases hh : z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2
  · refine (Nat.cast_le.mpr (card_le_card ?_)).trans (h _ hh.1 _ hh.2.1 hh.2.2)
    simp only [off,hits,subset_iff,mem_filter,mem_product]; tauto
  have hz : (I.filter fun i => z ∈ off (res i) U) = ∅ := by
    ext i; simp only [off,hits,mem_filter,mem_product,notMem_empty]; tauto
  simpa [hz] using hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chips.pay (h : Chips res I U d) (hd : 0 ≤ d) (hu : U.Nonempty)
    (hp : ∀ i ∈ I, 2 * pop (res i) U ≤ U.card)
    (he : ∀ i ∈ I, off (res i) U ⊆ E) :
    ∑ i ∈ I, (pop (res i) U)⁻¹ ≤ 2 * (E.card:ℝ) * d / (U.card:ℝ)^2 := by
  refine (sum_le_sum fun i hi => pay_off _ hu (hp _ hi)).trans ?_
  rw [← Finset.sum_div,← Finset.mul_sum,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.total hd he) (by norm_num))
    (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chips.fee (h : Chips res I U d) (hd : 0 ≤ d) (hu : U.Nonempty)
    (hp : ∀ i ∈ I, 2 * pop (res i) U ≤ U.card) :
    ∑ i ∈ I, (pop (res i) U)⁻¹ ≤ 2*d := by
  refine (h.pay hd hu hp (E := U ×ˢ U) fun i _ =>
    (filter_subset ..).trans (filter_subset ..)).trans ?_
  rw [card_product,Nat.cast_mul]
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  exact le_of_eq (by ring)

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Fourth (r : ℂ → Γ) (B : Finset ℂ) (Ξ : ℂ → ℂ) :=
  ∑ ψ ∈ active Γ, (q Γ)⁻¹ * overlap B Ξ (tone r ψ)^4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Close (r : ℂ → Γ) (B : Finset ℂ) (Ξ : ℂ → ℂ) (n : ℕ) :=
  ∃ ψ ∈ active Γ, 1 ≤ n * overlap B Ξ (tone r ψ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem second_small (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (he : U.image r₀ = univ) (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) :
    ∑ ψ ∈ active Γ, (q Γ)⁻¹ * overlap B Ξ (tone r₀ ψ)^2 ≤
      2 * (pop r₀ U)⁻¹ := by
  have ht := hits_upper ha hb hu (show B ⊆ B from Subset.rfl) B
  have hp : 0 < pop r₀ U := (pop_surj he).symm ▸ qp Γ
  refine (overlap_energy h _ _).trans (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
  apply le_of_mul_le_mul_right _ hp
  refine ht.trans ((mul_le_mul_of_nonneg_left (hs.compare hn) (Nat.cast_nonneg B.card)).trans_eq ?_)
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fourth_small (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (he : U.image r₀ = univ) (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) :
    Fourth r₀ B Ξ ≤ 2 * (pop r₀ U)⁻¹ := by
  refine le_trans ?_ (second_small h ha hb hu he hs hn)
  exact sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (overlap_nonneg ..) (overlap_le h (ha.phase ψ) B) (by norm_num))
    (inv_nonneg.mpr (qp _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fourth_far (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hu : ∀ x ∈ U, x ∈ A₀)
    (he : U.image r₀ = univ) (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ))
    (hf : ¬ Close r₀ B Ξ n) :
    (n:ℝ) * Fourth r₀ B Ξ ≤ 2 * (pop r₀ U)⁻¹ := by
  refine le_trans ?_ (second_small h ha hb hu he hs hn)
  unfold Fourth
  rw [Finset.mul_sum]
  refine sum_le_sum fun ψ hψ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (qp _).le)
  have hh : (n:ℝ)*overlap B Ξ (tone r₀ ψ) ≤ 1 := le_of_not_ge (fun t => hf ⟨ψ,hψ,t⟩)
  rw [show (4:ℕ) = 1 + 3 from rfl,pow_add,pow_one,← mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg (overlap_nonneg ..) _) hh).trans
    (pow_le_pow_of_le_one (overlap_nonneg ..) (overlap_le h (ha.phase ψ) B) (by norm_num))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Close.off_near (h : Phase A₀ Ξ) (ha : Admits A₀ r₀)
    (hb : ∀ x ∈ B, x ∈ A₀) (hb' : B.Nonempty)
    (hz : 0 ∈ U) (hu : ∀ x ∈ U, x ∈ A₀)
    (hs : Smooth B U n) (hn : 1 ≤ (n:ℝ)) (hc : Close r₀ B Ξ n) :
    off r₀ U ⊆ near Ξ U (1 / (4*n)) := by
  obtain ⟨ψ,_,hψ⟩ := hc
  rintro ⟨x,y⟩ hxy
  obtain ⟨hh,hxy'⟩ := mem_filter.mp (mem_filter.mp hxy).1
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  refine mem_filter.mpr ⟨hh,?_⟩
  have hc' {z} (hz' : z ∈ U) := close_on hs hn hb hb' hz hu h (ha.phase ψ) hψ hz'
  change x ∈ U at hx
  change y ∈ U at hy
  change ‖Ξ x - Ξ y‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tone r₀ ψ x) _).trans ?_
  have he : tone r₀ ψ x = tone r₀ ψ y := congrArg ψ hxy'
  rw [norm_sub_rev (tone _ _ x)]
  have ht := hc' hy
  rw [← he] at ht
  exact (add_le_add (hc' hx) ht).trans_eq (by ring)

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Erdos89.Additive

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

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}

variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}

structure Good (A : AddSubgroup ℂ) (r : ∀ i, ℂ → Δ i) (I : Finset ι₀)
    (B U : Finset ℂ) (n : ℕ) (K d : ℝ) : Prop where
  adm : ∀ i ∈ I, Admits A (r i)
  rough : ∀ i ∈ I, Rough (Δ i) n
  large : 1 ≤ (n:ℝ)
  pos : 0 ≤ d
  full : ∀ i ∈ I, U.image (r i) = univ
  many : ∀ i ∈ I, 2 * pop (r i) U ≤ U.card
  pay : Chips r I U d
  zero : 0 ∈ U
  inU : ∀ x ∈ U, x ∈ A
  inB : ∀ x ∈ B, x ∈ A
  ne : B.Nonempty
  smooth : Smooth B U n
  small : ((U+U).card:ℝ) ≤ K * U.card

variable {z₀ : Σ i, AddChar (Δ i) ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Good.close (h : Good A₀ res I B U n K d)
    (hz : z₀ ∈ Family Δ I) {J : Finset ι₀} (hj : J ⊆ I)
    (hc : ∀ i ∈ J, Close (res i) B (sound res z₀) n) :
    (n:ℝ) * (∑ i ∈ J, Fourth (res i) B (sound res z₀)) ≤ 4*K*d := by
  have hφ := sound_phase h.adm hz
  have hu : U.Nonempty := ⟨0,h.zero⟩
  have hn : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one h.large
  let E := near (sound res z₀) U (1 / (4*n))
  have hp := (h.pay.mono hj (Subset.refl U)).pay h.pos hu (fun _ hi => h.many _ (hj hi))
    (E := E) fun i hi => Close.off_near hφ (h.adm i (hj hi)) h.inB h.ne h.zero h.inU
      h.smooth h.large (hc i hi)
  obtain ⟨hi,hψ⟩ := mem_sigma.mp hz
  have he : (n:ℝ) * E.card ≤ U.card * ((U+U).card:ℝ) :=
    near_le (h.adm _ hi) h.inU (h.full _ hi) (h.rough _ hi) (mem_erase.mp hψ).1
      (by positivity) (by rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith)
  have he' : (n:ℝ)*E.card ≤ K*(U.card:ℝ)^2 :=
    (he.trans (mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg U.card))).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    fourth_small hφ (h.adm i (hj hi)) h.inB h.inU (h.full _ (hj hi)) h.smooth h.large) hn.le).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    hn.le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) _)]
  linarith only [mul_le_mul_of_nonneg_right he' h.pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Good.tested (h : Good A₀ res I B U n K d) :
    Tested B (Family Δ I) weight (sound res) 4 (4*(K+1)*d / n) := by
  intro z hz
  have hn := lt_of_lt_of_le zero_lt_one h.large
  have hφ := sound_phase h.adm hz
  have hfee := h.pay.fee h.pos ⟨0,h.zero⟩ h.many
  let f i := Fourth (res i) B (sound res z)
  let p i := Close (res i) B (sound res z) n
  have hfar : (n:ℝ) * (∑ i ∈ I with ¬ p i, f i) ≤ 4*d := by
    rw [Finset.mul_sum]
    refine (sum_le_sum fun i hi => fourth_far hφ (h.adm _ (mem_filter.mp hi).1) h.inB h.inU
      (h.full _ (mem_filter.mp hi).1) h.smooth h.large (mem_filter.mp hi).2).trans ?_
    rw [← Finset.mul_sum]
    have hle := sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬p i) I)
      (f := fun i => (pop (res i) U)⁻¹) (fun _ _ _ => inv_nonneg.mpr (pop_nonneg ..))
    linarith only [hle.trans hfee]
  have hclose := h.close hz (filter_subset p I) (fun _ hi => (mem_filter.mp hi).2)
  unfold Family
  rw [sum_sigma]
  change ∑ i ∈ I, f i ≤ _
  rw [le_div_iff₀ hn,mul_comm,← sum_filter_add_sum_filter_not I p,mul_add]
  linarith only [hfar,show (n:ℝ) * (∑ i ∈ I with p i, f i) ≤ 4*K*d from hclose]

end Signal
end Erdos89.Rotation

end
end
