import Mathlib
import Conjectures.Erdos.P89.RelationBounds

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- RayBox -/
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Steps
variable (s₀ : Steps F β M Z) {o : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bound {x : 𝓞 F.K} (hx : s₀.Fits x)
    {y : ι → 𝓞 F.K} (hy : y ∈ sized F M a) (σ : F.K →+* ℂ) :
    ‖emb σ (s₀.eval y)‖ ≤ exp (2*(Fintype.card ι:ℝ)+a) * ‖emb σ x‖ := by
  rw [eval, map_sum]
  calc
    _ ≤ ∑ _ : ι, exp a * (2 * ‖emb σ x‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i _
      rw [map_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_sized.mp hy i σ) (norm_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hx i σ) (exp_pos _).le)
    _ = 2*(Fintype.card ι:ℝ) * exp a * ‖emb σ x‖ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [exp_add]
      gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def radius (x : 𝓞 F.K) (a : ℝ) (σ : F.K →+* ℂ) := exp a * ‖emb σ x‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem radius_pos {x : 𝓞 F.K} (hx : x ≠ 0) (a : ℝ) (σ : F.K →+* ℂ) :
    0 < radius x a σ := by
  have hn : emb σ x ≠ 0 := by
    intro he
    have h := σ.injective (show σ (x:F.K) = σ 0 by rw [map_zero]; exact he)
    exact hx (Subtype.ext h)
  exact mul_pos (exp_pos _) (norm_pos_iff.mpr hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem radius_conj (x : 𝓞 F.K) (a : ℝ)
    (h : ∀ z, τ z = conj (σ z)) : radius x a σ = radius x a τ := by
  simp [radius, emb, h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem radius_prod (x : 𝓞 F.K) (a : ℝ) :
    ∏ σ, radius x a σ = exp (F.degree * a) * (Ideal.absNorm (principal x):ℝ) := by
  simp only [radius, prod_mul_distrib, prod_const, card_univ, Embeddings.card, ← exp_nat_mul,
    StableField.degree, integral_norm]

end Steps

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def IntegralHold (F : StableField) (I : Ideal (𝓞 F.K)) (T : ℝ)
    (R₀ : (F.K →+* ℂ) → ℝ) (v : ℂ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ ∃ x ∈ I,
    inc F x = m*v ∧ ∀ σ, ‖emb σ x‖ ≤ R₀ σ

variable {I₀ : Ideal (𝓞 F.K)} {R₀ : (F.K →+* ℂ) → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem IntegralHold.mem (h : IntegralHold F I₀ T R₀ v) : v ∈ F.K := by
  obtain ⟨m,hm,_,x,_,hx,_⟩ := h
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show v = inc F x / m by rw [hx]; exact (mul_div_cancel_left₀ v hn).symm]
  exact F.K.div_mem (show inc F x ∈ F.K from (x:F.K).property) (natCast_mem F.K m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem IntegralHold.bound (h : IntegralHold F I₀ T R₀ v) (hv : v ∈ F.K) (σ : F.K →+* ℂ) :
    ‖σ ⟨v,hv⟩‖ ≤ R₀ σ := by
  obtain ⟨m,hm,_,x,_,hx,hb⟩ := h
  have he : (x:F.K) = m*(⟨v,hv⟩:F.K) := by
    apply Subtype.ext
    simp; exact hx
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  specialize hb σ
  change ‖σ (x:F.K)‖ ≤ _ at hb
  rw [he, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem IntegralHold.clear (h : IntegralHold F I₀ T R₀ v) (hv : v ∈ F.K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ) ≤ exp T ∧
      m*(⟨v,hv⟩:F.K) ∈ (I₀ : FractionalIdeal (𝓞 F.K)⁰ F.K) := by
  obtain ⟨m,hm,hu,x,hi,hx,_⟩ := h
  refine ⟨m,hm,hu,(FractionalIdeal.mem_coeIdeal _).mpr ⟨x,hi,?_⟩⟩
  apply Subtype.ext
  simp; exact hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral_box (hn : I₀ ≠ ⊥) (hp : ∀ σ, 0 < R₀ σ)
    (hr : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R₀ σ = R₀ τ)
    (hd : log |(NumberField.discr F.K:ℝ)| ≤ T)
    (hv : ∏ σ, R₀ σ ≤ (P.card:ℝ) * exp T * Ideal.absNorm I₀)
    (hu : u ≠ 0) (h : ∀ z ∈ P, IntegralHold F I₀ T R₀ (u*(z-t))) :
    Nonempty (BoxData P F T) := by
  have hx : ∀ z ∈ P, IntegralHold F I₀ T R₀ (u*z + -(u*t)) := by
    intro z hz; rw [← sub_eq_add_neg, ← mul_sub]; exact h z hz
  refine ⟨⟨⟨u, -(u*t), hu, fun z hz => (hx z hz).mem⟩, I₀, FractionalIdeal.coeIdeal_ne_zero.mpr hn,
    R₀, hp, hr, hd, ?_, fun z hz => (hx z hz).bound _, fun z hz => (hx z hz).clear _⟩⟩
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  exact hv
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

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Good (x : ℂ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧
    ∃ y ∈ sized F M a, value F β y = m*x ∧ p₀.project (cast F y) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem to_long (hy : p₀.project (cast F x₀) = 0) :
    Long M Z (p₀.liftInt x₀) := by
  rw [← long_cast F, lift_cast]
  exact hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem value_lift (y : ι → 𝓞 F.K) :
    value F β (p₀.liftInt y) = (p₀.factor:ℂ) * value F β y := by
  unfold value
  rw [lift_cast, move]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def amp (s₀ : Steps F β M Z) := s₀.u * (p₀.factor:ℂ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem amp_ne (s₀ : Steps F β M Z) : p₀.amp s₀ ≠ 0 :=
  mul_ne_zero s₀.nz (fun h => p₀.nonzero (Subtype.ext h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem good_hold (s₀ : Steps F β M Z)
    {δ₀ : 𝓞 F.K} (hf : s₀.Fits δ₀) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hT : a ≤ T) (h : p₀.Good x) :
    IntegralHold F (lattice F β M Z s₀.u) T
      (Steps.radius δ₀ (2*(Fintype.card ι:ℝ)+reducedPrice (Fintype.card ι) a Z))
      (p₀.amp s₀*x) := by
  obtain ⟨m,hm,hu,y,hy,hv,hp⟩ := h
  have hl := p₀.to_long hp
  refine ⟨m,hm,hu.trans (exp_le_exp.mpr hT),_,s₀.eval_mem hl,?_,
    s₀.bound hf (p₀.lift_bound ha hZ hy)⟩
  rw [s₀.eval_inc hl, value_lift, hv, amp]
  ring

end Pivot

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rayInput (F : StableField) (r : ℕ) (H a Z : ℝ) :=
  rounding F r (F.degree * H) (reducedPrice r a Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rayPrice (F : StableField) (r k : ℕ) (H b a Z : ℝ) :=
  F.degree * (2*r+reducedPrice r a Z) + volumePrice F r k H b (rayInput F r H a Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ray_volume {o : ι} (p : Chart P ι) (p₀ : Project.Model F p.β p.M a Z)
    (s₀ : Steps F p.β p.M Z) (h : Ray F p.β p.M a Z o) (ho : o ∉ short p.M Z)
    (hs : Source P U F H b) (hp : Additive.Small P k)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (ht : (Fintype.card ι:ℝ)*F.degree+1 ≤ exp (reducedPrice (Fintype.card ι) a Z)) :
    ∃ x : 𝓞 F.K, s₀.Fits x ∧ x ≠ 0 ∧ lattice F p.β p.M Z s₀.u ≠ ⊥ ∧
      ∏ σ, Steps.radius x (2*(Fintype.card ι:ℝ)+reducedPrice (Fintype.card ι) a Z) σ ≤
        exp (rayPrice F (Fintype.card ι) k H b a Z) * P.card *
          Ideal.absNorm (lattice F p.β p.M Z s₀.u) := by
  obtain ⟨x,hx,hl,hf⟩ := s₀.choose_large ht
  have hn := hf.nz ho (p.proper.positive o) (p.proper.nonzero o)
  refine ⟨_,hf,hn,lattice_ne (s₀.eval_mem hl) hn,?_⟩
  obtain ⟨B₀,_⟩ := hs.generates.frame hs.unit hs.height
  have hi := p₀.index h hl (s₀.eval_inc hl) hn ha hZ hx B₀
  have hi' : (Ideal.absNorm (principal (s₀.eval x)):ℝ) ≤
      (Ideal.absNorm (lattice F p.β p.M Z s₀.u):ℝ) *
        (values F p.β p.M (rayInput F (Fintype.card ι) H a Z)).card := by
    unfold rayInput; exact_mod_cast hi
  have hn' : 0 ≤ rayInput F (Fintype.card ι) H a Z := by
    unfold rayInput rounding reducedPrice pivotPrice
    positivity
  rw [Steps.radius_prod, rayPrice, exp_add]
  refine (mul_le_mul_of_nonneg_left (hi'.trans
    (mul_le_mul_of_nonneg_left (hs.value_count p hp hH hb hn') (by positivity))) (exp_pos _).le).trans ?_
  exact le_of_eq (by ring)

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ray_box {o : ι} (p : Chart P ι) (p₀ : Project.Model F p.β p.M a Z)
    (h : Ray F p.β p.M a Z o) (ho : o ∉ short p.M Z)
    (hs : Source P U F H b) (hp : Additive.Small P k)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (ht : (Fintype.card ι:ℝ)*F.degree+1 ≤ exp (reducedPrice (Fintype.card ι) a Z))
    (hd : frameCost F (F.degree*H) ≤ T) (hT : a ≤ T)
    (hq : exp (rayPrice F (Fintype.card ι) k H b a Z) * P.card ≤ Q.card * exp T)
    (hg : ∀ z ∈ Q, p₀.Good (z-t)) :
    Nonempty (BoxData Q F T) := by
  obtain ⟨s₀⟩ := h.steps (p.proper.nonzero o)
  obtain ⟨x,hf,hx,hn,hv⟩ := ray_volume p p₀ s₀ h ho hs hp hH hb ha hZ ht
  exact integral_box hn (Steps.radius_pos hx _) (fun _ _ => Steps.radius_conj x _)
    (hs.discr.trans hd) (hv.trans (mul_le_mul_of_nonneg_right hq (by positivity)))
    (p₀.amp_ne s₀) (fun z hz => p₀.good_hold s₀ hf ha hZ hT (hg z hz))

end Project
end Erdos89.Rotation

end
end


/- CommonInteger -/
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def integer (F : StableField) (x : ι → ℤ) : ι → 𝓞 F.K := fun i => x i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ints (F : StableField) (x : ι → ℤ) : ι → F.K := fun i => x i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_integer (F : StableField) (x : ι → ℤ) : cast F (integer F x) = ints F x := by
  ext i
  simp [cast, integer, ints]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integer_value (F : StableField) (β : ι → ℂ) (x : ι → ℤ) :
    value F β (integer F x) = form β x := by
  simp [value_eq, form, integer]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integer_size {x : ι → ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i) (ht : H ≤ exp a) :
    integer F x ∈ sized F M a := by
  apply mem_sized.mpr
  intro i σ
  simpa [integer] using (h i).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_add (F : StableField) (x y : ι → 𝓞 F.K) : cast F (x+y) = cast F x + cast F y := by
  ext i; simp [cast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_sub (F : StableField) (x y : ι → 𝓞 F.K) : cast F (x-y) = cast F x - cast F y := by
  ext i; simp [cast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_mul (F : StableField) (c : 𝓞 F.K) (x : ι → 𝓞 F.K) :
    cast F (c • x) = (c:F.K) • cast F x := by
  ext i; simp [cast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_nat (F : StableField) (m : ℕ) (x : ι → 𝓞 F.K) :
    cast F ((m:𝓞 F.K) • x) = (m:F.K) • cast F x := by
  rw [cast_mul]; simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_mono {x : ι → 𝓞 F.K} (h : x ∈ sized F M a) (he : a ≤ b) : x ∈ sized F M b :=
  mem_sized.mpr fun i σ => (mem_sized.mp h i σ).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (Nat.cast_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_mul {x : ι → 𝓞 F.K} {c : 𝓞 F.K}
    (hc : c ∈ Lattice.box F.K (exp a)) (h : x ∈ sized F M b) :
    c • x ∈ sized F M (a+b) := by
  apply mem_sized.mpr
  intro i σ
  rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, exp_add, mul_assoc]
  exact mul_le_mul (mem_box.mp hc σ) (mem_sized.mp h i σ) (norm_nonneg _) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_nat {x : ι → 𝓞 F.K}
    (hm : (m:ℝ) ≤ exp a) (h : x ∈ sized F M b) :
    (m:𝓞 F.K) • x ∈ sized F M (a+b) :=
  size_mul (mem_box.mpr fun σ => by simpa using hm) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem two_exp (a : ℝ) : exp a + exp a ≤ exp (a+1) := by
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_add {x y : ι → 𝓞 F.K} (hx : x ∈ sized F M a) (hy : y ∈ sized F M a) :
    x+y ∈ sized F M (a+1) := by
  apply mem_sized.mpr
  intro i σ
  rw [Pi.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (mem_sized.mp hx i σ) (mem_sized.mp hy i σ)).trans ?_)
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (two_exp _) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_sub {x y : ι → 𝓞 F.K} (hx : x ∈ sized F M a) (hy : y ∈ sized F M a) :
    x-y ∈ sized F M (a+1) := by
  apply mem_sized.mpr
  intro i σ
  rw [Pi.sub_apply, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (mem_sized.mp hx i σ) (mem_sized.mp hy i σ)).trans ?_)
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (two_exp _) (Nat.cast_nonneg _)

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Express (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) (s : ℂ) :=
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧ ∃ x ∈ sized F M a, value F β x = m*s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_sub (hu : Limited F u a) (hv : Limited F v b) :
    Limited F (u-v) (a+b+1) := by
  obtain ⟨m,hm,hM,hu⟩ := hu
  obtain ⟨n,hn,hN,hv⟩ := hv
  have he : (m*n:ℝ) ≤ exp (a+b) := by rw [exp_add]; gcongr
  refine ⟨m*n,mul_pos hm hn,?_,?_⟩
  · rw [Nat.cast_mul]
    exact he.trans (exp_le_exp.mpr (by linarith))
  · rw [Nat.cast_mul, show (m:ℂ)*n*(u-v) = n*(m*u)-m*(n*v) by ring]
    refine ((whole_scale hu n).sub (whole_scale hv m)).mono (le_trans ?_ (two_exp _))
    rw [exp_add, mul_comm (n:ℝ)]
    gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_data (h : Limited F u a) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp a ∧
      ∃ c ∈ Lattice.box F.K (exp a), inc F c = m*u := by
  obtain ⟨m,hm,hM,hu⟩ := h
  exact ⟨m,hm,hM,(whole_box ..).mp hu⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Express.mono (h : Express F β M a v) (he : a ≤ b) : Express F β M b v := by
  obtain ⟨m,hm,hM,x,hx,h⟩ := h
  exact ⟨m,hm,hM.trans (exp_le_exp.mpr he),_,size_mono hx he,h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Express.mul (hu : Limited F u a) (h : Express F β M b v) :
    Express F β M (a+b) (u*v) := by
  obtain ⟨m,hm,hM,c,hc,he⟩ := limited_data hu
  obtain ⟨n,hn,hN,x,hx,h⟩ := h
  refine ⟨m*n,mul_pos hm hn,by rw [Nat.cast_mul, exp_add]; gcongr,_,size_mul hc hx,?_⟩
  rw [value_mul, he, h, Nat.cast_mul]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Express.sub (h : Express F β M a u) (h' : Express F β M b v) :
    Express F β M (a+b+1) (u-v) := by
  obtain ⟨m,hm,hM,x,hx,h⟩ := h
  obtain ⟨n,hn,hN,y,hy,h'⟩ := h'
  have he : (m*n:ℝ) ≤ exp (a+b) := by rw [exp_add]; gcongr
  have hx' := size_nat hN hx
  rw [add_comm] at hx'
  refine ⟨m*n,mul_pos hm hn,?_,_,size_sub hx' (size_nat hM hy),?_⟩
  · rw [Nat.cast_mul]
    exact he.trans (exp_le_exp.mpr (by linarith))
  rw [value_sub, value_mul, value_mul, h, h', map_natCast, map_natCast, Nat.cast_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem express_form {x : ι → ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i)
    (ht : H ≤ exp a) (ha : 0 ≤ a) : Express F β M a (form β x) := by
  refine ⟨1,one_pos,by simpa using one_le_exp ha,_,integer_size h ht,?_⟩
  rw [integer_value, Nat.cast_one, one_mul]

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Rep (β : ι → ℂ) (M : ι → ℕ) (s v : ℂ) :=
  ∃ x : ι → ℤ, (∀ i, |(x i:ℝ)| ≤ 4*M i) ∧ v = s + form β x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Witness (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (H : ℝ) (s t u : ℂ) :=
  Limited F u H ∧ ∃ v, Rep β M s v ∧ Rep β M t (u*v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Twin (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (H : ℝ) (s t : ℂ) :=
  ∃ u w, u ≠ w ∧ Witness F β M H s t u ∧ Witness F β M H s t w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Witness.offset (h : Witness F β M H z t u) :
    Express F β M (H+9) (u*z-t) := by
  obtain ⟨hu,v,⟨x,hx,hv⟩,y,hy,he⟩ := h
  have h4 : (4:ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
  have ex : Express F β M 4 (form β x) := express_form hx h4 (by norm_num)
  have ey : Express F β M 4 (form β y) := express_form hy h4 (by norm_num)
  have hn := ey.sub (ex.mul hu)
  rw [show u*z-t = form β y-u*form β x by rw [hv, mul_add] at he; linear_combination he]
  exact hn.mono (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def initialCost (F : StableField) (H : ℝ) :=
  (F.degree+1)*(H+H+1) + (H+9+(H+9)+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def shiftCost (F : StableField) (H : ℝ) :=
  H + initialCost F H + (H+9) + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Twin.solve (h : Twin F β M H z t) :
    Express F β M (shiftCost F H) z ∧ Express F β M (shiftCost F H) t := by
  obtain ⟨u,w,hn,hu,hw⟩ := h
  have he : Express F β M (initialCost F H) z := by
    have he := (hu.offset.sub hw.offset).mul
      (limited_inverse (limited_sub hu.1 hw.1) (sub_ne_zero.mpr hn))
    rw [show u*z-t-(w*z-t) = (u-w)*z by ring, inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)] at he
    exact he
  have hp := limited_lower hu.1
  refine ⟨he.mono (by unfold shiftCost; linarith),?_⟩
  have ht := (he.mul hu.1).sub hu.offset
  rwa [sub_sub_cancel] at ht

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

structure Shift (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (h : ℝ) (z : ℂ) where
  m : ℕ
  pos : 0 < m
  small : (m:ℝ) ≤ exp h
  vec : ι → 𝓞 F.K
  size : vec ∈ sized F M h
  eqn : value F β vec = m*z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Express.shift (h₀ : Express F β M h z) : Shift F β M h z := Classical.choice (by
  obtain ⟨m,hm,hM,x,hx,he⟩ := h₀
  exact ⟨⟨m,hm,hM,x,hx,he⟩⟩)

namespace Shift

variable (q : Shift F β M h z) {x₀ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def plus (x : ι → ℤ) := q.vec + (q.m:𝓞 F.K) • integer F x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem value_plus (x : ι → ℤ) : value F β (q.plus x) = q.m*(z + form β x) := by
  rw [plus, value_add, value_mul, q.eqn, map_natCast, integer_value, mul_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_plus (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4 * M i) : q.plus x₀ ∈ sized F M (h+5) := by
  have hx' : integer F x₀ ∈ sized F M 4 :=
    integer_size hx (by linarith [add_one_le_exp 4])
  rw [show h+5=h+4+1 by ring]
  exact size_add (size_mono q.size (by linarith)) (size_nat q.small hx')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_plus (x : ι → ℤ) :
    cast F (q.plus x) = cast F q.vec + (q.m:F.K) • ints F x := by
  rw [plus, cast_add, cast_nat, cast_integer]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nz : (q.m:F.K) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def center (p₀ : Model F β M a Z) :=
  (q.m:F.K)⁻¹ • p₀.project (cast F q.vec)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem project_plus (p₀ : Model F β M a Z) (x : ι → ℤ) :
    p₀.project (cast F (q.plus x)) =
      (q.m:F.K) • (q.center p₀ + p₀.project (ints F x)) := by
  rw [cast_plus, map_add, map_smul, smul_add, center, smul_inv_smul₀ q.nz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem good (p₀ : Model F β M a Z) (ha : h+5 ≤ a)
    (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4 * M i)
    (he : q.center p₀ + p₀.project (ints F x₀) = 0) : p₀.Good (z + form β x₀) := by
  refine ⟨q.m,q.pos,q.small.trans (exp_le_exp.mpr (by linarith)),_,
    size_mono (q.size_plus hx) ha,q.value_plus _,?_⟩
  rw [q.project_plus, he, smul_zero]

end Shift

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lift_equation {x y : ι → 𝓞 F.K}
    (hu : Limited F u H) (hx : x ∈ sized F M b) (hy : y ∈ sized F M b)
    (ha : H+b+1 ≤ a) (he : value F β y = u*value F β x) :
    cast F y - pick F u • cast F x ∈ space F β M a := by
  obtain ⟨m,hm,hM,c,hc,ec⟩ := limited_data hu
  have hh : (m:𝓞 F.K) • y - c • x ∈ rels F β M a := by
    refine ⟨size_mono (size_sub (size_nat hM hy) (size_mul hc hx)) ha,?_⟩
    rw [value_sub, value_mul, value_mul, map_natCast, ec, he, mul_assoc, sub_self]
  have hn := rels_mem hh
  have hc' : (c:F.K) = (m:F.K) * pick F u := by
    apply Subtype.ext
    rw [Subfield.coe_mul, pick_spec hu.mem]
    simpa using (show ((c:F.K):ℂ) = m*u from ec)
  rw [cast_sub, cast_nat, cast_mul, hc', mul_smul, ← smul_sub] at hn
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hm.ne' : (m:F.K) ≠ 0)).mp hn

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ y₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem equal_project (hx : x₀ ∈ sized F M b) (hy : y₀ ∈ sized F M b)
    (ha : b+1 ≤ a) (he : value F β y₀ = value F β x₀) :
    p₀.project (cast F y₀) = p₀.project (cast F x₀) := by
  have hh : y₀ - x₀ ∈ rels F β M a :=
    ⟨size_mono (size_sub hy hx) ha, by rw [value_sub, he, sub_self]⟩
  have hn := LinearMap.mem_ker.mp (p₀.vanish (rels_mem hh))
  rwa [cast_sub, map_sub, sub_eq_zero] at hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem project_eqn (hu : Limited F u H) (hx : x₀ ∈ sized F M b) (hy : y₀ ∈ sized F M b)
    (ha : H+b+1 ≤ a) (he : value F β y₀ = u*value F β x₀) :
    p₀.project (cast F y₀) = pick F u • p₀.project (cast F x₀) := by
  have hn := LinearMap.mem_ker.mp (p₀.vanish (lift_equation hu hx hy ha he))
  rwa [map_sub, map_smul, sub_eq_zero] at hn

end Pivot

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

namespace Shift

variable (q : Shift F β M h z) (q' : Shift F β M h t)
    (p₀ : Model F β M a Z) {x₀ y₀ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def point (x : ι → ℤ) := q.center p₀ + p₀.project (ints F x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def both (x : ι → ℤ) := (q'.m:𝓞 F.K) • q.plus x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem both_size (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) :
    q.both q' x₀ ∈ sized F M (h+(h+5)) := size_nat q'.small (q.size_plus hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem both_project (x : ι → ℤ) :
    p₀.project (cast F (q.both q' x)) = (q'.m*q.m:F.K) • q.point p₀ x := by
  rw [both, cast_nat, map_smul, q.project_plus, mul_smul]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem both_value (x : ι → ℤ) :
    value F β (q.both q' x) = (q'.m*q.m:ℂ)*(z+form β x) := by
  rw [both, value_mul, map_natCast, q.value_plus, mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem equivariant (hu : Limited F u H) (ha : H+(h+(h+5))+1 ≤ a)
    (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) (hy : ∀ i, |(y₀ i:ℝ)| ≤ 4*M i)
    (he : u*(z+form β x₀) = t+form β y₀) :
    q'.point p₀ y₀ = pick F u • q.point p₀ x₀ := by
  have hv : value F β (q'.both q y₀) = u * value F β (q.both q' x₀) := by
    rw [both_value, both_value, ← he]; ring
  have hp := p₀.project_eqn hu (q.both_size q' hx) (q'.both_size q hy) ha hv
  rw [both_project, both_project, mul_comm (q.m:F.K), smul_comm (pick F u)] at hp
  exact (smul_right_inj (mul_ne_zero q'.nz q.nz)).mp hp

end Shift

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def projPrice (F : StableField) (r : ℕ) (a Z : ℝ) :=
  F.degree * (reducedPrice r a Z + Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Clears (F : StableField) (n : ℕ) (u : ℂ) :=
  ∃ x : 𝓞 F.K, (x:F.K) = n*pick F u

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

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def coord (x : ι → 𝓞 F.K) := mask (𝓞 F.K) (short M Z) (p₀.liftInt x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coord_eq (x : ι → 𝓞 F.K) (i : ι) :
    (p₀.coord x i:F.K) = p₀.project (cast F x) i := by
  change cast F (p₀.coord x) i = _
  rw [coord, clip_cast, lift_cast]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coord_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z)
    (hx : x₀ ∈ sized F M a) (i : ι) :
    p₀.coord x₀ i ∈ Lattice.box F.K (exp (reducedPrice (Fintype.card ι) a Z+Z)) :=
  mem_box.mpr fun σ => short_bound (p₀.lift_bound ha hZ hx) σ i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clear_projection (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hx : x₀ ∈ sized F M a)
    {v₀ : ι → F.K} (hv : p₀.project (cast F x₀) = v₀) (hn : v₀ ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp (projPrice F (Fintype.card ι) a Z) ∧
      ∀ (u : ℂ) (y : ι → 𝓞 F.K), p₀.project (cast F y) = pick F u • v₀ → Clears F n u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hne : p₀.coord x₀ i ≠ 0 := by
    intro h
    apply hi
    rw [← hv, ← coord_eq, h]
    rfl
  have hh := p₀.coord_bound ha hZ hx i
  have h1 : 1 ≤ exp (reducedPrice (Fintype.card ι) a Z + Z) := by
    apply one_le_exp
    unfold reducedPrice pivotPrice; positivity
  obtain ⟨c,_,hc⟩ := cofactor hh h1 hne
  refine ⟨_,norm_pos hne,?_,?_⟩
  · rw [projPrice, exp_nat_mul]
    exact principal_bound hh
  intro u y hy
  refine ⟨p₀.coord y i*c,?_⟩
  have he : (p₀.coord y i:F.K) = pick F u * (p₀.coord x₀ i:F.K) := by
    rw [coord_eq, hy, coord_eq, hv]
    rfl
  have hc' := congrArg (fun x : 𝓞 F.K => (x:F.K)) hc
  simp at hc' he ⊢
  have he' : algebraMap (𝓞 F.K) F.K (p₀.coord y i) =
      pick F u * algebraMap (𝓞 F.K) F.K (p₀.coord x₀ i) := he
  rw [he', mul_assoc, hc', mul_comm]

end Pivot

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

namespace Shift
variable (q : Shift F β M h z) (q' : Shift F β M h t)
    (p₀ : Model F β M a Z) {x₀ y₀ : ι → ℤ} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Has (v₀ : ι → F.K) (v : ℂ) :=
  ∃ x : ι → ℤ, (∀ i, |(x i:ℝ)| ≤ 4*M i) ∧
    v = z+form β x ∧ q.point p₀ x = v₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem partners (hu : Limited F u H) (ha : H+(h+(h+5))+1 ≤ a)
    (hv : q.Has p₀ v₀ v) (ht : Rep β M t (u*v)) :
    q'.Has p₀ (pick F u • v₀) (u*v) := by
  obtain ⟨x,hx,rfl,rfl⟩ := hv
  obtain ⟨y,hy,he⟩ := ht
  exact ⟨y,hy,he,q.equivariant q' p₀ hu ha hx hy he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem common_integer (ha : 0 ≤ a) (hZ : 0 ≤ Z) (hh : h+(h+5) ≤ a)
    (hn : v₀ ≠ 0) (hv : q.Has p₀ v₀ v) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp (projPrice F (Fintype.card ι) a Z) ∧
      ∀ u w, q'.Has p₀ (pick F u • v₀) w → Clears F n u := by
  obtain ⟨x,hx,_,rfl⟩ := hv
  obtain ⟨n,hp,hN,he⟩ := p₀.clear_projection ha hZ
    (size_mono (q.both_size q' hx) hh) (q.both_project q' p₀ x)
    (smul_ne_zero (mul_ne_zero q'.nz q.nz) hn)
  refine ⟨n,hp,hN,?_⟩
  rintro u _ ⟨y,_,_,hy⟩
  apply he u (q'.both q y)
  rw [both_project, hy, mul_comm (q.m:F.K), smul_comm (pick F u)]

end Shift

end Project
end Erdos89.Rotation

end
end


/- ClassOverlap -/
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rect (M : ι → ℕ) (j : ℕ) := sides (fun i => j * M i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_mem {f : ι → ℤ} :
    f ∈ rect M j ↔ ∀ i, |(f i:ℝ)| ≤ (j:ℝ)*M i := by
  rw [rect, mem_sides]
  simp only [interval, mem_Icc, ← abs_le]
  exact forall_congr' fun i => by norm_cast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_sub {f g : ι → ℤ} (hf : f ∈ rect M i) (hg : g ∈ rect M j) :
    f-g ∈ rect M (i+j) := by
  apply rect_mem.mpr
  intro l
  rw [Pi.sub_apply, Int.cast_sub, Nat.cast_add, add_mul]
  exact (abs_sub _ _).trans (add_le_add (rect_mem.mp hf l) (rect_mem.mp hg l))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_add {f g : ι → ℤ} (hf : f ∈ rect M i) (hg : g ∈ rect M j) :
    f+g ∈ rect M (i+j) := by
  apply rect_mem.mpr
  intro l
  rw [Pi.add_apply, Int.cast_add, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (rect_mem.mp hf l) (rect_mem.mp hg l))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_mono (h : i ≤ j) : rect M i ⊆ rect M j :=
  fun _ hx => rect_mem.mpr fun l => (rect_mem.mp hx l).trans (by gcongr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_four {f : ι → ℤ} : f ∈ rect M 4 ↔ ∀ i, |(f i:ℝ)| ≤ 4*M i := by
  simpa using (rect_mem (f := f) (M := M) (j := 4))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_size (h : 0 < j) :
    (rect M j).card ≤ j^Fintype.card ι * (sides M).card := by
  rw [rect, card_sides, card_sides, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod fun i _ => ?_
  rw [mul_add, mul_one, mul_left_comm j 2]
  exact Nat.add_le_add_left h _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rect_bound (h : Proper B β M) (hj : 0 < j) :
    ((rect M j).card:ℝ) ≤ exp ((j:ℝ)*Fintype.card ι) * B.card := by
  have he := rect_size (M := M) hj
  rw [h.size] at he
  apply (Nat.cast_le.mpr he : ((rect M j).card:ℝ) ≤ ↑(j^Fintype.card ι * B.card)).trans
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (j:ℝ), exp_nat_mul]
  gcongr
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ints_sub (F : StableField) (x y : ι → ℤ) :
    ints F (x-y) = ints F x - ints F y := by ext i; simp [ints]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ints_add (F : StableField) (x y : ι → ℤ) :
    ints F (x+y) = ints F x + ints F y := by ext i; simp [ints]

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

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tag (x : ι → ℤ) := p₀.project (ints F x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tags := (rect M 4).image p₀.tag
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pieces := ((rect M 8).filter (fun x => p₀.tag x = 0)).image (form β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_sub (x y : ι → ℤ) : p₀.tag (x-y) = p₀.tag x - p₀.tag y := by
  rw [tag, ints_sub, map_sub]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_add (x y : ι → ℤ) : p₀.tag (x+y) = p₀.tag x + p₀.tag y := by
  rw [tag, ints_add, map_add]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_consistent (ha : 21 ≤ a) {x y : ι → ℤ}
    (hx : x ∈ rect M 20) (hy : y ∈ rect M 20) (he : form β x = form β y) :
    p₀.tag x = p₀.tag y := by
  have ht : ((20:ℕ):ℝ) ≤ exp 20 := by norm_num; linarith [add_one_le_exp 20]
  have hh := p₀.equal_project (integer_size (rect_mem.mp hy) ht)
    (integer_size (rect_mem.mp hx) ht) (by linarith) (by rw [integer_value,integer_value,he])
  rwa [cast_integer, cast_integer] at hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tags_mem {x : ι → ℤ} (hx : x ∈ rect M 4) :
    p₀.tag x ∈ p₀.tags := mem_image_of_mem _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem representative :
    ∃ f : (ι → F.K) → (ι → ℤ), ∀ z ∈ p₀.tags, f z ∈ rect M 4 ∧ p₀.tag (f z) = z := by
  have h : ∀ z ∈ p₀.tags, ∃ x ∈ rect M 4, p₀.tag x = z := fun z hz => mem_image.mp hz
  choose! f hf using h
  exact ⟨f,hf⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_mem {x y : ι → ℤ} (hx : x ∈ rect M 4) (hy : y ∈ rect M 4)
    (he : p₀.tag x = p₀.tag y) :
    form β x - form β y ∈ p₀.pieces := by
  rw [← form_sub]
  have hx' : x-y ∈ rect M 8 := by simpa only [Nat.reduceAdd] using rect_sub hx hy
  unfold pieces
  apply mem_image_of_mem
  exact mem_filter.mpr ⟨hx', by rw [tag_sub,he,sub_self]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_zero : 0 ∈ p₀.pieces := by
  have hx : (0:ι → ℤ) ∈ rect M 4 := rect_four.mpr fun i => by simp
  simpa using p₀.piece_mem hx hx rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_diff (hv : v ∈ p₀.pieces - p₀.pieces) :
    ∃ x ∈ rect M 16, p₀.tag x = 0 ∧ form β x = v := by
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_sub.mp hv
  unfold pieces at hu hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,hf⟩ := mem_filter.mp hy
  have hx' : x-y ∈ rect M 16 := by simpa only [Nat.reduceAdd] using rect_sub hx hy
  exact ⟨x-y,hx',by rw [tag_sub,he,hf,sub_self], form_sub β x y⟩

end Pivot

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

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_lower (hp : Proper B β M) :
    B.card ≤ p₀.tags.card * p₀.pieces.card := by
  obtain ⟨f,hf⟩ := p₀.representative
  rw [← card_product]
  apply card_le_card_of_surjOn (fun d : (ι → F.K) × ℂ => form β (f d.1) + d.2)
  intro b hb
  have hb' : b ∈ (sides M).image (form β) := by rw [hp.image]; exact hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
  have hx' : x ∈ rect M 4 := rect_mono (i := 1) (by decide) (by simpa [rect] using hx)
  have ht := p₀.tags_mem hx'
  obtain ⟨he,hs⟩ := hf _ ht
  exact ⟨(p₀.tag x,form β x-form β (f (p₀.tag x))),
    mem_product.mpr ⟨ht,p₀.piece_mem hx' he hs.symm⟩, add_sub_cancel ..⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_upper (ha : 21 ≤ a) :
    p₀.tags.card * (p₀.pieces-p₀.pieces).card ≤ (rect M 20).card := by
  obtain ⟨f,hf⟩ := p₀.representative
  let g : (ι → F.K) × ℂ → ℂ := fun x => form β (f x.1) + x.2
  let S := p₀.tags ×ˢ (p₀.pieces-p₀.pieces)
  have he : ∀ x ∈ S, ∃ y ∈ rect M 20, p₀.tag y = x.1 ∧ form β y = g x := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    obtain ⟨hx,ht⟩ := hf _ hx
    obtain ⟨y,hy,hu,hv⟩ := p₀.piece_diff hy
    refine ⟨f x.1 + y,by simpa only [Nat.reduceAdd] using rect_add hx hy,?_,?_⟩
    · rw [tag_add,ht,hu,add_zero]
    · rw [form_add,hv]
  rw [← card_product]
  refine (card_le_card_of_injOn (s := S) (t := (rect M 20).image (form β)) g ?_ ?_).trans card_image_le
  · intro x hx
    obtain ⟨y,hy,_,he⟩ := he x hx
    exact mem_image.mpr ⟨y,hy,he⟩
  intro x hx y hy hxy
  obtain ⟨l,hl,ht,hu⟩ := he x hx
  obtain ⟨r,hr,ht',hv⟩ := he y hy
  have h : x.1 = y.1 := ht.symm.trans
    ((p₀.tag_consistent ha hl hr (hu.trans (hxy.trans hv.symm))).trans ht')
  unfold g at hxy
  rw [h] at hxy
  exact Prod.ext h (add_left_cancel hxy)

end Pivot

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

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pieces_sub :
    p₀.pieces ⊆ p₀.pieces-p₀.pieces := by
  intro x hx
  exact mem_sub.mpr ⟨_,hx,0,p₀.piece_zero,sub_zero x⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_bound (ha : 21 ≤ a) (hp : Proper B β M) :
    (p₀.tags.card:ℝ) * (p₀.pieces-p₀.pieces).card ≤
      exp (20*(Fintype.card ι:ℝ)) * B.card := by
  have hi : (p₀.tags.card:ℝ) * (p₀.pieces-p₀.pieces).card ≤ (rect M 20).card :=
    by exact_mod_cast p₀.piece_upper ha
  exact hi.trans (by simpa using rect_bound hp (show 0 < 20 by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_small (ha : 21 ≤ a) (hp : Proper B β M) :
    Additive.Small p₀.pieces (20*Fintype.card ι+1) := by
  refine ⟨by omega,⟨_,p₀.piece_zero⟩,?_⟩
  have hn : (0:ℝ) < p₀.tags.card := by
    have ht : (0:ι → ℤ) ∈ rect M 4 := rect_four.mpr fun i => by simp
    exact_mod_cast card_pos.mpr ⟨_,p₀.tags_mem ht⟩
  have hl : (B.card:ℝ) ≤ p₀.tags.card * (p₀.pieces.card:ℝ) := by
    exact_mod_cast p₀.piece_lower hp
  apply le_of_mul_le_mul_left _ hn
  refine (p₀.piece_bound ha hp).trans ?_
  rw [mul_left_comm (p₀.tags.card:ℝ)]
  push_cast
  gcongr
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem piece_run {o : ι} (ho : o ∉ short M Z) (hp : Proper B β M) :
    Run (region p₀.pieces 1) (M o) := by
  refine ⟨β o,hp.nonzero o,?_⟩
  intro i
  rw [region, one_nsmul]
  apply p₀.pieces_sub
  let x : ι → ℤ := Pi.single o (i.val:ℤ)
  have hx : x ∈ rect M 8 := by
    apply rect_mono (i := 1) (by decide)
    rw [rect, mem_sides]
    intro j
    simp only [interval, mem_Icc, x, Pi.single_apply, one_mul]
    split
    · subst j; omega
    · omega
  have hz : p₀.tag x = 0 := by
    apply p₀.project_long
    apply (mask_zero _).mpr
    intro j hj
    have hne : j ≠ o := by rintro rfl; contradiction
    simp [ints,x,hne]
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,by simp [x,form_single]⟩

end Pivot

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

namespace Shift
variable (q : Shift F β M h z) (q' : Shift F β M h t)
    (p₀ : Model F β M a Z) {x₀ y₀ : ι → ℤ} {v₀ : ι → F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sub_piece (hu : q.Has p₀ v₀ u) (hv : q.Has p₀ v₀ v) : u-v ∈ p₀.pieces := by
  obtain ⟨x,hx,rfl,h⟩ := hu
  obtain ⟨y,hy,rfl,h'⟩ := hv
  rw [add_sub_add_left_eq_sub]
  exact p₀.piece_mem (rect_four.mpr hx) (rect_four.mpr hy)
    (add_left_cancel (h.trans h'.symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap {o : ι} (ho : o ∉ short M Z) (hp : Proper B β M)
    (ha : 21 ≤ a) (hl : h+(h+5)+H+1 ≤ a)
    (hu : Limited F u H) (hn : u ≠ 0)
    (hc : 10 ≤ C) (hm : exp (C/4) ≤ M o) (hs : ¬Limited F u C)
    (hv : ∀ v ∈ V, q.Has p₀ v₀ v ∧ Rep β M t (u*v))
    (ht : Shift F β M h t) :
    (V.card:ℝ) ≤ exp (7*(20*(Fintype.card ι:ℝ)+1)-C/4)*p₀.pieces.card := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp; positivity
  have hy : ∀ v ∈ V, ht.Has p₀ (pick F u • v₀) (u*v) := fun v h =>
    q.partners ht p₀ hu (by linarith) (hv v h).1 (hv v h).2
  let f := fun v : ℂ => v-x
  have h1 : V.image f ⊆ p₀.pieces := by
    intro y h
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h
    exact q.sub_piece p₀ (hv v hv').1 (hv _ hx).1
  have h2 : ∀ y ∈ V.image f, u*y + 0 ∈ p₀.pieces := by
    intro y h
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h
    rw [add_zero, show f v=v-x from rfl, mul_sub]
    exact ht.sub_piece p₀ (hy v hv') (hy x hx)
  have hh := Rotation.overlap (p₀.piece_small ha hp) (p₀.piece_run ho hp)
    h1 h2 hu.mem hn hc hm hs
  have hf : Function.Injective f := fun _ _ e => sub_left_inj.mp e
  rw [card_image_of_injective _ hf] at hh
  norm_num at hh
  exact hh

end Shift

end Project
end Erdos89.Rotation

end
end
