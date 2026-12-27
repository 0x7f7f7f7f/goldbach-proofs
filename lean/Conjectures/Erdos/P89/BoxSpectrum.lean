import Mathlib
import Conjectures.Erdos.P89.BandInduction

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- BoxSpectrum -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem floor_error (q : ℚ) : ‖(q:ℂ) - ↑⌊q⌋‖ ≤ 1 := by
  rw [show (q:ℂ) - ↑⌊q⌋ = ↑(q - ↑⌊q⌋ : ℚ) by push_cast; rfl, Complex.norm_ratCast]
  exact_mod_cast (abs_le.mpr ⟨by linarith [Int.floor_le q],
    by linarith [Int.lt_floor_add_one q]⟩ : |q - ↑⌊q⌋| ≤ 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rounded (B₁ : Frame F a) (hv : v₀ ≠ 0) (hb : v₀ ∈ Lattice.box F.K H)
    (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (F.degree * exp a * H), v₀ ∣ x₀ - y₀ := by
  let q := B₁.basis.repr ((x₀:F.K) / (v₀:F.K))
  let y := ∑ i : Idx F, (⌊q i⌋ : 𝓞 F.K) * B₁.v i
  refine ⟨x₀ - v₀ * y, mem_box.mpr fun σ => ?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
  have hn : (v₀:F.K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hv
  have hq : ∑ i, (q i:ℂ) * emb σ (B₁.v i) = emb σ x₀ / emb σ v₀ := by
    have hr (x : ℚ) : σ (algebraMap ℚ F.K x) = ↑x := by
      simpa only [Rat.cast_id, RingHom.comp_apply] using map_ratCast (σ.comp (algebraMap ℚ F.K)) x
    have h := congrArg σ (B₁.basis.sum_repr ((x₀:F.K) / (v₀:F.K)))
    simp only [map_sum, Algebra.smul_def, map_mul, map_div₀, ← B₁.agrees, hr] at h
    exact h
  have hy : emb σ (x₀ - v₀*y) =
      (∑ i, ((q i:ℂ) - ↑⌊q i⌋) * emb σ (B₁.v i)) * emb σ v₀ := by
    simp only [y,map_sub,map_mul,map_sum,map_intCast,sub_mul,sum_sub_distrib,hq]
    rw [div_mul_cancel₀ _ (show emb σ v₀ ≠ 0 from (map_ne_zero σ).mpr hn)]
    ring
  rw [hy,norm_mul]
  refine mul_le_mul ?_ (mem_box.mp hb σ) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ : Idx F, exp a)
  · apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact (mul_le_mul (floor_error _) (mem_box.mp (B₁.size i) σ)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le
  · simp [Idx]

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

structure Span (F : StableField) (M₀ Λ : ℝ) : Prop where
  min : 100 ≤ M₀
  disc : delta F.K ≤ M₀
  dim : (F.degree:ℝ) ≤ M₀
  wide : 10000*M₀^4 ≤ Λ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reach (F : StableField) (Λ : ℝ) := exp (stretch F Λ / 4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dim_one (F : StableField) : 1 ≤ (F.degree:ℝ) := by
  exact_mod_cast (show 1 ≤ F.degree from F.degree_pos)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stretch_dim (F : StableField) (Λ : ℝ) : stretch F Λ * F.degree = Λ :=
  div_mul_cancel₀ Λ (Nat.cast_ne_zero.mpr F.degree_pos.ne')

namespace Span

variable (env : Span F M₀ Λ)
include env

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pos : 0 < M₀ := by linarith [env.min]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem long : 10000*M₀^3 ≤ stretch F Λ := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr F.degree_pos)).mpr
  exact (mul_le_mul_of_nonneg_left env.dim (by have := env.pos; positivity :
    0 ≤ 10000*M₀^3)).trans (by linarith only [env.wide])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem square : 10000*M₀^2 ≤ stretch F Λ := by
  nlinarith [mul_nonneg (sq_nonneg M₀) (show 0 ≤ M₀-1 by linarith [env.min]),env.long]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem enough : 10000*M₀ ≤ stretch F Λ := by nlinarith [env.square,env.min]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem covered : 10000*M₀^2 ≤ Λ := by
  nlinarith [env.square,stretch_dim F Λ,dim_one F,env.enough,env.pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large : 1000000 ≤ Λ := by nlinarith [env.covered,env.min]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_reps (hi : I ≠ 0) (hl : logN I ≤ Λ/8) (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (reach F Λ), x₀ - y₀ ∈ I := by
  let r := stretch F Λ
  have ds : deg F.K = (F.degree:ℝ) := rfl
  have hs : logN I + delta F.K/2 + 2*deg F.K ≤
      ∑ w : InfinitePlace F.K, (w.mult:ℝ)*(r/6) := by
    rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
    change _ ≤ deg F.K*(stretch F Λ/6)
    rw [ds]
    nlinarith [env.dim, env.disc, env.covered, env.min, stretch_dim F Λ]
  obtain ⟨v,hv,hv',h⟩ := small_point hi _ hs
  obtain ⟨B⟩ := PrimeMass.frame env.disc
  obtain ⟨y,hy,hd⟩ := rounded B hv' ((mem_box (R := exp (r/6))).mpr
    (fun σ => h (InfinitePlace.mk σ))) x₀
  refine ⟨y,mem_box.mpr fun σ => (mem_box.mp hy σ).trans ?_, Ideal.mem_of_dvd _ hd hv⟩
  calc
    _ ≤ exp M₀ * exp (PrimeMass.height F M₀) * exp (r/6) := by
      gcongr
      linarith [env.dim, add_one_le_exp M₀]
    _ ≤ reach F Λ := by
      rw [← exp_add,← exp_add,reach,exp_le_exp]
      unfold r PrimeMass.height
      nlinarith [env.min,env.dim,env.square]

end Span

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Frequency (F : StableField) := AddChar (𝓞 F.K) ℂ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def periodic (I : Ideal (𝓞 F.K)) (χ : Frequency F) : Prop := ∀ x ∈ I, χ x = 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def extend (I₀ : NZ F.K) (χ : AddChar (Residues I₀) ℂ) : Frequency F :=
  χ.compAddMonoidHom (Ideal.Quotient.mk I₀.val).toAddMonoidHom

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spectrum (I₀ : NZ F.K) : Finset (Frequency F) :=
  univ.image (extend I₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def wave (χ : Frequency F) (z : ℂ) := χ (reprZ F z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nz (I₀ : NZ F.K) : I₀.val ≠ 0 := nonZeroDivisors.ne_zero I₀.property

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem periodic.mono (h : periodic I χ) (hk : J ≤ I) : periodic J χ :=
  fun x hx => h x (hk hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem periodic.sup (h : periodic I χ) (h' : periodic J χ) : periodic (I ⊔ J) χ := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [AddChar.map_add_eq_mul,h a ha,h' b hb,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem periodic.eq (h : periodic I χ) (hv : v₀ - w₀ ∈ I) : χ v₀ = χ w₀ := by
  calc
    _ = χ (v₀ - w₀ + w₀) := by rw [sub_add_cancel]
    _ = _ := by rw [AddChar.map_add_eq_mul,h _ hv,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ext_apply (I₀ : NZ F.K) (f : AddChar (Residues I₀) ℂ) (v : 𝓞 F.K) :
    extend I₀ f v = f (Ideal.Quotient.mk I₀.val v) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ext_inj (I₀ : NZ F.K) : Function.Injective (extend I₀) := by
  intro f g h
  apply AddChar.ext
  intro x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun t : Frequency F => t v) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_spectrum : χ ∈ spectrum I₀ ↔ periodic I₀.val χ := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    intro x hx
    rw [ext_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]
  · intro h
    let ρ := Ideal.Quotient.mk I₀.val
    let s := Function.invFun ρ
    have hs (x : Residues I₀) : ρ (s x) = x :=
      Function.rightInverse_invFun Ideal.Quotient.mk_surjective x
    have e (v : 𝓞 F.K) : χ (s (ρ v)) = χ v :=
      h.eq (Ideal.Quotient.eq.mp (hs _))
    let f : AddChar (Residues I₀) ℂ :=
      { toFun := fun z => χ (s z)
        map_zero_eq_one' := by rw [← map_zero ρ,e,AddChar.map_zero_eq_one]
        map_add_eq_mul' := by
          intro a b
          conv_lhs => rw [← hs a,← hs b,← map_add,e,AddChar.map_add_eq_mul] }
    exact mem_image.mpr ⟨f,mem_univ _,AddChar.ext _ _ e⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spectrum_size (I₀ : NZ F.K) : ((spectrum I₀).card:ℝ) = sizeI I₀ := by
  rw [spectrum,card_image_of_injective _ (ext_inj _),card_univ,
    AddChar.card_eq,residues_card]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spectrum_phase (h : χ ∈ spectrum I₀) : Phase (integral F) (wave χ) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact (admits_residue I₀).phase f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fourier (I₀ : NZ F.K) (v w : 𝓞 F.K) :
    ∑ χ ∈ spectrum I₀, χ v * conj (χ w) =
      if v - w ∈ I₀.val then (sizeI I₀:ℂ) else 0 := by
  rw [spectrum,sum_image (ext_inj _).injOn]
  simp only [ext_apply]
  rw [full_orth,res_q,Ideal.Quotient.eq]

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Short (Λ : ℝ) (χ : Frequency F) : Prop :=
  ∃ I₀ : NZ F.K, logN I₀.val ≤ Λ/16 ∧ χ ∈ spectrum I₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Short.phase (h : Short Λ χ) : Phase (integral F) (wave χ) := by
  obtain ⟨_,_,hm⟩ := h
  exact spectrum_phase hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem periodic.div (h : periodic I χ) (h' : periodic J ψ) :
    periodic (I*J) (χ/ψ) := by
  intro x hx
  rw [AddChar.div_apply,h _ (Ideal.mul_le_left hx),
    h' _ (J.neg_mem (Ideal.mul_le_right hx)),mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem periodic.mul (h : periodic I χ) (h' : periodic J ψ) :
    periodic (I*J) (χ*ψ) := by
  intro x hx
  rw [AddChar.mul_apply,h _ (Ideal.mul_le_left hx),
    h' _ (Ideal.mul_le_right hx),mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem at_eval (χ : Frequency F) (x : 𝓞 F.K) : wave χ (F.evalC x) = χ x := by
  rw [wave,rep_eval]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eval_in (F : StableField) (x : 𝓞 F.K) : F.evalC x ∈ integral F := ⟨x,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sub_wave (h : Phase (integral F) (wave ψ)) (χ : Frequency F) (x : ℂ) :
    wave (χ/ψ) x = wave χ x * conj (wave ψ x) := by
  have hm := h.neg (eval_in F (reprZ F x))
  rw [← map_neg, at_eval, at_eval] at hm
  exact congrArg (fun z => χ (reprZ F x)*z) hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem far {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {f : AddChar Γ ℂ} (hf : f ≠ 1) :
    ∃ x, 1 ≤ ‖f x - 1‖ := by
  by_contra! h
  have hh := (norm_sum_le (univ : Finset Γ) (fun x => f x - 1)).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x))
  simpa [sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one hf] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Short.apart (env : Span F M₀ Λ) (h : Short Λ χ) (h' : Short Λ ψ) (hne : χ ≠ ψ) :
    Phase (integral F) (wave (χ/ψ)) ∧
    ∃ z ∈ Lattice.box F.K (reach F Λ), 1 ≤ ‖wave (χ/ψ) (F.evalC z) - 1‖ := by
  obtain ⟨I,hi,hm⟩ := h
  obtain ⟨J,hj,hn⟩ := h'
  have hc : χ/ψ ∈ spectrum (I*J) :=
    mem_spectrum.mpr ((mem_spectrum.mp hm).div (mem_spectrum.mp hn))
  refine ⟨spectrum_phase hc,?_⟩
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  have hfn : f ≠ 1 := by
    intro h
    apply hne
    apply div_eq_one.mp
    rw [← hf,h]
    exact AddChar.ext _ _ (fun x => rfl)
  obtain ⟨x,hx⟩ := far hfn
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs : logN (I*J).val ≤ Λ/8 := by
    change logN (I.val*J.val) ≤ _
    rw [logN_mul (nz I) (nz J)]
    linarith
  obtain ⟨z,hz,hz'⟩ := env.small_reps (nz (I*J)) hs v
  refine ⟨z,hz,?_⟩
  rw [at_eval,← (mem_spectrum.mp hc).eq hz',← hf,ext_apply]
  exact hx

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cube (F : StableField) (H : ℝ) := (Lattice.box F.K H).image F.evalC

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_cube : x ∈ cube F H ↔ Whole F x H := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨(show IsIntegral ℤ (v:F.K) from v.property).map F.K.subtype.toIntAlgHom, v,rfl, mem_box.mp hv⟩
  · intro h
    exact mem_image.mpr ⟨_,reprZ_box h,eval_rep (whole_in h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cube_zero (F : StableField) (h : 0 ≤ H) : 0 ∈ cube F H := by
  exact mem_image.mpr ⟨0,mem_box.mpr (by simpa),map_zero _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cube_in : ∀ x ∈ cube F H, x ∈ integral F :=
  fun _ hx => whole_in (mem_cube.mp hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cube_card (F : StableField) (h : 0 ≤ H) :
    ((cube F H).card:ℝ) ≤ (2*H+1)^F.degree := by
  rw [cube,card_image_of_injective _ F.evalC_injective]
  exact card_box _ h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_cube {J : ℝ} (h : U ⊆ cube F H) (hn : (n:ℝ) * H ≤ J) :
    n • U ⊆ cube F J :=
  fun _ hx => mem_cube.mpr ((Whole.nsmul (fun _ hu => mem_cube.mp (h hu)) hx).mono hn)

namespace Span

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bill (M₀ Λ : ℝ) := exp (Λ + 2*M₀^2)

variable (env : Span F M₀ Λ)
include env

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rpos : 1000000 ≤ stretch F Λ := by linarith [env.enough,env.min]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem basis_card (h : P ⊆ cube F (radius F M₀ Λ)) :
    (P.card:ℝ) ≤ bill M₀ Λ := by
  have hh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  apply (cube_card F hh).trans
  have hc : 2*radius F M₀ Λ + 1 ≤ exp (2*M₀+stretch F Λ) := by
    rw [radius,show 2*M₀+stretch F Λ = M₀ + (M₀+stretch F Λ) by ring, exp_add M₀ (M₀+stretch F Λ)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp M₀,env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,bill,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shift_card (h : P ⊆ cube F (radius F M₀ Λ)) (hb : B ⊆ cube F (exp (stretch F Λ))) :
    ((P - (16*F.degree) • B).card:ℝ) ≤ exp (Λ+3*M₀^2) := by
  let r := stretch F Λ
  have eh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  have eb : exp r * (16 * (F.degree:ℝ)) ≤ radius F M₀ Λ := by
    rw [radius,add_comm,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hh := add_one_le_exp (M₀/2)
    rw [show M₀ = M₀/2 + M₀/2 by ring,exp_add]
    nlinarith [env.min,env.dim]
  have hi : P - (16*F.degree) • B ⊆ cube F (2*radius F M₀ Λ) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    apply mem_cube.mpr
    refine ((mem_cube.mp (h hy)).sub (Whole.nsmul (fun _ hx => mem_cube.mp (hb hx)) hz)).mono ?_
    push_cast
    change _ + 16 * (F.degree:ℝ) * exp r ≤ _
    linarith
  apply (Nat.cast_le.mpr (card_le_card hi)).trans
  apply (cube_card F (show 0 ≤ 2*radius F M₀ Λ by positivity)).trans
  have hc : 2*(2*radius F M₀ Λ)+1 ≤ exp (3*M₀+stretch F Λ) := by
    rw [radius,show 3*M₀+stretch F Λ = 2*M₀ + (M₀+stretch F Λ) by ring,exp_add (2*M₀)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp (2*M₀),env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]

end Span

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slow_step {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/4)
    (h : ((n • U).card:ℝ) < exp (n*a)) :
    ∃ k < n, 2*(((k • U+U).card:ℝ) - (k • U).card) ≤ 4*a*(k • U).card := by
  have e : exp a ≤ 1+2*a := (exp_bound_div_one_sub_of_interval ha.le
    (by linarith)).trans ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr (by nlinarith))
  by_contra! hn
  suffices hh : ∀ i ≤ n, exp (i*a) ≤ ((i • U).card:ℝ) from (not_le.mpr h) (hh n le_rfl)
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := hi
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_smul,one_smul]
    refine (mul_le_mul (ih hi'.le) e (exp_pos _).le (Nat.cast_nonneg _)).trans ?_
    linarith [hn i hi']

namespace Span

variable (env : Span F M₀ Λ)
include env

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cushion :
    ∃ B ⊆ cube F (exp (stretch F Λ)), B.Nonempty ∧
      2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card := by
  let r := stretch F Λ
  let U := cube F (reach F Λ)
  let n := ⌈16*Λ * exp (r/8)⌉₊
  let a := exp (-(r/8))/4
  have hr : 1000000 ≤ r := env.rpos
  have hr' : 10000*(F.degree:ℝ) ≤ r := by unfold r; linarith [env.enough,env.dim]
  have hr2 : r*F.degree = Λ := stretch_dim F Λ
  have hn : (n:ℝ) * reach F Λ ≤ exp r := by
    have hl : 0 < Λ := by linarith [env.large]
    have h1 : (n:ℝ) ≤ (16*Λ+1)*exp (r/8) := by
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*Λ * exp (r/8))).le.trans
        (by linarith [add_one_le_exp (r/8)])
    have h2 : 16*Λ+1 ≤ exp (r/2) := by
      rw [show r/2 = r/4 + r/4 by ring,exp_add]
      nlinarith [add_one_le_exp (r/4)]
    unfold reach
    change (n:ℝ) * exp (r/4) ≤ _
    refine (mul_le_mul_of_nonneg_right (h1.trans
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  have small (k : ℕ) (h : k ≤ n) : k • U ⊆ cube F (exp r) :=
    in_cube (Subset.refl _) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (exp_pos _).le).trans hn)
  have hh : (n:ℝ)*a ≥ 4*Λ := by
    calc
      _ ≥ (16*Λ * exp (r/8))*a :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold a; positivity)
      _ = 4*Λ := by rw [show a = (exp (r/8))⁻¹/4 by unfold a; rw [exp_neg]]; field_simp; ring
  have hw : ((n • U).card:ℝ) < exp (n*a) := by
    have sub : n • U ⊆ cube F (radius F M₀ Λ) := fun x hx => mem_cube.mpr
      ((mem_cube.mp (small n le_rfl hx)).mono (exp_le_exp.mpr (by unfold r; linarith [env.min])))
    apply (env.basis_card sub).trans_lt
    rw [bill,exp_lt_exp]
    linarith [env.covered,env.large]
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/4 := by
    unfold a
    gcongr
    exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨k,hk,h⟩ := slow_step ha hb hw
  exact ⟨k • U, small k hk.le,
    ⟨0,Finset.zero_mem_nsmul (cube_zero F (exp_pos _).le)⟩,
    by rw [show exp (-(stretch F Λ/8)) = 4*a by unfold a r; ring]; exact h⟩

end Span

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

namespace Span
variable (env : Span F M₀ Λ)
include env

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decorrelate (hb : B ⊆ cube F (exp (stretch F Λ))) (hn : B.Nonempty)
    (hm : 2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card)
    (h : Short Λ χ) (h' : Short Λ ψ) (he : χ ≠ ψ) :
    (‖corr B (wave χ) (wave ψ)‖ / B.card)^(16*F.degree) ≤ exp (-2*Λ) := by
  obtain ⟨ha,z,hz,hf⟩ := h.apart env h' he
  have ht := phase_move ha (fun x hx => cube_in x (hb hx))
    (cube_zero F (exp_pos _).le) (mem_image_of_mem F.evalC hz) (eval_in F z)
  have hc : corr B (wave χ) (wave ψ) = ∑ x ∈ B, wave (χ/ψ) x :=
    sum_congr rfl (fun x _ => (sub_wave h'.phase χ x).symm)
  rw [hc]
  have hd : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hn.card_pos
  have hl := (div_le_iff₀ hd).mpr ((le_mul_of_one_le_left (norm_nonneg _)
    hf).trans (ht.trans hm))
  apply (pow_le_pow_left₀ (by positivity) hl _).trans
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [stretch_dim F Λ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_box (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))) := by
  obtain ⟨B,hb,hn,hm⟩ := env.cushion
  have h : Tested B 𝒳 (fun _ => 1) wave (16*F.degree) (1+𝒳.card*exp (-2*Λ)) := by
    intro χ hχ
    apply le_trans (b := ∑ ψ ∈ 𝒳, ((if χ = ψ then (1:ℝ) else 0) + exp (-2*Λ)))
    · apply sum_le_sum
      intro ψ hψ
      rw [one_mul]
      split
      · exact (pow_le_one₀ (overlap_nonneg B _ _)
          (overlap_le (hs χ hχ).phase (hs ψ hψ).phase B)).trans
            (le_add_of_nonneg_right (exp_pos _).le)
      · rename_i he
        rw [zero_add]
        exact env.decorrelate hb hn hm (hs χ hχ) (hs ψ hψ) he
    · rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,sum_const,nsmul_eq_mul]
  intro f
  apply (h.lift (fun _ _ => zero_le_one) (fun χ hχ => (hs χ hχ).phase)
    hn (fun x hx => cube_in x (hb hx)) cube_in f).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (env.shift_card (Subset.refl _) hb) (by positivity))
    (Energy.nonneg (fun _ _ => zero_le_one) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem synthesis (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+4*M₀^2)) := by
  have h := env.test_box hs
  have h0 := h.dual (fun _ _ => zero_le_one) (by positivity)
    (singleton_subset_iff.mpr (cube_zero F (exp_pos _).le)) (fun _ => 1)
  have h1 : ∀ χ ∈ 𝒳, wave χ 0 = 1 := fun χ hχ => (hs χ hχ).phase.zero
  simp only [sum_singleton, one_mul, norm_one,one_pow,mul_one] at h0
  have hc : (𝒳.card:ℝ) ≤ exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) := by
    have h' : ∑ χ ∈ 𝒳, ‖wave χ 0‖ ^ 2 = ∑ _ ∈ 𝒳, (1:ℝ) :=
      sum_congr rfl (fun χ hχ => by rw [h1 χ hχ,norm_one,one_pow])
    rw [h'] at h0
    simpa using h0
  have hl : exp (Λ+3*M₀^2) * exp (-2*Λ) ≤ 1/2 := by
    rw [← exp_add, show Λ+3*M₀^2 + -2*Λ = -(Λ-3*M₀^2) by ring,exp_neg]
    rw [inv_eq_one_div]
    gcongr
    linarith [env.large,env.covered,add_one_le_exp (Λ-3*M₀^2)]
  have he : exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) ≤ exp (Λ+4*M₀^2) := by
    apply le_trans (b := exp (Λ+3*M₀^2)*2)
    · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) 𝒳.card)]
    · rw [show Λ+4*M₀^2 = (Λ+3*M₀^2)+M₀^2 by ring,exp_add (Λ+3*M₀^2)]
      gcongr
      nlinarith [add_one_le_exp (M₀^2),env.min]
  exact fun f => (h f).trans (mul_le_mul_of_nonneg_right he
    (Energy.nonneg (fun _ _ => zero_le_one) _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spectrum_bound (hs : ∀ χ ∈ 𝒳, Short Λ χ) (hu : U ⊆ cube F (radius F M₀ Λ))
    (d : ℂ → ℂ) :
    ∑ χ ∈ 𝒳, ‖∑ x ∈ U, d x * wave χ x‖ ^ 2 ≤ exp (Λ+4*M₀^2) * ∑ x ∈ U, ‖d x‖ ^ 2 := by
  simpa only [one_mul] using
    (env.synthesis hs).dual (fun _ _ => zero_le_one) (exp_pos _).le hu d
end Span

end Wide

end Signal
end Erdos89.Rotation

end
end


/- UniformSamples -/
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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem other_prime (h : p₀ ∉ T₀) : IsCoprime p₀.asIdeal (factors T₀) := by
  apply IsCoprime.prod_right
  exact fun q hq => Ideal.isCoprime_iff_sup_eq.mpr
    (p₀.isMaximal.coprime_of_ne q.isMaximal
      (fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e ▸ hq)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disjoint_factors (h : Disjoint S₀ T₀) : IsCoprime (factors S₀) (factors T₀) :=
  IsCoprime.prod_left fun _ hp => other_prime (disjoint_left.mp h hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem periodic.required (hm : periodic (I * factors S₀) χ) (h : ¬periodic I χ) :
    ∃ p ∈ S₀, ∀ T, periodic (I * factors T) χ → p ∈ T := by
  induction S₀ using Finset.induction_on with
  | empty => simp [factors] at hm; exact (h hm).elim
  | @insert p A hp ih =>
    by_cases hA : periodic (I*factors A) χ
    · obtain ⟨q,hq,hq'⟩ := ih hA
      exact ⟨q,mem_insert_of_mem hq,hq'⟩
    refine ⟨p,mem_insert_self _ _,fun T ht => ?_⟩
    by_contra hpt
    have e : p.asIdeal ⊔ factors T = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp (other_prime hpt)
    have h1 : periodic (I*factors A*p.asIdeal) χ := by
      rw [mul_assoc,mul_comm (factors A)]
      simpa only [factors,prod_insert hp] using hm
    have h2 : periodic (I*factors A*factors T) χ := by
      rw [mul_right_comm]
      exact ht.mono Ideal.mul_le_left
    have hh := h1.sup h2
    rw [← Ideal.mul_sup,e,Ideal.mul_top] at hh
    exact hA hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def attachI (I₀ : NZ F.K) (T : Finset (Place F.K)) := I₀ * packet T 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attach_val (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (attachI I₀ T).val = I₀.val * factors T := by
  change I₀.val * (packet T 1).val = _
  simp only [packet_val,pow_one,factors]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attach_log (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    logN (attachI I₀ T).val = logN I₀.val + price T := by
  change logN (I₀.val * (packet T 1).val) = _
  rw [logN_mul (nz _) (nz _),packet_log]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attach_twice (I₀ : NZ F.K) (h : Disjoint S₀ T₀) :
    attachI I₀ (S₀ ∪ T₀) = attachI (attachI I₀ S₀) T₀ := by
  apply Subtype.ext
  simp only [attach_val,factors,prod_union h,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def prob (S₀ : Finset (Place L₀)) := ∏ p ∈ S₀, chance p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prob_pos (T : Finset (Place L₀)) : 0 < prob T :=
  prod_pos (fun _ _ => chance_pos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prob_union {T U : Finset (Place L₀)} (h : Disjoint T U) :
    prob (T ∪ U) = prob T * prob U := prod_union h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prob_val (T : Finset (Place L₀)) : prob T = exp (-price T) := by
  simp only [prob,price,chance,exp_neg,exp_sum,prod_inv_distrib,exp_log (primeSize_pos _)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prob_powerset (T : Finset (Place L₀)) :
    ∑ S ∈ T.powerset, prob S ≤ exp (volume T) := by
  rw [volume,exp_sum]
  unfold prob
  rw [← prod_one_add]
  apply prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (chance_pos _).le)
  exact fun i _ => by linarith [add_one_le_exp (chance i)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem attach_prob (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (sizeI (attachI I₀ T))⁻¹ = (sizeI I₀)⁻¹ * prob T := by
  rw [attachI,sizeI_mul,packet_size,prob_val,exp_neg,mul_inv, Nat.cast_one,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def novel (I₀ : NZ F.K) (T : Finset (Place F.K)) :=
  spectrum (attachI I₀ T) \ spectrum I₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem novel_witness (h : χ ∈ novel I₀ S₀) :
    ∃ p ∈ S₀, ∀ T, χ ∈ novel I₀ T → p ∈ T := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp h
  rw [mem_spectrum,attach_val] at hm
  obtain ⟨p,hp,hh⟩ := hm.required (mt mem_spectrum.mpr hn)
  exact ⟨p,hp,fun T ht => hh T (by
    rw [← attach_val,← mem_spectrum]; exact (mem_sdiff.mp ht).1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem novel_short (h : χ ∈ novel I₀ S₀)
    (hl : logN I₀.val + price S₀ ≤ Λ/16) : Short Λ χ :=
  ⟨_,by rwa [attach_log],(mem_sdiff.mp h).1⟩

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem p_cost (hp : Y ≤ log (primeSize p₀)) : chance p₀ ≤ exp (-Y) := by
  rw [chance,exp_neg]
  exact (inv_le_inv₀ (primeSize_pos _) (exp_pos _)).mpr ((le_log_iff_exp_le (primeSize_pos _)).mp hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem required_bound (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ T ∈ 𝒟, p₀ ∈ T) :
    ∑ T ∈ 𝒟, prob T ≤ chance p₀ * exp (volume S₀) := by
  let g := fun T : Finset (Place F.K) => T.erase p₀
  have h1 : Set.InjOn g (𝒟 : Set (Finset (Place F.K))) := by
    intro x hx y hy e
    have he := congrArg (insert p₀) e
    simpa only [g,insert_erase (hp x hx),insert_erase (hp y hy)] using he
  have h2 : 𝒟.image g ⊆ S₀.powerset := by
    intro _ ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (h hT)))
  calc
    _ = chance p₀ * ∑ T ∈ 𝒟.image g, prob T := by
      rw [sum_image h1,mul_sum]
      exact sum_congr rfl (fun T hT => (mul_prod_erase T chance (hp T hT)).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg h2 (fun T _ _ => (prob_pos T).le)).trans
        (prob_powerset S₀)) (chance_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem novel_mass (h : 𝒟 ⊆ S₀.powerset)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p)) (hc : χ ∈ 𝒟.biUnion (novel I₀)) :
    ∑ T ∈ 𝒟 with χ ∈ novel I₀ T, prob T ≤ exp (volume S₀ - Y) := by
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hc
  obtain ⟨p,hp',hr⟩ := novel_witness ht
  have hy := p_cost (hp p (mem_powerset.mp (h hT) hp'))
  rw [sub_eq_neg_add,exp_add]
  exact (required_bound ((filter_subset _ _).trans h)
    (fun A hA => hr A (mem_filter.mp hA).2)).trans
    (mul_le_mul_of_nonneg_right hy (exp_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reverse_sum {ι ι' : Type} (S : Finset ι) (t : ι → Finset ι')
    (a : ι → ℝ) (b : ι' → ℝ) :
    ∑ i ∈ S, a i * ∑ j ∈ t i, b j =
    ∑ j ∈ S.biUnion t, (∑ i ∈ S with j ∈ t i, a i) * b j := by
  simp only [sum_filter,mul_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := S.biUnion t)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have h : (S.biUnion t).filter (· ∈ t i) = t i := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩
  rw [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem summed_cost {f : Frequency F → ℝ} (hn : ∀ χ, 0 ≤ f χ)
    (hf : ∀ 𝒳, (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, f χ ≤ C)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, prob T * ∑ χ ∈ novel I₀ T, f χ ≤ exp (volume S₀ - Y) * C := by
  rw [reverse_sum]
  apply le_trans (b := exp (volume S₀ - Y) * ∑ χ ∈ 𝒟.biUnion (novel I₀), f χ)
  · rw [mul_sum]
    exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right (novel_mass h hp hχ) (hn χ)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply hf
  intro χ hχ
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hχ
  exact novel_short ht (hl T hT)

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def massAt (A : Finset α) (r : α → ℂ) (χ : Frequency F) : ℂ := ∑ x ∈ A, wave χ (r x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def billAt (A : Finset α) (r : α → ℂ) (B : Finset ι₀) (t : ι₀ → ℂ) (χ : Frequency F) :=
  ‖massAt A r χ‖ * ‖massAt B t χ‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def SumBound (F : StableField) (Λ C : ℝ) (A : Finset α) (r : α → ℂ) (B : Finset ι₀)
    (t : ι₀ → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, billAt A r B t χ ≤ C

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SumBound.nonneg (h : SumBound F Λ C A₁ r₁ B₁ r₂) : 0 ≤ C := by
  simpa using h ∅ (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Classes (F : StableField) (Λ H : ℝ) (A : Finset α) (r : α → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, ‖massAt A r χ‖^2 ≤ H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Classes.pair (ha : Classes F Λ H A₁ r₁) (hb : Classes F Λ K B₁ r₂) :
    SumBound F Λ (√H * √K) A₁ r₁ B₁ r₂ := by
  intro 𝒳 h𝒳
  apply (Real.sum_mul_le_sqrt_mul_sqrt 𝒳
    (fun χ => ‖massAt A₁ r₁ χ‖) (fun χ => ‖massAt B₁ r₂ χ‖)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (ha 𝒳 h𝒳)) (Real.sqrt_le_sqrt (hb 𝒳 h𝒳))
    (sqrt_nonneg _) (sqrt_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Span.classes (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ)) :
    Classes F Λ (exp (Λ+4*M₀^2) * A₁.card) A₁ r₁ := by
  have hi : A₁.image r₁ ⊆ cube F (radius F M₀ Λ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cube.mpr (hs _ hx)
  intro 𝒳 h𝒳
  simpa only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_image_of_injOn h,sum_image h,massAt] using env.spectrum_bound h𝒳 hi (fun _ => 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Span.pair (env : Span F M₀ Λ) (ha : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (hb : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ)) :
    SumBound F Λ (exp (Λ+4*M₀^2) * (√(A₁.card:ℝ) * √(B₁.card:ℝ))) A₁ r₁ B₁ r₂ := by
  have h := (env.classes ha hs).pair (env.classes hb ht)
  rw [Real.sqrt_mul (exp_pos _).le,Real.sqrt_mul (exp_pos _).le,mul_mul_mul_comm,
    Real.mul_self_sqrt (exp_pos _).le] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def collision (I : NZ F.K) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ I.val then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sample (F : StableField) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) (p : Place F.K) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ p.asIdeal then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem collision_nonneg (I₀ : NZ F.K) (x : α × ι₀) : 0 ≤ collision I₀ r₁ r₂ x := by
  unfold collision; split <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sample_range (F : StableField) (x : α × ι₀) (p : Place F.K) :
    sample F r₁ r₂ x p ∈ Set.Icc (0:ℝ) 1 := by unfold sample; split <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem collision_transform (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) :
    ((∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x : ℝ) : ℂ) =
    (↑(sizeI I₀) : ℂ)⁻¹ *
      ∑ χ ∈ spectrum I₀, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) := by
  have he (χ : Frequency F) : massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) =
      ∑ x ∈ A₁ ×ˢ B₁, wave χ (r₁ x.1) * conj (wave χ (r₂ x.2)) := by
    rw [massAt,massAt,map_sum,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm, mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold wave
  rw [fourier,collision]
  split
  · rw [Complex.ofReal_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sizeI_pos _).ne')]
  · rw [Complex.ofReal_zero,mul_zero]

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def incidence (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) := ∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem incidence_nonneg (I₀ : NZ F.K) : 0 ≤ incidence I₀ A₁ r₁ B₁ r₂ :=
  sum_nonneg (fun x _ => collision_nonneg I₀ x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bill_nonneg (χ : Frequency F) : 0 ≤ billAt A₁ r₁ B₁ r₂ χ :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem norm_charge (𝒳 : Finset (Frequency F)) :
    ‖∑ χ ∈ 𝒳, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)‖ ≤
      ∑ χ ∈ 𝒳, billAt A₁ r₁ B₁ r₂ χ := by
  apply (norm_sum_le _ _).trans
  simp [billAt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SumBound.incidence_bound (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hl : logN I₀.val ≤ Λ/16) : incidence I₀ A₁ r₁ B₁ r₂ ≤ (sizeI I₀)⁻¹ * C := by
  have hn : incidence I₀ A₁ r₁ B₁ r₂ = ‖(incidence I₀ A₁ r₁ B₁ r₂:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (incidence_nonneg _)]
  rw [hn,incidence,collision_transform,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sizeI_pos _)]
  exact mul_le_mul_of_nonneg_left ((norm_charge _).trans
    (hb _ (fun _ h => ⟨_,hl,h⟩))) (inv_pos.mpr (sizeI_pos _)).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spectrum_grows (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    spectrum I₀ ⊆ spectrum (attachI I₀ T) :=
  fun _ h => mem_spectrum.mpr ((mem_spectrum.mp h).mono Ideal.mul_le_left)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extra_bound (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      (sizeI I₀)⁻¹ * (prob T * ∑ χ ∈ novel I₀ T, billAt A₁ r₁ B₁ r₂ χ) := by
  let f := fun χ : Frequency F => massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)
  have he : ((incidence (attachI I₀ T) A₁ r₁ B₁ r₂ -
      incidence I₀ A₁ r₁ B₁ r₂ * prob T : ℝ):ℂ) =
      (↑((sizeI I₀)⁻¹ * prob T) : ℂ) * ∑ χ ∈ novel I₀ T, f χ := by
    rw [Complex.ofReal_sub,Complex.ofReal_mul,incidence,incidence,
      collision_transform,collision_transform,novel,sum_sdiff_eq_sub (spectrum_grows _ _),
      ← Complex.ofReal_inv,attach_prob]
    unfold f
    push_cast
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr (sizeI_pos _)) (prob_pos _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_charge _) (mul_pos (inv_pos.mpr
    (sizeI_pos _)) (prob_pos _)).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SumBound.extra (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      ((sizeI I₀)⁻¹ * C) * exp (volume S₀ - Y) := by
  apply (sum_le_sum (fun T _ => extra_bound (A₁ := A₁) (r₁ := r₁) (B₁ := B₁)
    (r₂ := r₂) I₀ T)).trans
  rw [← mul_sum, mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (summed_cost bill_nonneg hb h hp hl)
    (inv_pos.mpr (sizeI_pos _)).le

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

variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}

variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}

variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}

open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factors_mem {T : Finset (Place F.K)} :
    v₀ ∈ factors T ↔ ∀ p ∈ T, v₀ ∈ p.asIdeal := by
  have hv : (packet T 1).val = factors T := by simp only [packet_val,pow_one,factors]
  rw [← hv,← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,packet_iff]
  simp only [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Free (I₀ : NZ F.K) (S₀ : Finset (Place F.K)) :=
  ∀ p ∈ S₀, IsCoprime I₀.val p.asIdeal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Free.mono (h : Free I₀ S₀) (ht : T₀ ⊆ S₀) : Free I₀ T₀ :=
  fun _ hp => h _ (ht hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Free.attach (h : Free I₀ S₀) (ht : Disjoint S₀ T₀) : Free (attachI I₀ T₀) S₀ := by
  intro p hp
  rw [attach_val]
  exact (h _ hp).mul_left (other_prime (disjoint_left.mp ht hp)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Free.product (h : Free I₀ S₀) (x : α × ι₀) :
    collision I₀ r₁ r₂ x * ∏ p ∈ S₀, sample F r₁ r₂ x p =
      collision (attachI I₀ S₀) r₁ r₂ x := by
  have hh : IsCoprime I₀.val (factors S₀) := IsCoprime.prod_right h
  unfold sample collision
  rw [prod_boole,attach_val,Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hh),
    Submodule.mem_inf,factors_mem]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Flat (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop :=
  ∀ (U V : Finset (Place F.K)), U ⊆ S → V ⊆ S → Disjoint U V →
    ∀ 𝒟 ⊆ V.powerset, (∀ T ∈ 𝒟, price U + price T ≤ K) →
    ∀ Y, (∀ p ∈ V, Y ≤ log (primeSize p)) →
      totalError (fun x => w x * ∏ p ∈ U, f x p) f
        (∑ x ∈ R, w x * ∏ p ∈ U, f x p) chance 𝒟 R ≤
        (C * prob U) * exp (volume V - Y)

structure Regular (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop where
  flat : Flat R f S K C w
  nonneg : ∀ x ∈ R, 0 ≤ w x
  mass : ∑ x ∈ R, w x ≤ C
  data : ∀ x ∈ R, ∀ p ∈ S, f x p ∈ Set.Icc 0 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SumBound.regular (hb : SumBound F Λ C A₁ r₁ B₁ r₂) (hf : Free I₀ S₀)
    (hk : 0 ≤ K) (hl : logN I₀.val + K ≤ Λ/16) :
    Regular (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ K ((sizeI I₀)⁻¹*C) (collision I₀ r₁ r₂) := by
  refine ⟨?_,fun x _ => collision_nonneg _ x,hb.incidence_bound (by linarith),
    fun x _ p _ => sample_range _ x p⟩
  intro U V hu hv hd 𝒟 h𝒟 hs y hy
  have hl' : ∀ T ∈ 𝒟, logN (attachI I₀ U).val + price T ≤ Λ/16 := by
    intro T hT
    rw [attach_log]
    linarith [hs T hT]
  have he := hb.extra h𝒟 hy hl'
  have ft := (hf.mono hv).attach hd.symm
  unfold totalError
  simp_rw [(hf.mono hu).product]
  rw [attach_prob,mul_right_comm _ (prob U) C] at he
  refine (le_of_eq ?_).trans he
  refine sum_congr rfl fun T hT => ?_
  simp_rw [(ft.mono (mem_powerset.mp (h𝒟 hT))).product]
  rfl

end Wide

end Signal
end Erdos89.Rotation

end
end
