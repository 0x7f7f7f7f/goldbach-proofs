import Mathlib
import Conjectures.Erdos.P89.SheetSieve

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- TerminalCleanup -/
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
def embAt (σ : F.K →+* ℂ) (z : ℂ) := σ (pick F z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem embAt_sub (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x-y) = embAt σ x - embAt σ y := by
  rw [embAt,pick_sub hx hy,map_sub]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem embAt_mul (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x*y) = embAt σ x * embAt σ y := by
  rw [embAt,pick_mul hx hy,map_mul]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem embAt_cast (σ : F.K →+* ℂ) (n : ℕ) : embAt σ n = n := by
  have h : pick F (n:ℂ) = n := F.K.subtype.injective
    ((pick_spec (by simp)).trans (map_natCast F.K.subtype n).symm)
  rw [embAt,h,map_natCast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem embAt_eval (σ : F.K →+* ℂ) (z : 𝓞 F.K) : embAt σ (F.evalC z) = emb σ z := by
  have h : pick F (F.evalC z) = (z:F.K) :=
    F.K.subtype.injective (pick_spec (eval_in F z |> in_K))
  rw [embAt,h]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem emb_rep (σ : F.K →+* ℂ) (hx : x ∈ integral F) :
    emb σ (reprZ F x) = embAt σ x := by
  rw [← embAt_eval,eval_rep hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem embAt_dil (σ : F.K →+* ℂ) (hx : x ∈ F.K) (n : ℕ) :
    embAt σ (dil n x) = n * embAt σ x := by
  rw [dil,embAt_mul _ (by simp) hx,embAt_cast]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Fits (F : StableField) (f : (F.K →+* ℂ) → ℝ) (U : Finset ℂ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Fits.sub {f : (F.K →+* ℂ) → ℝ} (h : Fits F f U) (hs : V ⊆ U) :
    Fits F f V := fun _ hx _ hy => h _ (hs hx) _ (hs hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sheet_occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hm : m ∈ names H) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    ((rm.sheet U m).card:ℝ) ≤ exp (X+4*H^2) := by
  by_cases hn : (rm.sheet U m).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨y,hy⟩ := hn
  let r := fun x => reprZ F (dil m x - dil m y)
  have hh (x) (h : x ∈ rm.sheet U m) : dil m x ∈ integral F :=
    whole_in (rm.sheet_whole hu h dvd_rfl
      ((names_prop hm).2.trans (exp_le_exp.mpr (by linarith [rm.min]))))
  have he (x) (h : x ∈ rm.sheet U m) : F.evalC (r x) = dil m x - dil m y :=
    eval_rep ((integral F).sub_mem (hh x h) (hh y hy))
  have hi : Set.InjOn r ↑(rm.sheet U m) := by
    intro x hx z hz e
    have e' := congrArg F.evalC e
    rw [he x hx,he z hz] at e'
    exact dil_inj (names_prop hm).1 (sub_left_inj.mp e')
  have hb : Packing.Contained 1 ((rm.sheet U m).image r) (fun σ => H+f σ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ => ?_⟩
    rw [← embAt_eval,he x hx,embAt_sub _ (in_K (hh x hx)) (in_K (hh y hy)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hx).1)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hy).1)),← mul_sub,norm_mul,Complex.norm_natCast,exp_add]
    exact mul_le_mul (names_prop hm).2
      (h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 σ) (norm_nonneg _) (exp_pos _).le
  have hf : ∑ σ : F.K →+* ℂ, (H+f σ) ≤ logN (1 : Ideal (𝓞 F.K)) + (X+2*H^2) := by
    rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,logN,map_one,
      Nat.cast_one,log_one]
    change (F.degree:ℝ)*H + _ ≤ _
    nlinarith [rm.dim,rm.min]
  have heq : deg F.K = (F.degree:ℝ) := rfl
  have hv : deg F.K * delta F.K / 2 ≤ X+2*H^2 := by
    rw [heq]
    nlinarith [rm.dim,rm.disc,rm.min,dim_one F]
  have hbound := Packing.box_bound one_ne_zero hb hf hv
  rw [card_image_of_injOn hi,heq] at hbound
  apply hbound.trans
  apply exp_le_exp.mpr
  have hp : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  nlinarith [rm.min,rm.dim,dim_one F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    (U.card:ℝ) ≤ exp (X+5*H^2) := by
  apply le_trans (b := ((names H).card:ℝ) * exp (X+4*H^2))
  · rw [← nsmul_eq_mul,← sum_const,card_eq_sum_card_fiberwise
      (f := rm.den) (t := names H) (s := U) (fun _ hx => rm.name (hu hx)),Nat.cast_sum]
    exact sum_le_sum (fun _ hm => sheet_occupancy rm h hu hm hs hx)
  apply (mul_le_mul_of_nonneg_right (names_le _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith [rm.min]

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
abbrev Key := ℤ × ℤ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def nbr (z : ℤ) := Icc (z-1) (z+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def around (z : Key) := nbr z.1 ×ˢ nbr z.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def locate (R : ℝ) (z : ℂ) : Key := (⌊z.re/R⌋,⌊z.im/R⌋)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def patch (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) (i : Key) :=
  P.filter fun x => i ∈ around (locate R (f x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def keys (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) := P.image (fun x => locate R (f x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_floor {a b : ℝ} (h : |a-b| ≤ R) (hr : 0 < R) : ⌊a/R⌋ ∈ nbr ⌊b/R⌋ := by
  have h₁ : a/R ≤ b/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (abs_le.mp h).2
  have h₂ : b/R ≤ a/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (by linarith [(abs_le.mp h).1])
  have he := Int.floor_mono h₁
  have he' := Int.floor_mono h₂
  rw [Int.floor_add_one] at he he'
  exact mem_Icc.mpr ⟨by omega,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_cell (h : ‖x-y‖ ≤ R) (hr : 0 < R) :
    locate R x ∈ around (locate R y) := by
  refine mem_product.mpr ⟨near_floor ?_ hr,near_floor ?_ hr⟩
  · exact (Complex.abs_re_le_norm (x-y)).trans h
  · exact (Complex.abs_im_le_norm (x-y)).trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem floor_diam {a b : ℝ} {i : ℤ} (h : i ∈ nbr ⌊a/R⌋) (h' : i ∈ nbr ⌊b/R⌋)
    (hr : 0 < R) : |a-b| ≤ 3*R := by
  obtain ⟨ha,hA⟩ := mem_Icc.mp h
  obtain ⟨hb,hB⟩ := mem_Icc.mp h'
  have hl : (⌊a/R⌋:ℝ) ≤ ⌊b/R⌋+2 := by exact_mod_cast (by omega : ⌊a/R⌋ ≤ ⌊b/R⌋+2)
  have hu : (⌊b/R⌋:ℝ) ≤ ⌊a/R⌋+2 := by exact_mod_cast (by omega : ⌊b/R⌋ ≤ ⌊a/R⌋+2)
  have e₁ : a/R - b/R ≤ 3 := by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
  have e₂ : b/R - a/R ≤ 3 := by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
  rw [← sub_div,div_le_iff₀ hr] at e₁ e₂
  exact abs_le.mpr ⟨by linarith,e₁⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_diam {f : ℂ → ℂ} {i : Key} (hr : 0 < R)
    (hx : x ∈ patch P f R i) (hy : y ∈ patch P f R i) :
    ‖f x - f y‖ ≤ 6*R := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).2
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (floor_diam hx₁ hy₁ hr) (floor_diam hx₂ hy₂ hr)).trans (by linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_cover {f : ℂ → ℂ} (hr : 0 < R) (hs : s ∈ P ×ˢ P)
    (hn : ‖f s.1 - f s.2‖ ≤ R) :
    ∃ i ∈ keys P f R, s ∈ patch P f R i ×ˢ patch P f R i := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact ⟨locate R (f s.1),mem_image_of_mem _ hx,
    mem_product.mpr ⟨mem_filter.mpr ⟨hx,near_cell (by simpa using hr.le) hr⟩,
      mem_filter.mpr ⟨hy,near_cell hn hr⟩⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_sum (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) :
    ∑ i ∈ keys P f R, ((patch P f R i).card:ℝ) ≤ 9*P.card := by
  have he (z : ℤ) : (nbr z).card = 3 := by rw [nbr,Int.card_Icc]; omega
  have h (i : Key) : ((patch P f R i).card:ℝ) =
      ∑ x ∈ P, if i ∈ around (locate R (f x)) then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp_rw [h]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  have hlo : (keys P f R).filter (· ∈ around (locate R (f x))) ⊆ around (locate R (f x)) :=
    fun _ hi => (mem_filter.mp hi).2
  exact Nat.cast_le (α := ℝ) |>.mpr (card_le_card hlo) |>.trans (by rw [around,card_product,he,he]; norm_num)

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
def width (P : Finset ℂ) (F : StableField) (H X : ℝ) :=
  radius F H (L P.card) * exp (-X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Close (F : StableField) (H X : ℝ) (P : Finset ℂ) (s : Segment) :=
  ∃ σ : F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem width_pos (P : Finset ℂ) (F : StableField) (H X : ℝ) : 0 < width P F H X :=
  mul_pos (exp_pos _) (exp_pos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_bound (rm : Room P F H) (hx : x ∈ P) (hy : y ∈ P)
    (σ : F.K →+* ℂ) :
    ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card) := by
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem radius_weight (P : Finset ℂ) (F : StableField) (H : ℝ) (a : ℝ) :
    a * radius F H (L P.card) ≤ exp (H+stretch F (L P.card)+a) := by
  rw [radius,exp_add (H+stretch F _),mul_comm a]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_patch (rm : Room P F H) (hp : 0 < P.card) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (i : Key) :
    ((patch P (embAt σ) (width P F H X) i).card:ℝ) ≤
      P.card*exp (10*H^2 - X) := by
  let U := patch P (embAt σ) (width P F H X) i
  let f : (F.K →+* ℂ) → ℝ :=
    fun τ => H+stretch F (L P.card)+6 - (if τ = σ then X else 0)
  have hs : U ⊆ P := filter_subset _ _
  have h : Fits F f U := by
    intro x hx y hy τ
    unfold f
    split
    · rename_i he
      subst τ
      apply (patch_diam (width_pos P F H X) hx hy).trans
      rw [width,← mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 6) (exp_pos _).le
    · rw [sub_zero]
      exact (diff_bound rm (hs hx) (hs hy) τ).trans
        ((radius_weight P F H 2).trans (exp_le_exp.mpr (by linarith)))
  have hsum : ∑ τ, f τ ≤ L P.card+3*H^2-X := by
    unfold f
    rw [sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  have hv := occupancy rm h hs hsum (by nlinarith)
  apply hv.trans
  calc
    _ ≤ exp (L P.card) * exp (10*H^2-X-1) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close_at (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, ‖embAt σ (vec s)‖ ≤ width P F H X) :
    (D.card:ℝ) ≤ passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  let C := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card
  have hpos : 0 ≤ C := by unfold C; have := omega_pos S₀; positivity
  have hcov : ∀ s ∈ D, ∃ i ∈ I, s ∈ U i ×ˢ U i := by
    intro s hs
    have ht := (mem_pass.mp (hd hs)).1
    apply patch_cover (width_pos _ _ _ _) ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have he := hn _ hs
    rw [vec,embAt_sub _ (rm.field hb) (rm.field ha),norm_sub_rev] at he
    exact he
  apply le_trans _ (mul_le_mul_of_nonneg_left (patch_sum P (embAt σ) (width P F H X)) hpos)
  rw [mul_sum]
  apply cover_sum (fun s i => s ∈ U i ×ˢ U i) hcov
  intro i _ E he hs
  have hsub : E ⊆ pass F S₀ (U i) := fun s h =>
    mem_pass.mpr ⟨hs s h,(mem_pass.mp (hd (he h))).2⟩
  have h1 := (Room.plain (rm := rm) hh hy hr (show U i ⊆ P from filter_subset _ _)).upper
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply h1.trans
  have h2 : ((U i).card:ℝ) ≤ P.card * exp (10*H^2-X) :=
    thin_patch rm (rm.populated hh) hl σ i
  unfold C
  linarith [mul_le_mul_of_nonneg_right h2
    (mul_nonneg (omega_pos S₀).le (Nat.cast_nonneg (α := ℝ) (U i).card))]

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

structure Scale (P : Finset ℂ) (H X Y Z : ℝ) : Prop where
  ample : Ample P H
  high : High H Y
  enough : 100*H^2 ≤ X
  span : X ≤ Y
  log_cap : Y ≤ limit (L P.card)
  zpos : 0 < Z
  small : Z+Y ≤ L P.card/32
  gain : 71*H^2 + 15*((12+8*log (Y+1))*H) + X ≤ Z/Y
  width : X ≤ Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close_bound (rm : Room P F H) (sc : Scale P H X Y Z)
    (hr : Range S₀ (L P.card) Y) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, Close F H X P s) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 * exp (-X/4) := by
  have hl : X ≤ L P.card := by linarith [sc.span,sc.small,sc.zpos,sc.enough,sq_nonneg H]
  have hh : 1000000 ≤ X := by nlinarith [rm.min,sc.enough]
  let c := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card)
  have h₁ : (D.card:ℝ) ≤ (F.degree:ℝ)*c := by
    rw [StableField.degree,← Embeddings.card F.K ℂ,← card_univ]
    apply cover_by (fun s σ => ‖embAt σ (vec s)‖ ≤ width P F H X)
    · intro s hs
      obtain ⟨σ,hσ⟩ := hn _ hs
      exact ⟨σ,mem_univ _,hσ⟩
    · intro σ _ A h h'
      exact close_at rm sc.ample sc.high hr hl σ (h.trans hd) h'
  have h₂ : 9*(F.degree:ℝ)*(1.05*exp (10*H^2-X)+exp (-Y/3)) ≤ exp (-X/4) := by
    have ht : 1.05*exp (10*H^2-X)+exp (-Y/3) ≤ 3*exp (-X/3) := by
      linarith [exp_le_exp.mpr (by linarith [sc.enough] : 10*H^2-X ≤ -X/3),
        exp_le_exp.mpr (by linarith [sc.span] : -Y/3 ≤ -X/3),exp_pos (-X/3)]
    have hd : 27*(F.degree:ℝ) ≤ exp (X/12) := by
      nlinarith [rm.min,rm.dim,sc.enough,add_one_le_exp (X/12)]
    have he : exp (X/12) * exp (-X/3) = exp (-X/4) := by rw [← exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right hd (exp_pos (-X/3)).le,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) F.degree)]
  unfold c at h₁
  linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (omega_pos S₀).le
    (sq_nonneg (P.card:ℝ)))]

structure Good (rm : Room P F H) (X Y Z : ℝ) (s : Segment) : Prop where
  mem : s ∈ P ×ˢ P
  spread : ¬Close F H X P s
  small : logN (low rm Y s).val ≤ Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def chosen (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  (pass F S₀ P).filter (Good rm X Y Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Good.ne (h : Good rm X Y Z s) : vec s ≠ 0 := by
  intro he
  apply h.spread
  refine ⟨F.K.subtype,?_⟩
  rw [he,show embAt (F := F) F.K.subtype 0 = 0 by simpa using embAt_cast (F := F) F.K.subtype 0]
  exact (norm_zero.trans_le (width_pos _ _ _ _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Good.off (h : Good rm X Y Z s) : s ∈ P.offDiag :=
  mem_offDiag.mpr ⟨(mem_product.mp h.mem).1,(mem_product.mp h.mem).2,fun e =>
    h.ne (sub_eq_zero.mpr e.symm)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cleanup (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Range S₀ (L P.card) Y) :
    ((pass F S₀ P \ chosen rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀*P.card^2 * exp (-X/5) := by
  let D := pass F S₀ P
  let A := D.filter (Close F H X P)
  let B := D.filter fun s => Z < logN (low rm Y s).val
  have hs : D \ chosen rm S₀ X Y Z ⊆ A ∪ B := by
    intro s hs
    obtain ⟨h,h'⟩ := mem_sdiff.mp hs
    by_cases hc : Close F H X P s
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
    have hz : Z < logN (low rm Y s).val :=
      not_le.mp fun hh => h' (mem_filter.mpr ⟨h,(⟨(mem_pass.mp h).1,hc,hh⟩ : Good rm X Y Z s)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hz⟩)
  have h₁ := close_bound rm sc hr (show A ⊆ D from filter_subset _ _)
    (fun _ hs => (mem_filter.mp hs).2)
  have hg : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y := by
    have ht : 0 ≤ log (Y+1) := log_nonneg (by linarith [sc.high.lower rm.min])
    apply le_trans _ sc.gain
    have hd : deg F.K ≤ H := rm.dim
    gcongr
  have h₂ := small_orders rm sc.ample sc.high hr sc.zpos sc.small hg
  have h₃ : exp (-X/4)+exp (-X) ≤ exp (-X/5) := by
    have hx : 100 ≤ X := by nlinarith [sc.enough,rm.min]
    have hb : 2*exp (-X/4) ≤ exp (-X/5) := by
      apply (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      linarith
    linarith [exp_le_exp.mpr (by linarith : -X ≤ -X/4)]
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  exact (add_le_add h₁ h₂).trans (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (omega_pos S₀).le (sq_nonneg _)))

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- RatioList -/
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
def swaps (F : StableField) (Λ Y : ℝ) :=
  (below F.K (limit Λ)).filter fun p => Y < log (primeSize p) ∧ F.mirror.act p ≠ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem swap_iff : p₀ ∈ swaps F Λ Y ↔
    Y < log (primeSize p₀) ∧ log (primeSize p₀) ≤ limit Λ ∧ F.mirror.act p₀ ≠ p₀ := by
  rw [swaps,mem_filter,below_iff]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem swap_range (F : StableField) (Λ Y : ℝ) : Range (swaps F Λ Y) Λ Y :=
  fun _ hp => ⟨(swap_iff.mp hp).1,(swap_iff.mp hp).2.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem swap_paired (F : StableField) (Λ Y : ℝ) : Paired F (swaps F Λ Y) := by
  refine ⟨?_,fun _ hp => (swap_iff.mp hp).2.2⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := swap_iff.mp hp
  rw [swap_iff,F.mirror.size,F.mirror.inv p]
  exact ⟨h₁,h₂,Ne.symm h₃⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select (F : StableField) (Λ Y : ℝ) : ∃ T, Half F (swaps F Λ Y) T :=
  (choose_avoidance (swap_paired F Λ Y) ∅).imp fun _ h => h.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem other (h : Half F S₀ T₀) : Half F S₀ (T₀.image F.mirror.act) := by
  have he : (T₀.image F.mirror.act).image F.mirror.act = T₀ := by
    rw [image_image,show F.mirror.act ∘ F.mirror.act = id from funext F.mirror.inv,image_id]
  exact ⟨by rw [he]; exact h.separate.symm,by rw [he,union_comm]; exact h.full⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem vec_in (rm : Room P F H) (hs : s ∈ P ×ˢ P) : vec s ∈ F.K :=
  F.K.sub_mem (rm.field (mem_product.mp hs).2) (rm.field (mem_product.mp hs).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem off_sub (P : Finset ℂ) : P.offDiag ⊆ P ×ˢ P := fun _ hs =>
  mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem comparison_in (rm : Room P F H) (hc : c ∈ Motion.all P) : rotation c ∈ F.K := by
  obtain ⟨hs,hs',_⟩ := mem_comparisons.mp hc
  exact F.K.div_mem (vec_in rm (off_sub _ hs'))
    (vec_in rm (off_sub _ hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem by_rotation (rm : Room P F H) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (rotation c) p = step F (vec c.2) p - step F (vec c.1) p := by
  have ht := (mem_comparisons.mp hc).1
  rw [← rot_vec hc,step_mul (comparison_in rm hc)
    (vec_in rm (off_sub _ ht)) (nz_of_unit (Motion.unit hc)) (vec_ne_zero ht), add_sub_cancel_right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem by_length (rm : Room P F H) (h : Nonreal F) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (vec c.1) p + step F (vec c.1) (F.mirror.act p) =
    step F (vec c.2) p + step F (vec c.2) (F.mirror.act p) := by
  have hr := reverse_order h (comparison_in rm hc) (Motion.unit hc) p
  rw [by_rotation rm hc,by_rotation rm hc] at hr
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem good_length (hs : Good rm X Y Z s) (hs' : Good rm X Y Z s')
    (he : lengthOf s = lengthOf s') : (s,s') ∈ Motion.all P :=
  mem_comparisons.mpr ⟨hs.off,hs'.off,he⟩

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
theorem vec_bound (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Capped F (vec s) (2*radius F H (L P.card)) := by
  rw [two_mul]
  exact (rm.cap _ (mem_product.mp hs).2).sub (rm.cap _ (mem_product.mp hs).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem whole_vec (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Whole F (rm.clearedVec s) (radius F (4*H) (L P.card)) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have hl : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.min]))
  have h₁ := rm.cleared hx (dvd_mul_right _ _) hl
  have h₂ := rm.cleared hy (dvd_mul_left _ _) hl
  refine ⟨?_,((vec_bound rm hs).scale _).mono ?_⟩
  · rw [Room.clearedVec,dil,vec,mul_sub]
    exact h₂.1.sub h₁.1
  have ht : 2 ≤ exp H := by linarith [add_one_le_exp H,rm.min]
  rw [radius,radius]
  apply le_trans (b := exp (2*H) * (exp H * exp (H+stretch F (L P.card))))
  · exact mul_le_mul (rm.common_le hs) (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
      (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add,exp_le_exp]; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem wide_size (rm : Room P F H) (hh : Ample P H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) :
    log (sizeI (carrierI F (rm.clearedVec s))) ≤ 2*L P.card := by
  have hn' : rm.clearedVec s ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn
  apply (carrier_bound (whole_vec rm hs) hn').trans
  rw [radius,log_exp]
  have hd : (F.degree:ℝ) ≤ H := rm.dim
  nlinarith [stretch_dim F (L P.card),(rm.span hh).covered,rm.min]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_int (rm : Room P F H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) (p : Place F.K) :
    (ord p (principal (rm.integer s)) : ℤ) =
      step F (rm.common s) p + step F (vec s) p := by
  have hm : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs).ne'
  rw [Room.integer,← reprZ_ord (whole_in (whole_vec rm hs)) (mul_ne_zero hm hn)]
  exact step_mul (by simp) (vec_in rm hs) hm hn _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem intact (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = ↑(ord p₀ (carrierI F (rm.clearedVec s)).val) := by
  have hu : rm.common s < prime p₀ := by
    have ht := (rm.common_le hs).trans ((exp_le_exp.mpr (by linarith [rm.min] : 2*H ≤ 3*H)))
    exact_mod_cast ht.trans_lt (rm.high_unit hy hp)
  rw [carrierI_val (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)]
  change _ = (ord p₀ (principal (rm.integer s)) : ℤ)
  rw [step_int rm hs hn,nat_unit (rm.common_pos hs) hu,zero_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem step_nonneg (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) : 0 ≤ step F (vec s) p₀ := by
  rw [intact rm hy hs hn hp]; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem forced_zero (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) (ht : Pass F S₀ s) (hi : p₀ ∈ S₀) :
    step F (vec s) p₀ = 0 := by
  have hl : ¬1 ≤ step F (vec s) p₀ := fun h => ht _ hi (Or.inr h)
  have := step_nonneg rm hy hs hn hp
  omega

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
def tall (P : Finset ℂ) (F : StableField) (s : Segment) (p : Place F.K) :=
  if limit (L P.card) < log (primeSize p) then (step F (vec s) p).toNat else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shade (P : Finset ℂ) (F : StableField) (s : Segment) :=
  (lengthOf s,tall P F s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tall_small (sc : Scale P H X Y Z) (h : Good rm X Y Z s) (p : Place F.K) :
    tall P F s p ≤ 2000000 := by
  unfold tall
  split_ifs with hp
  · rw [intact rm sc.high h.mem h.ne (sc.log_cap.trans_lt hp),Int.toNat_natCast]
    have hl := (ord_log_le (carrierI F (rm.clearedVec s)) p).trans
      (wide_size rm sc.ample h.mem h.ne)
    have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
    change L P.card / 1000000 < _ at hp
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log (primeSize p))
    linarith
  exact Nat.zero_le _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def primeList (rm : Room P F H) (s : Segment) :=
  barred F (large (carrierI F (rm.clearedVec s)) (limit (L P.card)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem list_size (hh : Ample P H) (h : Good rm X Y Z s) :
    (primeList rm s).card ≤ 4000000 := by
  have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
  refine (barred_size _).trans (Nat.mul_le_mul_left 2 (card_large (m:=2000000) ?_ ?_))
  · unfold limit; positivity
  unfold limit; push_cast; linarith [wide_size rm hh h.mem h.ne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_of_step (hy : High H Y) (h : Good rm X Y Z s)
    (hp : Y < log (primeSize p₀)) (hh : limit (L P.card) < log (primeSize p₀))
    (hi : 1 ≤ step F (vec s) p₀) :
    p₀ ∈ large (carrierI F (rm.clearedVec s)) (limit (L P.card)) := by
  rw [intact rm hy h.mem h.ne hp] at hi
  refine mem_large.mpr ⟨hh,?_⟩
  simpa only [pow_one] using
    (ord_ge p₀ (nonZeroDivisors.ne_zero (carrierI F (rm.clearedVec s)).property) (m:=1)).mp
      (by exact_mod_cast hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tall_support (sc : Scale P H X Y Z) (hr : Nonreal F)
    (h : Good rm X Y Z s) (h' : Good rm X Y Z s') (he : lengthOf s = lengthOf s')
    (hn : p₀ ∉ primeList rm s') : tall P F s p₀ = 0 := by
  unfold tall
  split_ifs with hp
  · have hv := sc.log_cap.trans_lt hp
    have hp' : limit (L P.card) < log (primeSize (F.mirror.act p₀)) := by
      rwa [F.mirror.size]
    have hv' := sc.log_cap.trans_lt hp'
    have ht := by_length rm hr (good_length h h' he) p₀
    change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
      step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at ht
    have hm := step_nonneg rm sc.high h.mem h.ne hv'
    by_contra hx
    apply hn
    apply mem_union.mpr
    by_cases hl : 1 ≤ step F (vec s') p₀
    · exact Or.inl (large_of_step sc.high h' hv hp hl)
    exact Or.inr (mem_image.mpr ⟨_,large_of_step sc.high h' hv' hp' (by omega),F.mirror.inv _⟩)
  rfl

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
theorem count_words {α β : Type} [DecidableEq α] [DecidableEq β] {A : Finset α}
    (B : Finset β) {w : α → β → ℕ} (m : ℕ) (n : ℕ)
    (hc : B.card ≤ n) (hw : ∀ x ∈ A, ∀ y, w x y ≤ m)
    (hz : ∀ x ∈ A, ∀ y ∉ B, w x y = 0) :
    ((A.image w).card:ℝ) ≤ ((m:ℝ)+1)^n := by
  let f (x : α) (y : B) : Fin (m+1) := ⟨min (w x y.val) m,by omega⟩
  have hi : (A.image w).card ≤ (A.image f).card := by
    apply Classes.image_refine
    intro x hx z hz' he
    funext y
    by_cases hy : y ∈ B
    · have h := congrArg Fin.val (congrFun he ⟨y,hy⟩)
      simpa only [f,min_eq_left (hw _ hx y),min_eq_left (hw _ hz' y)] using h
    rw [hz _ hx _ hy,hz _ hz' _ hy]
  refine (Nat.cast_le.mpr (hi.trans (card_le_univ _))).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  push_cast
  exact pow_le_pow_right₀ (by simp) hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shadeCost : ℝ := (2000000+1 : ℝ)^4000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shade_pos : 0 < shadeCost := by unfold shadeCost; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shade_count (sc : Scale P H X Y Z) (hr : Nonreal F)
    (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (shade P F)).card:ℝ) ≤ distinctDistances P * shadeCost := by
  refine image_by _ (f:=lengthOf) ?_ shade_pos.le ?_
  · exact Nat.cast_le.mpr (card_le_card (image_mono lengthOf (show D ⊆ P.offDiag from fun s hs => (hd s hs).off)))
  intro B hb he
  obtain rfl|⟨s,hs⟩ := B.eq_empty_or_nonempty
  · simpa using shade_pos.le
  have hi : (B.image (shade P F)).card ≤ (B.image (tall P F)).card :=
    Classes.image_refine fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
  refine (Nat.cast_le.mpr hi).trans ?_
  apply count_words (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hb hs)))
  · exact fun _ h => tall_small sc (hd _ (hb h))
  exact fun _ h _ hn => tall_support sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chosen_iff : s ∈ chosen rm S₀ X Y Z ↔ Good rm X Y Z s ∧ Pass F S₀ s := by
  rw [chosen,pass,kept,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.mem,h.2⟩,h.1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shade_all (hd : ∀ s ∈ D, Good rm X Y Z s) :
    comparisons D (shade P F) ⊆ Motion.all P := by
  intro c hc
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hc
  exact good_length (hd _ h₁) (hd _ h₂) (congrArg Prod.fst h₃)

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
theorem high_match (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (h : s ∈ chosen rm S₀ X Y Z) (h' : s' ∈ chosen rm S₀ X Y Z)
    (he : shade P F s = shade P F s') (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨h,hs⟩ := chosen_iff.mp h
  obtain ⟨h',hs'⟩ := chosen_iff.mp h'
  by_cases hb : limit (L P.card) < log (primeSize p₀)
  · have hl : tall P F s p₀ = tall P F s' p₀ := congrFun (congrArg Prod.snd he) _
    rw [tall,if_pos hb,tall,if_pos hb] at hl
    have ha := step_nonneg rm sc.high h.mem h.ne hp
    have ha' := step_nonneg rm sc.high h'.mem h'.ne hp
    omega
  have hg := by_length rm hr (good_length h h' (congrArg Prod.fst he)) p₀
  change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
    step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at hg
  by_cases hf : F.mirror.act p₀ = p₀
  · rw [hf] at hg
    omega
  by_cases hm : p₀ ∈ S₀
  · rw [forced_zero rm sc.high h.mem h.ne hp hs hm,forced_zero rm sc.high h'.mem h'.ne hp hs' hm]
  have hi := ht.other (swap_iff.mpr ⟨hp,le_of_not_gt hb,hf⟩) hm
  have hv : Y < log (primeSize (F.mirror.act p₀)) := by rwa [F.mirror.size]
  rw [forced_zero rm sc.high h.mem h.ne hv hs hi,forced_zero rm sc.high h'.mem h'.ne hv hs' hi] at hg
  exact add_right_cancel hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def label (rm : Room P F H) (Y : ℝ) (s : Segment) :=
  ((low rm Y s).val,rm.common s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_match (h : Good rm X Y Z s) (h' : Good rm X Y Z s')
    (he : label rm Y s = label rm Y s') (hp : log (primeSize p₀) ≤ Y) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have hl := congrArg (fun I => (ord p₀ I:ℤ)) ha
  simp only [low,part_ord,if_pos hp,step_int rm h.mem h.ne,step_int rm h'.mem h'.ne,hb] at hl
  exact add_left_cancel hl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem label_cost (hz : 0 ≤ Z) (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (label rm Y)).card:ℝ) ≤ exp (Z + bonus F.K Z) * exp (2*H) := by
  let f (s : Segment) := (low rm Y s).val
  have hf : ((D.image f).card:ℝ) ≤ exp (Z + bonus F.K Z) := by
    apply ideal_count hz
    intro I hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨nonZeroDivisors.ne_zero (low rm Y x).property,(hd _ hx).small⟩
  have hs : D.image (label rm Y) ⊆ D.image f ×ˢ Icc 1 ⌊exp (2*H)⌋₊ := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem f hs,mem_Icc.mpr ⟨rm.common_pos (hd _ hs).mem,
      Nat.le_floor (rm.common_le (hd _ hs).mem)⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul hf (by simpa using Nat.floor_le (exp_pos (2*H)).le) (by positivity) (exp_pos _).le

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
theorem flags_card (ha : 0 ≤ a) (h : ∀ u ∈ U, ∀ σ, |logs F u σ - b| ≤ a) :
    ((U.image (flags F)).card:ℝ) ≤ (2*(a+3)+1)^F.degree := by
  let m := ⌈a+2⌉₊
  let f (u : ℂ) (σ : F.K →+* ℂ) := flags F u σ - ⌊b⌋
  have hs : U.image f ⊆ sides (fun _ => m) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hb : a+2 ≤ (m:ℝ) := Nat.le_ceil _
    have he := abs_le.mp (h _ hu σ)
    have hh := Int.lt_floor_add_one (logs F u σ)
    have hl := Int.floor_le (logs F u σ)
    have h₁ := Int.floor_le b
    have h₂ := Int.lt_floor_add_one b
    unfold f flags
    exact_mod_cast (show -(m:ℝ) ≤ (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ∧
      (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ≤ m from ⟨by linarith,by linarith⟩)
  have hc : (U.image (flags F)).card ≤ (U.image f).card := by
    apply Classes.image_refine
    intro x _ y _ he
    funext σ
    exact sub_left_inj.mp (congrFun he σ)
  apply (Nat.cast_le.mpr (hc.trans (card_le_card hs))).trans
  rw [card_sides,prod_const,card_univ,NumberField.Embeddings.card]
  push_cast
  have ht : (m:ℝ) ≤ a+3 := by
    unfold m
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a+2 by positivity)]
  unfold StableField.degree at *
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_vec (h : Good rm X Y Z s) (σ : F.K →+* ℂ) :
    log (radius F H (L P.card)) - X ≤ logs F (vec s) σ ∧
    logs F (vec s) σ ≤ log (radius F H (L P.card)) + 2 := by
  have hl : width P F H X < ‖σ (pick F (vec s))‖ :=
    lt_of_not_ge (fun he => h.spread ⟨σ,he⟩)
  have hu := picked (vec_bound rm h.mem) σ
  have hr : 0 < radius F H (L P.card) := exp_pos _
  have hp : 0 < width P F H X := mul_pos hr (exp_pos _)
  have ht := log_le_log hp hl.le
  have hq := log_le_log (hp.trans hl) hu
  rw [width,log_mul hr.ne' (exp_pos _).ne',log_exp] at ht
  rw [log_mul (by norm_num) hr.ne'] at hq
  unfold logs
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_rot (h : Good rm X Y Z c.1) (h' : Good rm X Y Z c.2) (σ : F.K →+* ℂ) :
    |logs F (rotation c) σ| ≤ X+2 := by
  have hp (s : Segment) (hs : Good rm X Y Z s) : ‖σ (pick F (vec s))‖ ≠ 0 :=
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne (vec_in rm hs.mem) hs.ne))).ne'
  change |log ‖σ (pick F (vec c.2 / vec c.1))‖| ≤ X + 2
  rw [pick_div (vec_in rm h'.mem) (vec_in rm h.mem),map_div₀,
    norm_div,log_div (hp _ h') (hp _ h)]
  change |logs F (vec c.2) σ - logs F (vec c.1) σ| ≤ X + 2
  rw [abs_le]
  constructor <;> linarith [log_vec h σ,log_vec h' σ]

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
def tickets (rm : Room P F H) (Y : ℝ) (c : Comparison) :=
  (label rm Y c.1,label rm Y c.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def matched (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  comparisons (chosen rm S₀ X Y Z) (shade P F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem match_all : matched rm S₀ X Y Z ⊆ Motion.all P :=
  shade_all (fun _ h => (chosen_iff.mp h).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ticket_count (hz : 0 ≤ Z) :
    (((matched rm S₀ X Y Z).image (tickets rm Y)).card:ℝ) ≤
      (exp (Z + bonus F.K Z) * exp (2*H))^2 := by
  let B := (chosen rm S₀ X Y Z).image (label rm Y)
  have hb : (B.card:ℝ) ≤ exp (Z + bonus F.K Z) * exp (2*H) :=
    label_cost hz fun _ hs => (chosen_iff.mp hs).1
  have hs : (matched rm S₀ X Y Z).image (tickets rm Y) ⊆ B ×ˢ B := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
    exact mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem same_rates (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (hc : c ∈ matched rm S₀ X Y Z) (hd : c' ∈ matched rm S₀ X Y Z)
    (he : tickets rm Y c = tickets rm Y c') :
    rates F (rotation c) = rates F (rotation c') := by
  have hl := match_all hc
  have hl' := match_all hd
  obtain ⟨h₁,h₂,he₁⟩ := mem_comparisons.mp hc
  obtain ⟨h₃,h₄,he₂⟩ := mem_comparisons.mp hd
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  funext p
  apply (step_iff (comparison_in rm hl) (comparison_in rm hl')
    (nz_of_unit (Motion.unit hl)) (nz_of_unit (Motion.unit hl'))).mp
  rw [by_rotation rm hl,by_rotation rm hl']
  rcases le_or_gt (log (primeSize p)) Y with hp|hp
  · rw [low_match (chosen_iff.mp h₁).1 (chosen_iff.mp h₃).1 ha hp,
      low_match (chosen_iff.mp h₂).1 (chosen_iff.mp h₄).1 hb hp]
  rw [high_match sc hr ht h₁ h₂ he₁ hp,high_match sc hr ht h₃ h₄ he₂ hp,
    sub_self,sub_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ratioCost (F : StableField) (H X Z : ℝ) :=
  (exp (Z + bonus F.K Z) * exp (2*H))^2 *
    ((2*(X+2+3)+1)^F.degree * (2*exp 1+1)^F.degree)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ratio_list (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀) :
    (((matched rm S₀ X Y Z).image rotation).card:ℝ) ≤ ratioCost F H X Z := by
  have hx : 0 ≤ X + 2 := by nlinarith [sc.enough]
  refine image_by rotation (ticket_count sc.zpos.le) (by positivity) ?_
  intro B hb he
  have hf : ∀ u ∈ B.image rotation, ∀ σ, |logs F u σ - 0| ≤ X+2 := by
    intro u hu σ
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hb hc)
    rw [sub_zero]
    exact log_rot (chosen_iff.mp h₁).1 (chosen_iff.mp h₂).1 σ
  refine count_by (fun x h => mem_image_of_mem (flags F) h)
    (flags_card hx hf) (by positivity) ?_
  intro A ha he'
  refine order_flag_size ?_ ?_ he'
  · intro x h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (ha h)
    exact ⟨comparison_in rm (match_all (hb hc)),nz_of_unit (Motion.unit (match_all (hb hc)))⟩
  intro x h y h'
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (ha h)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (ha h')
  exact same_rates sc hr ht (hb hc) (hb hd) (he _ hc _ hd)

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end
