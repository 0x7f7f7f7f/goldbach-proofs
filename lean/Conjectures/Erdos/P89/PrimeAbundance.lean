import Mathlib
import Conjectures.Erdos.P89.TerminalCleanup

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- PrimeAbundance -/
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
theorem half_range (hr : Range S₀ Λ Y) (ht : Half F S₀ T₀) : Range T₀ Λ Y :=
  hr.mono (by rw [ht.full]; exact subset_union_left)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem hit_pass (hu : U ⊆ P) :
    Passing.hits (pass F S₀ P) (U ×ˢ U) = ((pass F S₀ U).card:ℝ) := by
  unfold Passing.hits
  congr 2
  ext s
  simp only [pass,kept,mem_inter,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨hu h.1.1,hu h.1.2⟩,h.2⟩,h.1⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compare_pass (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ pass F S₀ P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, ((pass F S₀ (domain P g)).card:ℝ) := by
  refine (comparison_sum (V₀ := fun g => domain P g ×ˢ domain P g) hs hd
    (fun c h => mem_product.mpr ⟨(act_first (hs h)).1,(act_second (hs h)).1⟩)).trans ?_
  exact le_of_eq (sum_congr rfl fun g _ => hit_pass (domain_sub P g))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_domains {Γ : Finset Motion} (rm : Room P F H)
    (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hx : 0 ≤ X)
    (h₁ : ∀ g ∈ Γ, Motion.mass P g ≤ exp (-X)*P.card)
    (h₂ : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, ((pass F S₀ (domain P g)).card:ℝ) ≤
      passingRate S₀ * (exp (18-X/2)*U.card) * (P.card:ℝ)^3 := by
  have hw : 0 < passingRate S₀ := exp_pos _
  calc
    _ ≤ ∑ g ∈ Γ, passingRate S₀ * exp (18-X/2)*P.card*Motion.mass P g := by
      refine sum_le_sum fun g hg => Room.thin_pass (rm:=rm) hh hy hr (domain_sub P g) hx ?_
      rw [mul_comm]; exact h₁ _ hg
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (linear_count P h₂) (by positivity)).trans
        (le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def passCost (C X Y : ℝ) := exp 16 * (1+X/Y) * (8*C*(1+X))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_domains {Γ : Finset Motion} (rm : Room P F H)
    (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hu : ∀ g ∈ Γ, ‖g.u‖ = 1)
    (hm : ∀ g ∈ Γ, 2 ≤ Motion.mass P g ∧ exp (-X)*P.card ≤ Motion.mass P g) :
    ∑ g ∈ Γ, ((pass F S₀ (domain P g)).card:ℝ) ≤
      passingRate S₀ * passCost C X Y * (P.card:ℝ)^3 := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have hy' : 0 ≤ Y := (by positivity : (0:ℝ) ≤ 100*H^4).trans hy
  calc
    _ ≤ ∑ g ∈ Γ, passingRate S₀ * (exp 16*(1+X/Y)) * Motion.mass P g ^ 2 := by
      refine sum_le_sum fun g hg => Room.dense_pass (rm:=rm) hh hy hr (domain_sub P g) hx ?_
      rw [mul_comm]; exact (hm _ hg).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (many_matches hC hc hn hx hu hm) (by positivity)).trans
        (le_of_eq (by unfold passCost; ring))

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
theorem pass_count (rm : Room P F H)
    (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ pass F S₀ P) :
    (S.card:ℝ) ≤ passingRate S₀ * (exp (18-X/2)*(S.image rotation).card +
      passCost C X Y) * (P.card:ℝ)^3 := by
  let Γ := S.image ofPair
  let light (g : Motion) := Motion.mass P g ≤ exp (-X)*P.card
  have ht : ∀ g ∈ Γ, g.u ∈ S.image rotation ∧ ‖g.u‖ = 1 ∧ 2 ≤ Motion.mass P g := by
    intro g hg
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hg
    exact ⟨mem_image_of_mem rotation hc,Motion.unit (hs hc),mass_lower (hs hc)⟩
  have ht₁ := small_domains (Γ:=Γ.filter light) rm hh hy hr hx
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (ht _ (mem_filter.mp h).1).1)
  have ht₂ := large_domains (Γ:=Γ.filter fun g => ¬light g) rm hh hy hr hC hc hn hx
    (fun _ h => (ht _ (mem_filter.mp h).1).2.1)
    (fun _ h => ⟨(ht _ (mem_filter.mp h).1).2.2,le_of_not_ge (mem_filter.mp h).2⟩)
  have hv := add_le_add ht₁ ht₂
  rw [sum_filter_add_sum_filter_not,← add_mul,← mul_add] at hv
  exact (compare_pass hs hd).trans hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chosen_count (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Range S₀ (L P.card) Y) :
    passingRate S₀ * (P.card:ℝ)^2 / 2 ≤ (chosen rm S₀ X Y Z).card := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have he : exp (-X/5) ≤ 1/4 := by
    rw [neg_div,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [rm.min,sc.enough,add_one_le_exp (X/5)])
  have h₁ := (Room.total (rm:=rm) sc.ample sc.high hr).1
  have h₂ := (cleanup rm sc hr).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₃ : ((pass F S₀ P).card:ℝ) ≤
      (pass F S₀ P \ chosen rm S₀ X Y Z).card + (chosen rm S₀ X Y Z).card := by
    exact_mod_cast card_le_card_sdiff_add_card
  linarith [show 0 ≤ passingRate S₀ * (P.card:ℝ)^2 by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_estimate (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hb : 0 ≤ b) (hl : exp (18-b/2)*ratioCost F H X Z ≤ 1) :
    passingRate S₀ * P.card ≤ 4*shadeCost*(1+passCost C b Y)*distinctDistances P := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hg := half_range (swap_range F (L P.card) Y) ht
  let D := chosen rm S₀ X Y Z
  have h₁ : passingRate S₀ * (P.card:ℝ)^2 / 2 ≤ D.card := chosen_count rm sc hg
  have h₂ : (D.card:ℝ)^2 ≤ (D.image (shade P F)).card * ((matched rm S₀ X Y Z).card:ℝ) := by
    unfold matched
    exact_mod_cast comparisons_cs (fun s h => mem_image_of_mem (shade P F) (s:=D) h)
  have h₃ : ((D.image (shade P F)).card:ℝ) ≤ distinctDistances P * shadeCost :=
    shade_count sc hr (fun _ h => (chosen_iff.mp h).1)
  have h₄ : ((matched rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀ * (1 + passCost C b Y) * (P.card:ℝ)^3 := by
    refine (pass_count rm sc.ample sc.high hg hC hc hn hb match_all
      (fun c h => (mem_filter.mp (mem_comparisons.mp h).1).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left ((mul_le_mul_of_nonneg_left (ratio_list sc hr ht) (exp_pos _).le).trans hl) _)
      hw.le) (by positivity)
  have he := ((pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂).trans
    (mul_le_mul h₃ h₄ (by positivity) (mul_nonneg (by positivity) shade_pos.le))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < passingRate S₀ * (P.card:ℝ)^3)
  linarith only [he]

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

variable {θ θ' ξ η : ℝ}

structure Conditions (P : Finset ℂ) (F : StableField) (θ : ℝ) where
  room : Room P F (exp (3*θ))
  many : 2 ≤ P.card
  space : exp (1000000000000*θ) ≤ L P.card
  few : ratio P ≤ 1
  deg : (F.degree:ℝ) ≤ θ^3
  nonreal : Nonreal F

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_plus (hx : 0 ≤ X) : log (exp X+1) ≤ X+1 := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  nlinarith [one_le_exp_iff.mpr hx,add_one_le_exp 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_event :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, exp (1000000000000*t) ≤ L P.card →
      Scale P (exp (3*t)) (exp (10*t)) (exp (100*t)) (exp (111*t)) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 10000000 * exp (3*t)^4 ≤ exp (1000000000000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ t : ℝ in atTop, 100 * exp (3*t)^4 ≤ exp (100*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₃ : ∀ᶠ t : ℝ in atTop, 100 * exp (3*t)^2 ≤ exp (10*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₄ : ∀ᶠ t : ℝ in atTop, 1000000 * exp (100*t) + 32*(exp (111*t)+exp (100*t)) ≤
      exp (1000000000000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₅ : ∀ᶠ t : ℝ in atTop,
      71*exp (3*t)^2 + 15*((12+8*(100*t+1))*exp (3*t)) + exp (10*t) ≤ exp (11*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,h₂,h₃,h₄,h₅,eventually_ge_atTop 0] with t h₁ h₂ h₃ h₄ h₅ ht P hl
  have h₆ := exp_pos (111*t)
  have h₇ := exp_pos (100*t)
  refine ⟨h₁.trans hl,h₂,h₃,exp_le_exp.mpr (by linarith),
    by unfold limit; linarith,h₆,by linarith,?_,exp_le_exp.mpr (by linarith)⟩
  rw [← exp_sub,show 111*t-100*t = 11*t by ring]
  refine le_trans ?_ h₅
  have h₈ := log_plus (show 0 ≤ 100*t by positivity)
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ratio_cost_event :
    ∀ᶠ t : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ t^3 →
      exp (18-exp (115*t)/2)*ratioCost F (exp (3*t)) (exp (10*t)) (exp (111*t)) ≤ 1 := by
  have hg : ∀ᶠ t : ℝ in atTop,
      36 + 4*(exp (111*t) + (24+16*(111*t+1))*t^3 + 2*exp (3*t)) +
        2*(t^3*(103+10*t) + t^3*102) ≤ exp (115*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hg,eventually_ge_atTop 10] with t hg ht F hd
  unfold ratioCost
  rw [← exp_zero]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [exp_zero,max_eq_left (by linarith : 100 ≤ 10*t),max_eq_left (by linarith : 100 ≤ 10*t+1),
    max_eq_left (by linarith : 0 ≤ 100+(10*t+1+1)),max_eq_left (by norm_num : (0:ℝ) ≤ 100+1)]
  have hb : bonus F.K (exp (111*t)) ≤ (24+16*(111*t+1))*t^3 := by
    change (24+16*log (exp (111*t)+1))*(F.degree:ℝ) ≤ _
    exact mul_le_mul (by linarith [log_plus (show 0 ≤ 111*t by linarith)]) hd
      (by positivity) (by linarith)
  linarith only [hg,hb,mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 103+10*t),hd]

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

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_cost_event (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, 4*shadeCost*(1+passCost C (exp (115*t)) (exp (100*t))) ≤
      exp (160*t) := by
  have hg : ∀ᶠ t : ℝ in atTop,
      4*shadeCost*(1+exp 16*(1+exp (15*t))*(8*C*(1+exp (115*t)))) ≤ exp (160*t) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hg] with t ht
  rwa [passCost,← exp_sub,show 115*t-100*t = 15*t by ring]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_volume (ht : Half F S₀ T₀) : volume S₀ = 2*volume T₀ := by
  rw [ht.full,two_mul,← volume_mirror F T₀] 
  conv_lhs => rw [volume,sum_union ht.separate]
  rw [volume_mirror]
  change volume T₀ + volume (T₀.image F.mirror.act) = _
  rw [volume_mirror]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Main (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  swaps F (L P.card) (exp (100*θ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_count :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
    ∀ {T : Finset (Place F.K)}, Half F (Main P F t) T →
      passingRate T * P.card ≤ exp (160*t)*distinctDistances P := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  filter_upwards [scale_event,ratio_cost_event,pass_cost_event C] with t hsc hr hg P F hp T ht
  exact (terminal_estimate hp.room (hsc _ hp.space) hp.nonreal ht hC
    (by linarith) hp.many (exp_pos _).le (hr _ hp.deg)).trans
      (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conditions.Lpos (ctx : Conditions P F θ) : 0 < L P.card :=
  (exp_pos _).trans_le ctx.space

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conditions.npos (ctx : Conditions P F θ) : 0 < (P.card:ℝ) :=
  by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ctx.many

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conditions.count (ctx : Conditions P F θ) :
    (distinctDistances P:ℝ)*√(L P.card) ≤ P.card := by
  simpa only [one_mul] using (div_le_iff₀ ctx.npos).mp ctx.few

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem abundance :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      W P.card - 320*t ≤ volume (Main P F t) := by
  filter_upwards [terminal_count] with t he P F hp
  obtain ⟨T,ht⟩ := select F (L P.card) (exp (100*t))
  have h : passingRate T * √(L P.card) ≤ exp (160*t) := by
    apply le_of_mul_le_mul_right _ hp.npos
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (he hp ht) (sqrt_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp.count (exp_pos _).le)
  have hh := log_le_log (mul_pos (omega_pos T) (sqrt_pos_of_pos hp.Lpos)) h
  rw [log_mul (omega_pos T).ne' (sqrt_pos_of_pos hp.Lpos).ne',
    log_sqrt hp.Lpos.le,passingRate,log_exp,log_exp] at hh
  rw [Main,half_volume ht,W]
  linarith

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

variable {θ θ' ξ η : ℝ}

variable {ctx : Conditions P F θ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conditions.large (ctx : Conditions P F θ) :
    1000000000000*θ ≤ W P.card := by
  have h := log_le_log (exp_pos _) ctx.space
  rwa [log_exp] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conditions.upper (ctx : Conditions P F θ) (hy : High (exp (3*θ)) Y)
    (hr : Range S₀ (L P.card) Y) (hl : Y ≤ L P.card) :
    volume S₀ ≤ W P.card + 13 := by
  have hi := ctx.room.interval hy hr
  refine (hi.volume_le hl).trans ?_
  have h := log_nonneg (by linarith [hi.start] : 1 ≤ Y)
  unfold W
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tests (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  swaps F (L P.card) (exp (1000*θ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tests_raise (ht : 0 ≤ θ) (F : StableField) (P : Finset ℂ) :
    tests P F θ = raiseTo (Main P F θ) (exp (1000*θ)) := by
  ext p
  rw [tests,swap_iff,raiseTo,mem_filter,Main,swap_iff]
  have hl : exp (100*θ) ≤ exp (1000*θ) := exp_le_exp.mpr (by linarith)
  exact ⟨fun h => ⟨⟨hl.trans_lt h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

structure Abundant (P : Finset ℂ) (F : StableField) (θ : ℝ) : Prop where
  at_least : 1 ≤ θ
  scale : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ))
  many : W P.card - 1300*θ ≤ volume (tests P F θ)
  upper : volume (tests P F θ) ≤ W P.card + 13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem abundant :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      Abundant P F t := by
  filter_upwards [abundance,scale_event,eventually_ge_atTop 1] with t hm hsc ht P F hp
  have sc := hsc P hp.space
  have hb : exp (100*t) ≤ exp (1000*t) := exp_le_exp.mpr (by linarith)
  have hr : Range (Main P F t) (L P.card) (exp (100*t)) := swap_range F (L P.card) _
  refine ⟨ht,sc,?_,hp.upper (le_trans sc.high hb) (swap_range F (L P.card) _)
    ((exp_le_exp.mpr (by linarith)).trans hp.space)⟩
  have hu := raise_bound (hp.room.interval sc.high hr) hb
  rw [← tests_raise (by linarith)] at hu
  have hl := log_le_log (omega_pos _) hu
  rw [log_mul (omega_pos _).ne' (by positivity),log_mul (exp_pos _).ne' (by positivity),
    log_div (exp_pos _).ne' (exp_pos _).ne',passingRate,passingRate,
    log_exp,log_exp,log_exp,log_exp,log_exp] at hl
  linarith [hm hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_terminal :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      exp (-111*t) ≤ ratio P := by
  filter_upwards [terminal_count,scale_event,eventually_ge_atTop 7] with t hc hsc ht P F hp
  obtain ⟨T,hf⟩ := select F (L P.card) (exp (100*t))
  have sc := hsc _ hp.space
  have hm : exp (100*t) ≤ L P.card :=
    (exp_le_exp.mpr (by linarith)).trans hp.space
  have h := half_density (hp.room.interval sc.high (swap_range F (L P.card) _)) hm hf
  rw [log_exp] at h
  rw [ratio,le_div_iff₀ hp.npos]
  apply le_of_mul_le_mul_left _ (exp_pos (160*t))
  calc
    _ = exp (49*t)*P.card := by rw [← mul_assoc,← exp_add]; ring_nf
    _ ≤ passingRate T * √(L P.card)*P.card :=
      mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith)).trans h) hp.npos.le
    _ ≤ _ := by
      rw [mul_right_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc hp hf) (sqrt_nonneg _)

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- NormalizeBox -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial

variable {P V : Finset ℂ} {t H T : ℝ} {F : StableField} {m n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem geom_bound (F : StableField) :
    geomFactor F.K ≤ exp (delta F.K / 2 + 2*(F.degree:ℝ)) := by
  have hi : (1 : Ideal (𝓞 F.K)) ≠ 0 := one_ne_zero
  have h := minkowski_log hi
  have he : FractionalIdeal.absNorm (frac hi).val =
      (Ideal.absNorm (1 : Ideal (𝓞 F.K)):ℚ) := FractionalIdeal.coeIdeal_absNorm _
  rw [bound_toReal,he,logN,map_one,Nat.cast_one,Rat.cast_one,one_mul,
    Nat.cast_one,log_one,zero_add] at h
  exact h.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem balancing_rate :
    ∀ᶠ t : ℝ in atTop, ∀ (F : StableField), (F.degree:ℝ) ≤ t^3 →
      delta F.K ≤ exp t → balancingCost F (exp t) ≤ exp (exp (2*t)) := by
  have hh : ∀ᶠ t : ℝ in atTop, 1 + 2*exp (1*t) + 2*t^3 ≤ exp (2*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hh,eventually_ge_atTop 0] with t h ht F hd hδ
  rw [one_mul] at h
  let s := exp t/2 + 2*t^3 + exp t
  have hs : 1 ≤ exp s := one_le_exp_iff.mpr (by unfold s; positivity)
  have ha : geomFactor F.K * exp (exp t) ≤ exp s := by
    unfold s
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right ((geom_bound F).trans (exp_le_exp.mpr (by linarith only [hd,hδ])))
      (exp_pos _).le
  calc
    _ ≤ exp 1 * exp s := by
      unfold balancingCost
      linarith only [ha,hs,mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos s).le]
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; unfold s; linarith [exp_pos t]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem balanced_cap (hn : 0 < n) (hc : balancingCost F T ≤ exp H) :
    balancingCost F T * Erdos89.scale F.degree n ≤ radius F H (L n) := by
  rw [radius,exp_add,Erdos89.scale,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  apply mul_le_mul hc _ (exp_pos _).le (exp_pos _).le
  rw [exp_le_exp,stretch,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (log_le_L hn) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clears_one (b : BoxData P F T) {a : F.K} (ha : a ∈ b.lattice⁻¹)
    (x : ℂ) (hx : x ∈ P) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧
      IsIntegral ℤ ((m:ℂ) * ((a:ℂ)*(b.u*x+b.v))) := by
  obtain ⟨m,hm,hmt,hmem⟩ := b.clears x hx
  have h := FractionalIdeal.mul_mem_mul ha hmem
  rw [inv_mul_cancel₀ b.nonzero] at h
  obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F.K)⁰).mp h
  refine ⟨m,hm,hmt,?_⟩
  have hc : IsIntegral ℤ (F.evalC z) :=
    (RingOfIntegers.isIntegral_coe z).map (RingHom.toIntAlgHom F.K.subtype)
  have he : F.evalC z = (m:ℂ) * ((a:ℂ)*(b.u*x+b.v)) := by
    change F.K.subtype (algebraMap (𝓞 F.K) F.K z) = _
    rw [hz,map_mul,map_mul,map_natCast,mul_left_comm]
    rfl
  rwa [← he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normalize (b : BoxData P F T) (hp : 0 < P.card)
    (hh : 100 ≤ H) (hd : (F.degree:ℝ) ≤ H) (ht : T ≤ H)
    (hc : balancingCost F T ≤ exp H) :
    ∃ u v : ℂ, u ≠ 0 ∧ Nonempty (Room (Progress.copy P u v) F H) := by
  obtain ⟨a,ha,hne,hsmall⟩ := b.multiplier hp
  let u := (a:ℂ)*b.u
  let v := (a:ℂ)*b.v
  have hu : u ≠ 0 := mul_ne_zero (F.K.subtype.injective.ne hne) b.hu
  let A := Progress.copy P u v
  have he (x : ℂ) : u*x+v = (a:ℂ)*(b.u*x+b.v) := by unfold u v; ring
  have hclear : ∀ y ∈ A, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*y) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [he]
    obtain ⟨m,hm,hm',hi⟩ := clears_one b ha x hx
    exact ⟨m,hm,hm'.trans (exp_le_exp.mpr ht),hi⟩
  choose! m hm hle hi using hclear
  refine ⟨u,v,hu,⟨hh,hd,b.discr.trans ht,m,hm,hle,hi,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [he,copy_card P hu]
  refine ⟨a * (⟨b.u*x+b.v,b.image x hx⟩:F.K),rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (b.bounded _ hx σ) (norm_nonneg _)).trans
    ((hsmall σ).le.trans (balanced_cap hp hc))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def exponent : ℝ := 1/100000000000000

structure Start (P : Finset ℂ) (F : StableField) (t : ℝ) where
  room : Room P F (exp (2*t))
  many : 4 ≤ P.card
  space : exp (100000000000000*t) ≤ L P.card
  deg : (F.degree:ℝ) ≤ t^3
  nonreal : Nonreal F
  large : 100 ≤ t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem admissible_space (ha : Admissible P exponent t) :
    exp (100000000000000*t) ≤ L P.card := by
  rw [← le_log_iff_exp_le (L_pos (by have := ha.1; omega))]
  have h := ha.2.1
  unfold exponent W at h
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normalize_admissible :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ 1 →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧ Nonempty (Start (Progress.copy P u v) F t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp nonreal_of_few
  have h₁ : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (2*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [balancing_rate,h₁,eventually_ge_atTop 100,eventually_ge_atTop (N:ℝ)]
    with t hc h₁ ht hN' P ha hp
  have hs := admissible_space ha
  obtain ⟨hn,_,F,hd,⟨b⟩⟩ := ha
  have hz : 0 < P.card := by omega
  have h₂ : 100000000000000*t + 1 ≤ 2*(P.card:ℝ) - 1 :=
    ((add_one_le_exp _).trans hs).trans (log_le_sub_one_of_pos (by positivity))
  have hn' : N ≤ P.card := by exact_mod_cast (show (N:ℝ) ≤ P.card by linarith)
  have h₄ : 4 ≤ P.card := by exact_mod_cast (show (4:ℝ) ≤ P.card by linarith)
  obtain ⟨u,v,hu,⟨rm⟩⟩ := normalize b hz (by linarith [add_one_le_exp (2*t)])
    (hd.trans h₁) (exp_le_exp.mpr (by linarith)) (hc _ hd b.discr)
  have he := copy_card P hu v
  have hq := hN P.card hn' _ he ((scaled_ratio P hu v).trans hp) F (fun _ h => rm.field h)
  exact ⟨u,v,F,hu,⟨rm,he.symm ▸ h₄,by rwa [he],hd,hq,ht⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_log (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n ≤ 2*m) : L n ≤ L m + 1 := by
  apply (L_mono hn h).trans
  rw [L,L,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),add_comm]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_stretch (F : StableField) (h : L n ≤ L m + 1) :
    stretch F (L n) ≤ stretch F (L m) + 1 := by
  rw [stretch,stretch]
  have hd := dim_one F
  have hd' : 0 < (F.degree:ℝ) := by linarith
  rw [div_le_iff₀ hd',add_mul,div_mul_cancel₀ _ hd'.ne']
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grow_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 1+x ≤ y) : 1 + exp x ≤ exp y := by
  apply le_trans _ (exp_le_exp.mpr hy)
  rw [exp_add]
  have := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos x).le
  linarith [one_le_exp_iff.mpr hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Start.conditions (s : Start P F t) (hs : V ⊆ P) (hv : P.card ≤ 2*V.card)
    (hr : ratio V ≤ 1) : Nonempty (Conditions V F t) := by
  have hn := s.many
  have ht := s.large
  have hl := half_log (by omega : 1 ≤ P.card) (by omega : 1 ≤ V.card) hv
  have hh : 1 + exp (2*t) ≤ exp (3*t) :=
    grow_exp (by linarith) (by linarith)
  have he : exp (2*t) ≤ exp (3*t) := by linarith
  let r := s.room
  have rm : Room V F (exp (3*t)) := {
    min := r.min.trans he
    dim := r.dim.trans he
    disc := r.disc.trans he
    den := r.den
    pos := fun _ h => r.pos _ (hs h)
    den_le := fun _ h => (r.den_le _ (hs h)).trans (exp_le_exp.mpr he)
    ok := fun _ h => r.ok _ (hs h)
    cap := fun _ h => (r.cap _ (hs h)).mono (by
      rw [radius,radius,exp_le_exp]
      linarith only [hh,half_stretch F hl]) }
  refine ⟨rm,by omega,?_,hr,s.deg,s.nonreal⟩
  have hw : 1 + exp (1000000000000*t) ≤ exp (100000000000000*t) :=
    grow_exp (by linarith) (by linarith)
  linarith only [hw,s.space,hl]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Rotation.Signal.Wide.Terminal.Rebox
namespace Erdos89
open Growth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_bound : Erdos89.Terminal exponent := by
  have he : ∀ᶠ t : ℝ in atTop, 111*t ≤ exp (110*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [normalize_admissible,Rotation.Signal.Wide.Terminal.box_terminal,he,
    eventually_ge_atTop 0] with t hn hh he ht P ha
  by_cases hr : ratio P ≤ 1
  · obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn P ha hr
    have hq : ratio (Progress.copy P u v) = ratio P := ratio_direct hu _ _
    obtain ⟨ctx⟩ := s.conditions Subset.rfl (by omega) (hq.le.trans hr)
    rw [← hq]
    apply le_trans _ (hh ctx)
    rw [exp_le_exp,neg_mul,neg_le_neg_iff,← exp_nat_mul]
    push_cast
    exact he
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (le_of_not_ge hr)

end Erdos89
end
end
