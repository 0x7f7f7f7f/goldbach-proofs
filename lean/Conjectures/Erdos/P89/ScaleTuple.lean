import Mathlib
import Conjectures.Erdos.P89.Eliminate
import Conjectures.Erdos.P89.LocalCountable

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- ScaleTuple -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def split (v : ι → ℂ) : ι × Bool → ℝ := fun i =>
  if i.2 then (v i.1).im else (v i.1).re

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def collect (x : ι × Bool → ℝ) : ι → ℂ := fun i => ⟨x (i,false),x (i,true)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem split_collect (x : ι × Bool → ℝ) : split (collect x) = x := by
  funext i
  rcases i with ⟨i,_|_⟩ <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem collect_split (v : ι → ℂ) : collect (split v) = v := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem continuous_collect : Continuous (collect (ι := ι)) := by
  refine continuous_pi fun i => ?_
  have he (x : ι × Bool → ℝ) : collect x i =
      (x (i,false):ℂ) + (x (i,true):ℂ) * Complex.I := (Complex.re_add_im (collect x i)).symm
  simp_rw [he]
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def CPoly (f : (ι → ℂ) → ℂ) (d : ℕ) (X : ℝ) :=
  Poly (fun x => (f (collect x)).re) d X ∧ Poly (fun x => (f (collect x)).im) d X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CPoly.lin {a : ι → ℤ} (ha : Sized a X) :
    CPoly (fun v => form v a) 1 (Fintype.card ι*X) := by
  have h (b : Bool) : Poly
      (fun x : ι × Bool → ℝ => ∑ i, (a i:ℝ)*x (i,b)) 1 (Fintype.card ι*X) := by
    have h₀ (i : ι) : Poly (fun x : ι × Bool → ℝ => (a i:ℝ)*x (i,b)) 1 X := by
      have hh := (Elim.Poly.const (ι := ι × Bool) (a i) 0).mul (Poly.var (i,b))
      simpa using hh.mono (le_refl _) ((mul_one _).le.trans (ha i))
    simpa using (Poly.sum (s := univ) (b := fun _ : ι => X)
      (f := fun i x => (a i:ℝ)*x (i,b)) (fun i _ => h₀ i))
  constructor
  · simpa [form,Complex.re_sum,collect] using h false
  · simpa [form,Complex.im_sum,collect] using h true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CPoly.sub (hf : CPoly f d X) (hg : CPoly g d Y) :
    CPoly (fun v => f v - g v) d (X+Y) := by
  constructor
  · simpa only [Complex.sub_re] using hf.1.sub hg.1
  · simpa only [Complex.sub_im] using hf.2.sub hg.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CPoly.mul (hf : CPoly f d X) (hg : CPoly g k Y) :
    CPoly (fun v => f v * g v) (d+k) (2*(X*Y)) := by
  rw [two_mul]
  constructor
  · simpa only [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2)
  · simpa only [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CPoly.norm (hf : CPoly f d X) :
    Poly (fun x => ‖f (collect x)‖^2) (d+d) (2*X^2) := by
  rw [two_mul,sq X]
  simpa only [Complex.sq_norm,Complex.normSq_apply] using (hf.1.mul hf.1).add (hf.2.mul hf.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CPoly.raise (hf : CPoly f d X) (hd : d ≤ k) (hx : X ≤ Y) :
    CPoly f k Y := ⟨hf.1.mono hd hx,hf.2.mono hd hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CPoly.pin (i : ι) (n : ℕ) :
    CPoly (fun v => v i - n) 1 (1+n) := by
  apply CPoly.sub
  · exact ⟨Poly.var (i,false),Poly.var (i,true)⟩
  · constructor
    · simpa using Elim.Poly.const (ι := ι × Bool) (n:ℤ) 1
    · simpa using (Elim.Poly.const (ι := ι × Bool) 0 1).mono le_rfl (show |((0:ℤ):ℝ)| ≤ n by simp)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}

namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bot (m : Model Q ι X) (s : Segment) (v : ι → ℂ) :=
  form v (m.den s.1) * form v (m.den s.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def top (m : Model Q ι X) (s : Segment) (v : ι → ℂ) :=
  form v (m.num s.1) * form v (m.den s.2) - form v (m.num s.2) * form v (m.den s.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cross (m : Model Q ι X) (s t : Segment) (v : ι → ℂ) := m.top s v * m.bot t v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def residual (m : Model Q ι X) (c : Comparison) (v : ι → ℂ) : ℝ :=
  (‖m.cross c.1 c.2 v‖^2 - ‖m.cross c.2 c.1 v‖^2)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.bot (h : m₀.Valid y₀ v) (hs : s ∈ Q.offDiag) : m₀.bot s v ≠ 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  exact mul_ne_zero (h _ h₁).1 (h _ h₂).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.top (h : m₀.Valid y₀ v) (hs : s ∈ Q.offDiag) :
    m₀.top s v = (y₀ s.1 - y₀ s.2) * m₀.bot s v := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  rw [Model.top,Model.bot,(h _ h₁).2,(h _ h₂).2]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.residual (h : m₀.Valid y₀ v) (hc : c ∈ Motion.all Q) :
    m₀.residual c v = 0 ↔ dist (y₀ c.1.1) (y₀ c.1.2) = dist (y₀ c.2.1) (y₀ c.2.2) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  rw [Model.residual,sq_eq_zero_iff,sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),cross,cross,h.top hs,h.top ht,
    mul_assoc,mul_assoc,mul_comm (m₀.bot c.2 v),norm_mul,norm_mul (y₀ c.2.1 - y₀ c.2.2),
    mul_left_inj' (norm_ne_zero_iff.mpr (mul_ne_zero (h.bot hs) (h.bot ht))),
    dist_eq_norm,dist_eq_norm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fee (K : ℝ) : ℝ := 2*((2*K^2+2*K^2)*(2*K^2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def equationCost (K : ℝ) := (2*fee K^2+2*fee K^2)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bot_poly (m : Model Q ι X) (hs : s ∈ Q.offDiag) :
    CPoly (m.bot s) 2 (2 * (Fintype.card ι*X)^2) := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  rw [sq]
  exact (CPoly.lin (m.den_le _ h₁)).mul (CPoly.lin (m.den_le _ h₂))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_poly (m : Model Q ι X) {t : Segment} (hs : s ∈ Q.offDiag) (ht : t ∈ Q.offDiag) :
    CPoly (m.cross s t) 4 (fee (Fintype.card ι*X)) := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  have hu := (CPoly.lin (m.num_le _ h₁)).mul (CPoly.lin (m.den_le _ h₂))
  have hv := (CPoly.lin (m.num_le _ h₂)).mul (CPoly.lin (m.den_le _ h₁))
  unfold cross top
  simpa only [fee,sq] using (hu.sub hv).mul (m.bot_poly ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem residual_poly (m : Model Q ι X) (hc : c ∈ Motion.all Q) :
    Poly (fun x => m.residual c (collect x)) 16 (equationCost (Fintype.card ι*X)) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  have h := (m.cross_poly hs ht).norm.sub (m.cross_poly ht hs).norm
  simpa only [residual,equationCost,sq] using h.mul h

end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}

namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def energy (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) : ℝ :=
  ‖form w (m.num p)‖^2 +
  ‖form w (m.num t) - form w (m.den t)‖^2 +
  (∑ i ∈ I, ‖w i - v i‖^2) +
  ∑ c ∈ Motion.all Q, m.residual c w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_nonneg (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) :
    0 ≤ m.energy I v p t w := by
  unfold energy residual
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Anchored.energy_iff (h : m₀.Anchored I v p t) (hw : m₀.Valid (m₀.output w) w) :
    m₀.energy I v p t w = 0 ↔ m₀.Constraints I v p t w := by
  have hz (c : Comparison) (_ : c ∈ Motion.all Q) : 0 ≤ m₀.residual c w := sq_nonneg _
  rw [energy,add_eq_zero_iff_of_nonneg (by positivity) (sum_nonneg hz), add_eq_zero_iff_of_nonneg (by positivity) (by positivity), add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sum_eq_zero_iff_of_nonneg hz,
    (hw _ h.first).2,(hw _ h.second).2]
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,mul_eq_zero,(hw _ h.first).1,or_false,
    mul_eq_right₀ (hw _ h.second).1]
  simp only [Constraints,Preserves]
  have ht : (∀ c ∈ Motion.all Q, m₀.residual c w = 0) ↔ Preserves Q (m₀.output w) :=
    forall_congr' (fun _ => forall_congr' fun hc => hw.residual hc)
  rw [ht]
  unfold Preserves
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Anchored.energy_zero (h : m₀.Anchored I v p t) :
    m₀.energy I v p t (collect (split v)) = 0 :=
  (h.energy_iff h.good).mpr ⟨fun _ _ => rfl,h.zero,h.one,h.equal⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Anchored.thin (h : m₀.Anchored I v p t) :
    Thin (fun x => m₀.energy I v p t (collect x)) (split v) := by
  refine ⟨_, (Set.countable_pi (fun _ : ι => Algebraic.countable ℚ ℂ)).image split, ?_⟩
  have hc : Tendsto collect (𝓝 (split v)) (𝓝 v) := continuous_collect.continuousAt
  filter_upwards [hc.eventually h.nearby] with x hx hz
  exact ⟨collect x,hx.2 ((h.energy_iff hx.1).mp hz),split_collect x⟩

end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}

namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def energyCost (r n X : ℝ) :=
  2*(r*X)^2 + 2*(r*X+r*X)^2 + r*(2*(1+n)^2) + n^4 * equationCost (r*X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energyCost_nonneg (r n X : ℝ) (hr : 0 ≤ r) : 0 ≤ energyCost r n X := by
  unfold energyCost equationCost
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem all_card (Q : Finset ℂ) : (Motion.all Q).card ≤ Q.card^4 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,offDiag_card,show Q.card^4 = Q.card^2 * Q.card^2 by ring,sq]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Anchored.energy_poly (h : m₀.Anchored I v p t) :
    Poly (fun x => m₀.energy I v p t (collect x)) 16 (energyCost (Fintype.card ι) Q.card X) := by
  have h₁ := (CPoly.lin (m₀.num_le p h.first)).norm
  have h₂ := ((CPoly.lin (m₀.num_le t h.second)).sub (CPoly.lin (m₀.den_le t h.second))).norm
  have h₃ : Poly (fun x => ∑ i ∈ I, ‖collect x i - v i‖^2)
      16 (Fintype.card ι*(2*(1+(Q.card:ℝ))^2)) := by
    refine (Poly.sum (s := I) (f := fun i x => ‖collect x i - v i‖^2)
      (b := fun _ => 2*(1+(Q.card:ℝ))^2) (d := 16) ?_).mono le_rfl ?_
    · intro i hi
      obtain ⟨n, hn, he⟩ := h.pins i hi
      rw [he]
      exact (CPoly.pin i n).norm.mono (by decide) (by gcongr)
    · rw [sum_const,nsmul_eq_mul]
      gcongr
      exact card_le_univ _
  have h₄ : Poly (fun x => ∑ c ∈ Motion.all Q, m₀.residual c (collect x))
      16 ((Q.card:ℝ)^4 * equationCost (Fintype.card ι*X)) := by
    refine (Poly.sum (s := Motion.all Q) (f := fun c x => m₀.residual c (collect x))
      (b := fun _ => equationCost (Fintype.card ι*X))
      (fun c hc => m₀.residual_poly hc)).mono le_rfl ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast all_card Q) (sq_nonneg _)
  exact (((h₁.add h₂).mono (by decide) le_rfl).add h₃).add h₄

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rootBound (r n : ℕ) (X : ℝ) : ℝ :=
  matrixCost ((17 * (r*2) + 2) ^ (r*2)) (1 + energyCost r n X * 16)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Anchored.roots (h : m₀.Anchored I v p t) (j : ι × Bool) :
    Root (split v j) (rootBound (Fintype.card ι) Q.card X) := by
  obtain ⟨a,ha,hz,hs⟩ := h.energy_poly.eliminate h.energy_zero
    (fun _ => m₀.energy_nonneg ..) h.thin j
  refine ⟨a,ha,hz,fun k => (hs k).trans ?_⟩
  simpa only [Fintype.card_prod,Fintype.card_bool,rootBound] using
    (cost_le (ι × Bool) (energyCost_nonneg (Fintype.card ι) Q.card X (by positivity)))

end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem root_eval {K : Type} [Field K] (σ : K →+* ℂ) {z : K} (hz : σ z = a)
    (hp : P₀.eval₂ (Int.castRingHom ℝ) a = 0) :
    P₀.eval₂ (Int.castRingHom K) z = 0 := by
  apply σ.injective
  rw [hom_eval₂,hz,map_zero]
  have hh := congrArg Complex.ofRealHom hp
  rw [hom_eval₂,map_zero] at hh
  convert hh using 2
  exact Subsingleton.elim _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Root_clear (h : Root a H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H ∧ IsIntegral ℤ ((m:ℂ) * a) := by
  obtain ⟨p,hp,hz,hh⟩ := h
  refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hh _
  have hu : aeval (a:ℂ) p = 0 := root_eval (RingHom.id ℂ) rfl hz
  have hi := isIntegral_leadingCoeff_smul _ _ hu
  rw [zsmul_eq_mul] at hi
  rcases Int.natAbs_eq p.leadingCoeff with h | h
  · rwa [h,Int.cast_natCast] at hi
  · rwa [h,Int.cast_neg,Int.cast_natCast,neg_mul,IsIntegral.neg_iff] at hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Root_conjugate (h : Root a H) {K : Type} [Field K] (σ τ : K →+* ℂ) {z : K}
    (hz : σ z = a) : ‖τ z‖ ≤ H+1 := by
  obtain ⟨p,hp,h₀,hh⟩ := h
  let q := p.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hr : q.IsRoot (τ z) := by
    unfold q
    rw [IsRoot,eval_map]
    have hu := congrArg τ (root_eval σ hz h₀)
    rw [hom_eval₂,map_zero] at hu
    convert hu using 2
    exact Subsingleton.elim _ _
  have hx := hr.norm_lt_cauchyBound hq
  have h₁ : (1:ℝ) ≤ ‖q.leadingCoeff‖ := by
    unfold q
    rw [leadingCoeff_map_of_injective hinj,
      Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have h₂ : (↑((range q.natDegree).sup fun i => ‖q.coeff i‖₊):ℝ) ≤ H := by
    have hh₀ := (abs_nonneg _).trans (hh 0)
    rw [← Real.coe_toNNReal H hh₀,NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i _
    unfold q
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hh₀,coe_nnnorm,coeff_map,Int.coe_castRingHom,
      Complex.norm_intCast]
    exact hh _
  refine (NNReal.coe_le_coe.mpr hx.le).trans ?_
  rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnnorm]
  exact add_le_add_left ((div_le_self (by positivity) h₁).trans h₂) _
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.bound (h : Capped F x H) (hx : x ∈ F.K) (σ : F.K →+* ℂ) :
    ‖σ ⟨x,hx⟩‖ ≤ H := by
  obtain ⟨z, rfl, h⟩ := h
  exact h σ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral_I : IsIntegral ℤ Complex.I :=
  IsIntegral.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isIntegral_one.neg)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cap_complex (hx : x ∈ F.K) (hr : Root x.re H) (hi : Root x.im H) :
    Capped F x (2*(H+1)) := by
  let L := algebraicClosure F.K ℂ
  have hm : x ∈ L := L.algebraMap_mem ⟨x,hx⟩
  have hm' : conj x ∈ L := L.algebraMap_mem ⟨_,F.stable x hx⟩
  have hi' : Complex.I ∈ L := mem_algebraicClosure_iff.mpr
    (IsIntegral.isAlgebraic (integral_I.tower_top (A := F.K)))
  have ht : (2:ℂ) ∈ L := by simpa using L.natCast_mem 2
  have hr' : (x.re:ℂ) ∈ L := by
    rw [Complex.re_eq_add_conj]
    exact L.div_mem (L.add_mem hm hm') ht
  have hs' : (x.im:ℂ) ∈ L := by
    rw [Complex.im_eq_sub_conj]
    exact L.div_mem (L.sub_mem hm hm') (L.mul_mem ht hi')
  let r : L := ⟨_,hr'⟩
  let s : L := ⟨_,hs'⟩
  let i : L := ⟨_,hi'⟩
  refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
  obtain ⟨τ,hτ⟩ := extend_to_complex (L := L) σ
  have hi₂ : i^2 = -1 := by
    apply L.val.injective
    rw [map_pow,map_neg,map_one]
    exact Complex.I_sq
  have hi₁ : ‖τ i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow,← map_pow,hi₂,map_neg,map_one,norm_neg,norm_one,one_pow]
  have he : algebraMap F.K L ⟨x,hx⟩ = r + s*i := by
    apply L.val.injective
    rw [map_add,map_mul]
    exact (Complex.re_add_im x).symm
  rw [← hτ,he,map_add,map_mul,two_mul]
  refine (norm_add_le _ _).trans (add_le_add (Root_conjugate hr L.val.toRingHom τ rfl) ?_)
  rw [norm_mul,hi₁,mul_one]
  exact Root_conjugate hi L.val.toRingHom τ rfl
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral_mul_of_dvd {m n : ℕ} (hd : m ∣ n) (hx : IsIntegral ℤ ((m:ℂ)*x)) :
    IsIntegral ℤ ((n:ℂ)*x) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.cast_mul,mul_comm _ (k:ℂ),mul_assoc]
  exact (isIntegral_natCast k).mul hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.scale (h : Capped F x H) (n : ℕ) :
    Capped F ((n:ℂ)*x) (n*H) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tuple_clear (hv : ∀ j, Root (split β j) H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H^(Fintype.card ι * 2) ∧
      ∀ i, IsIntegral ℤ ((m:ℂ)*β i) := by
  choose d hd h₁ h₂ using fun j => Root_clear (hv j)
  let m := ∏ i, d i
  refine ⟨m,prod_pos fun i _ => hd i,?_,fun i => ?_⟩
  · calc
      _ = ∏ i, (d i:ℝ) := by simp [m]
      _ ≤ ∏ _ : ι × Bool, H := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h₁ i
      _ = _ := by simp
  · have hs (j) : IsIntegral ℤ ((m:ℂ) * (split β j:ℂ)) :=
      integral_mul_of_dvd (dvd_prod_of_mem d (mem_univ _)) (h₂ j)
    have he := (hs (i,false)).add ((hs (i,true)).mul integral_I)
    rw [mul_assoc,← mul_add] at he
    exact (show (split β (i,false):ℂ) + (split β (i,true):ℂ)*Complex.I = β i from
      Complex.re_add_im _ ) ▸ he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scale_tuple (hv : ∀ j, Root (split β j) H) (hh : 0 ≤ H) (hf : ∀ i, β i ∈ F.K) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IsIntegral ℤ ((m:ℂ)*β i) ∧
      Capped F ((m:ℂ)*β i) (H^(Fintype.card ι*2) * (2*(H+1))) := by
  obtain ⟨m, hm, hm',ht⟩ := tuple_clear hv
  refine ⟨m,hm,fun i => ⟨ht i,?_⟩⟩
  have h := cap_complex (hf i) (hv (i,false)) (hv (i,true))
  exact (h.scale m).mono (mul_le_mul_of_nonneg_right hm' (by positivity))
end Erdos89.Progress

end
end


/- IntegralImage -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.nonneg (h : Capped F x H) : 0 ≤ H :=
  (norm_nonneg _).trans (h.bound h.mem F.K.subtype)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.add (h : Capped F x H) (k : Capped F y J) : Capped F (x+y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b,rfl,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.sub (h : Capped F x H) (k : Capped F y J) : Capped F (x-y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a-b,rfl,fun σ => ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.mul (h : Capped F x H) (k : Capped F y J) : Capped F (x*y) (H*J) := by
  have hp := h.nonneg
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a*b,rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact mul_le_mul (ha σ) (hb σ) (norm_nonneg _) hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.int (z : ℤ) : Capped F (z:ℂ) |(z:ℝ)| :=
  ⟨(z:F.K),by simp,fun σ => by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.sum {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Capped F (a i) H) : Capped F (∑ i ∈ s, a i) (s.card*H) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun σ => by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ H]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Capped.prod {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Capped F (a i) H) : Capped F (∏ i ∈ s, a i) (H^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun σ => by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.sum {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Whole F (a i) H) : Whole F (∑ i ∈ s, a i) (s.card*H) :=
  ⟨IsIntegral.sum a fun i hi => (h i hi).1,Capped.sum fun i hi => (h i hi).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.prod {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Whole F (a i) H) : Whole F (∏ i ∈ s, a i) (H^s.card) :=
  ⟨IsIntegral.prod a fun i hi => (h i hi).1,Capped.prod fun i hi => (h i hi).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.mul (h : Whole F x H) (k : Whole F y J) : Whole F (x*y) (H*J) :=
  ⟨h.1.mul k.1,h.2.mul k.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.sub (h : Whole F x H) (k : Whole F y J) : Whole F (x-y) (H+J) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.mono (h : Whole F x H) (he : H ≤ J) : Whole F x J :=
  ⟨h.1,h.2.mono he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Whole.linear (hv : ∀ i, Whole F (β i) H) {a : ι → ℤ} (ha : Sized a X) :
    Whole F (form β a) (Fintype.card ι*(X*H)) := by
  rw [← card_univ]
  apply Whole.sum
  intro i _
  exact Whole.mul ⟨isIntegral_intCast _, (Capped.int _).mono (ha i)⟩ (hv i)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scaled_form (a : ι → ℤ) (m : ℕ) :
    form (fun i => (m:ℂ)*v i) a = (m:ℂ)*form v a := by
  simp only [form,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.scale (h : m₀.Valid y₀ v) (hm : 0 < m) :
    m₀.Valid y₀ (fun i => (m:ℂ)*v i) := by
  intro x hx
  rw [scaled_form,scaled_form,(h x hx).2,mul_left_comm _ (y₀ x)]
  exact ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (h x hx).1,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Valid.clear (h : m₀.Valid y₀ v) (hv : ∀ i, Whole F (v i) H)
    (hh : Fintype.card ι*(X*H) ≤ J) (hj : 1 ≤ J) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ p ∈ Q, Whole F (z * y₀ p) (J^k) := by
  let D := Q.image m₀.den
  let z := ∏ a ∈ D, form v a
  have hz : z ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (h x hx).1
  refine ⟨z,hz,fun x hx => ?_⟩
  have hd : m₀.den x ∈ D := mem_image_of_mem _ hx
  have hp : Whole F (∏ a ∈ D.erase (m₀.den x), form v a) (J^(D.erase (m₀.den x)).card) := by
    apply Whole.prod
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_of_mem_erase ha)
    exact (Whole.linear hv (m₀.den_le _ hp)).mono hh
  have hu := hp.mul ((Whole.linear hv (m₀.num_le _ hx)).mono hh)
  have he : (D.erase (m₀.den x)).card + 1 ≤ k := by
    rw [card_erase_of_mem hd,Nat.sub_add_cancel (card_pos.mpr ⟨_,hd⟩)]
    exact hk
  rw [(h x hx).2,mul_comm (y₀ x),← mul_assoc,prod_erase_mul _ _ hd,← pow_succ] at hu
  exact hu.mono (pow_le_pow_right₀ hj he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tupleCost (r n : ℕ) (X : ℝ) : ℝ :=
  rootBound r n X ^ (r*2) * (2*(rootBound r n X+1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def perForm (r n : ℕ) (X : ℝ) := 1 + r*(X*tupleCost r n X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rootBound_nonneg (r n : ℕ) (X : ℝ) : 0 ≤ rootBound r n X := by
  have := energyCost_nonneg (r:ℝ) n X (by positivity)
  unfold rootBound Elim.matrixCost
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tupleCost_nonneg (r n : ℕ) (X : ℝ) : 0 ≤ tupleCost r n X := by
  have := rootBound_nonneg r n X
  unfold tupleCost
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem perForm_one (r n : ℕ) (hX : 0 ≤ X) : 1 ≤ perForm r n X := by
  have := tupleCost_nonneg r n X
  exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Anchored.clear (h : m₀.Anchored I v p t) (h₀ : m₀.Valid y₀ v) (hX : 0 ≤ X)
    (hf : ∀ x ∈ Q, y₀ x ∈ F.K) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x ∈ Q, Whole F (z * y₀ x) ((perForm (Fintype.card ι) Q.card X)^k) := by
  have hm : ∀ i, v i ∈ F.K := h.rigid.mem h.good h.pins fun x hx => (h₀.out hx).symm ▸ hf x hx
  obtain ⟨m,hm,hs⟩ := scale_tuple h.roots (rootBound_nonneg ..) hm
  exact (h₀.scale hm).clear hs (le_add_of_nonneg_left zero_le_one) (perForm_one _ _ hX) hk

end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Minimal (P : Finset ℂ) (F : StableField) : Prop :=
  ∀ E : Subfield ℂ, Over P E → F.K ≤ E

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem minimal_field (h : Over P (coord P H)) (ha : FieldModel P R) :
    ∃ F : StableField, (F.degree:ℝ) ≤ R ∧ Minimal P F ∧ Over P F.K := by
  obtain ⟨G,hg,⟨g⟩⟩ := ha
  have hg' : Over P G.K := ⟨g.u,g.v,g.hu,g.image⟩
  let f : coord P H →ₗ[ℚ] G.K := (Subfield.inclusion (coord_le hg')).toRatAlgHom.toLinearMap
  have hf : Function.Injective f := (Subfield.inclusion (coord_le (H := H) hg')).injective
  letI : FiniteDimensional ℚ (coord P H) := FiniteDimensional.of_injective f hf
  letI : NumberField (coord P H) := {}
  refine ⟨⟨coord P H,stable_coord⟩,?_,fun E he => coord_le he,h⟩
  exact (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)).trans hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Ready (n : ℕ) : Prop :=
  2 ≤ n ∧ Model.Enough n ∧ ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∃ F : StableField, (F.degree:ℝ) ≤ 100 * W n ^ 2 ∧ Minimal P F ∧ Over P F.K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ready : ∀ᶠ n in atTop, Ready n := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [eventually_ge_atTop 2,Model.enough,Scale.eventually_large C (by linarith)]
    with n hn ha hs
  refine ⟨hn,ha,?_⟩
  rintro P rfl hp
  have hr : Scale.Regime P (W P.card / 100) C := ⟨hs,hp,hC⟩
  exact minimal_field hr.over (ha P rfl hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def normalize (p t x : ℂ) := (t-p)⁻¹ * x + (-(t-p)⁻¹*p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normalize_eq (p t x : ℂ) : normalize p t x = (x-p)/(t-p) := by
  rw [normalize,div_eq_inv_mul,mul_sub,neg_mul,← sub_eq_add_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normalize_mem {E : Subfield ℂ} (ho : Over P E) (hp : p ∈ P) (ht : t ∈ P) (hx : x ∈ P) :
    normalize p t x ∈ E := by
  obtain ⟨u,v,hu,h⟩ := ho
  have hy := E.div_mem (E.sub_mem (h _ hx) (h _ hp)) (E.sub_mem (h _ ht) (h _ hp))
  rwa [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ hu,← normalize_eq] at hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem affine_dist (u v x y : ℂ) : dist (u*x+v) (u*y+v) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem affine_preserves (u v : ℂ) : Model.Preserves P (fun x => u*x + v) := by
  intro c hc
  rw [affine_dist,affine_dist,show dist c.1.1 c.1.2 = dist c.2.1 c.2.2 from
    (mem_comparisons.mp hc).2.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem affine_inj (h : x ≠ 0) (v : ℂ) : Function.Injective (fun p => x*p+v) := by
  exact fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Minimal.affine (h : Minimal P F) (hu : x ≠ 0) (v : ℂ) :
    Minimal (P.image fun p => x*p + v) F := by
  rintro E ⟨a,b,ha,he⟩
  refine h E ⟨a*x,a*v+b,mul_ne_zero ha hu,fun p hp => ?_⟩
  simpa [mul_add,mul_assoc,add_assoc] using he _ (mem_image_of_mem _ hp)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Low (P : Finset ℂ) (B : ℝ) :=
  ∃ (F : StableField) (u v : ℂ), u ≠ 0 ∧ (F.degree:ℝ) ≤ 100 * W P.card^2 ∧ Minimal P F ∧
    ∀ x ∈ P, Whole F (u*x+v) B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Low.mono (h : Low P X) (he : X ≤ Y) : Low P Y := by
  obtain ⟨F,u,v,hu,hf,hm,h⟩ := h
  exact ⟨F,u,v,hu,hf,hm,fun x hx => (h x hx).mono he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def chartHeight (r n m k : ℕ) := (Model.perForm r n (6 * (4 * (m:ℝ)^8)^3))^k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chart.low (a : Chart P ι) (h : Q ⊆ P) (hx : x ∈ P)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x)) (hq : ratio Q ≤ 1)
    (hd : Ready Q.card) :
    Low Q (chartHeight (Fintype.card (Params ι)) Q.card P.card a.A.card) := by
  obtain ⟨hn,hen,hf⟩ := hd
  obtain ⟨F,hf,hm,ho⟩ := hf Q rfl hq
  obtain ⟨p,hp,t,ht,hpt⟩ := one_lt_card.mp hn
  have hu : (t-p)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hpt.symm)
  have hz : normalize p t p = 0 := by rw [normalize_eq,sub_self,zero_div]
  have hi : normalize p t t = 1 := by rw [normalize_eq,div_self (sub_ne_zero.mpr hpt.symm)]
  obtain ⟨m,hk,hv⟩ := a.linear_model h hx (card_pos.mpr ⟨_,hx⟩) ha hh hr
    (t-p)⁻¹ (-(t-p)⁻¹*p)
  obtain ⟨v,I,hv,hw⟩ := Model.anchored hq hen (affine_inj hu _).injOn
    (affine_preserves _ _) hp ht hz hi hv
  obtain ⟨z,hz,hclear⟩ := hv.clear hw (by unfold Chart.size; positivity)
    (fun _ hy => normalize_mem ho hp ht hy) hk
  refine ⟨F,z*(t-p)⁻¹,z*(-(t-p)⁻¹*p),mul_ne_zero hz hu,hf,hm,fun y hy => ?_⟩
  rw [mul_assoc,← mul_add]
  exact hclear y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem image_difference (P : Finset ℂ) (u v : ℂ) :
    let V := P.image (fun x => u*x+v)
    V - V = (P-P).image (fun x => u*x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_sub.mp hy
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp ha
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_sub.mpr ⟨a,h₁,b,h₂,rfl⟩,by ring⟩
  · intro hy
    obtain ⟨_,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,by ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scaled_ratio (P : Finset ℂ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ratio (P.image fun x => u*x + v) ≤ ratio P := by
  rw [ratio,ratio,card_image_of_injective _ (affine_inj hu v)]
  gcongr
  exact Model.not_more (affine_preserves _ _)
end Erdos89.Progress

end
end


/- HeightPass -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem energy_cap (hZ : 100 ≤ Z) (hr : Cap R Z) (hn : Cap N Z) (hx : Cap X Z) :
    Cap (1+(1+Model.energyCost R N X * 16)) (1000*Z) := by
  unfold Model.energyCost Model.equationCost Model.fee
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_self]
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem basic_cap (hx : 0 ≤ X) (hx' : X ≤ Z) : Cap X Z :=
  ⟨hx,hx'.trans (by linarith [add_one_le_exp Z])⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem x_cap (hZ : 100 ≤ Z) (hm : Cap (m:ℝ) Z) :
    Cap (6 * (4 * (m:ℝ)^8)^3) (30*Z) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def dimension (r : ℕ) := (17 * (r*2) + 2) ^ (r*2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem root_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hx : Cap X (30*Z)) (hd : (dimension r:ℝ) ≤ Z) :
    Cap (Model.rootBound r n X) (40000*Z^2) := by
  have hc := energy_cap (show 100 ≤ 30*Z by linarith)
    ((basic_cap (Nat.cast_nonneg r) hr).mono (by linarith))
    (hn.mono (by linarith)) hx
  have ht := basic_cap (Nat.cast_nonneg _) hd
  apply ((ht.mul hc).pow (dimension r)).mono
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ Z by linarith)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hx : Cap X (30*Z)) (hd : (dimension r:ℝ) ≤ Z) :
    Cap (Model.perForm r n X) (1000000*Z^3) := by
  have hb := root_cap hZ hr hn hx hd
  have hc := basic_cap (Nat.cast_nonneg _) hr
  unfold Model.perForm Model.tupleCost
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  have hz' : 0 ≤ Z := by linarith
  rw [max_eq_left (show 0 ≤ 40000*Z^2 by positivity),max_eq_right (by positivity)]
  have hz : Z^2 ≤ Z^3 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg Z)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem chart_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hm : Cap (m:ℝ) Z) (hd : (dimension r:ℝ) ≤ Z) (hk : (k:ℝ) ≤ Z) :
    Cap (chartHeight r n m k) (1000000*Z^4) := by
  apply ((form_cap hZ hr hn (x_cap hZ hm) hd).pow k).mono
  have : 0 ≤ Z := by linarith
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def spreadIndex (b x : ℝ) := ⌈exp (b*x)+2⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spread_pos (b x : ℝ) : 0 < spreadIndex b x := Nat.ceil_pos.mpr (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spread_large (b x : ℝ) : 2*big b x ≤ exp (spreadIndex b x) := by
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left (show 2 ≤ exp 2 by linarith [add_one_le_exp 2])
    (exp_pos _).le).trans ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spread_rate (hb : 0 < b) : Rate (fun x => (spreadIndex b x:ℝ)) b := by
  intro c hc
  have hx : ∀ᶠ x in atTop, exp (b*x)+2+1 ≤ exp (c*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals simp [hc,hb.trans hc]
  filter_upwards [hx] with x hx
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rank_rate (hb : 0 < b) :
    Rate (fun x => (rankBound (spreadIndex b x):ℝ)) (4*b) := by
  unfold rankBound
  push_cast
  apply Rate.mono
  · exact (Rate.const _).mul (((Rate.const _).mul (spread_rate hb)).pow 4)
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem loss_rate (hb : 0 < b) :
    Rate (fun x => 9*spreadIndex b x + Additive.loss (spreadIndex b x)) (8*b) := by
  unfold Additive.loss
  apply Rate.mono
  · exact ((Rate.const _).mul (spread_rate hb)).add ((Rate.const _).mul ((rank_rate hb).pow 2))
  push_cast
  exact max_le (by linarith) (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def parameters (r : ℕ) := (r+1)^2*(r+1) + ((r+1)^2+(r+1)^2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem card_params (r : ℕ) : Fintype.card (Chart.Params (Fin r)) = parameters r := by
  simp [Chart.Params,Chart.Double,parameters,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem params_mono (hr : r ≤ m) : parameters r ≤ parameters m := by
  unfold parameters
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem params_rate (hb : 0 < b) :
    Rate (fun x => (parameters (rankBound (spreadIndex b x)):ℝ)) (12*b) := by
  unfold parameters
  push_cast
  have h : Rate (fun x => (rankBound (spreadIndex b x):ℝ)+1) (4*b) :=
    ((rank_rate hb).add (Rate.const 1)).mono (max_le le_rfl (by positivity))
  apply Rate.mono
  · exact ((h.pow 2).mul h).add ((h.pow 2).add (h.pow 2))
  push_cast
  simp only [max_self]
  exact max_le (by linarith) (by linarith)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dimension_price (hb : 0 < b) :
    ∀ᶠ x in atTop, ∀ r : ℕ, (r:ℝ) ≤ exp (13*b*x) → (dimension r:ℝ) ≤ big (40*b) x := by
  have hu : ∀ᶠ x in atTop,
      exp (13*b*x)*2 * (17*(exp (13*b*x)*2)+2) ≤ exp (40*b*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals grind
  filter_upwards [hu] with x hx r hr
  rw [dimension,big]
  push_cast
  exact ((basic_cap (by positivity) (le_refl (17*((r:ℝ)*2)+2))).pow _).out
    (le_trans (b := exp (13*b*x)*2 * (17*(exp (13*b*x)*2)+2)) (by push_cast; gcongr) hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem market (hb : 0 < b) (hρ : 200*b < ρ) :
    ∀ᶠ x in atTop, ∀ (r n m k : ℕ),
      r ≤ rankBound (spreadIndex b x) → Cap (n:ℝ) (exp x) → Cap (m:ℝ) (exp x) →
      (k:ℝ) ≤ big (10*b) x →
      chartHeight (Fintype.card (Chart.Params (Fin r))) n m k ≤ exp (big ρ x) := by
  filter_upwards [dimension_price hb, (params_rate hb).le (b := 13*b) (by linarith),
    big_bound (show 0 < 40*b by positivity) (13*b),
    big_bound (show 0 < 40*b by positivity) 1,
    big_ge (show 0 < 40*b by positivity) 1000000,
    big_pow (show 40*b < ρ/5 by linarith) 5,
    eventually_ge_atTop (0:ℝ)] with x hd hr h₁ h₂ h₃ h₄ hx r n m k hk hn hm ht
  rw [one_mul] at h₂
  have hu : (parameters r:ℝ) ≤ exp (13*b*x) := (Nat.cast_le.mpr (params_mono hk)).trans hr
  rw [card_params]
  refine (chart_cap (show 100 ≤ big (40*b) x by linarith) (hu.trans h₁)
    (hn.mono h₂) (hm.mono h₂) (hd _ hu) (ht.trans (big_mono hx (by linarith)))).out ?_
  calc
    _ ≤ big (40*b) x ^ 5 := by
      rw [show 5 = 4+1 by rfl,pow_succ' _ 4]
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ ≤ big ρ x := h₄.trans (big_mono hx (by linarith))
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem large_fraction {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → p m := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (l*M)] with n hn m hm
  exact hM _ (le_of_not_gt fun hc => (hn.trans_le hm).not_ge (Nat.mul_le_mul_left _ hc.le))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem W_fraction (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → W n ≤ W m + 1 := by
  have hu := large_fraction (tendsto_L.eventually (eventually_ge_atTop (log (l:ℝ)))) l
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hp m hm
  have hm' := Nat.pos_of_mul_pos_left (hp.trans_le hm)
  have hl := Nat.pos_of_mul_pos_right (hp.trans_le hm)
  have h₁ := L_mono hp hm
  change L n ≤ log (2*↑(l*m)) at h₁
  rw [Nat.cast_mul,mul_left_comm (2:ℝ),log_mul (by positivity) (by positivity)] at h₁
  change L n ≤ log (l:ℝ) + L m at h₁
  have h₂ : L n ≤ 2 * L m := by linarith [hn m hm]
  have h₃ := Real.log_le_log (L_pos hp) h₂
  rw [log_mul (by norm_num) (L_pos hm').ne'] at h₃
  unfold W
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem card_cap (hn : 1 ≤ n) (hm : m ≤ n) : Cap (m:ℝ) (exp (W n)) := by
  unfold W
  rw [exp_log (L_pos hn)]
  refine ⟨by positivity,?_⟩
  rw [L,exp_log (by positivity)]
  linarith [show (m:ℝ) ≤ n by exact_mod_cast hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem retain_half (h : Q ⊆ P) (h' : ((P\Q).card:ℝ) ≤ 1/2*P.card) :
    P.card ≤ 2*Q.card := by
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at he
  exact_mod_cast (show (P.card:ℝ) ≤ 2*Q.card by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_half (h : Q ⊆ P) (hn : 0 < P.card) (hs : P.card ≤ 2*Q.card)
    (hp : ratio P ≤ X) (hx : 0 ≤ X) : ratio Q ≤ 2*X := by
  have hq : 0 < Q.card := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q.card by positivity)
  have ht : (P.card:ℝ) ≤ 2*Q.card := by exact_mod_cast hs
  nlinarith [ratio_subset h hq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spread_small (h : 0 < P.card) (hn : n ≤ 2*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 2*P.card := by exact_mod_cast hn
  calc
    _ ≤ 2 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 2 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_large ..) (by positivity)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lost_price (C : ℝ) :
    ∀ᶠ x in atTop, 64 * C * exp (0.1*x) + 1 ≤ exp (0.2*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem recovery (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ m in atTop, ∀ (V : Finset ℂ), V.card = m → ratio V ≤ 1/2 →
      ∀ {r : ℕ} (a : Chart V (Fin r)), (a.A.card:ℝ)^2 ≤ big 0.1 (W m) →
      ∃ Q ⊆ V, V.card ≤ 2*Q.card ∧ ratio Q ≤ 2*ratio V ∧
        Low Q (chartHeight (Fintype.card (Chart.Params (Fin r))) Q.card V.card a.A.card) := by
  have ht : ∀ᶠ x : ℝ in atTop, exp (-0.1*x) ≤ 1/2 :=
    (Rate.power _).small (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,large_fraction ready 2,
    tendsto_W.eventually (eventually_ge_atTop 0),tendsto_W.eventually ht,
    tendsto_W.eventually (big_ge (by norm_num : (0:ℝ)<0.1) 2),
    tendsto_W.eventually (lost_price C)] with m hm hd hw hs h₂ hc'
  rintro V rfl hp r a ha
  let H := big 0.1 (W V.card)
  have hprice : 64 * C * (V.card:ℝ)^3 * log H + (V.card:ℝ)^3 ≤
      exp (0.2 * W V.card) * (V.card:ℝ)^3 := by
    rw [show log H = exp (0.1*W V.card) by exact log_exp _]
    linarith only [mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg V.card) 3)]
  have h₃ := (Real.sqrt_le_sqrt (a.lost_sq hC hc h₂ ha)).trans
    (root_price hm (by linarith) hprice hw (show (0.2:ℝ)-0.5 ≤ -2*0.1 by norm_num))
  rw [Real.sqrt_sq (by positivity)] at h₃
  obtain ⟨x,hx,Q,hq,hq',hr⟩ := a.plenty hm h₃
  have hhalf := retain_half hq (hq'.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have ht := ratio_half hq hm hhalf (le_refl _) (by unfold ratio; positivity)
  exact ⟨Q,hq,hhalf,ht,a.low hq hx ha h₂ hr (by linarith) (hd _ hhalf)⟩
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem offset_limit (hb : 0 < b) (hb' : b < 0.001) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ 2*m →
      (big (10*b) (W n))^2 ≤ big 0.1 (W m) := by
  filter_upwards [W_fraction 2,tendsto_W.eventually (eventually_ge_atTop 2),
    tendsto_W.eventually (big_pow (show 10*b < 0.05 by linarith) 2)]
    with n hn hw hp m hm
  exact hp.trans (exp_le_exp.mpr (exp_le_exp.mpr (by linarith [hn m hm])))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem height_pass (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ V : Finset ℂ, V.card ≤ n → n ≤ 2*V.card → ratio V ≤ 1/2 →
      ((V-V).card:ℝ) ≤ n*big b (W n) →
      ∃ Q ⊆ V, n ≤ 4*Q.card ∧ ratio Q ≤ 2*ratio V ∧
        Low Q (exp (big ρ (W n))) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [eventually_gt_atTop 0,large_fraction (recovery hC (by linarith)) 2,
    offset_limit hb hb',tendsto_W.eventually (market hb hρ),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith))]
    with n hn hr ho hp hs V hv hv' hq hd
  have h₀ : 0 < V.card := by omega
  have hm := spread_small h₀ hv' hd
  obtain ⟨r,hr',a,_,ha⟩ := proper_cover hm
  have hl : (a.A.card:ℝ) ≤ big (10*b) (W n) := ha.trans (exp_le_exp.mpr hs)
  have ht := (pow_le_pow_left₀ (by positivity) hl 2).trans (ho _ hv')
  obtain ⟨Q,hQ,hQ',ht',h⟩ := hr _ hv' _ rfl hq a ht
  exact ⟨Q,hQ,by omega,ht',h.mono (hp r Q.card V.card a.A.card hr'
    (card_cap hn ((card_le_card hQ).trans hv)) (card_cap hn hv) hl)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem height_reduction (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ratio Q ≤ 4*ratio P ∧
        ((Q-Q).card:ℝ) ≤ n*big b (W n) ∧ Low Q (exp (big ρ (W n))) := by
  obtain ⟨d,hd,h⟩ := first_doubling hb
  have ht := (Rate.power (-d)).small (neg_neg_of_pos hd) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [h,degree_bound, height_pass hb hb' hρ, tendsto_W.eventually ht,
    tendsto_W.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with n h₀ h₁ h₂ hs hw hn
  rintro P rfl hp
  obtain ⟨F,hF,⟨a⟩⟩ := h₁ P rfl (by linarith)
  obtain ⟨V,hv,hl,hu⟩ := h₀ P rfl (by linarith) a (hF.trans (by gcongr;decide))
  have h₃ := retain_half hv (hl.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have h₄ := ratio_half hv hn h₃ (le_refl _) (by unfold ratio; positivity)
  obtain ⟨Q,hq,hm,hq',h₅⟩ := h₂ V (card_le_card hv) h₃ (by linarith) hu
  have hy : Q-Q ⊆ V-V := Finset.sub_subset_sub hq hq
  exact ⟨Q,hq.trans hv,hm,by linarith,(Nat.cast_le.mpr (card_le_card hy)).trans hu,h₅⟩
end Erdos89.Progress

end
end
