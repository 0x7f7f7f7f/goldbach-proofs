import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup075

-- SPDX-License-Identifier: Apache-2.0

section
-- MicroSignals
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable {g : Γ n → ℂ} {H₁ H₂ v : ℝ} {x y : Fin 8 → O}
  {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}

lemma mix_live (b : Bool) {ξ : AddChar (Γ n) ℂ}
    (h : fiberFourier (mix b f g) ξ ≠ 0) :
    fiberFourier f ξ ≠ 0 ∨ fiberFourier g ξ ≠ 0 := by
  by_contra! he
  apply h
  unfold fiberFourier at *
  cases b <;> simp [mix,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,he.1,he.2]

variable [Reach]
structure Signal (q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅)
    (V : Front.Batch) (t : ℝ) (k : ℕ) (θ H : ℝ) (f : Γ n → ℂ) : Prop where
  budget : 0 < H
  lights : ∃ x : Fin 8 → O, Labels q₀ t V x ∧ loud (freezeStep Y) t V x θ f
  usable : ∀ r ≥ k, (r:ℝ)^2400 ≤ t → Mobile.Prepared q₀ n t r H f

lemma Signal.single (hf : Signal q₀ V t k θ H f) : eligible q₀ t k θ H f := by
  obtain ⟨x,hx,h⟩ := hf.lights
  exact ⟨⟨Fin 8,inferInstance,V,x,hx,h⟩,hf.usable⟩

lemma joinLabels (hx : Labels q₀ t V x) (hy : Labels q₀ t V y) (ht : 0 ≤ t) :
    Labels q₀ t V (Sum.elim x y) := by
  refine ⟨by norm_num,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hx.ne i
    exact hy.ne i
  · rintro (i|i)
    · exact hx.norm i
    exact hy.norm i
  · rintro (i|i)
    · exact hx.on i
    exact hy.on i
  obtain ⟨b,hb,hh,ha⟩ := hx.small
  obtain ⟨d,hd,hu,hc⟩ := hy.small
  refine ⟨max b d,hb.trans (le_max_left ..),?_,?_⟩
  · rintro (i|i) j
    · exact (hh i j).trans (le_max_left ..)
    exact (hu i j).trans (le_max_right ..)
  rw [mul_max_of_nonneg _ _ ht]
  exact max_le ha hc

lemma Signal.both (hf : Signal q₀ V t k θ H₁ f) (hg : Signal q₀ V t k θ H₂ g)
    (ht : 0 ≤ t) (b : Bool) : eligible q₀ t k θ (4*(H₁+H₂)) (mix b f g) := by
  obtain ⟨x,hx,hfx⟩ := hf.lights
  obtain ⟨y,hy,hgy⟩ := hg.lights
  refine ⟨⟨Fin 8 ⊕ Fin 8,inferInstance,V,Sum.elim x y,joinLabels hx hy ht,?_⟩,
    fun r hr hrt => combine (hf.usable r hr hrt) (hg.usable r hr hrt) hf.budget hg.budget b⟩
  intro ξ hξ
  rcases mix_live b hξ with h|h
  · obtain ⟨i,hi⟩ := hfx ξ h
    exact ⟨Sum.inl i,hi⟩
  obtain ⟨i,hi⟩ := hgy ξ h
  exact ⟨Sum.inr i,hi⟩

theorem Screening.pair (hs : Screening q₀ n j k N θ v t) (ht : 0 ≤ t)
    (hJ : J ⊆ micro Y N)
    (hf : Signal q₀ V t k θ H₁ f) (hg : Signal q₀ V t k θ H₂ g) :
    |(form (weightAt q₀ j J) (moveBy (offset q₀ n j) f) (moveBy (offset q₀ n j) g)).re -
     primeDensity J * (form (fun _ => 1) (moveBy (offset q₀ n j) f)
       (moveBy (offset q₀ n j) g)).re| ≤
       6*v*primeDensity J*(fundsAt q₀ n H₁+fundsAt q₀ n H₂) := by
  have he : 0 < 4*(H₁+H₂) := mul_pos (by norm_num) (add_pos hf.budget hg.budget)
  refine (hs.polar he he hJ (hf.both hg ht true) (hf.both hg ht false)).trans_eq ?_
  unfold fundsAt
  ring

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroAverage
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable {G : Type} [Fintype G] {I D : Type} [Fintype I] [Fintype D]

lemma real_form {F U : G → ℂ} {f : I → G → ℂ} {g : D → G → ℂ} (X : G → ℝ)
    (he : ∀ x, F x = 𝔼 i, f i x) (hu : ∀ x, U x = 𝔼 i, g i x) :
    (form X F U).re = 𝔼 i, 𝔼 j, (form X (f i) (g j)).re := by
  simp only [form,he,hu,Complex.star_def,map_expect,mul_expect,expect_mul,Complex.re_sum,
    Complex.re_expect,expect_sum_comm]
  exact sum_congr rfl fun _ _ => by rw [expect_comm]

def gap (X : G → ℝ) (ρ : ℝ) (f g : G → ℂ) :=
  (form X f g).re - ρ*(form (fun _ => 1) f g).re

lemma sum_gap [Nonempty I] [Nonempty D]
    {F U : G → ℂ} {f : I → G → ℂ} {g : D → G → ℂ} {X : G → ℝ}
    {a : I → ℝ} {b : D → ℝ} {ρ d A B : ℝ} (hd : 0 ≤ d)
    (he : ∀ x, F x = 𝔼 i, f i x) (hu : ∀ x, U x = 𝔼 i, g i x)
    (ha : (𝔼 i, a i) ≤ A) (hb : (𝔼 j, b j) ≤ B)
    (h : ∀ i j, |gap X ρ (f i) (g j)| ≤ d*(a i+b j)) :
    |gap X ρ F U| ≤ d*(A+B) := by
  have he' : gap X ρ F U = 𝔼 i, 𝔼 j, gap X ρ (f i) (g j) := by
    rw [gap,real_form _ he hu,real_form _ he hu]
    simp only [gap,expect_sub_distrib,mul_expect]
  rw [he']
  refine le_trans (b:=𝔼 i, 𝔼 j, d*(a i+b j)) ?_ ?_
  · rw [← Real.norm_eq_abs]
    refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le_expect fun i _ => ?_)
    refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le_expect fun j _ => ?_)
    exact h i j
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const]
  exact mul_le_mul_of_nonneg_left (add_le_add ha hb) hd

variable [Reach] {v A₁ A₂ : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}
  {g : Γ n → ℂ}

def SumOf (q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅)
    (V : Front.Batch) (t : ℝ) (j k : ℕ) (θ A : ℝ) (f : Γ n → ℂ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Γ n → ℂ) (a : I → ℝ),
    (∀ i, Signal q₀ V t k θ (a i) (u i)) ∧
    (∀ x, f x = 𝔼 i, moveBy (offset q₀ n j) (u i) x) ∧
    (𝔼 i, fundsAt q₀ n (a i)) ≤ A

theorem Screening.sum (hs : Screening q₀ n j k N θ v t) (ht : 0 ≤ t)
    (hf : SumOf q₀ V t j k θ A₁ f) (hg : SumOf q₀ V t j k θ A₂ g) :
    |gap (weightAt q₀ j (micro Y N)) (primeDensity (micro Y N)) f g| ≤
      6*v*primeDensity (micro Y N)*(A₁+A₂) := by
  obtain ⟨_,_,_,u,a,hu,he,ha⟩ := hf
  obtain ⟨_,_,_,w,b,hw,hf,hb⟩ := hg
  have hd := primeDensity_pos (first_prime Y N)
  have hv := hs.good
  exact sum_gap (by positivity) he hf ha hb fun i l => hs.pair ht (Subset.refl _) (hu i) (hw l)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroMeter
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project Placement Fixed Products
variable {l : ℝ} {Q : Cluster (freezeStep Y) z ε δ l C T h ∅}
  {I : Ideal O} [Fintype (O ⧸ I)] {π₀ : Γ n →+ (O ⧸ I)}
  {hj : I ≤ frozenLevel (freezeStep Y)} {i : Vertex}
  {w : AddChar (Γ n) ℂ → ℝ}

lemma right_of_pass (hc : Chart (gridMap n) π₀)
    (Q : Cluster (freezeStep Y) z ε δ l C T h ∅)
    (hj : I ≤ frozenLevel (freezeStep Y)) (j : ℕ) (i : Vertex) (x : Γ n) :
    passes Q π₀ hj j i x ≤ shield (relevant Y N I) (Placement.base Q j i) x := by
  unfold passes
  split
  next h =>
    rw [shield,avoid_indicator,ite_eq_left]
    intro P hP
    have hu := (lifts_mem.mp h).1
    have he : π₀ (x+gridMap n (Placement.base Q j i)) =
        Ideal.Quotient.mk I (lift x+Placement.base Q j i) := by
      rw [← hc.exact',map_add (gridMap n),lift_eq]
    rw [he] at hu
    exact unit_avoids hu (first_prime _ _ _ (mem_inter.mp hP).2) (relevant_inside hP)
  exact (shield_bounds _ _ _).1

lemma cost_pass (hI : I ≠ 0) (hn : I.absNorm ≤ N)
    (hb : primeDensity (micro Y N) ≤ (1+1/10000)*primeDensity (fresh (freezeStep Y) N))
    (Q : Cluster (freezeStep Y) z ε δ l C T h ∅)
    (hj : I ≤ frozenLevel (freezeStep Y)) (i : Vertex) :
    I.absNorm * primeDensity (relevant Y N I) ≤
      (1+1/10000)*((targetSet Q hj i).card * (frozenLevel (freezeStep Y)).absNorm:ℝ) := by
  have h₁ : primeDensity (factors (freezeStep Y) N I) * I.absNorm =
      (targetSet Q hj i).card * ((frozenLevel (freezeStep Y)).absNorm:ℝ) :=
    price_lifts hI hj hn (Q.hw i)
  rw [← h₁,← mul_assoc,mul_comm (I.absNorm:ℝ)]
  exact mul_le_mul_of_nonneg_right (relevant_cost I hb) (by positivity)

lemma passing {R : ℝ} (hc : Chart (gridMap n) π₀) (hI : I ≠ 0) (hn : I.absNorm ≤ N)
    (hb : primeDensity (micro Y N) ≤ (1+1/10000)*primeDensity (fresh (freezeStep Y) N))
    (hR : 0 ≤ R) (he : Synthesis.energy (shield (relevant Y N I) (Placement.base Q j i)) f ≤
      primeDensity (relevant Y N I) * (20012/10000 * R)) :
    I.absNorm * Synthesis.energy (passes Q π₀ hj j i) f ≤
      2002/1000 * (targetSet Q hj i).card * ((frozenLevel (freezeStep Y)).absNorm * R) := by
  have ht : Synthesis.energy (passes Q π₀ hj j i) f ≤
      Synthesis.energy (shield (relevant Y N I) (Placement.base Q j i)) f :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (right_of_pass hc Q hj j i x) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (ht.trans he) (by positivity : (0:ℝ) ≤ I.absNorm)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (cost_pass hI hn hb Q hj i)
    (by positivity : 0 ≤ 20012/10000*R)).trans ?_
  have hh : 0 ≤ ((targetSet Q hj i).card:ℝ) * (frozenLevel (freezeStep Y)).absNorm * R :=
    by positivity
  linarith only [hh]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroPeak
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project Placement Fixed Products
variable {l : ℝ} {Q : Cluster (freezeStep Y) z ε δ l C T h ∅}
  {I : Ideal O} [Fintype (O ⧸ I)] {π₀ : Γ n →+ (O ⧸ I)}
  {hj : I ≤ frozenLevel (freezeStep Y)} {i : Vertex}
  {w : AddChar (Γ n) ℂ → ℝ}

lemma through_move {G : Type} [AddCommGroup G] [Fintype G] (b : G)
    (u : AddChar G ℂ → ℝ) (g : G → ℂ) :
    through u (moveBy b g) = moveBy b (through u g) := by
  have hv (f : G → ℂ) (ξ : AddChar G ℂ) :
      fiberFourier (moveBy b f) ξ * ξ b = fiberFourier f ξ := by
    rw [fiberFourier,fiberFourier,sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun y => by
      simp only [moveBy,Equiv.coe_addRight,AddChar.map_add_eq_mul,mul_assoc])
  have he : fiberFourier (through u (moveBy b g)) =
      fiberFourier (moveBy b (through u g)) := by
    funext ξ
    apply mul_right_cancel₀ (show ξ b ≠ 0 by
      intro h
      have := AddChar.norm_apply ξ b
      rw [h,norm_zero] at this
      norm_num at this)
    rw [hv,through_eq,through_eq,mul_assoc,hv]
  funext x
  exact (wedge_inv_fourier _ x).symm.trans
    ((congrArg (fun a => wedgeInv a x) he).trans (wedge_inv_fourier _ x))

set_option maxHeartbeats 300000 in
lemma peak_move (hs : Seats.seated Q) (he : 0 < ε) (hm : Angles.balanced_mass Q)
    (i : Vertex) (w : AddChar (Γ n) ℂ → ℝ) (j : ℕ) :
    through w (datum Q n j i) =
      moveBy (offset (Seats.shadow hs he hm i) n j) (through w (fun x => (Q.F n i x : ℂ))) :=
  through_move (gridMap n (origin Q.n h j)) w (fun x => (Q.F n i x : ℂ))

variable [Reach] {v : ℝ}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem regulated (hs : Seats.seated Q) (he : 0 < ε) (hm : Angles.balanced_mass Q)
    (hc : Chart (gridMap n) π₀) (hI : I ≠ 0) (hn : I.absNorm ≤ N)
    (hb : primeDensity (micro Y N) ≤ (1+1/10000)*primeDensity (fresh (freezeStep Y) N))
    (ht : Screening (Seats.shadow hs he hm i) n j k N θ v t)
    (hf : Signal (Seats.shadow hs he hm i) V t k θ H (through w (fun x => (Q.F n i x : ℂ))))
    (hp : sqVol (through w (datum Q n j i)) ≤ 2001/1000*Q.density*mass (Q.F n) i)
    (hu : 3*v*fundsAt (Seats.shadow hs he hm i) n H ≤
      1/5000*(Q.density*mass (Q.F n) i)) :
    Products.regulated Q π₀ hj j i w := by
  have hR : 0 ≤ Q.density*mass (Q.F n) i := by
    linarith only [hp,sqVol_nonneg (through w (datum Q n j i))]
  unfold Products.regulated
  refine le_trans (passing hc hI hn hb hR ?_) (le_of_eq (by ring))
  rw [peak_move hs he hm] at hp ⊢
  rw [volume_move] at hp
  have hJ : relevant Y N I ⊆ micro Y N := inter_subset_right
  have hr := (primeDensity_pos (fun P h => first_prime Y N P (hJ h))).le
  have h₁ := (abs_le.mp (ht.cost hf.budget hJ hf.single)).2
  change Synthesis.energy (weightAt (Seats.shadow hs he hm i) j (relevant Y N I))
    (moveBy _ _) ≤ _
  linarith only [h₁,mul_le_mul_of_nonneg_left hp hr,mul_le_mul_of_nonneg_left hu hr]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroGlow
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Project Synthesis
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O} 
  {P : G → ℝ} {D : ℝ}

def glow (U : Front.Batch) (φ : O →+ G) (z : O) (χ : AddChar G ℂ) :=
  𝔼 i : Fin 8, ‖signal U φ z i χ‖^2

lemma glow_low (U : Front.Batch) (φ : O →+ G) (z : O) (χ : AddChar G ℂ) :
    (U.intensity φ z χ)^2 ≤ glow U φ z χ :=
  Project.expect_sq (fun i => ‖signal U φ z i χ‖)

lemma glow_range (U : Front.Batch) (φ : O →+ G) (z : O) (χ : AddChar G ℂ) :
    glow U φ z χ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(sq_nonneg _).trans (glow_low U φ z χ),expect_le univ_nonempty fun i _ =>
    pow_le_one₀ (norm_nonneg _) (signal_le U φ z i χ)⟩

lemma glow_band (hB : 0 ≤ B) (hU : Small U z Δ B) (φ : O →+ G) :
    Band φ Δ (B+B) 1 (fun χ => (glow U φ z χ : ℂ)) := by
  simp only [glow,Complex.ofReal_expect]
  refine Band.avg univ univ_nonempty (by positivity) fun i _ => ?_
  have hh : Band φ Δ B 1 (signal U φ z i) :=
    Band.avg univ univ_nonempty hB fun j _ =>
      Band.char _ _ _ (hU i j).1 (hU i j).2
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_one] using hh.mul hh.conjBand

def stepAt (U : Front.Batch) (φ : O →+ G) (z : O) (i : Fin 8) (a : U.I) :=
  φ (z * direction i * (U.raw a-1))

def lit (U : Front.Batch) (φ : O →+ G) (z : O) (P : G → ℝ) :=
  through (glow U φ z) (fun x => (P x:ℂ))

lemma glow_pair (U : Front.Batch) (φ : O →+ G) (z : O) (χ : AddChar G ℂ) :
    (glow U φ z χ:ℂ) = 𝔼 i, 𝔼 a, 𝔼 b,
      χ (stepAt U φ z i a - stepAt U φ z i b) := by
  rw [glow,Complex.ofReal_expect]
  refine expect_congr rfl fun i _ => ?_
  generalize hd : stepAt U φ z i = d
  have he : signal U φ z i χ = 𝔼 a, χ (d a) := by rw [← hd]; rfl
  rw [he,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  have hv : conj (𝔼 a, χ (d a)) = 𝔼 b, conj (χ (d b)) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [hv,expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun b _ => by
    rw [AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroLit
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Project Synthesis
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O} 
  {P : G → ℝ} {D : ℝ}

def halo (U : Front.Batch) (φ : O →+ G) (z : O) (P : G → ℝ) (i : Fin 8) (x : G) :=
  𝔼 b, (P (x + stepAt U φ z i b):ℂ)

lemma lit_eval (U : Front.Batch) (φ : O →+ G) (z : O) (P : G → ℝ) (x : G) :
    lit U φ z P x = 𝔼 i, 𝔼 a, halo U φ z P i (x-stepAt U φ z i a) := by
  simp only [lit,through,wedgeInv,glow_pair,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  refine Eq.trans ?_ (wedge_inv_fourier (fun y => (P y:ℂ))
    (x-stepAt U φ z i a+stepAt U φ z i b))
  unfold wedgeInv
  refine expect_congr rfl fun χ _ => ?_
  rw [show -(x-stepAt U φ z i a+stepAt U φ z i b) =
    (stepAt U φ z i a-stepAt U φ z i b)+ -x by abel,AddChar.map_add_eq_mul]
  ring

lemma lit_moment {l : ℕ}
    (h : ∀ i, (∑ x, ‖halo U φ z P i x‖^l) ≤ D) :
    (∑ x, ‖lit U φ z P x‖^l) ≤ D := by
  have he (x : G) : ‖lit U φ z P x‖^l ≤
      𝔼 i, 𝔼 a, ‖halo U φ z P i (x-stepAt U φ z i a)‖^l := by
    rw [lit_eval]
    exact (norm_pow_expect _ _).trans (expect_le_expect fun i _ => norm_pow_expect _ _)
  refine (sum_le_sum (s:=univ) fun x _ => he x).trans ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun a _ => ?_
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.subRight (stepAt U φ z i a))
    (fun x => ‖halo U φ z P i x‖^l))) (h i)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroHalo
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Project
variable {q₀ : ConeSelection m 0 ε δ c C (scaleT t) h S} {D : ℝ}

def ray (z : O) (V : Front.Batch) (i : Fin 8) (j : V.I) :=
  z * direction i * V.raw j

lemma pool_avg (hm : 0 < m) (t : ℝ) (F : O → ℂ) :
    (𝔼 i : (horizontal m t).I, F ((horizontal m t).raw i)) =
       𝔼 u ∈ unitPool m (scaleT t), F u := by
  let v (i : ℤ × ℤ) := (unitScale m i:O)
  change (𝔼 i : ↥(unitSquare m (scaleT t)), F (v i.val)) = _
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,expect_eq_sum_div_card,unitPool_card hm,
    unitPool,sum_image (fun _ _ _ _ h => unitScale_injective hm (Units.ext h))]
  exact congrArg (fun z:ℂ => z/(unitSquare m (scaleT t)).card)
    (sum_finset_coe (fun i => F (v i)) _)

lemma halo_eq (hm : 0 < m) (q₀ : ConeSelection m 0 ε δ c C (scaleT t) h S)
    (V : Front.Batch) (z : O) (i : Fin 8) (x : Γ n) :
    halo ((horizontal m t).pair V) (gridMap n) z (q₀.F n 0) i x =
      𝔼 j : V.I, Gate.shifted (z:=ray z V i j) q₀ 0 1 0 n
        (x+stepAt V (gridMap n) z i j) := by
  let W := horizontal m t
  change (𝔼 a : W.I × V.I, (q₀.F n 0
    (x+stepAt (W.pair V) (gridMap n) z i a):ℂ)) = _
  rw [← univ_product_univ,expect_product,expect_comm]
  refine expect_congr rfl fun j _ => ?_
  unfold Gate.shifted Gate.shiftAvg
  rw [Complex.ofReal_expect,← pool_avg hm]
  refine expect_congr rfl fun b _ => ?_
  have he : stepAt (W.pair V) (gridMap n) z i (b,j) = stepAt V (gridMap n) z i j +
      gridMap n (displacement (ray z V i j) (positions root16) 0 1 (W.raw b)) := by
    unfold stepAt
    rw [← map_add]
    change gridMap n (z*direction i * (W.raw b * V.raw j-1)) =
      gridMap n (z*direction i * (V.raw j-1)+ ray z V i j * (1-0) * (W.raw b-1))
    unfold ray
    congr 1
    ring
  rw [he,add_assoc]
  rfl

lemma halo_moment {l : ℕ} (hm : 0 < m) (i : Fin 8)
    (hd : ∀ j, (∑ x, ‖Gate.shifted (z:=ray z V i j) q₀ 0 1 0 n x‖^l) ≤ D) :
    (∑ x, ‖halo ((horizontal m t).pair V) (gridMap n) z (q₀.F n 0) i x‖^l) ≤ D := by
  simp only [halo_eq hm]
  refine (sum_le_sum (s:=univ) fun x _ => norm_pow_expect _ _).trans ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun j _ => ?_
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.addRight (stepAt V (gridMap n) z i j))
    (fun x => ‖Gate.shifted (z:=ray z V i j) q₀ 0 1 0 n x‖^l))) (hd j)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroLamp
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable [Reach] {D : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}

def shines (Y : ℕ) (t : ℝ) (z : O) (V : Front.Batch) :=
  z ≠ 0 ∧ nrm z ≤ Y ∧ ∀ i j, Light (freezeStep Y) (ray z V i j) t

structure Lamp (q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅) (n : ℕ)
    [Fintype (Γ n)] (U : Front.Batch) (z : O) (D : ℝ) : Prop where
  money : 0 < D
  fuel : 0 ≤ totalMass (q₀.F n)
  density : 0 < q₀.density
  sq : (∑ x, ‖lit U (gridMap n) z (q₀.F n 0) x‖^2) ≤
    (1+D)*totalMass (q₀.F n)*q₀.density
  fourth : (∑ x, ‖lit U (gridMap n) z (q₀.F n 0) x‖^4) ≤
    D*totalMass (q₀.F n)*q₀.density^3

theorem lamp :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 →
      0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q₀ : FiberShell (freezeStep Y) 0 ε δ c C t) (g : Scope q₀)
        [Fintype (Γ g.n)] (z : O) (V : Front.Batch), shines Y t z V →
        Lamp q₀ g.n ((horizontal (freezeStep Y) t).pair V) z D := by
  obtain ⟨D,hD,hd⟩ := Mobile.shifted_fourth
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with Y hh ε δ c C he he' hδ hc
  filter_upwards [hh he he' hδ hc,scaleT_log] with t ht hT q₀ g inst z V hz
  have h₀ := q₀.density_pos hT.1
  have hM : 0 ≤ totalMass (q₀.F g.n) := by
    apply sum_nonneg
    intro i _
    exact sum_nonneg fun x _ => Gate.source_nn (z:=0) q₀ i g.n x
  have h (i : Fin 8) (j : V.I) :
      (∑ x, Gate.shiftAvg (z:=ray z V i j) q₀ 0 1 0 g.n x ^ 4) ≤
        D * totalMass (q₀.F g.n) * q₀.density^3 := by
    obtain ⟨hne,hN⟩ := Slide.ray_facts hz.1 hz.2.1 i
    have hn : nrm (ray z V i j) ≤ Y := by
      rw [ray,Batch.raw,mul_comm,Slide.nrm_unit]
      exact hN
    exact ht (mul_ne_zero hne (V.u j).ne_zero) hn (hz.2.2 i j) q₀ g 0 0 1 (by decide)
  refine ⟨hD,hM,h₀,lit_moment ?_,lit_moment ?_⟩
  · exact fun i => halo_moment (freezeStep_pos Y) i fun j =>
      Gate.shifted_second (z:=ray z V i j) q₀ 0 1 0 h₀ (h i j)
  exact fun i => halo_moment (freezeStep_pos Y) i fun j =>
    (Gate.shifted_fourth (z:=ray z V i j) q₀ 0 1 0 g.n).trans_le (h i j)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroRatio
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


variable {s a b x w y : ℝ}

def series (r : ℕ) (x : ℝ) := ∑ i ∈ range r, (1-x)^i

lemma series_abs (hx : x ∈ Set.Icc (0:ℝ) 1) (r : ℕ) : |series r x| ≤ r := by
  have h₁ := sub_nonneg.mpr hx.2
  have h₂ := sub_le_self (1:ℝ) hx.1
  unfold series
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))]
  simpa using (sum_le_sum (s:=range r) fun i _ => pow_le_one₀ h₁ h₂ (n:=i))

lemma series_id (r : ℕ) (x : ℝ) : series r x * x = 1-(1-x)^r := by
  simpa only [series,sub_sub_cancel] using geom_sum_mul_neg (1-x) r

structure RatioReady (a b : ℝ) (r : ℕ) : Prop where
  size : 2 ≤ (r:ℝ)
  pos : 0 < b
  bounded : b ≤ 1
  gain : 0 ≤ a
  tail : (a/b)*(1-b)^r ≤ 1/(r:ℝ)^11

lemma ratio_ready (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ 1) :
    ∀ᶠ r : ℕ in atTop, RatioReady a b r := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 11 (sub_nonneg.mpr hb')
    (sub_lt_self 1 hb)).const_mul (a/b)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 2]
    with r hr h
  refine ⟨by exact_mod_cast h,hb,hb',ha,?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (le_of_lt hr)

lemma RatioReady.estimate (h : RatioReady a b r) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hw : |w| ≤ a) (hs : w ≠ 0 → b ≤ x) :
    |w/x| ≤ a/b ∧ w/x*x = w ∧ |w/x-w*series r x| ≤ 1/(r:ℝ)^11 := by
  have ha := h.gain
  have hb := h.pos
  by_cases hh : w = 0
  · rw [hh,zero_div,zero_mul,zero_mul,sub_zero,abs_zero]
    exact ⟨by positivity,rfl,by positivity⟩
  have hp := hb.trans_le (hs hh)
  have hv : |w/x| ≤ a/b := by
    rw [abs_div,abs_of_pos hp]
    exact div_le_div₀ ha hw hb (hs hh)
  have he := div_mul_cancel₀ w hp.ne'
  refine ⟨hv,he,?_⟩
  rw [show w/x-w*series r x = (w/x)*(1-x)^r by
    calc
      _ = (w/x)*(1-series r x*x) := by rw [mul_sub,mul_one,← mul_assoc, mul_right_comm _ _ x, he]
      _ = _ := by rw [series_id,sub_sub_cancel]]
  rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) r)]
  exact (mul_le_mul hv (pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
    (sub_le_sub_left (hs hh) 1) r) (pow_nonneg (sub_nonneg.mpr hx.2) r) (by positivity)).trans h.tail

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroSeries
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Project Synthesis
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O} 
  {P : G → ℝ} {D : ℝ}
variable {s a b x w y : ℝ}

lemma RatioReady.close (h : RatioReady a b r) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hw : |w| ≤ a) (hs : w ≠ 0 → b ≤ x) (he : |w-y| ≤ 1/(r:ℝ)^12) :
    (w/x-y*series r x)^2 ≤ 1/(r:ℝ)^20 := by
  have hr := h.size
  have hp : 0 < (r:ℝ) := by linarith
  have h₀ : |w*series r x-y*series r x| ≤ 1/(r:ℝ)^11 := by
    rw [← sub_mul,abs_mul]
    refine (mul_le_mul he (series_abs hx r) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have ht : |w/x-y*series r x| ≤ 1/(r:ℝ)^10 := by
    refine (abs_sub_le _ (w*series r x) _).trans
      ((add_le_add (h.estimate hx hw hs).2.2 h₀).trans ?_)
    field_simp
    linarith
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by rw [div_pow,one_pow,← pow_mul])

lemma series_band (hB : 0 ≤ B) (hU : Small U z Δ B) (φ : O →+ G) (r : ℕ) :
    Band φ Δ (r*(B+B)) ((r:ℝ)*2^r)
      (fun χ => (series r (glow U φ z χ):ℂ)) := by
  have hx := complement (glow_band hB hU φ) (by positivity)
  have hy (i : ℕ) (hi : i ∈ range r) :
      Band φ Δ (r*(B+B)) (2^r)
        (fun χ => ((1-glow U φ z χ:ℝ):ℂ)^i) := by
    have hi' := (mem_range.mp hi).le
    refine (hx.pow i).mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi') (by positivity)) ?_
    norm_num
    exact pow_le_pow_right₀ (by norm_num) hi'
  simpa only [series,Complex.ofReal_sum,Complex.ofReal_pow,sum_const,card_range,nsmul_eq_mul]
    using Band.sum (range r) (l:=fun _ => (2:ℝ)^r) (by positivity) hy

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroFee
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


def microFee (r : ℕ) := exp ((r:ℝ)^300) * (r*2^r)
def microSpan (r : ℕ) (B : ℝ) := (r:ℝ)^300*B + r*(B+B)

lemma fee_fourth (hr : 16 ≤ (r:ℝ)) : microFee r ^ 4 ≤ exp ((r:ℝ)^400) := by
  have h : 1 ≤ (r:ℝ) := by linarith
  have h₀ : (r:ℝ) ≤ exp r := by linarith only [add_one_le_exp r]
  have h₁ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (mul_le_mul h₀ (pow_le_pow_left₀ (by norm_num) h₁ r) (by positivity) (exp_pos _).le)
    (exp_pos _).le) 4).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  have hs := le_self_pow₀ h (by decide : 300 ≠ 0)
  calc
    _ ≤ 16*(r:ℝ)^300 := by linarith
    _ ≤ (r:ℝ)*r^300 := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h (by decide)

lemma span_limit (hr : 16 ≤ (r:ℝ)) (hB : 0 ≤ B) (ht : (r:ℝ)^2400 ≤ t) :
    microSpan r B + (B+B) ≤ t*B := by
  have h : 1 ≤ (r:ℝ) := by linarith
  have hs := le_self_pow₀ h (by decide : 300 ≠ 0)
  unfold microSpan
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hB)
  calc
    _ = ((r:ℝ)^300+2*r+2)*B := by ring
    _ ≤ (r:ℝ)^2400*B := by
      refine mul_le_mul_of_nonneg_right ?_ hB
      calc
        _ ≤ 16*(r:ℝ)^300 := by linarith
        _ ≤ (r:ℝ)*r^300 := mul_le_mul_of_nonneg_right hr (by positivity)
        _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h (by decide)

def allowance (a b D : ℝ) := (1+(a/b)^2)*(1+D)

lemma allowance_le {a b D : ℝ} (hD : 0 < D) :
    0 < allowance a b D ∧ (1+D) ≤ allowance a b D ∧
    (a/b)^2*(1+D) ≤ allowance a b D ∧ D ≤ allowance a b D ^ 2 := by
  have h : 1+D ≤ allowance a b D :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨lt_of_lt_of_le (by positivity) h,h,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  nlinarith only [h,hD,sq_nonneg (allowance a b D-1)]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroFormal
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable [Reach] {D : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}
variable {a b : ℝ} {w x y : AddChar (Γ n) ℂ → ℝ}

set_option maxHeartbeats 600000 in
lemma Lamp.prepares (hl : Lamp q₀ n U z D)
    (hr : 16 ≤ (r:ℝ)) (hB : 0 ≤ B) (hU : Small U z q₀.lattice B)
    (ht : (r:ℝ)^2400 ≤ t) (hs : t*B ≤ (cover t:ℝ)/2)
    (hy : Band (gridMap n) q₀.lattice (microSpan r B) (microFee r)
      (fun χ => (y χ:ℂ)))
    (hx : ∀ χ, |x χ| ≤ a/b)
    (he : ∀ χ, (x χ-y χ)^2 ≤ 1/(r:ℝ)^20)
    (hw : ∀ χ, x χ*glow U (gridMap n) z χ = w χ) :
    Mobile.Prepared q₀ n t r (allowance a b D)
      (through w (fun u => (q₀.F n 0 u:ℂ))) := by
  let P := lit U (gridMap n) z (q₀.F n 0)
  let f := through w (fun u => (q₀.F n 0 u:ℂ))
  have hf (χ) : fiberFourier f χ = (x χ:ℂ)*fiberFourier P χ := by
    unfold f P lit
    rw [through_eq,through_eq,← mul_assoc,← Complex.ofReal_mul,hw]
  have hm := hl.fuel
  have hp := hl.density.le
  obtain ⟨_,h₁,h₂,h₄⟩ := allowance_le (a:=a) (b:=b) hl.money
  refine ⟨through y P,?_,?_,?_,?_⟩
  · intro u hu d hd htd
    have hb := (span_limit hr hB ht).trans hs
    have hv := (hy.mul (glow_band hB hU (gridMap n))).vanish
      (fun v => (q₀.F n 0 v:ℂ)) (u+gridMap n d)
    have hg (v) (hv : v ∈ q₀.lattice) (hht : CMGold.ht v ≤ microSpan r B + (B+B)) :
        (q₀.F n 0 (u+gridMap n d-gridMap n v):ℂ) = 0 := by
      rw [add_sub_assoc,← map_sub,q₀.sel_outside 0 u hu ((ht_sub_le d v).trans
        (by linarith only [htd,hb,hht])) (q₀.lattice.sub_mem hd hv),Complex.ofReal_zero]
    simpa only [P,lit,through,wedge_fourier_inv,mul_assoc] using hv hg
  · refine (wave_bound P f x hx hf).trans ((mul_le_mul_of_nonneg_left hl.sq
      (sq_nonneg _)).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hm) hp
  · refine (wave_error P f x y he hf).trans ((mul_le_mul_of_nonneg_left hl.sq
      (by positivity)).trans ?_)
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hm) hp) (by positivity)
  refine (hy.fourth P).trans ((mul_le_mul_of_nonneg_left hl.fourth (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  have hD := hl.money
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (fee_fourth hr) h₄ hD.le (exp_pos _).le) hm) (by positivity)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroRefine
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable [Reach] {D : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}
variable {a b : ℝ} {w x y : AddChar (Γ n) ℂ → ℝ}

def approximate {G : Type} [AddCommGroup G] (φ : O →+ G) (Δ : AddSubgroup O)
    (B : ℝ) (r : ℕ) (w : AddChar G ℂ → ℝ) :=
  ∃ v : AddChar G ℂ → ℝ, Band φ Δ ((r:ℝ)^300*B) (exp ((r:ℝ)^300))
    (fun χ => (v χ:ℂ)) ∧ ∀ χ, |w χ-v χ| ≤ 1/(r:ℝ)^12

def above {G : Type} [AddCommGroup G] (U : Front.Batch) (φ : O →+ G) (z : O) (θ : ℝ)
    (w : AddChar G ℂ → ℝ) :=
  ∀ χ, w χ ≠ 0 → 2*θ ≤ U.intensity φ z χ

structure Rating (a θ : ℝ) (k : ℕ) : Prop where
  positive : 0 < θ
  large : 16 ≤ (k:ℝ)
  price : ∀ r ≥ k, RatioReady a ((2*θ)^2) r

lemma rating (ha : 0 ≤ a) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, Rating a θ k := by
  obtain ⟨k₀,h⟩ := eventually_atTop.mp
    (ratio_ready ha (by positivity : 0 < (2*θ)^2) (pow_le_one₀ (by positivity) hθ'))
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop 16] with k hk hk'
  exact ⟨hθ,by exact_mod_cast hk',fun r hr => h r (hk.trans hr)⟩

lemma Lamp.refine (hl : Lamp q₀ n U z D) (ha : Rating a θ k)
    (hr : k ≤ r) (hB : 0 ≤ B) (hU : Small U z q₀.lattice B)
    (ht : (r:ℝ)^2400 ≤ t) (hs : t*B ≤ (cover t:ℝ)/2)
    (hw : ∀ χ, |w χ| ≤ a) (hh : above U (gridMap n) z θ w)
    (hv : approximate (gridMap n) q₀.lattice B r w) :
    Mobile.Prepared q₀ n t r (allowance a ((2*θ)^2) D)
      (through w (fun u => (q₀.F n 0 u:ℂ))) := by
  obtain ⟨v,hv,he⟩ := hv
  let X := glow U (gridMap n) z
  have hb (χ) (hχ : w χ ≠ 0) : (2*θ)^2 ≤ X χ :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) ha.positive.le) (hh χ hχ) 2).trans
      (glow_low U _ z χ)
  have h := ha.price r hr
  have he' (χ) := h.estimate (glow_range U (gridMap n) z χ) (hw χ) (hb χ)
  refine hl.prepares (ha.large.trans (Nat.cast_le.mpr hr)) hB hU ht hs
    (x:=fun χ => w χ/X χ) (y:=fun χ => v χ*series r (X χ)) ?_
    (fun χ => (he' χ).1) ?_ (fun χ => (he' χ).2.1)
  · simpa only [microSpan,microFee,X,Complex.ofReal_mul] using
      hv.mul (series_band hB hU (gridMap n) r)
  exact fun χ => h.close (glow_range U _ z χ) (hw χ) (hb χ) (he χ)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroSupply
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable [Reach] {D : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}
variable {a b : ℝ} {w x y : AddChar (Γ n) ℂ → ℝ}

def moderate {G : Type} [AddCommGroup G] (φ : O →+ G) (Δ : AddSubgroup O)
    (B t : ℝ) (k : ℕ) (w : AddChar G ℂ → ℝ) :=
  ∀ r ≥ k, (r:ℝ)^2400 ≤ t → approximate φ Δ B r w

def budget (D a θ : ℝ) := allowance a ((2*θ)^2) D

omit [Reach] in
lemma luminous (hh : above ((horizontal m t).pair V) (gridMap n) z θ w)
    (P : Γ n → ℂ) :
    loud m t V (fun i => z*direction i) θ (through w P) := by
  intro χ hχ
  have hv : w χ ≠ 0 := by
    intro h
    rw [through_eq,h,Complex.ofReal_zero,zero_mul] at hχ
    exact hχ rfl
  have he := hh χ hv
  unfold Batch.intensity score at he
  obtain ⟨i,_,hi⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨i,hi⟩

set_option maxHeartbeats 400000 in
theorem Lamp.supply (hl : Lamp q₀ n ((horizontal (freezeStep Y) t).pair V) z D)
    (ha : Rating a θ k) (hz : z ≠ 0) (hZ : nrm z ≤ Y)
    (hB : 0 ≤ B) (hs : t*B ≤ (cover t:ℝ)/2)
    (hU : Small ((horizontal (freezeStep Y) t).pair V) z q₀.lattice B)
    (hw : ∀ χ, |w χ| ≤ a) (hh : above ((horizontal (freezeStep Y) t).pair V)
      (gridMap n) z θ w)
    (hv : moderate (gridMap n) q₀.lattice B t k w) :
    Signal q₀ V t k θ (budget D a θ) (through w (fun u => (q₀.F n 0 u:ℂ))) := by
  refine ⟨(allowance_le (a:=a) (b:=(2*θ)^2) hl.money).1,
    ⟨_,?_,luminous hh _⟩,fun r hr ht =>
      hl.refine ha hr hB hU ht hs hw hh (hv r hr ht)⟩
  exact ⟨by norm_num,fun i => (Slide.ray_facts hz hZ i).1,
    fun i => (Slide.ray_facts hz hZ i).2,fun i j => (hU i j).1,
    ⟨B,hB,fun i j => (hU i j).2,hs⟩⟩

end
end Sixteen.Front.Bridge.Mesh

end

section
-- Pigment
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}



inductive Tier where
  | main | strip | micro (r : ℕ)

abbrev Ink (G : Type) [AddCommGroup G] := Option Tier → AddChar G ℂ → ℝ

structure Gauge where
  n : ℕ
  t : ℝ
  d : ℝ
  H : ℕ
  K : ℕ
  gap : 0 < d
  coarse : precise n d
  longer : H ≤ K
  positive : 1 ≤ H
  saving : (1/4:ℝ)^H ≤ 1/t

namespace Gauge
variable (s : Gauge)

def cost : Tier → ℝ
  | .main => s.K
  | .strip => s.H
  | .micro r => (r:ℝ)^40

def error : Tier → ℝ
  | .main => (1/4:ℝ)^s.K
  | .strip => (1/4:ℝ)^s.H
  | .micro r => 1/(r:ℝ)^16

def valid : Tier → Prop
  | .main => True
  | .strip => True
  | .micro r => 1 ≤ (r:ℝ) ∧ (r:ℝ)^2400 ≤ s.t

lemma costs {l : Tier} (hl : s.valid l) : 1 ≤ s.cost l := by
  cases l with
  | main => simp only [cost]; exact_mod_cast (show 1 ≤ s.K from s.positive.trans s.longer)
  | strip => simp only [cost]; exact_mod_cast s.positive
  | micro r => exact one_le_pow₀ hl.1

lemma err (l : Tier) : 0 ≤ s.error l := by cases l <;> simp only [error] <;> positivity

end Gauge

structure Tame (s : Gauge) (φ : O →+ G) (Δ : AddSubgroup O) (B C : ℝ)
    (v : Ink G) : Prop where
  scale : 0 ≤ B
  price : 1 ≤ C
  bound : ∀ l ξ, |v l ξ| ≤ C
  fee : ∀ l, s.valid l → Band φ Δ (C*s.cost l*B) (exp (C*s.cost l))
    (fun ξ => (v (some l) ξ:ℂ))
  close : ∀ l, s.valid l → ∀ ξ, |v none ξ-v (some l) ξ| ≤ C*s.error l

def UnitCost (v : Ink G) :=
  ∀ l ξ, v l ξ ∈ Set.Icc (0:ℝ) 1

variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}

lemma Tame.mono (hv : Tame s φ Δ B C v) (hc : C ≤ D) : Tame s φ Δ B D v := by
  refine ⟨hv.scale,hv.price.trans hc,fun l ξ => (hv.bound l ξ).trans hc,?_,
    fun l hl ξ => (hv.close l hl ξ).trans
      (mul_le_mul_of_nonneg_right hc (s.err l))⟩
  intro l hl
  have h := mul_le_mul_of_nonneg_right hc (zero_le_one.trans (s.costs hl))
  exact (hv.fee l hl).mono (mul_le_mul_of_nonneg_right h hv.scale) (exp_le_exp.mpr h)

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentBase
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


namespace Tame

lemma pos (hv : Tame s φ Δ B C v) : 0 < C := zero_lt_one.trans_le hv.price

lemma const (s : Gauge) (φ : O →+ G) (Δ : AddSubgroup O) (hB : 0 ≤ B)
    (hC : 1 ≤ C) (ha : |a| ≤ C) :
    Tame s φ Δ B C (fun _ _ => a) := by
  have hc := zero_lt_one.trans_le hC
  refine ⟨hB,hC,fun _ _ => ha,?_,fun l _ _ => ?_⟩
  · intro l hl
    have h := s.costs hl
    have h₀ := zero_le_one.trans h
    apply (Band.const φ Δ (a:ℂ)).mono (by positivity)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ha.trans ((le_mul_of_one_le_right hc.le h).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  rw [sub_self,abs_zero]
  exact mul_nonneg hc.le (s.err l)

lemma combine (hc : 1 ≤ C) (hd : 1 ≤ D) : C+D ≤ 2*C*D := by
  have hC := zero_le_one.trans hc
  have hD := zero_le_one.trans hd
  linarith only [le_mul_of_one_le_left hD hc,le_mul_of_one_le_right hC hd]

lemma exp_pair (hc : 1 ≤ C) (hd : 1 ≤ D) (hx : 1 ≤ x) :
    exp (C*x) + exp (D*x) ≤ exp ((C+D)*x) := by
  have he : 2 ≤ exp (C*x) := by
    linarith only [one_le_mul_of_one_le_of_one_le hc hx,add_one_le_exp (C*x)]
  have hf : 2 ≤ exp (D*x) := by
    linarith only [one_le_mul_of_one_le_of_one_le hd hx,add_one_le_exp (D*x)]
  rw [add_mul,exp_add]
  nlinarith only [he,hf]

lemma sub (hv : Tame s φ Δ B C v) (hw : Tame s φ Δ B D w) :
    Tame s φ Δ B (C+D) (fun l ξ => v l ξ-w l ξ) := by
  have hc := hv.pos
  have hd := hw.pos
  have hB := hv.scale
  refine ⟨hB,hv.price.trans (le_add_of_nonneg_right hd.le),
    fun l ξ => (abs_sub _ _).trans (add_le_add (hv.bound l ξ) (hw.bound l ξ)),?_,?_⟩
  · intro l hl
    have h := (hv.fee l hl).add ((hw.fee l hl).smul (-1))
    simp only [norm_neg,norm_one,one_mul,neg_one_mul] at h
    simp only [Complex.ofReal_add,Complex.ofReal_neg,sub_eq_add_neg]
    refine h.mono ?_ (exp_pair hv.price hw.price (s.costs hl))
    have he := zero_le_one.trans (s.costs hl)
    rw [add_mul,add_mul]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  intro l hl ξ
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hv.close l hl ξ) (hw.close l hl ξ))

lemma flip (hv : Tame s φ Δ B C v) :
    Tame s φ Δ B (1+C) (fun l ξ => 1-v l ξ) :=
  (const s φ Δ hv.scale le_rfl (abs_one.le)).sub hv

end Tame

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentMul
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


namespace Tame

lemma mul (hv : Tame s φ Δ B C v) (hw : Tame s φ Δ B D w) :
    Tame s φ Δ B (2*C*D) (fun l ξ => v l ξ*w l ξ) := by
  have hc := hv.pos
  have hd := hw.pos
  have hB := hv.scale
  have hp := combine hv.price hw.price
  refine ⟨hB,hv.price.trans ((le_add_of_nonneg_right hd.le).trans hp),?_,?_,?_⟩
  · intro l ξ
    rw [abs_mul]
    exact (mul_le_mul (hv.bound l ξ) (hw.bound l ξ) (abs_nonneg _) hc.le).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hc]) hd.le)
  · intro l hl
    have hp' := mul_le_mul_of_nonneg_right hp (zero_le_one.trans (s.costs hl))
    simp only [Complex.ofReal_mul]
    refine ((hv.fee l hl).mul (hw.fee l hl)).mono ?_ ?_
    · rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right hp' hB
    rw [← exp_add,← add_mul]
    exact exp_le_exp.mpr hp'
  intro l hl ξ
  have he := s.err l
  rw [show v none ξ * w none ξ - v (some l) ξ * w (some l) ξ =
    (v none ξ-v (some l) ξ)*w none ξ + v (some l) ξ*(w none ξ-w (some l) ξ) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hv.close l hl ξ) (hw.bound _ _) (abs_nonneg _) (by positivity))
    (mul_le_mul (hv.bound _ _) (hw.close l hl ξ) (abs_nonneg _) hc.le)).trans_eq (by ring)

variable {I : Type} [Fintype I] [Nonempty I] {f : I → Ink G}

lemma avg (h : ∀ i, Tame s φ Δ B C (f i)) :
    Tame s φ Δ B C (fun l ξ => 𝔼 i, f i l ξ) := by
  let i₀ : I := Classical.arbitrary _
  have hb := (h i₀).scale
  have hc := (h i₀).pos
  refine ⟨hb,(h i₀).price,?_,?_,?_⟩
  · intro l ξ
    rw [← Real.norm_eq_abs]
    exact (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le univ_nonempty
      (fun i _ => (h i).bound _ _))
  · intro l hl
    have he := zero_le_one.trans (s.costs hl)
    simp only [Complex.ofReal_expect]
    exact Band.avg univ univ_nonempty (by positivity) fun i _ => (h i).fee l hl
  intro l hl ξ
  rw [← expect_sub_distrib,← Real.norm_eq_abs]
  exact (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le univ_nonempty
    (fun i _ => (h i).close l hl ξ))

end Tame

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentProd
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


namespace Tame

lemma neg (hv : Tame s φ Δ B C v) :
    Tame s φ Δ B C (fun l ξ => -v l ξ) := by
  refine ⟨hv.scale,hv.price,fun l ξ => by rw [abs_neg]; exact hv.bound _ _,?_,?_⟩
  · intro l hl
    simpa only [Complex.ofReal_neg,norm_neg,norm_one,one_mul,neg_one_mul] using
      (hv.fee l hl).smul (-1)
  intro l hl ξ
  rw [neg_sub_neg,abs_sub_comm]
  exact hv.close l hl ξ

lemma add (hv : Tame s φ Δ B C v) (hw : Tame s φ Δ B D w) :
    Tame s φ Δ B (C+D) (fun l ξ => v l ξ+w l ξ) := by
  simpa only [sub_neg_eq_add] using hv.sub hw.neg

lemma pow (hv : Tame s φ Δ B C v) (k : ℕ) :
    Tame s φ Δ B ((2*C)^k) (fun l ξ => v l ξ ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact const _ _ _ hv.scale le_rfl abs_one.le
  | succ k ih =>
    simp only [pow_succ']
    exact hv.mul ih

variable {I : Type} {f : I → Ink G}

lemma product (hB : 0 ≤ B) (h : ∀ i, Tame s φ Δ B C (f i)) (S : Finset I) :
    Tame s φ Δ B ((2*C)^S.card) (fun l ξ => ∏ i ∈ S, f i l ξ) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,prod_empty]
    exact const _ _ _ hB le_rfl abs_one.le
  | @insert i S hi ih =>
    simp only [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    exact (h i).mul ih

lemma sum (hB : 0 ≤ B) (h : ∀ i, Tame s φ Δ B C (f i)) (S : Finset I) :
    Tame s φ Δ B (1+S.card*C) (fun l ξ => ∑ i ∈ S, f i l ξ) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero,sum_empty]
    exact const _ _ _ hB le_rfl (by norm_num)
  | @insert i S hi ih =>
    simp only [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi]
    exact ((h i).add ih).mono (by linarith)

lemma prod_le (hB : 0 ≤ B) (hc : 1 ≤ C) (h : ∀ i, Tame s φ Δ B C (f i))
    (S : Finset I) (hk : S.card ≤ k) :
    Tame s φ Δ B ((2*C)^k) (fun l ξ => ∏ i ∈ S, f i l ξ) :=
  (product hB h S).mono (pow_le_pow_right₀ (by linarith) hk)

end Tame

end
end Sixteen.Front.Bridge.Palette

end
