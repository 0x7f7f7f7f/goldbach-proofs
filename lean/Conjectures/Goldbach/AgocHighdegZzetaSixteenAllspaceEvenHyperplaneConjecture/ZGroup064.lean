import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup055
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup063

-- SPDX-License-Identifier: Apache-2.0

section
-- Series
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}

structure Series (ds : A → Trial) (I J : Ideal O) [Fintype (O ⧸ J)] (hi : J ≤ I)
    (T M D : ℕ) (δ : ℝ) (Y : Finset O) (o : O) : Prop where
  center : geoConst K+2 ≤ |((D:ℤ):ℝ)|
  stage : ∀ i, (ds i).good I J hi T M D δ Y o
  cross : ∀ i j, fence D (ds i).U (ds j).V
  spacing : ∀ i j, i ≠ j → fence D (ds i).U (ds j).U ∨ fence D (ds j).U (ds i).U

def lineSum (ds : A → Trial) (I : Ideal O) [Fintype (O ⧸ I)] (l : O ⧸ I)
    (δ : ℝ) (M : ℕ) (t : O) :=
  ∑ i, rate (ds i) I l δ M t

lemma line_nn (ds : A → Trial) (l : O ⧸ I) (δ : ℝ) (M : ℕ) (t : O) :
    0 ≤ lineSum ds I l δ M t :=
  sum_nonneg fun _ _ => rate_nn _ _ _ _ _

lemma fare_mono {X : ℕ} (h : 0 < X) (ht : X ≤ T) : fare X ≤ fare T := by
  unfold fare shellX
  refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (dedekindZeta_residue_pos _).le
  gcongr

def ceiling (T M : ℕ) := (supply M).card*(fare T)^2

lemma ceiling_pos (ht : 0 < T) (M : ℕ) : 0 < ceiling T M := by
  have hp : 1 < (shellX T:ℝ) := by
    have h : 1 < 8*T := by omega
    exact_mod_cast one_lt_pow₀ h (by decide : 8 ≠ 0)
  have ha := supply_pos M
  have hb := log_pos hp
  have hc := dedekindZeta_residue_pos K
  unfold ceiling fare
  positivity

variable (s : Series ds I J hi T M D δ Y o)
include s
lemma Series.single {i j : A} (hx : rate (ds i) I l δ M t ≠ 0)
    (hy : rate (ds j) I l δ M t ≠ 0) : i = j := by
  obtain ⟨p,he,hp⟩ := rate_witness (s.stage i) s.center hx
  obtain ⟨q,he',hq⟩ := rate_witness (s.stage j) s.center hy
  by_contra h
  rcases s.spacing i j h with hf|hf
  · exact hp.small.separate hq.small hf
      (first_divides hp.small hq.large (s.cross _ _) (he.trans he'.symm))
  exact hq.small.separate hp.small hf
    (first_divides hq.small hp.large (s.cross _ _) (he'.trans he.symm))

lemma Series.bounded (l : O ⧸ I) (t : O) : lineSum ds I l δ M t ≤ ceiling T M := by
  by_cases h : lineSum ds I l δ M t = 0
  · rw [h];unfold ceiling;positivity
  obtain ⟨i,hi',hx⟩ := exists_ne_zero_of_sum_ne_zero h
  unfold lineSum
  rw [sum_eq_single_of_mem i hi' (by
    intro j _ hji
    by_contra hy
    exact hji (s.single hy hx))]
  have hd := s.stage i
  have hu := hd.2.1
  have hv := hd.2.2.1
  have hu' : (ds i).U ≤ T := hd.1.symm ▸ Nat.le_mul_of_pos_right _ hv
  have hv' : (ds i).V ≤ T := hd.1.symm ▸ Nat.le_mul_of_pos_left _ hu
  rw [ceiling,sq]
  exact (rate_le hd (s.cross i i) s.center l t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (fare_mono hu hu') (fare_mono hv hv') (fare_nn _) (fare_nn _)) (Nat.cast_nonneg _))


end
end Sixteen.Front.Products

end

section
-- SeriesEnergy
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}

lemma quadratic (z : ℂ) :
    2/9000*z.re - (1/9000)^2 ≤ ‖z‖^2 := by
  have h := sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))
  linarith only [h,sq_nonneg (z.re-1/9000)]

lemma paid_energy (hd : d.good I J hi T M D δ Y o) (hix : Indexing Y o ψ code)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (hI : I ≠ 0) (hl : IsUnit l)
    (hs : d.succeeds φ I M δ l c) {g₀ : Ξ → ℂ}
    (hg : ∀ t, t-o ∈ Y → (g₀ (ψ t)).re = (sectionSum univ c (φ t)).re) :
    d.volume / phi I / 9000000 ≤ ∑ v, rate d I l δ M (code v) * ‖g₀ v‖^2 := by
  have he := rate_earned (g:=fun v => (g₀ v).re) hd hix hc hI hs hg
  have hh := rate_total hd hix hc hI hl
  have hh' : (2/9000)*(∑ v, rate d I l δ M (code v) * (g₀ v).re) -
      (1/9000)^2*(∑ v, rate d I l δ M (code v)) ≤
      ∑ v, rate d I l δ M (code v) * ‖g₀ v‖^2 := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (quadratic (g₀ v)) (rate_nn d l δ M (code v))]
  have ha : d.volume/(1000*phi I) = d.volume/phi I/1000 := by ring
  rw [ha] at he
  rw [mul_div_assoc] at hh
  linarith only [he,hh,hh']

lemma volume_lb (hd : d.good I J hi T M D δ Y o) :
    (T:ℝ)^8 ≤ (M:ℝ)^16*d.volume := by
  obtain ⟨ht,_,_,hu,hv,_⟩ := hd
  have h := Nat.mul_le_mul (hu 0).foot.wide (hv 0).foot.wide
  rw [←ht] at h
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le (α:=ℝ) |>.mpr h) 8
  rw [Trial.volume,Linear.size,Linear.size]
  push_cast at hh ⊢
  exact hh.trans_eq (by ring)

def sampleMass (ds : A → Trial) (I : Ideal O) [Fintype (O ⧸ I)] (l : O ⧸ I)
    (δ : ℝ) (T M : ℕ) (code : Ξ → O) (v : Ξ) :=
  lineSum ds I l δ M (code v) / ceiling T M

lemma Series.energy (s : Series ds I J hi T M D δ Y o)
    (hix : Indexing Y o ψ code) (hI : I ≠ 0) (hl : IsUnit l)
    (hs : ∀ i, (ds i).succeeds φ I M δ l c) {g₀ : Ξ → ℂ}
    (hg : ∀ t, t-o ∈ Y → (g₀ (ψ t)).re = (sectionSum univ c (φ t)).re)
    (ht : 0 < T) :
    Fintype.card A * ((T:ℝ)^8 / (M:ℝ)^16 / phi I / 9000000) / ceiling T M ≤
      Synthesis.energy (sampleMass ds I l δ T M code) g₀ := by
  simp only [Synthesis.energy,sampleMass,div_mul_eq_mul_div,←sum_div]
  refine div_le_div_of_nonneg_right ?_ (ceiling_pos ht M).le
  simp only [lineSum,sum_mul]
  rw [sum_comm]
  have hc : ∀ i : A, (T:ℝ)^8 / (M:ℝ)^16 ≤ (ds i).volume := by
    intro i
    have hv : 0 < M := Nat.pos_of_ne_zero fun hm => by
      have h := ((s.stage i).2.2.2.1 0).foot.wide
      rw [hm,zero_mul] at h
      exact (s.stage i).2.1.not_ge h
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact volume_lb (s.stage i)
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  exact sum_le_sum fun i _ => (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (hc i) (phi_pos hI).le) (by norm_num)).trans
      (paid_energy (s.stage i) hix s.center hI hl (hs i) hg)


end
end Sixteen.Front.Products

end

section
-- Excise
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}
open Synthesis NumberField Filter
variable {Z : Γ n → ℝ} {E : ℝ} {i : ι}

def cut (i : ι) (ψ : Dual G → ι → ℝ) (ξ : Dual G) (j : ι) :=
  if j = i then 0 else ψ ξ j

lemma cut_channel (i : ι) (a : ι → ℝ) (ψ : Dual G → ι → ℝ) (P : G → ℂ) (j : ι) :
    channel a (cut i ψ) P j = if j = i then 0 else channel a ψ P j := by
  by_cases he : j = i
  · subst j
    funext x
    simp [channel,cut,through,wedgeInv]
  simp [channel,cut,he]

lemma cut_masks {ψ : Dual G → ι → ℝ} (h : Masks a ψ) (i : ι) :
    Masks a (cut i ψ) where
  pos := h.pos
  top := h.top
  nonneg ξ j := by unfold cut; split; exact le_rfl; exact h.nonneg _ _
  partition ξ := by
    refine le_trans (sum_le_sum (g:=ψ ξ) fun j _ => ?_) (h.partition ξ)
    unfold cut
    split
    · exact h.nonneg _ _
    exact le_rfl

lemma cut_response (i : ι) (A : Row) (D : ι → ℕ) (c : O) (a : ι → ℝ)
    (ψ : Dual (Γ n) → ι → ℝ) (p : Γ n → ℂ) (x : Γ n) :
    response A D c (channel a ψ p) x - response A D c (channel a (cut i ψ) p) x =
      (selWeight A (D i) (divisors A (lift x+c)):ℂ) * channel a ψ p i x := by
  rw [response,response,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
  · simp [cut_channel]
  intro j _ hj
  simp [cut_channel,hj]

def blackout (i : ι) (f : ι → G → ℂ) (j : ι) := if j = i then 0 else f j

lemma cut_test (h : Tests A J₀ J₁ D c (channel a ψ p) k ρ R δ L U E)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hL : 0 ≤ L) (hU : 0 ≤ U) (i : ι) :
    Tests A J₀ J₁ D c (channel a (cut i ψ) p) k ρ R δ L U E := by
  obtain ⟨g,Z,hg,he,hz,h₁,h₂⟩ := h.rest
  refine ⟨h.accuracy,?_,?_,blackout i g,Z,?_,?_,hz,?_,?_⟩
  · intro j
    rw [cut_channel]
    split
    · simpa [sqVol] using hR
    exact h.size j
  · intro j l
    rw [cut_channel,cut_channel]
    split_ifs <;> first | exact h.large j l | simpa [form] using hE
  · intro j
    unfold blackout
    split
    · simpa [sqVol] using hR
    exact hg j
  · intro j
    rw [cut_channel,blackout]
    split
    · simpa [sqVol] using mul_nonneg (sq_nonneg δ) hR
    exact he j
  · intro j l
    unfold blackout
    split_ifs <;> first | exact h₁ j l | simpa [form] using hL
  · intro j l
    unfold blackout
    split_ifs <;> first | exact h₂ j l | simpa [form] using hU


end
end Sixteen.Front.Strict

end

section
-- Residual
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}
open Synthesis NumberField Filter
variable {Z : Γ n → ℝ} {E : ℝ} {i : ι}

structure Samples (J A : Row) (D : ℕ) (c : O) (p : Γ n → ℂ) (Z : Γ n → ℝ) : Prop where
  positive : ∀ x, 0 ≤ Z x
  cap : ∀ x, Z x ≤ 1
  support : ∀ x, Z x ≠ 0 → p x = 0 ∧ shield J c x = 1 ∧
    1/2 ≤ selWeight A D (divisors A (lift x+c))

lemma separate {b : ℝ} (u v f : ℂ) (h : u - v = (b:ℂ) * f) (hb : 1/2 ≤ b) :
    ‖f‖^2 ≤ 8*(‖u‖^2 + ‖v‖^2) := by
  have hu : 1/2 * ‖f‖ ≤ ‖u‖ + ‖v‖ := by
    refine le_trans ?_ (norm_sub_le u v)
    rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ b)]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  linarith only [pow_le_pow_left₀ (by positivity) hu 2,sq_nonneg (‖u‖-‖v‖)]

lemma Samples.bound (hs : Samples J A (D i) c p Z)
    (a : ι → ℝ) (ψ : Dual (Γ n) → ι → ℝ) (ν : ℝ) :
    Synthesis.energy Z (channel a ψ p i) ≤
      8*(defect J A D c a ψ p ν + Synthesis.energy (shield J c) (response A D c (channel a (cut i ψ) p))) := by
  unfold defect Synthesis.energy
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hs₀ := shield_nonneg J c x
  by_cases hx : Z x = 0
  · rw [hx,zero_mul]
    positivity
  obtain ⟨hp,hj,hw⟩ := hs.support x hx
  dsimp only
  rw [hp,mul_zero,sub_zero,hj,one_mul,one_mul]
  exact (mul_le_of_le_one_left (sq_nonneg _) (hs.cap _)).trans
    (separate _ _ _ (cut_response i A D c a ψ p x) hw)

lemma support_cauchy {X : G → ℝ} (hx : ∀ x, 0 ≤ X x) (f : G → ℂ) :
    (∑ x, X x * (f x).re)^2 ≤ (∑ x, X x) * Synthesis.energy X f := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => hx x)
    (fun x _ => mul_nonneg (hx x) (sq_nonneg _)) ?_
  intro x _
  rw [mul_pow,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
    ((Complex.abs_re_le_norm _).trans (le_abs_self _))) (sq_nonneg _)


end
end Sixteen.Front.Strict

end

section
-- Pressure
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}
open Synthesis NumberField Filter
variable {Z : Γ n → ℝ} {E : ℝ} {i : ι}
variable {θ ν η β τ M : ℝ}

lemma estimate (h : Tests A J₀ J₁ D c (channel a ψ p) k ρ R δ L U E)
    (hd : Calibration A J₀ J₁ D a k C ρ V) (hm : Masks a ψ)
    (hC : price J₁ k ρ C ≤ ν) :
    Synthesis.energy (shield (J₀ ∪ J₁) c) (response A D c (channel a ψ p)) ≤
      ν * collected a ψ p + errors ι J₁ k ρ V R δ L U E :=
  (h.upper hd hm).trans (add_le_add (mul_le_mul_of_nonneg_right hC
    (collected_nonneg hm.pos hm.nonneg p)) le_rfl)

lemma pressure_numbers {d l g w e H : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hν : 0 ≤ ν) (hd : 0 ≤ d) (h : d + (2*ν - ν)*g ≤ H+e)
    (hl : w ≤ 8*(d + (ν*l + e))) (hg : M ≤ g - θ*l + η) :
    ν*M + θ/8*w ≤ H + (1+θ)*e + ν*η := by
  linarith only [h,mul_le_mul_of_nonneg_left hl h₀,
    mul_le_mul_of_nonneg_left hg hν, mul_le_mul_of_nonneg_right h₁ hd]

set_option maxHeartbeats 600000 in
theorem pressure (h : Tests A J₀ J₁ D c (channel a ψ p) k ρ R δ L U E)
    (hd : Calibration A J₀ J₁ D a k C ρ V) (hm : Masks a ψ)
    (hp : clean (A ∪ (J₀ ∪ J₁)) c p) (hC : price J₁ k ρ C ≤ ν)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hs : Samples (J₀ ∪ J₁) A (D i) c p Z)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hg : M ≤ collected a ψ p - θ*collected a (cut i ψ) p + η) :
    ν*M + θ/8*Synthesis.energy Z (channel a ψ p i) ≤
      ν^2*sqVol p + (1+θ)*errors ι J₁ k ρ V R δ L U E + ν*η := by
  have hν : 0 ≤ ν :=
    (mul_nonneg (mul_nonneg hd.upper hd.small) hd.nonnegative).trans hC
  have hx := estimate (cut_test h hR hE hL hU i) hd (cut_masks hm i) hC
  exact pressure_numbers h₀ h₁ hν (defect_nonneg _ _ _ _ _ _ _ _)
    (h.saturation hd hm hp hC ν)
    ((hs.bound a ψ ν).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) (by norm_num))) hg

lemma measured (hs : Samples J A (D i) c p Z)
    (ht : 0 < τ) (ha : ∑ x, Z x ≤ τ)
    (hw : β * τ ≤ ∑ x, Z x * (channel a ψ p i x).re) (hb : 0 ≤ β) :
    β^2 * τ ≤ Synthesis.energy Z (channel a ψ p i) := by
  apply le_of_mul_le_mul_left _ ht
  rw [show τ * (β^2*τ) = (β*τ)^2 by ring]
  refine (pow_le_pow_left₀ (mul_nonneg hb ht.le) hw 2).trans
    ((support_cauchy hs.positive _).trans (mul_le_mul_of_nonneg_right ha ?_))
  exact sum_nonneg fun _ _ => mul_nonneg (hs.positive _) (sq_nonneg _)


end
end Sixteen.Front.Strict

end

section
-- WeightSupports
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}

def arms (d : Trial) (L α : ℝ) :=
  exp ((1/2-α)*L) ≤ (d.U:ℝ)^8 ∧ exp (L/2) < (d.V:ℝ)^8

structure Access (J₀ : Row) (B E P : ℕ) (L α : ℝ) : Prop where
  alpha : α ≤ 1/100
  positive : 0 < L
  part : J₀ ⊆ selPrimes B
  small : B ≤ exp (α*L)
  big : exp (L/5) ≤ E
  stop : E ≤ exp (L/2)
  lower : 1 ≤ P
  upper : P ≤ exp (L/2)
  available : 4 ≤ ∑ Q ∈ Strict.ample L α, selCost Q

lemma Access.support (ha : Access J₀ B E P L α) (hx : normBand D d.U x)
    (hy : normBand D d.V y) (h : arms d L α) :
    Project.avoid J₀ (x*y) = 1 ∧
      1/2 ≤ selWeight (selUpper B E) P (divisors (selUpper B E) (x*y)) := by
  have hh := h.1.trans hx.2.1
  have hv := h.2.trans_le hy.2.1
  have hn := ha.stop.trans_lt hv
  have he : α*L < (1/2-α)*L := mul_lt_mul_of_pos_right
    (by linarith only [ha.alpha]) ha.positive
  have hf : α*L < L/2 := by linarith only [he,ha.positive]
  have h₀ := ha.small.trans_lt ((exp_lt_exp.mpr he).trans_le hh)
  have h₁ := ha.small.trans_lt ((exp_lt_exp.mpr hf).trans hv)
  exact ⟨Strict.clean_pair hx.1 hy.1 ha.part (by exact_mod_cast h₀) (by exact_mod_cast h₁),
    Strict.semiprime hx.1 hy.1 hh (by exact_mod_cast hn) ha.alpha ha.positive.le ha.upper
      ha.lower ha.small ha.big ha.available⟩

def reading (n : ℕ) [Fintype (Γ n)] (b : O) (v : Γ n) := lift v+b

lemma place_index (hj : h+2*j ≤ n) (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex) :
    Indexing q.cell (mark q i) (fun x => gridMap n (x-Placement.base q j i))
      (reading n (Placement.base q j i)) := by
  constructor
  · intro t ht
    rw [reading,lift_grid,sub_add_cancel]
    rw [Placement.base,add_comm,←sub_sub]
    exact place_zero ht hj
  intro v
  rw [reading,add_sub_cancel_right,lift_eq]

lemma Series.samples (s : Series ds I J hi T M D δ Y o) (h : ∀ i, arms (ds i) L α)
    (ha : Access J₀ B E P L α) (ht : 0 < T) (l : O ⧸ I)
    (hp : ∀ v, p₀ v ≠ 0 → Prime (lift v+c₀)) :
    Strict.Samples J₀ (selUpper B E) P c₀ p₀ (sampleMass ds I l δ T M (reading n c₀)) := by
  have hC := ceiling_pos ht M
  refine ⟨fun _ => div_nonneg (line_nn _ _ _ _ _) hC.le,
    fun _ => (div_le_one hC).mpr (s.bounded _ _),?_⟩
  intro v hv
  unfold sampleMass at hv
  have hne := (div_ne_zero_iff.mp hv).1
  obtain ⟨i,_,h₀⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨p,he,hp'⟩ := rate_witness (s.stage i) s.center h₀
  change p.1*p.2 = lift v + c₀ at he
  rw [shield,←he]
  refine ⟨?_,ha.support hp'.small hp'.large (h i)⟩
  by_contra hw
  have he' := hp v hw
  rw [←he] at he'
  exact (he'.irreducible.isUnit_or_isUnit rfl).elim hp'.small.1.not_unit hp'.large.1.not_unit


end
end Sixteen.Front.Products

end

section
-- ObservedChannel
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]

lemma observed_eq {w : Ξ → ℝ} {f : Ξ → ℂ} {v : Ξ} (b : AddChar Ξ ℂ → ℝ)
    (h : ∀ x, (w (x+v):ℂ) = (r:ℂ)*f x) (ξ : AddChar Ξ ℂ) :
    Fixed.observed w b ξ * ξ v =
      (r:ℂ) * conj ((b ξ:ℂ) * fiberFourier f ξ) / Fintype.card Ξ := by
  have he : Fixed.response w ξ = ((r:ℂ)*fiberFourier f ξ * ξ v)/Fintype.card Ξ := by
    rw [Fixed.response,Fintype.expect_eq_sum_div_card,fiberFourier]
    congr 1
    rw [mul_sum,sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    simp only [Equiv.coe_addRight,AddChar.map_add_eq_mul,h]
    ring
  rw [Fixed.observed,he,map_div₀,map_natCast,map_mul,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,← AddChar.inv_apply_eq_conj]
  have hn : ξ v ≠ 0 := norm_pos_iff.mp (by rw [AddChar.norm_apply];exact zero_lt_one)
  field_simp

lemma observed_sum {w : Ξ → ℝ} {f : Ξ → ℂ} {v : Ξ} (b : AddChar Ξ ℂ → ℝ)
    (h : ∀ x, (w (x+v):ℂ) = (r:ℂ)*f x) (u : Ξ) :
    sectionSum univ (Fixed.observed w b) (u+v) = (r:ℂ)*conj (through b f u) := by
  rw [sectionSum,through,wedgeInv,Fintype.expect_eq_sum_div_card,AddChar.card_eq,
    map_div₀,map_sum,map_natCast,mul_div_assoc',mul_sum,sum_div]
  apply sum_congr rfl
  intro ξ _
  rw [AddChar.map_add_eq_mul,mul_comm (ξ u),←mul_assoc,observed_eq b h,
    AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  simp only [map_mul,starRingEnd_self_apply]
  ring

lemma seen_channel (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex) (n j : ℕ)
    [Fintype (Γ n)] (β : AddChar (Γ n) ℂ → ℝ) (t : O) :
    ((q.price:ℂ) * through β (datum q n j i)
      (gridMap n (t-Placement.base q j i))).re =
    (sectionSum univ (Fixed.observed (paint q n i) β) (gridMap n t)).re := by
  have he (x : Γ n) :
      (paint q n i (x+gridMap n (Placement.base q j i)):ℂ) =
      (q.price:ℂ) * datum q n j i x := by
    rw [paint,Placement.base,map_add,←add_assoc,mark,add_sub_cancel_right,Complex.ofReal_mul,datum]
  have hv := observed_sum β he (gridMap n t-gridMap n (Placement.base q j i))
  rw [sub_add_cancel] at hv
  rw [map_sub,hv]
  simp [Complex.mul_re]


end
end Sixteen.Front.Products

end

section
-- SeriesSaving
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]

def saving (M : ℕ) (C : ℝ) := 1/(18000000 * (M:ℝ)^16 * (supply M).card * C)

lemma saving_pos (hm : 0 < M) (hc : 0 < C) : 0 < saving M C := by
  have hp := supply_pos M
  unfold saving
  positivity

lemma fare_pos (ht : 0 < T) : 0 < fare T :=
  mul_pos (dedekindZeta_residue_pos K) (log_pos (by
    exact_mod_cast (show 1 < shellX T from one_lt_pow₀ (show 1 < 8*T by omega) (by decide : 8 ≠ 0))))

lemma price_eq (q : Cluster m z ε η a₀ C T h S₀) :
    q.price = phi (frozenLevel m)*fare T := by
  rw [Cluster.price,coneCost,q.dempty,prod_empty,Nat.cast_one,one_pow,mul_one,phi,fare]
  ring

lemma density_eq (q : Cluster m z ε η a₀ C T h S₀) :
    q.density = (frozenLevel m).absNorm / q.price := by
  rw [Cluster.density,q.dempty,splitB,prod_empty,one_pow,Nat.cast_one,mul_one]

lemma price_mass (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex) (n : ℕ) [Fintype (Γ n)] :
    q.price * mass (q.F n) i =
      q.price * ∑ x ∈ q.cell, latticeWeight q.lattice (site z q.b₀ i) x := by
  rw [← show (∑ v, paint q n i v) = q.price * mass (q.F n) i from by
    rw [mass,paint_mass]
    unfold Cluster.F liftWeights
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun x hx => by
      rw [sum_ite_eq,ite_eq_left (mem_univ _),Cluster.P,ite_eq_left hx,mark]]
  exact paint_mass n q i

lemma mass_bound (hq : Angles.balanced_mass q) (he : ε ≤ 1/4) (hh : h ≤ T)
    (i : Vertex) (n : ℕ) [Fintype (Γ n)] :
    q.price * mass (q.F n) i ≤ 2*(T:ℝ)^8 := by
  rw [price_mass]
  have hu := (hq i).2
  have hh' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h) (Nat.cast_le.mpr hh) 8
  apply le_of_mul_le_mul_left _ (show 0 < 1-ε by linarith)
  refine hu.trans ?_
  linarith only [hh',mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (h:ℝ)^8 by positivity),
    mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (T:ℝ)^8 by positivity),pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 8]

lemma saving_floor {X Z : ℝ} (ht : 0 < T) (hm : 0 < M) (hc : 0 < C)
    (hI : I ≠ 0) (hZ : fare T ≤ C*Z)
    (hx : phi I * fare T * X ≤ 2*(T:ℝ)^8) :
    saving M C * X ≤ Z*((T:ℝ)^8 / (M:ℝ)^16 / phi I / 9000000) / ceiling T M := by
  have hp := fare_pos ht
  have hs := supply_pos M
  have hu := phi_pos hI
  have hg := mul_le_mul_of_nonneg_right hx hp.le
  have hf := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*(T:ℝ)^8 by positivity)
  rw [saving,ceiling]
  field_simp
  linarith only [hg,hf]


end
end Sixteen.Front.Products

end

section
-- ScaledPairs
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}

def raised (m : ℕ) (β : AddChar (Γ n) ℂ → ℝ) (ξ : AddChar (Γ n) ℂ) :=
  (frozenLevel m).absNorm * β ξ

lemma raise_through (q : Cluster m z ε η a₀ C T h S₀) (β : AddChar (Γ n) ℂ → ℝ)
    (f : Γ n → ℂ) (ht : 0 < T) (v : Γ n) :
    through (raised m β) f v = (q.density:ℂ) * ((q.price:ℂ) * through β f v) := by
  rw [through,through,wedgeInv,wedgeInv,←mul_assoc,←Complex.ofReal_mul,density_eq,
    div_mul_cancel₀ _ (q.price_pos ht).ne',mul_expect]
  exact expect_congr rfl fun ξ _ => by rw [raised,Complex.ofReal_mul];ring

lemma raise_energy (q : Cluster m z ε η a₀ C T h S₀) (β : AddChar (Γ n) ℂ → ℝ)
    (f : Γ n → ℂ) (ht : 0 < T) (Z : Γ n → ℝ) :
    Synthesis.energy Z (through (raised m β) f) =
    q.density^2 * Synthesis.energy Z (fun v => (q.price:ℂ)*through β f v) := by
  rw [Synthesis.energy,Synthesis.energy,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [raise_through q β f ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

set_option maxHeartbeats 600000 in
theorem Series.strict (s : Series ds (frozenLevel m) J hj T M D δ q.cell (mark q i))
    (hp : Angles.balanced_mass q) (he : ε ≤ 1/4) (hh : h ≤ T)
    (hs : ∀ x, (ds x).succeeds (gridMap n) (frozenLevel m) M δ
      (Ideal.Quotient.mk (frozenLevel m) (mark q i)) (Fixed.observed (paint q n i) β))
    (harm : ∀ x, arms (ds x) L α) (ha : Access J₀ B E P L α)
    (hgrid : h+2*j ≤ n) (ht : 0 < T) (hm : 0 < M) (hc : 0 < C₁)
    (ha' : fare T ≤ C₁*Fintype.card A) :
    ∃ Z : Γ n → ℝ,
      Strict.Samples J₀ (selUpper B E) P (Placement.base q j i) (datum q n j i) Z ∧
      q.density^2*(saving M C₁ * mass (q.F n) i) ≤
        Synthesis.energy Z (through (raised m β) (datum q n j i)) := by
  have hI := frozenLevel_ne m
  let _ := finite_res hI
  let _ := Fintype.ofFinite (O ⧸ frozenLevel m)
  let l := Ideal.Quotient.mk (frozenLevel m) (mark q i)
  have hl : IsUnit l := q.hw i
  have hp' (v) (hv : datum q n j i v ≠ 0) :
      Prime (lift v+Placement.base q j i) := by
    obtain ⟨_,_,_,_,hh⟩ := datum_hit hgrid hv
    exact hh
  refine ⟨_,s.samples harm ha ht l hp',?_⟩
  rw [raise_energy q _ _ ht]
  have hx := mass_bound hp he hh i n
  rw [price_eq] at hx
  have hy := saving_floor ht hm hc hI ha' hx
  refine mul_le_mul_of_nonneg_left (hy.trans ?_) (sq_nonneg _)
  exact s.energy (g₀:=fun v => (q.price:ℂ)*through β (datum q n j i) v) (place_index hgrid q i) hI hl hs (fun t _ => seen_channel q i n j β t) ht


end
end Sixteen.Front.Products

end

section
-- ScaleSchedule
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}

def baseSize (F D : ℕ) := Geometry.first F D 1 ^ 2 * Geometry.stretch D 1
def level (F D H e N : ℕ) := baseSize F D * H^((2*e+4)*N)
def xl (H e N j : ℕ) := H^(e*N+j)
def bl (H N j : ℕ) := H^(4*N-2*j)
def shortSide (F D H e N j : ℕ) := Geometry.first F D (xl H e N j)
def longSide (F D H e N j : ℕ) := shortSide F D H e N j * Geometry.stretch D (bl H N j)

structure Schedule (F D H e : ℕ) (α : ℝ) : Prop where
  pos : 0 < F
  scalar : 0 < D
  radix : 1 < H
  strides : reach D < H
  power : 1 ≤ e
  small : 0 < α
  tiny : α ≤ 1/100
  width : 10 ≤ e*α

lemma schedule (hF : 0 < F) (hD : 0 < D) (ha : 0 < α) (ha' : α ≤ 1/100) :
    ∃ H e, Schedule F D H e α := by
  obtain ⟨H,hH⟩ := exists_nat_gt (max 1 (reach D))
  obtain ⟨e,he⟩ := exists_nat_gt (10/α)
  have he' := (div_lt_iff₀ ha).mp he
  exact ⟨H,e,hF,hD,by exact_mod_cast ((le_max_left _ _).trans_lt hH : (1:ℝ)<H),
    (le_max_right _ _).trans_lt hH,Nat.pos_of_ne_zero (by intro h;subst e;norm_num at he'),
    ha,ha',he'.le⟩

variable (s : Schedule F D H e α)
include s
lemma Schedule.hpos : 0 < H := Nat.zero_lt_of_lt s.radix
lemma Schedule.base_pos : 0 < baseSize F D := by
  have hf := s.pos
  have hd := s.scalar
  unfold baseSize Geometry.first Geometry.stretch
  positivity
lemma Schedule.up : Tendsto (fun N => H^N) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt s.radix

lemma Schedule.over (hj : j < N) : level F D H e N = longSide F D H e N j * shortSide F D H e N j := by
  have he : (2*e+4)*N = 4*N-2*j+(e*N+j)+(e*N+j) := by rw [add_mul,mul_assoc];omega
  rw [level,he,pow_add,pow_add,longSide,shortSide,xl,bl,baseSize,Geometry.first,Geometry.first,Geometry.stretch,Geometry.stretch]
  ring

lemma Schedule.target (hj : j < N) : level F D H e N =
    shortSide F D H e N j * (shortSide F D H e N j * Geometry.stretch D (bl H N j)) :=
  (s.over hj).trans (mul_comm _ _)


end
end Sixteen.Front.Products

end

section
-- Stride
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
variable (s : Schedule F D H e α)
include s

lemma Schedule.first_pos : 0 < 16*F*D :=
  Nat.mul_pos (Nat.mul_pos (by decide) s.pos) s.scalar

lemma Schedule.bl_pos (N j : ℕ) : 0 < bl H N j := pow_pos s.hpos _
lemma Schedule.xl_pos (N j : ℕ) : 0 < xl H e N j := pow_pos s.hpos _
lemma Schedule.short_pos (N j : ℕ) : 0 < shortSide F D H e N j :=
  Nat.mul_pos s.first_pos (s.xl_pos N j)
lemma Schedule.stretch_lb {k : ℕ} : k ≤ Geometry.stretch D k := by
  have hd := s.scalar
  unfold Geometry.stretch
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma Schedule.short_lb (N j : ℕ) : H^(e*N) ≤ shortSide F D H e N j :=
  (Nat.pow_le_pow_right s.hpos (Nat.le_add_right _ j)).trans
    (Nat.le_mul_of_pos_left _ s.first_pos)

lemma Schedule.basic (N : ℕ) : H^N ≤ level F D H e N :=
  (Nat.pow_le_pow_right s.hpos (Nat.le_mul_of_pos_left N (show 0 < 2*e+4 by omega))).trans
    (Nat.le_mul_of_pos_left _ s.base_pos)

lemma Schedule.level_up : Tendsto (level F D H e) atTop atTop :=
  tendsto_atTop_mono s.basic s.up

lemma Schedule.long_lb {j N : ℕ} (hj : j < N) : H^((e+3)*N) ≤ longSide F D H e N j := by
  have hx : xl H e N j ≤ shortSide F D H e N j :=
    Nat.le_mul_of_pos_left _ s.first_pos
  refine le_trans ?_ (Nat.mul_le_mul hx (s.stretch_lb (k:=bl H N j)))
  rw [xl,bl,←pow_add]
  exact Nat.pow_le_pow_right s.hpos (by rw [add_mul];omega)

lemma Schedule.ratio_lb {j N : ℕ} (hj : j < N) : H^N ≤ Geometry.stretch D (bl H N j) :=
  (Nat.pow_le_pow_right s.hpos (by omega : N ≤ 4*N-2*j)).trans s.stretch_lb

lemma Schedule.apart {i j : ℕ} (h : i < j) (N : ℕ) :
    fence D (shortSide F D H e N i) (shortSide F D H e N j) := by
  have hh : H * shortSide F D H e N i ≤ shortSide F D H e N j := by
    rw [shortSide,shortSide,Geometry.first,Geometry.first,xl,xl,mul_left_comm H,
      ←pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.hpos (by omega))
  exact (mul_lt_mul_of_pos_right s.strides (Nat.cast_pos.mpr (s.short_pos N i))).trans_le
    (by exact_mod_cast hh)

lemma Schedule.mixed {i j N : ℕ} (hi : i < N) (hj : j < N) :
    fence D (shortSide F D H e N i) (longSide F D H e N j) := by
  have hh : shortSide F D H e N (i+1) ≤ longSide F D H e N j := by
    unfold longSide shortSide Geometry.first
    rw [mul_assoc (16*F*D)]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (Nat.mul_le_mul_left _ s.stretch_lb)
    rw [xl,xl,bl,←pow_add]
    exact Nat.pow_le_pow_right s.hpos (by omega)
  exact (s.apart (Nat.lt_succ_self i) N).trans_le (Nat.cast_le.mpr hh)

lemma Schedule.large (hn : 8*baseSize F D ≤ H^N) :
    8*level F D H e N ≤ H^((2*e+5)*N) := by
  rw [level,←mul_assoc]
  refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
  rw [←pow_add,show N+(2*e+4)*N=(2*e+5)*N by ring]


end
end Sixteen.Front.Products

end

section
-- ScaleClock
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}

def countCost (H e : ℕ) : ℝ := 8*(dedekindZeta_residue K)*(2*e+5)*Real.log H
def pace (H N : ℕ) : ℝ := N*Real.log H

lemma pace_exp (hh : 0 < H) (f N : ℕ) : exp (f*pace H N) = (H^(f*N):ℕ) := by
  rw [pace,←mul_assoc,←Nat.cast_mul,Real.exp_nat_mul,exp_log (by positivity)]
  push_cast
  rfl

lemma fare_rate (T : ℕ) : fare T = 8*(dedekindZeta_residue K)*clockT T := by
  rw [fare_eq,div_inv_eq_mul];ring

lemma shell_time (T : ℕ) : Real.log (shellX T) = 8*clockT T := by
  unfold shellX clockT
  push_cast
  rw [Real.log_pow]
  norm_num

structure Timed (H e N T : ℕ) : Prop where
  radix : 1 < H
  count : 0 < N
  pos : 0 < T
  clock : clockT T ≤ (2*e+5)*pace H N

lemma Schedule.timed (s : Schedule F D H e α) (hn : 0 < N) (ht : 8*baseSize F D ≤ H^N) :
    Timed H e N (level F D H e N) := by
  have hp := (pow_pos s.hpos N).trans_le (s.basic N)
  refine ⟨s.radix,hn,hp,exp_le_exp.mp ?_⟩
  rw [clock_exact hp,show 2*(e:ℝ)+5 = ((2*e+5:ℕ):ℝ) by push_cast;rfl,pace_exp s.hpos]
  exact_mod_cast s.large ht

lemma Schedule.count_pos (s : Schedule F D H e α) : 0 < countCost H e := by
  have hh := log_pos (show 1 < (H:ℝ) by exact_mod_cast s.radix)
  have hz := dedekindZeta_residue_pos K
  unfold countCost
  positivity

lemma Timed.positive (ht : Timed H e N T) : 0 < pace H N :=
  mul_pos (Nat.cast_pos.mpr ht.count) (log_pos (by exact_mod_cast ht.radix))

lemma Timed.fares (ht : Timed H e N T) : fare T ≤ countCost H e * N := by
  rw [fare_rate,countCost]
  have hz := dedekindZeta_residue_pos K
  exact (mul_le_mul_of_nonneg_left ht.clock (by positivity)).trans_eq (by unfold pace;ring)

lemma Timed.arms (ht : Timed H e N T) (ha : α ≤ 1/100) (ha' : 10 ≤ e*α)
    (hu : H^(e*N) ≤ d.U) (hv : H^((e+3)*N) ≤ d.V) :
    Products.arms d (Real.log (shellX T)) α := by
  have hp := ht.positive
  have hh : 0 < H := Nat.zero_lt_of_lt ht.radix
  have hx : exp (e*pace H N) ≤ d.U := by rw [pace_exp hh];exact_mod_cast hu
  have hy : exp (((e+3:ℕ):ℝ)*pace H N) ≤ d.V := by rw [pace_exp hh];exact_mod_cast hv
  have hp' : 3 < (e:ℝ)*α*2+5*α := by
    have h : 0 < α := pos_of_mul_pos_right (by linarith : 0 < (e:ℝ)*α) (Nat.cast_nonneg _)
    linarith
  rw [Products.arms,shell_time]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hx 8)
    rw [←Real.exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left ht.clock (by linarith : 0 ≤ 1/2-α),
      mul_lt_mul_of_pos_right hp' hp,mul_le_mul_of_nonneg_right ha' hp.le,
      mul_le_mul_of_nonneg_right (by positivity : (0:ℝ) ≤ (e:ℝ)) hp.le,hp]
  · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hy 8)
    rw [←Real.exp_nat_mul,exp_lt_exp]
    push_cast
    linarith only [ht.clock,hp]


end
end Sixteen.Front.Products

end
