import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoundedSupport
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ChannelTest
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Projection onto physical displacements that preserve a residue class. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Residue Twist

variable {M : Level} {N : ℕ} [NeZero N] {r B : ℝ}

theorem tiny.project {x : Grid N} (h : tiny M r x) (hd : Supply.level N ≤ M) :
    Residue.project hd x = 0 := by
  obtain ⟨v,rfl,_,hv⟩ := h
  rwa [project_reduce]

theorem Tame.fixed {F : Freq N → ℂ} (h : Tame M r B F) (hd : Supply.level N ≤ M)
    (ξ : Freq N) (ψ : D (Residue.Ring M)) : F (Twist.turn (project hd) ξ ψ) = F ξ := by
  rw [←wave_synth F (Twist.turn _ _ _),←wave_synth F ξ,wave,wave]
  apply sum_congr rfl
  intro x _
  by_cases hx : synth F x = 0
  · simp [hx]
  rw [applied,(h.loc x hx).project hd,AddChar.map_zero_eq_one,mul_one]

def Stable (hd : Supply.level N ≤ M) (f : Freq N → ℝ) : Prop :=
  ∀ ξ ψ, f (Twist.turn (project hd) ξ ψ) = f ξ

theorem Tame.stable {f : Freq N → ℝ} (h : Tame M r B (fun ξ => (f ξ : ℂ))) (hd : Supply.level N ≤ M) :
    Stable hd f := fun ξ ψ => Complex.ofReal_injective (h.fixed hd ξ ψ)

variable [Fintype (Residue.Ring M)]

def center (hd : Supply.level N ≤ M) (f : Freq N → ℝ) (ξ : Freq N) :=
  𝔼 ψ, f (Twist.turn (project hd) ξ ψ)

theorem center_range (hd : Supply.level N ≤ M) {f : Freq N → ℝ}
    (hf : ∀ ξ, f ξ ∈ Set.Icc (0:ℝ) 1) (ξ : Freq N) :
    center hd f ξ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun _ _ => (hf _).1,expect_le univ_nonempty fun _ _ => (hf _).2⟩

theorem center_mono (hd : Supply.level N ≤ M) {f g : Freq N → ℝ} (hf : ∀ ξ, f ξ ≤ g ξ) :
    ∀ ξ, center hd f ξ ≤ center hd g ξ := fun _ => expect_le_expect (fun _ _ => hf _)

theorem Stable.center_eq {hd : Supply.level N ≤ M} {f : Freq N → ℝ} (h : Stable hd f) :
    center hd f = f := by
  funext ξ
  simp only [center,h ξ,Fintype.expect_const]

theorem Stable.center_mul {hd : Supply.level N ≤ M} {f : Freq N → ℝ} (h : Stable hd f)
    (g : Freq N → ℝ) : center hd (f*g) = f * center hd g := by
  funext ξ
  simp only [center,Pi.mul_apply,h ξ,mul_expect]

theorem Stable.center_mul_right {hd : Supply.level N ≤ M} {f : Freq N → ℝ} (h : Stable hd f)
    (g : Freq N → ℝ) : center hd (g*f) = center hd g * f := by
  rw [mul_comm g,h.center_mul,mul_comm]

theorem Stable.center_diff {hd : Supply.level N ≤ M} {b : Freq N → ℝ} (h : Stable hd b)
    {f g : Freq N → ℝ} (hf : ∀ ξ, |f ξ - g ξ| ≤ b ξ * B) (ξ : Freq N) :
    |center hd f ξ - center hd g ξ| ≤ b ξ * B := by
  rw [center,center,←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun ψ _ => ?_)
  simpa only [h ξ] using hf (Twist.turn (project hd) ξ ψ)

variable [DecidableEq (Residue.Ring M)]

theorem center_wave (hd : Supply.level N ≤ M) (f : Freq N → ℝ) (ξ : Freq N) :
    (center hd f ξ : ℂ) = wave (fun x => if project hd x = 0 then
      synth (fun ξ => (f ξ:ℂ)) x else 0) ξ := by
  let p := project hd
  let F := fun ξ => (f ξ:ℂ)
  have hu : (center hd f ξ:ℂ) = 𝔼 ψ, F (Twist.turn p ξ ψ) := by
    simp only [center,F,p,expect_eq_sum_div_card,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast]
  rw [hu]
  conv_lhs =>
    enter [2,ψ]
    rw [←wave_synth F,wave]
  rw [expect_sum_comm,wave]
  refine sum_congr rfl fun x _ => ?_
  simp only [applied,←mul_expect,AddChar.expect_apply_eq_ite]
  unfold p F
  split <;> simp

theorem center_synth (hd : Supply.level N ≤ M) (f : Freq N → ℝ) (x : Grid N) :
    synth (fun ξ => (center hd f ξ:ℂ)) x = if project hd x = 0 then
      synth (fun ξ => (f ξ:ℂ)) x else 0 := by
  simp only [center_wave,synth_wave]

theorem Tame.center {F : Freq N → ℝ} (h : Tame 1 r B (fun ξ => (F ξ:ℂ))) (hd : Supply.level N ≤ M) :
    Tame M r B (fun ξ => (Fejer.center hd F ξ:ℂ)) := by
  refine ⟨le_trans ?_ h.mass,?_⟩
  · apply sum_le_sum
    intro x _
    rw [center_synth]
    split
    · exact le_rfl
    simp
  intro x hx
  rw [center_synth] at hx
  split at hx
  · rename_i he
    obtain ⟨v,rfl,hv,_⟩ := h.loc x hx
    exact ⟨v,rfl,hv,by rwa [project_reduce] at he⟩
  exact False.elim (hx rfl)

theorem Stable.retame {hd : Supply.level N ≤ M} {F : Freq N → ℝ} (h : Stable hd F)
    (hF : Tame 1 r B (fun ξ => (F ξ:ℂ))) : Tame M r B (fun ξ => (F ξ:ℂ)) := by
  have h' := hF.center hd
  rwa [h.center_eq] at h'

theorem wave_part_twist (hd : Supply.level N ≤ M) (A : Finset Quad) (x : Residue.Ring M)
    (ξ : Freq N) (ψ : D (Residue.Ring M)) :
    ‖Edge.wave (Cell.part (res M) A x) (Twist.turn (project hd) ξ ψ)‖ =
      ‖Edge.wave (Cell.part (res M) A x) ξ‖ := by
  have he : Edge.wave (Cell.part (res M) A x) (Twist.turn (project hd) ξ ψ) =
      Edge.wave (Cell.part (res M) A x) ξ * ψ x := by
    rw [Edge.wave,Edge.wave,sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rw [applied,project_reduce,(mem_filter.mp hy).2]
  rw [he,norm_mul,AddChar.norm_apply,mul_one]

theorem center_charge (hd : Supply.level N ≤ M) (A : Finset Quad) (x : Residue.Ring M)
    (f : Freq N → ℝ) :
    Balance.charge (center hd f) (Edge.wave (Cell.part (res M) A x)) =
      Balance.charge f (Edge.wave (Cell.part (res M) A x)) := by
  exact Eq.trans (by simp only [Balance.charge,center,expect_mul,wave_part_twist hd A x])
    (invariant_avg (project hd) (fun ξ => f ξ * ‖Edge.wave (Cell.part (res M) A x) ξ‖ ^ 2))

end Quartic5.Fejer

end
end

section

/-! The scalar layer weights and their exact Fourier supports. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Trials

theorem Captured.reduce {N : ℕ} {M : Level} [NeZero N] {r H a κ d V : ℝ} {f g J : Freq N → ℝ}
    (h : Captured M r H a κ d V f J) (hle : ∀ ξ, g ξ ≤ f ξ) :
    Captured M r H a κ d V g J :=
  ⟨h.range,fun ξ hx => h.upper ξ (hx.trans (hle ξ)),h.spread⟩

abbrev Index (u : ℝ) := ↥(levels u)

def alpha {u : ℝ} (i : Index u) := height u i.val

structure Layers (u δ : ℝ) where
  k : ℕ
  R : ℕ
  good : Good u R
  positive : 0 < k
  pad_high : ∀ x ∈ Set.Icc (δ^2/4) 1, 1-u ≤ x * pad k x

variable {u δ : ℝ}

theorem layers_exist (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    Nonempty (Layers u δ) := by
  obtain ⟨k,hk,hpad⟩ := pad_exists hu (by positivity : 0 < δ^2/4) (by nlinarith)
  obtain ⟨R,hR⟩ := good_exists hu hu'
  exact ⟨⟨k,R,hR,hk,hpad⟩⟩

theorem alpha_bounds (hu : 0 < u) (i : Index u) : u ≤ alpha i ∧ alpha i ≤ 1 :=
  height_bounds hu i.property

def missed (u V H : ℝ) := 4 * Real.exp (-(u^2/(2*V))*H)

namespace Layers

variable (l : Layers u δ) {M : Level} {N : ℕ} [NeZero N] {r B : ℝ}
  {b p f J : Freq N → ℝ} {n m : ℕ}

def leakage (n : ℕ) := 2*Real.exp (-(u^2/2)*l.R*(n:ℝ)^6)

theorem leakage_pos (n : ℕ) : 0 < l.leakage n := by unfold leakage; positivity

def cost (B : ℝ) (n : ℕ) := (l.k:ℝ)*3 + bandCost l.R n u B

theorem cost_nonneg (hB : 0 ≤ B) (n : ℕ) : 0 ≤ l.cost B n := by
  unfold cost bandCost
  positivity

def base (n : ℕ) (b p : Freq N → ℝ) (i : Index u) (ξ : Freq N) :=
  pad l.k (b ξ) * band l.R n u (p ξ) i.val

def raw (n : ℕ) (b p : Freq N → ℝ) (i : Index u) (J : Freq N → ℝ) :=
  b * l.base n b p i * J

variable [Fintype (Residue.Ring M)]

def weight (hd : Supply.level N ≤ M) (n : ℕ) (b p : Freq N → ℝ) (i : Index u) (J : Freq N → ℝ) :=
  center hd (l.raw n b p i J)

theorem base_bound (h : PolynomialInput r B u b p f) (n : ℕ) (i : Index u) (ξ : Freq N) :
    l.base n b p i ξ ∈ Set.Icc (0:ℝ) l.k := by
  obtain ⟨hl,hu⟩ := pad_bounds l.k (h.bound ξ)
  obtain ⟨ha,hb⟩ := band_range l.R n u (h.range ξ) i.val
  exact ⟨mul_nonneg hl ha,(mul_le_of_le_one_right hl hb).trans hu⟩

theorem base_tame (h : PolynomialInput r B u b p f) (n : ℕ) (i : Index u) :
    TameReal 1 r (l.cost B n) (l.base n b p i) := by
  have ht : TameReal 1 r 1 b := h.amplitude.mono (by simp) (Real.one_le_exp zero_le_one)
  have hb := ht.pad h.radius zero_le_one l.k
  rw [show (1:ℝ)+2=3 by norm_num] at hb
  exact hb.mul (h.level.band h.radius h.budget l.R n u i.val)

theorem raw_bounds (h : PolynomialInput r B u b p f) (n : ℕ) (i : Index u)
    (hJ : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1) (ξ : Freq N) :
    0 ≤ l.raw n b p i J ξ ∧ l.raw n b p i J ξ ≤ band l.R n u (p ξ) i.val := by
  obtain ⟨h₁,h₂⟩ := pad_range l.k (h.bound ξ)
  have h₃ := (band_range l.R n u (h.range ξ) i.val).1
  simp only [raw,base,Pi.mul_apply,←mul_assoc]
  exact ⟨mul_nonneg (mul_nonneg h₁ h₃) (hJ ξ).1,
    (mul_le_of_le_one_right (mul_nonneg h₁ h₃) (hJ ξ).2).trans
      (mul_le_of_le_one_left h₃ h₂)⟩

theorem raw_size (h : PolynomialInput r B u b p f) (n : ℕ) (i : Index u)
    (hJ : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1) (ξ : Freq N) :
    l.raw n b p i J ξ ≤ b ξ * l.k := by
  obtain ⟨h₁,h₂⟩ := l.base_bound h n i ξ
  exact (mul_le_of_le_one_right (mul_nonneg (h.bound ξ).1 h₁) (hJ ξ).2).trans
    (mul_le_mul_of_nonneg_left h₂ (h.bound ξ).1)

theorem weight_bounds {hd : Supply.level N ≤ M} (h : PolynomialInput r B u b p f) (hb : Stable hd b)
    (n : ℕ) (i : Index u) (hJ : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1) (ξ : Freq N) :
    0 ≤ l.weight hd n b p i J ξ ∧ l.weight hd n b p i J ξ ≤ b ξ * l.k := by
  refine ⟨expect_nonneg (fun _ _ => (l.raw_bounds h n i hJ _).1),
    expect_le univ_nonempty fun ψ _ => ?_⟩
  simpa only [hb ξ] using l.raw_size h n i hJ (Twist.turn (Residue.project hd) ξ ψ)

theorem raw_total (h : PolynomialInput r B u b p f) (n : ℕ) {J : Index u → Freq N → ℝ}
    (hJ : ∀ i ξ, 0 ≤ J i ξ ∧ J i ξ ≤ 1) (ξ : Freq N) :
    ∑ i, l.raw n b p i (J i) ξ ≤ 1 := by
  refine (sum_le_sum (fun i _ => (l.raw_bounds h n i (hJ i) ξ).2)).trans ?_
  exact (Finset.sum_attach (levels u) (fun i => band l.R n u (p ξ) i)).le.trans
    (band_total l.R n u (h.range ξ))

theorem weight_total (hd : Supply.level N ≤ M) (h : PolynomialInput r B u b p f) (n : ℕ)
    {J : Index u → Freq N → ℝ} (hJ : ∀ i ξ, 0 ≤ J i ξ ∧ J i ξ ≤ 1) (ξ : Freq N) :
    ∑ i, l.weight hd n b p i (J i) ξ ≤ 1 := by
  simp only [weight,center,←expect_sum_comm]
  exact expect_le univ_nonempty (fun _ _ => l.raw_total h n hJ _)

end Layers
end Quartic5.Fejer

end
end

section

/-! Leakage, stability under reducing the degree, and the loss of a shorter test. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Trials

variable {M : Level} {N : ℕ} [NeZero N] {u δ r B d e V H κ : ℝ}
  {n m : ℕ} {b p f J J' : Freq N → ℝ} {i : Index u}

structure Active (i : Index u) (d : ℝ) (f J : Freq N → ℝ) : Prop where
  range : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1
  pos : 0 ≤ d
  upper : ∀ ξ, alpha i + 4*u ≤ f ξ → 1 - J ξ ≤ d

theorem Captured.active (h : Captured M r H (alpha i+u) κ u V f J) :
    Active i (missed u V H) f J :=
  ⟨h.range,by unfold missed; positivity,fun ξ he => h.upper ξ (by linarith)⟩

omit [NeZero N] in
theorem Active.trivial (i : Index u) (f : Freq N → ℝ) : Active i 0 f 1 :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩,le_rfl,fun _ _ => (sub_self _).le⟩

namespace Layers

variable (l : Layers u δ)

def switchLoss (u : ℝ) (m : ℕ) := ((levels u).card + 1:ℝ)*(2*u*(1/2)^m)

theorem switchLoss_nonneg (hu : 0 < u) (m : ℕ) : 0 ≤ switchLoss u m := by
  unfold switchLoss
  positivity

theorem band_loss (h : PolynomialInput r B u b p f) (hn : 0 < n)
    (hh : Active i d f J) (ξ : Freq N) :
    band l.R n u (p ξ) i.val * (1-J ξ) ≤ l.leakage n + d := by
  obtain ⟨hl,hu⟩ := hh.range ξ
  obtain ⟨ha,hb⟩ := band_range l.R n u (h.range ξ) i.val
  rcases le_total (f ξ) (alpha i+4*u) with hx|hx
  · exact (mul_le_of_le_one_right ha (sub_le_self _ hl)).trans
      ((l.good.band_low hn (h.range ξ) (h.accuracy ξ) hx).trans (le_add_of_nonneg_right hh.pos))
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hu) hb).trans
    ((hh.upper ξ hx).trans (le_add_of_nonneg_left (l.leakage_pos n).le))

theorem band_replace (h : PolynomialInput r B u b p f) (hm : 0 < m) (hmn : m ≤ n)
    (hh : Active i d f J) (hh' : Active i e f J') (ξ : Freq N) :
    |band l.R n u (p ξ) i.val * J ξ - band l.R m u (p ξ) i.val * J' ξ| ≤
      2*l.leakage n + d + e + (if m=n then 0 else switchLoss u m) := by
  have hn := hm.trans_le hmn
  have hd := l.band_loss h hn hh ξ
  have he := l.band_loss h hn hh' ξ
  have ht := l.good.band_truncate hm hmn (h.range ξ) i.val
  have ht' := mul_le_of_le_one_right (abs_nonneg
    (band l.R m u (p ξ) i.val - band l.R n u (p ξ) i.val)) (hh'.range ξ).2
  have hw : |(band l.R m u (p ξ) i.val - band l.R n u (p ξ) i.val)*J' ξ| ≤
      (if m=n then 0 else switchLoss u m) := by
    split
    · rename_i heq
      simp [heq]
    rw [abs_mul,abs_of_nonneg (hh'.range ξ).1]
    exact ht'.trans ht
  have hp := (band_range l.R n u (h.range ξ) i.val).1
  have hv := mul_nonneg hp (sub_nonneg.mpr (hh.range ξ).2)
  have hv' := mul_nonneg hp (sub_nonneg.mpr (hh'.range ξ).2)
  rw [abs_le] at hw ⊢
  constructor <;> linarith only [hd,he,hv,hv',hw]

theorem raw_replace (h : PolynomialInput r B u b p f) (hm : 0 < m) (hmn : m ≤ n)
    (hh : Active i d f J) (hh' : Active i e f J') (ξ : Freq N) :
    |l.raw n b p i J ξ - l.raw m b p i J' ξ| ≤
      b ξ * (l.k * (2*l.leakage n + d + e + (if m=n then 0 else switchLoss u m))) := by
  have hp := h.bound ξ
  have hs := pad_bounds l.k hp
  simp only [raw,base,Pi.mul_apply,mul_assoc]
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg hs.1]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hs.2 (l.band_replace h hm hmn hh hh' ξ)
    (abs_nonneg _) (Nat.cast_nonneg _)) hp.1

theorem weight_replace [Fintype (Residue.Ring M)] {hd : Supply.level N ≤ M}
    (h : PolynomialInput r B u b p f) (hb : Stable hd b) (hm : 0 < m) (hmn : m ≤ n)
    (hh : Active i d f J) (hh' : Active i e f J') (ξ : Freq N) :
    |l.weight hd n b p i J ξ - l.weight hd m b p i J' ξ| ≤
      b ξ * (l.k * (2*l.leakage n + d + e + switchLoss u m)) := by
  refine (hb.center_diff (l.raw_replace h hm hmn hh hh') ξ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (Nat.cast_nonneg _)) (h.bound ξ).1)
  split
  · exact switchLoss_nonneg l.good.pos m
  exact le_rfl

theorem weight_shorten [Fintype (Residue.Ring M)] {hd : Supply.level N ≤ M}
    (h : PolynomialInput r B u b p f) (hb : Stable hd b) (hn : 0 < n)
    (hh : Active i d f J) (hh' : Active i e f J') (ξ : Freq N) :
    |l.weight hd n b p i J ξ - l.weight hd n b p i J' ξ| ≤
      b ξ * (l.k * (2*l.leakage n + d + e)) := by
  simpa only [weight,ite_true,add_zero] using hb.center_diff (l.raw_replace h hn le_rfl hh hh') ξ

end Layers
end Quartic5.Fejer

end
end

section

/-! Lower bound for the mass captured by the main experiment. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Trials

variable {M : Level} {N : ℕ} [NeZero N] {u δ r B d : ℝ}
  {n : ℕ} {b p f : Freq N → ℝ} {J : Index u → Freq N → ℝ}

namespace Layers

variable (l : Layers u δ)

theorem band_sum_lower (h : PolynomialInput r B u b p f) (n : ℕ) (ξ : Freq N)
    (h₁ : f ξ ≤ 1) :
    f ξ-11*u ≤ ∑ i : Index u, alpha i * band l.R n u (p ξ) i.val := by
  exact (l.good.band_gain n (h.range ξ) (h.accuracy ξ) h₁).trans
    (sum_attach (levels u) (fun j => height u j * band l.R n u (p ξ) j)).ge

theorem band_sum_upper (h : PolynomialInput r B u b p f) (n : ℕ) (ξ : Freq N) :
    ∑ i : Index u, alpha i * band l.R n u (p ξ) i.val ≤ 1 := by
  refine (sum_le_sum (fun i _ => mul_le_of_le_one_left
    (band_range l.R n u (h.range ξ) i.val).1 (alpha_bounds l.good.pos i).2)).trans ?_
  exact (sum_attach (levels u) (fun j => band l.R n u (p ξ) j)).le.trans
    (band_total l.R n u (h.range ξ))

theorem paid (h : PolynomialInput r B u b p f) (hn : 0 < n)
    (hJ : ∀ i, Active i d f (J i)) (ξ : Freq N) (i : Index u) :
    b ξ * pad l.k (b ξ) * (alpha i * band l.R n u (p ξ) i.val)
      - alpha i * l.raw n b p i (J i) ξ ≤ l.leakage n + d := by
  have he := l.band_loss h hn (hJ i) ξ
  have hp := pad_range l.k (h.bound ξ)
  have hb := band_range l.R n u (h.range ξ) i.val
  have ha := alpha_bounds l.good.pos i
  have hl := mul_nonneg hb.1 (sub_nonneg.mpr ((hJ i).range ξ).2)
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_of_le_one_left (mul_nonneg (l.good.pos.le.trans ha.1) hl) hp.2)
    ((mul_le_of_le_one_left hl ha.2).trans he))
  simp only [raw,base,Pi.mul_apply]
  ring

theorem raw_gain (h : PolynomialInput r B u b p f) (hn : 0 < n)
    (hJ : ∀ i, Active i d f (J i)) (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (ξ : Freq N) (h₁ : f ξ ≤ 1) (hg : δ^2/4 ≤ b ξ) :
    f ξ-13*u ≤ ∑ i : Index u, alpha i * l.raw n b p i (J i) ξ := by
  have ht := sum_le_sum (s := univ) (fun i _ => l.paid h hn hJ ξ i)
  rw [sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at ht
  have hp := l.pad_high (b ξ) ⟨hg,(h.bound ξ).2⟩
  have hn := mul_le_mul_of_nonneg_right hp (sum_nonneg (s := univ) fun i _ =>
    mul_nonneg (l.good.pos.le.trans (alpha_bounds l.good.pos i).1)
      (band_range l.R n u (h.range ξ) i.val).1)
  have hl := mul_le_of_le_one_right l.good.pos.le (l.band_sum_upper h n ξ)
  linarith only [ht,he,hn,hl,l.band_sum_lower h n ξ h₁]

theorem raw_pos (h : PolynomialInput r B u b p f) (n : ℕ) (hJ : ∀ i, Active i d f (J i))
    (ξ : Freq N) : 0 ≤ ∑ i : Index u, alpha i * l.raw n b p i (J i) ξ :=
  sum_nonneg (fun i _ => mul_nonneg (l.good.pos.le.trans (alpha_bounds l.good.pos i).1)
    (l.raw_bounds h n i (hJ i).range ξ).1)

theorem center_gain [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] (hd : Supply.level N ≤ M)
    (A : Finset Quad) (x : Residue.Ring M)
    (n : ℕ) (b p : Freq N → ℝ) (J : Index u → Freq N → ℝ) :
    Balance.charge (fun ξ => ∑ i, alpha i * l.weight hd n b p i (J i) ξ)
        (Edge.wave (Cell.part (Residue.res M) A x)) =
    Balance.charge (fun ξ => ∑ i, alpha i * l.raw n b p i (J i) ξ)
        (Edge.wave (Cell.part (Residue.res M) A x)) := by
  rw [←center_charge hd A x (fun ξ => ∑ i, alpha i * l.raw n b p i (J i) ξ)]
  congr 1
  funext ξ
  simp only [weight,center,expect_sum_comm,mul_expect]

end Layers
end Quartic5.Fejer

end
end

section

/-! Projecting each polynomial before it is paired with the translation experiment. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge

variable {u δ r B H κ V : ℝ} {M : Level} {N : ℕ} [NeZero N]
  [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)]
  {hd : Supply.level N ≤ M} {b p f J : Freq N → ℝ} {i : Index u}

omit [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] in
theorem Captured.stable (h : Captured M r H (alpha i+u) κ u V f J)
    (hd : Supply.level N ≤ M) : Stable hd J :=
  (h.spread.tame (Real.exp_pos _)).stable hd

namespace Layers

variable (l : Layers u δ)

omit [DecidableEq (Residue.Ring M)] in
theorem projected (hb : Stable hd b) (hJ : Stable hd J) (n : ℕ) (p : Freq N → ℝ)
    (i : Index u) :
    l.weight hd n b p i J = b * center hd (l.base n b p i) * J := by
  rw [weight,raw,hJ.center_mul_right,hb.center_mul]

omit [DecidableEq (Residue.Ring M)] in
theorem projected_one (hb : Stable hd b) (n : ℕ) (p : Freq N → ℝ) (i : Index u) :
    l.weight hd n b p i 1 = b * center hd (l.base n b p i) := by
  rw [weight,raw,mul_one,hb.center_mul]

theorem projected_tame (hd : Supply.level N ≤ M) (h : PolynomialInput r B u b p f) (n : ℕ) (i : Index u) :
    Tame M (l.cost B n * r) (Real.exp (l.cost B n))
      (fun ξ => (center hd (l.base n b p i) ξ:ℂ)) :=
  (l.base_tame h n i).tame.center hd

theorem spread (h : PolynomialInput (2*r) B u b p f) (hb : Stable hd b)
    (hJ : Captured M r H (alpha i+u) κ u V f J) (n : ℕ) :
    Spread M ((2+l.cost B n)*(2*r)) (Real.exp ((alpha i+u)*H))
      (Real.exp (2*(κ*H) + l.cost B n))
      (fun ξ => (l.weight hd n b p i J ξ:ℂ)) := by
  have ht := l.projected_tame hd h n i
  have ha := hb.retame h.amplitude
  have he := hJ.spread.mul (ha.mul ht)
    (add_nonneg h.radius (mul_nonneg (l.cost_nonneg h.budget n) h.radius))
  rw [projected l hb (hJ.stable hd),Real.exp_add]
  rw [one_mul,show 2*r + (2*r + l.cost B n * (2*r)) = (2+l.cost B n)*(2*r) by ring] at he
  refine Eq.mp ?_ he
  congr 1
  funext ξ
  simp only [Pi.mul_apply,Complex.ofReal_mul,mul_comm]

theorem scaled (h : PolynomialInput (2*r) B u b p f) (hb : Stable hd b)
    (hJ : Captured M r H (alpha i+u) κ u V f J) (n : ℕ) {D : ℝ}
    (hD : (2+l.cost B n)*(2*r) ≤ D) {X : ℝ}
    (hX : 2*(κ*H)+l.cost B n ≤ X) :
    Spread M D (Real.exp ((alpha i+u)*H)) (Real.exp X)
      (fun ξ => (l.weight hd n b p i J ξ:ℂ)) :=
  ((l.spread h hb hJ n).enlarge hD le_rfl).mono (Real.exp_le_exp.mpr hX)

end Layers
end Quartic5.Fejer

end
end
