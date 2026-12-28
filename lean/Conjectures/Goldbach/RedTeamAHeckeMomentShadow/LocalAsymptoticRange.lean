import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalPrecisionBounds
-- SPDX-License-Identifier: Apache-2.0

section
/-! The geometric and energy budgets at both prime ranges. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {G C J X : ℝ}
namespace Separated
variable (h : Separated G C J X)
include h

lemma rbig : 10 ≤ C^4 :=
  (by linarith only [h.cbig] : 10 ≤ C).trans (le_self_pow₀ h.c1 (by decide))

lemma near : Graph.Band (C^4) (C^40) X C where
  cr := by linarith only [h.cbig]
  rr := by linarith only [h.rbig]
  lower := pow_lt_pow_right₀ (by linarith only [h.cbig] : 1 < C) (by decide)
  upper := h.from_c (by decide)

lemma far : Graph.Band (C^4) (X/2) X C where
  cr := h.near.cr
  rr := h.near.rr
  lower := h.near.lower.trans_le h.half
  upper := half_le_self h.x0.le

lemma far_height : J^12*C^18 ≤ √(X/2) := by
  have hc := h.c0
  have hj := h.j0
  apply le_sqrt_of_sq_le
  calc
    _ ≤ (J^12 * J^18)^2 := by gcongr;exact h.block
    _ = J^60 := by ring
    _ ≤ _ := h.to_half (by decide)

lemma near_height : C^18 ≤ √(C^40) := by
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.c1 (by decide)

lemma dnear : C^4*C^4*C^4 / C^18 ≤ (1/G^48) / 100 := by
  have hg := h.g0
  have hc := h.c0
  field_simp
  calc
    _ ≤ C * C := by gcongr <;> first | exact h.cg (by decide) | linarith only [h.cbig]
    _ ≤ _ := by rw [← sq];exact pow_le_pow_right₀ h.c1 (by decide)

lemma dfar : C^4*C^4*C^4 / (J^12*C^18) ≤ (1/J^8) / 100 := by
  have hj := h.j0
  have hc := h.c0
  field_simp
  have hu : 100 ≤ C^6 :=
    (by linarith only [h.cbig] : 100 ≤ C).trans (le_self_pow₀ h.c1 (by decide))
  exact hu.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.j1))

lemma near_budget (hl : log X ≤ G) :
    Graph.Budget (C^4) (C^40) X C (C^4) (C^18) (1/G^48) where
  toBand := h.near
  w1 := one_le_pow₀ h.c1
  log_le := (log_le_log (mul_pos h.c0 h.near.l0)
    (mul_le_mul_of_nonneg_left h.near.upper h.c0.le)).trans (h.cxlog hl)
  h1 := one_le_pow₀ h.c1
  h_le := h.near_height.trans (le_mul_of_one_le_left (by positivity)
    (one_le_sqrt.mpr (one_le_pow₀ h.c1)))
  src := h.dnear
  d_le := div_le_self zero_le_one (one_le_pow₀ h.g1)

lemma far_budget (hl : log X ≤ G) :
    Graph.Budget (C^4) (X/2) X C (C^4) (J^12*C^18) (1/J^8) where
  toBand := h.far
  w1 := one_le_pow₀ h.c1
  log_le := (log_le_log (mul_pos h.c0 h.far.l0)
    (mul_le_mul_of_nonneg_left h.far.upper h.c0.le)).trans (h.cxlog hl)
  h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.j1) (one_le_pow₀ h.c1)
  h_le := h.far_height.trans (le_mul_of_one_le_left (by positivity)
    (one_le_sqrt.mpr (one_le_pow₀ h.c1)))
  src := h.dfar
  d_le := div_le_self zero_le_one (one_le_pow₀ h.j1)

end Separated

end
end HeckeResearch.Scales
end

section
/-! The discriminant and logarithmic mesh costs at the chosen height. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

lemma cap_ok {p P M : ℕ} {X C K₀ : ℝ} (hc : 10000 ≤ C)
    (hK : 0 ≤ K₀) (hk : K₀ ≤ C) (hx : log X ≤ C)
    (hm : (M:ℝ) ≤ C) (hp : (P:ℝ)+30 ≤ C) (hl : log p ≤ C) :
    cap p P M K₀ C X ≤ C^4 := by
  have hp' : 0 < C := by linarith
  have hh : C ≤ C^2 := le_self_pow₀ (by linarith) (by decide)
  have h₃ : log 3 ≤ C^2 := (log_le_self (by norm_num : (0:ℝ) ≤ 3)).trans (by linarith)
  have h₀ : log 30 ≤ C^2 := (log_le_self (by norm_num : (0:ℝ) ≤ 30)).trans (by linarith)
  have he : 5*(M:ℝ)*log p ≤ 5*C*C := by
    exact mul_le_mul (by gcongr) hl (log_natCast_nonneg _) (by positivity)
  rw [cap,costDisc]
  calc
    _ ≤ K₀ * ((C^2 + (5*C*C+C^2)) + (C^2+C*C)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (pow_le_pow_left₀ (by positivity) hp 2) (add_le_add he h₀))
        (add_le_add h₃ (mul_le_mul_of_nonneg_left hx hp'.le))) hK
    _ = K₀ * (9*C^2) := by ring
    _ ≤ C * (C*C^2) := by gcongr;linarith
    _ = _ := by ring

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma glog : log n ≤ ↑(p^t : ℕ) :=
  h.log_hi.trans (by exact_mod_cast h.fast_ge (by decide : 32 ≤ 50))

lemma tc : (t:ℝ) ≤ colors p t := (Nat.cast_le.mpr h.fast_le).trans h.sep.gc

lemma k0c : K₀ ≤ colors p t := h.bound.2.trans h.tc
lemma c0c : C₀ ≤ colors p t := h.cost.trans h.tc
lemma pc : (P:ℝ) + 30 ≤ colors p t :=
  (by exact_mod_cast h.cutoff : (P:ℝ)+30 ≤ t).trans h.tc

lemma cap_le : cap p P (length p t) K₀ (colors p t) n ≤ colors p t^4 := by
  apply cap_ok h.sep.cbig h.bound.1 h.k0c (h.glog.trans h.sep.gc) _ h.pc
    (h.log_le.trans ((Nat.cast_le.mpr h.p_le).trans h.tc))
  exact (Nat.cast_le.mpr (h.length_hi.trans (h.fast_ge (by decide)))).trans h.sep.gc

lemma distinguish : (colors p t * (n:ℝ))^2 ≤ (p:ℝ)^length p t := by
  have hc := h.cp
  have hn := h.nn
  calc
    _ ≤ ((n:ℝ)*n)^2 := by gcongr; exact h.sep.cx
    _ = (n:ℝ)^4 := by ring
    _ ≤ (n:ℝ)^(weight m+7) := pow_le_pow_right₀ h.sep.x1 (by omega)
    _ ≤ _ := h.room_big.trans (pow_le_pow_right₀ h.pr.le (Nat.le_add_right _ _))

end Regime

end
end HeckeResearch.Scales
end

section
/-! Realization of all the arithmetic and geometric hypotheses. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma spacing : Spacing (Sampling.size m) (demand p B t m)
    (colors p t^4) (colors p t^40) n (colors p t) where
  near := h.sep.near
  far := h.sep.far
  large := (by norm_num : (20:ℝ) ≤ 10000).trans h.sep.cbig
  high := h.sep.rbig
  order := by
    have he := h.rank'.trans (h.fast_ge (by decide))
    exact (by exact_mod_cast he : (Sampling.size m:ℝ)+2 ≤ ↑(p^t:ℕ)).trans h.sep.gc
  covers := h.color
  terms := h.separation
  rc := le_self_pow₀ h.sep.c1 (by decide)
  rx := h.sep.from_c (by decide)

lemma arithmetic : Feasible p B P t m (length p t) (digits p t) K₀ C₀
    (colors p t) (colors p t^4) (colors p t^40) n (1/(↑(p^t:ℕ):ℝ)^48)
    (1/(block p t)^8) where
  deg := h.degree
  power := (Nat.le_succ _).trans h.degree_cap
  tall := h.tall
  fit := h.fit
  spacing := h.spacing
  energy := h.cap_le
  cost := h.c0c.trans h.spacing.rc
  small := h.pc.trans ((le_self_pow₀ h.sep.c1 (by decide : 18 ≠ 0)).trans h.sep.near_height)
  central := h.sep.half
  distinguish := h.distinguish
  heights := by
    refine ⟨colors p t^18, p^(digits p t*12),h.sep.near_budget h.glog,?_⟩
    rw [Nat.cast_pow,pow_mul]
    exact h.sep.far_budget h.glog

end Regime

end
end HeckeResearch.Scales
end

section
/-! Verification of the field size, discarded mass, and digit limits. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {G C J X : ℝ}
namespace Separated
variable (h : Separated G C J X)
include h

lemma fade : 1/J^8 * J^4 ≤ 1/G^60 := by
  have hj := h.j0
  have hg := h.g0
  field_simp
  exact (h.color.trans h.block).trans (le_self_pow₀ h.j1 (by decide))

lemma less : 1/J^8 ≤ 1/G^48 := by
  exact one_div_le_one_div_of_le (pow_pos h.g0 _)
    (((h.cg (by decide)).trans h.block).trans (le_self_pow₀ h.j1 (by decide)))

lemma decay : 1/J^8 ≤ 1/G^48 * (1/J^4) := by
  have hj := h.j0
  have hg := h.g0
  field_simp
  exact ((h.cg (by decide)).trans h.block).trans (le_self_pow₀ h.j1 (by decide))

end Separated

def margin (p t : ℕ) := (p:ℝ)^(t^40) / (8*block p t)

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma scale : Word.Error.Scale (↑(p^t:ℕ)) :=
  ⟨h.sep.big,h.moment.trans (Nat.cast_le.mpr h.fast_le)⟩

lemma height : 2 ≤ length p t :=
  le_trans (by have := h.large;omega : 2 ≤ t)
    ((h.tpow 40 (by decide)).trans (Nat.le_add_right _ _))

lemma digit_reserve : (p^t)^50 ≤ p^(t^2) := by
  rw [← pow_mul]
  apply pow_le_pow_right₀ h.prime.pos
  have := h.reserve
  omega

lemma grid_eq : 8*margin p t*block p t = (p:ℝ)^(t^40) := by
  have hb := h.bp
  rw [margin]
  field_simp

lemma limits : Limits p (Sampling.size m) (digits p t) (length p t) (2*digits p t)
    (t^40) (t^2) (t^19) (p^t) (margin p t) (1/(↑(p^t:ℕ):ℝ)^48)
    (1/block p t^8) (1/(↑(p^t:ℕ):ℝ)^48) (block p t^4) where
  scale := h.scale
  prime := h.prime
  sum := rfl
  height := h.height
  short := h.length_hi.trans (h.fast_ge (by decide))
  rank := h.rank'.trans (h.fast_ge (by decide))
  guard₁ := h.mono (by decide)
  guard₂ := by have := h.mono (by decide : 2 ≤ 14);have := h.density_low; omega
  zone := by unfold length; have := h.cut_le;omega
  room := h.room
  reserve := h.digit_reserve
  grid := h.grid_eq.le
  near := ⟨by positivity,le_rfl⟩
  far := ⟨by have := h.bp;positivity,h.sep.less⟩
  mass := le_rfl
  speed := h.sep.fade

end Regime

end
end HeckeResearch.Scales
end

section
/-! Margins for the floor at the near endpoint and the high digits. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

def target (p t : ℕ) := (p:ℝ)^(t^40) * (p:ℝ)^(t^19)

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma qpos : 0 < target p t := mul_pos (pow_pos h.pp _) (pow_pos h.pp _)
lemma mpos : 0 < margin p t := div_pos (pow_pos h.pp _) (mul_pos (by norm_num) h.bp)
lemma p1 : (1:ℝ) ≤ p := h.pr.le

lemma margin_hi : block p t ≤ margin p t := by
  have hb := h.bp
  rw [margin,le_div_iff₀ (by positivity)]
  calc
    _ = 8*block p t^2 := by ring
    _ ≤ (n:ℝ) := h.sep.to_large (by decide)
    _ ≤ (n:ℝ)^(weight m+7) := le_self_pow₀ h.sep.x1 (by omega)
    _ ≤ _ := h.room_big

lemma m1 : 1 ≤ margin p t := h.sep.j1.trans h.margin_hi

lemma cut : (p:ℝ)^(t^19) ≤ block p t :=
  pow_le_pow_right₀ h.p1 (by have := h.cut_le;omega)

lemma guard : (p:ℝ)^(t^2) ≤ (p:ℝ)^(t^19) :=
  pow_le_pow_right₀ h.p1 (h.mono (by decide))

lemma units : 8 ≤ (p:ℝ)^(t^19) := by
  have he : (p:ℝ)^t ≤ (p:ℝ)^(t^19) := pow_le_pow_right₀ h.p1 (h.tpow _ (by decide))
  have h₀ : 10000 ≤ (p:ℝ)^t := by exact_mod_cast h.gt
  linarith

lemma margin_room : 8*((p:ℝ)^(t^19))^3 ≤ block p t := by
  have hp := h.pp
  calc
    _ ≤ (p:ℝ)^(t^19)*((p:ℝ)^(t^19))^3 :=
      mul_le_mul_of_nonneg_right h.units (by positivity)
    _ = (p:ℝ)^(4*t^19) := by rw [← pow_succ',pow_mul']
    _ ≤ _ := pow_le_pow_right₀ h.p1 (by have := h.cut_le;omega)

omit h in
lemma power : (p:ℝ)^length p t = (p:ℝ)^(t^40)*block p t^2 := by
  rw [length,pow_add,pow_mul',block]

lemma top : target p t ≤ (p:ℝ)^length p t := by
  rw [target,power]
  exact mul_le_mul_of_nonneg_left (h.cut.trans (le_self_pow₀ h.sep.j1 (by decide))) (by positivity)

lemma near_cost : (colors p t*colors p t^40)^weight m * (p:ℝ)^(t^2) ≤ (p:ℝ)^(t^19) := by
  have hc := h.cp
  refine le_trans ?_ h.u_bound
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity)

lemma near_size : (colors p t*colors p t^40)^weight m ≤ margin p t := by
  have hc := h.cp
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.p1)).trans
    (h.near_cost.trans (h.cut.trans h.margin_hi))

lemma bottom : (p:ℝ)^(t^40)*(p:ℝ)^(t^2)*(colors p t*colors p t^40)^weight m ≤ target p t := by
  rw [mul_assoc,mul_comm ((p:ℝ)^(t^2))]
  exact mul_le_mul_of_nonneg_left h.near_cost (by positivity)

end Regime

end
end HeckeResearch.Scales
end

section
/-! Bounding the common power, the final translation, and the total rounding error. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma allowance :
    level m (target p t) * (p:ℝ)^(t^2) ≤ margin p t * block p t^2 := by
  have hp := h.pp
  calc
    _ ≤ (p:ℝ)^(t^40)*(p:ℝ)^(t^19)*(p:ℝ)^(t^19)*(p:ℝ)^(t^19) := by
      rw [level,target]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h.four (by positivity)) h.guard (by positivity) (by positivity)
    _ = (p:ℝ)^(t^40)*((p:ℝ)^(t^19))^3 := by ring
    _ = margin p t * block p t * (8*((p:ℝ)^(t^19))^3) := by
      rw [← h.grid_eq];ring
    _ ≤ margin p t * block p t * block p t :=
      mul_le_mul_of_nonneg_left h.margin_room (mul_pos h.mpos h.bp).le
    _ = _ := by ring

lemma level : Scaling.level m (target p t) ≤ margin p t * block p t^2 :=
  (le_mul_of_one_le_right (level_nn _ h.qpos.le) (one_le_pow₀ h.p1)).trans h.allowance

lemma tolerance :
    Scaling.level m (target p t) * (6*(1/block p t^4)) ≤ margin p t := by
  have hb := h.bp
  have hm := h.mpos
  refine (mul_le_mul_of_nonneg_right h.level (by positivity)).trans ?_
  have hu : 6 ≤ block p t^2 := (by linarith only [h.sep.jbig] : 6 ≤ block p t).trans
    (le_self_pow₀ h.sep.j1 (by decide))
  field_simp
  exact hu

lemma fit_control :
    (Scaling.level m (target p t)+4*margin p t)*block p t*(p:ℝ)^(t^2) ≤ (p:ℝ)^length p t := by
  have hb := h.bp
  have hm := h.mpos
  have hu : (p:ℝ)^(t^2) ≤ block p t^2 :=
    (h.guard.trans h.cut).trans (le_self_pow₀ h.sep.j1 (by decide))
  rw [power,← h.grid_eq]
  have hv := mul_le_mul_of_nonneg_left hu hm.le
  have h₀ := h.allowance
  rw [mul_right_comm,add_mul]
  calc
    _ ≤ (margin p t * block p t^2 + 4*(margin p t * block p t^2))*block p t := by
      rw [mul_assoc (4:ℝ) (margin p t)]
      exact mul_le_mul_of_nonneg_right (add_le_add h₀
        (mul_le_mul_of_nonneg_left hv (by norm_num))) hb.le
    _ = 5 * margin p t * block p t * block p t^2 := by ring
    _ ≤ _ := by gcongr;norm_num

lemma mass_le : Scaling.mass m ≤ block p t :=
  h.mass.trans ((by rw [Nat.cast_pow] : (p:ℝ)^t ≤ ↑(p^t:ℕ)).trans h.sep.gj)

lemma motion :
    Scaling.level m (target p t)*Scaling.mass m ≤ block p t^4*margin p t := by
  have hb := h.bp
  have hm := h.mpos
  calc
    _ ≤ margin p t * block p t^2 * block p t :=
      mul_le_mul h.level h.mass_le (mass_nn _) (by positivity)
    _ = block p t^3 * margin p t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.sep.j1 (by decide)) hm.le

end Regime

end
end HeckeResearch.Scales
end

section
/-! The real comparison fits in the remaining digits. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}
namespace Regime
variable (h : Regime p B P n m t K₀ C₀)
include h

lemma mesh :
    (weight m:ℝ)/(n:ℝ)^6 ≤ 1/block p t^4 := by
  have hx := h.nn
  have hj := h.bp
  have hw : (weight m:ℝ) ≤ block p t := (Nat.cast_le.mpr h.weight_cap).trans h.sep.gj
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ block p t*block p t^4 := by gcongr
    _ = block p t^5 := by ring
    _ ≤ _ := (h.sep.to_x (by decide)).trans (le_self_pow₀ h.sep.x1 (by decide))

lemma rounding : Scaling.mass m / (block p t^12) ≤ 1/block p t^4 := by
  have hb := h.bp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h.mass_le (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.sep.j1 (by decide)

lemma travel :
    (n:ℝ)^6 * ((n:ℝ)^weight m * block p t^12 * Scaling.mass m) ≤ margin p t := by
  have hj := h.bp
  have hn := h.nn
  rw [margin,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (n:ℝ)^6 * ((n:ℝ)^weight m * block p t^12 * block p t) * (8*block p t) := by
      gcongr;exact h.mass_le
    _ = (n:ℝ)^(weight m+6) * (8*block p t^14) := by ring
    _ ≤ (n:ℝ)^(weight m+6) * n := mul_le_mul_of_nonneg_left (h.sep.to_large (by decide))
      (by positivity)
    _ ≤ _ := by rw [← pow_succ];exact h.room_big

lemma controls : Controls p m (length p t) (digits p t) (t^2) (t^40) (t^19)
    (colors p t * colors p t^40) n (price (colors p t) (colors p t^4) n)
    (target p t) (block p t^12) (margin p t) (block p t^4)
    (1/block p t^4) (1/block p t^8) (1/(↑(p^t:ℕ):ℝ)^48) where
  base := h.prime.pos
  upper := one_le_mul_of_one_le_of_one_le h.sep.c1 (one_le_pow₀ h.sep.c1)
  large := (by norm_num : (2:ℝ) ≤ 10000).trans h.sep.xbig
  pos := h.qpos
  denom := one_le_pow₀ h.sep.j1
  step := h.m1
  speed := pow_nonneg h.bp.le _
  small := ⟨by have := h.bp;positivity,div_le_self zero_le_one (one_le_pow₀ h.sep.j1)⟩
  mass := h.sep.decay
  defect := h.sep.price_le
  mesh := h.mesh
  rounding := h.rounding
  tolerance := h.tolerance
  travel := h.travel
  motion := h.motion
  short := h.u_bound
  height := h.near_size
  fit := h.fit_control
  top := h.top
  bottom := h.bottom

end Regime

end
end HeckeResearch.Scales
end

section
/-! The full logarithmic range for the reflection-free moment problem. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open HeckeResearch.Sampling HeckeResearch.Windows HeckeResearch.Scaling
open HeckeResearch.Readings HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
namespace HeckeResearch.Scales
noncomputable section

variable {p B P n m t : ℕ} {K₀ C₀ : ℝ}

theorem Regime.admits (h : Regime p B P n m t K₀ C₀) :
    Admits p B P n m K₀ C₀ :=
  ⟨t,length p t,digits p t,t^2,t^40,t^19,2*digits p t,p^t,
    colors p t,colors p t^4,colors p t^40,1/(↑(p^t:ℕ):ℝ)^48,1/block p t^8,
    target p t,block p t^12,margin p t,block p t^4,1/block p t^4,1/(↑(p^t:ℕ):ℝ)^48,
    h.arithmetic,h.controls,h.limits⟩

theorem enough : Sufficient := by
  intro p B P ho hp K₀ C₀ hK _
  exact (stages p B P ho hp K₀ C₀ hK).mono fun _ h => h.admits

theorem moments : ∀ᶠ n : ℕ in atTop, HeckeShadow.goal n :=
  reduction enough

theorem all_large : ∃ N : ℕ, ∀ n ≥ N, Even n → HeckeShadow.goal n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp moments
  exact ⟨N,fun n hn _ => hN n hn⟩

end
end HeckeResearch.Scales
end
