import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup076

-- SPDX-License-Identifier: Apache-2.0

section
-- PigmentVote
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {f : I → Ink G} {g : I → J → Ink G}

def votePrice (C : ℝ) (k : ℕ) := 1+(2*(1+C))^k
def sumPrice (C : ℝ) (k : ℕ) := 1+k*(2*(1+C))^k
def partPrice (C : ℝ) (k : ℕ) := 2*C*sumPrice C k

lemma Tame.vote (hf : ∀ i, Tame s φ Δ B C (f i)) (k : ℕ) :
    Tame s φ Δ B (votePrice C k) (fun l ξ => Project.vote k (fun i => f i l ξ)) :=
  ((avg hf).flip.pow k).flip

lemma Tame.series (hv : Tame s φ Δ B C v) (k : ℕ) :
    Tame s φ Δ B (sumPrice C k) (fun l ξ => Mesh.series k (v l ξ)) := by
  let f (i : ℕ) : Ink G := fun l ξ => (1-v l ξ)^min i k
  have h (i : ℕ) : Tame s φ Δ B ((2*(1+C))^k) (f i) :=
    (hv.flip.pow (min i k)).mono (pow_le_pow_right₀ (by linarith only [hv.price]) (min_le_right ..))
  have he : (fun l ξ => Mesh.series k (v l ξ)) =
      (fun l ξ => ∑ i ∈ range k, f i l ξ) := by
    funext l ξ
    exact sum_congr rfl fun i hi => by simp only [f,min_eq_left (mem_range.mp hi).le]
  rw [he]
  simpa only [card_range,sumPrice] using Tame.sum hv.scale h (range k)

lemma Tame.portion (hf : ∀ i, Tame s φ Δ B C (f i)) (k : ℕ) (i : I) :
    Tame s φ Δ B (partPrice C k) (fun l ξ => Project.portion k (fun j => f j l ξ) i) :=
  (hf i).mul ((avg hf).series k)

lemma Tame.draw (hg : ∀ i j, Tame s φ Δ B C (g i j)) (u : I × J × J) :
    Tame s φ Δ B (2*C*C) (fun l ξ => splitDraw (fun i j => g i j l ξ) u) := by
  by_cases he : u.2.1 = u.2.2
  · simp only [splitDraw,he,ite_true]
    have h := (hg u.1 u.2.1).mul (hg u.1 u.2.2)
    exact const _ _ _ h.scale h.price (by rw [abs_zero]; exact h.pos.le)
  simp only [splitDraw,ite_eq_right he]
  exact (hg _ _).mul (hg _ _)

lemma Tame.stagger [LinearOrder I] (hf : ∀ i, Tame s φ Δ B C (f i)) (i : I) :
    Tame s φ Δ B (2*C*(2*(1+C))^Fintype.card I)
      (fun l ξ => Bridge.stagger (fun j => f j l ξ) i) :=
  (hf i).mul (prod_le (hf i).scale (hf i).flip.price (fun j => (hf j).flip) _
    (card_le_univ _))

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentMicro
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


lemma Tame.refinement (hv : Tame s φ Δ B C v) (h : C ≤ (k:ℝ)) :
    Mesh.moderate φ Δ B s.t k (v none) := by
  intro r hr ht
  have hc := h.trans (Nat.cast_le.mpr hr)
  have hr' := hv.price.trans hc
  have hp := zero_lt_one.trans_le hr'
  have hl : s.valid (.micro r) := ⟨hr',ht⟩
  have h₁ : C*s.cost (.micro r) ≤ (r:ℝ)^300 := by
    rw [Gauge.cost]
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (r:ℝ)^40)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hr' (by decide)
  refine ⟨v (some (.micro r)),(hv.fee _ hl).mono (mul_le_mul_of_nonneg_right h₁ hv.scale)
    (exp_le_exp.mpr h₁),fun ξ => (hv.close _ hl ξ).trans ?_⟩
  rw [Gauge.error,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr' (by decide)

open Mesh
variable [Mobile.Reach] {m Y T h : ℕ} [Fintype (Γ n)] {δ p : ℝ}
  {Q : ConeSelection (freezeStep Y) 0 ε δ p D T h ∅}
  {V : Front.Batch} {w : Ink (Γ n)} {θ H : ℝ}

theorem offered (hl : Lamp Q n ((horizontal (freezeStep Y) s.t).pair V) z H)
    (ha : Rating C θ k) (hk : C ≤ (k:ℝ)) (hz : z ≠ 0) (hZ : nrm z ≤ Y)
    (hs : s.t*B ≤ (Mobile.cover s.t:ℝ)/2)
    (hU : Small ((horizontal (freezeStep Y) s.t).pair V) z Q.lattice B)
    (hw : Tame s (gridMap n) Q.lattice B C w)
    (hh : above ((horizontal (freezeStep Y) s.t).pair V) (gridMap n) z θ (w none)) :
    Signal Q V s.t k θ (Mesh.budget H C θ) (through (w none) (fun u => (Q.F n 0 u:ℂ))) :=
  hl.supply ha hz hZ hw.scale hs hU (hw.bound none) hh (hw.refinement hk)

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentRise
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


def toll (d : ℝ) := Real.sqrt ((4/d)^2*(Fintype.card Sensors:ℝ))

def noise (d : ℝ) (k : ℕ) := toll d / Real.sqrt k

lemma noise_bound (d : ℝ) (hr : 1 ≤ (r:ℝ)) (hr' : r^40 ≤ k) :
    noise d k ≤ toll d * (1/(r:ℝ)^16) := by
  have hp := zero_lt_one.trans_le hr
  rw [noise,mul_one_div]
  have hs : (r:ℝ)^16 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact (pow_le_pow_right₀ hr (by decide : 16*2 ≤ 40)).trans (by exact_mod_cast hr')
  exact div_le_div_of_nonneg_left (by unfold toll; positivity) (by positivity) hs

def tone (k : ℕ) (a d : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :=
  (coarseAt k a d U φ z ξ:ℝ)

lemma tone_range (k : ℕ) (a d : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    tone k a d U φ z ξ ∈ Set.Icc (0:ℝ) 1 := (coarseAt k a d U φ z ξ).property

lemma tone_error (hk : 0 < k) (hd : 0 < d) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
    (ξ : AddChar G ℂ) :
    |Window.rise a d (U.intensity φ z ξ) - tone k a d U φ z ξ| ≤ noise d k := by
  have ht (x y : Sensors → unitInterval) (D : ℝ) (_ : 0 ≤ D) (he : ∀ i, |(x i:ℝ)-y i| ≤ D) :
      |Window.rise a d (sense x) - Window.rise a d (sense y)| ≤ (4/d)*D :=
    (rise_lip a hd _ _).trans <| (div_le_div_of_nonneg_right (sense_lip x y he) hd.le).trans_eq
      (by ring)
  have he := poly_error hk.ne' (F:=fun s => Window.rise a d (sense s)) ht (sensors U φ z ξ)
  rw [sense_sensors] at he
  have hh := sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_div (by positivity)] at hh
  exact hh

lemma rise_off (hd : 0 < d) (h : x ≤ a) : Window.rise a d x = 0 := by
  rw [Window.rise,edgeClip,max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) hd.le),min_eq_right zero_le_one]

lemma rise_on (hd : 0 < d) (h : a+d ≤ x) : Window.rise a d x = 1 := by
  have h₁ : 1 ≤ (x-a) / d := (le_div_iff₀ hd).mpr (by linarith only [h])
  rw [Window.rise,edgeClip,min_eq_left (h₁.trans (le_max_right ..))]

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentShade
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


lemma unit_mul {x y : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (k : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg h.1 k.1,(mul_le_of_le_one_right h.1 k.2).trans h.2⟩

namespace Gauge
variable (s : Gauge) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
  (ξ : AddChar G ℂ)

def weak := tone s.H (a+2*s.d) s.d U φ z ξ * switch s.n s.H (a+s.d) s.d U φ z ξ

def strong := s.weak a U φ z ξ * switch s.n s.K a s.d U φ z ξ

def trueValue := if U.intensity φ z ξ ≤ a then 0 else s.strong a U φ z ξ

def shade : Ink G
  | none => s.trueValue a U φ z
  | some .main => s.strong a U φ z
  | some .strip => s.weak a U φ z
  | some (.micro r) =>
      if r^40 ≤ s.H then tone (r^40) (a+2*s.d) s.d U φ z else s.weak a U φ z

lemma weak_range : s.weak a U φ z ξ ∈ Set.Icc (0:ℝ) 1 :=
  unit_mul (tone_range _ _ _ _ _ _ _) (majority_range _ _)

lemma strong_range : s.strong a U φ z ξ ∈ Set.Icc (0:ℝ) 1 :=
  unit_mul (s.weak_range _ _ _ _ _) (majority_range _ _)

lemma exact_range : s.trueValue a U φ z ξ ∈ Set.Icc (0:ℝ) 1 := by
  unfold trueValue
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact s.strong_range _ _ _ _ _

lemma shade_range : UnitCost (s.shade a U φ z) := by
  intro l ξ
  match l with
  | none => exact s.exact_range _ _ _ _ _
  | some .main => exact s.strong_range _ _ _ _ _
  | some .strip => exact s.weak_range _ _ _ _ _
  | some (.micro r) =>
    rw [shade]
    split
    · exact tone_range _ _ _ _ _ _ _
    exact s.weak_range _ _ _ _ _

lemma live (h : s.shade a U φ z none ξ ≠ 0) : a < U.intensity φ z ξ := by
  contrapose! h
  simp only [shade,trueValue,ite_eq_left h]

lemma main_error : s.error .main ≤ s.error .strip :=
  pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) s.longer

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentThin
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


namespace Gauge
variable (s : Gauge) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
  (ξ : AddChar G ℂ)

lemma strong_low (h : U.intensity φ z ξ ≤ a) :
    s.strong a U φ z ξ ≤ s.error .main := by
  refine (mul_le_of_le_one_left (show 0 ≤ switch s.n s.K a s.d U φ z ξ from
    (majority_range _ _).1) (s.weak_range a U φ z ξ).2).trans ?_
  exact (switch_toggles s.coarse s.gap s.K a U φ z ξ).1 h

lemma weak_low (h : U.intensity φ z ξ ≤ a+s.d) :
    s.weak a U φ z ξ ≤ s.error .strip := by
  refine (mul_le_of_le_one_left (show 0 ≤ switch s.n s.H (a+s.d) s.d U φ z ξ from
    (majority_range _ _).1) (tone_range _ _ _ _ _ _ _).2).trans ?_
  exact (switch_toggles s.coarse s.gap s.H _ U φ z ξ).1 h

lemma true_main : |s.trueValue a U φ z ξ-s.strong a U φ z ξ| ≤ s.error .main := by
  unfold trueValue
  split
  · rename_i h
    rw [zero_sub,abs_neg,abs_of_nonneg (s.strong_range _ _ _ _ _).1]
    exact s.strong_low a U φ z ξ h
  rw [sub_self,abs_zero]
  exact s.err _

lemma true_weak_le : s.trueValue a U φ z ξ ≤ s.weak a U φ z ξ := by
  unfold trueValue
  split
  · exact (s.weak_range _ _ _ _ _).1
  exact mul_le_of_le_one_right (s.weak_range _ _ _ _ _).1 (majority_range _ _).2

lemma true_weak : |s.trueValue a U φ z ξ-s.weak a U φ z ξ| ≤ s.error .strip := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (s.true_weak_le a U φ z ξ))]
  rcases le_total (U.intensity φ z ξ) (a+s.d) with h|h
  · exact (sub_le_self _ (s.exact_range a U φ z ξ).1).trans (s.weak_low a U φ z ξ h)
  have hh := switch_toggles s.coarse s.gap s.K a U φ z ξ
  have he := lt_of_lt_of_le (lt_add_of_pos_right _ s.gap) h
  rw [trueValue,ite_eq_right he.not_ge,strong,← mul_one_sub]
  have hr := mul_le_of_le_one_left
    (sub_nonneg.mpr (show switch s.n s.K a s.d U φ z ξ ≤ 1 from (majority_range _ _).2))
    (s.weak_range a U φ z ξ).2
  exact hr.trans ((hh.2 h).trans s.main_error)

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentThick
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


lemma factor_error {w u v E F : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1)
    (he : |u-w| ≤ E) (hf : u ≠ 0 → 1-v ≤ F) (hp : 0 ≤ F) :
    |u-w*v| ≤ E+F := by
  by_cases h : u = 0
  · rw [h,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hw.1 hv.1)]
    rw [h,zero_sub,abs_neg,abs_of_nonneg hw.1] at he
    exact (mul_le_of_le_one_right hw.1 hv.2).trans (he.trans (le_add_of_nonneg_right hp))
  refine (abs_sub_le _ w _).trans (add_le_add he ?_)
  rw [← mul_one_sub,abs_of_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hv.2))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hv.2) hw.2).trans (hf h)

namespace Gauge
variable (s : Gauge) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
  (ξ : AddChar G ℂ)
def slack := noise s.d s.H + 2*s.error .strip

lemma weak_near :
    |Window.rise (a+2*s.d) s.d (U.intensity φ z ξ) - s.weak a U φ z ξ| ≤
      noise s.d s.H + s.error .strip := by
  refine factor_error (tone_range _ _ _ _ _ _ _) (majority_range _ _)
    (tone_error s.positive s.gap _ _ _ _ _) ?_ (s.err _)
  intro h
  have hh : a+s.d+s.d ≤ U.intensity φ z ξ := by
    by_contra! he
    exact h (rise_off s.gap (by linarith only [he]))
  exact (switch_toggles s.coarse s.gap s.H _ U φ z ξ).2 hh

lemma full_near :
    |Window.rise (a+2*s.d) s.d (U.intensity φ z ξ) - s.trueValue a U φ z ξ| ≤ s.slack := by
  refine (abs_sub_le _ (s.weak a U φ z ξ) _).trans ?_
  rw [abs_sub_comm (s.weak ..)]
  exact (add_le_add (s.weak_near _ _ _ _ _) (s.true_weak _ _ _ _ _)).trans_eq
    (by unfold slack; ring)

lemma full (h : a+3*s.d ≤ U.intensity φ z ξ) :
    1-s.shade a U φ z none ξ ≤ s.slack := by
  have h₁ := s.full_near a U φ z ξ
  rw [rise_on s.gap (by linarith only [h])] at h₁
  exact (le_abs_self _).trans h₁

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentZoom
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


namespace Gauge
variable (s : Gauge) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
  (ξ : AddChar G ℂ)

lemma save_small (hr : s.valid (.micro r)) :
    s.error .strip ≤ 1/(r:ℝ)^16 := by
  apply s.saving.trans
  have h := zero_lt_one.trans_le hr.1
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hr.1 (by decide : 16 ≤ 2400)).trans hr.2)

lemma zoom (hr : s.valid (.micro r)) :
    |s.trueValue a U φ z ξ-s.shade a U φ z (some (.micro r)) ξ| ≤
      (2*toll s.d+2)*s.error (.micro r) := by
  have hs := s.save_small hr
  have hp := zero_lt_one.trans_le hr.1
  have ht : 0 ≤ toll s.d := sqrt_nonneg _
  rw [shade,Gauge.error]
  split
  · rename_i h
    let x := Window.rise (a+2*s.d) s.d (U.intensity φ z ξ)
    refine (abs_sub_le _ x _).trans ?_
    have hn : 0 < r^40 := pow_pos (Nat.cast_pos.mp hp) _
    rw [abs_sub_comm (s.trueValue ..)]
    apply (add_le_add (s.full_near a U φ z ξ)
      (tone_error hn s.gap (a+2*s.d) U φ z ξ)).trans
    unfold slack
    linarith only [hs,noise_bound s.d hr.1 h,noise_bound s.d hr.1 (le_refl (r^40))]
  exact (s.true_weak _ _ _ _ _).trans (hs.trans
    (le_mul_of_one_le_left (by positivity) (by linarith only [ht])))

lemma shade_close (hc : 2*toll s.d+2 ≤ C) (l : Tier) (hl : s.valid l) :
    |s.shade a U φ z none ξ-s.shade a U φ z (some l) ξ| ≤ C*s.error l := by
  have h : 1 ≤ C := by linarith only [hc,show 0 ≤ toll s.d from sqrt_nonneg _]
  have he (j : Tier) := le_mul_of_one_le_left (s.err j) h
  cases l with
  | main => exact (s.true_main a U φ z ξ).trans (he .main)
  | strip => exact (s.true_weak a U φ z ξ).trans (he .strip)
  | micro r => exact (s.zoom a U φ z ξ hl).trans (mul_le_mul_of_nonneg_right hc (s.err _))

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentBand
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


def Sized (φ : O →+ G) (Δ : AddSubgroup O) (B x : ℝ) (v : AddChar G ℂ → ℝ) :=
  Band φ Δ (x*B) (exp x) (fun ξ => (v ξ:ℂ))

variable {f g : AddChar G ℂ → ℝ}

lemma Sized.mono (hf : Sized φ Δ B x f) (hB : 0 ≤ B) (h : x ≤ y) :
    Sized φ Δ B y f := Band.mono hf (mul_le_mul_of_nonneg_right h hB) (exp_le_exp.mpr h)

lemma Sized.mul (hf : Sized φ Δ B x f) (hg : Sized φ Δ B y g) :
    Sized φ Δ B (x+y) (fun ξ => f ξ*g ξ) := by
  unfold Sized at *
  rw [add_mul,exp_add]
  simpa only [Complex.ofReal_mul] using hf.mul hg

def baseRate : ℝ := 2*Fintype.card Sensors

def switchRate (n : ℕ) := 2*(2+baseRate*n)

lemma pow_cost (k : ℕ) :
    ((3:ℝ)^k)^Fintype.card Sensors ≤ exp (baseRate*k) := by
  have h : 3 ≤ exp 2 := by linarith only [add_one_le_exp 2]
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h k)
    (Fintype.card Sensors)).trans_eq ?_
  rw [← exp_nat_mul,← exp_nat_mul]
  unfold baseRate
  congr 1
  ring

lemma tone_sized (hB : 0 ≤ B) (h : Small U z Δ B) (k : ℕ) (a d : ℝ) (φ : O →+ G) :
    Sized φ Δ B (baseRate*k) (tone k a d U φ z) := by
  refine (coarse_band hB h k a d φ).mono ?_ (pow_cost k)
  unfold baseRate
  linarith only [show 0 ≤ (Fintype.card Sensors:ℝ)*k*B by positivity]

lemma switch_cost (n k : ℕ) : switchCost n k ≤ exp (switchRate n*k) := by
  have h : 3 ≤ exp 2 := by linarith only [add_one_le_exp 2]
  let X := ((3:ℝ)^n)^Fintype.card Sensors
  have hs : X+(1+X) ≤ exp 2 * exp (baseRate*n) := by
    apply le_trans _ (mul_le_mul h (pow_cost n) (by positivity) (exp_pos _).le)
    have hh : 1 ≤ X := one_le_pow₀ (one_le_pow₀ (by norm_num))
    change X+(1+X) ≤ 3*X
    linarith only [hh]
  refine (pow_le_pow_left₀ (by unfold X; positivity) hs (2*k)).trans_eq ?_
  rw [← exp_add,← exp_nat_mul]
  push_cast
  unfold switchRate
  congr 1
  ring

lemma switch_sized (hB : 0 ≤ B) (h : Small U z Δ B) (n k : ℕ) (a d : ℝ) (φ : O →+ G) :
    Sized φ Δ B (switchRate n*k) (switch n k a d U φ z) := by
  refine (switch_smooth hB h n k a d φ).band.mono ?_ (switch_cost n k)
  unfold switchRad switchRate baseRate
  push_cast
  linarith only [show 0 ≤ (Fintype.card Sensors:ℝ)*k*n*B by positivity,
    show 0 ≤ (k:ℝ)*B by positivity]

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentRate
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


def shadePrice (n : ℕ) (d : ℝ) := baseRate + 2*switchRate n + (2*toll d + 2)

lemma shade_price (n : ℕ) (d : ℝ) :
    1 ≤ shadePrice n d ∧ 2*toll d + 2 ≤ shadePrice n d ∧
    baseRate + 2*switchRate n ≤ shadePrice n d := by
  have h : 0 ≤ baseRate := by unfold baseRate; positivity
  have h' : 0 ≤ switchRate n := by unfold switchRate; positivity
  have hp : 0 ≤ toll d := sqrt_nonneg _
  unfold shadePrice
  exact ⟨by linarith,by linarith,by linarith⟩

namespace Gauge
variable (s : Gauge) (a : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O)
  (ξ : AddChar G ℂ)

lemma weak_sized (hB : 0 ≤ B) (h : Small U z Δ B) :
    Sized φ Δ B ((baseRate+switchRate s.n)*s.H) (s.weak a U φ z) := by
  rw [add_mul]
  exact (tone_sized hB h s.H (a+2*s.d) s.d φ).mul
    (switch_sized hB h s.n s.H (a+s.d) s.d φ)

lemma strong_sized (hB : 0 ≤ B) (h : Small U z Δ B) :
    Sized φ Δ B ((baseRate+2*switchRate s.n)*s.K) (s.strong a U φ z) := by
  have hh := (s.weak_sized a U φ z hB h).mul (switch_sized hB h s.n s.K a s.d φ)
  refine hh.mono hB ?_
  have hc : 0 ≤ baseRate + switchRate s.n := by unfold switchRate baseRate; positivity
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr s.longer) hc]

lemma sized (hB : 0 ≤ B) (h : Small U z Δ B) (l : Tier) :
    Sized φ Δ B (shadePrice s.n s.d*s.cost l) (s.shade a U φ z (some l)) := by
  obtain ⟨_,_,hp⟩ := shade_price s.n s.d
  have hh : 0 ≤ switchRate s.n := by unfold switchRate baseRate; positivity
  have hc : baseRate+switchRate s.n ≤ shadePrice s.n s.d := by linarith
  have ht : 0 ≤ baseRate := by unfold baseRate; positivity
  cases l with
  | main =>
    exact (s.strong_sized a U φ z hB h).mono hB
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  | strip =>
    exact (s.weak_sized a U φ z hB h).mono hB
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  | micro r =>
    rw [shade,cost,← Nat.cast_pow]
    split
    · exact (tone_sized hB h _ _ _ φ).mono hB
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rename_i he
    exact (s.weak_sized a U φ z hB h).mono hB
      (mul_le_mul hc (Nat.cast_le.mpr (le_of_not_ge he)) (by positivity)
        (by linarith only [ht,hh,hc]))

theorem tame (hB : 0 ≤ B) (h : Small U z Δ B) :
    Tame s φ Δ B (shadePrice s.n s.d) (s.shade a U φ z) := by
  obtain ⟨h₁,h₂,_⟩ := shade_price s.n s.d
  refine ⟨hB,h₁,?_,fun l _ => s.sized a U φ z hB h l,
    fun l hl ξ => s.shade_close a U φ z ξ h₂ l hl⟩
  intro l ξ
  obtain ⟨hl,hu⟩ := s.shade_range a U φ z l ξ
  exact (abs_of_nonneg hl).trans_le (hu.trans h₁)

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentDeck
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


def dualPrice (n : ℕ) (d : ℝ) := 2*shadePrice n d*shadePrice n d

def ballotPrice (n : ℕ) (d : ℝ) (k : ℕ) := votePrice (dualPrice n d) k

def slipPrice (n : ℕ) (d : ℝ) (k : ℕ) := partPrice (dualPrice n d) k

namespace Gauge
variable (s : Gauge) (P : Deck) (a : ℝ) (φ : O →+ G) (z : O)

def localAt (i : P.W.I) (j : P.S.I) : Ink G :=
  s.shade (a+s.d) P.V φ (z*(P.scale i j:O))

def twin (t : P.Ticket) : Ink G :=
  fun l ξ => splitDraw (fun i j => s.localAt P a φ z i j l ξ) t

def ballot (k : ℕ) : Ink G := fun l ξ => vote k (fun t => s.twin P a φ z t l ξ)

def slip (k : ℕ) (t : P.Ticket) : Ink G :=
  fun l ξ => portion k (fun t => s.twin P a φ z t l ξ) t

lemma twin_tame (hB : 0 ≤ B) (h : P.Readable z Δ B) (t : P.Ticket) :
    Tame s φ Δ B (dualPrice s.n s.d) (s.twin P a φ z t) :=
  Tame.draw (g:=s.localAt P a φ z) (fun i j => s.tame _ _ _ _ hB (h i j)) t

lemma ballot_tame (hB : 0 ≤ B) (h : P.Readable z Δ B) (k : ℕ) :
    Tame s φ Δ B (ballotPrice s.n s.d k) (s.ballot P a φ z k) :=
  Tame.vote (s.twin_tame P a φ z hB h) k

lemma slip_tame (hB : 0 ≤ B) (h : P.Readable z Δ B) (k : ℕ) (t : P.Ticket) :
    Tame s φ Δ B (slipPrice s.n s.d k) (s.slip P a φ z k t) :=
  Tame.portion (s.twin_tame P a φ z hB h) k t

lemma local_range (i : P.W.I) (j : P.S.I) : UnitCost (s.localAt P a φ z i j) :=
  s.shade_range _ _ _ _

lemma twin_range (t : P.Ticket) : UnitCost (s.twin P a φ z t) :=
  fun l ξ => splitDraw_bound (fun i j => s.local_range P a φ z i j l ξ) _

lemma ballot_range (k : ℕ) : UnitCost (s.ballot P a φ z k) := by
  intro l ξ
  have h (t) := s.twin_range P a φ z t l ξ
  have h₀ := expect_nonneg (s:=univ) fun t _ => (h t).1
  have h₁ := expect_le univ_nonempty fun t _ => (h t).2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h₁) (sub_le_self _ h₀)),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr h₁) _)⟩

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentTally
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


def Trial (l : Tier) := l = .main ∨ l = .strip

lemma Trial.good (h : Trial l) (s : Gauge) : s.valid l := by
  rcases h with rfl|rfl <;> trivial

namespace Gauge
variable (s : Gauge) (P : Deck) (a : ℝ) (φ : O →+ G) (z : O)

lemma quiet (hl : Trial l) (ξ : AddChar G ℂ) (h : U.intensity φ z ξ ≤ a) :
    s.shade a U φ z (some l) ξ ≤ s.error l := by
  rcases hl with rfl|rfl
  · exact s.strong_low _ _ _ _ _ h
  exact s.weak_low _ _ _ _ _ (h.trans (le_add_of_nonneg_right s.gap.le))

lemma slip_zero {t : P.Ticket} (ht : t.2.1 = t.2.2) (k : ℕ) (l : Option Tier)
    (ξ : AddChar G ℂ) : s.slip P a φ z k t l ξ = 0 := by
  simp [slip,portion,twin,splitDraw,ht]

lemma slip_low (hl : Trial l) (k : ℕ) (t : P.Ticket) (ξ : AddChar G ℂ)
    (h : P.V.intensity φ (z*(P.unit1 t:O)) ξ ≤ a+s.d ∨
         P.V.intensity φ (z*(P.unit2 t:O)) ξ ≤ a+s.d) :
    |s.slip P a φ z k t (some l) ξ| ≤ s.error l * k := by
  have h' := portion_range (fun t => s.twin_range P a φ z t (some l) ξ) k t
  have hv := splitDraw_le (fun i j => s.local_range P a φ z i j (some l) ξ) t
  rw [slip,abs_of_nonneg h'.1]
  refine h'.2.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rcases h with h|h
  · exact hv.1.trans (s.quiet _ _ _ hl ξ h)
  exact hv.2.trans (s.quiet _ _ _ hl ξ h)

lemma ballot_high (h : P.Accurate U s.d τ) (ha : 0 ≤ a)
    (hs : s.slack ≤ s.d) (k : ℕ) (ξ : AddChar G ℂ) (he : a+6*s.d ≤ U.intensity φ z ξ) :
    1-s.ballot P a φ z k none ξ ≤ (1-s.d^2/2)^k := by
  have hi := s.gap
  have hh : s.d^2/2 ≤ 𝔼 t, s.twin P a φ z t none ξ := by
    refine splitDraw_many (x:=fun i j => P.V.intensity φ (z*(P.scale i j:O)) ξ)
      (w:=fun i j => s.localAt P a φ z i j none ξ) (a:=a+3*s.d)
      (by positivity) hi.le hs (fun _ _ => Batch.intensity_le _ _ _ _)
      (fun _ _ => s.local_range _ _ _ _ _ _ _ _) ?_ h.2.1 ?_
    · intro i j hv
      exact s.full _ _ _ _ _ (by linarith only [hv])
    exact (show a+3*s.d+3*s.d ≤ U.intensity φ z ξ by linarith only [he]).trans
      (h.mean φ z ξ)
  unfold ballot vote
  rw [sub_sub_cancel]
  exact pow_le_pow_left₀
    (sub_nonneg.mpr (expect_le univ_nonempty fun t _ => (s.twin_range _ _ _ _ t none ξ).2))
    (sub_le_sub_left hh 1) _

end Gauge

end
end Sixteen.Front.Bridge.Palette

end

section
-- PigmentLoss
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}


variable {F : G → ℂ} {R M : ℝ} {X : G → ℝ}

lemma Trial.pos (h : Trial l) (s : Gauge) : 0 < s.error l := by
  rcases h with rfl|rfl <;> simp only [Gauge.error] <;> positivity

lemma Tame.mass (hv : Tame s φ Δ B C v) (l : Option Tier) (F : G → ℂ) :
    sqVol (through (v l) F) ≤ C^2*sqVol F :=
  wave_bound F _ (v l) (hv.bound l) (through_eq _ _)

lemma Tame.weight (hv : Tame s φ Δ B C v) (hl : s.valid l) (hf : Bounded F 1) :
    Bounded (through (v (some l)) F) (exp (C*s.cost l)) := by
  simpa only [mul_one] using through_bound (v:=v (some l)) (hv.fee _ hl) hf zero_le_one

lemma Tame.miss (hv : Tame s φ Δ B C v) (hl : s.valid l) (F : G → ℂ) :
    sqVol (through (v none) F-through (v (some l)) F) ≤ (C*s.error l)^2*sqVol F :=
  wave_error F (through (v none) F) (v none) (v (some l))
    (fun χ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.close _ hl χ) 2)
    (through_eq _ _)

lemma Tame.loss (hv : Tame s φ Δ B C v) (hw : Tame s φ Δ B C w) (hl : Trial l)
    (hf : ∀ x, |X x| ≤ R) (hR : 0 < R) (j : Option Tier) (F : G → ℂ) :
    ‖form X (through (v none) F-through (v (some l)) F) (through (w j) F)‖ ≤
      2*R*C^2*s.error l*sqVol F := by
  have he := hl.pos s
  have h₁ : R^2 ≤ R/(s.error l)*(R*s.error l) := by field_simp; exact le_rfl
  apply (form_price _ _ hf (by positivity) (by positivity) h₁).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (hv.miss (hl.good _) F) (by positivity))
    (mul_le_mul_of_nonneg_left (hw.mass j F) (by positivity))).trans_eq ?_
  field_simp
  ring

theorem Tame.recover (hv : Tame s φ Δ B C v) (hw : Tame s φ Δ B C w) (hl : Trial l)
    (hf : ∀ x, |X x| ≤ R) (hR : 0 < R)
    (he : ‖form X (through (v (some l)) F) (through (w (some l)) F)‖ ≤ M) :
    ‖form X (through (v none) F) (through (w none) F)‖ ≤
      M + 4*R*C^2*s.error l*sqVol F := by
  rw [form_split X _ _ (through (v (some l)) F) (through (w (some l)) F)]
  apply (norm_add_le _ _).trans
  rw [form_swap X (through (v (some l)) F) _]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add he (hv.loss hw hl hf hR none F)))
    (hw.loss hv hl hf hR (some l) F)).trans_eq (by ring)

end
end Sixteen.Front.Bridge.Palette

end
