import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.GaloisSigns

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from Separation in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Real logarithmic coordinates and integer rounding in the mixed unit lattice. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


def step (t : ℝ) := logPlace t grow 0

def slope (t : ℝ) := logPlace t turn 0 / step t

def cross (t : ℝ) (i : Axis) := logPlace t turn i - slope t * logPlace t grow i

def depth (t : ℝ) := cross t 2

def grade (t : ℝ) := (-2*step t / 3 - logPlace t grow 2) / depth t

def line (t k j : ℝ) (i : Axis) := k * logPlace t grow i + j * cross t i

def slack (t : ℝ) := ∑ i : Axis, (|logPlace t grow i| + |cross t i|)

def factor (t : ℝ) := Real.exp (slack t)

def nearUnit (t k j : ℝ) : Expo := expo ⌊k-slope t * (⌊j⌋ : ℤ)⌋ ⌊j⌋ 0

def fitter (t : ℝ) (a : Space) : Expo :=
  let k := a 0 / step t
  let j := (a 2 - k * logPlace t grow 2) / depth t
  nearUnit t k j

variable {t : ℝ}

theorem slack_nonneg (t : ℝ) : 0 ≤ slack t := sum_nonneg fun i _ => by positivity

theorem factor_pos (t : ℝ) : 0 < factor t := Real.exp_pos _

theorem factor_ge (t : ℝ) : 1 ≤ factor t := Real.one_le_exp_iff.mpr (slack_nonneg _)

theorem Root.step_pos (h : Root t) : 0 < step t := h.log_grow0

theorem Root.slope_pos (h : Root t) : 0 < slope t := div_pos h.log_turn0 h.step_pos

theorem Root.depth_pos (h : Root t) : 0 < depth t :=
  sub_pos.mpr ((mul_neg_of_pos_of_neg h.slope_pos h.log_grow2).trans h.log_turn2)

theorem Root.cross_zero (h : Root t) : cross t 0 = 0 := by
  rw [cross, slope, show logPlace t grow 0 = step t from rfl, div_mul_cancel₀ _ h.step_pos.ne',
    sub_self]

theorem Root.line_zero (h : Root t) (k j : ℝ) : line t k j 0 = k * step t := by
  rw [line, h.cross_zero, mul_zero, add_zero]
  rfl

theorem line_two (t k j : ℝ) : line t k j 2 = k * logPlace t grow 2 + j * depth t := rfl

theorem Root.line_sum (h : Root t) (k j : ℝ) : ∑ i, line t k j i = 0 := by
  simp only [line, cross, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.place_sum, mul_zero,
    sub_self, add_zero]

theorem Root.round_est (h : Root t) {a b : ℤ} {k j : ℝ}
    (h₁ : |(a : ℝ) + (b : ℝ) * slope t - k| ≤ 1)
    (h₂ : |(b : ℝ)-j| ≤ 1) (s : ZMod 2) (i : Axis) :
    |logPlace t (expo a b s) i - line t k j i| ≤ slack t := by
  rw [h.log_expo]
  have he : (a : ℝ)*logPlace t grow i + (b : ℝ)*logPlace t turn i - line t k j i =
      ((a:ℝ)+(b:ℝ)*slope t-k) * logPlace t grow i + ((b:ℝ)-j)*cross t i := by
    unfold line cross
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₃ := add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (logPlace t grow i)))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg (cross t i)))
  rw [one_mul, one_mul] at h₃
  apply h₃.trans
  exact single_le_sum (f := fun i => |logPlace t grow i| + |cross t i|)
    (fun _ _ => by positivity) (mem_univ i)

theorem Root.nearUnit_est (h : Root t) (k j : ℝ) (i : Axis) :
    |logPlace t (nearUnit t k j) i - line t k j i| ≤ slack t := by
  apply h.round_est
  · apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (k-slope t*(⌊j⌋:ℤ)),
      Int.lt_floor_add_one (k-slope t*(⌊j⌋:ℤ))]
  · exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one j], by linarith [Int.floor_le j]⟩

theorem Root.fitter_est (h : Root t) (a : Space) (ha : ∑ i, a i = 0) (i : Axis) :
    |logPlace t (fitter t a) i - a i| ≤ slack t := by
  let k := a 0 / step t
  let j := (a 2-k*logPlace t grow 2) / depth t
  have h0 : line t k j 0 = a 0 := by
    rw [h.line_zero]
    exact div_mul_cancel₀ _ h.step_pos.ne'
  have h2 : line t k j 2 = a 2 := by
    rw [line_two]
    unfold j
    rw [div_mul_cancel₀ _ h.depth_pos.ne', add_sub_cancel]
  have hl : line t k j = a := by
    have hs := h.line_sum k j
    rw [Fin.sum_univ_three] at hs ha
    funext m
    fin_cases m
    · exact h0
    · change line t k j 1 = a 1
      linarith
    · exact h2
  have hx := h.nearUnit_est k j i
  rw [hl] at hx
  exact hx

theorem Root.fitter_bound (h : Root t) (a : Space) (ha : ∑ i, a i = 0) (i : Axis) :
    |place t (fitter t a) i| ≤ factor t * Real.exp (a i) := by
  rw [factor, ←Real.exp_add]
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (h.place_ne _ _))).mp
  exact sub_le_iff_le_add.mp (abs_le.mp (h.fitter_est a ha i)).2

def balanced (t : ℝ) (n : ℕ) : Expo := fitter t (axisBox 0 (span (step t) n))

theorem Root.balanced_bound (h : Root t) (n : ℕ) (j : Axis) :
    (mesh (step t) n : ℝ) ^ (if j = 2 then 2 else 1 : ℕ) * |place t (balanced t n) j| ≤
       factor t * (if j = 0 then |place t grow 0| ^ (n-1) else 1) := by
  have ht : Real.exp (step t) = |place t grow 0| :=
    Real.exp_log (abs_pos.mpr (h.place_ne _ _))
  have he := mesh_balance (i := 0) (n := n) (a := place t (balanced t n))
    h.step_pos.le (factor_pos t).le (h.fitter_bound _ (axisBox_sum _ _)) j
  rw [ht] at he
  exact he

theorem Root.balanced_upper (h : Root t) (n : ℕ) :
    (mesh (step t) n : ℝ) * |place t (balanced t n) 0| ≤
       factor t * Real.exp (n * step t) := by
  have he := h.balanced_bound n 0
  simp only [show (0 : Axis) ≠ 2 by decide, ite_false, pow_one,ite_true] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (factor_pos _).le
  rw [←Real.exp_log (abs_pos.mpr (h.place_ne grow 0)), ←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le n 1) h.step_pos.le)

end Qrt2.Fejer

end
end

section

/-! Integer coordinates for the elongated region of logarithmic units. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


abbrev Site := ℤ × ℤ × ZMod 2

def alongCut (t : ℝ) (k : ℤ) := ⌊(k : ℝ) * grade t⌋

def acrossCut (t : ℝ) (b : ℤ) := ⌊(b : ℝ) * slope t⌋

def atSite (t : ℝ) (k j : ℤ) (s : ZMod 2) : Expo :=
  let b := j + alongCut t k
  expo (k - acrossCut t b) b s

def shear (t : ℝ) : Site ≃ Expo where
  toFun x := atSite t x.1 x.2.1 x.2.2
  invFun u :=
    let b := u.toAdd.2.1
    let k := u.toAdd.1 + acrossCut t b
    (k, b - alongCut t k, u.toAdd.2.2)
  left_inv := by
    rintro ⟨k,j,s⟩
    simp [atSite, expo]
  right_inv := by
    intro x
    obtain ⟨a,b,s,rfl⟩ := expo_split x
    simp [atSite, expo]

theorem shear_apply (t : ℝ) (k j : ℤ) (s : ZMod 2) :
    shear t (k,j,s) = atSite t k j s := rfl

theorem atSite_neg (t : ℝ) (k j : ℤ) (s : ZMod 2) :
    atSite t k j (1+s) = flip * atSite t k j s := by
  simp [atSite, flip, expo_mul]

theorem atSite_inj (t : ℝ) : Function.Injective (fun x : Site => atSite t x.1 x.2.1 x.2.2) :=
  (shear t).injective

variable {t : ℝ}

theorem Root.site_est (h : Root t) (k j : ℤ) (s : ZMod 2) (i : Axis) :
    |logPlace t (atSite t k j s) i -
        line t k (j + (k : ℝ)*grade t) i| ≤ slack t := by
  unfold atSite
  apply h.round_est
  · set b := j + alongCut t k
    unfold acrossCut
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.floor_le ((b:ℝ)*slope t)],
      by linarith [Int.lt_floor_add_one ((b:ℝ)*slope t)]⟩
  · unfold alongCut
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((k:ℝ)*grade t)],
      by linarith [Int.floor_le ((k:ℝ)*grade t)]⟩

theorem Root.line_cross (h : Root t) (k j : ℝ) :
    line t k (j + k*grade t) 2 = -2*k*step t/3 + j*depth t := by
  rw [line_two, add_mul, mul_assoc k, grade,
    div_mul_cancel₀ _ h.depth_pos.ne']
  ring

theorem Root.line_other (h : Root t) (k j : ℝ) :
    line t k (j + k*grade t) 1 = -k*step t/3 - j*depth t := by
  have hx := h.line_sum k (j+k*grade t)
  rw [Fin.sum_univ_three, h.line_zero, h.line_cross] at hx
  linarith

theorem Root.site_first (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |logPlace t (atSite t k j s) 0 - k*step t| ≤ slack t := by
  have ht := h.site_est k j s 0
  rw [h.line_zero] at ht
  exact ht

theorem Root.site_second (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |logPlace t (atSite t k j s) 1 - (-k*step t/3 - j*depth t)| ≤ slack t := by
  have ht := h.site_est k j s 1
  rw [h.line_other] at ht
  exact ht

theorem Root.site_third (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |logPlace t (atSite t k j s) 2 - (-2*k*step t/3 + j*depth t)| ≤ slack t := by
  have ht := h.site_est k j s 2
  rw [h.line_cross] at ht
  exact ht

theorem Root.site_upper (h : Root t) (k j : ℤ) (s : ZMod 2) :
    |place t (atSite t k j s) 0| ≤ factor t * Real.exp (k*step t) := by
  rw [factor, ←Real.exp_add]
  exact (Real.log_le_iff_le_exp (abs_pos.mpr (h.place_ne _ _))).mp
    (sub_le_iff_le_add.mp (abs_le.mp (h.site_first k j s)).2)

theorem Root.site_lower (h : Root t) (k j : ℤ) (s : ZMod 2) :
    Real.exp (k*step t) ≤ factor t * |place t (atSite t k j s) 0| := by
  apply (Real.le_log_iff_exp_le
    (mul_pos (factor_pos _) (abs_pos.mpr (h.place_ne _ _)))).mp
  rw [Real.log_mul (factor_pos _).ne' (abs_ne_zero.mpr (h.place_ne _ _)), factor, Real.log_exp]
  have ht := (abs_le.mp (h.site_first k j s)).1
  unfold logPlace at ht
  linarith

theorem Root.site_ceiling (h : Root t) (k j : ℤ) (s : ZMod 2) {r w : ℝ}
    (h₁ : -3*r ≤ (k:ℝ)*step t) (h₂ : (k:ℝ)*step t ≤ r)
    (h₃ : |(j:ℝ)*depth t| ≤ w) (i : Axis) :
    logPlace t (atSite t k j s) i ≤ wt i * (r + w) + slack t := by
  have hw := (abs_nonneg _).trans h₃
  obtain ⟨ha,hb⟩ := abs_le.mp h₃
  fin_cases i <;> norm_num [wt]
  · change logPlace t (atSite t k j s) 0 ≤ _
    linarith [(abs_le.mp (h.site_first k j s)).2]
  · change logPlace t (atSite t k j s) 1 ≤ _
    linarith [(abs_le.mp (h.site_second k j s)).2]
  · change logPlace t (atSite t k j s) 2 ≤ _
    linarith [(abs_le.mp (h.site_third k j s)).2]

theorem Root.site_shift_k (h : Root t) (x : Expo) {p q : Site}
    (he : shear t q = x * shear t p) :
    |(q.1 : ℝ) - (p.1 : ℝ)| * step t ≤ 2 * slack t + |logPlace t x 0| := by
  have h₁ := abs_le.mp (h.site_first p.1 p.2.1 p.2.2)
  have h₂ := abs_le.mp (h.site_first q.1 q.2.1 q.2.2)
  change -slack t ≤ logPlace t (shear t q) 0 - q.1 * step t ∧
    logPlace t (shear t q) 0 - q.1 * step t ≤ slack t at h₂
  change -slack t ≤ logPlace t (shear t p) 0 - p.1 * step t ∧
    logPlace t (shear t p) 0 - p.1 * step t ≤ slack t at h₁
  rw [he, h.log_mul] at h₂
  rw [←abs_of_pos h.step_pos, ←abs_mul, abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,le_abs_self (logPlace t x 0),
    neg_le_abs (logPlace t x 0)]

theorem Root.site_shift_j (h : Root t) (x : Expo) {p q : Site}
    (he : shear t q = x * shear t p) :
    |(q.2.1 : ℝ) - (p.2.1 : ℝ)| * depth t ≤
       4 * slack t + |logPlace t x 2| + |logPlace t x 0| := by
  have hk := h.site_shift_k x he
  rw [←abs_of_pos h.step_pos, ←abs_mul, abs_le] at hk
  have h₁ := abs_le.mp (h.site_third p.1 p.2.1 p.2.2)
  have h₂ := abs_le.mp (h.site_third q.1 q.2.1 q.2.2)
  change -slack t ≤ logPlace t (shear t q) 2 - (-2*q.1 * step t/3 + q.2.1 * depth t) ∧
    logPlace t (shear t q) 2 - (-2*q.1 * step t/3 + q.2.1 * depth t) ≤ slack t at h₂
  change -slack t ≤ logPlace t (shear t p) 2 - (-2*p.1 * step t/3 + p.2.1 * depth t) ∧
    logPlace t (shear t p) 2 - (-2*p.1 * step t/3 + p.2.1 * depth t) ≤ slack t at h₁
  rw [he, h.log_mul] at h₂
  rw [←abs_of_pos h.depth_pos, ←abs_mul, abs_le]
  constructor <;> linarith only [hk.1,hk.2,h₁.1,h₁.2,h₂.1,h₂.2,
    le_abs_self (logPlace t x 2),neg_le_abs (logPlace t x 2), slack_nonneg t,abs_nonneg (logPlace t x 0)]

theorem Root.site_shift (h : Root t) (x : Expo) :
    ∃ C : ℕ, ∀ p q, shear t q = x * shear t p →
      |q.1 - p.1| ≤ (C : ℤ) ∧ |q.2.1 - p.2.1| ≤ (C : ℤ) := by
  let K := (2*slack t+|logPlace t x 0|) / step t
  let J := (4*slack t+|logPlace t x 2|+|logPlace t x 0|) / depth t
  obtain ⟨C,hC⟩ := exists_nat_gt (max K J)
  refine ⟨C, fun p q he => ⟨?_,?_⟩⟩
  · have hk := (le_div_iff₀ h.step_pos).mpr (h.site_shift_k x he)
    have h' := hk.trans ((le_max_left K J).trans hC.le)
    exact_mod_cast h'
  · have hj := (le_div_iff₀ h.depth_pos).mpr (h.site_shift_j x he)
    have h' := hj.trans ((le_max_right K J).trans hC.le)
    exact_mod_cast h'

end Qrt2.Fejer

end
end

section

/-! A finite pool of units, with exact integer parameters and uniform archimedean bounds. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


def slab (A B : ℝ) : Finset ℤ := Icc (-⌊A⌋) ⌊B⌋

theorem mem_slab {A B : ℝ} {j : ℤ} : j ∈ slab A B ↔ -A ≤ (j:ℝ) ∧ (j:ℝ) ≤ B := by
  rw [slab, mem_Icc, neg_le, Int.le_floor, Int.cast_neg, neg_le, Int.le_floor]

theorem slab_pos {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 < (slab A B).card :=
  card_pos.mpr ⟨0, mem_slab.mpr (by simpa using And.intro (neg_nonpos.mpr hA) hB)⟩

theorem slab_error {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |((slab A B).card : ℝ) - (A+B)| ≤ 1 := by
  have ha := Int.floor_nonneg.mpr hA
  have hb := Int.floor_nonneg.mpr hB
  have ht : ((slab A B).card : ℤ) = ⌊B⌋ + 1 - -⌊A⌋ := by
    rw [slab, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  have hv := congrArg (fun x : ℤ => (x:ℝ)) ht
  push_cast at hv
  rw [hv]
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le A, Int.floor_le B, Int.lt_floor_add_one A,
    Int.lt_floor_add_one B]

def regular (η : ℝ) := 0 < η ∧ 5*η < 1

def logSize (T : ℕ) := 4 * Real.log T

def arm (η : ℝ) (T : ℕ) := (1 - 5*η) * Real.log T

def breadth (η : ℝ) (T : ℕ) := η * Real.log T

def rows (t η : ℝ) (T : ℕ) : Finset ℤ :=
  slab (3 * arm η T / step t) (arm η T / step t)

def lanes (t η : ℝ) (T : ℕ) : Finset ℤ :=
  slab (breadth η T / depth t) (breadth η T / depth t)

def region (t : ℝ) (K J : Finset ℤ) : Finset Expo :=
  (K ×ˢ J ×ˢ (univ : Finset (ZMod 2))).map (shear t).toEmbedding

def pool (t η : ℝ) (T : ℕ) : Finset Expo := region t (rows t η T) (lanes t η T)

variable {t η : ℝ} {T : ℕ} {K J : Finset ℤ} {u : Expo}

theorem logSize_lim : Tendsto logSize atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<4)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem logSize_pos (hT : 2 ≤ T) : 0 < logSize T :=
  mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1 < T by omega)))

theorem logSize_pow (T : ℕ) : logSize T = Real.log ((T:ℝ)^4) := by
  rw [logSize, Real.log_pow]
  norm_num

theorem regular.arm_nonneg (hη : regular η) (hT : 2 ≤ T) : 0 ≤ arm η T :=
  mul_nonneg (sub_nonneg.mpr hη.2.le) (Real.log_nonneg (by exact_mod_cast hT.trans' (by decide)))

theorem regular.breadth_nonneg (hη : regular η) (hT : 2 ≤ T) : 0 ≤ breadth η T :=
  mul_nonneg hη.1.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))

theorem mem_region : u ∈ region t K J ↔
    ((shear t).symm u).1 ∈ K ∧ ((shear t).symm u).2.1 ∈ J := by
  rw [region, Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro hx
    exact ⟨(shear t).symm u, by simpa using hx, (shear t).apply_symm_apply _⟩

theorem atSite_mem {k j : ℤ} {s : ZMod 2} :
    atSite t k j s ∈ region t K J ↔ k ∈ K ∧ j ∈ J := by
  rw [← shear_apply, mem_region, Equiv.symm_apply_apply]

theorem region_card (t : ℝ) (K J : Finset ℤ) :
    (region t K J).card = K.card * J.card * 2 := by
  simp [region, ZMod.card, mul_assoc]

theorem pool_card (t η : ℝ) (T : ℕ) :
    (pool t η T).card = (rows t η T).card * (lanes t η T).card * 2 :=
  region_card _ _ _

theorem region_flip : flip * u ∈ region t K J ↔ u ∈ region t K J := by
  obtain ⟨⟨k,j,s⟩,rfl⟩ := (shear t).surjective u
  rw [shear_apply, ←atSite_neg, atSite_mem, atSite_mem]

theorem pool_flip : flip * u ∈ pool t η T ↔ u ∈ pool t η T := region_flip

theorem Root.rows_pos (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (rows t η T).card := by
  have ha := hη.arm_nonneg hT
  have hl := h.step_pos
  exact slab_pos (by positivity) (by positivity)

theorem Root.lanes_pos (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (lanes t η T).card := by
  have ha := hη.breadth_nonneg hT
  have hl := h.depth_pos
  exact slab_pos (by positivity) (by positivity)

theorem Root.pool_pos (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    0 < (pool t η T).card := by
  rw [pool_card]
  exact Nat.mul_pos (Nat.mul_pos (h.rows_pos hη hT) (h.lanes_pos hη hT)) (by decide)

theorem Root.mem_rows (h : Root t) {k : ℤ} :
    k ∈ rows t η T ↔ -3 * arm η T ≤ k * step t ∧ k * step t ≤ arm η T := by
  rw [rows, mem_slab, ←neg_div, neg_mul,
    div_le_iff₀ h.step_pos, le_div_iff₀ h.step_pos]

theorem Root.mem_lanes (h : Root t) {j : ℤ} :
    j ∈ lanes t η T ↔ |(j:ℝ)*depth t| ≤ breadth η T := by
  rw [lanes, mem_slab, ←neg_div, div_le_iff₀ h.depth_pos, le_div_iff₀ h.depth_pos, abs_le]

theorem Root.rows_error (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    |((rows t η T).card : ℝ) * step t - (1-5*η) * logSize T| ≤ step t := by
  have ha := hη.arm_nonneg hT
  have hl := h.step_pos
  have hx := slab_error (show 0 ≤ 3 * arm η T / step t by positivity)
    (show 0 ≤ arm η T / step t by positivity)
  have hh := mul_le_mul_of_nonneg_right hx hl.le
  rw [one_mul] at hh
  have he : ((rows t η T).card : ℝ) * step t - (1-5*η) * logSize T =
      (((rows t η T).card : ℝ) - (3*arm η T/step t + arm η T/step t))*step t := by
    rw [sub_mul _ _ (step t), add_mul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne']
    unfold logSize arm
    ring
  rw [he, abs_mul, abs_of_pos hl]
  exact hh

theorem Root.lanes_error (h : Root t) (hη : regular η) (hT : 2 ≤ T) :
    |((lanes t η T).card : ℝ) * depth t - 2*breadth η T| ≤ depth t := by
  have ha := hη.breadth_nonneg hT
  have hl := h.depth_pos
  have hx := slab_error (show 0 ≤ breadth η T / depth t by positivity)
    (show 0 ≤ breadth η T / depth t by positivity)
  have hh := mul_le_mul_of_nonneg_right hx hl.le
  rw [one_mul] at hh
  have he : ((lanes t η T).card : ℝ) * depth t - 2*breadth η T =
      (((lanes t η T).card : ℝ) - (breadth η T/depth t + breadth η T/depth t))*depth t := by
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hl.ne']
    ring
  rw [he, abs_mul, abs_of_pos hl]
  exact hh

theorem Root.pool_bound (h : Root t) (hu : u ∈ pool t η T) (i : Axis) :
    logPlace t u i ≤ wt i * ((1-4*η)*Real.log T) + slack t := by
  obtain ⟨⟨k,j,s⟩,rfl⟩ := (shear t).surjective u
  rw [pool, shear_apply, atSite_mem, h.mem_rows, h.mem_lanes] at hu
  have hx := h.site_ceiling k j s hu.1.1 hu.1.2 hu.2 i
  rw [shear_apply]
  unfold arm breadth at hx
  linarith

theorem Root.pool_small (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ∀ i, |place t u i| ≤ (T:ℝ) ^ (wt i * (1-3*η)) := by
  have hp := Tendsto.const_mul_atTop hη.1
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 2, hp.eventually (eventually_ge_atTop (slack t))]
    with T hT ht u hu i
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < T by omega))]
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (h.place_ne _ _))).mp
  change logPlace t u i ≤ _
  change slack t ≤ η * Real.log T at ht
  have hw := h.pool_bound hu i
  have hs := slack_nonneg t
  fin_cases i <;> norm_num [wt] at hw ⊢ <;> linarith

end Qrt2.Fejer

end
end

section

/-! Quantitative control of translates of the sheared unit pool. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


variable {t η : ℝ}

theorem length_ratio {f : ℕ → ℝ} {a c : ℝ}
    (he : ∀ᶠ T : ℕ in atTop, |f T - a * logSize T| ≤ c) :
    Tendsto (fun T : ℕ => f T / logSize T) atTop (𝓝 a) := by
  have ht := logSize_lim.const_div_atTop c
  have hl : Tendsto (fun T => a-c/logSize T) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ht
  have hu : Tendsto (fun T => a+c/logSize T) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 2, he] with T hT h
    rw [le_div_iff₀ (logSize_pos hT), sub_mul, div_mul_cancel₀ _ (logSize_pos hT).ne']
    linarith [(abs_le.mp h).1]
  · filter_upwards [eventually_ge_atTop 2, he] with T hT h
    rw [div_le_iff₀ (logSize_pos hT), add_mul, div_mul_cancel₀ _ (logSize_pos hT).ne']
    linarith [(abs_le.mp h).2]

theorem Root.rows_ratio (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((rows t η T).card : ℝ) * step t / logSize T)
      atTop (𝓝 (1-5*η)) := by
  exact length_ratio (c := step t) (by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact h.rows_error hη hT)

theorem Root.lanes_ratio (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((lanes t η T).card : ℝ) * depth t / logSize T)
      atTop (𝓝 (2*η/4)) := by
  apply length_ratio (c := depth t)
  filter_upwards [eventually_ge_atTop 2] with T hT
  rw [show 2*η/4*logSize T = 2*breadth η T by unfold logSize breadth; ring]
  exact h.lanes_error hη hT

theorem Root.pool_ratio (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((pool t η T).card : ℝ) / (logSize T)^2)
      atTop (𝓝 (4*(1-5*η)*η/(4*step t*depth t))) := by
  have hl := ((h.rows_ratio hη).mul (h.lanes_ratio hη)).mul_const (2/(step t * depth t))
  convert hl using 2
  · rw [pool_card]
    push_cast
    field_simp [h.step_pos.ne', h.depth_pos.ne']
  · ring

theorem card_atTop_of_ratio {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : Tendsto (fun T => f T * b / logSize T) atTop (𝓝 a)) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Tendsto.const_mul_atTop
    (div_pos (half_pos ha) hb) logSize_lim)
  filter_upwards [eventually_ge_atTop 2, hl.eventually (lt_mem_nhds (half_lt_self ha))]
    with T hT ht
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact (lt_div_iff₀ (logSize_pos hT)).mp ht |>.le

theorem Root.rows_lim (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((rows t η T).card : ℝ)) atTop atTop :=
  card_atTop_of_ratio (sub_pos.mpr hη.2) h.step_pos (h.rows_ratio hη)

theorem Root.lanes_lim (h : Root t) (hη : regular η) :
    Tendsto (fun T : ℕ => ((lanes t η T).card : ℝ)) atTop atTop :=
  card_atTop_of_ratio (div_pos (mul_pos (by norm_num) hη.1) (by norm_num)) h.depth_pos
    (h.lanes_ratio hη)

theorem region_subset {K K' J J' : Finset ℤ} (hk : K ⊆ K') (hj : J ⊆ J') :
    region t K J ⊆ region t K' J' := by
  intro x hx
  rw [mem_region] at hx ⊢
  exact ⟨hk hx.1,hj hx.2⟩

theorem interval_core (a b : ℤ) (C : ℕ) :
    Icc (a+C) (b-C) ⊆ Icc a b ∧ (Icc a b).card ≤ (Icc (a+C) (b-C)).card + 2*C := by
  constructor
  · intro x hx
    rw [mem_Icc] at hx ⊢
    omega
  · rw [Int.card_Icc, Int.card_Icc]
    omega

def escape (x : Expo) (S : Finset Expo) : Finset Expo := S.filter (fun y => x*y ∉ S)

/-- At most a fixed number of boundary rows or columns are lost on translation. -/
theorem Root.escape_bound (h : Root t) (x : Expo) :
    ∃ C : ℕ, ∀ a b c d : ℤ,
      (escape x (region t (Icc a b) (Icc c d))).card ≤
      4*C*((Icc a b).card+(Icc c d).card) := by
  obtain ⟨C,hC⟩ := h.site_shift x
  refine ⟨C, fun a b c d => ?_⟩
  let K := Icc a b
  let J := Icc c d
  let K' := Icc (a+C) (b-C)
  let J' := Icc (c+C) (d-C)
  obtain ⟨hk,hk'⟩ := interval_core a b C
  obtain ⟨hj,hj'⟩ := interval_core c d C
  have sub : region t K' J' ⊆ region t K J := region_subset hk hj
  have he : escape x (region t K J) ⊆ region t K J \ region t K' J' := by
    intro y hy
    obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hy₀, fun hb => hy₁ ?_⟩
    have hs := hC ((shear t).symm y) ((shear t).symm (x*y)) (by simp)
    rw [mem_region] at hb ⊢
    rw [abs_le, abs_le] at hs
    have hx := mem_Icc.mp hb.1
    have hw := mem_Icc.mp hb.2
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  apply (card_le_card he).trans
  rw [card_sdiff_of_subset sub, region_card, region_card]
  change K.card * J.card * 2 - K'.card * J'.card * 2 ≤ 4*C*(K.card + J.card)
  have hk₀ : K'.card ≤ K.card := card_le_card hk
  have hk₁ : K.card * J.card ≤ (K'.card + 2*C) * J.card := Nat.mul_le_mul_right _ hk'
  have hj₁ : K'.card * J.card ≤ K'.card * (J'.card + 2*C) := Nat.mul_le_mul_left _ hj'
  have hk₂ := Nat.mul_le_mul_left C hk₀
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

theorem Root.pool_folner (h : Root t) (hη : regular η) (x : Expo) :
    Tendsto (fun T : ℕ => ((escape x (pool t η T)).card : ℝ) / (pool t η T).card)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.escape_bound x
  have hm := ((h.rows_lim hη).const_div_atTop (2*(C:ℝ))).add
    ((h.lanes_lim hη).const_div_atTop (2*(C:ℝ)))
  rw [add_zero] at hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hm
  · exact Eventually.of_forall fun T => by positivity
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hp : (0:ℝ) < (pool t η T).card := by exact_mod_cast h.pool_pos hη hT
  have hek : (escape x (pool t η T)).card ≤
      4*C*((rows t η T).card+(lanes t η T).card) := hC _ _ _ _
  rw [div_le_iff₀ hp]
  apply (Nat.cast_le.mpr hek).trans
  have hr : (0:ℝ) < (rows t η T).card := by exact_mod_cast h.rows_pos hη hT
  have hl : (0:ℝ) < (lanes t η T).card := by exact_mod_cast h.lanes_pos hη hT
  rw [pool_card]
  push_cast
  apply le_of_eq
  field_simp
  ring

end Qrt2.Fejer

end
end

section

/-! Separation of two real places by squares of units. The first coordinate
of a log-lattice vector can approach zero while the second goes to infinity.
A difference of two distant terms of a convergent subsequence of fractional
parts works uniformly, including a rational slope. -/

noncomputable section
open Filter
open scoped Topology

namespace Qrt2.Fejer
open Rank

lemma lattice_near (τ : ℝ) : ∃ a b : ℕ → ℤ,
    Tendsto (fun n => (a n : ℝ)) atTop atTop ∧
    Tendsto (fun n => (a n : ℝ) * τ + (b n : ℝ)) atTop (𝓝 0) := by
  let u (n : ℕ) := Int.fract ((n : ℝ) * τ)
  have hu (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hu
  let r (n : ℕ) := φ n + n
  let ψ (n : ℕ) := φ (r n)
  let a (n : ℕ) : ℤ := ψ n - (φ n : ℤ)
  let b (n : ℕ) : ℤ := ⌊(φ n : ℝ) * τ⌋ - ⌊(ψ n : ℝ) * τ⌋
  refine ⟨a,b,?_,?_⟩
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_)
      tendsto_natCast_atTop_atTop
    have hp : φ n + n ≤ ψ n := hφ.id_le (r n)
    have hp' : (φ n : ℝ) + n ≤ (ψ n : ℝ) := by exact_mod_cast hp
    simp only [a,Int.cast_sub,Int.cast_natCast]
    linarith
  · have hr : Tendsto r atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left _ _) tendsto_id
    have hy : Tendsto (fun n => u (ψ n) - u (φ n)) atTop (𝓝 (x-x)) :=
      (hx.comp hr).sub hx
    rw [sub_self] at hy
    refine hy.congr' (Eventually.of_forall fun n => ?_)
    simp only [u,Int.fract,a,b,Int.cast_sub,Int.cast_natCast]
    ring

lemma lattice_up (τ C D : ℝ) (hp : 0 < C - τ * D) :
    ∃ a b : ℕ → ℤ, Tendsto (fun n => (a n : ℝ) * τ + b n) atTop (𝓝 0) ∧
      Tendsto (fun n => (a n : ℝ) * C + (b n : ℝ) * D) atTop atTop := by
  obtain ⟨a,b,ha,hb⟩ := lattice_near τ
  refine ⟨a,b,hb,?_⟩
  have hy := hb.mul_const D
  rw [zero_mul] at hy
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1)
    (ha.atTop_mul_const hp))
  filter_upwards [hy.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with n hn
  linarith

lemma lattice_axis (A B C D : ℝ) (hB : B ≠ 0) (h : A*D-C*B ≠ 0) :
    ∃ a b : ℕ → ℤ, Tendsto (fun n => (a n : ℝ) * A + (b n : ℝ) * B) atTop (𝓝 0) ∧
      Tendsto (fun n => (a n : ℝ) * C + (b n : ℝ) * D) atTop atTop := by
  have hne : C - A / B * D ≠ 0 := by
    intro h0
    apply h
    field_simp at h0
    linarith
  have first {a b : ℕ → ℤ}
      (ht : Tendsto (fun n => (a n : ℝ) * (A / B) + (b n : ℝ)) atTop (𝓝 0)) :
      Tendsto (fun n => (a n : ℝ) * A + (b n : ℝ) * B) atTop (𝓝 0) := by
    have ht' := ht.mul_const B
    rw [zero_mul] at ht'
    refine ht'.congr' (Eventually.of_forall fun n => ?_)
    field_simp
  rcases hne.lt_or_gt with hl|hl
  · obtain ⟨a,b,ha,hb⟩ := lattice_up (A / B) (-C) (-D) (by linarith)
    refine ⟨fun n => -a n,fun n => -b n,?_,?_⟩
    · have hn := (first ha).neg
      rw [neg_zero] at hn
      refine hn.congr' (Eventually.of_forall fun n => ?_)
      simp only [Int.cast_neg]
      ring
    · refine hb.congr' (Eventually.of_forall fun n => ?_)
      simp only [Int.cast_neg]
      ring
  · obtain ⟨a,b,ha,hb⟩ := lattice_up (A / B) C D hl
    exact ⟨a,b,first ha,hb⟩

variable {t : ℝ}

lemma Root.log_turn1 (h : Root t) : logPlace t turn 1 < 0 := by
  have hs := h.place_sum turn
  rw [Fin.sum_univ_three] at hs
  linarith [h.log_turn0,h.log_turn2]

lemma Root.log_turn_ne (h : Root t) (i : Axis) : logPlace t turn i ≠ 0 := by
  fin_cases i
  · exact h.log_turn0.ne'
  · exact h.log_turn1.ne
  · exact h.log_turn2.ne'

lemma Root.det_ne (h : Root t) (i j : Axis) (hij : i ≠ j) :
    logPlace t grow i * logPlace t turn j - logPlace t grow j * logPlace t turn i ≠ 0 := by
  have hg := h.place_sum grow
  have hu := h.place_sum turn
  rw [Fin.sum_univ_three] at hg hu
  have hg1 : logPlace t grow 1 = -(logPlace t grow 0 + logPlace t grow 2) := by linarith
  have hu1 : logPlace t turn 1 = -(logPlace t turn 0 + logPlace t turn 2) := by linarith
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num
    first | linarith only [h.det_pos] | simp only [hg1,hu1]; linarith only [h.det_pos]

lemma Root.separate (h : Root t) (i j : Axis) (hij : i ≠ j) :
    ∃ g : ℕ → Expo, Tendsto (fun n => place t (g n) i) atTop (𝓝 1) ∧
      Tendsto (fun n => |place t (g n) j|) atTop atTop := by
  obtain ⟨a,b,ha,hb⟩ := lattice_axis _ _ _ _ (h.log_turn_ne i) (h.det_ne i j hij)
  let x (n : ℕ) := expo (a n) (b n) 0
  have hi : Tendsto (fun n => logPlace t (x n) i) atTop (𝓝 0) := by
    simp only [x,h.log_expo]
    exact ha
  have hj : Tendsto (fun n => logPlace t (x n) j) atTop atTop := by
    simp only [x,h.log_expo]
    exact hb
  refine ⟨fun n => x n * x n,?_,?_⟩
  · have hi' := Real.continuous_exp.continuousAt.tendsto.comp (hi.add hi)
    rw [add_zero,Real.exp_zero] at hi'
    refine hi'.congr' (Eventually.of_forall fun n => ?_)
    change Real.exp (logPlace t (x n) i + logPlace t (x n) i) = place t (x n * x n) i
    rw [← h.log_mul,logPlace,Real.exp_log (abs_pos.mpr (h.place_ne _ _)),h.place_mul,
      abs_of_nonneg (mul_self_nonneg _)]
  · have hj' := Real.tendsto_exp_atTop.comp (hj.atTop_mul_const (by norm_num : (0 : ℝ) < 2))
    refine hj'.congr' (Eventually.of_forall fun n => ?_)
    change Real.exp (logPlace t (x n) j * 2) = _
    rw [mul_two,← h.log_mul,logPlace,Real.exp_log (abs_pos.mpr (h.place_ne _ _))]

lemma Root.place_inv (h : Root t) (x : Expo) (i : Axis) :
    place t x⁻¹ i = (place t x i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.place_mul,inv_mul_cancel,place_one]


end Qrt2.Fejer
end
end
