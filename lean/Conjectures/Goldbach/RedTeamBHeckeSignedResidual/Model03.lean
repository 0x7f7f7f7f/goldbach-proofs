import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Vertical
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastModel03 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup003, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Labels
noncomputable section
open scoped MatrixGroups UpperHalfPlane Classical
namespace DM
open DM.Grid Finset UpperHalfPlane Matrix

abbrev SL := SL(2, ℤ)
abbrev reduce (n : ℕ) : SL →* SL(2,ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)
abbrev Label (n : ℕ) := (reduce n).range
abbrev label (n : ℕ) : SL →* Label n := (reduce n).rangeRestrict

variable {n : ℕ}

def lift (q : Label n) : SL := ((reduce n).rangeRestrict_surjective q).choose

lemma label_lift (q : Label n) : label n (lift q) = q :=
  ((reduce n).rangeRestrict_surjective q).choose_spec

def bottom (q : Label n) : Pair n := (q.val 1 0,q.val 1 1)

lemma reduce_apply (n : ℕ) (g : SL) (i j : Fin 2) :
    reduce n g i j = (g i j : ZMod n) := rfl

lemma bottom_label (n : ℕ) (g : SL) :
    bottom (label n g) = red n (g 1 0,g 1 1) := rfl

lemma bottom_prim (q : Label n) : IsCoprime (bottom q).1 (bottom q).2 := by
  have e := q.val.property
  rw [Matrix.det_fin_two] at e
  refine ⟨-q.val 0 1,q.val 0 0,?_⟩
  simp only [bottom]
  linear_combination e

lemma label_card (n : ℕ) [NeZero n] : Fintype.card (Label n) ≤ n^4 := by
  let f (g : Label n) (i : Fin 2) (j : Fin 2) := g.val i j
  have hf : Function.Injective f := by
    intro g h e
    exact Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun (congrFun e i) j))
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul] using
    Fintype.card_le_of_injective f hf

def trans (i : ℤ) : SL := ModularGroup.T ^ i

lemma trans_eq (i : ℤ) : (trans i).val = !![1,i;0,1] := ModularGroup.coe_T_zpow i

lemma trans_z (i : ℤ) (z : ℍ) : trans i • z = (i:ℝ) +ᵥ z := modular_T_zpow_smul _ _

lemma bottom_trans (g : SL) (i : ℤ) :
    (trans i * g) 1 0 = g 1 0 ∧ (trans i * g) 1 1 = g 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two,trans_eq]

lemma label_trans (g : SL) (i : ℤ) (n : ℕ) :
    bottom (label n (trans i * g)) = bottom (label n g) := by
  rw [bottom_label,bottom_label,(bottom_trans _ _).1,(bottom_trans _ _).2]

lemma trans_iff (n : ℕ) (a b : ℤ) :
    label n (trans a) = label n (trans b) ↔ (a:ZMod n) = b := by
  constructor
  · intro e
    have t : reduce n (trans a) = reduce n (trans b) := congrArg Subtype.val e
    have f := congrArg (fun g : SL(2,ZMod n) => g 0 1) t
    change reduce n (trans a) 0 1 = reduce n (trans b) 0 1 at f
    rw [reduce_apply, reduce_apply, trans_eq, trans_eq] at f
    exact f
  · intro e
    apply Subtype.ext
    change reduce n _ = reduce n _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trans_eq,e]

lemma translate_to [NeZero n] (g : SL) (q : Label n) (h : bottom q = bottom (label n g)) :
    ∃ i ∈ range n, label n (trans i * g) = q := by
  let m := q.val * (reduce n g)⁻¹
  have e0 : q.val 1 0 = reduce n g 1 0 := congrArg Prod.fst h
  have e1 : q.val 1 1 = reduce n g 1 1 := congrArg Prod.snd h
  have det := (reduce n g).property
  rw [Matrix.det_fin_two] at det
  have u : m 1 0 = 0 := by
    simp only [m,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,e0,e1]
    simp
    ring
  have v : m 1 1 = 1 := by
    simp only [m,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,e0,e1]
    simp at det ⊢
    linear_combination det
  have w : m 0 0 = 1 := by
    have hh := m.property
    rw [Matrix.det_fin_two,u,v,mul_one,mul_zero,sub_zero] at hh
    exact hh
  refine ⟨(m 0 1).val,mem_range.mpr (ZMod.val_lt _),?_⟩
  have et : reduce n (trans (m 0 1).val) = m := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trans_eq,u,v,w]
  apply Subtype.ext
  change reduce n _ = q.val
  rw [map_mul,et]
  exact inv_mul_cancel_right _ _

end DM
end

-- Radial
noncomputable section
namespace DM
open Real
open scoped ComplexConjugate

def turn (u : ℂ) := u / conj u
def tent (T x : ℝ) := max 0 (1 - T * |x - 1|)
def radial (T : ℝ) (u : ℂ) := tent T (‖u‖^2)
def stamp (F : ℂ → ℂ) (T : ℝ) (u : ℂ) : ℂ := (radial T u : ℂ) * F (turn u)

lemma turn_zero : turn 0 = 0 := by simp [turn]

lemma turn_norm {u : ℂ} (h : u ≠ 0) : ‖turn u‖ = 1 := by
  rw [turn,norm_div,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr h)]

lemma turn_bd (u : ℂ) : ‖turn u‖ ≤ 1 := by
  by_cases h : u = 0
  · simp [h,turn_zero]
  exact (turn_norm h).le

lemma turn_mul (u v : ℂ) : turn (u*v) = turn u * turn v := by
  simp only [turn,map_mul,div_mul_div_comm]

lemma turn_real {u : ℝ} (hu : u ≠ 0) : turn u = 1 := by
  rw [turn,Complex.conj_ofReal,div_self (by exact_mod_cast hu)]

lemma turn_lip {u v : ℂ} (h : 1/2 ≤ ‖u‖) :
    ‖turn u - turn v‖ ≤ 4 * ‖u-v‖ := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he (w : ℂ) : turn w * conj w = w := by
    by_cases hw : w = 0
    · simp [hw]
    exact div_mul_cancel₀ _ (by simpa using hw)
  have ha : ‖turn u - turn v‖ * ‖u‖ ≤ 2 * ‖u-v‖ := by
    rw [← RCLike.norm_conj (K := ℂ) u, ← norm_mul,sub_mul,he]
    have e : u - turn v * conj u = (u-v) - turn v * conj (u-v) := by
      rw [map_sub,mul_sub,he]
      ring
    rw [e]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,RCLike.norm_conj]
    linarith only [mul_le_of_le_one_left (norm_nonneg (u-v)) (turn_bd v)]
  nlinarith only [ha,mul_le_mul_of_nonneg_left h (norm_nonneg (turn u - turn v))]

lemma tent_pos (T x : ℝ) : 0 ≤ tent T x := le_max_left _ _
lemma tent_bd {T : ℝ} (ht : 0 ≤ T) (x : ℝ) : tent T x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tent_ne {T x : ℝ} (ht : 2 ≤ T) (h : tent T x ≠ 0) :
    1/2 < x ∧ x < 3/2 := by
  have e : 0 < 1 - T * |x-1| := by
    by_contra! a
    exact h (max_eq_left a)
  have b := abs_lt.mp (show |x-1| < 1/2 by nlinarith [abs_nonneg (x-1)])
  constructor <;> linarith

lemma radial_ne {T : ℝ} (ht : 2 ≤ T) {u : ℂ} (h : radial T u ≠ 0) :
    1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3/2 := by
  obtain ⟨h1,h2⟩ := tent_ne ht h
  constructor <;> nlinarith [norm_nonneg u]

lemma radial_zero {T : ℝ} (ht : 2 ≤ T) : radial T 0 = 0 := by
  by_contra h
  have := (radial_ne ht h).1
  rw [norm_zero] at this
  linarith

lemma tent_lip {T : ℝ} (ht : 0 ≤ T) (x y : ℝ) :
    |tent T x - tent T y| ≤ T * |x-y| := by
  have aux (x y : ℝ) : tent T x - tent T y ≤ T * |x-y| := by
    apply sub_le_iff_le_add.mpr
    refine max_le (add_nonneg (by positivity) (tent_pos _ _)) ?_
    refine le_trans ?_ (add_le_add (le_refl _) (le_max_right _ _))
    have h := abs_sub_le y x 1
    rw [abs_sub_comm y x] at h
    linarith [mul_le_mul_of_nonneg_left h ht]
  rw [abs_sub_le_iff]
  exact ⟨aux x y,by rw [abs_sub_comm x y]; exact aux y x⟩

lemma radial_lip {T : ℝ} (ht : 2 ≤ T) {u v : ℂ} (h : radial T u ≠ 0) :
    |radial T u - radial T v| ≤ 4*T * ‖u-v‖ := by
  have hu := (radial_ne ht h).2
  have hp : 0 ≤ T := by linarith
  by_cases hv : ‖v‖ ≤ 2
  · refine (tent_lip hp (‖u‖^2) (‖v‖^2)).trans ?_
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)),
      show 4*T * ‖u-v‖ = T * (4 * ‖u-v‖) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _)
      (abs_nonneg _) (by norm_num)) hp
  have he : 1/2 ≤ ‖u-v‖ := by linarith [norm_sub_norm_le v u,norm_sub_rev u v]
  have h1 : |radial T u - radial T v| ≤ 1 := by
    rw [radial,radial,abs_le]
    constructor <;> linarith [tent_bd hp (‖u‖^2),tent_bd hp (‖v‖^2),
      tent_pos T (‖u‖^2),tent_pos T (‖v‖^2)]
  exact h1.trans (by nlinarith)

structure Pattern (C : ℝ) (F : ℂ → ℂ) : Prop where
  one : 1 ≤ C
  bd : ∀ w, ‖w‖ ≤ 1 → ‖F w‖ ≤ C
  lip : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖F u - F v‖ ≤ C * ‖u-v‖

variable {F : ℂ → ℂ} {C T : ℝ} (h : Pattern C F) (ht : 2 ≤ T)
include h ht

lemma Pattern.stamp_bd (u : ℂ) : ‖stamp F T u‖ ≤ C := by
  rw [stamp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ radial T u from tent_pos _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (tent_bd (show 0 ≤ T by linarith) (‖u‖^2))).trans
    (h.bd _ (turn_bd _))

lemma Pattern.stamp_aux {u v : ℂ} (hu : radial T u ≠ 0) :
    ‖stamp F T u - stamp F T v‖ ≤ 8*T*C * ‖u-v‖ := by
  have hp := zero_lt_one.trans_le h.one
  have hT : 0 < T := by linarith
  have e : stamp F T u - stamp F T v =
      ((radial T u:ℂ) - radial T v) * F (turn v) +
        (radial T u:ℂ) * (F (turn u) - F (turn v)) := by unfold stamp; ring
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ radial T u from tent_pos _ _)]
  refine (add_le_add (mul_le_mul (radial_lip ht hu) (h.bd _ (turn_bd v)) (norm_nonneg _)
    (by positivity)) ((mul_le_of_le_one_left (norm_nonneg _) (tent_bd hT.le (‖u‖^2))).trans
      ((h.lip _ _ (turn_bd u) (turn_bd v)).trans (mul_le_mul_of_nonneg_left
        (turn_lip (radial_ne ht hu).1) hp.le)))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ T by linarith)
    (mul_nonneg hp.le (norm_nonneg (u-v)))]

lemma Pattern.stamp_lip (u v : ℂ) : ‖stamp F T u - stamp F T v‖ ≤ 8*T*C * ‖u-v‖ := by
  by_cases hu : radial T u = 0
  · by_cases hv : radial T v = 0
    · rw [stamp,stamp,hu,hv,Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,norm_zero]
      have := h.one
      positivity
    rw [norm_sub_rev,norm_sub_rev u]
    exact h.stamp_aux ht hv
  exact h.stamp_aux ht hu

end DM
end

-- Shape
noncomputable section
namespace DM
open DM.Grid UpperHalfPlane
open scoped UpperHalfPlane

def arrow (z : ℍ) (x : Pt) := ((x.1:ℂ)*z + x.2) / (Real.sqrt z.im:ℂ)

def shape (F : ℂ → ℂ) (T : ℝ) (z : ℍ) (x : Pt) := stamp F T (arrow z x)

variable {z : ℍ} {T C B : ℝ} {F : ℂ → ℂ}

lemma min_height (hz : z ∈ ModularGroup.fdo) : 1/2 ≤ z.im := by
  have h := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
  by_contra! hn
  nlinarith [z.im_pos]

lemma min_root (hz : z ∈ ModularGroup.fdo) : 1/2 ≤ Real.sqrt z.im := by
  nlinarith [Real.sqrt_nonneg z.im,Real.sq_sqrt z.im_pos.le,min_height hz]

lemma arrow_norm (z : ℍ) (x : Pt) :
    ‖arrow z x‖ = ‖(x.1:ℂ)*z + x.2‖ / Real.sqrt z.im := by
  rw [arrow,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma arrow_box (hz : z ∈ ModularGroup.fdo) {x : Pt} (ha : ‖arrow z x‖ ≤ 2) :
    |x.1| ≤ 2 / Real.sqrt z.im ∧ |x.2| ≤ 4 * Real.sqrt z.im := by
  rw [arrow_norm,div_le_iff₀ (Real.sqrt_pos.mpr z.im_pos)] at ha
  have h1 := (Complex.abs_im_le_norm _).trans ha
  have h2 := (Complex.abs_re_le_norm _).trans ha
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,coe_im,abs_mul,abs_of_pos z.im_pos] at h1
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,coe_re] at h2
  have hs : |x.1*z.re| ≤ 2 * Real.sqrt z.im := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hz.2.le.trans (min_height hz)) (abs_nonneg _)).trans h1
  constructor
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr z.im_pos)]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr z.im_pos)
    rwa [mul_assoc,← sq, Real.sq_sqrt z.im_pos.le]
  calc
    |x.2| = |(x.1*z.re+x.2) - x.1*z.re| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

lemma arrow_diff (hz : z ∈ ModularGroup.fdo) (hB : 2 ≤ B) (hy : z.im ≤ B)
    (x y : Pt) (δ : ℝ) (h1 : |x.1-y.1| ≤ δ) (h2 : |x.2-y.2| ≤ δ) :
    ‖arrow z x - arrow z y‖ ≤ 8 * B * δ := by
  have h0 := (abs_nonneg _).trans h1
  have e : arrow z x - arrow z y =
      (((x.1-y.1:ℝ):ℂ) * z + ((x.2-y.2:ℝ):ℂ)) / (Real.sqrt z.im:ℂ) := by
    rw [arrow,arrow,← sub_div]
    push_cast
    ring
  rw [e,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr z.im_pos)]
  have h : ‖(z:ℂ)‖ ≤ 2*B := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [coe_re,coe_im,abs_of_pos z.im_pos]
    linarith [hz.2]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul h1 h (norm_nonneg _) h0) h2).trans ?_
  linarith only [h0,mul_le_mul_of_nonneg_right hB h0,
    mul_le_mul_of_nonneg_left (min_root hz) (show 0 ≤ B*δ by positivity)]

lemma Pattern.test (h : Pattern C F) (ht : 2 ≤ T) (hz : z ∈ ModularGroup.fdo)
    (hT : T ≤ B) (hC : C ≤ B) (hy : z.im ≤ B) :
    Test (64 * B^3) (shape F T z) := by
  have h1 := h.one
  have hB : 1 ≤ B := h1.trans hC
  have hbig : B ≤ B^3 := le_self_pow₀ hB (by decide)
  have hv (x y : Pt) (δ : ℝ) (hx : |x.1-y.1| ≤ δ) (hy' : |x.2-y.2| ≤ δ) :
      ‖shape F T z x - shape F T z y‖ ≤ 64*B^3 * δ := by
    have hδ := (abs_nonneg _).trans hx
    refine (h.stamp_lip ht _ _).trans ?_
    refine (mul_le_mul (show 8*T*C ≤ 8*B*B by gcongr)
      (arrow_diff hz (ht.trans hT) hy _ _ _ hx hy') (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine ⟨by linarith, ?_, ?_, fun x => (h.stamp_bd ht _).trans (by linarith), ?_, hv⟩
  · suffices LipschitzWith ⟨64*B^3,by positivity⟩ (shape F T z) from this.continuous
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm]
    exact hv x y (dist x y) (by rw [← Real.dist_eq]; exact le_max_left _ _)
      (by rw [← Real.dist_eq]; exact le_max_right _ _)
  · simp [shape,stamp,arrow,radial_zero ht]
  · intro x hx
    have hr : radial T (arrow z x) ≠ 0 := fun he => hx (by simp [shape,stamp,he])
    obtain ⟨ha,hb⟩ := arrow_box hz ((radial_ne ht hr).2.trans (by norm_num))
    have hm : Real.sqrt z.im ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith,hy.trans (le_self_pow₀ hB (by decide))⟩
    exact ⟨ha.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) (min_root hz)).trans
      (by linarith)), hb.trans (by linarith)⟩

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup004, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Frame
noncomputable section
namespace DM
open DM.Grid UpperHalfPlane Finset
open scoped UpperHalfPlane MatrixGroups Classical

def angle (g : SL) (z : ℍ) := turn (denom g z)

lemma angle_norm (g : SL) (z : ℍ) : ‖angle g z‖ = 1 := turn_norm (denom_ne_zero _ _)
lemma angle_ne (g : SL) (z : ℍ) : angle g z ≠ 0 := norm_ne_zero_iff.mp (by rw [angle_norm]; exact one_ne_zero)

lemma denom_mul (g h : SL) (z : ℍ) : denom (g*h : SL) z = denom g ((h • z : ℍ):ℂ) * denom h z := by
  have e := denom_cocycle (Matrix.SpecialLinearGroup.mapGL ℝ g) (Matrix.SpecialLinearGroup.mapGL ℝ h)
    z.im_ne_zero
  change denom (Matrix.SpecialLinearGroup.mapGL ℝ (g*h)) z = _
  rw [map_mul,e, MulAction.compHom_smul_def,coe_smul_of_det_pos (by simp)]
  rfl

lemma angle_mul (g h : SL) (z : ℍ) : angle (g*h) z = angle g (h • z) * angle h z := by
  rw [angle,denom_mul,turn_mul]
  rfl

lemma angle_trans (b : ℤ) (z : ℍ) : angle (trans b) z = 1 := by
  simp [angle,ModularGroup.denom_apply,trans_eq,turn]

abbrev View := ℍ → ℂ → ℂ

structure Frame (n : ℕ) (C : ℝ) (P : View) : Prop where
  pat : ∀ z, Pattern C (P z)
  cont : Continuous (fun z => P z 1)
  action : ∀ g, label n g = 1 → ∀ z : ℍ, ∀ w, ‖w‖ ≤ 1 →
    P (g • z) w = P z (angle g z * w)

variable {P : View} {n : ℕ} {C T : ℝ}

def pull (P : View) (g : SL) (z : ℍ) (w : ℂ) := P (g • z) (w / angle g z)

def sample (P : View) (z : ℍ) (q : Label n) := pull P (lift q) z

lemma pull_bound (g : SL) (z : ℍ) (w : ℂ) : ‖w / angle g z‖ = ‖w‖ := by
  rw [norm_div,angle_norm,div_one]

lemma pull_pattern (h : ∀ z, Pattern C (P z)) (g : SL) (z : ℍ) :
    Pattern C (pull P g z) := by
  refine ⟨(h z).one, fun w hw => (h _).bd _ (by rwa [pull_bound]),fun u v hu hv => ?_⟩
  unfold pull
  have he := (h (g • z)).lip _ _ ((pull_bound g z u).le.trans hu) ((pull_bound g z v).le.trans hv)
  rwa [← sub_div,pull_bound] at he

lemma pull_mul (P : View) (g h : SL) : pull P (g*h) = pull (pull P g) h := by
  ext z u
  rw [pull,pull,pull,mul_smul,angle_mul,div_div,mul_comm (angle h z)]

lemma Frame.sample_same (h : Frame n C P) (g j : SL) (e : label n g = label n j)
    (z : ℍ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    pull P g z w = pull P j z w := by
  have he := h.action (g*j⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  conv_lhs => rw [← inv_mul_cancel_right g j,pull_mul,pull,pull]
  rw [he _ _ (by rwa [pull_bound,pull_bound]),mul_div_cancel₀ _ (angle_ne _ _)]
  rfl

lemma Frame.matches (h : Frame n C P) (g : SL) (z : ℍ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    sample P z (label n g) w = pull P g z w :=
  h.sample_same _ _ (label_lift _) z w hw

lemma Frame.translate (h : Frame n C P) (z : ℍ) (i j : ℤ)
    (e : (i:ZMod n) = j) : P ((i:ℝ) +ᵥ z) 1 = P ((j:ℝ) +ᵥ z) 1 := by
  simpa only [pull,angle_trans,div_one,trans_z] using h.sample_same _ _
    ((trans_iff n i j).mpr e) z 1 (by simp)

def cut (R : ℝ) := (R^2)⁻¹

def pixel (T R : ℝ) (P : View) (z : ℍ) : ℂ :=
  ((cut R * tent T (cut R/z.im)):ℝ) • P z 1

lemma cut_pos {R : ℝ} (hr : 0 < R) : 0 < cut R := by unfold cut; positivity

lemma angle_arrow {R : ℝ} (hr : 0 < R) (g : SL) (z : ℍ) :
    turn (arrow z (point R (g 1 0,g 1 1))) = angle g z ∧
    ‖arrow z (point R (g 1 0,g 1 1))‖^2 = cut R / (g • z).im := by
  have h0 := z.im_pos
  have ee : arrow z (point R (g 1 0,g 1 1)) =
      denom g z * (↑((R*Real.sqrt z.im)⁻¹):ℂ) := by
    simp only [arrow,point,ModularGroup.denom_apply,Complex.ofReal_div,
      Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_mul]
    field_simp
  rw [ee,turn_mul,turn_real (by positivity : (R*Real.sqrt z.im)⁻¹ ≠ 0),mul_one]
  refine ⟨rfl,?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (R*Real.sqrt z.im)⁻¹),
    ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,mul_pow,inv_pow,mul_pow,
    Real.sq_sqrt h0.le,cut]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Frame.pixel_eq (h : Frame n C P) {R : ℝ} (hr : 0 < R) (T : ℝ) (g : SL) (z : ℍ) :
    pixel T R P (g • z) =
      cut R • shape (sample P z (label n g)) T z (point R (g 1 0,g 1 1)) := by
  obtain ⟨ha,hb⟩ := angle_arrow hr g z
  rw [shape,stamp,radial,ha,hb,h.matches g z _ (angle_norm g z).le,pull,
    div_self (angle_ne _ _),pixel,mul_smul,← Complex.real_smul]

end DM
end

-- Row
noncomputable section
namespace DM
open DM.Grid UpperHalfPlane Finset DRMeasure DeltaRankin
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane MatrixGroups Classical

variable {P : View} {n : ℕ} {C T R : ℝ}

def sweep (n : ℕ) (P : View) (z : ℍ) : ℂ :=
  ∑ i ∈ range n, P ((i:ℝ) +ᵥ z) 1

lemma Frame.period (h : Frame n C P) (z : ℍ) :
    sweep n P ((1:ℝ) +ᵥ z) = sweep n P z := by
  let f (i : ℕ) := P ((i:ℝ) +ᵥ z) 1
  have e : f 0 = f n := by
    simpa only [f,Int.cast_natCast,Nat.cast_zero,Int.cast_zero] using h.translate z 0 n (by simp)
  have a := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
  rw [e] at a
  simp only [sweep,vadd_vadd]
  simpa only [f,Nat.cast_add,Nat.cast_one] using (add_right_cancel a).symm

lemma Frame.continuous (h : Frame n C P) : Continuous (sweep n P) := by
  unfold sweep
  refine continuous_finsetSum _ fun i _ => ?_
  have c : Continuous (fun z : ℍ => (i:ℝ) +ᵥ z) := by
    rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
    simp only [Function.comp_def,coe_vadd]
    fun_prop
  exact h.cont.comp c

def seed (n : ℕ) (P : View) (T R : ℝ) (z : ℍ) :=
  (cut R * tent T (cut R / z.im)) • sweep n P z

lemma seed_trans (n : ℕ) (P : View) (T R : ℝ) (g : SL) (z : ℍ) :
    seed n P T R (g • z) = ∑ i ∈ range n, pixel T R P ((trans i * g : SL) • z) := by
  simp only [seed,pixel,sweep,mul_smul,trans_z,vadd_im,Int.cast_natCast,smul_sum]

lemma Frame.seed_period (h : Frame n C P) (T R : ℝ) (z : ℍ) :
    seed n P T R ((1:ℝ) +ᵥ z) = seed n P T R z := by
  rw [seed,seed,vadd_im,h.period]

lemma Frame.seed_cont (h : Frame n C P) (T R : ℝ) : Continuous (seed n P T R) := by
  have he : Continuous (fun z : ℍ => cut R * tent T (cut R / z.im)) := by
    unfold tent
    fun_prop (disch := exact fun z => z.im_ne_zero)
  exact he.smul h.continuous

variable [NeZero n]

lemma fibre (g : SL) (F : Label n → ℂ) :
    (∑ i ∈ range n, F (label n (trans i * g))) =
      ∑ q : Label n, if red n (g 1 0, g 1 1) = bottom q then F q else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => label n (trans i * g))
    (fun i _ => mem_filter.mpr ⟨mem_univ _,(label_trans g i n).symm⟩) ?_ ?_ (by intros; rfl)
  · intro i hi j hj he
    rw [map_mul,map_mul,mul_left_inj,trans_iff,Int.cast_natCast,Int.cast_natCast] at he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val he
  · intro q hq
    obtain ⟨i,hi,ei⟩ := translate_to g q (mem_filter.mp hq).2.symm
    exact ⟨i,hi,ei⟩

def spot (n : ℕ) [NeZero n] (P : View) (z : ℍ) (T R : ℝ) (p : Ix) :=
  ∑ q : Label n, if red n p = bottom q then
    cut R • shape (sample P z q) T z (point R p) else 0

lemma Frame.spot_eq (h : Frame n C P) (hr : 0 < R) (T : ℝ) (z : ℍ) (g : SL) :
    spot n P z T R (g 1 0,g 1 1) = seed n P T R (g • z) := by
  rw [spot,← fibre,seed_trans]
  refine sum_congr rfl fun i _ => ?_
  rw [h.pixel_eq hr,(bottom_trans _ _).1,(bottom_trans _ _).2]

abbrev matrix (r : CosetIdx) := gamma0CuspRepresentative 1 1 r

lemma act (r : CosetIdx) (z : ℍ) : matrix r • z = r.out⁻¹ • z := by
  simpa only [one_smul] using gamma0_cusp_representative_smul 1 1 r z

def marked (n : ℕ) (P : View) (z : ℍ) (T R : ℝ) (q : Label n) :=
  unitRows (shape (sample P z q) T z) R (bottom q)

end DM
end

-- Transport
noncomputable section
namespace DM
open DM.Grid UpperHalfPlane Finset DRMeasure DeltaRankin
open scoped UpperHalfPlane MatrixGroups Classical

def signed (r : CosetIdx) (b : Bool) := if b then matrix r else -matrix r
def vec₀ (v : CosetIdx × Bool) : Ix := vec (v.1,0,v.2)

lemma signed_vec (r : CosetIdx) (b : Bool) :
    vec₀ (r,b) = (signed r b 1 0, signed r b 1 1) := by
  cases b <;> simp only [signed,vec₀,vec,signN,Bool.false_eq_true,↓reduceIte,
    Nat.cast_zero,zero_add,neg_mul,one_mul] <;> rfl

lemma signed_act (r : CosetIdx) (b : Bool) (z : ℍ) :
    signed r b • z = r.out⁻¹ • z := by
  cases b
  · rw [signed,ite_eq_right (by decide),ModularGroup.SL_neg_smul,act]
  · exact act r _

lemma vec_prim (v : CosetIdx × Bool) : factor (vec₀ v) = 1 :=
  vg _ 0 _

lemma vec_inj : Function.Injective vec₀ := by
  intro v u h
  have hh := vinj (a₁ := (v.1,0,v.2)) (a₂ := (u.1,0,u.2)) h
  simp only [Prod.mk.injEq] at hh
  exact Prod.ext hh.1 hh.2.2

lemma vec_exists (p : Ix) (hp : factor p = 1) : ∃ v, vec₀ v = p := by
  have hn : p ≠ 0 := by
    intro he
    have h := (factor_eq_zero p).mpr he
    omega
  obtain ⟨⟨r,n,b⟩,rfl⟩ := vsurj p hn
  rw [factor,vg] at hp
  have : n = 0 := by omega
  subst n
  exact ⟨(r,b),rfl⟩

lemma repr_sum (F : Ix → ℂ) (hF : Summable (fun p => if factor p = 1 then F p else 0)) :
    (∑' p, if factor p = 1 then F p else 0) =
      ∑' r : CosetIdx, ∑ b, F (vec₀ (r,b)) := by
  have hs : Summable (F ∘ vec₀) := by
    simpa only [Function.comp_def,vec_prim,ite_true] using hF.comp_injective vec_inj
  refine Eq.trans ?_ (hs.tsum_prod.trans (tsum_congr fun r => tsum_fintype _))
  apply tsum_eq_tsum_of_ne_zero_bij (fun v => vec₀ v.val)
  · exact vec_inj.comp Subtype.val_injective
  · intro p hp
    have e : factor p = 1 := of_not_not fun h => hp (ite_eq_right h)
    obtain ⟨v,rfl⟩ := vec_exists p e
    exact ⟨⟨v,by simpa only [Function.mem_support,Function.comp_apply,vec_prim,ite_true] using hp⟩,rfl⟩
  · rintro ⟨v,_⟩
    exact ite_eq_left (vec_prim v)

variable {n : ℕ} [NeZero n] {P : View} {C T R : ℝ} {z : ℍ}

def item (P : View) (z : ℍ) (T R : ℝ) (q : Label n) (p : Ix) :=
  if red n p = bottom q ∧ factor p = 1 then cut R • shape (sample P z q) T z (point R p) else 0

omit [NeZero n] in
lemma Frame.item_sum (h : Frame n C P) (ht : 2 ≤ T) (hr : 0 < R)
    (hz : z ∈ ModularGroup.fdo) (q : Label n) :
    Summable (item P z T R q) := by
  have a := (pull_pattern h.pat (lift q) z).test ht hz
    (le_max_left T (max C z.im)) (le_max_left _ _ |>.trans (le_max_right _ _))
      (le_max_right _ _ |>.trans (le_max_right _ _))
  apply summable_of_hasFiniteSupport
  apply (a.finite hr).subset
  intro p hp he
  exact hp (by simp [item,sample,he])

lemma Frame.expansion (h : Frame n C P) (ht : 2 ≤ T) (hr : 0 < R)
    (hz : z ∈ ModularGroup.fdo) :
    (∑ q : Label n, marked n P z T R q) = 2 * folded (seed n P T R) z := by
  have hs : ∀ q ∈ (univ : Finset (Label n)), Summable (item P z T R q) :=
    fun q _ => h.item_sum ht hr hz q
  have e : (fun p => ∑ q : Label n, item P z T R q p) =
      fun p => if factor p = 1 then spot n P z T R p else (0:ℂ) := by
    funext p
    by_cases he : factor p = 1 <;> simp [item,spot,he]
  have a := summable_sum hs
  have b := Summable.tsum_finsetSum hs
  rw [e] at a b
  refine b.symm.trans ((repr_sum _ a).trans ?_)
  rw [folded,← tsum_mul_left]
  apply tsum_congr
  intro r
  have ht' (i : Bool) : spot n P z T R (vec₀ (r,i)) = seed n P T R (r.out⁻¹ • z) := by
    rw [signed_vec,h.spot_eq hr,signed_act]
  rw [Fintype.sum_bool,ht',ht',two_mul]

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup005, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Region
noncomputable section
/-!
SPDX-License-Identifier: Apache-2.0
The cusp volume bound uses the integral for the half-strip from the Goldbach-Proofs
contributors' QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel.
-/

namespace DM
open DM.Grid Finset DRMeasure DeltaRankin MeasureTheory
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical ENNReal NNReal
lemma cusp_vol {a : ℝ} (ha : 0 < a) :
    (volume : Measure UpperHalfPlane) ({z : ℍ | a < z.im} ∩ ModularGroup.fdo) ≤ ENNReal.ofReal (1/a) := by
  let X := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let Y := Set.Ioi a
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (X ×ˢ Y)
  have hContain : (UpperHalfPlane.coe '' ({z : ℍ | a < z.im} ∩ ModularGroup.fdo)) ⊆ T := by
    rintro ζ ⟨z, hz, rfl⟩
    change ((z : ℂ).re, (z : ℂ).im) ∈ X ×ˢ Y
    exact ⟨by simpa [X, neg_div] using abs_le.mp hz.2.2.le, hz.1⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine (lintegral_mono_set hContain).trans ?_
  have hTrans :
      (∫⁻ z : ℂ in T, ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)) =
      ∫⁻ p : ℝ × ℝ in X ×ˢ Y, upperHalfPlaneDensity p.2 := by
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      (Complex.measurableEquivRealProd.measurableEmbedding) (fun p => upperHalfPlaneDensity p.2) _
  rw [hTrans, Measure.volume_eq_prod]
  have hMeas : Measurable (fun p : ℝ × ℝ => upperHalfPlaneDensity p.2) := by
    unfold upperHalfPlaneDensity
    fun_prop
  rw [setLIntegral_prod _ hMeas.aemeasurable]
  change (∫⁻ _ : ℝ in X, ∫⁻ y : ℝ in Set.Ioi a, upperHalfPlaneDensity y) ≤ ENNReal.ofReal (1/a)
  rw [upper_half_plane_density_integral ha, setLIntegral_const]
  unfold X
  rw [Real.volume_Icc]
  norm_num

def rect (A B : ℝ) : Finset Ix :=
  Icc (1:ℤ) ⌊A⌋ ×ˢ Icc (-⌊B⌋:ℤ) ⌊B⌋

lemma rect_card {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ≤ 2*B) :
    ((rect A B).card : ℝ) ≤ 4*A*B := by
  have ha := Int.floor_nonneg.mpr hA
  have hb := Int.floor_nonneg.mpr hB
  suffices e : ((rect A B).card : ℝ) = (⌊A⌋:ℝ)*(2*⌊B⌋+1) by
    rw [e]
    by_cases t : ⌊A⌋ = 0
    · rw [t, Int.cast_zero, zero_mul]; positivity
    have hi : (1:ℝ) ≤ ⌊A⌋ := by exact_mod_cast (show 1 ≤ ⌊A⌋ by omega)
    have h₁ := Int.floor_le A
    have h₂ := Int.floor_le B
    have h₃ : 2*(⌊B⌋:ℝ)+1 ≤ 4*B := by linarith
    rw [show 4*A*B = A*(4*B) by ring]
    exact mul_le_mul h₁ h₃ (by have h0 : (0:ℝ) ≤ ⌊B⌋ := (by exact_mod_cast hb); linarith) hA
  have e : ((rect A B).card : ℤ) = ⌊A⌋ * (2*⌊B⌋+1) := by
    simp only [rect,card_product,Int.card_Icc,Nat.cast_mul]
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    ring
  exact_mod_cast e


def region (R : ℝ) (z : ℍ) :=
  insert (0,1) (rect ((2 / Real.sqrt z.im)*R) ((4*Real.sqrt z.im)*R))

variable {P : View} {n : ℕ} {z : ℍ} {T C R : ℝ}

lemma region_size (hr : 1 ≤ R) (hz : z ∈ ModularGroup.fdo) :
    ((region R z).card:ℝ) ≤ 33*R^2 := by
  have hy := min_height hz
  have he := Real.sq_sqrt z.im_pos.le
  have h0 := Real.sqrt_pos.mpr z.im_pos
  have h : 2 / Real.sqrt z.im ≤ 2 * (4 * Real.sqrt z.im) := by
    rw [div_le_iff₀ h0]
    nlinarith
  unfold region
  refine (show ((insert (0,1) (rect ((2/Real.sqrt z.im)*R) ((4*Real.sqrt z.im)*R))).card:ℝ)
    ≤ ((rect ((2/Real.sqrt z.im)*R) ((4*Real.sqrt z.im)*R)).card:ℝ) + 1 by
      exact_mod_cast card_insert_le _ _).trans ?_
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ R by linarith)
  rw [mul_assoc] at hm
  refine (add_le_add_left (rect_card (by positivity) (by positivity) hm) _).trans ?_
  rw [show 4 * (2 / Real.sqrt z.im * R) * (4 * Real.sqrt z.im * R) = 32 * R^2 by field_simp; norm_num]
  nlinarith

lemma row_subset (hr : 0 < R) (hz : z ∈ ModularGroup.fdo) (ht : 2 ≤ T)
    (r : CosetIdx) (hn : seed n P T R (r.out⁻¹ • z) ≠ 0) : row r ∈ region R z := by
  have h : radial T (arrow z (point R (row r))) ≠ 0 := by
    intro he
    have hab := (angle_arrow hr (matrix r) z).2
    change ‖arrow z (point R (row r))‖^2 = cut R / (matrix r • z).im at hab
    rw [act] at hab
    rw [radial,hab] at he
    exact hn (by rw [seed,he,mul_zero,zero_smul])
  obtain ⟨h1,h2⟩ := arrow_box hz ((radial_ne ht h).2.trans (by norm_num))
  simp only [point,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h1 h2
  rcases rpos r with e | e
  · refine mem_insert_of_mem ?_
    rw [rect,mem_product,mem_Icc,mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.le_floor,Int.cast_neg]
    exact ⟨⟨e,(le_abs_self _).trans h1⟩,(neg_le_abs _).trans h2,(le_abs_self _).trans h2⟩
  · exact mem_insert.mpr (.inl (Prod.ext e.1 e.2))

end DM
end

-- Unfold
noncomputable section
namespace DM
open DM.Grid Finset DRMeasure DeltaRankin MeasureTheory Filter
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical ENNReal

lemma fdo_vol : volume ModularGroup.fdo ≤ 2 :=
  (measure_mono ModularGroup.fdo_subset_fd).trans volume_modular_fundamental_domain_le_two

lemma fdo_fin : volume ModularGroup.fdo < ⊤ := fdo_vol.trans_lt (by norm_num)

lemma row_inj : Function.Injective row :=
  fun _ _ e => (gamma0_cusp_row_bijective 1 1).1 (Subtype.ext e)

variable {P : View} {z : ℍ} {n : ℕ} {C R T : ℝ} (h : Frame n C P)
include h

lemma Frame.positive : 0 < C := zero_lt_one.trans_le (h.pat UpperHalfPlane.I).one

lemma Frame.sweep_le (z : ℍ) : ‖sweep n P z‖ ≤ n * C := by
  unfold sweep
  exact (norm_sum_le ..).trans ((sum_le_sum (fun i _ => (h.pat _).bd 1 (norm_one.le))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul]))

lemma Frame.seed_le (ht : 2 ≤ T) (hr : 0 < R) (z : ℍ) :
    ‖seed n P T R z‖ ≤ cut R * (n*C) := by
  have a := cut_pos hr
  rw [seed,norm_smul,Real.norm_of_nonneg (mul_nonneg a.le (tent_pos _ _))]
  exact mul_le_mul (mul_le_of_le_one_right a.le (tent_bd (by linarith) _))
    (h.sweep_le z) (norm_nonneg _) a.le

lemma Frame.sum_le (ht : 2 ≤ T) (hr : 1 ≤ R) (hz : z ∈ ModularGroup.fdo) :
    Summable (fun r : CosetIdx => ‖seed n P T R (r.out⁻¹ • z)‖) ∧
    (∑' r : CosetIdx, ‖seed n P T R (r.out⁻¹ • z)‖) ≤ 33 * (n*C) := by
  have hf := (region R z).finite_toSet.preimage row_inj.injOn
  let A := hf.toFinset
  have ha (r : CosetIdx) : r ∈ A ↔ row r ∈ region R z := hf.mem_toFinset
  have hR := zero_lt_one.trans_le hr
  have a (r : CosetIdx) (hn : r ∉ A) : ‖seed n P T R (r.out⁻¹ • z)‖ = 0 :=
    norm_eq_zero.mpr (not_not.mp fun h => hn ((ha _).mpr (row_subset hR hz ht r h)))
  refine ⟨summable_of_ne_finset_zero a,?_⟩
  rw [tsum_eq_sum a]
  have hc : A.card ≤ (region R z).card :=
    card_le_card_of_injOn row (fun r hr => (ha r).mp hr) row_inj.injOn
  have hp := h.positive
  have he := (Nat.cast_le (α := ℝ)).mpr hc
  refine (Finset.sum_le_sum fun r _ => h.seed_le ht hR _).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (he.trans (region_size hr hz))
    (mul_nonneg (cut_pos hR).le (by positivity : 0 ≤ (n:ℝ) * C))).trans_eq ?_
  unfold cut
  field_simp

lemma Frame.fold_le (ht : 2 ≤ T) (hr : 1 ≤ R) (hz : z ∈ ModularGroup.fdo) :
    ‖folded (seed n P T R) z‖ ≤ 33 * (n*C) :=
  (norm_tsum_le_tsum_norm (h.sum_le ht hr hz).1).trans (h.sum_le ht hr hz).2

lemma Frame.fold_int (ht : 2 ≤ T) (hr : 1 ≤ R) :
    IntegrableOn (folded (seed n P T R)) ModularGroup.fdo := by
  have hm : Measurable (folded (seed n P T R)) :=
    Measurable.tsum fun r => (h.seed_cont T R).measurable.comp (measurable_const_smul r.out⁻¹)
  refine (integrableOn_const (C := 33 * (n*C)) fdo_fin.ne).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz using h.fold_le ht hr hz

lemma Frame.unfold (ht : 2 ≤ T) (hr : 1 ≤ R) :
    IntegrableOn (seed n P T R) unitHorocycleStrip ∧
      (∫ z in ModularGroup.fdo, folded (seed n P T R) z) =
        ∫ z in unitHorocycleStrip, seed n P T R z := by
  refine unfold_cosets (h.seed_cont _ _).stronglyMeasurable (h.seed_period T R) ?_
  refine lt_of_le_of_lt (b := ∫⁻ _ in ModularGroup.fdo, ENNReal.ofReal (33 * (n*C)))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (h.sum_le ht hr hz).1]
    exact ENNReal.ofReal_le_ofReal (h.sum_le ht hr hz).2
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fdo_fin

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup006, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Link
noncomputable section
namespace DM
open DM.Grid UpperHalfPlane Finset DeltaRankin DRMeasure MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical

def Link (n : ℕ) (P Q : View) : Prop :=
  ∃ e : Label n ≃ Label n, ∀ q : Label n, ∀ z : ℍ, ∀ w : ℂ, ‖w‖ ≤ 1 →
    sample P z q w = sample Q z (e q) w

variable {n : ℕ} {P Q : View} {T B C H R S : ℝ} {z : ℍ}

lemma Link.refl (n : ℕ) (P : View) : Link n P P :=
  ⟨Equiv.refl _,fun _ _ _ _ => rfl⟩

lemma Frame.link (h : Frame n C Q) (g : SL) : Link n (pull Q g) Q := by
  refine ⟨Equiv.mulLeft (label n g),fun q z w hw => ?_⟩
  change pull (pull Q g) (lift q) z w = pull Q (lift (label n g * q)) z w
  rw [← pull_mul]
  exact h.sample_same _ _ (by rw [map_mul,label_lift,label_lift]) _ _ hw

lemma Link.test (e : Link n P Q) (z : ℍ) (T : ℝ) :
    ∃ σ : Label n ≃ Label n, ∀ q : Label n,
      shape (sample P z q) T z = shape (sample Q z (σ q)) T z := by
  obtain ⟨σ,f⟩ := e
  exact ⟨σ,fun q => funext fun x => by rw [shape,shape,stamp,stamp,f q z _ (turn_bd _)]⟩

lemma lower_length [NeZero n] (hH : 1 ≤ H) (hr : n * H^2 ≤ R) : 1 ≤ R := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hH)).trans hr

lemma Link.fold [NeZero n] (e : Link n P Q) (h : Frame n C P) (g : Frame n C Q)
    (ht : 2 ≤ T) (hz : z ∈ ModularGroup.fdo)
    (hT : T ≤ B) (hC : C ≤ B) (hy : z.im ≤ B)
    (hH : 1 ≤ H) (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S) :
    ‖folded (seed n P T R) z - folded (seed n Q T S) z‖ ≤
      (n:ℝ)^4 * (324 * (64*B^3)^3 / H) := by
  have hR := zero_lt_one.trans_le (lower_length hH hr)
  have hS := zero_lt_one.trans_le (lower_length hH hs)
  have hB := (h.pat z).one.trans hC
  obtain ⟨σ,a⟩ := e.test z T
  refine le_trans (b := ‖(2:ℂ) * (folded (seed n P T R) z - folded (seed n Q T S) z)‖) ?_ ?_
  · rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  rw [mul_sub,← h.expansion ht hR hz,← g.expansion ht hS hz,
    ← Equiv.sum_comp σ (marked n Q z T S),← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _q : Label n, 324 * (64*B^3)^3 / H := by
      refine sum_le_sum fun q _ => ?_
      exact DM.Grid.compare ((pull_pattern h.pat (lift q) z).test ht hz hT hC hy)
        ((pull_pattern g.pat (lift (σ q)) z).test ht hz hT hC hy) (bottom_prim q)
        (bottom_prim (σ q)) hH hr hs (congrArg (fun f => ∫ x, f x) (a q))
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast label_card n) (by positivity)

end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup007, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Integral
noncomputable section
namespace DM
open DM.Grid Finset DRMeasure DeltaRankin MeasureTheory Filter
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical ENNReal

lemma fdo_real : volume.real ModularGroup.fdo ≤ 2 := by
  rw [measureReal_def]
  simpa using ENNReal.toReal_mono (by norm_num) fdo_vol

lemma split_int {f : ℍ → ℂ} {A B D : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hd : 0 ≤ D)
    (h : ∀ z ∈ ModularGroup.fdo, ‖f z‖ ≤ D)
    (g : ∀ z ∈ ModularGroup.fdo, z.im ≤ B → ‖f z‖ ≤ A) :
    ‖∫ z in ModularGroup.fdo, f z‖ ≤ A*2 + D/B := by
  let s : Set ℍ := {z | B < z.im}
  have hs : MeasurableSet s := measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable
  have hi : Integrable (fun _ => A) (volume.restrict ModularGroup.fdo) :=
    integrableOn_const fdo_fin.ne
  have ht : Integrable (fun _ => D) (volume.restrict ModularGroup.fdo) :=
    integrableOn_const fdo_fin.ne
  refine le_trans (norm_integral_le_of_norm_le (hi.add (ht.indicator hs)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    rw [Pi.add_apply]
    by_cases hmem : z ∈ s
    · rw [Set.indicator_of_mem hmem]
      exact (h z hz).trans (le_add_of_nonneg_left ha)
    rw [Set.indicator_of_notMem hmem,add_zero]
    exact g z hz (not_lt.mp hmem)
  simp only [Pi.add_apply]
  rw [integral_add hi (ht.indicator hs),setIntegral_const,integral_indicator_const D hs,
    measureReal_restrict_apply hs,smul_eq_mul,smul_eq_mul,mul_comm _ A,mul_comm _ D,div_eq_mul_one_div D]
  refine add_le_add (mul_le_mul_of_nonneg_left fdo_real ha) (mul_le_mul_of_nonneg_left ?_ hd)
  rw [measureReal_def,← ENNReal.toReal_ofReal (show 0 ≤ 1/B by positivity)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (cusp_vol hb)

def strip (n : ℕ) (P : View) (T R : ℝ) := ∫ z in unitHorocycleStrip, seed n P T R z

variable {n : ℕ} [NeZero n] {P Q : View} {T B C H R S : ℝ}

theorem Link.strip_le (e : Link n P Q) (h : Frame n C P) (g : Frame n C Q)
    (ht : 2 ≤ T) (hT : T ≤ B) (hC : C ≤ B) (hH : 1 ≤ H)
    (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S) :
    ‖strip n P T R - strip n Q T S‖ ≤
      (n:ℝ)^4 * (324 * (64*B^3)^3 / H) * 2 + 66 * (n*C) / B := by
  have hR := lower_length hH hr
  have hS := lower_length hH hs
  have hc := h.positive
  have hb := hc.trans_le hC
  rw [strip,strip,← (h.unfold ht hR).2,← (g.unfold ht hS).2,
    ← integral_sub (h.fold_int ht hR) (g.fold_int ht hS)]
  refine split_int (by positivity) hb (by positivity) (fun z hz => ?_)
    (fun z hz hy => e.fold h g ht hz hT hC hy hH hr hs)
  exact (norm_sub_le ..).trans ((add_le_add (h.fold_le ht hR hz)
    (g.fold_le ht hS hz)).trans_eq (by ring))

end DM
end

-- Kernel
noncomputable section
namespace DM
open MeasureTheory Filter

def kernel (T a y : ℝ) := (y ^ 2)⁻¹ * (a * tent T (a/y))
def density (T : ℝ) := ∫ y in Set.Ioi (0:ℝ), kernel T 1 y

variable {T a y : ℝ}

lemma kernel_nonneg (T y : ℝ) (ha : 0 < a) : 0 ≤ kernel T a y :=
  mul_nonneg (by positivity) (mul_nonneg ha.le (tent_pos _ _))

lemma kernel_window (ht : 2 ≤ T) (_ha : 0 < a) (hy : 0 < y) (hne : kernel T a y ≠ 0) :
    y ∈ Set.Icc (a/2) (2*a) ∧ |a/y - 1| ≤ 1/T := by
  have he : tent T (a/y) ≠ 0 := fun h => hne (by simp [kernel,h])
  obtain ⟨hl,hu⟩ := tent_ne ht he
  rw [lt_div_iff₀ hy] at hl
  rw [div_lt_iff₀ hy] at hu
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [le_div_iff₀' (by linarith : 0 < T)]
  exact le_of_not_gt fun h => he (max_eq_left (by linarith))

lemma kernel_int (ht : 2 ≤ T) (ha : 0 < a) : IntegrableOn (kernel T a) (Set.Ioi 0) := by
  have hc : ContinuousOn (kernel T a) (Set.Icc (a/2) (2*a)) := by
    unfold kernel tent
    have h0 : ∀ x ∈ Set.Icc (a/2) (2*a), x ≠ 0 := fun x hx => ne_of_gt
      ((half_pos ha).trans_le hx.1)
    have h1 : ContinuousOn (fun y : ℝ => (y^2)⁻¹) (Set.Icc (a/2) (2*a)) :=
      (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (h0 _ hx))
    have h2 : ContinuousOn (fun y : ℝ => a/y) (Set.Icc (a/2) (2*a)) :=
      continuousOn_const.div continuousOn_id h0
    have he : ContinuousOn (fun y : ℝ => 1-T*|a/y-1|) (Set.Icc (a/2) (2*a)) :=
      continuousOn_const.sub (continuousOn_const.mul (h2.sub continuousOn_const).abs)
    exact h1.mul (continuousOn_const.mul ((continuousOn_const (c := (0:ℝ))).sup he))
  have hi : IntegrableOn (kernel T a) (Set.Icc (a/2) (2*a)) := hc.integrableOn_compact isCompact_Icc
  refine (hi.integrable_indicator measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro y hy
  by_cases hn : kernel T a y = 0
  · simp [Set.indicator,hn]
  exact Set.indicator_of_mem (kernel_window ht ha hy hn).1 _

lemma kernel_value (T : ℝ) (ha : 0 < a) : (∫ y in Set.Ioi (0:ℝ), kernel T a y) = density T := by
  have v := integral_comp_mul_left_Ioi' (kernel T a) 0 ha
  rw [mul_zero,← integral_smul] at v
  rw [← v]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  simp only [smul_eq_mul,kernel,one_mul,show a/(a*x) = 1/x by field_simp]
  field_simp

lemma kernel_lower (ht : 2 ≤ T) (h1 : 1 ≤ y) (h2 : y ≤ 1+1/(2*T)) :
    1/8 ≤ kernel T 1 y := by
  have h0 : 0 < T := by linarith
  have hy : 0 < y := by linarith
  have hu : y ≤ 2 := by
    have : 1/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hv : T * |1/y-1| ≤ 1/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hy).mpr h1)),neg_sub]
    have hw : 1-1/y ≤ y-1 := by
      rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hy]
      nlinarith [sq_nonneg (y-1)]
    refine (mul_le_mul_of_nonneg_left hw h0.le).trans ?_
    rw [← le_div_iff₀' h0,div_div]
    linarith
  rw [kernel,one_mul,show (1:ℝ)/8 = 1/4 * (1/2) by norm_num]
  refine mul_le_mul ?_ (le_trans ?_ (le_max_right _ _)) (by norm_num) (by positivity)
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

lemma density_lower (ht : 2 ≤ T) : 1 / (16*T) ≤ density T := by
  have hT : 0 < T := by linarith
  let s := Set.Icc (1:ℝ) (1+1/(2*T))
  have hm : MeasurableSet s := measurableSet_Icc
  have hs : s ⊆ Set.Ioi (0:ℝ) := fun _ t => zero_lt_one.trans_le t.1
  have hi : IntegrableOn (fun _ => (1/8:ℝ)) s :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h : ∀ᵐ y ∂volume.restrict (Set.Ioi 0), s.indicator (fun _ => (1/8:ℝ)) y ≤ kernel T 1 y := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]; exact kernel_lower ht hy.1 hy.2
    rw [Set.indicator_of_notMem hy]
    exact kernel_nonneg _ _ one_pos
  refine le_trans ?_ (integral_mono_ae (hi.integrable_indicator hm).integrableOn
    (kernel_int ht one_pos) h)
  rw [integral_indicator_const _ hm,measureReal_restrict_apply hm,Set.inter_eq_self_of_subset_left hs,
    Real.volume_real_Icc,add_sub_cancel_left,max_eq_left (by positivity),smul_eq_mul]
  exact le_of_eq (by ring)

end DM
end

-- Axis
noncomputable section
namespace DM
open DM.Grid Finset DRMeasure DeltaRankin MeasureTheory Filter
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical

def axis (n : ℕ) (P : View) (y : ℝ) :=
  ∫ x in (0:ℝ)..1, sweep n P (upperHalfPlaneAt (x,y))

def Smooth (n : ℕ) (D : ℝ) (P : View) : Prop :=
  0 ≤ D ∧ ∀ a y : ℝ, 0 < a → 0 < y → y ∈ Set.Icc (a/2) (2*a) →
    ‖axis n P y - axis n P a‖ ≤ D * |a/y-1|

lemma integral_at (P : View) (n : ℕ) (T R : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x in Set.Ico (0:ℝ) 1,
      ((y^2)⁻¹:ℝ) • seed n P T R (upperHalfPlaneAt (x,y))) =
        kernel T (cut R) y • axis n P y := by
  rw [axis,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
    ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ico fun x _ => by
    rw [seed,upperHalfPlaneAt_im (p := (x,y)) hy,smul_smul,kernel]

lemma axis_int {n : ℕ} {T R : ℝ} {P : View}
    (hi : IntegrableOn (seed n P T R) unitHorocycleStrip) :
    IntegrableOn (fun y => kernel T (cut R) y • axis n P y) (Set.Ioi (0:ℝ)) ∧
    strip n P T R = ∫ y in Set.Ioi (0:ℝ), kernel T (cut R) y • axis n P y := by
  have h := (integrableOn_iff_euclid measurableSet_strip _).mp hi
  rw [image_strip,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h
  refine ⟨IntegrableOn.congr_fun h.integral_prod_right (fun y hy => integral_at P n T R hy) measurableSet_Ioi, ?_⟩
  rw [strip,integral_strip_eq hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,← integral_smul]
  exact integral_at P n T R hy

variable {n : ℕ} {P Q : View} {T B C D H R S : ℝ}

lemma approx_axis (h : Frame n C P) (g : Smooth n D P) (ht : 2 ≤ T) (hr : 1 ≤ R) :
    ‖strip n P T R - density T • axis n P (cut R)‖ ≤ density T * (D/T) := by
  have hr' := cut_pos (zero_lt_one.trans_le hr)
  obtain ⟨hi,e⟩ := axis_int (h.unfold ht hr).1
  have hs := kernel_int ht hr'
  rw [e,← kernel_value T hr', ← integral_smul_const,
    ← integral_sub hi (hs.smul_const (axis n P (cut R))),← integral_mul_const]
  refine norm_integral_le_of_norm_le (hs.mul_const (D/T)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases he : kernel T (cut R) y = 0
  · rw [he,zero_smul,zero_smul,sub_zero,norm_zero,zero_mul]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (kernel_nonneg T y hr')]
  obtain ⟨h1,h2⟩ := kernel_window ht hr' hy he
  refine mul_le_mul_of_nonneg_left ((g.2 _ _ hr' hy h1).trans ?_) (kernel_nonneg _ _ hr')
  rw [div_eq_mul_one_div D]
  exact mul_le_mul_of_nonneg_left h2 g.1

lemma dpos (ht : 2 ≤ T) : 0 < density T :=
  lt_of_lt_of_le (by positivity) (density_lower ht)

lemma Link.axis_le [NeZero n] (e : Link n P Q) (h : Frame n C P) (k : Frame n C Q)
    (hP : Smooth n D P) (hQ : Smooth n D Q)
    (ht : 2 ≤ T) (hT : T ≤ B) (hC : C ≤ B) (hH : 1 ≤ H)
    (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S) :
    ‖axis n P (cut R) - axis n Q (cut S)‖ ≤ 2*(D/T) + 16*T*
      ((n:ℝ)^4 * (324 * (64*B^3)^3 / H) * 2 + 66 * (n*C) / B) := by
  let E := (n:ℝ)^4 * (324 * (64*B^3)^3 / H) * 2 + 66 * (n*C) / B
  have h0 := dpos ht
  have hT' : 0 < T := by linarith
  have hB := hT'.trans_le hT
  have hc := h.positive
  have hE : 0 ≤ E := by unfold E; positivity
  have hm : E ≤ density T * (16*T*E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (density_lower ht) (by positivity : 0 ≤ 16*T*E))
    field_simp
    exact le_rfl
  apply le_of_mul_le_mul_left _ h0
  conv_lhs => rw [← Real.norm_of_nonneg h0.le, ← norm_smul, smul_sub]
  have a := approx_axis h hP ht (lower_length hH hr)
  have b := approx_axis k hQ ht (lower_length hH hs)
  rw [norm_sub_rev] at a
  refine (norm_sub_le_norm_sub_add_norm_sub _ (strip n P T R) _).trans
    ((add_le_add a ((norm_sub_le_norm_sub_add_norm_sub _ (strip n Q T S) _).trans
      (add_le_add ((e.strip_le h k ht hT hC hH hr hs).trans hm) b))).trans_eq ?_)
  unfold E
  ring

end DM
end

-- Mean
noncomputable section
namespace DM
open MeasureTheory Filter Topology
open scoped UpperHalfPlane Classical

def expense : ℝ := 2+16*(324*64^3*2+66)
def radius (A : ℝ) := (((A^7)^5)^6)⁻¹
def avg (n : ℕ) (P : View) := limUnder (𝓝[>] (0:ℝ)) (axis n P)

lemma expense_pos : 0 < expense := by unfold expense; positivity

lemma radius_pos {A : ℝ} (ha : 0 < A) : 0 < radius A := by unfold radius; positivity

lemma choose_cut {n : ℕ} {A x : ℝ} (h : 2 ≤ A) (hn : (n:ℝ) ≤ A) (hx : 0 < x)
    (hu : x ≤ radius A) : ∃ R : ℝ, n * (A^52)^2 ≤ R ∧ x = cut R := by
  have ha : 0 < A := by linarith
  refine ⟨Real.sqrt x⁻¹,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    have he : ((A^7)^5)^6 ≤ x⁻¹ := by
      have hh := inv_anti₀ hx hu
      rw [radius,inv_inv] at hh
      exact hh
    refine le_trans ?_ he
    rw [show ((A^7)^5)^6 = (A*(A^52)^2)^2 by ring]
    gcongr
  · rw [cut,Real.sq_sqrt (by positivity),inv_inv]

variable {n : ℕ} [NeZero n] {P Q : View} {C D A x y : ℝ}

theorem Link.bound (e : Link n P Q) (h : Frame n C P) (k : Frame n C Q)
    (hP : Smooth n D P) (hQ : Smooth n D Q) (ha : 2 ≤ A)
    (hc : C ≤ A) (hd : D ≤ A) (hn : (n:ℝ) ≤ A)
    (hx : 0 < x) (hu : x ≤ radius A) (hy : 0 < y) (hv : y ≤ radius A) :
    ‖axis n P x - axis n Q y‖ ≤ expense/A := by
  obtain ⟨R,hr,rfl⟩ := choose_cut ha hn hx hu
  obtain ⟨S,hs,rfl⟩ := choose_cut ha hn hy hv
  have hA : 1 ≤ A := by linarith
  have hp := h.positive
  have hT : 2 ≤ A^2 := ha.trans (le_self_pow₀ hA (by decide))
  have hb : A^2 ≤ A^5 := pow_le_pow_right₀ hA (by decide)
  refine (e.axis_le h k hP hQ hT hb (hc.trans (le_self_pow₀ hA (by decide)))
    (one_le_pow₀ hA) hr hs).trans ?_
  calc
    _ ≤ 2*(A/A^2) + 16*A^2*(A^4*(324*(64*(A^5)^3)^3/A^52)*2+66*(A*A)/A^5) := by gcongr
    _ = expense / A := by
      have h0 : A ≠ 0 := by linarith
      unfold expense
      field_simp

lemma parameter (n : ℕ) (C D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ C ≤ A ∧ D ≤ A ∧ (n:ℝ) ≤ A ∧ expense/A < ε := by
  obtain ⟨A,ha,hc,hd,hn,he'⟩ := ((eventually_ge_atTop (2:ℝ)).and ((eventually_ge_atTop C).and
    ((eventually_ge_atTop D).and ((eventually_ge_atTop (n:ℝ)).and
      (eventually_gt_atTop (expense/ε)))))).exists
  exact ⟨A,ha,hc,hd,hn,(div_lt_iff₀' (by linarith : 0 < A)).mpr ((div_lt_iff₀ he).mp he')⟩

theorem Frame.limit (h : Frame n C P) (g : Smooth n D P) :
    Tendsto (axis n P) (𝓝[>] (0:ℝ)) (𝓝 (avg n P)) := by
  have h1 : Cauchy (map (axis n P) (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨A,ha,hc,hd,hn,he'⟩ := parameter n C D he
    refine ⟨axis n P '' Set.Ioc 0 (radius A), image_mem_map
      (Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm]
    exact ((Link.refl n P).bound h h g g ha hc hd hn hx.1 hx.2 hy.1 hy.2).trans_lt he'
  obtain ⟨a,ha⟩ := CompleteSpace.complete h1
  have he : Tendsto (axis n P) (𝓝[>] (0:ℝ)) (𝓝 a) := ha
  rwa [avg,he.limUnder_eq]

lemma Frame.rate (h : Frame n C P) (g : Smooth n D P) (ha : 2 ≤ A)
    (hc : C ≤ A) (hd : D ≤ A) (hn : (n:ℝ) ≤ A)
    (hx : 0 < x) (hu : x ≤ radius A) :
    ‖axis n P x - avg n P‖ ≤ expense/A := by
  refine le_of_tendsto (tendsto_const_nhds.sub (h.limit g)).norm ?_
  filter_upwards [Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))] with y hy
    using (Link.refl n P).bound h h g g ha hc hd hn hx hu hy.1 hy.2

lemma Link.avg_eq (e : Link n P Q) (h : Frame n C P) (k : Frame n C Q)
    (hP : Smooth n D P) (hQ : Smooth n D Q) :
    avg n P = avg n Q := by
  have h1 : Tendsto (fun t => axis n P t - axis n Q t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨A,ha,hc,hd,hn,he'⟩ := parameter n C D he
    filter_upwards [Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))] with x hx
    rw [dist_zero_right]
    exact (e.bound h k hP hQ ha hc hd hn hx.1 hx.2 hx.1 hx.2).trans_lt he'
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h.limit hP).sub (k.limit hQ)) h1)

end DM
end

-- Chart
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

def slope (v : ℂ) := (1+v)/(1-v)

def beam (z : ℍ) (v : ℂ) : ℂ := z.re + (z.im:ℂ)*Complex.I*slope v

variable {r : ℝ} {u v : ℂ}

lemma one_sub_ne (h : ‖v‖ < 1) : 1-v ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

lemma slope_den (h : ‖v‖ ≤ 1-r) : r ≤ ‖(1:ℂ)-v‖ := by
  have hi := norm_sub_norm_le (1:ℂ) v
  rw [norm_one] at hi
  linarith

lemma slope_num (h : ‖v‖ ≤ 1) : ‖(1:ℂ)+v‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [norm_one]; linarith)

lemma slope_bound (hr : 0 < r) (h : ‖v‖ ≤ 1-r) : ‖slope v‖ ≤ 2/r := by
  rw [slope,norm_div]
  exact div_le_div₀ (by norm_num) (slope_num (by linarith)) hr (slope_den h)

lemma slope_re (v : ℂ) : (slope v).re = (1-‖v‖^2)/‖1-v‖^2 := by
  simp only [slope,Complex.div_re,Complex.normSq_eq_norm_sq,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  rw [← Complex.normSq_eq_norm_sq v,Complex.normSq_apply]
  ring

lemma slope_low (hr : 0 < r) (h : ‖v‖ ≤ 1-r) : r/4 ≤ (slope v).re := by
  have hv : ‖v‖ < 1 := by linarith
  have hn : ‖1-v‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [slope_re]
  exact div_le_div₀ (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg v])
    (pow_pos (hr.trans_le (slope_den h)) 2) (by nlinarith [norm_nonneg (1-v)])

lemma beam_alt (z : ℍ) (h : ‖v‖ < 1) :
    beam z v = ((z:ℂ)-v*conj (z:ℂ))/(1-v) := by
  have e : (z:ℂ) = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
  unfold beam slope
  conv_rhs => rw [e]
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  have he := one_sub_ne h
  field_simp
  ring

lemma beam_im (z : ℍ) (v : ℂ) : (beam z v).im = z.im * (slope v).re := by
  simp [beam]

lemma beam_pos (z : ℍ) (h : ‖v‖ < 1) : 0 < (beam z v).im := by
  rw [beam_im]
  exact mul_pos z.im_pos (lt_of_lt_of_le (by linarith) (slope_low
    (show 0 < 1-‖v‖ by linarith) (by linarith : ‖v‖ ≤ 1-(1-‖v‖))))

lemma beam_zero (z : ℍ) : beam z 0 = z := by simp [beam_alt z (v := 0) (by simp)]

end DM
end

-- Action
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

def beamAt (z : ℍ) {v : ℂ} (h : ‖v‖ < 1) : ℍ := ⟨beam z v,beam_pos z h⟩

def top (g : SL) (z : ℍ) := (g 0 0:ℂ)*z + (g 0 1:ℂ)

lemma image_eq (g : SL) (z : ℍ) : ((g • z : ℍ):ℂ) = top g z / denom g z := by
  rw [coe_specialLinearGroup_apply,ModularGroup.denom_apply,top]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Complex.ofReal_intCast]

variable {v : ℂ}

lemma beamAt_lin (c d : ℤ) (z : ℍ) (h : ‖v‖ < 1) :
    (c:ℂ)*beamAt z h + d = (((c:ℂ)*z + d) - v*conj ((c:ℂ)*z + d))/(1-v) := by
  rw [beamAt,coe_mk,beam_alt z h,map_add,map_mul,map_intCast,map_intCast]
  have he := one_sub_ne h
  field_simp
  ring

lemma angle_mem (g : SL) (z : ℍ) (h : ‖v‖ < 1) : ‖angle g z * v‖ < 1 := by
  rwa [norm_mul,angle_norm,one_mul]

lemma beamAt_den (g : SL) (z : ℍ) (h : ‖v‖ < 1) :
    denom g (beamAt z (angle_mem g z h)) = denom g z * (1-v) / (1-angle g z * v) := by
  rw [ModularGroup.denom_apply,beamAt_lin,← ModularGroup.denom_apply]
  congr 1
  conv_lhs => rw [mul_right_comm _ v,angle,turn,div_mul_cancel₀ _ (by
    simp only [ne_eq,map_eq_zero]; exact denom_ne_zero g z)]
  ring

lemma beamAt_action (g : SL) (z : ℍ) (h : ‖v‖ < 1) :
    beam (g • z) v = ((g • beamAt z (angle_mem g z h) : ℍ):ℂ) := by
  have he := denom_ne_zero g z
  have he' : conj (denom g z) ≠ 0 := by simpa only [ne_eq,map_eq_zero] using he
  have e1 := one_sub_ne h
  have e2 := one_sub_ne (angle_mem g z h)
  rw [beam_alt _ h,image_eq,image_eq,beamAt_den _ _ h,map_div₀]
  have ht : top g (beamAt z (angle_mem g z h)) =
      (top g z - angle g z * v * conj (top g z))/(1-angle g z*v) :=
    beamAt_lin _ _ _ _
  rw [ht,div_div_div_cancel_right₀ e2,angle,turn]
  field_simp

def Adapted (n k : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ g, label n g = 1 → ∀ z : ℍ, F (g • z : ℍ) = (denom g z)^k * F z

def pair (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (v : ℂ) :=
  ((z.im:ℂ)/(1-v))^k * F (beam z v) * conj (G z)

variable {n k : ℕ} {F G : ℂ → ℂ}

lemma pair_zero (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) :
    pair k F G z 0 = (z.im:ℂ)^k * F z * conj (G z) := by simp [pair,beam_zero]

lemma pair_action (hF : Adapted n k F) (hG : Adapted n k G) (g : SL)
    (hg : label n g = 1) (z : ℍ) (h : ‖v‖ < 1) :
    pair k F G (g • z) v = pair k F G z (angle g z * v) := by
  rw [pair,beamAt_action g z h,hF g hg,hG g hg,beamAt_den _ _ h,map_mul,map_pow,
    ModularGroup.im_smul_eq_div_normSq,Complex.ofReal_div,← Complex.mul_conj,pair]
  change _ * (_ * F (beam z (angle g z*v))) * _ = _
  have hp : (↑z.im / (denom g z * conj (denom g z)) / (1-v)) *
      (denom g z * (1-v) / (1-angle g z*v)) * conj (denom g z) =
      (z.im:ℂ) / (1-angle g z*v) := by
    have he := denom_ne_zero g z
    have he' : conj (denom g z) ≠ 0 := by simpa only [ne_eq,map_eq_zero] using he
    have hn := one_sub_ne h
    field_simp
  rw [← hp,mul_pow,mul_pow]
  ring

end DM
end
end SignedDelta
