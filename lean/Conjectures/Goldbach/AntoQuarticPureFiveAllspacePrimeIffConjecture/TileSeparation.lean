import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitSites
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
section

/-! A cube of lattice displacements, with separation along its expanding axis. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer


def axisVec : Coord → Quad := ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]

theorem cube_coords {m : ℕ} (x : Node m) : cube axisVec x =
    (((x 0).val : ℤ), ((x 1).val : ℤ), ((x 2).val : ℤ), ((x 3).val : ℤ)) := by
  ext <;> simp [cube, Fin.sum_univ_four, axisVec]

theorem cube_inj {m : ℕ} [NeZero m] :
    Function.Injective (cube axisVec : Node m → Quad) := by
  intro x y he
  rw [cube_coords, cube_coords, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
  funext i
  apply ZMod.val_injective
  fin_cases i
  · exact_mod_cast he.1
  · exact_mod_cast he.2.1
  · exact_mod_cast he.2.2.1
  · exact_mod_cast he.2.2.2

def act (u : Expo) : Quad →+ Quad where
  toFun := prod (unitVec u)
  map_zero' := by
    have h := prod_sub (unitVec u) 0 0
    simpa using h
  map_add' := by
    intro a b
    have h := prod_sub (unitVec u) (a+b) b
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

theorem act_apply (u : Expo) (x : Quad) : act u x = prod (unitVec u) x := rfl

theorem act_mul (u v : Expo) (x : Quad) : act (u*v) x = act u (act v x) := by
  simp only [act_apply, unitVec_mul, prod_assoc]

theorem act_one (x : Quad) : act 1 x = x := by
  rw [act_apply, unitVec_one, one_prod]

theorem act_inj (u : Expo) : Function.Injective (act u) := by
  intro x y h
  have he := congrArg (act u⁻¹) h
  rwa [←act_mul, ←act_mul, inv_mul_cancel, act_one, act_one] at he

theorem act_neg (u : Expo) (x : Quad) : act (flip*u) x = -act u x := by
  rw [act_mul, act_apply flip, unitVec_flip]
  generalize act u x = y
  rcases y with ⟨a,b,c,d⟩
  simp [prod, one]

theorem cube_map {Γ H : Type*} [AddCommGroup Γ] [AddCommGroup H]
    (L : Γ →+ H) (v : Coord → Γ) {m : ℕ} (x : Node m) :
    cube (fun i => L (v i)) x = L (cube v x) := by
  simp [cube, map_sum, map_nsmul]

def width (t : ℝ) := 1 + ∑ i : Axis, ∑ j : Coord, ‖arch t i (axisVec j)‖

def scale (t : ℝ) := width t * factor t

theorem width_pos (t : ℝ) : 0 < width t := by
  unfold width
  positivity

theorem scale_pos (t : ℝ) : 0 < scale t := mul_pos (width_pos t) (factor_pos t)

theorem cube_width (t : ℝ) {m : ℕ} [NeZero m] (x : Node m) (i : Axis) :
    ‖arch t i (cube axisVec x)‖ ≤ (m:ℝ) * width t := by
  rw [cube, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h₁ : ∑ j : Coord, ‖arch t i (axisVec j)‖ ≤ width t := by
    unfold width
    apply le_trans (b := ∑ k : Axis, ∑ j : Coord, ‖arch t k (axisVec j)‖)
    · exact single_le_sum (f := fun k => ∑ j : Coord, ‖arch t k (axisVec j)‖)
        (fun _ _ => by positivity) (mem_univ i)
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [map_nsmul, nsmul_eq_mul, norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x j).val_lt.le) (norm_nonneg _)

abbrev Tile (t : ℝ) (n : ℕ) := Node (mesh (step t) n)

def base {t : ℝ} {n : ℕ} (x : Tile t n) : Quad := act (balanced t n) (cube axisVec x)

def shot (M : ℕ) (u : Expo) {t : ℝ} {n : ℕ} (x : Tile t n) : Quad := M • act u (base x)

variable {t : ℝ} {n : ℕ}


theorem Root.act_place (h : Root t) (u : Expo) (x : Quad) :
    realPlaces t 0 (act u x) = place t u 0 * realPlaces t 0 x :=
  places_mul h.quart 0 _ _

theorem Root.act_arch (h : Root t) (u : Expo) (x : Quad) (i : Axis) :
    ‖arch t i (act u x)‖ = |place t u i| * ‖arch t i x‖ := by
  rw [act_apply,arch_mul h.quart,norm_mul,abs_place]

theorem arch_real (t : ℝ) (x : Quad) :
    ‖arch t 0 x‖ = |realPlaces t 0 x| := by simp [realPlaces]

theorem arch_real_sub (t : ℝ) (x y : Quad) :
    ‖arch t 0 x - arch t 0 y‖ = |realPlaces t 0 x - realPlaces t 0 y| := by
  rw [← map_sub,arch_real,map_sub]

theorem base_inj : Function.Injective (base : Tile t n → Quad) :=
  (act_inj (balanced t n)).comp cube_inj

theorem shot_zero (M : ℕ) (u : Expo) : shot M u (0 : Tile t n) = 0 := by
  simp [shot, base]

theorem shot_eq (M : ℕ) (u : Expo) (x : Tile t n) :
    shot M u x = cube (fun i => M • act (u*balanced t n) (axisVec i)) x := by
  unfold shot base
  rw [←act_mul]
  have he := cube_map (M • act (u * balanced t n)) axisVec x
  simpa using he.symm

theorem Root.base_bound (h : Root t) (x : Tile t n) (i : Axis) :
    ‖arch t i (base x)‖ ≤
      scale t * (if i = 0 then Real.exp (n * step t) else 1) := by
  have hs : (mesh (step t) n : ℝ) * |place t (balanced t n) i| ≤
      factor t * (if i = 0 then Real.exp (n * step t) else 1) := by
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      exact h.balanced_upper n
    · simpa only [ite_eq_right hi] using h.balanced_bound n i
  rw [base, h.act_arch, scale]
  apply (mul_le_mul_of_nonneg_left (cube_width t x i) (abs_nonneg _)).trans
  apply le_trans (b := width t * ((mesh (step t) n : ℝ) * |place t (balanced t n) i|))
  · exact le_of_eq (by ring)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (width_pos t).le


theorem Root.base_gap (h : Root t) {x y : Tile t n} (hne : x ≠ y) :
    1 ≤ |realPlaces t 0 (base x) - realPlaces t 0 (base y)| * (2 * scale t)^3 := by
  have hp := places_separate h.quart (base_inj.ne hne)
  rw [Fin.prod_univ_three,mul_assoc] at hp
  simp only [mult,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    pow_one,arch_real_sub] at hp
  have hh (i : Axis) (hi : i ≠ 0) :
      ‖arch t i (base x) - arch t i (base y)‖ ≤ 2*scale t := by
    have hx := h.base_bound x i
    have hy := h.base_bound y i
    rw [ite_eq_right hi, mul_one] at hx hy
    exact (norm_sub_le _ _).trans (by linarith)
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [pow_succ']
  exact mul_le_mul (hh 1 (by decide)) (pow_le_pow_left₀ (norm_nonneg _) (hh 2 (by decide)) 2)
    (sq_nonneg _) (mul_nonneg (by norm_num) (scale_pos _).le)

theorem Root.shot_sub (h : Root t) (M : ℕ) (u : Expo) (x y : Tile t n) :
    |realPlaces t 0 (shot M u x) - realPlaces t 0 (shot M u y)| =
      (M : ℝ) * |place t u 0| * |realPlaces t 0 (base x) - realPlaces t 0 (base y)| := by
  rw [←map_sub, shot, shot, ←smul_sub, ←map_sub, map_nsmul, nsmul_eq_mul, h.act_place,
    map_sub, abs_mul, Nat.abs_cast, abs_mul, mul_assoc]

theorem Root.shot_bound (h : Root t) (M : ℕ) (u : Expo) (x : Tile t n) (i : Axis) :
    ‖arch t i (shot M u x)‖ ≤ (M:ℝ) * |place t u i| *
      (scale t * if i = 0 then Real.exp (n * step t) else 1) := by
  rw [shot, map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast, h.act_arch, ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.base_bound x i) (by positivity)

end Quartic5.Fejer

end
end

section

/-! A gap criterion making the sum of physical slots injective. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {ι : Type*} {p : ι → Site} {n : ι → ℕ} {G : ℕ} {t : ℝ}

/-- Starting rows are spaced by the length of the earlier tile plus a safety gap. -/
def Spaced (p : ι → Site) (n : ι → ℕ) (G : ℕ) : Prop :=
  ∀ i j, i ≠ j → (p i).1 ≤ (p j).1 → (p i).1 + (n i : ℤ) + (G : ℤ) ≤ (p j).1

theorem Spaced.rows (hs : Spaced p n G) (hG : 0 < G) :
    Function.Injective (fun i => (p i).1) := by
  intro i j he
  by_contra h
  have := hs i j h (le_of_eq he)
  change (p i).1 = (p j).1 at he
  omega

/-- A telescoping estimate independent of the number or ordering of tiles. -/
theorem Spaced.telescope (hs : Spaced p n G) {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hm : Monotone f) (s : Finset ι) (v : ℤ)
    (hv : ∀ i ∈ s, (p i).1 + (n i : ℤ) + (G : ℤ) ≤ v) :
    ∑ i ∈ s, (f ((p i).1 + (n i : ℤ) + (G : ℤ)) - f (p i).1) ≤ f v := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simpa using hf v
    obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun j => (p j).1) h
    have hr := ih (s.erase i) (erase_ssubset hi) (p i).1 fun j hj =>
      hs j i (mem_erase.mp hj).1 (hmax j (mem_erase.mp hj).2)
    rw [← sum_erase_add _ _ hi]
    linarith [hm (hv i hi)]

theorem Spaced.geometric (hs : Spaced p n G) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (s : Finset ι) (v : ℤ) (hv : ∀ i ∈ s, (p i).1 + (n i : ℤ) + (G : ℤ) ≤ v) :
    (Real.exp (G * ℓ) - 1) * (∑ i ∈ s, Real.exp (((p i).1 + (n i : ℝ)) * ℓ))
       ≤ Real.exp (v * ℓ) := by
  let f (i : ℤ) := Real.exp (i * ℓ)
  have hm : Monotone f := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hℓ.le)
  refine le_trans ?_ (hs.telescope (f := f) (fun _ => (Real.exp_pos _).le) hm s v hv)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sub_mul, one_mul, ←Real.exp_add]
  refine sub_le_sub ?_ ?_
  · exact le_of_eq (by unfold f; push_cast; congr 1; ring)
  · unfold f
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hℓ.le)

def gapLower (t : ℝ) := factor t * (2 * scale t)^3
def gapUpper (t : ℝ) := 2 * scale t * factor t

theorem gapLower_pos (t : ℝ) : 0 < gapLower t := by
  have := factor_pos t
  have := scale_pos t
  unfold gapLower
  positivity

theorem gapUpper_pos (t : ℝ) : 0 < gapUpper t :=
  mul_pos (mul_pos (by norm_num) (scale_pos _)) (factor_pos _)

def Safe (t : ℝ) (G : ℕ) : Prop :=
  0 < G ∧ gapLower t * gapUpper t < Real.exp (G * step t) - 1

theorem Root.safe_gap (h : Root t) : ∃ G : ℕ, Safe t G := by
  obtain ⟨G, hG⟩ := exists_nat_gt (gapLower t * gapUpper t / step t)
  have h₁ := (div_lt_iff₀ h.step_pos).mp hG
  have h₂ : 0 < (G:ℝ) := lt_trans (div_pos (mul_pos (gapLower_pos t) (gapUpper_pos t))
    h.step_pos) hG
  exact ⟨G, by exact_mod_cast h₂, by linarith [Real.add_one_le_exp (G * step t)]⟩

theorem Root.shot_lower (h : Root t) (M : ℕ) (q : Site) {m : ℕ} {x y : Tile t m}
    (hxy : x ≠ y) :
    M * Real.exp (q.1 * step t) ≤ gapLower t *
    |realPlaces t 0 (shot M (shear t q) x) - realPlaces t 0 (shot M (shear t q) y)| := by
  rw [h.shot_sub, gapLower]
  have ha : Real.exp (q.1 * step t) ≤ factor t * |place t (shear t q) 0| :=
    h.site_lower _ _ _
  apply (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M)).trans
  have hf := factor_pos t
  refine le_trans (le_mul_of_one_le_right (by positivity) (h.base_gap hxy)) ?_
  exact le_of_eq (by ring)

theorem Root.shot_upper (h : Root t) (M : ℕ) (q : Site) {m : ℕ} (x y : Tile t m) :
    |realPlaces t 0 (shot M (shear t q) x) - realPlaces t 0 (shot M (shear t q) y)|
      ≤ M * gapUpper t * Real.exp (((q.1 : ℝ) + m) * step t) := by
  rw [h.shot_sub, gapUpper, add_mul, Real.exp_add]
  have ha : |place t (shear t q) 0| ≤ factor t * Real.exp (q.1 * step t) :=
    h.site_upper _ _ _
  have hb : |realPlaces t 0 (base x) - realPlaces t 0 (base y)| ≤
      2 * scale t * Real.exp (m * step t) := by
    apply (abs_sub _ _).trans
    have hx := h.base_bound x 0
    have hy := h.base_bound y 0
    rw [ite_eq_left rfl,arch_real] at hx hy
    linarith
  have hf := factor_pos t
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M)) hb
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)


variable [Fintype ι]

theorem Spaced.no_cancellation (hs : Spaced p n G) (h : Root t) (hG : Safe t G)
    {c : ℝ} (hc : 0 < c) (d : ι → ℝ)
    (hl : ∀ i, d i ≠ 0 → c * Real.exp ((p i).1 * step t) ≤ gapLower t * |d i|)
    (hu : ∀ i, |d i| ≤ c * gapUpper t * Real.exp (((p i).1 + (n i : ℝ)) * step t))
    (hd : ∑ i, d i = 0) : ∀ i, d i = 0 := by
  let s := univ.filter fun i => d i ≠ 0
  have hsum : ∑ j ∈ s, d j = 0 := by
    rw [←hd]
    exact sum_subset (subset_univ _) fun i hi hne => by simpa [s] using hne
  intro a
  by_contra ha
  obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun j => (p j).1) ⟨a, by simpa [s]⟩
  have hp := hs.geometric h.step_pos (s.erase i) (p i).1 fun j hj =>
    hs j i (mem_erase.mp hj).1 (hmax j (mem_erase.mp hj).2)
  have hi' : d i ≠ 0 := (mem_filter.mp hi).2
  have hs₁ : |d i| ≤ c * gapUpper t *
      (∑ j ∈ s.erase i, Real.exp (((p j).1 + (n j : ℝ)) * step t)) := by
    have hh := sum_erase_add s d hi
    rw [hsum, add_eq_zero_iff_eq_neg] at hh
    rw [← abs_neg (d i), ←hh, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hu j)
  have hL := gapLower_pos t
  have hU := gapUpper_pos t
  have hE := lt_trans (mul_pos hL hU) hG.2
  have hx : (Real.exp (G * step t) - 1) * (c * Real.exp ((p i).1 * step t)) ≤
       gapLower t * gapUpper t * (c * Real.exp ((p i).1 * step t)) := by
    refine (mul_le_mul_of_nonneg_left ((hl i hi').trans
      (mul_le_mul_of_nonneg_left hs₁ hL.le)) hE.le).trans ?_
    refine le_trans ?_ (le_of_eq (show (gapLower t * gapUpper t * c) *
      Real.exp ((p i).1 * step t) = _ by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    exact le_of_eq (by ring)
  exact (not_lt.mpr hx) (mul_lt_mul_of_pos_right hG.2 (by positivity))

/-- The resulting product has exactly the expected number of distinct displacements. -/
theorem Root.offset_injective (h : Root t) (hG : Safe t G) (hs : Spaced p n G)
    {M : ℕ} (hM : 0 < M) :
    Function.Injective (offset (A := fun i => Tile t (n i))
      (fun i => shot M (shear t (p i)))) := by
  intro x y hxy
  let d (i : ι) := realPlaces t 0 (shot M (shear t (p i)) (x i)) -
    realPlaces t 0 (shot M (shear t (p i)) (y i))
  have hd : ∑ i, d i = 0 := by
    unfold d
    simpa only [offset, map_sum, sum_sub_distrib, sub_eq_zero] using congrArg (realPlaces t 0) hxy
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hzero := hs.no_cancellation h hG hM' d
    (fun i hi => h.shot_lower M (p i) (x := x i) (y := y i) (fun he => hi (by simp [d,he])))
    (fun i => h.shot_upper M (p i) (x i) (y i)) hd
  funext i
  by_contra hi
  have hh : (M:ℝ) * Real.exp ((p i).1 * step t) ≤ gapLower t * |d i| :=
    h.shot_lower M (p i) hi
  rw [hzero, abs_zero, mul_zero] at hh
  exact (not_lt.mpr hh) (by positivity)

end Quartic5.Fejer

end
end

section

/-! Transfer between the three embeddings and the physical lattice. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer


def coords (x : Quad) : Coord → ℤ := ![x.1,x.2.1,x.2.2.1,x.2.2.2]

def distortion (_t : ℝ) : ℝ := 2

theorem distortion_pos (t : ℝ) : 0 < distortion t := by norm_num [distortion]

variable {t η : ℝ}

lemma Root.physical_coords (h : Root t) {a b c d R : ℝ}
    (hr : |a+b*t+c*t^2+d*t^3| ≤ R)
    (hs : |a-b*t+c*t^2-d*t^3| ≤ R)
    (hu : |a-c*t^2| ≤ R) (hv : |b*t-d*t^3| ≤ R) :
    |a| ≤ R ∧ |b| ≤ R ∧ |c| ≤ R ∧ |d| ≤ R := by
  rw [abs_le] at hr hs hu hv
  have aux (z : ℝ) (n : ℕ) (h₁ : -R ≤ z*t^n) (h₂ : z*t^n ≤ R) : |z| ≤ R := by
    have hp : 1 ≤ t^n := one_le_pow₀ h.lo.le
    refine (le_mul_of_one_le_right (abs_nonneg z) hp).trans ?_
    rw [← abs_of_pos (zero_lt_one.trans_le hp), ← abs_mul]
    exact abs_le.mpr ⟨h₁,h₂⟩
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,aux b 1 ?_ ?_,aux c 2 ?_ ?_,aux d 3 ?_ ?_⟩ <;>
    (try simp only [pow_one]) <;> linarith

theorem Root.physical_size (h : Root t) {x : Quad} {R : ℝ} (_hR : 0 ≤ R)
    (hx : ∀ i : Axis, ‖arch t i x‖ ≤ R) : ‖x‖ ≤ distortion t * R := by
  rcases x with ⟨a,b,c,d⟩
  have hr := hx 0
  have hs := hx 1
  have hu := (Complex.abs_re_le_norm _).trans (hx 2)
  have hv := (Complex.abs_im_le_norm _).trans (hx 2)
  rw [arch_two,complexPlace_re] at hu
  rw [arch_two,complexPlace_im] at hv
  rw [arch_zero,Complex.norm_real,Real.norm_eq_abs] at hr
  rw [arch_one,Complex.norm_real,Real.norm_eq_abs] at hs
  let A := (a:ℝ) + c/2
  let B := (b:ℝ) + d/2
  let C := (c:ℝ)/2
  let D := (d:ℝ)/2
  rw [ev,evalQ_def] at hr hs
  obtain ⟨ha,hb,hc,hd⟩ := h.physical_coords (a:=A) (b:=B) (c:=C) (d:=D) (R:=R)
    (by convert hr using 2; unfold A B C D; ring)
    (by convert hs using 2; unfold A B C D; ring)
    (by convert hu using 2; unfold A C; ring)
    (by convert hv using 2; unfold B D; ring)
  simp only [A,B,C,D,abs_le] at ha hb hc hd
  simp only [distortion,Prod.norm_def,max_le_iff,Int.norm_eq_abs,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem logSize_small (hη : regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * logSize T ≤ (T:ℝ) ^ η := by
  have ht := (((isLittleO_log_rpow_atTop hη.1).const_mul_left (4*C)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [ht] with T hT
  change ‖4*C*Real.log T‖ ≤ 1*‖(T:ℝ)^η‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)^η),
    one_mul] at hT
  unfold logSize
  linarith [le_abs_self (4*C*Real.log T)]

theorem Root.rows_small (h : Root t) (hη : regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, ((rows t η T).card:ℝ) * C ≤ (T:ℝ)^η := by
  have he := (h.rows_ratio hη).eventually (gt_mem_nhds
    (show 1-5*η < 2 by linarith [hη.1]))
  filter_upwards [he, eventually_ge_atTop 2, logSize_small hη (2*|C| / step t)] with T hx hT hu
  refine le_trans ?_ hu
  have hf := (div_lt_iff₀ (logSize_pos hT)).mp hx
  apply (mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg _)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ h.step_pos]
  linarith [mul_le_mul_of_nonneg_right hf.le (abs_nonneg C)]

theorem Root.pool_short (h : Root t) (hη : regular η) (z : Quad) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ‖act u z‖ ≤ (T:ℝ)^(1-2*η) := by
  let C := ∑ i : Axis, ‖arch t i z‖
  have hC : 0 ≤ C := by unfold C; positivity
  have he := ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (distortion t * C))
  filter_upwards [h.pool_small hη, he, eventually_ge_atTop 2] with T hp hb hT u hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hi (i : Axis) : ‖arch t i (act u z)‖ ≤ C * (T:ℝ)^(1-3*η) := by
    rw [h.act_arch, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun j => ‖arch t j z‖)
      (fun _ _ => by positivity) (mem_univ i)) (hp u hu i) (abs_nonneg _) hC
  apply (h.physical_size (by positivity) hi).trans
  rw [←mul_assoc, show (1:ℝ)-2*η = η+(1-3*η) by ring, Real.rpow_add hT']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem Root.pool_physical (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ‖unitVec u‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.pool_short hη one] with T ht u hu
  simpa only [act_apply,prod_comm _ one,one_prod] using ht u hu


open Edge Residue

def shifts {ι : Type*} (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (i : ι) (x : Tile t (n i)) := shot M (shear t (p i)) x

def gShifts {ι : Type*} (t : ℝ) (M N : ℕ) (p : ι → Site) (n : ι → ℕ)
    (i : ι) (x : Tile t (n i)) := reduce N (shifts t M p n i x)

variable {ι : Type*} [Fintype ι] {p : ι → Site} {n : ι → ℕ} {G M N : ℕ}

omit [Fintype ι] in
theorem gShifts_zero (t : ℝ) (M N : ℕ) (p : ι → Site) (n : ι → ℕ) (i : ι) :
    gShifts t M N p n i 0 = 0 := by
  rw [gShifts, shifts, shot_zero, map_zero]

theorem reduce_offset (t : ℝ) (M N : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    reduce N (offset (shifts t M p n) x) = offset (gShifts t M N p n) x := by
  simp only [gShifts,offset,map_sum]

theorem offset_multiple (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    ∃ y : Quad, offset (shifts t M p n) x = M • y := by
  refine ⟨∑ i, act (shear t (p i)) (base (x i)), ?_⟩
  simp only [offset, shifts, shot, Finset.smul_sum]

theorem offset_residue (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    res (Supply.level M) (offset (shifts t M p n) x) = 0 := by
  obtain ⟨y,hy⟩ := offset_multiple t M p n x
  rw [hy, ← map_zero (res (Supply.level M)), res_eq, ← reduce_eq, map_zero, map_nsmul]
  ext <;> simp [nsmul_eq_mul]

/-- All complete offsets fit into a box of sublinear size.
The cutoff in T can be chosen before selecting any collection of tiles. -/
theorem Root.offset_short (h : Root t) (hη : regular η) (M K : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (p : ι → Site) (n : ι → ℕ),
    (∀ i, shear t (p i) ∈ pool t η T) → (∀ i, n i ≤ K) →
    Function.Injective (fun i => (p i).1) → ∀ x : ∀ i, Tile t (n i),
       ‖offset (shifts t M p n) x‖ ≤ (T:ℝ) ^ (1-2*η) := by
  let C := distortion t * (M * (scale t * Real.exp (K * step t)))
  have hs := scale_pos t
  have hd := distortion_pos t
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [h.pool_small hη, h.rows_small hη C, eventually_ge_atTop 2]
    with T hu hr hT ι hi p n hp hn hinj x
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : (univ : Finset ι).card ≤ (rows t η T).card := by
    refine card_le_card_of_injOn (fun i => (p i).1) (fun i _ => ?_) hinj.injOn
    simpa using (mem_region.mp (hp i)).1
  have hh (i : ι) : ‖shifts t M p n i (x i)‖ ≤ C * (T:ℝ)^(1-3*η) := by
    unfold C
    rw [mul_assoc (distortion t)]
    refine h.physical_size (by positivity) fun j => ?_
    refine (h.shot_bound M (shear t (p i)) (x i) j).trans ?_
    rw [mul_right_comm (M:ℝ) _ ((T:ℝ)^(1-3*η))]
    have he : (if j = 0 then Real.exp (n i * step t) else 1) ≤ Real.exp (K * step t) := by
      split
      · exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hn i) h.step_pos.le)
      · exact Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg K) h.step_pos.le)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hu _ (hp i) j) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left he hs.le) ?_ (by positivity)
    split <;> positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hh i)).trans ?_)
  rw [sum_const, nsmul_eq_mul, ←mul_assoc, show (1:ℝ)-2*η = η+(1-3*η) by ring,
    Real.rpow_add hT']
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc) hC).trans hr) (by positivity)

theorem Root.gShifts_injective (h : Root t) (hG : Safe t G) (hs : Spaced p n G)
    (hM : 0 < M) {B : ℝ} (hB : 2 * B < N)
    (hshort : ∀ x : ∀ i, Tile t (n i), ‖offset (shifts t M p n) x‖ ≤ B) :
    Function.Injective (offset (gShifts t M N p n)) := by
  intro x y he
  apply h.offset_injective hG hs hM
  change offset (shifts t M p n) x = offset (shifts t M p n) y
  apply sub_eq_zero.mp
  apply small_eq_zero (N := N)
  · exact (norm_sub_le _ _).trans_lt (by linarith [hshort x,hshort y])
  · rw [map_sub,reduce_offset,reduce_offset,he,sub_self]

end Quartic5.Fejer

end
end
