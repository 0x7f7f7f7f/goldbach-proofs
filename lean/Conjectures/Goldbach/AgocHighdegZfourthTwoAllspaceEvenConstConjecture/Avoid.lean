import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Radii
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.FourGrid

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from Separation in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer

abbrev Tile (t : ℝ) (n : ℕ) := Node (mesh (step t) n)

def base {t : ℝ} {n : ℕ} (x : Tile t n) : Triple := act (balanced t n) (cube axisVec x)

def shot (M : ℕ) (u : Expo) {t : ℝ} {n : ℕ} (x : Tile t n) : Triple := M • act u (base x)

variable {t : ℝ} {n : ℕ}

theorem base_inj : Function.Injective (base : Tile t n → Triple) :=
  (act_inj (balanced t n)).comp cube_inj

theorem shot_zero (M : ℕ) (u : Expo) : shot M u (0 : Tile t n) = 0 := by
  simp [shot, base]

theorem shot_eq (M : ℕ) (u : Expo) (x : Tile t n) :
    shot M u x = cube (fun i => M • act (u*balanced t n) (axisVec i)) x := by
  unfold shot base
  rw [←act_mul]
  have he := cube_map (M • act (u * balanced t n)) axisVec x
  simpa using he.symm


/-- A uniform packing estimate valid also for a distinguished complex place. -/
def room (t : ℝ) := ((1+2*scale t)^2)^2

lemma room_pos (t : ℝ) : 0 < room t := by
  unfold room
  have := scale_pos t
  positivity

lemma room_ge (t : ℝ) : 1 ≤ room t := by
  have := scale_pos t
  exact one_le_pow₀ (one_le_pow₀ (by linarith))

lemma Root.packing (h : Root t) {x y : Triple} (hne : x ≠ y) (i : Axis)
    (hh : ∀ j, j ≠ i → ‖arch t j (x-y)‖ ≤ 2*scale t) :
    1 ≤ ‖arch t i (x-y)‖ * room t := by
  let B := (1+2*scale t)^2
  let d (j : Axis) := |values t (x-y) j|
  have hp : 1 ≤ ∏ j, d j := places_separate h.cubic hne
  have hrest : (∏ j ∈ (univ : Finset Axis).erase i, d j) ≤ B^2 := by
    calc
      _ ≤ ∏ _j ∈ (univ : Finset Axis).erase i, B := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
        have hm := hh j (mem_erase.mp hj).1
        unfold d B
        rw [←arch_value]
        have h1 : 1 ≤ 1+2*scale t := by linarith [scale_pos t]
        exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖arch t j (x-y)‖ ≤ 1+2*scale t)
          (aw j)).trans (pow_le_pow_right₀ h1 (by unfold aw;split <;> decide))
      _ = B^2 := by rw [prod_const,card_erase_of_mem (mem_univ i)]; rfl
  rw [← mul_prod_erase univ d (mem_univ i)] at hp
  have hu : 1 ≤ ‖arch t i (x-y)‖ ^ aw i * room t := by
    rw [arch_value]
    exact hp.trans (mul_le_mul_of_nonneg_left hrest (abs_nonneg _))
  have he := hu.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (room_ge t) (aw_pos i).ne') (pow_nonneg (norm_nonneg _) _))
  rw [←mul_pow,←one_pow (aw i)] at he
  exact power_bound (i := i) (mul_nonneg (norm_nonneg _) (room_pos t).le) he

lemma Root.scale_bound (h : Root t) {u : Expo} {m : ℕ} (i : Axis) {R : ℝ} (hr : 1 ≤ R)
    (hu : (m:ℝ) ^ aw i * |place t u i| ≤ R) :
    (m:ℝ) * ‖arch t i (unitVec u)‖ ≤ R := by
  apply power_bound (i := i) (zero_le_one.trans hr)
  rw [mul_pow,arch_place]
  exact hu.trans (le_self_pow₀ hr (aw_pos i).ne')

lemma Root.act_cube_bound (h : Root t) (u : Expo) {m : ℕ} [NeZero m] (x : Node m)
    (i : Axis) {A : ℝ} (hA : 1 ≤ A) (hu : (m:ℝ)^aw i * |place t u i| ≤ factor t * A) :
    ‖arch t i (act u (cube axisVec x))‖ ≤ scale t * A := by
  have hf := one_le_mul_of_one_le_of_one_le (factor_ge t) hA
  have he := h.scale_bound (m := m) i hf hu
  rw [h.act_arch,norm_mul,scale]
  refine (mul_le_mul_of_nonneg_left (cube_width t x i) (norm_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (width_pos t).le]

theorem Root.base_bound (h : Root t) (x : Tile t n) (i : Axis) :
    ‖arch t i (base x)‖ ≤ scale t * (if i = 0 then Real.exp (n * step t) else 1) := by
  apply h.act_cube_bound
  · split
    · exact Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) h.step_pos.le)
    · exact le_rfl
  by_cases hi : i = 0
  · subst i
    simpa [aw] using h.balanced_upper n
  · simpa [aw,hi] using h.balanced_bound n i

theorem Root.base_gap (h : Root t) {x y : Tile t n} (hne : x ≠ y) :
    1 ≤ |realPlaces t 0 (base x) - realPlaces t 0 (base y)| * room t := by
  rw [←map_sub,←norm_arch_zero]
  refine h.packing (base_inj.ne hne) 0 fun j hj => ?_
  rw [map_sub]
  have hx := h.base_bound x j
  have hy := h.base_bound y j
  rw [ite_eq_right hj,mul_one] at hx hy
  exact (norm_sub_le _ _).trans (by linarith)

theorem Root.shot_sub (h : Root t) (M : ℕ) (u : Expo) (x y : Tile t n) :
    |realPlaces t 0 (shot M u x) - realPlaces t 0 (shot M u y)| =
      (M : ℝ) * |place t u 0| * |realPlaces t 0 (base x) - realPlaces t 0 (base y)| := by
  rw [←map_sub,←map_sub,←norm_arch_zero,←norm_arch_zero,shot,shot,←smul_sub,←map_sub,
    map_nsmul,nsmul_eq_mul,h.act_arch,norm_mul,Complex.norm_natCast,norm_mul,
    norm_arch_zero_unit,mul_assoc]

theorem Root.shot_bound (h : Root t) (M : ℕ) (u : Expo) (x : Tile t n) (i : Axis) :
    ‖arch t i (shot M u x)‖ ≤ (M:ℝ) * ‖arch t i (unitVec u)‖ *
      (scale t * if i = 0 then Real.exp (n * step t) else 1) := by
  rw [shot, map_nsmul, nsmul_eq_mul, h.act_arch, norm_mul, Complex.norm_natCast, norm_mul, ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.base_bound x i) (by positivity)

end Qrt2.Fejer
end

section

/-! A gap criterion making the sum of physical slots injective. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer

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

def gapLower (t : ℝ) := factor t * room t
def gapUpper (t : ℝ) := 2 * scale t * factor t

theorem gapLower_pos (t : ℝ) : 0 < gapLower t := by
  have := factor_pos t
  have := scale_pos t
  have := room_pos t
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
    rw [ite_eq_left rfl,norm_arch_zero] at hx hy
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

end Qrt2.Fejer

end
end

section

/-! Transfer between the three embeddings and the physical lattice. -/

noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer


variable {t η : ℝ}
open Edge GridResidue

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
    ∃ y : Triple, offset (shifts t M p n) x = M • y := by
  refine ⟨∑ i, act (shear t (p i)) (base (x i)), ?_⟩
  simp only [offset, shifts, shot, Finset.smul_sum]

theorem offset_residue (t : ℝ) (M : ℕ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    res M (offset (shifts t M p n) x) = 0 := by
  obtain ⟨y,hy⟩ := offset_multiple t M p n x
  rw [hy, ← map_zero (res M), res_eq, ← reduce_eq, map_zero, map_nsmul]
  ext <;> simp [nsmul_eq_mul]

theorem offset_project [NeZero N] (hM : M ∣ N) (t : ℝ) (p : ι → Site) (n : ι → ℕ)
    (x : ∀ i, Tile t (n i)) :
    project hM (offset (gShifts t M N p n) x) = 0 := by
  rw [←reduce_offset, project_reduce, offset_residue]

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
    refine mul_le_mul (mul_le_mul_of_nonneg_left (mag_bound hT'.le (hu _ (hp i) j)) (Nat.cast_nonneg _))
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

end Qrt2.Fejer

end
end
