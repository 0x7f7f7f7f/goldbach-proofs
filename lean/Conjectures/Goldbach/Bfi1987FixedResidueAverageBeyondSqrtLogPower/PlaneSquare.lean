import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneBasis
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Lift -/
section
/-! # Prescribed complements of primitive columns in Section 2 -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

variable {v w w' β : ℤ × ℤ} {D d k : ℤ}

def liftAt (v β : ℤ × ℤ) (D d : ℤ) (w : ℤ × ℤ) : Prop :=
  det v w = D ∧ β.1 ≡ w.1 [ZMOD d] ∧ β.2 ≡ w.2 [ZMOD d]

theorem lift_exists (hv : IsCoprime v.1 v.2) (h : det v β ≡ D [ZMOD d]) :
    ∃ w, liftAt v β D d w := by
  obtain ⟨x,y,hxy⟩ := hv
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨shift β (-y,x) (d*z),?_,Int.modEq_iff_dvd.mpr ⟨-z*y,?_⟩,
    Int.modEq_iff_dvd.mpr ⟨z*x,?_⟩⟩
  · simp only [det,shift] at hz ⊢
    linear_combination d*z*hxy - hz
  · simp only [shift]; ring
  · simp only [shift]; ring

theorem lift_progression (hv : IsCoprime v.1 v.2) (h : liftAt v β D d w)
    (h' : liftAt v β D d w') :
    ∃ z : ℤ, w' = shift w v (d*z) := by
  obtain ⟨x,y,hxy⟩ := hv
  have he := h'.1.trans h.1.symm
  have hx := Int.modEq_iff_dvd.mp (h.2.1.symm.trans h'.2.1)
  have hy := Int.modEq_iff_dvd.mp (h.2.2.symm.trans h'.2.2)
  obtain ⟨z,hz⟩ := dvd_add (dvd_mul_of_dvd_right hx x) (dvd_mul_of_dvd_right hy y)
  refine ⟨z,?_⟩
  rw [← hz]
  unfold det at he
  apply Prod.ext
  · simp only [shift]
    linear_combination -(w'.1-w.1)*hxy - y*he
  · simp only [shift]
    linear_combination -(w'.2-w.2)*hxy + x*he

theorem lift_translate (h : liftAt v β D d w) (z : ℤ) :
    liftAt v β D d (shift w v (d*z)) := by
  refine ⟨(shift_det _ _ _).trans h.1,h.2.1.trans
    (Int.modEq_iff_dvd.mpr ⟨z*v.1,?_⟩),h.2.2.trans (Int.modEq_iff_dvd.mpr ⟨z*v.2,?_⟩)⟩ <;>
    simp only [shift] <;> ring

theorem lifts (hv : IsCoprime v.1 v.2) (h : det v β ≡ D [ZMOD d]) :
    ∃ w, ∀ w', liftAt v β D d w' ↔ ∃ z : ℤ, w' = shift w v (d*z) := by
  obtain ⟨w,hw⟩ := lift_exists hv h
  exact ⟨w,fun _ ↦ ⟨lift_progression hv hw,by rintro ⟨z,rfl⟩;exact lift_translate hw z⟩⟩

end
end
end Complements
end

/- KloostermanComplements.Position -/
section
/-! # A single phase for both positions in Proposition 2.1 -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

variable {v w w' β : ℤ × ℤ} {D d k : ℤ}

def additive (u : ℝ) : ℂ := Complex.exp (u * (2 * Real.pi * Complex.I))

theorem additive_period (u : ℝ) (z : ℤ) : additive (u+z) = additive u := by
  rw [additive,additive,Complex.ofReal_add,Complex.ofReal_intCast,add_mul,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def position (l v w : ℤ × ℤ) := ((dot l w : ℤ):ℝ) / (dot l v : ℤ)

def liftPhase (k d : ℤ) (l v w : ℤ × ℤ) :=
  additive ((k:ℝ) / d * position l v w)

theorem position_shift {l : ℤ × ℤ} (h : dot l v ≠ 0) (w : ℤ × ℤ) (z : ℤ) :
    position l v (shift w v z) = position l v w + z := by
  rw [position,position,shift_eval,Int.cast_add,Int.cast_mul,add_div,
    mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr h)]

/-- A nonvanishing integral functional covers either coordinate as well as the
orthogonal projection. The determinant and frequency need no size bounds here. -/
theorem phase_independent {l : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hd : d ≠ 0)
    (hl : dot l v ≠ 0) (h : liftAt v β D d w) (h' : liftAt v β D d w') (k : ℤ) :
    liftPhase k d l v w' = liftPhase k d l v w := by
  obtain ⟨z,rfl⟩ := lift_progression hv h h'
  rw [liftPhase,liftPhase,position_shift hl,mul_add,Int.cast_mul,
    ← mul_assoc ((k:ℝ)/d),div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd),
    ← Int.cast_mul,additive_period]

theorem dot_self_pos (hv : IsCoprime v.1 v.2) : 0 < dot v v := by
  rw [dot,← sq,← sq]
  rcases hv.ne_zero_or_ne_zero with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem projection_independent (hv : IsCoprime v.1 v.2) (hd : d ≠ 0)
    (h : liftAt v β D d w) (h' : liftAt v β D d w') (k : ℤ) :
    liftPhase k d v v w' = liftPhase k d v v w :=
  phase_independent hv hd (dot_self_pos hv).ne' h h' k

theorem coordinate_position (v w : ℤ × ℤ) :
    position (1,0) v w = (w.1:ℝ) / v.1 ∧ position (0,1) v w = (w.2:ℝ) / v.2 := by
  simp [position,dot]

theorem inverse_coordinate {q n : ℤ} (h : det (q,n) w = -1) :
    n*w.1 ≡ 1 [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-w.2,?_⟩
  simp only [det] at h
  linarith

end
end
end Complements
end

/- KloostermanComplements.DiscreteBoundary -/
section
/-! # Translation errors from a one-sided discrete boundary -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane
variable {G : Type*} [AddCommGroup G]

/-- Points for which the forward translate leaves the set. -/
def ends (s : Finset G) (d : G) : Finset G := s.filter (fun x => x+d ∉ s)

theorem bounded_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (B : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ x ∈ s, f x‖ ≤ s.card * B := by
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le s (n := fun _ => B) hf

omit [AddCommGroup G] in
theorem equal_sizes (s t : Finset G) (h : s.card = t.card)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f y) - ∑ x ∈ t, f x‖ ≤ 2*((s \ t).card:ℝ) := by
  have ha := card_sdiff_add_card_inter s t
  have hb := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at hb
  have eq : (t \ s).card = (s \ t).card := by omega
  have hh (u v : Finset G) :
      (∑ x ∈ u, f x) = (∑ x ∈ u \ v, f x) + ∑ x ∈ u ∩ v, f x := by
    simpa using
      (sum_sdiff (inter_subset_left : u ∩ v ⊆ u) (f := f)).symm
  rw [hh s t, hh t s, inter_comm t s, add_sub_add_right_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (bounded_sum (s \ t) f 1 fun x _ => hf x)
    (bounded_sum (t \ s) f 1 fun x _ => hf x)).trans_eq ?_)
  rw [eq]
  ring

theorem shift_error (s : Finset G) (d : G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y+d)) - ∑ y ∈ s, f y‖ ≤ 2*((ends s d).card:ℝ) := by
  let T (x : G) := x+d
  have hi : Function.Injective T := fun _ _ h => add_right_cancel h
  have he : s.image T \ s = (ends s d).image T := by
    ext x
    simp only [mem_sdiff,mem_image,ends,mem_filter,T]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hne⟩
      exact ⟨y,⟨hy,hne⟩,rfl⟩
    · rintro ⟨y,⟨hy,hne⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,hne⟩
  have a := equal_sizes (s.image T) s (card_image_of_injective s hi) f hf
  rwa [sum_image hi.injOn, he, card_image_of_injective _ hi] at a

theorem nshift_error (s : Finset G) (d : G) (n : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y + n • d)) - ∑ y ∈ s, f y‖ ≤ 2*((ends s d).card:ℝ)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := shift_error s d (fun x => f (x+n • d)) fun x => hf _
    simp only [add_right_comm _ d (n • d), add_assoc] at h
    rw [Nat.cast_succ, mul_add, mul_one, succ_nsmul, add_comm (_ * (n:ℝ))]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ y ∈ s, f (y+n • d)) _).trans
      (add_le_add h ih)

theorem zshift_error (s : Finset G) (d : G) (n : ℤ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y + n • d)) - ∑ y ∈ s, f y‖ ≤ 2*((ends s d).card:ℝ)*|(n:ℝ)| := by
  obtain ⟨m,rfl|rfl⟩ := n.eq_nat_or_neg
  · simpa only [Int.cast_natCast, Nat.cast_nonneg, abs_of_nonneg, natCast_zsmul] using
      nshift_error s d m f hf
  · have h := nshift_error s d m (fun x => f (x - m • d)) fun x => hf _
    simp only [add_sub_cancel_right] at h
    rw [norm_sub_rev] at h
    simpa [sub_eq_add_neg] using h

abbrev Point := ℤ × ℤ
def east : Point := (1,0)
def north : Point := (0,1)

theorem split_step (d : Point) : d = d.1 • east + d.2 • north := by
  ext <;> simp [east,north]

theorem plane_error (s : Finset Point) (d : Point) (f : Point → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y+d)) - ∑ y ∈ s, f y‖ ≤
      2*((ends s east).card:ℝ)*|(d.1:ℝ)| + 2*((ends s north).card:ℝ)*|(d.2:ℝ)| := by
  have hw (y : Point) : y + d.1 • east + d.2 • north = y+d := by
    rw [add_assoc, ← split_step d]
  have h := zshift_error s east d.1 (fun x => f (x+d.2 • north)) fun x => hf _
  simp only [hw] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ y ∈ s, f (y+d.2 • north)) _).trans
    (add_le_add h (zshift_error s north d.2 f hf))

end Plane

end
end
end Complements
end

/- KloostermanComplements.IntegerSquare -/
section
/-! # Integer sections of convex regions and their boundary -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

def realPt (p : Point) : ℝ × ℝ := ((p.1:ℝ),(p.2:ℝ))

def axis (L : ℝ) : Finset ℤ := Icc (-⌊L⌋) ⌊L⌋
def square (L : ℝ) : Finset Point := axis L ×ˢ axis L

variable {L : ℝ} {a : ℤ} {s : Finset Point} {p q : Point}

theorem mem_axis : a ∈ axis L ↔ |(a:ℝ)| ≤ L := by
  rw [← Int.cast_abs, ← Int.le_floor, abs_le, axis, mem_Icc]

theorem mem_square : p ∈ square L ↔ |(p.1:ℝ)| ≤ L ∧ |(p.2:ℝ)| ≤ L := by
  rw [square, mem_product, mem_axis, mem_axis]

theorem axis_size (hl : 1 ≤ L) : ((axis L).card:ℝ) ≤ 3*L := by
  have ha := Int.floor_nonneg.mpr (by linarith : 0 ≤ L)
  rw [axis, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le L]

theorem square_size (hl : 1 ≤ L) : ((square L).card:ℝ) ≤ 9*L^2 := by
  rw [square, card_product, Nat.cast_mul]
  exact (mul_le_mul (axis_size hl) (axis_size hl) (by positivity)
    (by linarith)).trans_eq (by ring)

/-- All lattice points on any real segment with endpoints in s belong to s. -/
def Filled (s : Finset Point) : Prop :=
  ∀ ⦃p⦄, p ∈ s → ∀ ⦃q⦄, q ∈ s → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∀ z, realPt z = a • realPt p + b • realPt q → z ∈ s

theorem Filled.inter {t : Finset Point} (hs : Filled s) (ht : Filled t) :
    Filled (s ∩ t) := by
  intro p hp q hq a b ha hb he z hz
  rw [mem_inter] at hp hq ⊢
  exact ⟨hs hp.1 hq.1 a b ha hb he z hz, ht hp.2 hq.2 a b ha hb he z hz⟩

theorem Filled.restrict (hs : Filled s) {U : Set (ℝ × ℝ)} (hu : Convex ℝ U) :
    Filled (s.filter fun p => realPt p ∈ U) := by
  intro p hp q hq a b ha hb he z hz
  rw [mem_filter] at hp hq ⊢
  exact ⟨hs hp.1 hq.1 a b ha hb he z hz, hz.symm ▸ hu hp.2 hq.2 ha hb he⟩

theorem square_filled (L : ℝ) : Filled (square L) := by
  intro p hp q hq a b ha hb he z hz
  rw [mem_square] at hp hq ⊢
  have h {x y : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) : |a*x+b*y| ≤ L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, he, one_mul])
  change |(realPt z).1| ≤ L ∧ |(realPt z).2| ≤ L
  rw [hz]
  exact ⟨h hp.1 hq.1, h hp.2 hq.2⟩

theorem Filled.step (hs : Filled s) (hp : p ∈ s) {d : Point} {n : ℤ}
    (hn : 1 ≤ n) (hq : p+n • d ∈ s) : p+d ∈ s := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine hs hp hq (((n:ℝ)-1)/n) (1/n) (by exact div_nonneg (by linarith) hn0.le)
    (by positivity) (by field_simp; ring) _ ?_
  ext <;> simp [realPt] <;> field_simp <;> ring

theorem mem_ends {G : Type*} [AddCommGroup G] {s : Finset G} {d x : G} :
    x ∈ ends s d ↔ x ∈ s ∧ x+d ∉ s := mem_filter

theorem Filled.maximal (hs : Filled s) {d : Point} (hp : p ∈ ends s d) (hq : q ∈ s)
    {n : ℤ} (he : p+n • d = q) : n ≤ 0 := by
  by_contra! h
  exact (mem_ends.mp hp).2 (hs.step (mem_ends.mp hp).1 h (he.symm ▸ hq))

theorem Filled.east_bound (hs : Filled s) (H : s ⊆ square L) :
    (ends s east).card ≤ (axis L).card := by
  refine card_le_card_of_injOn Prod.snd (fun p hp =>
    (mem_product.mp (H (mem_ends.mp hp).1)).2) ?_
  intro p hp q hq h
  have hw (p q : Point) (h : p.2 = q.2) : p + (q.1-p.1) • east = q := by
    ext <;> simp [east,h]
  have h₁ := hs.maximal hp (mem_ends.mp hq).1 (hw p q h)
  have h₂ := hs.maximal hq (mem_ends.mp hp).1 (hw q p h.symm)
  exact Prod.ext (by omega) h

theorem Filled.north_bound (hs : Filled s) (H : s ⊆ square L) :
    (ends s north).card ≤ (axis L).card := by
  refine card_le_card_of_injOn Prod.fst (fun p hp =>
    (mem_product.mp (H (mem_ends.mp hp).1)).1) ?_
  intro p hp q hq h
  have hw (p q : Point) (h : p.1 = q.1) : p + (q.2-p.2) • north = q := by
    ext <;> simp [north,h]
  have h₁ := hs.maximal hp (mem_ends.mp hq).1 (hw p q h)
  have h₂ := hs.maximal hq (mem_ends.mp hp).1 (hw q p h.symm)
  exact Prod.ext h (by omega)

/-- Uniform error, including shifts longer than a side of the square. -/
theorem Filled.translate (hs : Filled s) (H : s ⊆ square L) (hl : 1 ≤ L)
    {D : ℝ} {d : Point} (hd : d ∈ square D) (f : Point → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y+d)) - ∑ y ∈ s, f y‖ ≤ 12*L*D := by
  have he : ((ends s east).card:ℝ) ≤ 3*L :=
    (Nat.cast_le.mpr (hs.east_bound H)).trans (axis_size hl)
  have hn : ((ends s north).card:ℝ) ≤ 3*L :=
    (Nat.cast_le.mpr (hs.north_bound H)).trans (axis_size hl)
  rw [mem_square] at hd
  refine (plane_error s d f hf).trans ?_
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hd.1
    (abs_nonneg _) (by linarith)) (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hd.2
    (abs_nonneg _) (by linarith))).trans_eq (by ring)

end Plane

end
end
end Complements
end
