import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneWeight
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.LineCount -/
section
/-! # Counting the integer points which reduce onto a specified line -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p : ℕ} {S : ℝ} {a b : ℤ}

theorem cell_bound [NeZero p] (hS : (p:ℝ) ≤ S) (ha : |(a:ℝ)| ≤ S) :
    |((a/p:ℤ):ℝ)| ≤ 2*S/p := by
  let m := (a / p : ℤ)
  have hp : (0:ℤ) < p := by exact_mod_cast NeZero.pos p
  have hp' : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have eq : (m:ℝ)*p + ((a % p:ℤ):ℝ) = a := by
    exact_mod_cast Int.ediv_mul_add_emod a (p:ℤ)
  have hb : ((a % p:ℤ):ℝ) < p := by exact_mod_cast Int.emod_lt_of_pos a hp
  have hc : (0:ℝ) ≤ ((a % p:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hp.ne'
  change |(m:ℝ)| ≤ _
  rw [le_div_iff₀ hp', show |(m:ℝ)| * p = |(m:ℝ)*p| by rw [abs_mul,abs_of_pos hp']]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ha]

theorem cell_injective (ha : a / (p:ℤ) = b / (p:ℤ)) (hb : (a:ZMod p) = b) : a = b := by
  have h : a % p = b % (p:ℤ) := (ZMod.intCast_eq_intCast_iff a b p).mp hb
  calc
    _ = a / p * p + a % p := (Int.ediv_mul_add_emod _ _).symm
    _ = _ := by rw [ha,h,Int.ediv_mul_add_emod]

theorem line_count [Fact p.Prime] (hS : (p:ℝ) ≤ S) {x : Point} (hx : red p x ≠ 0)
    {s : Finset Point} (hs : s ⊆ square S) (hl : ∀ y ∈ s, y ∈ line p x) :
    (s.card:ℝ) ≤ 36*S^2/p := by
  let t := (univ : Finset (ZMod p)).image (fun c => c • red p x)
  let code (y : Point) := (red p y,(y.1/(p:ℤ), y.2/(p:ℤ)))
  have ht : t.card ≤ p := card_image_le.trans (by rw [card_univ, ZMod.card])
  have hmap : Set.MapsTo code (s:Set Point) ↑(t ×ˢ square (2*S/p)) := by
    intro y hy
    obtain ⟨c,hc⟩ := proportional hx (hl y hy)
    obtain ⟨h₁,h₂⟩ := mem_square.mp (hs hy)
    exact mem_product.mpr ⟨mem_image.mpr ⟨c,mem_univ _,hc.symm⟩,
      mem_square.mpr ⟨cell_bound hS h₁,cell_bound hS h₂⟩⟩
  have hi : Function.Injective code := by
    intro y z he
    obtain ⟨he,hq⟩ := Prod.mk.inj he
    exact Prod.ext (cell_injective (congrArg Prod.fst hq) (congrArg Prod.fst he))
      (cell_injective (congrArg Prod.snd hq) (congrArg Prod.snd he))
  have hcard := card_le_card_of_injOn code hmap hi.injOn
  rw [card_product] at hcard
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : 1 ≤ 2*S/p := (le_div_iff₀ hp).mpr (by linarith)
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul (Nat.cast_le.mpr ht) (square_size hb) (by positivity)
    (by positivity)).trans_eq (by field_simp; ring)

end Plane

end
end
end Complements
end

/- KloostermanComplements.ShortDirection -/
section
/-! # A primitive vector of sup norm at most the square root of the index -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

def size (x : Point) : ℝ := max |(x.1:ℝ)| |(x.2:ℝ)|

variable {x y : Point} {R : ℝ} {p : ℕ}

theorem size_nonneg (x : Point) : 0 ≤ size x := (abs_nonneg _).trans (le_max_left _ _)
theorem size_fst (x : Point) : |(x.1:ℝ)| ≤ size x := le_max_left _ _
theorem size_snd (x : Point) : |(x.2:ℝ)| ≤ size x := le_max_right _ _
theorem size_le : size x ≤ R ↔ x ∈ square R := max_le_iff.trans mem_square.symm
theorem self_square (x : Point) : x ∈ square (size x) := size_le.mp le_rfl

theorem size_pos (h : x ≠ 0) : 0 < size x := by
  by_contra! h'
  apply h
  have ha := (size_fst x).trans h'
  have hb := (size_snd x).trans h'
  simp at ha hb
  exact Prod.ext ha hb

theorem size_mul (x : Point) (g : ℤ) :
    size (g • x) = |(g:ℝ)| * size x := by
  simp [size, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg (g:ℝ))]

theorem red_inj_at_zero (h : size x < p) (he : red p x = 0) :
    x = 0 := by
  have H (a : ℤ) (ha : |(a:ℝ)| < p) (hb : (a:ZMod p) = 0) : a = 0 := by
    have hc : |a| < (p:ℤ) := by exact_mod_cast ha
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hb) (by
        apply (Nat.cast_lt (α := ℤ)).mp
        simpa [Int.natCast_natAbs] using hc)
  exact Prod.ext (H _ ((size_fst x).trans_lt h) (congrArg Prod.fst he))
    (H _ ((size_snd x).trans_lt h) (congrArg Prod.snd he))

theorem primitive_shorten [Fact p.Prime] (hx : red p x ≠ 0) :
    ∃ b : Point, primitive b ∧ size b ≤ size x ∧ line p b = line p x := by
  have hn : x ≠ 0 := by intro h; exact hx (by simp [h,red])
  obtain ⟨g,b,hg,hb,he⟩ := gcd_split hn
  subst x
  refine ⟨b,hb,?_,line_eq hx hb.red_ne ?_⟩
  · rw [size_mul]
    have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    exact le_mul_of_one_le_left (size_nonneg b) (hg'.trans (le_abs_self _))
  · rw [red_zsmul, det_multiple, det_self, mul_zero]

/-- Two points in a square of side floor(√p) have the same determinant. -/
theorem short_difference (x : Point) (p : ℕ) [NeZero p] :
    ∃ b : Point, b ≠ 0 ∧ size b ≤ √p ∧ b ∈ line p x := by
  let n := ⌊√(p:ℝ)⌋₊+1
  let box := range n ×ˢ range n
  let pt (a : ℕ × ℕ) : Point := (a.1,a.2)
  let f (a : ℕ × ℕ) := det (red p x) (red p (pt a))
  have hi : p < n*n := by
    have h : √(p:ℝ) < n := by simpa [n] using Nat.lt_floor_add_one (√(p:ℝ))
    have ht := (Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h
    rw [sq] at ht
    exact_mod_cast ht
  have hc : (univ : Finset (ZMod p)).card < box.card := by
    simpa [box, ZMod.card] using hi
  obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := f)
    hc (fun _ _ => mem_univ _)
  have he' : pt a ≠ pt b := by
    intro he'
    apply hne
    simpa [pt,Prod.ext_iff] using he'
  have hy (i j : ℕ) (h₁ : i ∈ range n) (h₂ : j ∈ range n) :
      |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| ≤ √p := by
    simp only [mem_range,n] at h₁ h₂
    have h₃ : |(i:ℤ) - (j:ℤ)| ≤ (⌊√(p:ℝ)⌋₊:ℤ) := abs_le.mpr (by omega)
    exact (show |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| ≤ (⌊√(p:ℝ)⌋₊:ℝ) by exact_mod_cast h₃).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  refine ⟨pt a - pt b, sub_ne_zero.mpr he', max_le ?_ ?_, ?_⟩
  · exact hy _ _ (mem_product.mp ha).1 (mem_product.mp hb).1
  · exact hy _ _ (mem_product.mp ha).2 (mem_product.mp hb).2
  · change det (red p x) (red p (pt a - pt b)) = 0
    change det (red p x) (red p (pt a)) = det (red p x) (red p (pt b)) at he
    simp [det,red] at he ⊢
    linear_combination he

theorem line_vector [Fact p.Prime] (hx : red p x ≠ 0) :
    ∃ b : Point, primitive b ∧ size b ≤ √p ∧ line p b = line p x := by
  obtain ⟨z,hz,hb,hk⟩ := short_difference x p
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : √(p:ℝ) < p := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hr : red p z ≠ 0 := fun h => hz (red_inj_at_zero (hb.trans_lt ht) h)
  obtain ⟨b,h₁,h₂,h₃⟩ := primitive_shorten hr
  exact ⟨b,h₁,h₂.trans hb,h₃.trans (line_eq hx hr hk)⟩

end Plane

end
end
end Complements
end

/- KloostermanComplements.ColumnReduction -/
section
/-! # Completing a short primitive vector to a reduced basis -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

theorem shorten_coordinate {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    ∃ z : ℤ, |((b + z*a:ℤ):ℝ)| ≤ |(a:ℝ)| := by
  refine ⟨-(b/a),?_⟩
  have he : b + -(b/a)*a = b % a := by
    rw [neg_mul]; linarith [Int.ediv_mul_add_emod b a]
  rw [he, ← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg _ ha), ← Int.cast_abs]
  exact_mod_cast (Int.emod_lt_abs b ha).le

theorem det_scale (a b c d P : ℝ) (he : |a*d-b*c| = P)
    (hc : |c| ≤ |a|) (hb : |b| ≤ |a|) (hs : |a|^2 ≤ P) :
    |a| * |d| ≤ 2*P := by
  have h := abs_sub_abs_le_abs_sub (a*d) (b*c)
  rw [he,abs_mul,abs_mul] at h
  nlinarith [mul_le_mul hb hc (abs_nonneg _) (abs_nonneg _)]

theorem primitive.complete {b : Point} (hb : primitive b) (P : ℤ) :
    ∃ c, det b c = P := by
  obtain ⟨a,d,he⟩ := hb
  refine ⟨(-P*d,P*a),?_⟩
  simp only [det]
  linear_combination P*he

variable {b c : Point} {p : ℕ}

theorem det_abs (h : det b c = (p:ℤ)) :
    |(b.1:ℝ)*c.2 - (b.2:ℝ)*c.1| = (p:ℝ) := by
  rw [show (b.1:ℝ)*c.2 - (b.2:ℝ)*c.1 = ((det b c:ℤ):ℝ) by simp [det], h]
  simp

theorem size_product (hb : size b ≤ √p) : size b * size b ≤ (p:ℝ) := by
  have hv := mul_le_mul hb hb (size_nonneg _) (Real.sqrt_nonneg _)
  simpa only [Real.mul_self_sqrt (Nat.cast_nonneg p)] using hv

theorem reduced_size (hs : size b ≤ √p) (he : det b c = (p:ℤ))
    (hc : (|(b.1:ℝ)| = size b ∧ |(c.1:ℝ)| ≤ size b) ∨
      (|(b.2:ℝ)| = size b ∧ |(c.2:ℝ)| ≤ size b)) :
    size b * size c ≤ 2*(p:ℝ) := by
  have H := size_product hs
  rw [show size c = max |(c.1:ℝ)| |(c.2:ℝ)| from rfl, mul_max_of_nonneg _ _ (size_nonneg b)]
  rcases hc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine max_le ((mul_le_mul_of_nonneg_left h₂ (size_nonneg _)).trans
      (H.trans (by linarith [Nat.cast_nonneg (α := ℝ) p]))) ?_
    have h := det_scale _ _ _ _ _ (det_abs he)
    rw [h₁] at h
    exact h h₂ (size_snd _) (by rw [sq]; exact H)
  · refine max_le ?_ ((mul_le_mul_of_nonneg_left h₂ (size_nonneg _)).trans
      (H.trans (by linarith [Nat.cast_nonneg (α := ℝ) p])))
    have h := det_scale (b.2:ℝ) (b.1:ℝ) c.2 c.1 p
      ((abs_sub_comm _ _).trans (det_abs he))
    rw [h₁] at h
    exact h h₂ (size_fst _) (by rw [sq]; exact H)

theorem primitive.reduced (hb : primitive b) (hs : size b ≤ √p) :
    ∃ c, det b c = (p:ℤ) ∧ size b * size c ≤ 2*(p:ℝ) := by
  obtain ⟨c,hc⟩ := hb.complete p
  have H := size_pos hb.nonzero
  by_cases h : |(b.1:ℝ)| = size b
  · have hn : b.1 ≠ 0 := by intro hh; rw [← h,hh] at H; simp at H
    obtain ⟨z,hz⟩ := shorten_coordinate hn c.1
    have e : det b (shift c b z) = (p:ℤ) := (shift_det b c z).trans hc
    exact ⟨_,e,reduced_size hs e (Or.inl ⟨h,hz.trans_eq h⟩)⟩
  · have h' : |(b.2:ℝ)| = size b := by
      rcases max_choice |(b.1:ℝ)| |(b.2:ℝ)| with h₁ | h₂
      · exact (h h₁.symm).elim
      exact h₂.symm
    have hn : b.2 ≠ 0 := by intro hh; rw [← h',hh] at H; simp at H
    obtain ⟨z,hz⟩ := shorten_coordinate hn c.2
    have e : det b (shift c b z) = (p:ℤ) := (shift_det b c z).trans hc
    exact ⟨_,e,reduced_size hs e (Or.inr ⟨h',hz.trans_eq h'⟩)⟩

end Plane

end
end
end Complements
end

/- KloostermanComplements.IndexBasis -/
section
/-! # An explicit oriented basis for each projective line -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

structure Frame (p : ℕ) where
  b : Point
  c : Point
  prim : primitive b
  short : size b ≤ √p
  determinant : det b c = (p:ℤ)
  reduced : size b * size c ≤ 2*(p:ℝ)

variable {p : ℕ} {u x y : Point}

theorem frame_exists [Fact p.Prime] (hx : red p x ≠ 0) :
    ∃ B : Frame p, line p B.b = line p x := by
  obtain ⟨b,hb,hs,hk⟩ := line_vector hx
  obtain ⟨c,hc,hr⟩ := hb.reduced hs
  exact ⟨⟨b,c,hb,hs,hc,hr⟩,hk⟩

namespace Frame
variable (B : Frame p)

def row₁ := (B.b.1,B.c.1)
def row₂ := (B.b.2,B.c.2)
def apply (x : Point) : Point := act (B.row₁,B.row₂) x
def pull (l : Point) : Point := (dot l B.b, dot l B.c)
def key := line p B.b

@[simp] theorem det_rows : det B.row₁ B.row₂ = (p:ℤ) := by
  rw [← B.determinant]
  simp [row₁,row₂,det,mul_comm]

theorem dot_pull (l x : Point) : dot (B.pull l) x = dot l (B.apply x) := by
  simp [apply,pull,row₁,row₂,act,dot]
  ring

theorem col_expansion (x : Point) : B.apply x = x.1 • B.b + x.2 • B.c := by
  ext <;> simp [apply,row₁,row₂,act,dot] <;> ring

theorem det_apply (x y : Point) : det (B.apply x) (B.apply y) = (p:ℤ) * det x y := by
  rw [← B.determinant]
  simp [apply,row₁,row₂,act,dot,det]
  ring

theorem left_cofactor (x : Point) : det (B.apply x) B.c = (p:ℤ) * x.1 := by
  rw [← B.determinant]
  simp [apply,row₁,row₂,act,dot,det]
  ring

theorem right_cofactor (x : Point) : det B.b (B.apply x) = (p:ℤ) * x.2 := by
  rw [← B.determinant]
  simp [apply,row₁,row₂,act,dot,det]
  ring

theorem inj [NeZero p] : Function.Injective B.apply := by
  intro x y he
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  apply Prod.ext
  · apply mul_left_cancel₀ hp
    rw [← B.left_cofactor, he, B.left_cofactor]
  · apply mul_left_cancel₀ hp
    rw [← B.right_cofactor, he, B.right_cofactor]

theorem image_mem (x : Point) : B.apply x ∈ B.key := by
  change det (red p B.b) (red p (B.apply x)) = 0
  rw [red_det, B.right_cofactor]
  simp

theorem c_mem : B.c ∈ B.key := by
  change det (red p B.b) (red p B.c) = 0
  rw [red_det,B.determinant]
  simp

theorem lift_eq [NeZero p] {x v : Point} (h₁ : det v B.c = (p:ℤ)*x.1)
    (h₂ : det B.b v = (p:ℤ)*x.2) : B.apply x = v := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h := B.determinant
  simp only [det] at h₁ h₂ h
  apply Prod.ext
  · apply mul_left_cancel₀ hp
    simp only [apply,row₁,row₂,act,dot]
    linear_combination -B.b.1*h₁ - B.c.1*h₂ + v.1*h
  · apply mul_left_cancel₀ hp
    simp only [apply,row₁,row₂,act,dot]
    linear_combination -B.b.2*h₁ - B.c.2*h₂ + v.2*h

theorem lift_mem [Fact p.Prime] {v : Point} (hv : v ∈ B.key) :
    ∃ x, B.apply x = v := by
  have hbb : red p B.b ≠ 0 := B.prim.red_ne
  obtain ⟨t,ht⟩ := proportional hbb (show det (red p B.b) (red p v) = 0 from hv)
  have hc : det (red p v) (red p B.c) = 0 := by
    rw [ht, det_multiple, show det (red p B.b) (red p B.c) = 0 from B.c_mem, mul_zero]
  change det (red p B.b) (red p v) = 0 at hv
  rw [red_det,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv hc
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hv
  exact ⟨(a,b),B.lift_eq ha hb⟩

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.IndexPrimitive -/
section
/-! # Primitivity after an index-p substitution -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p : ℕ}

namespace Frame
variable (B : Frame p)

def dir : Residue p := if red p B.row₁ = 0 then red p B.row₂ else red p B.row₁

theorem dir_choice : B.dir = red p B.row₁ ∨ B.dir = red p B.row₂ := by
  unfold dir
  split <;> simp

theorem dir_ne [Fact p.Prime] : B.dir ≠ 0 := by
  unfold dir
  split
  · intro h
    rename_i hr
    have h₁ := congrArg Prod.fst hr
    have h₂ := congrArg Prod.fst h
    exact B.prim.red_ne (p := p) (Prod.ext h₁ h₂)
  · assumption

theorem det_row (l : Point) :
    det (red p (B.pull l)) B.dir = 0 := by
  have he : det (red p B.row₁) (red p B.row₂) = 0 := by rw [red_det,B.det_rows]; simp
  have ht : red p (B.pull l) =
      (l.1:ZMod p) • red p B.row₁ + (l.2:ZMod p) • red p B.row₂ := by
    ext <;> simp [pull,dot,red,row₁,row₂]
  have sum_det (x y z : Residue p) : det (x+y) z = det x z + det y z := by
    simp [det]; ring
  rw [ht,sum_det,det_multiple,det_multiple]
  rcases B.dir_choice with h|h
  · rw [h,det_self,det_swap,he]
    ring
  · rw [h,he,det_self]
    ring

theorem row₁_dir : det (red p B.row₁) B.dir = 0 := by
  rcases B.dir_choice with h|h
  · rw [h,det_self]
  · rw [h,red_det,B.det_rows]; simp

theorem row₂_dir : det (red p B.row₂) B.dir = 0 := by
  rcases B.dir_choice with h|h
  · rw [h,det_swap,red_det,B.det_rows]; simp
  · rw [h,det_self]

theorem proj_zero [Fact p.Prime] (x : Point) :
    project B.dir x = 0 ↔ red p (B.apply x) = 0 := by
  have h₁ : (red p (B.apply x)).1 = project (red p B.row₁) x := (red_dot _ _ _).symm
  have h₂ : (red p (B.apply x)).2 = project (red p B.row₂) x := (red_dot _ _ _).symm
  refine ⟨fun h => Prod.ext ?_ ?_,fun h => ?_⟩
  · obtain ⟨c,hc⟩ := proportional B.dir_ne
      ((det_swap B.dir (red p B.row₁)).trans (by rw [B.row₁_dir,neg_zero]))
    rw [h₁,hc]
    change dot (c • B.dir) (red p x) = 0
    change dot B.dir (red p x) = 0 at h
    simp [dot] at h ⊢
    linear_combination c*h
  · obtain ⟨c,hc⟩ := proportional B.dir_ne
      ((det_swap B.dir (red p B.row₂)).trans (by rw [B.row₂_dir,neg_zero]))
    rw [h₂,hc]
    change dot (c • B.dir) (red p x) = 0
    change dot B.dir (red p x) = 0 at h
    simp [dot] at h ⊢
    linear_combination c*h
  · rcases B.dir_choice with hd|hd
    · rw [hd,←h₁,h]; rfl
    · rw [hd,←h₂,h]; rfl

theorem primitive_of_apply {x : Point} (hx : primitive (B.apply x)) : primitive x := by
  obtain ⟨a,b,he⟩ := hx
  refine ⟨a*B.b.1+b*B.b.2,a*B.c.1+b*B.c.2,?_⟩
  simp only [apply,act,dot,row₁,row₂] at he
  linear_combination he

theorem apply_primitive [Fact p.Prime] {x : Point} (hx : primitive x)
    (hu : project B.dir x ≠ 0) : primitive (B.apply x) := by
  obtain ⟨v,hv⟩ := hx.complete 1
  let y := B.apply x
  have hg : y.1.gcd y.2 ∣ p := by
    refine Int.gcd_dvd_iff.mpr ⟨(B.apply v).2, -(B.apply v).1, ?_⟩
    rw [mul_neg, ← sub_eq_add_neg]
    change (p:ℤ) = det (B.apply x) (B.apply v)
    rw [B.det_apply,hv,mul_one]
  rw [primitive,Int.isCoprime_iff_gcd_eq_one]
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hg with h|h
  · exact h
  · exfalso
    refine hu ((B.proj_zero x).mpr ?_)
    apply Prod.ext
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd y.1 p).mpr (h ▸ Int.gcd_dvd_left y.1 y.2)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd y.2 p).mpr (h ▸ Int.gcd_dvd_right y.1 y.2)

theorem primitive_iff [Fact p.Prime] (x : Point) :
    primitive (B.apply x) ↔ primitive x ∧ project B.dir x ≠ 0 :=
  ⟨fun h => ⟨B.primitive_of_apply h, fun he => h.red_ne ((B.proj_zero x).mp he)⟩,
    fun h => B.apply_primitive h.1 h.2⟩

theorem perp_mem (l : Point) :
    perp l ∈ B.key ↔ project (red p l) B.b = 0 := by
  change det (red p B.b) (red p (perp l)) = 0 ↔ _
  rw [red_det,project,red_dot]
  simp [perp,det,dot,mul_comm]

theorem aligned [Fact p.Prime] {v : Residue p} (hv : det B.dir v ≠ 0)
    {r : ℕ} {l : Fin r → Point} (hl : ∀ i, perp (l i) ∉ B.key) :
    Aligned B.dir v (fun i => B.pull (l i)) := by
  intro i
  refine ⟨B.det_row _,?_⟩
  have hn : red p (B.pull (l i)) ≠ 0 := by
    intro he
    apply hl i
    rw [B.perp_mem, project,red_dot]
    exact congrArg Prod.fst he
  obtain ⟨c,hc⟩ := proportional B.dir_ne
    ((det_swap B.dir (red p (B.pull (l i)))).trans (by rw [B.det_row,neg_zero]))
  have hcn : c ≠ 0 := by rintro rfl; exact hn (hc.trans (zero_smul _ _))
  rw [hc,det_multiple]
  exact mul_ne_zero hcn hv

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.IndexSize -/
section
/-! # Bounds for a determinant, a row and the inverse image of a square -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p : ℕ} {u v : Point} {S T : ℝ}

theorem size_perp (x : Point) : size (perp x) = size x := by
  simp [size,perp,max_comm]

theorem dot_bound (hu : size u ≤ S) (hv : size v ≤ T) :
    |((dot u v:ℤ):ℝ)| ≤ 2*S*T := by
  have H := (size_nonneg u).trans hu
  simp only [dot, Int.cast_add,Int.cast_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ((size_fst _).trans hu) ((size_fst _).trans hv)
    (abs_nonneg _) H) (mul_le_mul ((size_snd _).trans hu) ((size_snd _).trans hv)
    (abs_nonneg _) H)).trans_eq (by ring)

theorem det_bound (hu : size u ≤ S) (hv : size v ≤ T) :
    |((det u v:ℤ):ℝ)| ≤ 2*S*T := by
  rw [show det u v = dot (perp u) v by simp [dot,det,perp]; ring]
  exact dot_bound ((size_perp _).le.trans hu) hv

theorem size_sq_le (x : Point) : size x ^ 2 ≤ ((dot x x:ℤ):ℝ) := by
  simp only [dot, Int.cast_add, Int.cast_mul, size]
  rcases max_choice |(x.1:ℝ)| |(x.2:ℝ)| with h|h <;> rw [h,sq_abs] <;> nlinarith

theorem max_size (u : Point) (hu : |(u.1:ℝ)| ≤ S) (hv : |(u.2:ℝ)| ≤ S) :
    size u ≤ S := max_le hu hv

namespace Frame
variable {B : Frame p} {M J : ℝ}

structure Fits (B : Frame p) (M : ℝ) : Prop where
  first : size B.b ≤ M
  second : size B.c ≤ M

theorem fits_of_index (B : Frame p) (hj : 1 ≤ J) (hb : √p ≤ J * size B.b) :
    B.Fits (2*J*√p) := by
  refine ⟨B.short.trans ?_,?_⟩
  · exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
  · apply le_of_mul_le_mul_left _ (size_pos B.prim.nonzero)
    refine B.reduced.trans ?_
    calc
      2*(p:ℝ) = 2*√p*√p := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ 2*(J*size B.b)*√p := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := by ring

theorem Fits.nonneg (h : B.Fits M) : 0 ≤ M := (size_nonneg _).trans h.first

theorem Fits.row₁ (h : B.Fits M) : size B.row₁ ≤ M :=
  max_le ((size_fst B.b).trans h.first) ((size_fst B.c).trans h.second)

theorem Fits.row₂ (h : B.Fits M) : size B.row₂ ≤ M :=
  max_le ((size_snd B.b).trans h.first) ((size_snd B.c).trans h.second)

theorem Fits.pull (h : B.Fits M) (hu : size u ≤ S) : size (B.pull u) ≤ 2*S*M :=
  max_le (dot_bound hu h.first) (dot_bound hu h.second)

theorem Fits.image (h : B.Fits M) (hu : size u ≤ S) : size (B.apply u) ≤ 2*M*S :=
  max_le (dot_bound h.row₁ hu) (dot_bound h.row₂ hu)

theorem Fits.preimage [NeZero p] (h : B.Fits M) (hu : size (B.apply u) ≤ S) :
    size u ≤ 2*M*S/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have h₁ := det_bound hu h.second
  have h₂ := det_bound h.first hu
  rw [B.left_cofactor, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hp] at h₁
  rw [B.right_cofactor, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hp] at h₂
  rw [le_div_iff₀ hp, mul_comm, size, mul_max_of_nonneg _ _ hp.le]
  exact max_le (by nlinarith) h₂

end Frame

end Plane

end
end
end Complements
end

/- KloostermanComplements.ParallelRows -/
section
/-! # Integral coordinates of a parallel row -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p : ℕ}

namespace Frame
variable (B : Frame p)

def coords (u : Point) : Point :=
  (det u B.row₂ / (p:ℤ), det B.row₁ u / (p:ℤ))

theorem row_dvd [Fact p.Prime] {a b : Point} (ha : det (red p a) B.dir = 0)
    (hb : det (red p b) B.dir = 0) : (p:ℤ) ∣ det a b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← red_det]
  have h : det B.dir (red p a) = 0 := by rw [det_swap,ha,neg_zero]
  obtain ⟨t,ht⟩ := proportional B.dir_ne h
  rw [ht,det_multiple,det_swap,hb,neg_zero,mul_zero]

theorem coord_eq [Fact p.Prime] {a : Point} (ha : det (red p a) B.dir = 0) :
    det a B.row₂ = (p:ℤ)*(B.coords a).1 ∧ det B.row₁ a = (p:ℤ)*(B.coords a).2 :=
  ⟨(Int.mul_ediv_cancel' (B.row_dvd ha B.row₂_dir)).symm,
    (Int.mul_ediv_cancel' (B.row_dvd B.row₁_dir ha)).symm⟩

theorem pull_coords [Fact p.Prime] {a : Point} (ha : det (red p a) B.dir = 0) :
    B.pull (B.coords a) = a := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd := B.determinant
  obtain ⟨h₁,h₂⟩ := B.coord_eq ha
  simp only [det,row₁,row₂] at hd h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ hp
    simp only [pull,dot]
    linear_combination -B.b.1*h₁ - B.b.2*h₂ + a.1*hd
  · apply mul_left_cancel₀ hp
    simp only [pull,dot]
    linear_combination -B.c.1*h₁ - B.c.2*h₂ + a.2*hd

theorem coord_bound [Fact p.Prime] {a : Point} {M : ℝ} (hf : B.Fits M)
    (ha : det (red p a) B.dir = 0) (hs : size a ≤ M) :
    size (B.coords a) ≤ 2*M*M/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨h₁,h₂⟩ := B.coord_eq ha
  have ha₁ := det_bound hs hf.row₂
  have ha₂ := det_bound hf.row₁ hs
  rw [h₁,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp] at ha₁
  rw [h₂,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp] at ha₂
  rw [le_div_iff₀ hp, mul_comm, size, mul_max_of_nonneg _ _ hp.le]
  exact max_le ha₁ ha₂

theorem row_transfer [Fact p.Prime] {C : Frame p} (h : det B.dir C.dir = 0)
    {a : Point} (ha : det (red p a) C.dir = 0) : det (red p a) B.dir = 0 := by
  obtain ⟨t,ht⟩ := proportional C.dir_ne
    (show det C.dir B.dir = 0 by rw [det_swap,h,neg_zero])
  rw [ht,det_swap,det_multiple,det_swap,ha]
  simp

def code (C : Frame p) : Point × Point := (B.coords C.row₁,B.coords C.row₂)

theorem code_inj [Fact p.Prime] {C E : Frame p}
    (hc : det B.dir C.dir = 0) (he : det B.dir E.dir = 0) (h : B.code C = B.code E) :
    C = E := by
  have h₁ : C.row₁ = E.row₁ := by
    rw [← B.pull_coords (B.row_transfer hc C.row₁_dir),
      ← B.pull_coords (B.row_transfer he E.row₁_dir)]
    exact congrArg B.pull (congrArg Prod.fst h)
  have h₂ : C.row₂ = E.row₂ := by
    rw [← B.pull_coords (B.row_transfer hc C.row₂_dir),
      ← B.pull_coords (B.row_transfer he E.row₂_dir)]
    exact congrArg B.pull (congrArg Prod.snd h)
  have hb : C.b = E.b := Prod.ext (by have e := congrArg Prod.fst h₁; exact e) (by have e := congrArg Prod.fst h₂; exact e)
  have hd : C.c = E.c := Prod.ext (by have e := congrArg Prod.snd h₁; exact e) (by have e := congrArg Prod.snd h₂; exact e)
  cases C; cases E
  congr

theorem code_mem [Fact p.Prime] {C : Frame p} {J : ℝ} (hb : B.Fits (2*J*√p))
    (hc : C.Fits (2*J*√p)) (h : det B.dir C.dir = 0) :
    B.code C ∈ square (8*J^2) ×ˢ square (8*J^2) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he : 8*J^2 = 2*(2*J*√p)*(2*J*√p)/p := by
    rw [eq_div_iff hp.ne']
    linear_combination -8 * J^2 * Real.sq_sqrt hp.le
  rw [he]
  exact mem_product.mpr ⟨size_le.mp (B.coord_bound hb (B.row_transfer h C.row₁_dir) hc.row₁),
    size_le.mp (B.coord_bound hb (B.row_transfer h C.row₂_dir) hc.row₂)⟩

theorem parallel_count [Fact p.Prime] {J : ℝ} (hj : 1 ≤ J) {t : Finset (Frame p)}
    (hb : B.Fits (2*J*√p)) (ht : ∀ C ∈ t, C.Fits (2*J*√p)) :
    ((t.filter (fun C => det B.dir C.dir = 0)).card:ℝ) ≤ 331776*J^8 := by
  let s := t.filter (fun C => det B.dir C.dir = 0)
  let q := square (8*J^2)
  have hm : Set.MapsTo B.code ↑s ↑(q ×ˢ q) := by
    intro C hc
    exact B.code_mem hb (ht _ (mem_filter.mp hc).1) (mem_filter.mp hc).2
  have hi : Set.InjOn B.code ↑s := by
    intro C hc E he H
    exact B.code_inj (mem_filter.mp hc).2 (mem_filter.mp he).2 H
  have hcard := card_le_card_of_injOn B.code hm hi
  rw [card_product] at hcard
  have hq := square_size (show 1 ≤ 8*J^2 by nlinarith)
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul hq hq (by positivity) (by positivity)).trans_eq (by ring)

end Frame

end Plane

end
end
end Complements
end
