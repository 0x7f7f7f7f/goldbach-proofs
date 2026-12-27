import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpRead
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.SameMatrix -/
section
/-! # Coordinates shared by two representations of the same matrix -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Same (w : Setting) (a z : Duo) : Prop where
  mem : Selected w z
  eq : matrix w z = matrix w a

variable {w : Setting} {a z y : Duo}

namespace Same
variable (h : Same w a z)
include h

theorem col : B w z = B w a := (Prod.mk.inj h.eq).1
theorem col' : X z = X a := (Prod.mk.inj h.eq).2
theorem one : companion w z.1 = companion w a.1 := (Prod.mk.inj h.col).1
theorem two : companion w z.2 = companion w a.2 := (Prod.mk.inj h.col).2
theorem m : z.1.1.m = a.1.1.m := (Prod.mk.inj h.col').1
theorem m' : z.2.1.m = a.2.1.m := (Prod.mk.inj h.col').2

theorem d : minor w z = minor w a := by rw [minor,minor,h.col,h.col']

theorem swap : Same w a.swap z.swap := by
  refine ⟨h.mem.swap,?_⟩
  simp only [matrix,B,X,Prod.fst_swap,Prod.snd_swap,h.one,h.two,h.m,h.m']

theorem transfer (hy : Same w a y) : Same w y z := ⟨h.mem,h.eq.trans hy.eq.symm⟩

theorem eq_q :
    minor w a*z.1.1.q = w.a*(ratio z.2*a.1.1.m-ratio z.1*a.2.1.m) := by
  simpa only [h.d,h.m,h.m'] using h.mem.recover_q

theorem eq_Q :
    minor w a*z.1.2.p*z.1.2.q =
      w.a*(ratio z.2*companion w a.1-ratio z.1*companion w a.2) := by
  simpa only [h.d,h.one,h.two] using h.mem.recover_Q

theorem gap {p : ℤ} (hp : z.1.1.p = p) :
    ratio z.1 ∣ p*a.1.1.m-companion w a.1 := by
  rw [← hp,← h.m,← h.one];exact Linked.eliminates

end Same

theorem Selected.dot_a (h : Selected w z) : Cap w.Y 6 (dot (axisA w z) (B w z)) := by
  rw [h.axes.1]
  exact ((((h.first.cap_r.mul h.first.left.cap_p).mul h.first.right.cap_p).mul
    h.cap_d).over.mul h.first.right.cap_m)

theorem Selected.dot_b (h : Selected w z) : Cap w.Y 6 (dot (axisB w z) (B w z)) := by
  rw [h.axes.2]
  exact ((((h.last.cap_r.mul h.last.left.cap_p).mul h.first.right.cap_p).mul
    h.cap_d).over.mul h.last.right.cap_m)

def obstacle (w : Setting) (z : Duo) :=
  companion w z.1 * companion w z.2 *
    (dot (axisA w z) (B w z)*dot (axisB w z) (B w z))

theorem Selected.obstacle_ne (h : Selected w z) : obstacle w z ≠ 0 :=
  mul_ne_zero (mul_ne_zero h.first.companion_pos.ne' h.last.companion_pos.ne')
    (mul_ne_zero h.left_dot h.right_dot)

theorem Selected.cap_obstacle (h : Selected w z) : |(obstacle w z:ℝ)| ≤ w.Y^256 :=
  ((h.first.cap_b.mul h.last.cap_b).mul (h.dot_a.mul h.dot_b)).final (by decide)

theorem Selected.divides_last {A : Point} (h : Selected w z) (hp : parallel A (axisB w z)) :
    z.2.1.p ∣ companion w z.2 * dot A (B w z) := by
  have hh : parallel A.swap (axisA w z.swap) := by
    unfold parallel axisA
    rw [swap_minor]
    simp only [parallel,axisB,Tag.β,Tag.α,tag,mark,det,firstRow,lastRow,
      Prod.fst_swap,Prod.snd_swap,← h.ell] at hp ⊢
    linarith
  have hd := h.swap.divides hh
  have he : dot A.swap (B w z.swap) = dot A (B w z) := by
    simp only [B,dot,Prod.fst_swap,Prod.snd_swap];ring
  rwa [he] at hd

theorem Coupled.bad {v : Coupling} (h : Coupled w v) (hc : clash w v) :
    v.2.1.1.p ∣ obstacle w v.1 ∨ v.2.2.1.p ∣ obstacle w v.1 := by
  have hh : Same w v.1 v.2 := ⟨h.right,h.eq.symm⟩
  rcases hc with (ha|hb)|(ha|hb)
  · left
    have hu := h.right.divides ha
    rw [hh.one,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))
  · left
    have hu := h.right.divides hb
    rw [hh.one,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_left _ _))
  · right
    have hu := h.right.divides_last ha
    rw [hh.two,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_right _ _))
  · right
    have hu := h.right.divides_last hb
    rw [hh.two,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _))

end Amplification

end
end
end Complements
end

/- KloostermanComplements.RatioSpread -/
section
/-! # Spacing in the last ratio with both columns fixed -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {z y : Duo} {s : Finset Duo}

theorem Same.spacing_dvd (hz : Selected w z) (hy : Same w z y) (hr : ratio y.1 = ratio z.1) :
    minor w z ∣ (z.1.1.m.gcd (ratio z.1):ℤ)*(w.a^2*(ratio y.2 - ratio z.2)) := by
  have he := hy.eq_q
  have hh := hy.eq_Q
  rw [hr] at he hh
  have hm : minor w z ∣ z.1.1.m*(w.a*(ratio y.2 - ratio z.2)) :=
    ⟨y.1.1.q-z.1.1.q,by linear_combination hz.recover_q - he⟩
  have hb : minor w z ∣ companion w z.1*(w.a*(ratio y.2 - ratio z.2)) :=
    ⟨y.1.2.p*y.1.2.q-z.1.2.p*z.1.2.q,by linear_combination hz.recover_Q - hh⟩
  apply gcd_factor
  · convert dvd_mul_of_dvd_right hm w.a using 1
    ring
  · have hd := dvd_sub (dvd_mul_of_dvd_right hb z.1.1.q)
      (dvd_mul_of_dvd_right hm (z.1.2.q*z.1.2.p))
    convert hd using 1
    linear_combination -w.a*(ratio y.2-ratio z.2)*hz.first.second_identity

set_option maxRecDepth 6500 in
theorem Same.spacing (hz : Selected w z) (hy : Same w z y) (hr : ratio y.1 = ratio z.1)
    (hne : ratio y.2 ≠ ratio z.2) :
    w.L/(w.H^5*w.x^2) ≤ |(ratio y.2:ℝ)-ratio z.2| := by
  have hh := w.Hpos
  have hx := w.xp
  have hn := Int.gcd_pos_of_ne_zero_left (ratio z.1) hz.first.left.mpos.ne'
  have hu := real_dvd (mul_ne_zero (show (z.1.1.m.gcd (ratio z.1):ℤ) ≠ 0 by exact_mod_cast hn.ne')
    (mul_ne_zero (pow_ne_zero 2 w.ne) (sub_ne_zero.mpr hne))) (hy.spacing_dvd hz hr)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    abs_mul,Nat.abs_cast,abs_mul,abs_pow] at hu
  have ht := hz.large.le.trans (hu.trans (mul_le_mul hz.first.reduced
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) w.small 2)
      (abs_nonneg _)) (by positivity) hh.le))
  rw [div_le_iff₀ (by positivity)] at ht ⊢
  linarith

set_option maxRecDepth 6500 in
theorem ways_last_ratio {a : Duo} {r : ℤ}
    (h : ∀ i ∈ s, Same w a i ∧ ratio i.1 = r) :
    Ways s (fun z => ratio z.2) (w.x^14*w.H^5) := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 13) w.xone)
    (one_le_pow₀ (n := 5) w.HL)
  refine (separated _ (div_pos w.Lpos (show 0 < w.H^5*w.x^2 by positivity)) hr ?_ ?_).mono ?_
  · exact fun i hi => (h i hi).1.mem.last.ratio_size.trans_eq (by field_simp)
  · intro i hi j hj hn
    obtain ⟨ai,hri⟩ := h i hi
    obtain ⟨aj,hrj⟩ := h j hj
    exact (ai.transfer aj).spacing aj.mem (hri.trans hrj.symm) hn
  · exact (mul_le_mul_of_nonneg_right (show 6 ≤ w.x by linarith [w.big])
      (by positivity)).trans_eq (by ring)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.FinalPrimes -/
section
/-! # Constraining the two remaining primes on a fixed matrix -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {z y a : Duo} {s : Finset Duo}

theorem Same.raw_q (hz : Selected w z) (hy : Same w z y)
    (hr : ratio y.1 = ratio z.1) (hr' : ratio y.2 = ratio z.2) :
    y.1.1.q = z.1.1.q := by
  apply mul_left_cancel₀ hz.ne
  rw [hy.eq_q,hr,hr',hz.recover_q]

theorem Same.raw_product (hz : Selected w z) (hy : Same w z y)
    (hr : ratio y.1 = ratio z.1) (hr' : ratio y.2 = ratio z.2) :
    y.1.2.p*y.1.2.q = z.1.2.p*z.1.2.q := by
  apply mul_left_cancel₀ hz.ne
  rw [← mul_assoc,← mul_assoc,hy.eq_Q,hr,hr',hz.recover_Q]

theorem ways_common_prime (hz : Selected w z)
    (h : ∀ i ∈ s, Same w z i ∧ ratio i.1 = ratio z.1 ∧ ratio i.2 = ratio z.2) :
    Ways s (fun i => i.1.2.p) (w.x^2) := by
  refine ways_dvd w _ (mul_ne_zero hz.first.right.qpos.ne' hz.first.right.ppos.ne')
    hz.first.right.prod_size ?_
  intro i hi
  obtain ⟨hy,hr,hr'⟩ := h i hi
  rw [mul_comm,← hy.raw_product hz hr hr']
  exact dvd_mul_right _ _

set_option maxRecDepth 6500 in
theorem Same.prime_gap (hz : Selected w z) (hy : Same w z y)
    (hr : ratio y.2 = ratio z.2) (hne : y.2.1.p ≠ z.2.1.p) :
    w.L/w.H^2 ≤ |(y.2.1.p:ℝ)-z.2.1.p| := by
  apply ratio_gap hz.last hne
  have he : ratio y.2 ∣ y.2.1.p*y.2.1.m - companion w y.2 := Linked.eliminates
  rw [hr,hy.m',hy.two] at he
  rw [mul_comm,sub_mul]
  simpa only [sub_sub_sub_cancel_right] using
    dvd_sub he (Linked.eliminates (w := w) (e := z.2))

set_option maxRecDepth 6500 in
theorem ways_last_prime {r : ℤ} (h : ∀ i ∈ s, Same w a i ∧ ratio i.2 = r) :
    Ways s (fun i => i.2.1.p) (w.x*w.H^2) := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 64)
    (one_le_pow₀ (n := 2) w.HL)
  refine (separated _ (div_pos w.Lpos (pow_pos hh 2)) hr ?_ ?_).mono ?_
  · intro i hi
    have hu := (h i hi).1.mem.last.left
    rw [abs_of_pos (by exact_mod_cast hu.ppos)]
    exact hu.psize.2.trans_eq (by field_simp)
  · intro i hi j hj hn
    obtain ⟨ai,hri⟩ := h i hi
    obtain ⟨aj,hrj⟩ := h j hj
    exact (ai.transfer aj).prime_gap aj.mem (hri.trans hrj.symm) hn
  · have hb : 384 ≤ w.x := by linarith [w.big]
    rw [← mul_assoc,show (6:ℝ)*64 = 384 by norm_num]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Pinned -/
section
/-! # Recovering both links up to the two final arguments -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Pinned (w : Setting) (a z : Duo) : Prop extends Same w a z where
  base : Selected w a
  r : ratio z.1 = ratio a.1
  r' : ratio z.2 = ratio a.2
  p : z.1.1.p = a.1.1.p
  p' : z.2.1.p = a.2.1.p
  l : z.1.2.p = a.1.2.p

variable {w : Setting} {a z y : Duo} {s : Finset Duo}

namespace Pinned
variable (h : Pinned w a z)
include h

theorem swap : Pinned w a.swap z.swap :=
  ⟨h.toSame.swap,h.base.swap,h.r',h.r,h.p',h.p,h.mem.ell.symm.trans (h.l.trans h.base.ell)⟩

theorem transfer (hy : Pinned w a y) : Pinned w y z :=
  ⟨h.toSame.transfer hy.toSame,hy.mem,h.r.trans hy.r.symm,h.r'.trans hy.r'.symm,
    h.p.trans hy.p.symm,h.p'.trans hy.p'.symm,h.l.trans hy.l.symm⟩

theorem q : z.1.1.q = a.1.1.q := h.raw_q h.base h.r h.r'

theorem Q : z.1.2.q = a.1.2.q := by
  have he := h.raw_product h.base h.r h.r'
  rw [h.l] at he
  exact mul_left_cancel₀ h.base.first.right.ppos.ne' he

theorem n : z.1.1.n = a.1.1.n := by
  have he := h.mem.first.identity
  rw [h.q,h.Q,h.l,h.p,h.r] at he
  exact mul_left_cancel₀ h.base.first.rnz (he.trans h.base.first.identity.symm)

theorem link (ht : z.1.2.m = a.1.2.m) : z.1 = a.1 :=
  link_ext h.mem.first.toLinked h.base.first.toLinked
    (Prod.ext (Prod.ext h.q (Prod.ext h.Q h.l)) h.p) h.n h.m ht

theorem link_offset (hk : offset w z.1 = offset w a.1) : z.1 = a.1 := by
  have he := h.mem.first.offset_identity
  rw [h.p,h.Q,h.one,h.r,hk,← h.base.first.offset_identity] at he
  exact h.link (mul_left_cancel₀ h.base.first.left.ppos.ne'
    (sub_left_inj.mp (mul_left_cancel₀ h.base.first.rnz he)))

end Pinned

theorem tag_unique (hz : Selected w z) (hy : Selected w y) (he : matrix w y = matrix w z)
    (ht : tag w y = tag w z) : y = z := by
  simp only [tag,mark,Tag.mk.injEq,RowTag.mk.injEq] at ht
  obtain ⟨hl,⟨hp,hr,hk⟩,hp',hr',hk'⟩ := ht
  have h : Pinned w z y := ⟨⟨hy,he⟩,hz,hr,hr',hp,hp',hl⟩
  exact Prod.ext (h.link_offset hk) (h.swap.link_offset hk')

theorem ways_end (ha : Selected w a) (h : ∀ i ∈ s, Pinned w a i) :
    Ways s (fun i => i.1.2.m) (w.x^11) :=
  ways_m w (fun z : Duo => z.1.2) ha.first.right.qsize.1 (n := a.1.1.n) fun i hi =>
    ⟨(h i hi).mem.first.right,(h i hi).Q,(h i hi).mem.first.common.symm.trans (h i hi).n⟩

theorem count_pinned (ha : Selected w a) (h : ∀ i ∈ s, Pinned w a i) :
    (s.card:ℝ) ≤ w.x^22 := by
  have hm := ways_m w (fun z : Duo => z.2.2) ha.last.right.qsize.1
    (n := a.2.1.n) (s := s) fun i hi =>
    ⟨(h i hi).mem.last.right,(h i hi).swap.Q,(h i hi).mem.last.common.symm.trans (h i hi).swap.n⟩
  refine (((ways_end ha h).pair hm).finish ?_).trans_eq (by ring)
  intro i hi j hj he
  have hh := (h i hi).transfer (h j hj)
  exact Prod.ext (hh.link (Prod.mk.inj he).1) (hh.swap.link (Prod.mk.inj he).2)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Multiplicity -/
section
/-! # Counting representations with one prime constrained by a divisor -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {a : Duo} {s : Finset Duo}

set_option maxRecDepth 6500 in
theorem count_two_ratios (ha : Selected w a)
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p = a.1.1.p ∧ ratio i.1 = ratio a.1 ∧ ratio i.2 = ratio a.2) :
    (s.card:ℝ) ≤ w.x^25*w.H^2 := by
  have hx := w.xp
  have he := ways_common_prime ha (s := s) fun i hi => ⟨(h i hi).1,(h i hi).2.2⟩
  have hp := ways_last_prime (s := s) (w := w) (a := a) (r := ratio a.2)
    fun i hi => ⟨(h i hi).1,(h i hi).2.2.2⟩
  refine (price h (he.pair hp) (V := w.x^22) (by positivity) ?_).trans_eq (by ring)
  intro z hz t ht
  refine count_pinned hz.1.mem ?_
  intro i hi
  obtain ⟨⟨hi,hp,hr,hr'⟩,he⟩ := ht i hi
  exact ⟨hi.transfer hz.1,hz.1.mem,hr.trans hz.2.2.1.symm,hr'.trans hz.2.2.2.symm,
    hp.trans hz.2.1.symm,(Prod.mk.inj he).2,(Prod.mk.inj he).1⟩

set_option maxRecDepth 6500 in
theorem count_first_ratio {p r : ℤ}
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p = p ∧ ratio i.1 = r) :
    (s.card:ℝ) ≤ w.x^39*w.H^7 := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := ways_last_ratio (s := s) (w := w) (a := a) (r := r)
    fun i hi => ⟨(h i hi).1,(h i hi).2.2⟩
  refine (price h hr (V := w.x^25*w.H^2) (by positivity) ?_).trans_eq (by ring)
  intro z hz t ht
  refine count_two_ratios hz.1.mem ?_
  intro i hi
  obtain ⟨⟨hi,hp,hr⟩,hr'⟩ := ht i hi
  exact ⟨hi.transfer hz.1,hp.trans hz.2.1.symm,hr.trans hz.2.2.symm,hr'⟩

set_option maxRecDepth 6500 in
theorem count_first_prime (ha : Selected w a)
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p = a.1.1.p) :
    (s.card:ℝ) ≤ w.x^41*w.H^7 := by
  have hx := w.xp
  have hh := w.Hpos
  have hc := (ha.first.left.cap_p.over.mul ha.first.left.cap_m).weaken
    w.yone (by decide : 1+2 ≤ 4)
  have he := (hc.sub ha.first.cap_b w.Ytwo).final (by decide)
  have hr := ways_dvd w (fun z : Duo => ratio z.1) ha.first.not_equal he
    (s := s) fun i hi => (h i hi).1.gap (h i hi).2
  refine (price h hr (V := w.x^39*w.H^7) (by positivity) ?_).trans_eq (by ring)
  intro z _ t ht
  exact count_first_ratio (a := a) (p := a.1.1.p) (r := ratio z.1)
    fun i hi => ⟨(ht i hi).1.1,(ht i hi).1.2,(ht i hi).2⟩

set_option maxRecDepth 6500 in
theorem count_factor {u : ℤ} (hu : u ≠ 0) (hh : |(u:ℝ)| ≤ w.Y^256)
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p ∣ u) :
    (s.card:ℝ) ≤ w.x^43*w.H^7 := by
  have hx := w.xp
  have hp := w.Hpos
  have he := ways_dvd w (fun z : Duo => z.1.1.p) hu hh (s := s) fun i hi => (h i hi).2
  refine (price h he (V := w.x^41*w.H^7) (by positivity) ?_).trans_eq (by ring)
  intro z hz t ht
  exact count_first_prime hz.1.mem fun i hi =>
    ⟨(ht i hi).1.1.transfer hz.1,(ht i hi).2⟩

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Clashes -/
section
/-! # Bounding all cross-pair coincidences of directions -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {a : Duo}

set_option maxRecDepth 6500 in
theorem count_clashes_at (ha : Selected w a) {s : Finset Duo}
    (h : ∀ i ∈ s, Coupled w (a,i) ∧ clash w (a,i)) :
    (s.card:ℝ) ≤ w.x^44*w.H^7 := by
  have hx := w.xp
  have hh := w.Hpos
  have he (i : Duo) (hi : i ∈ s) : Same w a i :=
    ⟨(h i hi).1.right,(h i hi).1.eq.symm⟩
  let C := w.x^43*w.H^7
  refine (FreeNumerator.count_or (fun i => i.1.1.p ∣ obstacle w a) (U := C) (L := C)
    ?_ ?_).trans ?_
  · exact count_factor (a := a) ha.obstacle_ne ha.cap_obstacle
      fun i hi => ⟨he i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  · rw [← card_image_of_injective _ (Prod.swap_injective (α := Link) (β := Link))]
    refine count_factor (a := a.swap) ha.obstacle_ne ha.cap_obstacle ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact ⟨(he i hi).swap,((h i hi).1.bad (h i hi).2).resolve_left hp⟩
  · rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right w.two (by unfold C;positivity)).trans_eq (by unfold C;ring)

set_option maxRecDepth 6500 in
theorem count_clashes {s : Finset Coupling}
    (h : ∀ i ∈ s, Coupled w i ∧ clash w i) :
    (s.card:ℝ) ≤ w.Y^2*w.L^3*w.x^737 := by
  have hx := w.xp
  have hh := w.Hpos
  have hd : ((selected w).card:ℝ) ≤ w.Y^2*w.x^63*w.L^3 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (double_bound w)
  refine (FreeNumerator.count_fibers_le Prod.fst (fun i hi => mem_selected.mpr (h i hi).1.left)
    hd (L := w.x^44*w.H^7) (by positivity) ?_).trans_eq (by unfold Setting.H;ring)
  intro z hz
  let t := s.filter (fun i => i.1 = z)
  have he (i : Coupling) (hi : i ∈ t) := (mem_filter.mp hi).2
  rw [← card_image_of_injOn (s := t) (f := Prod.snd)
    (fun i hi j hj hh => Prod.ext ((he i hi).trans (he j hj).symm) hh)]
  refine count_clashes_at (mem_selected.mp hz) ?_
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [← he j hj,Prod.mk.eta]
  exact h j (mem_filter.mp hj).1

def distinct (w : Setting) := (triples w).filter fun z => ¬ clash w z
def main (w : Setting) (F : ℤ → ℂ) := ∑ e ∈ distinct w, doubled (signalC F) e

set_option maxRecDepth 6500 in
theorem third_loss (w : Setting) (F : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) :
    ‖U w F‖ ≤ w.Y^2*w.L^3*w.x^737 + ‖main w F‖ := by
  have hh (z : Duo) : ‖signalC F z‖ ≤ 1 := by
    rw [signalC,mul_comm]
    exact norm_pair (hf _) (hf _)
  refine trim (s := triples w) (u := distinct w) (filter_subset _ _) _
    (fun _ _ => norm_pair (hh _) (hh _)) (count_clashes ?_)
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  exact ⟨mem_triples.mp hz,by_contradiction fun hc => hn (mem_filter.mpr ⟨hz,hc⟩)⟩

end Amplification

end
end
end Complements
end
