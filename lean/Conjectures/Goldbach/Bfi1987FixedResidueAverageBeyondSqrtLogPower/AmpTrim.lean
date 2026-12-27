import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpGaps
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.BadRatios -/
section
/-! # The loss from short ratios and large common divisors -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {m : ℤ}

theorem Setting.upper_y (w : Setting) : w.upper ≤ w.Y^2 := by
  rw [Setting.upper,sq]
  exact mul_le_mul_of_nonneg_left (w.fits (by decide)) w.yp.le

theorem Setting.dyad_small {M : ℝ} (hb : balanced w.Y w.x M) (hm : m ∈ dyad M) :
    |(m:ℝ)| ≤ w.Y^256 := by
  rw [abs_of_pos (by exact_mod_cast w.positive hb hm)]
  exact ((w.bounds hb hm).2.trans w.upper_y).trans (pow_le_pow_right₀ w.yone (by decide))

set_option maxRecDepth 6500 in
theorem Setting.long_one (w : Setting) : 1 ≤ w.L/w.H :=
  (one_le_div w.Hpos).mpr w.Hle

set_option maxRecDepth 6500 in
theorem common_count {s : Finset ℤ} (hm : m ∈ dyad w.M)
    (h : ∀ i ∈ s, |(i:ℝ)| ≤ w.x^11*w.L ∧ w.H < (m.gcd i:ℝ)) :
    (s.card:ℝ) ≤ w.x^14*(w.L/w.H) := by
  have hx := w.xp
  have hl := w.Lpos
  have hh := w.Hpos
  have hd := ways_dvd w (fun z => (m.gcd z:ℤ)) (w.positive w.mRange hm).ne'
    (Setting.dyad_small w.mRange hm) (s := s) fun _ _ => Int.gcd_dvd_left _ _
  let R := w.x^11*(w.L/w.H)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w.xone) w.long_one
  refine (price h hd (V := 6*R) (by unfold R;positivity) ?_).trans ?_
  · intro a ha t ht
    have hg (i : ℤ) (hi : i ∈ t) : (m.gcd a:ℤ) ∣ i := by
      have hh' : (m.gcd i:ℤ) = m.gcd a := (ht i hi).2
      rw [← hh'];exact Int.gcd_dvd_right _ _
    have hu := separated (s := t) id w.Hpos hr
      (fun i hi => (ht i hi).1.1.trans_eq (by unfold R;field_simp))
      fun i hi j hj hn => ha.2.le.trans (by
        have h1 := gap_of_dvd hn (dvd_sub (hg i hi) (hg j hj))
        simpa only [Int.cast_natCast,Nat.abs_cast] using h1)
    exact hu.finish fun _ _ _ _ he => he
  · have hR : 0 ≤ R := by linarith
    calc
      _ = 6*(w.x^2*R) := by ring
      _ ≤ w.x*(w.x^2*R) := by gcongr;linarith [w.big]
      _ = _ := by unfold R;ring

set_option maxRecDepth 6500 in
theorem ways_bad_ratio {s : Finset Link} (hm : m ∈ dyad w.M)
    (h : ∀ i ∈ s, Linked w i ∧ i.1.m = m ∧ ¬ regular w i) :
    Ways s ratio (w.x^15*(w.L/w.H)) := by
  have hx := w.xp
  have hl := w.Lpos
  have hh := w.Hpos
  let t := s.image ratio
  have ha : ((t.filter (fun z : ℤ => |(z:ℝ)| < w.L/w.H)).card:ℝ) ≤ 3*(w.L/w.H) :=
    (Nat.cast_le.mpr (card_le_card (fun i hi => mem_axis.mpr (mem_filter.mp hi).2.le))).trans
      (axis_size w.long_one)
  have hb : ((t.filter (fun z : ℤ => ¬ |(z:ℝ)| < w.L/w.H)).card:ℝ) ≤ w.x^14*(w.L/w.H) := by
    refine common_count hm ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hh',hm',hc⟩ := h i hi
    refine ⟨hh'.ratio_size,lt_of_not_ge fun hg => hc ⟨le_of_not_gt he,?_⟩⟩
    rwa [hm']
  refine (FreeNumerator.count_or (fun z : ℤ => |(z:ℝ)| < w.L/w.H) ha hb).trans ?_
  calc
    _ ≤ 4*w.x^14*(w.L/w.H) := by
      rw [← add_mul]
      gcongr;linarith [one_le_pow₀ (n := 14) w.xone]
    _ ≤ w.x*w.x^14*(w.L/w.H) := by gcongr;linarith [w.big]
    _ = _ := by ring

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Shapes -/
section
/-! # Links with a prescribed pair of moduli and primes -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {e y : Link} {s : Finset Link}

def fixed (e : Link) := (e.1.q,e.2.q,e.2.p)
def shape (e : Link) := (fixed e,e.1.p)

theorem shape_eq (h : shape y = shape e) :
    y.1.q = e.1.q ∧ y.2.q = e.2.q ∧ y.2.p = e.2.p ∧ y.1.p = e.1.p := by
  simp only [shape,fixed,Prod.mk.injEq] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩

theorem same_diff (h : shape y = shape e) : productDiff y = productDiff e := by
  obtain ⟨hq,hQ,hℓ,hp⟩ := shape_eq h
  rw [productDiff,productDiff,hq,hQ,hℓ,hp]

theorem link_ext (hy : Linked w y) (he : Linked w e)
    (hu : shape y = shape e) (hn : y.1.n = e.1.n) (hm : y.1.m = e.1.m)
    (ht : y.2.m = e.2.m) : y = e := by
  obtain ⟨hq,hQ,hℓ,hp⟩ := shape_eq hu
  exact Prod.ext (Atom.ext hq hn hm hp) (Atom.ext hQ (hy.common.symm.trans (hn.trans he.common)) ht hℓ)

theorem count_ms (he : Linked w e)
    (h : ∀ i ∈ s, Linked w i ∧ shape i = shape e ∧ i.1.n = e.1.n) :
    (s.card:ℝ) ≤ w.x^22 := by
  have hm := ways_m w Prod.fst he.left.qsize.1 (n := e.1.n) (s := s)
    (fun i hi => ⟨(h i hi).1.left,(shape_eq (h i hi).2.1).1,(h i hi).2.2⟩)
  have ht := ways_m w Prod.snd he.right.qsize.1 (n := e.1.n) (s := s)
    (fun i hi => ⟨(h i hi).1.right,(shape_eq (h i hi).2.1).2.1,
      (h i hi).1.common.symm.trans (h i hi).2.2⟩)
  refine (Ways.finish (hm.pair ht) ?_).trans_eq (by ring)
  intro i hi j hj hh
  exact link_ext (h i hi).1 (h j hj).1 ((h i hi).2.1.trans (h j hj).2.1.symm)
    ((h i hi).2.2.trans (h j hj).2.2.symm) (Prod.mk.inj hh).1 (Prod.mk.inj hh).2

set_option maxRecDepth 6500 in
theorem Setting.within (w : Setting) : 128*w.Y*w.x^5*w.L ≤ w.Y^256 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  calc
    _ ≤ w.Y*w.Y*w.Y*w.Y := by
      gcongr
      · exact le_trans (by linarith [w.big]) w.xy
      · exact w.fits (by decide)
      · exact w.Lle
    _ = w.Y^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ w.yone (by decide)

theorem Admits.prod_size {a : Atom} (h : Admits w a) :
    |((a.q*a.p:ℤ):ℝ)| ≤ w.Y^256 := by
  rw [Int.cast_mul,abs_of_pos h.prod_bound.1]
  exact h.prod_bound.2.trans w.within

theorem count_shape (he : Linked w e) (hd : productDiff e ≠ 0)
    (h : ∀ i ∈ s, Linked w i ∧ shape i = shape e) :
    (s.card:ℝ) ≤ w.x^24 := by
  have hx := w.xp
  have hn := ways_dvd w (fun z : Link => z.1.n) hd (he.diff_size.trans w.within)
    (s := s) (fun i hi => by rw [← same_diff (h i hi).2];exact (h i hi).1.congr)
  refine (price h hn (V := w.x^22) (by positivity) ?_).trans_eq (by ring)
  intro i hi t ht
  exact count_ms hi.1 fun j hj => ⟨(ht j hj).1.1,(ht j hj).1.2.trans hi.2.symm,(ht j hj).2⟩

set_option maxRecDepth 6500 in
theorem count_fixed (e : Link)
    (h : ∀ i ∈ s, (Linked w i ∧ productDiff i ≠ 0) ∧ fixed i = fixed e) :
    (s.card:ℝ) ≤ w.x^25*w.L := by
  have hx := w.xp
  have hp := ways_pool (fun z : Link => z.1.p) (w := w) (s := s)
    (fun i hi => (h i hi).1.1.left.p)
  refine (price h hp (V := w.x^24) (by positivity) ?_).trans_eq (by ring)
  intro i hi t ht
  exact count_shape hi.1.1 hi.1.2 fun j hj =>
    ⟨(ht j hj).1.1.1,Prod.ext ((ht j hj).1.2.trans hi.2.symm) (ht j hj).2⟩

set_option maxRecDepth 6500 in
theorem ways_fixed (h : ∀ i ∈ s, Linked w i) :
    Ways s fixed (w.Y^2*w.x^13*w.L) := by
  have hq := ways_box (fun z : Link => z.1.q) w.qRange (s := s) fun i hi => (h i hi).left.q
  have hQ := ways_box (fun z : Link => z.2.q) w.qRange (s := s) fun i hi => (h i hi).right.q
  have hp := ways_pool (fun z : Link => z.2.p) (s := s) (w := w) fun i hi => (h i hi).right.p
  exact (hq.pair (hQ.pair hp)).mono (by unfold Setting.upper;exact le_of_eq (by ring))

set_option maxRecDepth 6500 in
theorem count_nonzero (h : ∀ i ∈ s, Linked w i ∧ productDiff i ≠ 0) :
    (s.card:ℝ) ≤ w.Y^2*w.x^38*w.L^2 := by
  have hx := w.xp
  have hl := w.Lpos
  have hf := ways_fixed (s := s) (w := w) fun i hi => (h i hi).1
  refine (price h hf (V := w.x^25*w.L) (by positivity) ?_).trans_eq (by ring)
  exact fun a _ _ ht => count_fixed a ht

set_option maxRecDepth 6500 in
theorem retained_card (w : Setting) : ((retained w).card:ℝ) ≤ w.Y^2*w.x^38*w.L^2 :=
  count_nonzero fun _ hi => ⟨(mem_retained.mp hi).toLinked,(mem_retained.mp hi).diff⟩

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Coincidences -/
section
/-! # Equal products and collisions of auxiliary primes -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link} {e y : Link}

def initial (e : Link) := (e.1.q,e.1.n,e.1.p)

set_option maxRecDepth 6500 in
theorem count_equal (h : ∀ i ∈ s, Linked w i ∧ productDiff i = 0) :
    (s.card:ℝ) ≤ w.Y^2*w.x^37*w.L := by
  have hx := w.xp
  have hq := ways_box (fun z : Link => z.1.q) w.qRange (s := s) fun i hi => (h i hi).1.left.q
  have hn := ways_box (fun z : Link => z.1.n) w.nRange (s := s) fun i hi => (h i hi).1.left.n
  have hp := ways_pool (fun z : Link => z.1.p) (s := s) (w := w) fun i hi => (h i hi).1.left.p
  have hu : Ways s initial _ := hq.pair (hn.pair hp)
  refine (price h hu (V := w.x^24) (by positivity) ?_).trans_eq (by unfold Setting.upper;ring)
  intro a ha t ht
  have aux (i : Link) (hi : i ∈ t) :
      i.1.q = a.1.q ∧ i.1.n = a.1.n ∧ i.1.p = a.1.p ∧
        i.2.q*i.2.p = a.1.q*a.1.p := by
    obtain ⟨⟨_,hd⟩,he⟩ := ht i hi
    simp only [initial,Prod.mk.injEq] at he
    exact ⟨he.1,he.2.1,he.2.2,(sub_eq_zero.mp hd).symm.trans (by rw [he.1,he.2.2])⟩
  have hQ := ways_dvd w (fun z : Link => z.2.q)
    (mul_ne_zero ha.1.left.qpos.ne' ha.1.left.ppos.ne') ha.1.left.prod_size
    (s := t) fun i hi => ⟨_,(aux i hi).2.2.2.symm⟩
  refine (price (fun i hi => And.intro (ht i hi).1.1 (aux i hi)) hQ
    (V := w.x^22) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr
  refine count_ms hb.1 ?_
  intro i hi
  obtain ⟨⟨hi,h1,h2,h3,h4⟩,he⟩ := hr i hi
  obtain ⟨hb,b1,b2,b3,b4⟩ := hb
  change i.2.q = b.2.q at he
  have hℓ := mul_left_cancel₀ hb.right.qpos.ne' (by rw [← he,h4,he,b4] :
    b.2.q*i.2.p = b.2.q*b.2.p)
  exact ⟨hi,by simp only [shape,fixed,h1,b1,he,hℓ,h3,b3],h2.trans b2.symm⟩

set_option maxRecDepth 6500 in
theorem count_collide (h : ∀ i ∈ s, (Linked w i ∧ productDiff i ≠ 0) ∧
    i.1.p ∣ i.2.q*i.2.p) : (s.card:ℝ) ≤ w.Y^2*w.x^39*w.L := by
  have hx := w.xp
  have hf := ways_fixed (s := s) (w := w) fun i hi => (h i hi).1.1
  refine (price h hf (V := w.x^26) (by positivity) ?_).trans_eq (by ring)
  intro a ha t ht
  have ha' := ha.1.1.right
  have hp := ways_dvd w (fun z : Link => z.1.p)
    (mul_ne_zero ha'.qpos.ne' ha'.ppos.ne') ha'.prod_size (s := t) fun i hi => by
      obtain ⟨⟨_,hd⟩,he⟩ := ht i hi
      simp only [fixed,Prod.mk.injEq] at he
      rwa [he.2.1,he.2.2] at hd
  refine (price ht hp (V := w.x^24) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr
  exact count_shape hb.1.1.1 hb.1.1.2 fun i hi =>
    ⟨(hr i hi).1.1.1.1,Prod.ext ((hr i hi).1.2.trans hb.2.symm) (hr i hi).2⟩

theorem Linked.symm (h : Linked w e) : Linked w e.swap := by
  refine ⟨h.right,h.left,h.common.symm,?_⟩
  have hh := h.congr
  rw [h.common] at hh
  exact dvd_sub_comm.mp hh

set_option maxRecDepth 6500 in
theorem count_touch (h : ∀ i ∈ s, Linked w i ∧ ¬ apart i) :
    (s.card:ℝ) ≤ w.Y^2*w.x^40*w.L := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have he (i : Link) (hi : i ∈ s) (hd : productDiff i ≠ 0)
      (hp : ¬ i.1.p ∣ i.2.q*i.2.p) : i.2.p ∣ i.1.q := by
    by_contra hn
    apply (h i hi).2
    exact ⟨hd,fun hh => hp (by rw [hh];exact dvd_mul_left _ _),
      fun hh => hp (dvd_mul_of_dvd_left hh _),hn⟩
  let t := s.filter (fun i => productDiff i ≠ 0)
  let C := w.Y^2*w.x^39*w.L
  have hb : (t.card:ℝ) ≤ C + C := by
    refine FreeNumerator.count_or (fun i => i.1.p ∣ i.2.q*i.2.p) ?_ ?_
    · refine count_collide ?_
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨his,hd⟩ := mem_filter.mp hi
      exact ⟨⟨(h i his).1,hd⟩,hp⟩
    · rw [← card_image_of_injective _ (Prod.swap_injective (α := Atom) (β := Atom))]
      refine count_collide ?_
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      obtain ⟨hjs,hd⟩ := mem_filter.mp hj
      exact ⟨⟨(h j hjs).1.symm,sub_ne_zero.mpr (sub_ne_zero.mp hd).symm⟩,
        dvd_mul_of_dvd_left (he j hjs hd hp) _⟩
  have ha : ((s.filter (fun i => productDiff i = 0)).card:ℝ) ≤ C := by
    refine (count_equal (w := w) ?_).trans ?_
    · exact fun i hi => ⟨(h i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    · unfold C
      gcongr <;> first | exact w.xone | norm_num
  refine (FreeNumerator.count_or (fun i => productDiff i = 0) ha hb).trans ?_
  calc
    _ = 3*C := by ring
    _ ≤ w.x*C := by unfold C;gcongr;linarith [w.big]
    _ = _ := by unfold C;ring

end Amplification

end
end
end Complements
end

/- KloostermanComplements.RemainingPrime -/
section
/-! # Fixing the ratio determines the first prime modulo the second -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link} {e y : Link}

structure Over (w : Setting) (e y : Link) : Prop extends Linked w y where
  q : y.1.q = e.1.q
  m : y.1.m = e.1.m
  n : y.1.n = e.1.n
  ell : y.2.p = e.2.p
  r : ratio y = ratio e

theorem Over.eq (h : Over w e y) :
    ratio e*e.1.n = e.1.q*y.1.p-y.2.q*e.2.p := by
  simpa only [h.q,h.n,h.ell,h.r] using h.identity

set_option maxRecDepth 6500 in
theorem ways_prime (he : Linked w e) (ha : apart e)
    (h : ∀ i ∈ s, Over w e i) :
    Ways s (fun z => z.1.p) w.x := by
  refine (separated _ w.Lpos (R := 64) (by norm_num) ?_ ?_).mono (by linarith [w.big])
  · intro i hi
    have hu := (h i hi).left
    rw [abs_of_pos (by exact_mod_cast hu.ppos)]
    exact hu.psize.2
  · intro i hi j hj hn
    have hc := he.right.prime.coprime_iff_not_dvd.mpr ha.2.2.2
    have hd : e.2.p ∣ i.1.p-j.1.p := by
      apply hc.dvd_of_dvd_mul_left
      refine ⟨i.2.q-j.2.q,?_⟩
      linarith [(h i hi).eq,(h j hj).eq]
    exact (he.right.psize.1.le.trans (le_abs_self _)).trans (gap_of_dvd hn hd)

theorem count_over (he : Linked w e) (ha : apart e) (h : ∀ i ∈ s, Over w e i) :
    (s.card:ℝ) ≤ w.x^12 := by
  have hx := w.xp
  refine (price h (ways_prime he ha h) (V := w.x^11) (by positivity) ?_).trans_eq (by ring)
  intro a ha t ht
  have hQ (i : Link) (hi : i ∈ t) : i.2.q = a.2.q := by
    have heq : i.1.p = a.1.p := (ht i hi).2
    have hj := (ht i hi).1.eq
    rw [heq] at hj
    exact mul_right_cancel₀ he.right.ppos.ne' (by linarith [ha.eq])
  have hu := ways_m w Prod.snd ha.right.qsize.1 (s := t) (n := e.1.n)
    fun i hi => ⟨(ht i hi).1.right,hQ i hi,(ht i hi).1.common.symm.trans (ht i hi).1.n⟩
  apply hu.finish
  intro i hi j hj heq
  obtain ⟨ai,hpi⟩ := ht i hi
  obtain ⟨aj,hpj⟩ := ht j hj
  exact link_ext ai.toLinked aj.toLinked
    (Prod.ext (Prod.ext (ai.q.trans aj.q.symm)
      (Prod.ext ((hQ i hi).trans (hQ j hj).symm) (ai.ell.trans aj.ell.symm)))
        (hpi.trans hpj.symm))
    (ai.n.trans aj.n.symm) (ai.m.trans aj.m.symm) heq

end Amplification

end
end
end Complements
end

/- KloostermanComplements.TrimLinks -/
section
/-! # Controlling all the terms deleted before the second square -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link}

set_option maxRecDepth 6500 in
theorem count_irregular (h : ∀ i ∈ s, Linked w i ∧ apart i ∧ ¬ regular w i) :
    (s.card:ℝ) ≤ w.Y^2*w.x^51*w.L^2/w.H := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := w.Hpos
  have hq := ways_box (fun z : Link => z.1.q) w.qRange (s := s) fun i hi => (h i hi).1.left.q
  have hm := ways_box (fun z : Link => z.1.m) w.mRange (s := s) fun i hi => (h i hi).1.left.m
  have hp := ways_pool (fun z : Link => z.2.p) (s := s) (w := w) fun i hi => (h i hi).1.right.p
  refine (price h (hq.pair (hm.pair hp)) (V := w.x^38*(w.L/w.H))
    (by positivity) ?_).trans_eq (by unfold Setting.upper;ring)
  intro a ha t ht
  simp only [Prod.mk.injEq] at ht
  have hn := ways_n w Prod.fst ha.1.left.qsize.1 (s := t) (m := a.1.m)
    fun i hi => ⟨(ht i hi).1.1.left,(ht i hi).2.1,(ht i hi).2.2.1⟩
  have hr := ways_bad_ratio ha.1.left.m (s := t)
    fun i hi => ⟨(ht i hi).1.1,(ht i hi).2.2.1,(ht i hi).1.2.2⟩
  refine (price ht (hn.pair hr) (V := w.x^12) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr'
  refine count_over hb.1.1 hb.1.2.1 ?_
  intro i hi
  obtain ⟨⟨⟨hi,_⟩,hq,hm,hl'⟩,he⟩ := hr' i hi
  exact ⟨hi,hq.trans hb.2.1.symm,hm.trans hb.2.2.1.symm,(Prod.mk.inj he).1,
    hl'.trans hb.2.2.2.symm,(Prod.mk.inj he).2⟩

set_option maxRecDepth 6500 in
theorem link_loss (w : Setting) :
    (((links w \ retained w).card):ℝ) ≤ w.Y^2*w.L^2/w.x^38 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := w.Hpos
  have hb (i : Link) (hi : i ∈ links w \ retained w) :
      Linked w i ∧ ¬ (apart i ∧ regular w i) := by
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact ⟨mem_links.mp hi,fun he => hj (mem_filter.mpr ⟨hi,he⟩)⟩
  have he := FreeNumerator.count_or (s := links w \ retained w) apart
    (count_irregular (w := w) (fun i hi => by
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      exact ⟨(hb i hi).1,ha,fun hr => (hb i hi).2 ⟨ha,hr⟩⟩))
    (count_touch (w := w) fun i hi =>
      ⟨(hb i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  have hc : w.Y^2*w.x^40*w.L ≤ w.Y^2*w.x^51*w.L^2/w.H := by
    rw [le_div_iff₀ hh]
    calc
      _ = w.Y^2*w.x^40*(w.L*w.H) := by ring
      _ ≤ w.Y^2*w.x^51*(w.L*w.L) := by
        have h1 := w.Hle
        have h2 := w.mono (by decide : 40 ≤ 51)
        gcongr
      _ = _ := by ring
  refine he.trans ((add_le_add le_rfl hc).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right w.two (by positivity)).trans_eq (by unfold Setting.H;field_simp)

theorem norm_pair {z y : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖z*conj y‖ ≤ 1 := by
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_mul hz hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def W (w : Setting) (F γ : ℤ → ℂ) := ∑ e ∈ retained w, doubled (signalA F γ) e

set_option maxRecDepth 6500 in
theorem square_one (w : Setting) (F ξ : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) (hx : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
      (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ)^2 ≤
        w.Y^2*w.x^13*(w.Y^2*w.L^2/w.x^38 + ‖W w F γ‖) := by
  obtain ⟨γ,hg,he⟩ := first_square w F ξ hx
  refine ⟨γ,hg,he.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sq_nonneg _) (pow_nonneg w.xp.le _)))⟩
  have hh (a : Atom) : ‖signalA F γ a‖ ≤ 1 := by
    rw [signalA,norm_mul]
    exact (mul_le_mul (hg _) (hf _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact trim (filter_subset _ _) _ (fun _ _ => norm_pair (hh _) (hh _)) (link_loss w)

end Amplification

end
end
end Complements
end
