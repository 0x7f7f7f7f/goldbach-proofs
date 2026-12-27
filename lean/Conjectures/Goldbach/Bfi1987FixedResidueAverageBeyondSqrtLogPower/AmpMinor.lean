import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpTrim
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Doubles -/
section
/-! # The second Cauchy inequality and ordered pairs of retained links -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Duo := Link × Link

def doubles (w : Setting) := matching (retained w) fixed
def signalB (F : ℤ → ℂ) (e : Link) := F e.1.m * conj (F e.2.m)
def fixedWeight (γ : ℤ → ℂ) (u : ℤ × ℤ × ℤ) := γ u.1 * conj (γ u.2.1)

structure Twice (w : Setting) (z : Duo) : Prop where
  first : Good w z.1
  last : Good w z.2
  eq : fixed z.1 = fixed z.2

variable {w : Setting} {z : Duo}

@[simp] theorem mem_doubles : z ∈ doubles w ↔ Twice w z := by
  rw [doubles,mem_matching,mem_retained,mem_retained]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.first,h.last,h.eq⟩⟩

namespace Twice
variable (h : Twice w z)
include h

theorem q : z.1.1.q = z.2.1.q := (Prod.mk.inj h.eq).1
theorem Q : z.1.2.q = z.2.2.q := (Prod.mk.inj (Prod.mk.inj h.eq).2).1
theorem ell : z.1.2.p = z.2.2.p := (Prod.mk.inj (Prod.mk.inj h.eq).2).2

theorem swap : Twice w z.swap := ⟨h.last,h.first,h.eq.symm⟩

end Twice

set_option maxRecDepth 6500 in
theorem double_bound (w : Setting) :
    ((doubles w).card:ℝ) ≤ w.Y^2*w.x^63*w.L^3 := by
  have hx := w.xp
  have hl := w.Lpos
  refine (FreeNumerator.count_fibers_le Prod.fst ?_ (retained_card w)
    (L := w.x^25*w.L) (by positivity) ?_).trans_eq (by ring)
  · exact fun _ h => (mem_matching.mp h).1
  intro a _
  let u := (doubles w).filter (fun z => z.1 = a)
  have he (z : Duo) (hz : z ∈ u) : Twice w z ∧ z.1 = a :=
    ⟨mem_doubles.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have hh : (u.card:ℝ) ≤ ((u.image Prod.snd).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card_of_injOn Prod.snd (fun _ hi => mem_image_of_mem _ hi)
      (fun i hi j hj hh => Prod.ext ((he i hi).2.trans (he j hj).2.symm) hh))
  refine hh.trans (count_fixed (w := w) a ?_)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hz,ha⟩ := he z hz
  exact ⟨⟨hz.last.toLinked,hz.last.diff⟩,hz.eq.symm.trans (congrArg fixed ha)⟩

set_option maxRecDepth 6500 in
theorem second_square (w : Setting) (F γ : ℤ → ℂ) (hg : ∀ q, ‖γ q‖ ≤ 1) :
    ‖W w F γ‖^2 ≤ w.Y^2*w.x^13*w.L*‖∑ z ∈ doubles w, doubled (signalB F) z‖ := by
  have hh : W w F γ = ∑ e ∈ retained w, fixedWeight γ (fixed e)*signalB F e := by
    refine sum_congr rfl fun e _ => ?_
    simp only [fixedWeight,fixed,signalB,doubled,signalA,map_mul];ring
  rw [hh]
  have hu := ways_fixed (w := w) (s := retained w) fun _ hi => (mem_retained.mp hi).toLinked
  exact square_by fixed (fun _ hi => mem_image_of_mem _ hi) hu (fixedWeight γ)
    (fun _ => norm_pair (hg _) (hg _)) _

end Amplification

end
end
end Complements
end

/- KloostermanComplements.MinorData -/
section
/-! # Arithmetic of the two links on a common fibre -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def X (z : Duo) : Point := (z.1.1.m,z.2.1.m)
def B (w : Setting) (z : Duo) : Point := (companion w z.1,companion w z.2)
def matrix (w : Setting) (z : Duo) := (B w z,X z)
def minor (w : Setting) (z : Duo) := det (X z) (B w z)
def skew (z : Duo) := ratio z.1*z.2.1.p*z.2.2.m - ratio z.2*z.1.1.p*z.1.2.m

def strong (w : Setting) (z : Duo) :=
  w.L/w.H^4 < |(minor w z:ℝ)| ∧ skew z ≠ 0

def selected (w : Setting) := (doubles w).filter (strong w)

set_option maxRecDepth 6500 in
structure Selected (w : Setting) (z : Duo) : Prop extends Twice w z where
  large : w.L/w.H^4 < |(minor w z:ℝ)|
  independent : skew z ≠ 0

variable {w : Setting} {z : Duo}

set_option maxRecDepth 6500 in
@[simp] theorem mem_selected : z ∈ selected w ↔ Selected w z := by
  rw [selected,mem_filter,mem_doubles]
  exact ⟨fun ⟨h,hh,hi⟩ => ⟨h,hh,hi⟩,fun h => ⟨h.toTwice,h.large,h.independent⟩⟩

theorem swap_minor (w : Setting) (z : Duo) : minor w z.swap = -minor w z := by
  simp only [minor,det,X,B,Prod.fst_swap,Prod.snd_swap];ring

set_option maxRecDepth 6500 in
theorem Selected.swap (h : Selected w z) : Selected w z.swap := by
  refine ⟨h.toTwice.swap,by rw [swap_minor,Int.cast_neg,abs_neg];exact h.large,?_⟩
  exact sub_ne_zero.mpr (sub_ne_zero.mp h.independent).symm

set_option maxRecDepth 6500 in
theorem Selected.ne (h : Selected w z) : minor w z ≠ 0 := by
  exact_mod_cast abs_pos.mp ((div_pos w.Lpos (pow_pos w.Hpos 4)).trans h.large)

namespace Twice
variable (h : Twice w z)
include h

theorem column :
    z.1.1.q * companion w z.2 = z.1.2.q * z.1.2.p * z.2.1.m + w.a * ratio z.2 := by
  rw [h.q,h.Q,h.ell];exact h.last.second_identity

theorem lower_offset :
    ratio z.2*(z.2.1.p*z.2.2.m-companion w z.2) = z.1.2.q*offset w z.2 := by
  rw [h.Q];exact h.last.offset_identity

theorem recover_q :
    minor w z*z.1.1.q = w.a*(ratio z.2*z.1.1.m-ratio z.1*z.2.1.m) :=
  (recover h.first.second_identity h.column).1

theorem recover_Q :
    minor w z*z.1.2.p*z.1.2.q =
      w.a*(ratio z.2*companion w z.1-ratio z.1*companion w z.2) :=
  (recover h.first.second_identity h.column).2

end Twice

end Amplification

end
end
end Complements
end

/- KloostermanComplements.DependentRows -/
section
/-! # The cost of losing independence inside one pair of forms -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Duo} {e y : Link}

set_option maxRecDepth 6500 in
theorem count_last {V : ℝ} (hv : 0 ≤ V) (P : Duo → Prop)
    (h : ∀ z ∈ s, Twice w z ∧ P z)
    (h' : ∀ a, Good w a → ∀ t : Finset Link,
      (∀ i ∈ t, Twice w (a,i) ∧ P (a,i)) → (t.card:ℝ) ≤ V) :
    (s.card:ℝ) ≤ w.Y^2*w.x^38*w.L^2*V := by
  refine FreeNumerator.count_fibers_le Prod.fst (fun z hz => mem_retained.mpr (h z hz).1.first)
    (retained_card w) hv ?_
  intro a ha
  let t := s.filter (fun z => z.1 = a)
  have he (z : Duo) (hz : z ∈ t) := (mem_filter.mp hz).2
  rw [← card_image_of_injOn (s := t) (f := Prod.snd)
    (fun i hi j hj hh => Prod.ext ((he i hi).trans (he j hj).symm) hh)]
  refine h' a (mem_retained.mp ha) _ ?_
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  rw [← he z hz,Prod.mk.eta]
  exact h z (mem_filter.mp hz).1

set_option maxRecDepth 6500 in
theorem Good.prime_second_bound (h : Good w e) :
    |((e.1.p*e.2.m:ℤ):ℝ)| ≤ w.Y^256 := by
  rw [Int.cast_mul,abs_of_pos (mul_pos (w.Lpos.trans h.left.psize.1)
    (w.lower_pos.trans h.right.msize.1)),mul_comm]
  have hx := w.xp
  have hy := w.yp
  exact (mul_le_mul (Setting.high w.mRange h.right.m) h.left.psize.2
    (w.Lpos.trans h.left.psize.1).le (by positivity)).trans (le_trans (le_of_eq (by ring)) w.within)

theorem Twice.dependent (h : Twice w (e,y)) (hd : skew (e,y) = 0) : y.1.p ∣ e.1.p*e.2.m := by
  have hh : ratio e*y.1.p*y.2.m = ratio y*e.1.p*e.2.m := sub_eq_zero.mp hd
  rw [mul_assoc (ratio y)] at hh
  exact (h.last.left.prime.dvd_or_dvd (show y.1.p ∣ ratio y*(e.1.p*e.2.m) by
    rw [← hh];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).resolve_left h.last.coprime_prime

set_option maxRecDepth 6500 in
theorem count_dependent (h : ∀ i ∈ s, Twice w i ∧ skew i = 0) :
    (s.card:ℝ) ≤ w.Y^2*w.x^64*w.L^2 := by
  have hx := w.xp
  refine (count_last (V := w.x^26) (by positivity) (fun z => skew z = 0) h ?_).trans_eq (by ring)
  intro a ha t ht
  have hp := ways_dvd w (fun z : Link => z.1.p)
    (mul_ne_zero ha.left.ppos.ne' ha.right.mpos.ne') ha.prime_second_bound
    (s := t) (fun i hi => (ht i hi).1.dependent (ht i hi).2)
  refine (price ht hp (V := w.x^24) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr
  exact count_shape hb.1.last.toLinked hb.1.last.diff fun i hi =>
    ⟨(hr i hi).1.1.last.toLinked,Prod.ext ((hr i hi).1.1.eq.symm.trans hb.1.eq) (hr i hi).2⟩

end Amplification

end
end
end Complements
end

/- KloostermanComplements.MinorProgression -/
section
/-! # Spacing and reconstruction at a fixed value of the minor -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link} {e y j : Link}

theorem minor_step (hy : Twice w (e,y)) (hj : Twice w (e,j))
    (h : minor w (e,y) = minor w (e,j)) :
    e.1.m*(ratio y-ratio j) = ratio e*(y.1.m-j.1.m) := by
  have he := hy.recover_q
  rw [h] at he
  have ht := mul_left_cancel₀ w.ne (he.symm.trans hj.recover_q)
  dsimp only at ht
  linarith

theorem next_prime (hy : Twice w (e,y)) (hj : Twice w (e,j))
    (hr : ratio y = ratio j) (hn : y.1.n = j.1.n) : y.1.p = j.1.p := by
  have he := hy.last.identity
  change ratio y*y.1.n = y.1.q*y.1.p-y.2.q*y.2.p at he
  have hh : y.1.q = j.1.q := hy.q.symm.trans hj.q
  have hQ : y.2.q = j.2.q := hy.Q.symm.trans hj.Q
  have hl : y.2.p = j.2.p := hy.ell.symm.trans hj.ell
  rw [hr,hn,hh,hQ,hl] at he
  exact mul_left_cancel₀ hj.last.left.qpos.ne' (sub_left_inj.mp (he.symm.trans hj.last.identity))

theorem count_endpoint (hy : Twice w (e,y))
    (h : ∀ i ∈ s, Twice w (e,i) ∧ minor w (e,i) = minor w (e,y) ∧ ratio i = ratio y) :
    (s.card:ℝ) ≤ w.x^22 := by
  have hx := w.xp
  have hm (i : Link) (hi : i ∈ s) : i.1.m = y.1.m := by
    obtain ⟨hi,hd,hr⟩ := h i hi
    have hu := minor_step hi hy hd
    rw [hr,sub_self,mul_zero] at hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_left hy.first.rnz)
  have hn := ways_n w Prod.fst hy.last.left.qsize.1 (s := s) (m := y.1.m)
    fun i hi => ⟨(h i hi).1.last.left,(h i hi).1.q.symm.trans hy.q,hm i hi⟩
  refine (price h hn (V := w.x^11) (by positivity) ?_).trans_eq (by ring)
  intro a ha t ht
  have hu := ways_m w Prod.snd ha.1.last.right.qsize.1 (s := t) (n := a.1.n)
    fun i hi => ⟨(ht i hi).1.1.last.right,(ht i hi).1.1.Q.symm.trans ha.1.Q,
      (ht i hi).1.1.last.common.symm.trans (ht i hi).2⟩
  apply hu.finish
  intro i hi j hj hh
  obtain ⟨⟨ai,hdi,hri⟩,hni⟩ := ht i hi
  obtain ⟨⟨aj,hdj,hrj⟩,hnj⟩ := ht j hj
  have hrr := hri.trans hrj.symm
  have hnn := hni.trans hnj.symm
  refine link_ext ai.last.toLinked aj.last.toLinked
    (Prod.ext (ai.eq.symm.trans aj.eq) (next_prime ai aj hrr hnn)) hnn ?_ hh
  have he := minor_step ai aj (hdi.trans hdj.symm)
  rw [hrr,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hy.first.rnz)

set_option maxRecDepth 6500 in
theorem ways_next_ratio (hy : Twice w (e,y))
    (h : ∀ i ∈ s, Twice w (e,i) ∧ minor w (e,i) = minor w (e,y)) :
    Ways s ratio (w.x^12*w.H^2) := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 11) w.xone)
    (one_le_pow₀ (n := 2) w.HL)
  refine (separated ratio (div_pos w.Lpos (pow_pos w.Hpos 2)) hr ?_ ?_).mono ?_
  · exact fun i hi => (h i hi).1.last.ratio_size.trans_eq (by field_simp)
  · intro i hi j hj hn
    obtain ⟨ai,hdi⟩ := h i hi
    obtain ⟨aj,hdj⟩ := h j hj
    exact ratio_gap hy.first hn ⟨_,minor_step ai aj (hdi.trans hdj.symm)⟩
  · exact (mul_le_mul_of_nonneg_right (show 6 ≤ w.x by linarith [w.big])
      (by positivity)).trans_eq (by ring)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.TrimDoubles -/
section
/-! # Bounding all deletions after the second square -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Duo}

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1000000 in
theorem count_short_minor (h : ∀ i ∈ s, Twice w i ∧ |(minor w i:ℝ)| ≤ w.L/w.H^4) :
    (s.card:ℝ) ≤ w.Y^2*w.L^3/w.x^107 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := w.Hpos
  have hu : 1 ≤ w.L/w.H^4 := by
    rw [one_le_div (pow_pos hh _),Setting.H,Setting.L_spec,← pow_mul]
    exact w.mono (by decide)
  refine (count_last (V := (3*(w.L/w.H^4))*(w.x^12*w.H^2*w.x^22))
    (by positivity) (fun i => |(minor w i:ℝ)| ≤ w.L/w.H^4) h ?_).trans ?_
  · intro a _ t ht
    have hd := ways (fun y : Link => minor w (a,y)) (axis_size hu) (s := t)
      fun i hi => mem_axis.mpr (ht i hi).2
    refine price ht hd (by positivity) ?_
    intro b hb r hr
    have hi (i : Link) (h : i ∈ r) := And.intro (hr i h).1.1 (hr i h).2
    refine price hi (ways_next_ratio hb.1 hi) (by positivity) ?_
    intro c hc u hc'
    exact count_endpoint hc.1 fun j hj => ⟨(hc' j hj).1.1,
      (hc' j hj).1.2.trans hc.2.symm,(hc' j hj).2⟩
  · have h3 : 3 ≤ w.x := by linarith [w.big]
    calc
      _ ≤ w.Y^2*w.x^38*w.L^2*(w.x*(w.L/w.H^4)*(w.x^12*w.H^2*w.x^22)) := by gcongr
      _ = _ := by unfold Setting.H;field_simp

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1000000 in
theorem double_loss (w : Setting) :
    (((doubles w \ selected w).card):ℝ) ≤ w.Y^2*w.L^3/w.x^106 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hu (z : Duo) (hz : z ∈ doubles w \ selected w) : Twice w z ∧ ¬ strong w z := by
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    exact ⟨mem_doubles.mp hz,fun h => hn (mem_filter.mpr ⟨hz,h⟩)⟩
  have he := FreeNumerator.count_or (s := doubles w \ selected w) (fun z => skew z = 0)
    (count_dependent (w := w) fun z hz => ⟨(hu _ (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    (count_short_minor (w := w) fun z hz => by
      obtain ⟨hz,hn⟩ := mem_filter.mp hz
      exact ⟨(hu _ hz).1,le_of_not_gt fun h => (hu _ hz).2 ⟨h,hn⟩⟩)
  have hc : w.Y^2*w.x^64*w.L^2 ≤ w.Y^2*w.L^3/w.x^107 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = w.Y^2*w.L^2*w.x^171 := by ring
      _ ≤ w.Y^2*w.L^2*w.L := mul_le_mul_of_nonneg_left (by rw [Setting.L_spec]; exact w.mono (by decide)) (by positivity)
      _ = _ := by ring
  refine he.trans ((add_le_add hc le_rfl).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right w.two (by positivity)).trans_eq (by field_simp)

def V (w : Setting) (F : ℤ → ℂ) := ∑ z ∈ selected w, doubled (signalB F) z

set_option maxRecDepth 6500 in
theorem square_two (w : Setting) (F γ : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) (hg : ∀ q, ‖γ q‖ ≤ 1) :
    ‖W w F γ‖^2 ≤ w.Y^2*w.x^13*w.L*(w.Y^2*w.L^3/w.x^106 + ‖V w F‖) := by
  have hx := w.xp
  have hl := w.Lpos
  refine (second_square w F γ hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hh (e : Link) : ‖signalB F e‖ ≤ 1 := norm_pair (hf _) (hf _)
  exact trim (filter_subset _ _) _ (fun _ _ => norm_pair (hh _) (hh _)) (double_loss w)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.MinorSize -/
section
/-! # The genuine minor stays within the short range -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {z : Duo}

set_option maxRecDepth 6500 in
theorem minor_term {y e : Link} (hy : Linked w y) (he : Linked w e) :
    |(ratio y:ℝ)*e.1.m| ≤ w.x^11*w.L*(2*w.Y*w.x^5) := by
  rw [abs_mul,abs_of_pos (w.lower_pos.trans he.left.msize.1)]
  exact mul_le_mul hy.ratio_size (Setting.high w.mRange he.left.m)
    (w.lower_pos.trans he.left.msize.1).le (le_trans (abs_nonneg _) hy.ratio_size)

set_option maxRecDepth 6500 in
theorem Twice.minor_size (h : Twice w z) :
    |(minor w z:ℝ)| ≤ w.x^23*w.L := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have he := congrArg (Int.cast (R := ℝ)) h.recover_q
  push_cast at he
  apply le_of_mul_le_mul_right _ (w.lower_pos.trans h.first.left.qsize.1)
  calc
    _ = |(w.a:ℝ)| * |(ratio z.2:ℝ)*z.1.1.m - (ratio z.1:ℝ)*z.2.1.m| := by
      rw [← abs_mul,← he,abs_mul,abs_of_pos (w.lower_pos.trans h.first.left.qsize.1)]
    _ ≤ w.x*(w.x^11*w.L*(2*w.Y*w.x^5) + w.x^11*w.L*(2*w.Y*w.x^5)) :=
      mul_le_mul w.small ((abs_sub _ _).trans
        (add_le_add (minor_term h.last.toLinked h.first.toLinked)
          (minor_term h.first.toLinked h.last.toLinked))) (abs_nonneg _) hx.le
    _ = 4*(w.x^22*w.L*w.lower) := by unfold Setting.lower;field_simp;ring
    _ ≤ w.x*(w.x^22*w.L*(z.1.1.q:ℝ)) := by
      have hq := h.first.left.qsize.1
      have ht := w.lower_pos
      gcongr;linarith [w.big]
    _ = _ := by ring

end Amplification

end
end
end Complements
end

/- KloostermanComplements.ThirdSquare -/
section
/-! # The third square on the two actual columns -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Coupling := Duo × Duo

def finishWeight (F : ℤ → ℂ) (v : Frame) := F v.2.1 * conj (F v.2.2)
def signalC (F : ℤ → ℂ) (z : Duo) := conj (F z.1.2.m)*F z.2.2.m
def triples (w : Setting) := matching (selected w) (matrix w)
def U (w : Setting) (F : ℤ → ℂ) := ∑ e ∈ triples w, doubled (signalC F) e

structure Coupled (w : Setting) (e : Coupling) : Prop where
  left : Selected w e.1
  right : Selected w e.2
  eq : matrix w e.1 = matrix w e.2

variable {w : Setting} {z : Duo} {e : Coupling}

@[simp] theorem mem_triples : e ∈ triples w ↔ Coupled w e := by
  rw [triples,mem_matching,mem_selected,mem_selected]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.left,h.right,h.eq⟩⟩

theorem Selected.surface (h : Selected w z) : Surface w (matrix w z) := by
  refine ⟨h.first.left.m,h.last.left.m,?_,h.minor_size,h.ne⟩
  change |(companion w z.1:ℝ)| ≤ _
  rw [abs_of_pos (by exact_mod_cast h.first.companion_pos)]
  exact h.first.companion_size.2

set_option maxRecDepth 6500 in
theorem matrix_card (w : Setting) :
    (((selected w).image (matrix w)).card:ℝ) ≤ w.Y^2*w.x^36*w.L^2 := by
  refine frame_bound (w := w) ?_
  intro m hm
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  exact (mem_selected.mp hz).surface

set_option maxRecDepth 6500 in
theorem square_three (w : Setting) (F : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) :
    ‖V w F‖^2 ≤ w.Y^2*w.x^36*w.L^2*‖U w F‖ := by
  have hh : V w F = ∑ z ∈ selected w, finishWeight F (matrix w z)*signalC F z := by
    refine sum_congr rfl fun z _ => ?_
    simp only [finishWeight,matrix,X,signalC,doubled,signalB,map_mul,starRingEnd_self_apply];ring
  rw [hh]
  exact square_by (matrix w) (fun _ hi => mem_image_of_mem _ hi) (matrix_card w)
    (finishWeight F) (fun _ => norm_pair (hf _) (hf _)) _

end Amplification

end
end
end Complements
end
