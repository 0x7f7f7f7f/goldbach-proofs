import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneGroup
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneShift
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.ExtendedWeight -/
section
/-! # The common primitive mask in the extended square -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d r : ℕ}

namespace Data
variable (F : Data d r) [NeZero d] [Fact p.Prime]

def mask (p : ℕ) (x : Point) :=
  if primitive x then common p d F.k F.w x else 0

def signal (a b : ℤ) (s : Finset Point) (B : Frame p) (x : Point) :=
  if B.apply x ∈ s then F.main a b B x else 0

omit [NeZero d] [Fact p.Prime] in
theorem mask_bound (x : Point) : ‖F.mask p x‖ ≤ 1 := by
  unfold mask
  split <;> simp [common_norm]

theorem signal_bound (a b : ℤ) (s : Finset Point) (B : Frame p) (x : Point) :
    ‖F.signal a b s B x‖ ≤ 1 := by
  unfold signal
  split
  · exact F.main_bound _ _ _ _
  · simp

theorem signal_eq (a b : ℤ) {s : Finset Point} {B : Frame p} {x : Point}
    (h : B.apply x ∈ s) (hx : primitive (B.apply x)) :
    F.mask p x * F.signal a b s B x = common p d F.k F.w x * F.main a b B x := by
  rw [mask,ite_eq_left (B.primitive_of_apply hx),signal,ite_eq_left h]

theorem signal_zero (a b : ℤ) {s : Finset Point} {B : Frame p} {x : Point}
    (h : ¬ (B.apply x ∈ s ∧ primitive (B.apply x))) :
    F.mask p x * F.signal a b s B x = 0 := by
  by_cases hs : B.apply x ∈ s
  · by_cases hx : primitive x
    · have hp : project B.dir x = 0 := by
        by_contra he
        exact h ⟨hs,B.apply_primitive hx he⟩
      simp [signal,main,Frame.twist,hp]
    simp [mask,hx]
  simp [signal,hs]

theorem extend (a b : ℤ) (s : Finset Point) (B : Frame p) (L : ℝ) :
    ∑ x ∈ B.inputs L s, common p d F.k F.w x * F.main a b B x =
      ∑ x ∈ square L, F.mask p x * F.signal a b s B x := by
  trans ∑ x ∈ B.inputs L s, F.mask p x * F.signal a b s B x
  · exact sum_congr rfl fun x hx =>
      (F.signal_eq _ _ (B.mem_inputs.mp hx).2.1 (B.mem_inputs.mp hx).2.2).symm
  refine sum_subset (fun x hx => (B.mem_inputs.mp hx).1) fun x hx hn => ?_
  exact F.signal_zero _ _ fun h => hn (B.mem_inputs.mpr ⟨hx,h⟩)

theorem one_line {a b : ℤ} {T J S L : ℝ} {s : Finset Point}
    (he : a*d + b*p = (1:ℤ)) (ht : 0 < T)
    (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs : s ⊆ square S) (hS : (p:ℝ) ≤ S)
    (hl : 2*(2*J*√p)*S/p ≤ L) {B : Frame p} (hf : B.Fits (2*J*√p)) :
    ‖(∑ v ∈ B.points s, F.term v) -
      ∑ x ∈ square L, F.mask p x * F.signal a b s B x‖ ≤ 36*S^2/p * F.error J T := by
  rw [← F.extend,B.pull_sum hs hf hl,← sum_sub_distrib]
  refine (bounded_sum _ _ (F.error J T) fun x hx => ?_).trans
    (mul_le_mul_of_nonneg_right (B.count_inputs hs hf hl hS) (F.error_nonneg _ _))
  have hv := (B.mem_inputs.mp hx).2
  exact F.compare he hv.2 hf (ho _ (mem_visible.mpr hv)) ht

def groupError (W S T : ℝ) :=
  20736 * π * |((F.k*F.D:ℤ):ℝ)| * W^2*S^2/T^2

theorem compare_band {a b : ℤ} {T J S L W : ℝ} {s : Finset Point} {t : Finset (Frame p)}
    (he : a*d + b*p = (1:ℤ)) (ht : 0 < T)
    (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs : s ⊆ square S) (hS : (p:ℝ) ≤ S)
    (hl : 2*(2*J*√p)*S/p ≤ L) (hj : 0 < J) (hf : Frame.Band t F.l W J) :
    ‖(∑ B ∈ t, ∑ v ∈ B.points s, F.term v) -
      ∑ x ∈ square L, F.mask p x * ∑ B ∈ t, F.signal a b s B x‖ ≤ F.groupError W S T := by
  simp_rw [mul_sum]
  rw [sum_comm (s := square L),← sum_sub_distrib]
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hn := F.error_nonneg J T
  refine (bounded_sum _ _ (36*S^2/p * F.error J T) fun B hb =>
    F.one_line he ht ho hs hS hl (hf.fits B hb)).trans ?_
  refine (mul_le_mul_of_nonneg_right hf.card (by positivity)).trans_eq ?_
  unfold groupError error
  field_simp
  ring

end Data

end Plane

end
end
end Complements
end

/- KloostermanComplements.PairedSignals -/
section
/-! # Pairing the finite phases on the intersection of two pulled domains -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d r : ℕ}

namespace Data
variable (F : Data d r) [NeZero d] [Fact p.Prime]

def mirrored (i : Fin r) (z : ℤ) := star (F.f i z)

omit [NeZero d] in
theorem mirrored_small : small F.mirrored := by
  intro i z
  rw [mirrored,norm_star]
  exact F.hf _ _

omit [NeZero d] [Fact p.Prime] in
theorem mirrored_factor (B : Frame p) (x : Point) :
    factor (F.rows B) F.mirrored x = star (factor (F.rows B) F.f x) := by
  simp [factor,mirrored,star_prod]

def multiplier (b : ℤ) (B C : Frame p) (v : Residue d) :=
  F.periodic b B v * star (F.periodic b C v)

omit [Fact p.Prime] in
theorem multiplier_bound (b : ℤ) (B C : Frame p) (v : Residue d) :
    ‖F.multiplier b B C v‖ ≤ 1 := by
  rw [multiplier,norm_mul,norm_star]
  exact unit_mul (F.periodic_bound _ _ _) (norm_nonneg _) (F.periodic_bound _ _ _)

def coefficient (a : ℤ) (B C : Frame p) :=
  ((F.k*a:ℤ):ZMod p) * (F.D:ZMod p) * det B.dir C.dir

omit [NeZero d] in
theorem coefficient_ne {a b : ℤ} (he : a*d + b*p = (1:ℤ))
    (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0) {B C : Frame p} (hn : det B.dir C.dir ≠ 0) :
    F.coefficient a B C ≠ 0 := by
  have ha : (a:ZMod p) ≠ 0 := by
    have H := congrArg (Int.cast (R := ZMod p)) he
    intro hz
    simp [hz] at H
  rw [coefficient,Int.cast_mul,mul_right_comm (F.k:ZMod p),← Int.cast_mul]
  exact mul_ne_zero (mul_ne_zero hk ha) hn

theorem signal_pair (a b : ℤ) (s : Finset Point) (B C : Frame p) {x : Point}
    (hb : B.apply x ∈ s) (hc : C.apply x ∈ s) :
    F.signal a b s B x * star (F.signal a b s C x) =
    pairTerm B.dir C.dir (F.rows B) (F.rows C) F.f F.mirrored
      (F.multiplier b B C) ZMod.stdAddChar (F.coefficient a B C) x := by
  rw [signal,signal,ite_eq_left hb,ite_eq_left hc,main,main,pairTerm,multiplier,
    F.mirrored_factor,coefficient,← B.twist_pair F.coherent _ C]
  simp only [star_mul]
  ring

theorem paired_cross (a b : ℤ) (s : Finset Point) (B C : Frame p) (L : ℝ) :
    cross (square L) (F.signal a b s) B C =
      ∑ x ∈ B.domain L s ∩ C.domain L s,
        pairTerm B.dir C.dir (F.rows B) (F.rows C) F.f F.mirrored
          (F.multiplier b B C) ZMod.stdAddChar (F.coefficient a B C) x := by
  let t := B.domain L s ∩ C.domain L s
  trans ∑ x ∈ t, F.signal a b s B x * star (F.signal a b s C x)
  · symm
    refine sum_subset (show t ⊆ square L from fun _ h => B.domain_sub _ _ (mem_inter.mp h).1)
      fun x hx hn => ?_
    by_cases h : B.apply x ∈ s
    · have h' : C.apply x ∉ s := fun g =>
        hn (mem_inter.mpr ⟨B.mem_domain.mpr ⟨hx,h⟩,C.mem_domain.mpr ⟨hx,g⟩⟩)
      simp [signal,h']
    simp [signal,h]
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨hb,hc⟩ := mem_inter.mp hx
    exact F.signal_pair _ _ _ _ _ (B.mem_domain.mp hb).2 (C.mem_domain.mp hc).2

theorem crossed_trivial (a b : ℤ) (s : Finset Point) (B C : Frame p)
    {L : ℝ} (hl : 1 ≤ L) :
    ‖cross (square L) (F.signal a b s) B C‖ ≤ 9*L^2 := by
  refine (bounded_sum _ _ 1 fun x _ => ?_).trans (by rw [mul_one]; exact square_size hl)
  rw [norm_mul,norm_star]
  exact unit_mul (F.signal_bound _ _ _ _ _) (norm_nonneg _) (F.signal_bound _ _ _ _ _)

theorem crossed_distinct {a b : ℤ} {s : Finset Point} {B C : Frame p}
    {L M U : ℝ} (he : a*d + b*p = (1:ℤ)) (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hl : 1 ≤ L) (hu : ∀ i, size (F.l i) ≤ U)
    (hB : B.Fits M) (hC : C.Fits M) (hb : B.unblocked F.l) (hc : C.unblocked F.l)
    (hn : det B.dir C.dir ≠ 0) :
    ‖cross (square L) (F.signal a b s) B C‖ ≤
      9*L^2*cubeBound p r + 24*r*L*p*d*(2*U*M) := by
  have hn' : det C.dir B.dir ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr hn
  rw [F.paired_cross]
  exact interlaced_sum hr hd (B.aligned hn hb) (C.aligned hn' hc)
    F.hf F.mirrored_small (F.multiplier_bound b B C) (ZMod.isPrimitive_stdAddChar p)
    (F.coefficient_ne he hk hn) ((B.domain_filled hs L).inter (C.domain_filled hs L))
    (fun _ hx => B.domain_sub _ _ (mem_inter.mp hx).1) hl
    (fun i => size_le.mp (hB.pull (hu i))) (fun i => size_le.mp (hC.pull (hu i)))

end Data

end Plane

end
end
end Complements
end

/- KloostermanComplements.BandTotal -/
section
/-! # A finite estimate for one group, including the error of the real phase -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d r : ℕ} {S J V W L U T : ℝ} {a b : ℤ}

def radius (p : ℕ) (J S : ℝ) := 4*J*S/√p

theorem radius_eq [NeZero p] (J S : ℝ) :
    2*(2*J*√p)*S/p = radius p J S := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold radius
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

theorem radius_large [NeZero p] (hj : 1 ≤ J) (hs : (p:ℝ) ≤ S) :
    1 ≤ radius p J S := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (NeZero.one_le : 1 ≤ p)
  have he : √p ≤ (p:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  rw [radius,le_div_iff₀ (by positivity),one_mul]
  exact (he.trans hs).trans (le_mul_of_one_le_left (by linarith) (by linarith))

/-- The factor 2 U M in the displacement cancels the scale J in the radius. -/
theorem square_bound [NeZero p] (hs : 0 < S)
    (hv : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2) :
    9*(radius p J S)^2*cubeBound p r +
      24*r*(radius p J S)*p*d*(2*U*(2*J*√p)) ≤ ((radius p J S)*V)^2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  unfold radius
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  ring

def parallelTerm (p : ℕ) (W J S : ℝ) := 248832*W*J^5*S^2/√p

def nonparallelTerm (W S V : ℝ) := 432*W^2*S^2*V

theorem extract_bound [NeZero p] {x : ℝ}
    (hw : 0 ≤ W) (hj : 0 < J) (hv : 0 ≤ V)
    (hx : x^2 ≤ 9*(radius p J S)^2 * ((9*W^2*p/J^2) *
        (331776*J^8*(9*(radius p J S)^2) + (9*W^2*p/J^2)*((radius p J S)*V)^2))) :
    x ≤ parallelTerm p W J S + nonparallelTerm W S V := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ha : 0 ≤ parallelTerm p W J S := by unfold parallelTerm; positivity
  have hb : 0 ≤ nonparallelTerm W S V := by unfold nonparallelTerm; positivity
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  refine hx.trans (le_trans (le_of_eq ?_)
    (show (parallelTerm p W J S)^2 + (nonparallelTerm W S V)^2 ≤ _ by
      rw [add_sq]; linarith [mul_nonneg ha hb]))
  unfold parallelTerm nonparallelTerm radius
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  rw [show (√(p:ℝ))^4 = (p:ℝ)^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hp.le]]
  ring

namespace Data

variable [NeZero d] [Fact p.Prime] (F : Data d r) {s : Finset Point} {t : Finset (Frame p)}

theorem completed_bound (he : a*d + b*p = (1:ℤ)) (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hS : (p:ℝ) ≤ S) (hu : ∀ i, size (F.l i) ≤ U)
    (hw : 0 ≤ W) (hj : 1 ≤ J) (hf : Frame.Band t F.l W J)
    (hv : 0 ≤ V) (hv' : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2) :
    ‖∑ x ∈ square (radius p J S), F.mask p x * ∑ B ∈ t, F.signal a b s B x‖ ≤
      parallelTerm p W J S + nonparallelTerm W S V := by
  let L := radius p J S
  have hl : 1 ≤ L := radius_large hj hS
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hj' : 0 < J := by linarith
  apply extract_bound hw hj' hv
  have H := summed_cross (M := 331776*J^8) (square L) t (F.signal a b s) (F.mask p)
    (fun _ => F.mask_bound _) (fun B C => det B.dir C.dir = 0)
    (sq_nonneg (L*V)) (show 0 ≤ 9*L^2 by positivity)
    (fun B hb => B.parallel_count hj (hf.fits B hb) hf.fits)
    (fun B _ C _ => F.crossed_trivial _ _ _ B C hl)
    (fun B hb C hc hn => (F.crossed_distinct he hr hd hk hs hl hu (hf.fits B hb)
      (hf.fits C hc) (hf.good B hb) (hf.good C hc) hn).trans
        (square_bound (hp.trans_le hS) hv'))
  refine H.trans (mul_le_mul (square_size hl) ?_ (by positivity) (by positivity))
  exact mul_le_mul hf.card (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf.card (sq_nonneg _)))
    (by positivity) (by positivity)

theorem band_bound (he : a*d + b*p = (1:ℤ)) (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hS : (p:ℝ) ≤ S) (hu : ∀ i, size (F.l i) ≤ U)
    (hw : 0 ≤ W) (hj : 1 ≤ J) (hf : Frame.Band t F.l W J)
    (hv : 0 ≤ V) (hv' : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2)
    (ht : 0 < T) (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs' : s ⊆ square S) :
    ‖∑ B ∈ t, ∑ v ∈ B.points s, F.term v‖ ≤
      F.groupError W S T + (parallelTerm p W J S + nonparallelTerm W S V) := by
  have hc := F.compare_band he ht ho hs' hS (radius_eq (p := p) J S).le
    (by linarith) hf
  have hm := F.completed_bound he hr hd hk hs hS hu hw hj hf hv hv'
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hc hm)

end Data

end Plane

end
end
end Complements
end

/- KloostermanComplements.FiniteBound -/
section
/-! # A fully explicit weighted estimate before choosing the prime -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {p d r : ℕ}

namespace Data
variable (F : Data d r) [NeZero d] [Fact p.Prime]

variable {S U T V W : ℝ} {s : Finset Point}

def envelope (p r n : ℕ) (W S T V K : ℝ) :=
  ((n:ℝ)+1) * (20736*π*K*W^2*S^2/T^2 +
    (parallelTerm p W (W^n) S + nonparallelTerm W S V)) +
    (r + 9*p/(W^n)^2)*(36*S^2/p)

/-- All constants are explicit. U controls the original coefficients, T
controls separation, S is the radius of the original box. -/
theorem finite_complement (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hS : (p:ℝ) ≤ S) (hu : ∀ i, size (F.l i) ≤ U)
    (hu' : U < (p:ℝ)) (h₀ : ∀ i, F.l i ≠ 0)
    (ht : 0 < T) (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs' : s ⊆ square S)
    (hv : 0 ≤ V) (hv' : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2)
    (hw : 1 ≤ W) (n : ℕ) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ envelope p r n W S T V |((F.k*F.D:ℤ):ℝ)| := by
  have hc : d.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (mt (ZMod.natCast_eq_zero_iff d p).mpr hd)).symm
  obtain ⟨a,b,he⟩ := hc.isCoprime
  have hl (i : Fin r) : red p (perp (F.l i)) ≠ 0 := by
    intro hz
    have hl := red_inj_at_zero
      ((size_perp _).le.trans_lt ((hu i).trans_lt hu')) hz
    exact h₀ i (by simpa [perp,Prod.ext_iff,and_comm] using hl)
  have hw' : 0 ≤ W := by linarith
  refine Frame.combine n hw hS hs' hl F.term (fun v _ => F.term_bound v) ?_
  intro J hj hJ t hf
  refine (F.band_bound he hr hd hk hs hS hu hw' hj hf hv hv' ht ho hs').trans ?_
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hJ 5) (by positivity))
      (sq_nonneg _)) (Real.sqrt_nonneg _)

end Data

end Plane

end
end
end Complements
end
