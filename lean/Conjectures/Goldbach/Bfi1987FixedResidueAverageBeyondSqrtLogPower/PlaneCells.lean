import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFace
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.CellError -/
section
/-! # Separating remote samples from the mass in convex boundary strips -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L δ H W : ℝ} {d h T : ℕ} {D : ℤ} {β : Residue d}
  {U : Route D β} {v : Point} {s : Finset Point} {c : Cell T}
  {F : Finset Face} {A : Point → ℂ} [NeZero T]

def sliceWeight (U : Route D β) (c : Cell T) (A : Point → ℂ) (v : Point) :=
  A v * (kernel c.2 (U.x v):ℂ)

def original (U : Route D β) (F : Finset Face) (h : ℕ) (c : Cell T)
    (A : Point → ℂ) (v : Point) : ℂ :=
  if inside F ((h:ℤ) • v) (U.atCell c v) then sliceWeight U c A v else 0

def approximate (U : Route D β) (F : Finset Face) (h : ℕ) (c : Cell T)
    (A : Point → ℂ) (v : Point) : ℂ :=
  if test F h d c v then sliceWeight U c A v else 0

def nearMass (U : Route D β) (W : ℝ) (h : ℕ) (c : Cell T) (v : Point) (f : Face) :=
  if f.close W h d c v then kernel c.2 (U.x v) else 0

theorem near_nonneg (U : Route D β) (W : ℝ) (h : ℕ) (c : Cell T) (v : Point) (f : Face) :
    0 ≤ nearMass U W h c v f := by unfold nearMass;split;exact nonneg _ _;exact le_rfl

theorem simple_error (ha : ‖A v‖ ≤ 1) :
    ‖original U F h c A v - approximate U F h c A v‖ ≤ kernel c.2 (U.x v) := by
  have hh : ‖sliceWeight U c A v‖ ≤ kernel c.2 (U.x v) := by
    rw [sliceWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg _ _)]
    exact mul_le_of_le_one_left (nonneg _ _) ha
  unfold original approximate
  split_ifs <;> simp only [sub_self,norm_zero,sub_zero,zero_sub,norm_neg] <;>
    first | exact hh | exact nonneg _ _

variable [NeZero d]

theorem cell_error (hv : primitive v) (hl : 0 < L) (hlv : L ≤ size v) (hs : size v ≤ S)
    (hf : ∀ f ∈ F, Face.low H f) (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (ha : ‖A v‖ ≤ 1) :
    ‖original U F h c A v - approximate U F h c A v‖ ≤
      1/((T:ℝ)^2*δ^2) + ∑ f ∈ F, nearMass U W h c v f := by
  have hn := sum_nonneg (s := F) (fun f _ => near_nonneg U W h c v f)
  rcases le_total δ |residual c.2 (U.x v)| with he|he
  · exact (simple_error ha).trans ((distant _ _ hd he).trans (le_add_of_nonneg_right hn))
  by_cases hh : ∀ f ∈ F, ¬ f.close W h d c v
  · have hi := unchanged hv hl hlv hs hf he hw hh
    unfold original approximate
    rw [propext hi,sub_self,norm_zero]
    exact add_nonneg (by positivity) hn
  push Not at hh
  obtain ⟨f,hf,hc⟩ := hh
  have ht := single_le_sum (f := nearMass U W h c v) (fun i _ => near_nonneg _ _ _ _ _ _) hf
  unfold nearMass at ht
  rw [ite_eq_left hc] at ht
  exact (simple_error ha).trans (ht.trans (le_add_of_nonneg_left (by positivity)))

omit [NeZero d] in
theorem approximate_sum (s : Finset Point) (F : Finset Face) (U : Route D β) (h : ℕ)
    (c : Cell T) (A : Point → ℂ) :
    ∑ v ∈ visible s, approximate U F h c A v =
    ∑ v ∈ visible (slice s F h d c), sliceWeight U c A v := by
  have he : visible (slice s F h d c) = (visible s).filter (test F h d c) := by
    ext x; simp [slice,and_assoc,and_comm,and_left_comm]
  rw [he,sum_filter]
  rfl

omit [NeZero d] in
theorem near_sum (s : Finset Point) (f : Face) (U : Route D β) (h : ℕ) (c : Cell T) (W : ℝ) :
    ∑ v ∈ visible s, nearMass U W h c v f =
    ∑ v ∈ visible (band s W h d c f), kernel c.2 (U.x v) := by
  have he : visible (band s W h d c f) = (visible s).filter (f.close W h d c) := by
    ext x; simp [band,and_assoc,and_comm,and_left_comm]
  rw [he,sum_filter]
  rfl

variable {B R : ℝ} {p : ℕ} {Q : Quad p}

def remote (S δ : ℝ) (T : ℕ) := 9*S^2*(1/((T:ℝ)^2*δ^2))

theorem error_sum (hl : 0 < L) (hs : 1 ≤ S) (hi : s ⊆ square S) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (ha : ∀ v, ‖A v‖ ≤ 1) (U : Route D β) (h : ℕ) (c : Cell T) :
    ‖(∑ v ∈ visible s, original U F h c A v) -
        ∑ v ∈ visible s, approximate U F h c A v‖ ≤
      remote S δ T + ∑ f ∈ F, ∑ v ∈ visible (band s W h d c f), kernel c.2 (U.x v) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hh (v : Point) (hx : v ∈ visible s) :=
    cell_error (U := U) (h := h) (c := c) (mem_visible.mp hx).2 hl
      (hv v (mem_visible.mp hx).1) (size_le.mpr (hi (mem_visible.mp hx).1)) hf hw hd (ha v)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  simp_rw [near_sum]
  have hc : ((visible s).card:ℝ) ≤ 9*S^2 :=
    (Nat.cast_le.mpr (card_le_card (Subset.trans (filter_subset _ _) hi))).trans (square_size hs)
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.CompatibleAverage -/
section
/-! # Averaging compatible residues before taking the constant term -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {d p h : ℕ} {D : ℤ} {β : Residue d} {g : Residue d → Residue d → ℂ}
  {v : Point} {Q : Quad p}

def allowed [NeZero d] (D : ℤ) (a : Residue d) : Finset (Residue d) :=
  univ.filter fun β => compatible D β a

def effective (D : ℤ) (g : Residue d → Residue d → ℂ) (β a : Residue d) :=
  if compatible D β a then g a β else 0

def average [NeZero d] (D : ℤ) (g : Residue d → Residue d → ℂ) (a : Residue d) : ℂ :=
  if ∃ v, primitive v ∧ red d v = a then (∑ β, effective D g β a)/(d:ℂ) else 0

def signal (Q : Quad p) (D : ℤ) (g : Residue d → Residue d → ℂ) (β : Residue d) (v : Point) :=
  effective D g β (red d v) * Q.weight v

def unit (g : Residue d → Residue d → ℂ) := ∀ a β, ‖g a β‖ ≤ 1

theorem unit.effective_le (hg : unit g) (D : ℤ) (β a : Residue d) :
    ‖effective D g β a‖ ≤ 1 := by unfold effective;split;exact hg _ _;simp

theorem unit.signal_le (hg : unit g) (Q : Quad p) (D : ℤ) (β : Residue d) (v : Point) :
    ‖signal Q D g β v‖ ≤ 1 := by
  rw [signal,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg.effective_le _ _ _)).trans (Q.bound v)

variable [NeZero d]

theorem allowed_card (hv : primitive v) (D : ℤ) :
    (allowed D (red d v)).card ≤ d := by
  obtain ⟨w,hw⟩ := hv.complete D
  let f (z : ZMod d) := shift (red d w) (red d v) z
  refine le_trans (b := (univ : Finset (ZMod d)).card) ?_ (by simp [ZMod.card])
  refine card_le_card_of_surjOn f ?_
  intro a ha
  obtain ⟨y,hy,hy'⟩ := residue_lift hv (D := D) (a := a) (mem_filter.mp ha).2
  have hw₁ : liftAt v w D 1 w := ⟨hw,Int.ModEq.refl _,Int.ModEq.refl _⟩
  have hy₁ : liftAt v w D 1 y := ⟨hy,by simp [Int.ModEq],by simp [Int.ModEq]⟩
  obtain ⟨z,rfl⟩ := lift_progression hv hw₁ hy₁
  exact ⟨z,mem_univ _,by rw [← hy'];ext <;> simp [f,shift,red]⟩

theorem unit.average_le (hg : unit g) (D : ℤ) (a : Residue d) :
    ‖average D g a‖ ≤ 1 := by
  rw [average]
  split
  · next ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast NeZero.pos d : (0:ℝ) < d)]
    simp only [effective,← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    have hc := sum_le_card_nsmul (allowed D (red d v)) (fun b => ‖g (red d v) b‖) 1
      (fun b _ => hg _ b)
    rw [nsmul_eq_mul,mul_one] at hc
    exact hc.trans (Nat.cast_le.mpr (allowed_card hv D))
  · simp

theorem signal_sum (Q : Quad p) (D : ℤ) (g : Residue d → Residue d → ℂ) (hv : primitive v) :
    ∑ β, signal Q D g β v = d * (average D g (red d v) * Q.weight v) := by
  have he : ∃ w, primitive w ∧ red d w = red d v := ⟨v,hv,rfl⟩
  simp only [signal,← sum_mul,average,ite_eq_left he,← mul_assoc]
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d:ℂ) ≠ 0)]

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.CellMain -/
section
/-! # The main term of a grid cell after summing the compatible residues -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L R Y B A K H W δ : ℝ} {M n d T h p : ℕ} {D : ℤ} {s : Finset Point}
  {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p} {β : Residue d}
  {c : Cell T} [NeZero d] [NeZero T]

def cellMain (s : Finset Point) (F : Finset Face) (Q : Quad p)
    (D : ℤ) (g : Residue d → Residue d → ℂ) (h : ℕ) (c : Cell T) (β : Residue d) :=
  (∑ v ∈ visible (slice s F h d c), signal Q D g β v) / (T:ℂ)

omit [NeZero T] in
theorem sum_main (s : Finset Point) (F : Finset Face) (Q : Quad p)
    (D : ℤ) (g : Residue d → Residue d → ℂ) (h : ℕ) (c : Cell T) :
    ∑ β, cellMain s F Q D g h c β = (d:ℂ) *
    (∑ v ∈ visible (slice s F h d c), average D g (red d v) * Q.weight v) / (T:ℂ) := by
  simp only [cellMain,← sum_div]
  rw [sum_comm,mul_sum]
  exact congrArg (· / (T:ℂ)) (sum_congr rfl fun v hv => signal_sum Q D g (mem_visible.mp hv).2)

theorem main_bound [Fact p.Prime] (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hc : 4*R*S ≤ M) (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (ht : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (D : ℤ) :
    ‖∑ β, cellMain s F Q D g h c β‖ ≤ d*budget Q S A M (n+F.card) d / T := by
  have he := hr.slice_region hf ht hm
  have hh := hv.subset (slice_subset F h d c)
  rw [sum_main,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Q.constant hq hs hc he (hh.nonzero hl) (hg.average_le D) ha) (by positivity)) (by positivity)

def cellSum (s : Finset Point) (F : Finset Face) (Q : Quad p)
    (D : ℤ) (g : Residue d → Residue d → ℂ) (h : ℕ) (c : Cell T) (β : Residue d) :=
  ∑ v ∈ visible s, original (Route.choose D β) F h c (signal Q D g β) v

def faceCost (s : Finset Point) (W B : ℝ) (h d : ℕ) (c : Cell T) (f : Face) :=
  ((band s W h d c f).card:ℝ)/T + B

theorem single_error (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (ht : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ) (β : Residue d) :
    ‖cellSum s F Q D g h c β - cellMain s F Q D g h c β‖ ≤
      remote S δ T + (∑ f ∈ F, faceCost s W B h d c f) + B := by
  let U := Route.choose D β
  let G := signal Q D g β
  let a := ∑ v ∈ visible s, approximate U F h c G v
  refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans (add_le_add ?_ ?_)
  · refine (error_sum hl hs hr.inside hv hf hw hd (hg.signal_le Q D β) U h c).trans ?_
    exact add_le_add le_rfl (sum_le_sum fun f _ => hc.boundary hb hq
      (band_filled hr.filled) ((band_subset _ _ _ _ _).trans hr.inside)
      (hv.subset (band_subset _ _ _ _ _)) U c.2)
  · have hh := hr.slice_region hf ht hm
    have Hm := hc β U (effective D g β) Q.nums Q.weights _ (hg.effective_le D β)
      hq.nonzero hq.numerators Q.small hh.filled hh.inside (hv.subset (slice_subset F h d c))
    unfold a
    rw [approximate_sum]
    exact Hm.error hb c.2

theorem combined_cell [Fact p.Prime] (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (ht : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (hn : 4*R*S ≤ M)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ) :
    ‖∑ β, cellSum s F Q D g h c β‖ ≤
      d*budget Q S A M (n+F.card) d / T +
      (d:ℝ)^2 * (remote S δ T + (∑ f ∈ F, faceCost s W B h d c f) + B) := by
  refine (norm_le_norm_sub_add _ (∑ β, cellMain s F Q D g h c β)).trans ?_
  rw [← sum_sub_distrib,add_comm]
  refine add_le_add (main_bound hq hs hl hn hr hv hf ht hm hg ha D) ?_
  refine (norm_sum_le _ _).trans ?_
  have hi := sum_le_sum (s := univ) (fun β _ =>
    single_error hc hb hq hs hl hr hv hf ht hm hg hw hd β)
  simpa only [sum_const,nsmul_eq_mul,card_univ,Residue,Fintype.card_prod,ZMod.card,
    Nat.cast_mul,sq] using hi

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.StageBound -/
section
/-! # A finite bound for all cells and residues at a fixed content -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L R Y B A K H W δ P E : ℝ} {M n d T h p : ℕ} {D : ℤ} {s : Finset Point}
  {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p}

def stepCost (S δ K P E B V : ℝ) (T d J : ℕ) :=
  3*K*d*V + (d:ℝ)^2 * (3*K*T*(remote S δ T + (J+1:ℝ)*B) + J*(bandCost S P K E T/T))

theorem budget_nonneg [Fact p.Prime] (Q : Quad p) (S : ℝ) (ha : 0 < A) (M n d : ℕ) :
    0 ≤ budget Q S A M n d := by
  have hh := zero_le_one.trans (one_le_overhead M)
  have hg : 0 ≤ gowersNorm 3 (Q.f 0) := gowersNorm_nonneg 2 _
  unfold budget Quad.base
  positivity

variable [NeZero d] [NeZero T]

theorem total_face_cost (hi : s ⊆ square S) (hs : 1 ≤ S) (hb : 0 ≤ B)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P)
    (h : ℕ) (F : Finset Face) :
    ∑ c ∈ cells T K, ∑ f ∈ F, faceCost s W B h d c f ≤
      F.card * (bandCost S P K E T/T + 3*K*T*B) := by
  rw [sum_comm]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun f _ => ?_)) (nsmul_eq_mul _ _).le
  simp only [faceCost,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  exact add_le_add (div_le_div_of_nonneg_right (total_bands hi hs hp hk hu he f h)
    (by positivity)) (mul_le_mul_of_nonneg_right (cells_size hk) hb)

theorem stage_sum [Fact p.Prime] (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (hk : 1 ≤ K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (hn : 4*R*S ≤ M)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (hp : 1 ≤ P) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P) :
    ‖∑ c ∈ cells T K, ∑ β, cellSum s F Q D g h c β‖ ≤
      stepCost S δ K P E B (budget Q S A M (n+F.card) d) T d F.card := by
  have hT : (T:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have hV := budget_nonneg Q S ha M (n+F.card) d
  have ht := cells_size (T := T) hk
  have hR : 0 ≤ remote S δ T := by unfold remote; positivity
  have hsum := total_face_cost hr.inside hs hb hp hk hu he h F
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun c hct =>
    combined_cell hc hb hq hs hl hr hv hf hct hm hg ha hn hw hd)).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul]
  have hmain := mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (d:ℝ)*budget Q S A M (n+F.card) d / T)
  have herror := add_le_add (add_le_add (mul_le_mul_of_nonneg_right ht hR) hsum)
    (mul_le_mul_of_nonneg_right ht hb)
  refine (add_le_add hmain (mul_le_mul_of_nonneg_left herror (sq_nonneg _))).trans_eq ?_
  unfold stepCost
  field_simp
  ring

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FixedContent -/
section
/-! # An exact decomposition and a bound for one first-column content -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L R Y B A K H W δ P E : ℝ} {M n d T h p : ℕ} {D : ℤ} {s : Finset Point}
  {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p}
variable {N : ℝ} {β : Residue d} {v w : Point}

def pairValue (F : Finset Face) (Q : Quad p) (g : Residue d → Residue d → ℂ) (h : ℕ)
    (v w : Point) :=
  if inside F ((h:ℤ) • v) w then g (red d v) (red d w) * Q.weight v else 0

def sectionValue (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (h : ℕ) (v : Point) :=
  ∑ w ∈ square N with det v w = D, pairValue F Q g h v w

def supported (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (h : ℕ) :=
  ∀ v w, det v w = D → pairValue F Q g h v w ≠ 0 → size w ≤ N

variable [NeZero d] [NeZero T]

theorem Route.grid_fiber (U : Route D β) (T : ℕ) [NeZero T]
    (hv : primitive v) (hl : 0 < L) (hlv : L ≤ size v) (hk : 2*N/L/d ≤ K-2)
    (hs : supported N F Q D g h) :
    ∑ w ∈ fiber N D β v, pairValue F Q g h v w =
      ∑ c ∈ cells T K, original U F h c (signal Q D g β) v := by
  by_cases ha : compatible D β (red d v)
  · rw [U.grid_sum T hv hl hlv hk ha _ (fun w hD _ => hs v w hD)]
    refine sum_congr rfl fun c _ => ?_
    have he : red d (U.atCell c v) = β :=
      (column_lift_iff.mp (lift_translate (U.at_lift hv ha) _)).2
    simp only [pairValue,he,original,sliceWeight,signal,effective,ite_eq_left ha,ite_mul,zero_mul]
  have he : fiber N D β v = ∅ := by
    exact eq_empty_of_forall_notMem (fun _ hw => ha (necessary hw))
  simp [he,original,sliceWeight,signal,effective,ha]

theorem section_grid (T : ℕ) [NeZero T] (hv : primitive v) (hl : 0 < L)
    (hlv : L ≤ size v) (hk : 2*N/L/d ≤ K-2) (hs : supported N F Q D g h) :
    sectionValue N F Q D g h v =
      ∑ c ∈ cells T K, ∑ β,
        original (Route.choose D β) F h c (signal Q D g β) v := by
  rw [sectionValue,← sum_fiberwise _ (red d),sum_comm (s := cells T K)]
  refine sum_congr rfl fun β _ => ?_
  rw [filter_filter]
  exact (Route.choose D β).grid_fiber T hv hl hlv hk hs

theorem content_grid (T : ℕ) [NeZero T] (hl : 0 < L)
    (hv : separated L s) (hk : 2*N/L/d ≤ K-2) (hs : supported N F Q D g h) :
    ∑ v ∈ visible s, sectionValue N F Q D g h v =
      ∑ c ∈ cells T K, ∑ β, cellSum s F Q D g h c β := by
  rw [sum_congr rfl (fun v hx => section_grid T (mem_visible.mp hx).2 hl
    (hv v (mem_visible.mp hx).1) hk hs),sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem fixed_content [Fact p.Prime] (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (hk : 1 ≤ K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (hn : 4*R*S ≤ M)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (hp : 1 ≤ P) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P)
    (hK : 2*N/L/d ≤ K-2) (hn' : supported N F Q D g h) :
    ‖∑ v ∈ visible s, sectionValue N F Q D g h v‖ ≤
      stepCost S δ K P E B (budget Q S A M (n+F.card) d) T d F.card := by
  rw [content_grid T hl hv hK hn']
  exact stage_sum hc hb hq hs hl hr hv hf hk hm hg ha hn hw hd hp hu he

end Columns

end Plane

end
end
end Complements
end
