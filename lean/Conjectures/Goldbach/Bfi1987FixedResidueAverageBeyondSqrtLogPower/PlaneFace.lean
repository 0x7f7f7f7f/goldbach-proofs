import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneGrid
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneConstant
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.NonzeroMode -/
section
/-! # Simultaneous use of Proposition 2.1 for the weighted interior and the unweighted boundary -/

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

variable {S L R Y B : ℝ} {M n d T p : ℕ} {D : ℤ} {s : Finset Point}

def separated (L : ℝ) (s : Finset Point) := ∀ v ∈ s, L ≤ size v

theorem separated.subset {t : Finset Point} (h : separated L s) (ht : t ⊆ s) :
    separated L t := fun v hv => h v (ht hv)

theorem separated.nonzero (h : separated L s) (hl : 0 < L) (v : Point) (hv : v ∈ s) :
    v ≠ 0 := by
  intro he
  subst v
  simpa [size] using hl.trans_le (h _ hv)

def controls (S L R B : ℝ) (T d : ℕ) (D : ℤ) :=
  ∀ (β : Residue d) (U : Route D β) (g : Residue d → ℂ) (l : Fin 4 → Point)
    (f : Fin 4 → ℤ → ℂ) (s : Finset Point), (∀ a, ‖g a‖ ≤ 1) →
    (∀ i, l i ≠ 0) → (∀ i, size (l i) ≤ R) → small f →
    Filled s → s ⊆ square S → separated L s →
    Modes (visible s) U.x (fun v => g (red d v) * factor l f v) T B

theorem nonzero_uniform :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Y S L R : ℝ} {d T : ℕ} [NeZero d] {D : ℤ},
    1 ≤ Y → S ≤ 2*(Y^(rho 4/16)*Y) → Y/Y^(rho 4/16) ≤ L →
    R ≤ Y^(1/12:ℝ) → (d:ℝ) ≤ Y^(1/12:ℝ) → D ≠ 0 →
    (T:ℝ)*|(D:ℝ)| ≤ Y^(2-5*rho 4/2) →
    controls S L R (C * Y^(2-rho 4)) T d D := by
  obtain ⟨C,hC,H⟩ := proposition_2_1 (r := 4) (by decide)
  refine ⟨C,hC,?_⟩
  intro Y S L R d T _ D hy hs hl hr hd hD ht β U g l f s hg hn hu hf he hi hv k hk hk'
  have hu' : s ⊆ square (2*(Y^(rho 4/16)*Y)) :=
    fun _ h => size_le.mp ((size_le.mpr (hi h)).trans hs)
  have ht' : |((k*D:ℤ):ℝ)| ≤ Y^(2-5*rho 4/2) := by
    rw [Int.cast_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hk'.le (abs_nonneg _)).trans ht
  have H' := H Y d k D l f g (completeRule D (fun _ => β)) U.w
    (fun v => position v v (U.w v)) s hy hd (Int.one_le_abs (mul_ne_zero hk hD)) ht' hn
    (fun i => (hu i).trans hr) hf hg he hu'
    (fun v h => U.valid v (mem_visible.mp h).2)
    (fun v h => Or.inr (Or.inr ⟨hl.trans (hv v (mem_visible.mp h).1),rfl⟩))
  convert H' using 2
  refine sum_congr rfl fun v _ => ?_
  rw [Route.x,level,show (k:ℝ)*(position v v (U.w v)/d) =
    (k:ℝ)/d*position v v (U.w v) by ring]
  ring

variable [NeZero T] {β : Residue d} {U : Route D β}

theorem controls.boundary (h : controls S L R B T d D) (hb : 0 ≤ B)
    {Q : Quad p} (hq : Q.Proper R) (he : Filled s) (hs : s ⊆ square S)
    (hv : separated L s) (U : Route D β) (t : ZMod T) :
    ∑ v ∈ visible s, kernel t (U.x v) ≤ (s.card:ℝ)/T + B := by
  have hm := h β U (fun _ => 1) Q.nums (fun _ _ => 1) s (by simp)
    hq.nonzero hq.numerators (by simp [small]) he hs hv
  have hh : Modes (visible s) U.x (fun _ => 1) T B := by simpa [factor] using hm
  exact (hh.count hb t).trans (add_le_add_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)) _)

variable [Fact p.Prime] [NeZero d]

theorem controls.interior (h : controls S L R B T d D) (hb : 0 ≤ B)
    {Q : Quad p} (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hc : 4*R*S ≤ M) (hr : Region S M n s) (hv : separated L s) (U : Route D β)
    {g : Residue d → ℂ} (hg : ∀ a, ‖g a‖ ≤ 1) {A : ℝ} (ha : 0 < A) (t : ZMod T) :
    ‖∑ v ∈ visible s, (g (red d v) * Q.weight v) * (kernel t (U.x v):ℂ)‖ ≤
      budget Q S A M n d / T + B := by
  have hm := h β U g Q.nums Q.weights s hg hq.nonzero hq.numerators Q.small
    hr.filled hr.inside hv
  exact hm.weighted hb t (Q.constant hq hs hc hr (hv.nonzero hl) hg ha)

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ColumnFaces -/
section
/-! # Integer half-spaces for two columns and for the sampled first column -/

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

structure Face where
  a : Point
  b : Point
  k : ℤ

variable {S H K : ℝ} {M n d h T : ℕ} {s : Finset Point} {v w : Point} {c : Cell T}

namespace Face

def contains (f : Face) (v w : Point) := dot f.a v + dot f.b w < f.k

def low (H : ℝ) (f : Face) := size f.a ≤ H ∧ size f.b ≤ H

theorem open_face (a b : Point) (k : ℝ) (v w : Point) :
    (Face.mk a b ⌈k⌉).contains v w ↔ ((dot a v:ℤ):ℝ) + ((dot b w:ℤ):ℝ) < k := by
  simp only [contains,Int.lt_ceil,Int.cast_add]

theorem closed_face (a b : Point) (k : ℝ) (v w : Point) :
    (Face.mk a b (⌊k⌋+1)).contains v w ↔ ((dot a v:ℤ):ℝ) + ((dot b w:ℤ):ℝ) ≤ k := by
  simp only [contains,Int.lt_add_one_iff,Int.le_floor,Int.cast_add]

def row (h d : ℕ) (c : Cell T) (f : Face) : Point :=
  ((T:ℤ)*h) • f.a + ((d:ℤ)*label c) • f.b

def passes (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :=
  dot (f.row h d c) v < (T:ℤ)*f.k

def predicted (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :=
  (h:ℝ) * ((dot f.a v:ℤ):ℝ) + d*center c * ((dot f.b v:ℤ):ℝ)

theorem row_eval (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :
    dot (f.row h d c) v =
    ((T:ℤ)*h) * dot f.a v + d*label c * dot f.b v := by
  unfold row
  have he (u q : Point) : dot (u+q) v = dot u v + dot q v := by simp [dot];ring
  rw [he,dot_scale_row,dot_scale_row]

theorem test_real (h : ℕ) (f : Face) (v w : Point) :
    f.contains ((h:ℤ) • v) w ↔
      (h:ℝ)*((dot f.a v:ℤ):ℝ) + ((dot f.b w:ℤ):ℝ) < f.k := by
  rw [contains,dot_zsmul,← Int.cast_lt (R := ℝ)]
  push_cast
  rfl

variable [NeZero T]

theorem row_real (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :
    ((dot (f.row h d c) v:ℤ):ℝ) = T * f.predicted h d c v := by
  rw [row_eval,predicted]
  push_cast
  rw [label_real]
  ring

theorem passes_real (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :
    f.passes h d c v ↔ f.predicted h d c v < f.k := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  rw [passes,← Int.cast_lt (R := ℝ),row_real,Int.cast_mul,Int.cast_natCast,
    mul_lt_mul_iff_right₀ ht]

def height (S H K : ℝ) (h d T : ℕ) := (T:ℝ)*(h+d*(K+1))*(2*H*S)

theorem row_bound {f : Face} (hf : low H f) (hc : c ∈ cells T K) (hv : size v ≤ S) :
    |((dot (f.row h d c) v:ℤ):ℝ)| ≤ height S H K h d T := by
  have hs := (size_nonneg _).trans hv
  have hh := (size_nonneg _).trans hf.1
  have hp := (abs_nonneg _).trans (center_bound hc)
  rw [row_real,abs_mul,Nat.abs_cast,height,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [predicted,add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact add_le_add (mul_le_mul_of_nonneg_left (dot_bound hf.1 hv) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (center_bound hc) (by positivity))
      (dot_bound hf.2 hv) (abs_nonneg _) (by positivity))

end Face

def inside (F : Finset Face) (v w : Point) := ∀ f ∈ F, f.contains v w
def test (F : Finset Face) (h d : ℕ) (c : Cell T) (v : Point) := ∀ f ∈ F, f.passes h d c v

def slice (s : Finset Point) (F : Finset Face) (h d : ℕ) (c : Cell T) :=
  s.filter (test F h d c)

theorem slice_subset (F : Finset Face) (h d : ℕ) (c : Cell T) :
    slice s F h d c ⊆ s := filter_subset _ _

theorem Region.slice_region [NeZero T] (hr : Region S M n s) {F : Finset Face}
    (hf : ∀ f ∈ F, Face.low H f) (hc : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) :
    Region S M (n+F.card) (slice s F h d c) := by
  induction F using Finset.induction_on with
  | empty =>
    have he : slice s ∅ h d c = s := by ext v; simp [slice,test]
    simpa [he] using hr
  | @insert f F hi ih =>
    have he : slice s (insert f F) h d c =
        below (slice s F h d c) (f.row h d c) ((T:ℤ)*f.k) := by
      ext v
      simp [below,slice,test,Face.passes,and_comm,and_left_comm]
    rw [he,card_insert_of_notMem hi,← add_assoc]
    apply (ih (fun g hg => hf _ (mem_insert_of_mem hg))).cut
    intro x hx
    have Hx := size_le.mpr (hr.inside (slice_subset F h d c hx))
    exact_mod_cast (Face.row_bound (h := h) (d := d) (hf f (mem_insert_self _ _)) hc Hx).trans hm

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.BoundaryBands -/
section
/-! # Convex strips containing every near change of a face -/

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
  {U : Route D β} {v w : Point} {s : Finset Point} {c : Cell T}
  {F : Finset Face} {f : Face}

def Face.close (W : ℝ) (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :=
  f.b ≠ 0 ∧ |f.predicted h d c v - f.k| ≤ W

def band (s : Finset Point) (W : ℝ) (h d : ℕ) (c : Cell T) (f : Face) :=
  s.filter (f.close W h d c)

theorem band_subset (W : ℝ) (h d : ℕ) (c : Cell T) (f : Face) :
    band s W h d c f ⊆ s := filter_subset _ _

theorem Face.band_formula [NeZero T] (hf : f.b ≠ 0) :
    band s W h d c f =
    below (below s (f.row h d c) (⌊(T:ℝ)*(W+f.k)⌋+1))
      ((-1:ℤ) • f.row h d c) (⌊(T:ℝ)*(W-f.k)⌋+1) := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  ext x
  rw [band,mem_filter,below,mem_filter,below,mem_filter,Face.close,
    and_iff_right hf,abs_le,Int.lt_add_one_iff,Int.le_floor,Int.lt_add_one_iff,Int.le_floor,
    dot_scale_row,neg_one_mul,Int.cast_neg,Face.row_real,← mul_neg,
    mul_le_mul_iff_right₀ ht,mul_le_mul_iff_right₀ ht]
  rw [and_assoc]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem band_filled [NeZero T] (hs : Filled s) : Filled (band s W h d c f) := by
  by_cases hf : f.b ≠ 0
  · rw [Face.band_formula hf]
    exact clip_filled (clip_filled hs _ _) _ _
  intro x hx
  exact (hf (mem_filter.mp hx).2.1).elim

def width (H L δ S : ℝ) (D : ℤ) (d : ℕ) :=
  2*H*|(D:ℝ)|/L + d*δ*(2*H*S)

theorem Face.stable [NeZero d] [NeZero T] (hv : primitive v) (hl : 0 < L)
    (hlv : L ≤ size v) (hs : size v ≤ S) (hf : Face.low H f)
    (he : |residual c.2 (U.x v)| ≤ δ) (hw : width H L δ S D d ≤ W)
    (hfar : ¬ f.close W h d c v) :
    f.contains ((h:ℤ) • v) (U.atCell c v) ↔ f.passes h d c v := by
  rw [Face.test_real,Face.passes_real]
  by_cases hz : f.b = 0
  · simp [Face.predicted,hz,dot]
  have Hx : W < |f.predicted h d c v - f.k| :=
    lt_of_not_ge (fun hh => hfar ⟨hz,hh⟩)
  have hy : |((dot f.b (U.atCell c v):ℤ):ℝ) - d*center c*((dot f.b v:ℤ):ℝ)| ≤ W :=
    (replacement hv hl hlv hs hf.2 (U.valid v hv).1 (c := c) he).trans hw
  unfold Face.predicted at *
  rw [abs_le] at hy
  rcases lt_abs.mp Hx with hh|hh <;> constructor <;> intro <;> linarith

theorem unchanged [NeZero d] [NeZero T] (hv : primitive v) (hl : 0 < L)
    (hlv : L ≤ size v) (hs : size v ≤ S) (hf : ∀ f ∈ F, Face.low H f)
    (he : |residual c.2 (U.x v)| ≤ δ) (hw : width H L δ S D d ≤ W)
    (hfar : ∀ f ∈ F, ¬ f.close W h d c v) :
    inside F ((h:ℤ) • v) (U.atCell c v) ↔ test F h d c v :=
  forall_congr' fun f => forall_congr' fun hF =>
    Face.stable hv hl hlv hs (hf f hF) he hw (hfar f hF)

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.BandIncidence -/
section
/-! # Counting pairs of a column and an integer grid label near a boundary -/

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

variable {S L W K P : ℝ} {d h T : ℕ} {s : Finset Point} {f : Face} {b v : Point}

def orthogonalStrip (s : Finset Point) (b : Point) (P : ℝ) :=
  s.filter fun v => |((dot b v:ℤ):ℝ)| ≤ P

theorem strip_count (hb : b ≠ 0) (hs : s ⊆ square S) (hS : 1 ≤ S) (hp : 1 ≤ P) :
    ((orthogonalStrip s b P).card:ℝ) ≤ 9*S*P := by
  let pair (v : Point) : Point := (if b.1 = 0 then v.1 else v.2, dot b v)
  have he : Function.Injective pair := by
    intro x y he
    have ha := congrArg Prod.fst he
    have hd := congrArg Prod.snd he
    by_cases h : b.1 = 0
    · have h' : b.2 ≠ 0 := fun h₂ => hb (Prod.ext h h₂)
      simp [pair,h,dot] at ha hd
      exact Prod.ext ha (hd.resolve_right h')
    simp [pair,h] at ha
    simp only [pair,dot,ha,add_left_inj] at hd
    exact Prod.ext (mul_left_cancel₀ h hd) ha
  have hc : (orthogonalStrip s b P).card ≤ (axis S ×ˢ axis P).card := by
    refine card_le_card_of_injOn pair ?_ he.injOn
    intro x hx
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_square.mp (hs hl)
    exact mem_product.mpr ⟨mem_axis.mpr (by simp only [pair];split <;> assumption),
      mem_axis.mpr hr⟩
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul (axis_size hS) (axis_size hp) (by positivity) (by linarith)).trans_eq (by ring)

variable [NeZero T]

theorem Face.label_difference {a c : Cell T}
    (ha : f.close W h d a v) (hc : f.close W h d c v) :
    |((label a-label c:ℤ):ℝ)| * d * |((dot f.b v:ℤ):ℝ)| ≤ 2*T*W := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have he : ((label a-label c:ℤ):ℝ) * d * ((dot f.b v:ℤ):ℝ) =
      T*((f.predicted h d a v - f.k) - (f.predicted h d c v - f.k)) := by
    rw [Int.cast_sub,label_real,label_real,predicted,predicted]
    ring
  rw [← Nat.abs_cast (R := ℝ) d,← abs_mul,← abs_mul,he,abs_mul,abs_of_pos ht]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha.2 hc.2)) ht.le) ?_
  exact le_of_eq (by ring)

def meetings (K W : ℝ) (h d T : ℕ) [NeZero T] (f : Face) (v : Point) :=
  (cells T K).filter fun c => f.close W h d c v

theorem meetings_count [NeZero d] (hP : 0 < P) (hL : 1 ≤ L) (hp : P < |((dot f.b v:ℤ):ℝ)|)
    (hw : 2*T*W ≤ L*d*P) :
    ((meetings K W h d T f v).card:ℝ) ≤ 3*L := by
  by_cases hh : (meetings K W h d T f v).Nonempty
  · obtain ⟨c,hc⟩ := hh
    refine le_trans ?_ (axis_size hL)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun a => label a - label c) ?_
      (fun a _ b _ he => label_inj (sub_left_inj.mp he))
    intro a ha
    apply mem_axis.mpr
    have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos _
    apply le_of_mul_le_mul_right _ hd
    apply le_of_mul_le_mul_right _ hP
    exact (mul_le_mul_of_nonneg_left hp.le (by positivity)).trans
      ((Face.label_difference (mem_filter.mp ha).2 (mem_filter.mp hc).2).trans hw)
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  linarith

theorem incidence (s : Finset Point) (K W : ℝ) (h d : ℕ) (f : Face) :
    ∑ c ∈ cells T K, ((band s W h d c f).card:ℝ) =
    ∑ v ∈ s, ((meetings K W h d T f v).card:ℝ) := by
  simp only [band,meetings,← sum_boole]
  exact sum_comm

def bandCost (S P K L : ℝ) (T : ℕ) :=
  27*S*P*K*T + 27*S^2*L

theorem total_bands [NeZero d] (hs : s ⊆ square S) (hS : 1 ≤ S) (hp : 1 ≤ P)
    (hk : 1 ≤ K) (hL : 1 ≤ L) (hw : 2*T*W ≤ L*d*P) (f : Face) (h : ℕ) :
    ∑ c ∈ cells T K, ((band s W h d c f).card:ℝ) ≤ bandCost S P K L T := by
  have h₀ : 0 ≤ L := by linarith
  have h₁ : 0 ≤ K := by linarith
  have h₂ : 0 < P := by linarith
  have h₃ : 0 < S := by linarith
  by_cases hb : f.b = 0
  · have he (c : Cell T) : band s W h d c f = ∅ := by ext v; simp [band,Face.close,hb]
    simp only [he,card_empty,Nat.cast_zero,sum_const_zero]
    unfold bandCost;positivity
  rw [incidence]
  have hv (v : Point) (_ : v ∈ s) :
      ((meetings K W h d T f v).card:ℝ) ≤
      (if |((dot f.b v:ℤ):ℝ)| ≤ P then 3*K*T else 0) + 3*L := by
    split
    · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
        ((cells_size hk).trans (le_add_of_nonneg_right (by positivity)))
    · next ht =>
      rw [zero_add]
      exact meetings_count h₂ hL (lt_of_not_ge ht) hw
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hi := strip_count hb hs hS hp
  have hj : (s.card:ℝ) ≤ 9*S^2 := (Nat.cast_le.mpr (card_le_card hs)).trans (square_size hS)
  exact (add_le_add (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 3*K*T))
    (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*L))).trans_eq
      (by unfold bandCost;ring)

end Columns

end Plane

end
end
end Complements
end
