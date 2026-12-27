import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpInitial
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Choices -/
section
/-! # Counting by a sequence of coordinates with uniform fibre bounds -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι κ μ : Type*} [DecidableEq κ] [DecidableEq μ]
  {s : Finset ι} {f : ι → κ} {g : ι → μ} {U V : ℝ}

def Ways (s : Finset ι) (f : ι → κ) (U : ℝ) : Prop :=
  ((s.image f).card:ℝ) ≤ U

theorem ways (f : ι → κ) {t : Finset κ} (ht : (t.card:ℝ) ≤ U)
    (h : ∀ i ∈ s, f i ∈ t) : Ways s f U :=
  (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr h))).trans ht

theorem Ways.pair (hf : Ways s f U) (hg : Ways s g V) :
    Ways s (fun i => (f i,g i)) (U*V) := by
  refine FreeNumerator.count_pair (s := s.image f) (t := s.image g) ?_ hf hg
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨mem_image_of_mem _ hj,mem_image_of_mem _ hj⟩

theorem Ways.finish (hf : Ways s f U) (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) :
    (s.card:ℝ) ≤ U :=
  FreeNumerator.count_inj f (fun _ hi => mem_image_of_mem _ hi) h hf

theorem Ways.mono (hf : Ways s f U) (h : U ≤ V) : Ways s f V := LE.le.trans hf h

theorem price {P : ι → Prop} (hp : ∀ i ∈ s, P i) (hf : Ways s f U) (hv : 0 ≤ V)
    (h : ∀ a, P a → ∀ t : Finset ι, (∀ i ∈ t, P i ∧ f i = f a) → (t.card:ℝ) ≤ V) :
    (s.card:ℝ) ≤ U * V := by
  refine FreeNumerator.count_fibers_le f (fun _ hi => mem_image_of_mem _ hi) hf hv ?_
  intro k hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
  exact h a (hp a ha) _ fun i hi =>
    ⟨hp i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem ways_box {w : Setting} {M : ℝ} (f : ι → ℤ) (hb : balanced w.Y w.x M)
    (h : ∀ i ∈ s, f i ∈ dyad M) : Ways s f w.upper :=
  ways f (w.box_card hb) h

set_option maxRecDepth 6500 in
theorem ways_pool {w : Setting} (f : ι → ℤ) (h : ∀ i ∈ s, f i ∈ w.pool) :
    Ways s f (w.x*w.L) := ways f w.pool_size h

theorem ways_dvd (w : Setting) (f : ι → ℤ) {z : ℤ} (hz : z ≠ 0) (hu : |(z:ℝ)| ≤ w.Y^256)
    (h : ∀ i ∈ s, f i ∣ z) : Ways s f (w.x^2) :=
  ways f (w.tau hu) fun i hi => (FreeNumerator.mem_signs hz).mpr (h i hi)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Gaps -/
section
/-! # Spacing estimates for choices in a residue class -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι : Type*} {s : Finset ι} {f : ι → ℤ} {P R : ℝ} {w : Setting}

theorem separated (f : ι → ℤ) (hp : 0 < P) (hr : 1 ≤ R)
    (hu : ∀ i ∈ s, |(f i:ℝ)| ≤ R*P)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f i ≠ f j → P ≤ |(f i:ℝ) - f j|) :
    Ways s f (6*R) := by
  have hh : 1 ≤ 2*R := by linarith
  refine FreeNumerator.count_inj (fun z : ℤ => ⌊(z:ℝ)/P⌋) ?_ ?_ ((axis_size hh).trans (by linarith))
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hg := abs_le.mp (hu i hi)
    have ht : -R ≤ (f i:ℝ)/P := (le_div_iff₀ hp).mpr (by linarith [hg.1])
    have hn := (div_le_iff₀ hp).mpr hg.2
    exact mem_axis.mpr (abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((f i:ℝ)/P)],
      by linarith [Int.floor_le ((f i:ℝ)/P)]⟩)
  · intro z hz y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    by_contra hn
    have h1 := Int.floor_le ((f i:ℝ)/P)
    have h2 := Int.lt_floor_add_one ((f i:ℝ)/P)
    rw [he] at h1 h2
    have ht : |((f i:ℝ)-f j)/P| < 1 := by
      rw [sub_div,abs_lt]
      constructor <;> linarith [Int.floor_le ((f j:ℝ)/P),Int.lt_floor_add_one ((f j:ℝ)/P)]
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,one_mul] at ht
    exact ht.not_ge (hd i hi j hj hn)

theorem gap_of_dvd {a b d : ℤ} (ha : a ≠ b) (hd : d ∣ a-b) :
    |(d:ℝ)| ≤ |(a:ℝ)-b| := by
  rw [← Int.cast_sub,← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr ha)

theorem ways_residue {M : ℝ} (f : ι → ℤ) (hb : balanced w.Y w.x M)
    (hm : ∀ i ∈ s, f i ∈ dyad M) {q : ℤ} (hq : w.lower < (q:ℝ))
    (h : ∀ i ∈ s, ∀ j ∈ s, q ∣ f i - f j) : Ways s f (w.x^11) := by
  have hx := w.xp
  refine (separated f w.lower_pos (R := 2*w.x^10)
    (by linarith [one_le_pow₀ (n := 10) w.xone]) ?_ ?_).mono ?_
  · intro i hi
    have he := w.positive hb (hm i hi)
    rw [abs_of_pos (by exact_mod_cast he)]
    exact (mem_dyad.mp (hm i hi)).2.trans (by linarith [Setting.span_le hb])
  · exact fun i hi j hj hn => (hq.le.trans (le_abs_self _)).trans (gap_of_dvd hn (h i hi j hj))
  · calc
      _ = 12*w.x^10 := by ring
      _ ≤ w.x*w.x^10 := by gcongr;linarith [w.big]
      _ = _ := by ring

theorem Admits.m_dvd {a b : Atom} (ha : Admits w a) (hb : Admits w b)
    (hq : a.q = b.q) (hn : a.n = b.n) : a.q ∣ a.m - b.m := by
  apply ha.qn.dvd_of_dvd_mul_right
  have hh := hb.rel
  rw [← hq,← hn] at hh
  simpa only [sub_mul,sub_sub_sub_cancel_right] using dvd_sub ha.rel hh

theorem Admits.n_dvd {a b : Atom} (ha : Admits w a) (hb : Admits w b)
    (hq : a.q = b.q) (hm : a.m = b.m) : a.q ∣ a.n - b.n := by
  apply ha.qm.dvd_of_dvd_mul_left
  have hh := hb.rel
  rw [← hq,← hm] at hh
  simpa only [mul_sub,sub_sub_sub_cancel_right] using dvd_sub ha.rel hh

theorem ways_m (w : Setting) (a : ι → Atom) {q n : ℤ} (hq : w.lower < (q:ℝ))
    (h : ∀ i ∈ s, Admits w (a i) ∧ (a i).q = q ∧ (a i).n = n) :
    Ways s (fun i => (a i).m) (w.x^11) := by
  refine ways_residue _ w.mRange (fun i hi => (h i hi).1.m) hq ?_
  intro i hi j hj
  obtain ⟨ai,qi,ni⟩ := h i hi
  obtain ⟨aj,qj,nj⟩ := h j hj
  rw [← qi]
  exact ai.m_dvd aj (qi.trans qj.symm) (ni.trans nj.symm)

theorem ways_n (w : Setting) (a : ι → Atom) {q m : ℤ} (hq : w.lower < (q:ℝ))
    (h : ∀ i ∈ s, Admits w (a i) ∧ (a i).q = q ∧ (a i).m = m) :
    Ways s (fun i => (a i).n) (w.x^11) := by
  refine ways_residue _ w.nRange (fun i hi => (h i hi).1.n) hq ?_
  intro i hi j hj
  obtain ⟨ai,qi,mi⟩ := h i hi
  obtain ⟨aj,qj,mj⟩ := h j hj
  rw [← qi]
  exact ai.n_dvd aj (qi.trans qj.symm) (mi.trans mj.symm)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.GcdGap -/
section
/-! # An integral spacing bound with a common divisor -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {m n d a b t : ℤ}

theorem gcd_factor (hm : d ∣ m*t) (hn : d ∣ n*t) : d ∣ (m.gcd n:ℤ)*t := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm m,mul_right_comm n]
  exact dvd_add (dvd_mul_of_dvd_left hm _) (dvd_mul_of_dvd_left hn _)

theorem real_dvd (ht : t ≠ 0) (hd : d ∣ t) : |(d:ℝ)| ≤ |(t:ℝ)| := by
  rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd ht

theorem gcd_gap (hd : d ≠ 0) (hne : a ≠ b) (h : d ∣ m*(a-b)) :
    |(d:ℝ)| ≤ (m.gcd d:ℝ)*|(a:ℝ)-b| := by
  have hp := Int.gcd_pos_of_ne_zero_right m hd
  have he := gcd_factor h (dvd_mul_right d (a-b))
  have hz : (m.gcd d:ℤ)*(a-b) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.ne') (sub_ne_zero.mpr hne)
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,abs_mul,Nat.abs_cast] using real_dvd hz he

set_option maxRecDepth 6500 in
theorem ratio_gap {w : Setting} {e : Link} (h : Good w e)
    (hne : a ≠ b) (hd : ratio e ∣ e.1.m*(a-b)) :
    w.L/w.H^2 ≤ |(a:ℝ)-b| := by
  have hh := w.Hpos
  rw [show w.L/w.H^2 = (w.L/w.H)/w.H by field_simp,div_le_iff₀ hh,mul_comm]
  exact h.long.trans ((gcd_gap h.rnz hne hd).trans
    (mul_le_mul_of_nonneg_right h.reduced (abs_nonneg _)))

end Amplification

end
end
end Complements
end

/- KloostermanComplements.MatrixRange -/
section
/-! # Counting matrices at prescribed first column and prescribed minor -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Frame := Point × Point

def volume (z : Frame) := det z.2 z.1

structure Surface (w : Setting) (z : Frame) : Prop where
  m : z.2.1 ∈ dyad w.M
  m' : z.2.2 ∈ dyad w.M
  b : |(z.1.1:ℝ)| ≤ 257*w.L*w.M
  small : |(volume z:ℝ)| ≤ w.x^23*w.L
  nz : volume z ≠ 0

def content (x : Point) := x.1.gcd x.2

variable {w : Setting} {s : Finset Frame} {x : Point} {D : ℤ}

theorem content_dvd (z : Frame) : (content z.2:ℤ) ∣ volume z :=
  dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem volume_step {i j : Frame} (hi : i.2 = x) (hj : j.2 = x) (he : volume i = volume j) :
    x.2*(i.1.1-j.1.1) = x.1*(i.1.2-j.1.2) := by
  simp only [volume,det,hi,hj] at he
  linarith

theorem content_pos (w : Setting) (hm : x.1 ∈ dyad w.M) : 0 < (content x:ℝ) := by
  exact_mod_cast Int.gcd_pos_of_ne_zero_left x.2 (w.positive w.mRange hm).ne'

set_option maxRecDepth 6500 in
theorem frame_fixed (hm : x.1 ∈ dyad w.M)
    (h : ∀ i ∈ s, Surface w i ∧ i.2 = x ∧ volume i = D) :
    (s.card:ℝ) ≤ 6*(257*w.L*content x) := by
  have hc := content_pos w hm
  have hp := w.lower_pos.trans_le w.mRange.1
  have hu : 1 ≤ 257*w.L*content x := by
    apply one_le_mul_of_one_le_of_one_le
    · linarith [w.xL,w.big]
    · have h' : 0 < content x := by exact_mod_cast hc
      exact_mod_cast h'
  have step (i : Frame) (hi : i ∈ s) (j : Frame) (hj : j ∈ s) :=
    volume_step (h i hi).2.1 (h j hj).2.1 ((h i hi).2.2.trans (h j hj).2.2.symm)
  refine (separated (s := s) (fun z : Frame => z.1.1)
    (div_pos hp hc) hu ?_ ?_).finish ?_
  · exact fun i hi => (h i hi).1.b.trans_eq (by field_simp)
  · intro i hi j hj hn
    have hh := gcd_gap (w.positive w.mRange hm).ne' hn ⟨_,step i hi j hj⟩
    rw [Int.gcd_comm] at hh
    rw [div_le_iff₀ hc,mul_comm]
    exact ((mem_dyad.mp hm).1.le.trans (le_abs_self _)).trans hh
  · intro i hi j hj he
    have ht := step i hi j hj
    change i.1.1 = j.1.1 at he
    rw [he,sub_self,mul_zero] at ht
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (w.positive w.mRange hm).ne')
    exact Prod.ext (Prod.ext he he') ((h i hi).2.1.trans (h j hj).2.1.symm)

set_option maxRecDepth 6500 in
theorem volume_choices {a : Frame} (ha : Surface w a)
    (h : ∀ i ∈ s, Surface w i ∧ i.2 = a.2) :
    Ways s volume (6*(w.x^23*w.L/(content a.2:ℝ))) := by
  have hc := content_pos w ha.m
  have hu : 1 ≤ w.x^23*w.L/(content a.2:ℝ) := by
    rw [one_le_div hc]
    have hh := real_dvd ha.nz (content_dvd a)
    rw [Int.cast_natCast,Nat.abs_cast] at hh
    exact hh.trans ha.small
  have hd (i : Frame) (hi : i ∈ s) : (content a.2:ℤ) ∣ volume i := by
    rw [← (h i hi).2];exact content_dvd i
  refine separated volume hc hu ?_ ?_
  · exact fun i hi => (h i hi).1.small.trans_eq (by field_simp)
  · intro i hi j hj hn
    simpa only [Int.cast_natCast,Nat.abs_cast] using gap_of_dvd hn (dvd_sub (hd i hi) (hd j hj))

set_option maxRecDepth 6500 in
theorem frame_column {a : Frame} (ha : Surface w a)
    (h : ∀ i ∈ s, Surface w i ∧ i.2 = a.2) :
    (s.card:ℝ) ≤ w.x^24*w.L^2 := by
  have hc := content_pos w ha.m
  have hl := w.Lpos
  have hx := w.xp
  refine (price h (volume_choices ha h) (V := 6*(257*w.L*content a.2))
    (by positivity) ?_).trans ?_
  · intro b _ t ht
    exact frame_fixed ha.m (D := volume b) fun i hi =>
      ⟨(ht i hi).1.1,(ht i hi).1.2,(ht i hi).2⟩
  · calc
      _ = 9252*(w.x^23*w.L^2) := by field_simp;ring
      _ ≤ w.x*(w.x^23*w.L^2) := by gcongr;linarith [w.big]
      _ = _ := by ring

set_option maxRecDepth 6500 in
theorem frame_bound (h : ∀ i ∈ s, Surface w i) :
    (s.card:ℝ) ≤ w.Y^2*w.x^36*w.L^2 := by
  have hx := w.xp
  have hl := w.Lpos
  have ha := ways_box (fun i : Frame => i.2.1) w.mRange (s := s) fun i hi => (h i hi).m
  have hb := ways_box (fun i : Frame => i.2.2) w.mRange (s := s) fun i hi => (h i hi).m'
  have hu : Ways s Prod.snd (w.upper*w.upper) := ha.pair hb
  refine (price h hu (V := w.x^24*w.L^2) (by positivity) ?_).trans_eq
    (by unfold Setting.upper;ring)
  exact fun _ ha _ ht => frame_column ha ht

end Amplification

end
end
end Complements
end

/- KloostermanComplements.LinearTests -/
section
/-! # Encoding a rational linear interval by two integral half-spaces -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Coord where
  a : Point
  b : Point
  d : ℤ

namespace Coord
variable (c : Coord)

def value (u : Frame) : ℤ := dot c.a u.1 + dot c.b u.2
def reads (u : Frame) (z : ℤ) := c.value u = c.d*z
def lowerFace (M : ℝ) : Face :=
  ⟨(-c.d) • c.a,(-c.d) • c.b,⌈-M*(c.d:ℝ)^2⌉⟩
def upperFace (M : ℝ) : Face :=
  ⟨c.d • c.a,c.d • c.b,⌊(2*M)*(c.d:ℝ)^2⌋+1⟩
def cuts (M : ℝ) : Finset Face := {c.lowerFace M,c.upperFace M}

theorem scaled_value (u : Frame) (k : ℤ) :
    ((dot (k • c.a) u.1:ℤ):ℝ) + ((dot (k • c.b) u.2:ℤ):ℝ) =
      k * (c.value u:ℝ) := by
  simp only [value,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Int.cast_add,Int.cast_mul]
  ring

theorem dyadic {M : ℝ} {u : Frame} {z : ℤ} (hd : c.d ≠ 0) (hr : c.reads u z) :
    inside (c.cuts M) u.1 u.2 ↔ z ∈ dyad M := by
  have hp := sq_pos_of_ne_zero (show (c.d:ℝ) ≠ 0 by exact_mod_cast hd)
  have he : c.value u = c.d*z := hr
  have hh : inside (c.cuts M) u.1 u.2 ↔
      (c.lowerFace M).contains u.1 u.2 ∧ (c.upperFace M).contains u.1 u.2 := by
    simp [inside,cuts]
  rw [hh,lowerFace,upperFace,Face.open_face,Face.closed_face,c.scaled_value,c.scaled_value,
    Int.cast_neg,he,Int.cast_mul,mem_dyad]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨lt_of_mul_lt_mul_right (by linarith) hp.le,le_of_mul_le_mul_right (by linarith) hp⟩
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith [mul_lt_mul_of_pos_right h₁ hp,mul_le_mul_of_nonneg_right h₂ hp.le]

theorem cut_card (M : ℝ) : (c.cuts M).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by simp)

end Coord

theorem inside_union (f g : Finset Face) (v x : Point) :
    inside (f ∪ g) v x ↔ inside f v x ∧ inside g v x := by
  simp only [inside,mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩,
    fun ⟨h,g⟩ i hi => hi.elim (h i) (g i)⟩

end Amplification

end
end
end Complements
end

/- KloostermanComplements.ResidueShift -/
section
/-! # Transferring integer solutions of linear equations between residue classes -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Shift (d : ℕ) (u v : Frame) : Prop where
  left : red d u.1 = red d v.1
  right : red d u.2 = red d v.2

variable {u v : Frame} {d : ℕ} {R z y a : ℤ}

theorem dot_shift (f : Point) {x y : Point} (h : red d x = red d y) :
    dot f x ≡ dot f y [ZMOD (d:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hx : (x.1:ZMod d) = y.1 := (Prod.mk.inj h).1
  have hy : (x.2:ZMod d) = y.2 := (Prod.mk.inj h).2
  simp only [dot,Int.cast_add,Int.cast_mul,hx,hy]

theorem Coord.moves {c : Coord} (he : c.reads u z) (h : Shift d u v)
    (hd : c.d*R ∣ (d:ℤ)) :
    ∃ t : ℤ, c.reads v t ∧ z ≡ t [ZMOD R] := by
  have hh : c.value u ≡ c.value v [ZMOD c.d*R] :=
    Int.ModEq.of_dvd hd ((dot_shift c.a h.left).add (dot_shift c.b h.right))
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hh
  refine ⟨z+R*k,?_,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩
  unfold reads at he ⊢
  linarith

theorem gcd_shift_dvd (h : z ≡ y [ZMOD a]) : z.gcd a ∣ y.gcd a := by
  have hc := Int.ModEq.of_dvd (Int.gcd_dvd_right z a) h
  exact Int.dvd_gcd (hc.dvd_iff.mp (Int.gcd_dvd_left z a)) (Int.gcd_dvd_right z a)

theorem gcd_shift (h : z ≡ y [ZMOD a]) : z.gcd a = y.gcd a :=
  Nat.dvd_antisymm (gcd_shift_dvd h) (gcd_shift_dvd h.symm)

theorem coprime_shift (h : z ≡ y [ZMOD a]) (he : IsCoprime z a) : IsCoprime y a := by
  rw [Int.isCoprime_iff_gcd_eq_one,← gcd_shift h]
  exact Int.isCoprime_iff_gcd_eq_one.mp he

theorem shift_box {c : Coord} {M : ℝ} (he : c.reads u z) (hn : c.d ≠ 0)
    (h : Shift d u v) (hd : c.d*R ∣ (d:ℤ)) (hi : inside (c.cuts M) v.1 v.2) :
    ∃ t : ℤ, c.reads v t ∧ z ≡ t [ZMOD R] ∧ t ∈ dyad M := by
  obtain ⟨t,ht,hr⟩ := Coord.moves he h hd
  exact ⟨t,ht,hr,(c.dyadic hn ht).mp hi⟩

end Amplification

end
end
end Complements
end
