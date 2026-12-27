import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpMinor
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 8608ee42b8ee9f1eaa182805c0cf61f93adda369
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.Tags -/
section
/-! # The short parameters specifying one pair of linear forms -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure RowTag where
  p : ℤ
  r : ℤ
  k : ℤ
deriving DecidableEq

theorem RowTag.ext {x y : RowTag} (h0 : x.p = y.p) (h1 : x.r = y.r) (h2 : x.k = y.k) : x = y := by
  cases x
  cases y
  simp_all only [RowTag.mk.injEq, and_self]

structure Tag where
  ell : ℤ
  one : RowTag
  two : RowTag
deriving DecidableEq

theorem Tag.ext {x y : Tag} (h0 : x.ell = y.ell) (h1 : x.one = y.one) (h2 : x.two = y.two) : x = y := by
  cases x
  cases y
  simp_all only [Tag.mk.injEq, and_self]

def mark (w : Setting) (e : Link) : RowTag := ⟨e.1.p,ratio e,offset w e⟩
def tag (w : Setting) (z : Duo) : Tag := ⟨z.1.2.p,mark w z.1,mark w z.2⟩

namespace Tag

def α (v : Tag) (a D : ℤ) := firstRow a D v.ell v.one.r v.two.r v.one.k
def β (v : Tag) (a D : ℤ) := lastRow a D v.ell v.one.r v.two.r v.two.k
def leftDen (v : Tag) (D : ℤ) := v.one.r*v.one.p*v.ell*D
def rightDen (v : Tag) (D : ℤ) := v.two.r*v.two.p*v.ell*D

end Tag

def axisA (w : Setting) (z : Duo) := (tag w z).α w.a (minor w z)
def axisB (w : Setting) (z : Duo) := (tag w z).β w.a (minor w z)

def parallel (A B : Point) := det A B = 0

def clash (w : Setting) (e : Coupling) :=
  (parallel (axisA w e.1) (axisA w e.2) ∨ parallel (axisB w e.1) (axisA w e.2)) ∨
  (parallel (axisA w e.1) (axisB w e.2) ∨ parallel (axisB w e.1) (axisB w e.2))

variable {w : Setting} {z : Duo}

theorem Twice.axes (h : Twice w z) :
    dot (axisA w z) (B w z) = (tag w z).leftDen (minor w z)*z.1.2.m ∧
    dot (axisB w z) (B w z) = (tag w z).rightDen (minor w z)*z.2.2.m :=
  rows_eval h.recover_Q h.first.offset_identity h.lower_offset

theorem Selected.separate (h : Selected w z) :
    det (axisA w z) (axisB w z) ≠ 0 :=
  (rows_independent w.ne h.first.right.ppos.ne' h.ne h.first.rnz h.last.rnz
    h.first.right.qpos.ne' h.recover_Q h.first.offset_identity h.lower_offset).mpr
      (sub_ne_zero.mp h.independent)

theorem Selected.left_den (h : Selected w z) : (tag w z).leftDen (minor w z) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.first.rnz h.first.left.ppos.ne')
    h.first.right.ppos.ne') h.ne

theorem Selected.right_den (h : Selected w z) : (tag w z).rightDen (minor w z) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.last.rnz h.last.left.ppos.ne')
    h.first.right.ppos.ne') h.ne

theorem Selected.left_dot (h : Selected w z) : dot (axisA w z) (B w z) ≠ 0 :=
  h.axes.1.symm ▸ mul_ne_zero h.left_den h.first.right.mpos.ne'

theorem Selected.right_dot (h : Selected w z) : dot (axisB w z) (B w z) ≠ 0 :=
  h.axes.2.symm ▸ mul_ne_zero h.right_den h.last.right.mpos.ne'

set_option maxRecDepth 6500 in
theorem Selected.divides {A : Point} (h : Selected w z) (hp : parallel A (axisA w z)) :
    z.1.1.p ∣ companion w z.1 * dot A (B w z) :=
  factor_small h.first.left.prime (w.pool_not_a h.first.left.p) h.first.coprime_prime
    h.first.offset_identity h.axes.1 hp

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Readings -/
section
/-! # Eight coordinates read from the matrix and the short parameters -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def mCoord : Coord := ⟨0,(1,0),1⟩
def m'Coord : Coord := ⟨0,(0,1),1⟩

namespace Tag
variable (v : Tag) (a D : ℤ)

def base : Point := (a*v.two.r,-a*v.one.r)
def qCoord : Coord := ⟨0,v.base a,D⟩
def QCoord : Coord := ⟨v.base a,0,D*v.ell⟩
def nCoord (f : RowTag) : Coord := ⟨-(v.base a),f.p • v.base a,D*f.r⟩
def tCoord : Coord := ⟨v.α a D,0,v.leftDen D⟩
def t'Coord : Coord := ⟨v.β a D,0,v.rightDen D⟩

theorem base_value (x : Point) :
    dot (v.base a) x = a*(v.two.r*x.1-v.one.r*x.2) := by
  simp only [base,dot];ring

theorem n_value (f : RowTag) (u : Frame) :
    (v.nCoord a D f).value u = f.p*dot (v.base a) u.2 - dot (v.base a) u.1 := by
  simp [nCoord,Coord.value,dot];ring

theorem n_reads {u : Frame} {q Q n : ℤ} {f : RowTag}
    (hq : (v.qCoord a D).reads u q) (hQ : (v.QCoord a D).reads u Q)
    (he : f.r*n = q*f.p-Q*v.ell) : (v.nCoord a D f).reads u n := by
  simp [Coord.reads,qCoord,QCoord,Coord.value,dot] at hq hQ
  rw [Coord.reads,n_value]
  simp only [dot,nCoord]
  linear_combination f.p*hq - hQ - D*he

theorem get_n {u : Frame} {q Q n : ℤ} {f : RowTag}
    (hd : D ≠ 0) (hq : (v.qCoord a D).reads u q) (hQ : (v.QCoord a D).reads u Q)
    (hn : (v.nCoord a D f).reads u n) : f.r*n = q*f.p-Q*v.ell := by
  simp [Coord.reads,qCoord,QCoord,Coord.value,dot] at hq hQ
  rw [Coord.reads,n_value] at hn
  simp only [dot,nCoord] at hn
  apply mul_left_cancel₀ hd
  linear_combination f.p*hq - hQ - hn

end Tag

theorem m_read (u : Frame) : mCoord.reads u u.2.1 := by
  simp [Coord.reads,mCoord,Coord.value,dot]

theorem m'_read (u : Frame) : m'Coord.reads u u.2.2 := by
  simp [Coord.reads,m'Coord,Coord.value,dot]

variable {w : Setting} {z : Duo}

namespace Twice
variable (h : Twice w z)
include h

theorem read_q : ((tag w z).qCoord w.a (minor w z)).reads (matrix w z) z.1.1.q := by
  simp only [Coord.reads,Coord.value,Tag.qCoord,Tag.base_value,tag,mark,matrix,X]
  simpa [dot] using h.recover_q.symm

theorem read_Q : ((tag w z).QCoord w.a (minor w z)).reads (matrix w z) z.1.2.q := by
  simp only [Coord.reads,Coord.value,Tag.QCoord,Tag.base_value,tag,mark,matrix,B]
  simpa [dot] using h.recover_Q.symm

theorem read_n : ((tag w z).nCoord w.a (minor w z) (tag w z).one).reads (matrix w z) z.1.1.n :=
  Tag.n_reads _ _ _ h.read_q h.read_Q h.first.identity

theorem read_n' : ((tag w z).nCoord w.a (minor w z) (tag w z).two).reads (matrix w z) z.2.1.n := by
  apply Tag.n_reads _ _ _ h.read_q h.read_Q
  change ratio z.2*z.2.1.n = z.1.1.q*z.2.1.p-z.1.2.q*z.1.2.p
  rw [h.q,h.Q,h.ell];exact h.last.identity

theorem read_t : ((tag w z).tCoord w.a (minor w z)).reads (matrix w z) z.1.2.m := by
  simpa [Tag.tCoord,Coord.reads,Coord.value,dot,matrix,axisA] using h.axes.1

theorem read_t' : ((tag w z).t'Coord w.a (minor w z)).reads (matrix w z) z.2.2.m := by
  simpa [Tag.t'Coord,Coord.reads,Coord.value,dot,matrix,axisB] using h.axes.2

end Twice

end Amplification

end
end
end Complements
end

/- KloostermanComplements.PowerBox -/
section
/-! # Uniform polynomial bounds for the short labels and their products -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def Cap (T : ℝ) (n : ℕ) (z : ℤ) := |(z:ℝ)| ≤ T^n

namespace Cap

variable {a b : ℤ} {T U : ℝ} {n m : ℕ}

theorem top (h : Cap T n a) : |(a:ℝ)| ≤ T^n := h

theorem mul (ha : Cap T n a) (hb : Cap T m b) : Cap T (n+m) (a*b) := by
  rw [Cap,Int.cast_mul,abs_mul,pow_add]
  exact mul_le_mul ha.top hb.top (abs_nonneg _) ((abs_nonneg _).trans ha.top)

theorem neg (ha : Cap T n a) : Cap T n (-a) := by
  rwa [Cap,Int.cast_neg,abs_neg]

theorem weaken (ha : Cap T n a) (ht : 1 ≤ T) (h : n ≤ m) : Cap T m a :=
  ha.top.trans (pow_le_pow_right₀ ht h)

theorem raise (ha : Cap T n a) (ht : 0 ≤ T) (h : T ≤ U) : Cap U n a :=
  ha.top.trans (pow_le_pow_left₀ ht h _)

theorem plus (ha : Cap T n a) (hb : Cap T n b) (ht : 2 ≤ T) : Cap T (n+1) (a+b) := by
  rw [Cap,Int.cast_add,pow_succ]
  refine (abs_add_le ..).trans ((add_le_add ha.top hb.top).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans ha.top)

theorem sub (ha : Cap T n a) (hb : Cap T n b) (ht : 2 ≤ T) : Cap T (n+1) (a-b) := by
  rw [sub_eq_add_neg];exact ha.plus hb.neg ht

end Cap

namespace Setting
variable (w : Setting)

def K := (w.x^25)^44

theorem K_spec : w.K = w.x^1100 := by rw [K,← pow_mul]
theorem Klower : w.x ≤ w.K := by rw [K_spec];exact w.xpow (by decide)

theorem Ktwo : 2 ≤ w.K := w.two.trans w.Klower
theorem Kone : 1 ≤ w.K := by linarith [w.Ktwo]
set_option maxRecDepth 6500 in
theorem Kpos : 0 < w.K := zero_lt_one.trans_le w.Kone
theorem KY : w.K ≤ w.Y := by rw [K_spec];exact w.fits (by decide)
theorem Ytwo : 2 ≤ w.Y := w.two.trans w.xy

theorem cap_a : Cap w.K 1 w.a := by
  rw [Cap,pow_one];exact w.small.trans w.Klower

end Setting

variable {w : Setting} {z : Duo} {e : Link} {a : Atom} {n : ℕ} {u : ℤ}

theorem Cap.final (hu : Cap w.Y n u) (hn : n ≤ 256) : |(u:ℝ)| ≤ w.Y^256 :=
  (hu.weaken w.yone hn).top

set_option maxRecDepth 6500 in
theorem Cap.over (hu : Cap w.K n u) : Cap w.Y n u := hu.raise w.Kpos.le w.KY

set_option maxRecDepth 6500 in
theorem Admits.cap_p (h : Admits w a) : Cap w.K 1 a.p := by
  rw [Cap,pow_one,abs_of_pos (w.Lpos.trans h.psize.1)]
  refine (w.pool_short h.p).trans ?_
  rw [Setting.K_spec,Setting.L_spec,← pow_succ'];exact w.mono (by decide)

theorem Admits.cap_m (h : Admits w a) : Cap w.Y 2 a.m := by
  rw [Cap,abs_of_pos (w.lower_pos.trans h.msize.1)]
  exact h.msize.2.trans w.upper_y

set_option maxRecDepth 6500 in
theorem Linked.cap_r (h : Linked w e) : Cap w.K 1 (ratio e) := by
  rw [Cap,pow_one]
  refine h.ratio_size.trans ?_
  rw [Setting.K_spec,Setting.L_spec,← pow_add];exact w.mono (by decide)

set_option maxRecDepth 6500 in
theorem Linked.cap_k (h : Linked w e) : Cap w.K 2 (offset w e) := by
  refine h.offset_size.trans ?_
  rw [Setting.K_spec,Setting.L_spec,← pow_mul,← pow_mul,← pow_add]
  exact w.mono (by decide)

set_option maxRecDepth 6500 in
theorem Linked.cap_b (h : Linked w e) : Cap w.Y 4 (companion w e) := by
  rw [Cap,abs_of_pos (by exact_mod_cast h.companion_pos)]
  have hy := w.yp
  have hm := w.lower_pos.trans_le w.mRange.1
  have hl := w.Lpos
  calc
    _ ≤ 257*w.L*w.M := h.companion_size.2
    _ ≤ w.Y*w.Y*w.Y^2 := by
      have ha : 257 ≤ w.Y := le_trans (by linarith [w.big]) w.xy
      have hb := w.Lle
      have hc : w.M ≤ w.Y^2 := (by linarith [w.up w.mRange,w.upper_y])
      gcongr
    _ = _ := by ring

set_option maxRecDepth 6500 in
theorem Twice.cap_d (h : Twice w z) : Cap w.K 1 (minor w z) := by
  rw [Cap,pow_one]
  refine h.minor_size.trans ?_
  rw [Setting.K_spec,Setting.L_spec,← pow_add];exact w.mono (by decide)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Periods -/
section
/-! # A period for all integrality, coprimality and lifting tests -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Valid (w : Setting) (D : ℤ) (v : Tag) : Prop where
  d : D ≠ 0
  l : v.ell ≠ 0
  p : v.one.p ≠ 0
  p' : v.two.p ≠ 0
  r : v.one.r ≠ 0
  r' : v.two.r ≠ 0
  minor : Cap w.K 1 D
  ell : Cap w.K 1 v.ell
  prime : Cap w.K 1 v.one.p
  prime' : Cap w.K 1 v.two.p
  ratio : Cap w.K 1 v.one.r
  ratio' : Cap w.K 1 v.two.r
  k : Cap w.K 2 v.one.k
  k' : Cap w.K 2 v.two.k

namespace Tag
variable (v : Tag) (a D : ℤ)

def denominators := D*v.ell*v.one.p*v.two.p*v.one.r*v.two.r
def tests := a*v.ell*v.one.p*v.two.p*(v.one.r*v.one.r)*(v.two.r*v.two.r)
def period := v.denominators D*v.tests a

theorem q_div : (v.qCoord a D).d ∣ v.denominators D :=
  ⟨v.ell*v.one.p*v.two.p*v.one.r*v.two.r,by unfold qCoord denominators;dsimp;ring⟩

theorem Q_div : (v.QCoord a D).d ∣ v.denominators D :=
  ⟨v.one.p*v.two.p*v.one.r*v.two.r,by unfold QCoord denominators;dsimp;ring⟩

theorem n_div : (v.nCoord a D v.one).d ∣ v.denominators D :=
  ⟨v.ell*v.one.p*v.two.p*v.two.r,by unfold nCoord denominators;dsimp;ring⟩

theorem n'_div : (v.nCoord a D v.two).d ∣ v.denominators D :=
  ⟨v.ell*v.one.p*v.two.p*v.one.r,by unfold nCoord denominators;dsimp;ring⟩

theorem t_div : (v.tCoord a D).d ∣ v.denominators D :=
  ⟨v.two.p*v.two.r,by simp only [tCoord,leftDen,denominators];ring⟩

theorem t'_div : (v.t'Coord a D).d ∣ v.denominators D :=
  ⟨v.one.p*v.one.r,by simp only [t'Coord,rightDen,denominators];ring⟩

end Tag

structure TestMod (a ell : ℤ) (p : RowTag) (R : ℤ) : Prop where
  fixed : a ∣ R
  common : ell ∣ R
  aux : p.p ∣ R
  square : p.r^2 ∣ R

theorem TestMod.single {a ell R : ℤ} {p : RowTag} (h : TestMod a ell p R) : p.r ∣ R :=
  dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) h.square

theorem first_mod (v : Tag) (a : ℤ) : TestMod a v.ell v.one (v.tests a) := by
  constructor
  · exact ⟨v.ell*v.one.p*v.two.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.one.p*v.two.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.ell*v.two.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.ell*v.one.p*v.two.p*v.two.r^2,by unfold Tag.tests;ring⟩

theorem last_mod (v : Tag) (a : ℤ) : TestMod a v.ell v.two (v.tests a) := by
  refine ⟨(first_mod v a).fixed,(first_mod v a).common,?_,?_⟩
  · exact ⟨a*v.ell*v.one.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.ell*v.one.p*v.two.p*v.one.r^2,by unfold Tag.tests;ring⟩

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo}

theorem Selected.valid (h : Selected w z) : Valid w (minor w z) (tag w z) :=
  ⟨h.ne,h.first.right.ppos.ne',h.first.left.ppos.ne',h.last.left.ppos.ne',
    h.first.rnz,h.last.rnz,h.cap_d,h.first.right.cap_p,h.first.left.cap_p,h.last.left.cap_p,
    h.first.cap_r,h.last.cap_r,h.first.cap_k,h.last.cap_k⟩

set_option maxRecDepth 6500 in
theorem Valid.period_small (h : Valid w D v) : Cap w.K 14 (v.period w.a D) :=
  (((((h.minor.mul h.ell).mul h.prime).mul h.prime').mul h.ratio).mul h.ratio').mul
    (((((w.cap_a.mul h.ell).mul h.prime).mul h.prime').mul
      (h.ratio.mul h.ratio)).mul (h.ratio'.mul h.ratio'))

theorem Valid.period_ne (h : Valid w D v) : v.period w.a D ≠ 0 := by
  simp [Tag.period,Tag.denominators,Tag.tests,h.d,h.l,h.p,h.p',h.r,h.r',w.ne]

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Fits -/
section
/-! # The eight interval conditions on a fixed label -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Values where
  q : ℤ
  Q : ℤ
  n : ℤ
  n' : ℤ
  t : ℤ
  t' : ℤ

def values (z : Duo) : Values :=
  ⟨z.1.1.q,z.1.2.q,z.1.1.n,z.2.1.n,z.1.2.m,z.2.2.m⟩

def Tag.faces (v : Tag) (w : Setting) (D : ℤ) :=
  mCoord.cuts w.M ∪ (m'Coord.cuts w.M ∪
  ((v.qCoord w.a D).cuts w.Q ∪ ((v.QCoord w.a D).cuts w.Q ∪
  ((v.nCoord w.a D v.one).cuts w.N ∪ ((v.nCoord w.a D v.two).cuts w.N ∪
  ((v.tCoord w.a D).cuts w.M ∪ (v.t'Coord w.a D).cuts w.M))))))

structure Fits (w : Setting) (D : ℤ) (v : Tag) (u : Frame) (t : Values) : Prop where
  q : (v.qCoord w.a D).reads u t.q
  Q : (v.QCoord w.a D).reads u t.Q
  n : (v.nCoord w.a D v.one).reads u t.n
  n' : (v.nCoord w.a D v.two).reads u t.n'
  left : (v.tCoord w.a D).reads u t.t
  right : (v.t'Coord w.a D).reads u t.t'

structure Ranges (w : Setting) (u : Frame) (t : Values) : Prop where
  m : u.2.1 ∈ dyad w.M
  m' : u.2.2 ∈ dyad w.M
  q : t.q ∈ dyad w.Q
  Q : t.Q ∈ dyad w.Q
  n : t.n ∈ dyad w.N
  n' : t.n' ∈ dyad w.N
  left : t.t ∈ dyad w.M
  right : t.t' ∈ dyad w.M

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}

theorem Twice.fits (h : Twice w z) : Fits w (minor w z) (tag w z) (matrix w z) (values z) :=
  ⟨h.read_q,h.read_Q,h.read_n,h.read_n',h.read_t,h.read_t'⟩

theorem Twice.ranges (h : Twice w z) : Ranges w (matrix w z) (values z) :=
  ⟨h.first.left.m,h.last.left.m,h.first.left.q,h.first.right.q,
    h.first.left.n,h.last.left.n,h.first.right.m,h.last.right.m⟩

theorem Valid.left_den (h : Valid w D v) : v.leftDen D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.r h.p) h.l) h.d

theorem Valid.right_den (h : Valid w D v) : v.rightDen D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.r' h.p') h.l) h.d

theorem Fits.intervals (h : Fits w D v u t) (hv : Valid w D v) :
    inside (v.faces w D) u.1 u.2 ↔ Ranges w u t := by
  simp only [Tag.faces,inside_union]
  rw [mCoord.dyadic one_ne_zero (m_read u),m'Coord.dyadic one_ne_zero (m'_read u),
    Coord.dyadic _ hv.d h.q,Coord.dyadic _ (mul_ne_zero hv.d hv.l) h.Q,
    Coord.dyadic _ (mul_ne_zero hv.d hv.r) h.n,Coord.dyadic _ (mul_ne_zero hv.d hv.r') h.n',
    Coord.dyadic _ hv.left_den h.left,Coord.dyadic _ hv.right_den h.right]
  exact ⟨fun ⟨a,b,c,d,e,f,g,i⟩ => ⟨a,b,c,d,e,f,g,i⟩,
    fun a => ⟨a.m,a.m',a.q,a.Q,a.n,a.n',a.left,a.right⟩⟩

theorem Selected.inside (h : Selected w z) :
    Plane.Columns.inside ((tag w z).faces w (minor w z)) (B w z) (X z) :=
  (h.fits.intervals h.valid).mpr h.ranges

end Amplification

end
end
end Complements
end
