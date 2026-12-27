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

/- KloostermanComplements.MoveValues -/
section
/-! # Integral transfer of all recovered variables at a common period -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Congruent (R : ℤ) (x u : Frame) (s t : Values) : Prop where
  q : s.q ≡ t.q [ZMOD R]
  Q : s.Q ≡ t.Q [ZMOD R]
  n : s.n ≡ t.n [ZMOD R]
  n' : s.n' ≡ t.n' [ZMOD R]
  left : s.t ≡ t.t [ZMOD R]
  right : s.t' ≡ t.t' [ZMOD R]
  b : x.1.1 ≡ u.1.1 [ZMOD R]
  b' : x.1.2 ≡ u.1.2 [ZMOD R]
  m : x.2.1 ≡ u.2.1 [ZMOD R]
  m' : x.2.2 ≡ u.2.2 [ZMOD R]

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}
variable {d : ℕ} {x : Frame} {s : Values}

theorem Fits.move (h : Fits w D v x s) (hs : Shift d x u) (hp : v.period w.a D ∣ (d:ℤ)) :
    ∃ t, Fits w D v u t ∧ Congruent (v.tests w.a) x u s t := by
  have hc {c : Coord} (he : c.d ∣ v.denominators D) : c.d*v.tests w.a ∣ (d:ℤ) :=
    dvd_trans (mul_dvd_mul_right he _) hp
  obtain ⟨q,hq,eq⟩ := Coord.moves h.q hs (hc (v.q_div w.a D))
  obtain ⟨Q,hQ,eQ⟩ := Coord.moves h.Q hs (hc (v.Q_div w.a D))
  obtain ⟨n,hn,en⟩ := Coord.moves h.n hs (hc (v.n_div w.a D))
  obtain ⟨n',hn',en'⟩ := Coord.moves h.n' hs (hc (v.n'_div w.a D))
  obtain ⟨t,ht,et⟩ := Coord.moves h.left hs (hc (v.t_div w.a D))
  obtain ⟨t',ht',et'⟩ := Coord.moves h.right hs (hc (v.t'_div w.a D))
  have hd : v.tests w.a ∣ (d:ℤ) := dvd_trans (dvd_mul_left _ (v.denominators D)) hp
  have he {a b : ℤ} (hab : (a:ZMod d) = b) : a ≡ b [ZMOD v.tests w.a] :=
    Int.ModEq.of_dvd hd ((ZMod.intCast_eq_intCast_iff a b d).mp hab)
  exact ⟨⟨q,Q,n,n',t,t'⟩,⟨hq,hQ,hn,hn',ht,ht'⟩,⟨eq,eQ,en,en',et,et',
    he (Prod.mk.inj hs.left).1,he (Prod.mk.inj hs.left).2,
    he (Prod.mk.inj hs.right).1,he (Prod.mk.inj hs.right).2⟩⟩

end Amplification

end
end
end Complements
end

/- KloostermanComplements.ReadBack -/
section
/-! # Recovering the defining equations on the determinant surface -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Equations (a ell q Q m b n t : ℤ) (j : RowTag) : Prop where
  diff : j.r*n = q*j.p-Q*ell
  column : q*b = Q*ell*m+a*j.r
  offset : j.r*(j.p*t-b) = Q*j.k

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}

namespace Fits
variable (h : Fits w D v u t)
include h

theorem recover_first : D*t.q = w.a*(v.two.r*u.2.1 - v.one.r*u.2.2) := by
  have he := h.q
  simp only [Tag.qCoord,Coord.reads,Coord.value,Tag.base_value] at he
  simpa [dot] using he.symm

theorem recover_second : D*v.ell*t.Q = w.a*(v.two.r*u.1.1 - v.one.r*u.1.2) := by
  have he := h.Q
  simp only [Tag.QCoord,Coord.reads,Coord.value,Tag.base_value] at he
  simpa [dot] using he.symm

theorem columns (hv : Valid w D v) (hd : volume u = D) :
    t.q*u.1.1 = t.Q*v.ell*u.2.1+w.a*v.one.r ∧
    t.q*u.1.2 = t.Q*v.ell*u.2.2+w.a*v.two.r := by
  have he : delta u.2.1 u.2.2 u.1.1 u.1.2 = D := hd
  refine (recover_iff (he.symm ▸ hv.d : delta u.2.1 u.2.2 u.1.1 u.1.2 ≠ 0)).mpr ?_
  rw [he]
  exact ⟨h.recover_first,h.recover_second⟩

theorem left_offset (hv : Valid w D v) :
    v.one.r*(v.one.p*t.t-u.1.1) = t.Q*v.one.k := by
  have he := h.left
  simp [Tag.tCoord,Tag.α,Tag.leftDen,firstRow,Coord.reads,Coord.value,dot] at he
  apply mul_left_cancel₀ (mul_ne_zero hv.d hv.l)
  linear_combination -he - v.one.k*h.recover_second

theorem right_offset (hv : Valid w D v) :
    v.two.r*(v.two.p*t.t'-u.1.2) = t.Q*v.two.k := by
  have he := h.right
  simp [Tag.t'Coord,Tag.β,Tag.rightDen,lastRow,Coord.reads,Coord.value,dot] at he
  apply mul_left_cancel₀ (mul_ne_zero hv.d hv.l)
  linear_combination -he - v.two.k*h.recover_second

theorem first_line (hv : Valid w D v) (hd : volume u = D) :
    Equations w.a v.ell t.q t.Q u.2.1 u.1.1 t.n t.t v.one :=
  ⟨Tag.get_n _ _ _ hv.d h.q h.Q h.n,(h.columns hv hd).1,h.left_offset hv⟩

theorem last_line (hv : Valid w D v) (hd : volume u = D) :
    Equations w.a v.ell t.q t.Q u.2.2 u.1.2 t.n' t.t' v.two :=
  ⟨Tag.get_n _ _ _ hv.d h.q h.Q h.n',(h.columns hv hd).2,h.right_offset hv⟩

end Fits

end Amplification

end
end
end Complements
end

/- KloostermanComplements.RebuildLink -/
section
/-! # The periodic tests recover exactly a retained link -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def relink (e : Link) (q Q m n t : ℤ) : Link := (⟨q,n,m,e.1.p⟩,⟨Q,n,t,e.2.p⟩)

structure Transfer (w : Setting) (e : Link) (R q Q m b n t : ℤ) : Prop where
  modulus : TestMod w.a e.2.p (mark w e) R
  eqs : Equations w.a e.2.p q Q m b n t (mark w e)
  cq : e.1.q ≡ q [ZMOD R]
  cQ : e.2.q ≡ Q [ZMOD R]
  cm : e.1.m ≡ m [ZMOD R]
  cb : companion w e ≡ b [ZMOD R]
  ct : e.2.m ≡ t [ZMOD R]
  qb : q ∈ dyad w.Q
  Qb : Q ∈ dyad w.Q
  mb : m ∈ dyad w.M
  nb : n ∈ dyad w.N
  tb : t ∈ dyad w.M

variable {w : Setting} {e : Link} {R q Q m b n t : ℤ}

namespace Transfer
variable (h : Transfer w e R q Q m b n t) (he : Good w e)
include h

theorem product : productDiff (relink e q Q m n t) = ratio e*n := h.eqs.diff.symm

theorem ratio_eq : ratio (relink e q Q m n t) = ratio e := by
  rw [ratio,h.product]
  exact Int.mul_ediv_cancel _ (w.positive w.nRange h.nb).ne'

include he

theorem left_rel : q ∣ m*n-w.a := by
  have ht := (h.cm.mul_left e.1.p).sub h.cb
  have hd := (Int.ModEq.of_dvd h.modulus.single ht).dvd_iff.mp
    (Linked.eliminates (w := w) (e := e))
  exact (left_test (w.positive w.qRange h.qb).ne' he.rnz h.eqs.diff h.eqs.column).mpr hd

theorem right_rel : Q ∣ t*n-w.a := by
  have ht := (h.cq.mul_right (offset w e)).add ((h.cm.sub h.ct).mul_left (ratio e*e.2.p))
  have hd := (Int.ModEq.of_dvd h.modulus.square ht).dvd_iff.mp he.final_test
  exact (right_test (w.positive w.qRange h.Qb).ne' he.rnz
    h.eqs.diff h.eqs.column h.eqs.offset).mpr hd

theorem link : Linked w (relink e q Q m n t) := by
  refine ⟨⟨h.qb,h.nb,h.mb,he.left.p,coprime_shift
    (Int.ModEq.of_dvd h.modulus.fixed h.cq) he.left.cop,h.left_rel he⟩,
    ⟨h.Qb,h.nb,h.tb,he.right.p,coprime_shift
    (Int.ModEq.of_dvd h.modulus.fixed h.cQ) he.right.cop,h.right_rel he⟩,rfl,?_⟩
  rw [h.product]
  exact dvd_mul_left _ _

set_option maxRecDepth 6500 in
theorem good : Good w (relink e q Q m n t) := by
  refine ⟨h.link he,?_,he.distinct,?_,?_,?_,?_⟩
  · rw [h.product]
    exact mul_ne_zero he.rnz (w.positive w.nRange h.nb).ne'
  · exact fun hd => he.left_prime ((Int.ModEq.of_dvd h.modulus.aux h.cQ).dvd_iff.mpr hd)
  · exact fun hd => he.right_prime ((Int.ModEq.of_dvd h.modulus.common h.cq).dvd_iff.mpr hd)
  · rw [h.ratio_eq];exact he.long
  · rw [h.ratio_eq]
    change (m.gcd (ratio e):ℝ) ≤ w.H
    have hg : e.1.m.gcd (ratio e) = m.gcd (ratio e) :=
      gcd_shift (Int.ModEq.of_dvd h.modulus.single h.cm)
    rw [← hg];exact he.reduced

theorem companion_eq : companion w (relink e q Q m n t) = b := by
  rw [companion,h.ratio_eq]
  exact unique_second (w.positive w.qRange h.qb).ne' h.eqs.diff (h.left_rel he) h.eqs.column

theorem mark_eq : mark w (relink e q Q m n t) = mark w e := by
  refine RowTag.ext rfl h.ratio_eq ?_
  change offset w (relink e q Q m n t) = offset w e
  rw [offset,h.ratio_eq,h.companion_eq he]
  exact unique_slope (w.positive w.qRange h.Qb).ne' h.eqs.offset

end Transfer

end Amplification

end
end
end Complements
end

/- KloostermanComplements.RebuildDuo -/
section
/-! # The periodic transfer produces the same label on the target matrix -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}
variable {y : Duo} {d : ℕ}

theorem minor_volume (w : Setting) (z : Duo) : minor w z = volume (matrix w z) := rfl

set_option maxRecDepth 6500 in
theorem Selected.same_label (hz : Selected w z) (hy : Twice w y)
    (hd : minor w y = minor w z) (ht : tag w y = tag w z) : Selected w y := by
  have hn := ne_of_eq_of_ne hd hz.ne
  have hs : det (axisA w y) (axisB w y) ≠ 0 := by
    rw [axisA,axisB,ht,hd]
    exact hz.separate
  exact ⟨hy,hd.symm ▸ hz.large,sub_ne_zero.mpr
    ((rows_independent w.ne hy.first.right.ppos.ne' hn hy.first.rnz hy.last.rnz
      hy.first.right.qpos.ne' hy.recover_Q hy.first.offset_identity hy.lower_offset).mp hs)⟩

structure Moved (w : Setting) (z : Duo) (u : Frame) (t : Values) : Prop where
  mem : Selected w z
  det : volume u = minor w z
  reads : Fits w (minor w z) (tag w z) u t
  box : Ranges w u t
  mod : Congruent ((tag w z).tests w.a) (matrix w z) u (values z) t

theorem Moved.left (h : Moved w z u t) :
    Transfer w z.1 ((tag w z).tests w.a) t.q t.Q u.2.1 u.1.1 t.n t.t :=
  ⟨first_mod (tag w z) w.a,h.reads.first_line h.mem.valid h.det,h.mod.q,h.mod.Q,h.mod.m,
    h.mod.b,h.mod.left,h.box.q,h.box.Q,h.box.m,h.box.n,h.box.left⟩

theorem Moved.right (h : Moved w z u t) :
    Transfer w z.2 ((tag w z).tests w.a) t.q t.Q u.2.2 u.1.2 t.n' t.t' := by
  refine ⟨?_,?_,?_,?_,h.mod.m',h.mod.b',h.mod.right,h.box.q,h.box.Q,h.box.m',h.box.n',
    h.box.right⟩
  · rw [← h.mem.ell];exact last_mod (tag w z) w.a
  · rw [← h.mem.ell];exact h.reads.last_line h.mem.valid h.det
  · rw [← h.mem.q];exact h.mod.q
  · rw [← h.mem.Q];exact h.mod.Q

theorem Moved.rebuild (h : Moved w z u t) :
    ∃ y, Selected w y ∧ matrix w y = u ∧ tag w y = tag w z := by
  let y : Duo := (relink z.1 t.q t.Q u.2.1 t.n t.t,relink z.2 t.q t.Q u.2.2 t.n' t.t')
  have hy : Twice w y :=
    ⟨h.left.good h.mem.first,h.right.good h.mem.last,Prod.ext rfl (Prod.ext rfl h.mem.ell)⟩
  have hu : matrix w y = u := Prod.ext (Prod.ext (h.left.companion_eq h.mem.first)
     (h.right.companion_eq h.mem.last)) rfl
  have hd : minor w y = minor w z := by rw [minor_volume,hu,h.det]
  have ht : tag w y = tag w z :=
    Tag.ext rfl (h.left.mark_eq h.mem.first) (h.right.mark_eq h.mem.last)
  exact ⟨y,h.mem.same_label hy hd ht,hu,ht⟩

theorem Selected.transport (h : Selected w z) (hp : (tag w z).period w.a (minor w z) ∣ (d:ℤ))
    (hs : Shift d (matrix w z) u) (hd : volume u = minor w z)
    (hi : Plane.Columns.inside ((tag w z).faces w (minor w z)) u.1 u.2) :
    ∃ y, Selected w y ∧ matrix w y = u ∧ tag w y = tag w z := by
  obtain ⟨t,ht,he⟩ := h.fits.move hs hp
  have hm : Moved w z u t := ⟨h,hd,ht,(ht.intervals h.valid).mp hi,he⟩
  exact hm.rebuild

end Amplification

end
end
end Complements
end
