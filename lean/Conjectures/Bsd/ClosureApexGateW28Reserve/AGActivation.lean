import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Grid -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

abbrev Square (s : Spec ι) (m n : ℕ) := s.axes → Fin m × Fin n

omit [Fintype ι] in
@[simp] lemma card_square (s : Spec ι) (m n : ℕ) :
    Nat.card (Square s m n) = (m*n)^s.axes.card := by
  simp [Square,Nat.card_eq_fintype_card]

structure Grid (s : Spec ι) (B : Block G) where
  U : ℕ
  V : ℕ
  H : ℕ
  l : ℕ
  m : ℕ
  r : ℝ
  col : Square s H V × Fin l ↪ B.I
  row : Square s (H+U) U × Fin m ↪ B.R

def Block.load (B : Block G) := (B.Ry/B.Rx)^(dim ι+1)/B.t^dim ι

structure Grid.Good (L : Grid s B) : Prop where
  spec : s.Valid
  block : B.Valid s 1
  v : s.P ≤ L.V
  u : (1+B.t)*L.V ≤ L.U
  r_pos : 0 < L.r
  r_lt : L.r < 1
  trim : 1-s.q ≤ L.r ^ dim ι
  yield : 0 < Nat.card B.J →
    (1 - 200*s.q) * Nat.card B.I ≤ (L.H * (L.V : ℝ)) ^ s.axes.card * L.l
  size : Nat.card B.J ≤ s.q^2 * L.l
  rows : 0 < Nat.card B.J → (1+B.load)*L.l ≤ L.m

omit [Fintype ι] in
lemma Spec.Valid.cashbox (g : s.Valid) :
    0 < s.q ∧ s.q ≤ 1/10^6 ∧ 0 < s.h ∧ s.h ≤ s.q ∧
    0 < s.δ ∧ s.δ ≤ s.q*s.h ∧ 1/s.q ≤ s.P :=
  ⟨g.q_pos,g.q_le,g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.P_ge⟩

omit [Fintype ι] in
lemma Spec.Valid.P_big (g : s.Valid) : 10^6 ≤ s.P := by 
  apply le_trans _ g.P_ge
  rw [le_div_iff₀ g.q_pos]
  linarith only [g.q_le]

omit [Fintype ι] in
lemma Spec.Valid.P_pos (g : s.Valid) : 0 < s.P := lt_of_lt_of_le (by norm_num) g.P_big

namespace Grid

lemma round {D F X Y q b : ℝ} {J : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hD : 0 < D) (hF : 0 < F) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hb : 0 ≤ b)
    (hx : J*D ≤ q^3*X)
    (hy : 0 < J → (1-50*q)*(1+b)*(X/D) ≤ Y/F) :
    ∃ l m : ℕ, D*l ≤ X ∧ F*m ≤ Y ∧
      (0 < J → (1-200*q)*X ≤ D*l) ∧
      J ≤ q^2*l ∧
      (0 < J → (1+b)*l ≤ m) := by
  rcases J.eq_zero_or_pos with rfl | hJ
  · exact ⟨0,0,by simp [hX,hY]⟩
  specialize hy hJ
  rw [← le_div_iff₀ hD,mul_div_assoc] at hx
  simp_rw [← div_le_iff₀' hD,← le_div_iff₀' hD,← le_div_iff₀' hF,mul_div_assoc]
  generalize X/D = x, Y/F = y at *
  refine ⟨⌊(1-100*q)*x⌋₊,⌊y⌋₊,?_⟩
  have : 1 ≤ q*x := by 
    have j1 : (1:ℝ) ≤ J := Nat.one_le_cast.mpr hJ
    have x0 : 0 ≤ x := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hx) (by positivity : (0:ℝ) < q^3)
    exact (j1.trans hx).trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hq.le (by linarith) (by decide : (3:ℕ) ≠ 0)) x0)
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_right (zero_le_one.trans this) (by positivity)
  have y0 : 0 ≤ y := le_trans (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-50*q) (by positivity)) x0) hy
  have lf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1-100*q) x0)
  have ll := Nat.lt_floor_add_one ((1-100*q)*x)
  have yl := Nat.lt_floor_add_one y
  have this0 : 0 ≤ q*x := zero_le_one.trans this
  simp only [hJ,true_implies]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact lf.trans (by linarith only [this])
  · exact Nat.floor_le y0
  · linarith only [this, ll]
  · apply hx.trans
    rw [show q^3*x = q^2*(q*x) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [ll, this,mul_le_mul_of_nonneg_right hq' x0]) (sq_nonneg _)
  · apply (mul_le_mul_of_nonneg_left lf (by positivity : 0 ≤ 1+b)).trans
    linarith only [hy,yl,this,mul_nonneg hb this0]

lemma columns {P q D X J : ℝ}
    (hq : 0 < q) (hP : 1 ≤ P) (hbig : 1/q ≤ P)
    (hD : D ≤ P^100) (hJ : 0 ≤ J)
    (h : P^200 * J * 1 ≤ X) :
    J*D ≤ q^3*X := by
  rw [mul_one] at h
  calc
    _ ≤ (P*q)^3*(P^100*J) := by
      rw [mul_comm (P^100)]
      refine (mul_le_mul_of_nonneg_left hD hJ).trans ?_
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀ hq).mp hbig))
    _ = q^3 * (P^103 * J) := by ring
    _ ≤ q^3 * X := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (show 103 ≤ 200 by decide)) hJ) h)
      (by positivity)

lemma fraction {q T d f : ℝ} {n : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hf : 0 < f) (hn : n ≤ 12)
    (h : (1 - 3*q)*f ≤ T*d) :
    (1 - 50*q)*f^n ≤ (1-q)*T^n*d^n := by
  have nstep : 1 - 36*q ≤ (1-3*q)^n := by
    rw [sub_eq_add_neg 1 (3*q)]
    exact le_trans (by have k : (n:ℝ) ≤ 12 := (by exact_mod_cast hn); linarith only [mul_le_mul_of_nonneg_right k hq.le]) (one_add_mul_le_pow (by linarith) n)
  rw [mul_assoc, ← mul_pow]
  calc
    _ ≤ ((1-q)*(1-3*q)^n)*f^n := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left nstep (show 0 ≤ 1-q by linarith),hq,sq_nonneg q]) (by positivity)
    _ ≤ (1-q)*(T*d)^n := by
      rw [mul_assoc, ← mul_pow]
      have hq1 : 0 ≤ 1-q := by linarith
      have hq3 : 0 ≤ 1-3*q := by linarith
      gcongr

lemma rows {q D F X Y b T : ℝ} (hD : 0 < D) (hF : 0 < F)
    (hx : 0 ≤ X) (hb : 0 ≤ b)
    (e : (1-50*q)*F ≤ (1-q)*T*D)
    (h : (1-q)*X*T*(1+b) ≤ Y) :
    (1-50*q)*(1+b)*(X/D) ≤ Y/F := by
  rw [← mul_div_assoc, div_le_div_iff₀ hD hF]
  calc
    _ = ((1-50*q)*F)*(X*(1+b)) := by ring
    _ ≤ ((1-q)*T*D)*(X*(1+b)) := by gcongr
    _ = ((1-q)*X*T*(1+b))*D := by ring
    _ ≤ Y*D := by gcongr

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Windows -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

abbrev Key := Square s L.H (L.U*L.V)

def wx : Mom ι := fun k => L.r * (if k ∈ s.axes then B.w k / L.U else B.w k)
def wy : Mom ι := fun k => B.t * L.wx k
def wz : Mom ι := fun k => (1+B.t)*L.wx k

variable (a : L.Key)

def dx : Mom ι := fun k => if h : k ∈ s.axes then
  knot (B.w k) (Ink.x (a ⟨k,h⟩)) else 0

def dz : Mom ι := fun k => if h : k ∈ s.axes then
  knot (B.w k) (Ink.z (a ⟨k,h⟩)) else 0

def X (j : B.J) := rect (B.C j + L.dx a) L.wx
def Y := rect (B.D + L.dz a - L.dx a) L.wy
def Z (j : B.J) := rect (B.C j + B.D + L.dz a) L.wz

variable {L a} {j : B.J} {p q : Mom ι}

lemma add (hp : p ∈ L.X a j) (hq : q ∈ L.Y a) : p+q ∈ L.Z a j := by
  intro k
  have h := hp k
  have h' := hq k
  simp only [Pi.add_apply,Pi.sub_apply,wy,wz,abs_le] at h h' ⊢
  constructor <;> linarith

namespace Good

variable (g : L.Good)
include g

lemma facts (k) :
    0 < s.P ∧ s.P ≤ L.V ∧ (1+B.t)*L.V ≤ L.U ∧
    0 < B.t ∧ 0 < L.r ∧ L.r < 1 ∧ 0 < B.w k :=
  ⟨g.spec.P_pos,g.v,g.u,g.block.t_pos,g.r_pos,g.r_lt,g.block.w_pos k⟩

lemma wx_pos (k) : 0 < L.wx k := by unfold wx; split <;> (have := g.block.w_pos k; have := g.r_pos; have := g.spec.P_pos.trans_le g.v; have := (mul_pos (add_pos zero_lt_one g.block.t_pos) this).trans_le g.u; positivity)

lemma wy_pos (k) : 0 < L.wy k := mul_pos g.block.t_pos (g.wx_pos _)

lemma x_pin (hp : p ∈ L.X a j) (k : s.axes) :
    |p k - B.C j k - knot (B.w k) (Ink.x (a k))| < B.w k/L.U/2 := by
  have h := hp k
  simp [dx,wx,← sub_sub] at h
  have up := (mul_pos (add_pos zero_lt_one g.block.t_pos) (g.spec.P_pos.trans_le g.v)).trans_le g.u
  exact h.trans_lt (div_lt_div_of_pos_right (mul_lt_of_lt_one_left (div_pos (g.block.w_pos k) up) g.r_lt) (by norm_num))

lemma wfit (k) :
    (1+B.t) * (L.r * (B.w k / L.U)) < B.w k / L.V ∧
    B.t * (L.r * (B.w k / L.U)) < B.w k / L.V := by
  have f := g.facts k
  have wp : 0 < B.w k := g.block.w_pos k
  have up : 0 < (L.U:ℝ) := by exact (mul_pos (add_pos zero_lt_one g.block.t_pos) (g.spec.P_pos.trans_le g.v)).trans_le g.u
  have vp : 0 < (L.V:ℝ) := by exact g.spec.P_pos.trans_le g.v
  constructor <;> field_simp <;> (have l := mul_lt_of_lt_one_left (mul_pos (add_pos zero_lt_one g.block.t_pos) vp) g.r_lt; have u := l.trans_le g.u; have v := mul_lt_mul_of_pos_left u wp; have y := mul_pos g.r_pos vp; linarith only [v,y,u])

lemma z_pin (hp : p ∈ L.Z a j) (k : s.axes) :
    |p k - (B.C j k + B.D k) - knot (B.w k) (Ink.z (a k))| < B.w k/L.V/2 := by
  have h := hp k
  simp [dz,wz,wx] at h
  rw [sub_sub]
  refine h.trans_lt ?_
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mpr (g.wfit k).1

lemma x_dom (hp : p ∈ L.X a j) : p ∈ B.bx j := by
  intro k
  by_cases hk : k ∈ s.axes
  · have vp := g.x_pin hp ⟨k,hk⟩
    have w := abs_knot_add (g.block.w_pos k) (Ink.x (a ⟨k,hk⟩))
    dsimp only at vp
    rw [abs_lt] at vp
    have h := abs_le.mp (show |knot (B.w k) (Ink.x (a ⟨k,hk⟩))| ≤ B.w k/2 - B.w k/L.U/2 from le_sub_iff_add_le.mpr w)
    rw [abs_le]
    constructor <;> linarith only [vp.1,vp.2,h.1,h.2]
  · have h := hp k
    simp [dx,wx,hk] at h
    linarith only [h,mul_lt_of_lt_one_left (g.block.w_pos k) g.r_lt]

lemma z_interior (hp : p ∈ L.Z a j) : p ∈ interior (B.bz s j) := by
  refine rect_interior.mpr fun k => ?_
  by_cases hk : k ∈ s.axes
  · have vp := g.z_pin hp ⟨k,hk⟩
    have w := abs_knot_add (g.block.w_pos k) (Ink.z (a ⟨k,hk⟩))
    dsimp only at vp
    simp [Block.wz,hk]
    rw [abs_lt] at vp
    have h := abs_le.mp (show |knot (B.w k) (Ink.z (a ⟨k,hk⟩))| ≤ B.w k/2 - B.w k/L.V/2 from le_sub_iff_add_le.mpr w)
    rw [abs_lt]
    constructor <;> linarith only [vp.1,vp.2,h.1,h.2]
  · have h := hp k
    simp [dz,wz,wx,Block.wz,hk] at h ⊢
    linarith only [h,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (g.block.w_pos k) g.r_lt) (add_pos zero_lt_one g.block.t_pos)]

lemma z_dom (hp : p ∈ L.Z a j) : p ∈ B.bz s j :=
  interior_subset (g.z_interior hp)

lemma y_dom (hp : p ∈ L.Y a) : p ∈ B.by' s := by
  intro k
  have h := hp k
  have f := g.facts k
  by_cases hk : k ∈ s.axes
  · have d := Ink.close (a ⟨k,hk⟩) (g.block.w_pos k)
    simp [dz,dx,wy,wx,Block.wy,hk] at h ⊢
    have := g.wfit k
    have vp : B.w k/L.V ≤ B.w k/s.P := by exact div_le_div_of_nonneg_left (g.block.w_pos k).le g.spec.P_pos g.v
    have up : B.w k/L.U ≤ B.w k/s.P := by 
      exact div_le_div_of_nonneg_left (g.block.w_pos k).le g.spec.P_pos (g.v.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right g.block.t_pos.le)).trans g.u))
    replace this := this.2.trans_le vp
    rw [mul_div_assoc]
    rw [abs_le] at h d ⊢
    constructor <;> linarith only [vp,up,this,h,d]
  · simp [dz,dx,wy,wx,Block.wy,hk] at h ⊢
    linarith only [h,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (g.block.w_pos k) g.r_lt) g.block.t_pos]

end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Tints -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

variable (a : L.Key)

def column (i : Fin L.l) := L.col (fun k => Ink.left (a k),i)
def line (r : Fin L.m) := L.row (fun k => Ink.right (a k),r)

def sx (j : B.J) (p : Mom ι) :=
  ∑ k : s.axes, Ink.score (a k) (B.w k) (p k - B.C j k)

def sy (p : Mom ι) :=
  ∑ k : s.axes, (Ink.slope (a k) (B.w k) * (p k - B.D k) + Ink.fee (a k) (B.w k))

def sz (j : B.J) (p : Mom ι) :=
  ∑ k : s.axes, Ink.slope (a k) (B.w k) * (p k - (B.C j k + B.D k))

lemma sx_cont (j) : Continuous (L.sx a j) := by unfold sx Ink.score; fun_prop

lemma sy_cont : Continuous (L.sy a) := by unfold sy; fun_prop

lemma sz_cont (j) : Continuous (L.sz a j) := by unfold sz; fun_prop

lemma add_score (j p q) :
    L.sx a j p + L.sy a q = L.sz a j (p+q) := by
  rw [sx,sy,sz,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ink.score,Pi.add_apply]
  ring

variable {L a}

lemma Good.select (g : L.Good) {b c : L.Key} {j : B.J}
    {i i' : Fin L.l} {r r' : Fin L.m}
    (e : L.column a i = L.column b i') (f : L.line b r = L.line c r')
    {p q} (hp : p ∈ L.X a j) (hq : q ∈ L.Y b) (hz : p+q ∈ L.Z c j)
    (h : L.sx a j p + L.sy b q ≤ L.sz c j (p+q)) :
    a = c ∧ b = c ∧ i = i' ∧ r = r' := by
  obtain ⟨e1,e2⟩ := Prod.mk.inj (L.col.injective e)
  obtain ⟨f1,f2⟩ := Prod.mk.inj (L.row.injective f)
  rw [show L.sz c j (p+q) = L.sz b j (p+q) by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Ink.slope_eq (congrFun f1 k)],
    ← L.add_score b j,add_le_add_iff_right] at h
  have ab : a = b := by
    have pick (k : s.axes) := Ink.select (congrFun e1 k) (g.x_pin hp k)
    funext k
    apply (pick k).2
    by_contra ne
    exact h.not_gt (Finset.sum_lt_sum (fun i _ => (pick i).1)
      ⟨k,Finset.mem_univ k,lt_of_le_of_ne (pick k).1 ne⟩)
  subst a
  have bc : b = c := by
    funext k
    exact Ink.right_ext (congrFun f1 k)
      (knot_unique (g.z_pin (add hp hq) k) (g.z_pin hz k).le)
  exact ⟨bc,bc,e2,f2⟩

end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Facet -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

def Spec.tint (s : Spec ι) : Tint := ⟨s.q,s.h,s.δ,0⟩

omit [Fintype ι] in
lemma Spec.Valid.tint (g : s.Valid) : s.tint.Good :=
  ⟨g.h_pos,g.h_le,g.δ_pos,(show s.δ ≤ s.q by exact g.δ_le.trans (mul_le_of_le_one_right g.q_pos.le (g.h_le.trans (by linarith only [g.q_le])))),
    g.q_le,le_rfl,fun _ => g.δ_le⟩

namespace Grid
variable (L : Grid s B)

def α := (1-s.q)*dens ι B.Rx * ∏ k, L.wx k
def β := (1-s.q)*dens ι B.Ry * ∏ k, L.wy k

def chunk : Chunk := ⟨L.l,L.m,Nat.card B.J⟩
def lane : L.chunk.Lane ≃ B.J := (Finite.equivFin _).symm

variable (a : L.Key)

def x (i : B.I) (j : B.J) : Spot ι G.X :=
  ⟨L.X a j,B.x i j,B.fx i j,L.sx a j⟩
def y (r : B.R) (i : B.I) : Spot ι G.Y :=
  ⟨L.Y a,B.y r i,B.fy r i,L.sy a⟩
def z (r : B.R) (j : B.J) : Spot ι G.Z :=
  ⟨L.Z a j,B.z r j,B.fz r j,L.sz a j⟩

def facet : Facet G where
  c := L.chunk
  r := Sum.elim (fun _ => L.α) (fun _ => L.β)
  χ := B.χ
  x i j := L.x a (L.column a i) (L.lane j)
  y r i := L.y a (L.line a r) (L.column a i)
  z r j := L.z a (L.line a r) (L.lane j)

namespace Good

variable {L} (g : L.Good)
include g

lemma gx (i j) : Facet.GoodX G s.tint B.χ L.α (L.x a i j) := by
  have small := g.spec.cashbox
  have rig p (hp : p ∈ L.X a j) := g.x_dom hp none
  simp_rw [g.block.C_none,g.block.w_none] at rig
  have hi p (hp : p ∈ L.X a j) : 1/2 < p none := by linarith only [(abs_le.mp (rig p hp)).1,g.spec.h_le,g.spec.q_le]
  refine ⟨Spot.rect_good (by norm_num) hi (g.block.fx_cont ..) (L.sx_cont ..),
    Spot.rect_money (by norm_num) hi g.wx_pos g.spec.q_pos g.block.Rx_pos
      (fun _ hp => g.block.radius_x _ _ (g.x_dom hp)),
    fun _ hp => g.block.cover_x _ _ _ (g.x_dom hp),?_,
    fun h => (lt_irrefl (0:ℝ) h).elim,fun _ => rig⟩
  intro p hp
  change _ ≤ 2*s.q
  linarith only [rig p hp,g.spec.h_le,g.spec.q_pos]

lemma gy (r i) : Facet.GoodY G s.tint B.χ L.β (L.y a r i) := by
  have small := g.spec.cashbox
  have sh p (hp : p ∈ L.Y a) := g.block.vert_y p (g.y_dom hp)
  have hi p (hp : p ∈ L.Y a) : s.δ/2 < p none := by linarith only [(abs_le.mp (sh p hp)).1,mul_le_mul_of_nonneg_right g.spec.q_le g.spec.δ_pos.le,g.spec.δ_pos]
  refine ⟨Spot.rect_good (by exact half_pos g.spec.δ_pos) hi (g.block.fy_cont ..) (L.sy_cont ..),
    Spot.rect_money (by exact half_pos g.spec.δ_pos) hi g.wy_pos g.spec.q_pos g.block.Ry_pos
      (fun _ hp => g.block.radius_y _ (g.y_dom hp)),
    fun _ hp => g.block.cover_y _ _ _ (g.y_dom hp),sh,?_⟩
  intro p hp
  exact (g.block.χ_y p (g.y_dom hp)).trans (show _ ≤ s.h/2 by linarith only [g.spec.h_pos])

lemma gz (r j) : Facet.GoodZ G s.tint (L.z a r j) := by
  have small := g.spec.cashbox
  have rig p (hp : p ∈ L.Z a j) := g.z_dom hp none
  simp [g.block.C_none,g.block.D_none,Block.wz,g.spec.axes_none,g.block.w_none] at rig
  have hi p (hp : p ∈ L.Z a j) : 1/2 < p none := by linarith only [(abs_le.mp (rig p hp)).1,g.spec.δ_pos,g.spec.h_le,g.spec.q_le]
  refine ⟨Spot.rect_good (by norm_num) hi (g.block.fz_cont ..) (L.sz_cont ..),
    ?_,?_,fun _ => rig⟩
  · intro _ hp
    refine interior_mono ?_ (g.z_interior hp)
    exact fun p => g.block.cover_z _ _ _
  · intro p hp
    change _ ≤ 2*s.q
    have d := g.spec.δ_le.trans (mul_le_of_le_one_right g.spec.q_pos.le (g.spec.h_le.trans (by linarith only [g.spec.q_le])))
    have h := abs_le.mp (rig p hp)
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,d,g.spec.h_le,g.spec.δ_pos]

lemma rate_ratio : L.α = B.load * L.β := by
  have := g.block.Rx_pos
  have := g.block.Ry_pos
  have := g.block.t_pos
  simp only [α,β,Block.load,dens,wy,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,div_pow,dim]
  field_simp

lemma wet : L.chunk.Wet (L.facet a).r s.q := by
  have hq : 0 < 1-s.q := by linarith only [g.spec.q_le]
  have pa : 0 < L.α := mul_pos (mul_pos hq (dens_pos _ g.block.Rx_pos))
    (Finset.prod_pos fun _ _ => g.wx_pos _)
  have pb : 0 < L.β := mul_pos (mul_pos hq (dens_pos _ g.block.Ry_pos))
    (Finset.prod_pos fun _ _ => g.wy_pos _)
  refine ⟨g.spec.q_pos,by linarith only [g.spec.q_le],?_,fun hn =>
    Or.inr ⟨_,_,pa,pb,fun _ _ => rfl,fun _ _ => rfl,g.size,?_⟩⟩
  · rintro (_ | _)
    · exact pa
    · exact pb
  · rw [g.rate_ratio, add_comm,← one_add_mul,← mul_assoc,mul_comm _ (1+B.load)]
    exact mul_le_mul_of_nonneg_right (g.rows hn) pb.le

lemma facet : (L.facet a).Good s.tint :=
  ⟨g.wet _,fun _ _ => g.gx ..,fun _ _ => g.gy ..,fun _ _ => g.gz ..,
    fun _ _ _ => g.block.match_edge ..,
    fun _ _ _ _ hp _ hq =>
      ⟨add hp hq,g.block.score_eq _ _ _ _ (g.x_dom hp) _ (g.y_dom hq)
        (g.z_dom (add hp hq)),L.add_score ..⟩⟩

end Good
end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Flood -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

lemma fuel (a : L.Key) :
    (L.facet a).fuel = L.l * (Nat.card B.J * L.α) := by
  change (∑ _ : Fin L.l, ∑ _ : Fin (Nat.card B.J), L.α) = _
  simp

def ore (B : Block G) := Nat.card B.J * dens ι B.Rx * ∏ k, B.w k

variable {L} (g : L.Good)
include g

namespace Good

lemma total :
    (∑ᶠ a, (L.facet a).fuel) =
      ((L.H * (L.V:ℝ))^s.axes.card * L.l) *
        ((1-s.q) * L.r ^ dim ι) * ore B := by
  simp_rw [fuel]
  rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have v : (0:ℝ) < L.U := by exact (mul_pos (add_pos zero_lt_one g.block.t_pos) (g.spec.P_pos.trans_le g.v)).trans_le g.u
  have vol :
      (L.U : ℝ)^s.axes.card * (∏ k, L.wx k) =
        L.r ^ dim ι * ∏ k, B.w k := by
    have U : (L.U : ℝ)^s.axes.card =
        ∏ k, if k ∈ s.axes then (L.U:ℝ) else 1 := by
      rw [← Finset.prod_filter]; simp
    rw [U,dim,← Finset.card_univ,← Finset.prod_const,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold wx
    split <;> field_simp
  rw [Key,card_square,α,ore]
  push_cast
  linear_combination
    ((L.H : ℝ) * L.V)^s.axes.card * L.l * Nat.card B.J * (1-s.q) * dens ι B.Rx * vol

lemma flood :
    (1 - 10^4*s.q) * B.claim * s.h ≤
      (1 - 1000*s.q) * ∑ᶠ a, (L.facet a).fuel := by
  have he : B.claim * s.h = Nat.card B.I * ore B := by
    rw [Block.claim,ore,Fintype.prod_option,g.block.w_none]
    ring
  rw [g.total,mul_assoc _ B.claim,he,
    ← mul_assoc _ _ (ore B), ← mul_assoc _ _ (ore B)]
  rcases (Nat.card B.J).eq_zero_or_pos with h | h
  · simp [ore,h]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (dens_pos _ g.block.Rx_pos).le)
    (Finset.prod_nonneg fun _ _ => (g.block.w_pos _).le))
  have tiny := g.spec.cashbox
  have scalar :
      1 - 10^4*s.q ≤ (1 - 1000*s.q) * ((1-200*s.q) * ((1-s.q)*(1-s.q))) := by 
    have n : 0 ≤ 1-200*s.q := by linarith only [g.spec.q_le]
    have m : 0 ≤ 1-1000*s.q := by linarith only [g.spec.q_le]
    have l : 1-202*s.q ≤ (1-200*s.q)*((1-s.q)*(1-s.q)) := by
      linarith only [mul_le_mul_of_nonneg_left (show 1-2*s.q ≤ (1-s.q)*(1-s.q) by nlinarith [sq_nonneg s.q]) n,sq_nonneg s.q]
    linarith only [mul_le_mul_of_nonneg_left l m, sq_nonneg s.q, g.spec.q_pos]
  refine (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc _ ((1-200*s.q) * _), mul_right_comm (1-200*s.q)]
  have p : 0 ≤ 1 - 1000*s.q := by linarith only [g.spec.q_le]
  have q : 0 ≤ 1 - s.q := by linarith only [g.spec.q_le]
  gcongr _ * (?_ * (_ * ?_))
  · exact g.yield h
  · exact g.trim

end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Choice -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

namespace Grid

lemma sizes {q P t : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hP : 1/q ≤ P) (ht : 0 < t) (ht' : t ≤ P) :
    ∃ U V H : ℕ, P ≤ V ∧ (1+t)*V ≤ U ∧ (0:ℝ) < H ∧
      H * (V : ℝ) ≤ P^8 ∧
      (1 - 3*q) * ((H+(U:ℝ))*U) ≤ (1+t) * (H*(V:ℝ)) := by
  let V := ⌈P⌉₊
  let U := ⌈(1+t)*V⌉₊
  have hv : P ≤ V ∧ (V:ℝ) ≤ P+1 := ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by exact (ht.trans_le ht').le)).le⟩
  have hu : (1+t)*V ≤ U ∧ (U:ℝ) ≤ (1+t)*V + 1 := ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩
  have pbig : 10 ≤ P := (le_div_iff₀ hq |>.mpr (by linarith : 10*q ≤ 1)).trans hP
  have vp := (ht.trans_le ht').trans_le hv.1
  have vu : (V:ℝ) ≤ U := (le_mul_of_one_le_left vp.le (le_add_of_nonneg_right ht.le)).trans hu.1
  have up := vp.trans_le vu
  have mv : 1 ≤ q * V := by rw [mul_comm]; exact (div_le_iff₀ hq).mp (hP.trans hv.1)
  have mu := mv.trans (mul_le_mul_of_nonneg_left vu hq.le)
  refine ⟨U,V,U*V,hv.1,hu.1,?_,?_,?_⟩
  · rw [Nat.cast_mul]; exact mul_pos up vp
  · have p : 1 ≤ P := by linarith only [pbig]
    rw [Nat.cast_mul]
    rw [show P^8 = P^4*P^2*P^2 by ring]
    have vv : V ≤ P^2 := by nlinarith only [hv.2,pbig]
    have uu : U ≤ P^4 := by
      rw [show P^4 = (P^2)^2 by ring]
      have w : 1+t ≤ P^2-1 := by nlinarith only [pbig,ht']
      linarith only [hu.2,mul_le_mul w vv vp.le (by nlinarith only [pbig] : (0:ℝ) ≤ P^2-1),show 1 ≤ P^2 from one_le_pow₀ p]
    gcongr
  · have u : (1-q)*U ≤ (1+t)*V := by linarith only [hu.2,mu]
    have w : (1-q)*(U*V+(U:ℝ)) ≤ U*V := by linarith only [mul_le_mul_of_nonneg_left mv up.le, mul_nonneg hq.le up.le]
    rw [Nat.cast_mul,mul_left_comm (1+t)]
    have q1 : 0 ≤ 1-q := by linarith
    refine le_trans ?_ (mul_le_mul w u (by positivity) (by positivity))
    rw [mul_mul_mul_comm (1-q)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hq,sq_nonneg q]) (by positivity)

open Filter Topology

lemma trim {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - q ≤ r^n := by
  refine Eventually.exists (f := 𝓝[<] 1) ?_
  have e : ∀ᶠ r in 𝓝 (1:ℝ), 1-q < r^n :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp [hq])
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,eventually_nhdsWithin_of_eventually_nhds e]
    with r hr w using ⟨hr.1,hr.2,w.le⟩

omit [Fintype ι] in
lemma assign {m n k : ℕ} {T : Type} [Finite T]
    (h : (m * (n:ℝ))^s.axes.card * k ≤ Nat.card T) :
    Nonempty (Square s m n × Fin k ↪ T) := by
  let := Fintype.ofFinite T
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_prod,Nat.card_fin,card_square]
  exact_mod_cast h

lemma exists_good (g : s.Valid) (e : B.Valid s 1) :
    ∃ L : Grid s B, L.Good := by
  obtain ⟨U,V,H,v,u,h,d,p⟩ :=
    sizes g.q_pos g.q_le g.P_ge e.t_pos e.t_le
  have v' := g.P_pos.trans_le v
  have u' : (0:ℝ) < U := lt_of_lt_of_le (by have := e.t_pos; positivity) u
  let D := (H * (V:ℝ))^s.axes.card
  let F := ((H + (U:ℝ))*U)^s.axes.card
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hb : 0 ≤ B.load := by
    have := e.Rx_pos
    have := e.Ry_pos
    have := e.t_pos
    unfold Block.load
    positivity
  have p1 : 1 ≤ s.P := le_trans (by norm_num) g.P_big
  have dx : D ≤ s.P^100 := by
    refine (pow_le_pow_left₀ (by positivity) d _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ p1 (by have := g.axes_card; omega)
  have hx := columns g.q_pos p1 g.P_ge dx (by positivity) e.cols
  have fr := fraction g.q_pos g.q_le (by positivity) g.axes_card p
  obtain ⟨l,m,vx,vy,earn,sz,rr⟩ :=
    round g.q_pos g.q_le hD hF (by positivity) (by positivity) hb hx
      fun n => rows hD hF (by positivity) hb fr (e.rows (Nat.card_pos_iff.mp n).1)
  obtain ⟨r,r0,r1,rt⟩ := trim g.q_pos (dim ι)
  obtain ⟨col⟩ := assign vx
  unfold F at vy
  rw [← Nat.cast_add] at vy
  obtain ⟨row⟩ := assign vy
  exact ⟨⟨U,V,H,l,m,r,col,row⟩,g,e,v,u,r0,r1,rt,earn,sz,rr⟩

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.ACT.Light -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT

theorem Activates.light {claim : ℝ} (e : Activates A 1 claim) : Light A claim := by
  obtain ⟨C,g,h⟩ := e
  choose L gd using fun k => Grid.exists_good g.spec (g.block k)
  let P : Prism A :=
    { G := C.G, T := C.s.tint, K := (k : C.Key) × (L k).Key
      F := fun ka => (L ka.1).facet ka.2 }
  refine ⟨P,g.spec.tint,g.range,g.grouping,fun ka => (gd _).facet ka.2,?_,?_,?_⟩
  · intro a b c _ _ _ _ _ _ he
    exact g.chi a.1 b.1 c.1 _ _ _ _ _ _ he
  · rintro ⟨k,a⟩ ⟨l,b⟩ ⟨m,c⟩
    dsimp only [P,Grid.facet,Grid.x,Grid.y,Grid.z]
    intro i j r i' r' j' he p hp q hq hz hs
    have dx := (gd _).x_dom hp
    have dy := (gd _).y_dom hq
    have dz := (gd _).z_dom hz
    obtain ⟨wk,wl,ei,er,ej⟩ := g.select k l m _ _ _ _ _ _ he p dx q dy dz hs
    subst k
    subst l
    have wj := (L m).lane.injective (eq_of_heq ej)
    subst j'
    constructor
    · rw [eq_of_heq ei,eq_of_heq er]
      exact (g.block m).score_eq _ _ _ _ dx _ dy dz
    · intro ht
      obtain ⟨wa,wb,wi,wr⟩ := (gd _).select (eq_of_heq ei) (eq_of_heq er) hp hq hz ht
      subst a
      subst b
      exact ⟨rfl,rfl,heq_of_eq wi,heq_of_eq wr,HEq.rfl⟩
  · dsimp [P,Spec.tint]
    let := Fintype.ofFinite C.Key
    refine (mul_le_mul_of_nonneg_right h g.spec.h_pos.le).trans ?_
    rw [Cert.claim,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Fintype.sum_sigma,
      Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have w := (gd k).flood
    rw [finsum_eq_sum_of_fintype] at w
    rw [mul_comm _ (Real.log 2),mul_comm (1-1000*C.s.q) (Real.log 2),
      mul_assoc (Real.log 2),mul_assoc (Real.log 2),mul_assoc (Real.log 2)]
    exact mul_le_mul_of_nonneg_left w (by positivity)

end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Leak.Spirit -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}

namespace Pack
open Ping (Tray)
variable (P : Pack E A R I k) {a b M claim : ℝ}

lemma cap : Ping.cap E (A.repeatOn R (I × Fin k)) = xCap E A R I k + yCap E A R := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp [Ping.cap,Problem.Wire,Problem.repeatOn,Problem.color,xCap,yCap,
    finsum_eq_sum_of_fintype,Fintype.sum_sum_type,Fintype.sum_prod_type,
    ← Finset.sum_mul,Nat.card_eq_fintype_card]
  ring

lemma glow (ready : Ready A k a b M claim) (l : Nat.card I * k ≤ M) :
    Light (A.repeatOn R (I × Fin k)) (Nat.card R * Nat.card I * k * claim) := by
  rw [mul_assoc (Nat.card R : ℝ) _ (k : ℝ),
    show (Nat.card I : ℝ) * k = Nat.card (I × Fin k) by simp]
  have count : (Nat.card (I × Fin k) : ℝ) ≤ M := by simpa
  rcases ready.cert with e|e
  · exact (e.repeatOn R _ count).light
  · exact (e.repeatOn R _ count).light

theorem play (C : Call E)
    (ready : Ready A k a b M claim) (l : Nat.card I * k ≤ M)
    (live : τ.Live G P.all) (good : τ.Good G) :
    val E R I k a b claim ≤ τ.H G (output A P.f P.g) +
      (2*k + 1/a) * (xCap E A R I k + yCap E A R - τ.H G P.all) := by
  have pos := ready.a_pos
  have r : A.Range a (1-a) := by
    intro x y z e p hp q hq m u
    have f := ready.range x y z e p hp q hq m u
    exact ⟨f.1,f.2.trans (by linarith only [ready.a_le,ready.b_le])⟩
  have low := sub_nonneg.mpr ready.narrow
  obtain ⟨F,d⟩ := Ping.crowd (A.repeatOn R (I × Fin k)) τ.roots
  rw [val,mul_assoc,← cap]
  refine (mul_le_mul_of_nonneg_left (C F (glow ready l)) low).trans ?_
  refine (Ping.exchange P.typed (P.live live) good
    (P.release ready live good).settle pos (r.repeatOn R _) low
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ready.a_le) (by positivity)))
    (by positivity) F d).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (P.height live good)
    (show 0 ≤ 2*k + 1/a by positivity)]

end Pack
end Roll

theorem Call.spirit (C : Call E) : Spirit E where
  lower ready l good lf lg tx ty :=
    Roll.Pack.play ⟨_,_,tx,ty⟩ C ready l (lf.map₂ lg Prod.mk) good

end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Radar.Response -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

namespace Cabin
open Sheet

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}
variable {M : Model.{1} S (Cp two)} {x : M.Symbol α}
variable {c : Config S K α} {ts : Multiset (ATest S (Cp two) α)}

variable [Fintype A.Wire]

variable (r : g.Ready C d) (small : d ≤ 1/4)
variable (h : P.Shield d c) (acc : Accepts R c ts x) (ok : Valid c ts)
variable (j : B.F.Entry)
variable (tap : c.Holds (S.core beat) (P.air j))

include r h acc ok tap

lemma answer : High (B.J.h (Sigma.fst j)) ((M.act.e (frame a)) (B.J.Z j) (chord (B.joins j) (x.val ∘ P.pin))) := by
  have room : (B.J.h (Sigma.fst j)) ≤ (Real.log 2) := (g.low j.1).trans (by unfold beat; linarith [show 0 < (Real.log 2) by positivity])
  have k := ((P.mixed x j).weaken room).project (B.J.out j).cell
  rw [map_sub,map_add,map_sum] at k
  refine k.redo (.add ?_ (.sum ?_))
  · refine acc.wall ok (fun _ => unit_val _) ((h.air j).comp val)
      (dual ι (beat • Wind.coord none)) ?_ (B.J.out j).cell ?_
    · change c.Holds (here a _) _
      rw [here_vertical]; exact tap.comp val
    · intro t ht
      erw [dual_inner (beat • Wind.coord none) t]; exact g.level j t ht
  · intro y _
    have m := (h.clear r.pos acc ok (.inr ⟨j,y⟩)).project (B.J.out j).cell
    erw [map_sub,M.act.inter (frame a) (B.J.out j).cell (halo_cell _ r.pos),
      disjoint_iff_inter_eq_empty.mp (r.miss j y y.2).symm,M.act.empty,sub_zero] at m
    exact m.weaken room

include small

lemma receive : High (B.J.h (Sigma.fst j)) ((M.act.e (frame a)) (B.J.Z j) (x.eval (song B.J (g.desk r.pos) P.pin j))) := by
  have hi : (B.J.Z j) ⊆ ((frame a)).above 1 := by
    intro t ht
    change (1 : ℝ) < t.fst
    exact lt_trans (show 1 < 1 + 10 * B.T.q by linarith [g.tint.q_pos])
      (g.margin j t (subset_closure ht)).2.1
  have above (k : Sector ι) : halo k d ⊆ ((frame a)).above (-(1/4)) := by
    intro t ht
    have p := Sector.pos ht
    rw [Pi.add_apply,tip_none,mom_none] at p
    change -(1/4) < t.fst
    linarith
  let z (i) := (M.act.e (frame a)) (halo (A.color i) d) (x.val (P.pin i))
  have tone : High (B.J.h (Sigma.fst j)) ((M.act.e (frame a)) (B.J.Z j) (chord (B.joins j) z)) := by
    have dif : High (Real.log 2) (chord (B.joins j) (x.val ∘ P.pin) - chord (B.joins j) z) :=
      .relative (P.sound x) (fun i => (P.sound x i).project (halo_cell _ r.pos))
        (h.focal r.pos acc ok) _
    have t := dif.project (B.J.out j).cell
    rw [map_sub] at t
    exact (t.weaken ((g.low j.1).trans (by unfold beat; linarith [show 0 < (Real.log 2) by positivity]))).undo
      (answer r h acc ok j tap)
  convert tone using 1
  symm
  rw [chord,song,read_total _ x.eval (by simp [Model.Symbol.eval]) (by intros; rfl),map_sum,map_sum]
  refine Finset.sum_congr rfl fun ⟨i,k⟩ hp => ?_
  refine local_pair M.act (halo_cell _ r.pos) (halo_cell _ r.pos) (B.J.out j).cell
    zero_lt_one hi (above _) (above _) (((frame a)).slab_cell (g.band i)) (((frame a)).slab_cell (g.band k))
    (fun p pp q pq pz => ?_) (x.val (P.pin i)) (x.val (P.pin k))
  obtain ⟨l,u⟩ := r.capture j i k (mem_pairs.mp hp) p pp q pq pz
  exact ⟨l.1,u.1⟩

omit acc

lemma free : R.cost c (ts + {ask B.J (g.desk r.pos) P.pin j}) ≤ R.cost c ts := by
  have held := ask_held B.J (g.desk r.pos) h.pin j
  refine (R.add_test ok held 0 0 (by simp) ?_).trans (by simp)
  obtain ⟨M,x,acc⟩ := receiver R ok
  simp only [ask,sub_zero,zero_mul,add_zero]
  intro U sub u y ry
  refine (acc.cut (w := (song B.J (g.desk r.pos) P.pin j)) held (F := (frame a)) u).mpr ?_
  rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · rw [M.act.empty]; exact .zero
  have t := (receive r small h acc ok j tap).project u
  rw [M.act.inter (frame a) u (B.J.out j).cell,inter_eq_left.mpr sub] at t
  exact t.weaken (ry q hq)

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Radar.Charge -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

namespace Cabin
open Sheet

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}
variable {M : Model.{1} S (Cp two)} {x : M.Symbol α}
variable {c : Config S K α} {ts : Multiset (ATest S (Cp two) α)}

lemma drop_tests (R : Arena H v) (ok : Valid c ts) {us} (ok' : Valid c (ts+us)) :
    R.cost c ts ≤ R.cost c (ts+us) := by
  simpa using R.mono ok (d := 0) (us := us) (by simpa)

omit [NumberField K] [Finite α] [Nonempty α] in
lemma valid_add {z : ATest S (Cp two) α} (ok : Valid c ts) (tz : z.Held c) :
    Valid c (ts + {z}) := by
  refine ⟨ok.config,?_⟩
  simpa [or_imp,forall_and] using And.intro ok.held tz

variable (g) (hd : 0 < d) (i : A.Wire)

def fee (g : B.Good) (d : ℝ) (i : A.Wire) :=
  ((frame a)).mass (g.area d i) * (-(2*beat)) + ((frame a)).moment (g.area d i) * B.depth i

def tilt (P : Cabin C α) : ATest S (Cp two) α :=
  { full (g.desk hd) P.pin i with h := 0, d := B.depth i }

lemma room : B.depth i * (g.band i).b ≤ (Real.log 2) := by
  rw [g.depth_end]
  unfold beat
  linarith [show 0 < (Real.log 2) by positivity]

variable (R)

lemma cost_tilt (ok : Valid c ts) (h : P.Shield d c)
    (mem : full (g.desk hd) P.pin i ∈ ts) :
    R.cost c (ts + {P.tilt g hd i}) ≤ R.cost c ts + fee g d i := by
  refine R.add_test ok (t := P.tilt g hd i) (h.pin i) (-(2*beat)) (B.depth i) ?_ ?_
  · intro t ht
    rw [add_comm, ← sub_eq_add_neg, sub_nonneg, ← g.depth_start i]
    exact mul_le_mul_of_nonneg_left ht.1.1.le (g.depth_pos i).le
  · simpa [tilt,full,Good.desk] using R.test ok mem

lemma invoiced (ok : Valid c ts) (h : P.Shield d c) (mem : P.tilt g hd i ∈ ts) :
    Meets (R.N c ts 0) (.leaf (P.pin i)) (frame a) (((frame a)).slab (g.band i)) (B.depth i * ·) := by
  obtain ⟨M,x,acc⟩ := receiver R ok
  intro U sub u b low
  refine (acc.cut (w := .leaf (P.pin i)) (h.pin i) u).mpr ?_
  rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · rw [M.act.empty]
    exact .zero
  rw [Model.Symbol.eval]
  have mono : b ≤ (Real.log 2) := (low q hq).trans
    ((mul_le_mul_of_nonneg_left (sub hq).2.le (g.depth_pos i).le).trans (room g i))
  have k := ((h.focal hd acc ok i).weaken mono).project u
  rw [map_sub,M.act.inter (frame a) u (halo_cell _ hd)] at k
  exact k.redo ((acc.cut (w := .leaf (P.pin i)) (h.pin i)
    (u.inter (halo_cell _ hd))).mp (R.test ok mem (U ∩ halo (A.color i) d) (fun _ h => ⟨sub h.1,h.2⟩)
    _ b (fun t ht => (low t ht.1).trans (le_of_eq (zero_add _).symm))))

def bool (z : ZMod 2) := decide (z.val = 1)
lemma bool_inj : Function.Injective bool := by
  intro x y; fin_cases x <;> fin_cases y <;> first | intro; rfl | decide
lemma val_bool (z : ZMod 2) : (if bool z then (1:Cp two) else 0) = val z := by
  rcases show z.val = 0 ∨ z.val = 1 by fin_cases z <;> decide with a|a <;> simp [bool,val,a]

variable {ε : ℝ}

def bill (P : Cabin C α) : Config S K α :=
  Config.record (S.core (B.depth i)) (P.wire i)

lemma pays [WAPI] (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ {α : Type} [Finite α] [Nonempty α] {P : Cabin C α}
      {c : Config S K α} {ts}, Valid c ts → P.Shield d c →
      c.Holds (S.core (-t)) (P.wire i) →
      full (g.desk hd) P.pin i ∈ ts → Valid (c + P.bill i) ts →
      R.cost (c + P.bill i) ts ≤ R.cost c ts + (fee g d i + ε) := by
  obtain ⟨t,ht,copy⟩ := Hoist.copy (frame a) (g.band i) (by norm_num [two,Good.band])
    (g.depth_pos i) (by simpa [two] using room g i) R he
  refine ⟨t,ht,?_⟩
  intro α _ _ P c ts ok h wall mem ok'
  let z := P.tilt g hd i
  refine (drop_tests R ok' (valid_add (z := z) ok' (h.pin i).add)).trans ?_
  rw [← add_assoc]
  refine le_trans ?_ (add_le_add_left (cost_tilt g R hd i ok h mem) ε)
  have ok2 := valid_add (z := z) ok (h.pin i)
  rw [bill,Config.record_congr (bool ∘ P.wire i) (fun _ _ => bool_inj.eq_iff.symm)]
  apply copy ok2 ((h.held (.inl i)).comp bool) (wall.comp bool)
  convert invoiced g R hd i ok2 h
    (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self z))) using 2
  exact funext fun _ => val_bool _

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Radar.Rate -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}

abbrev charge (H : Config.Costs S K) (v : FinEmb K two) :=
  H.cost (α := α) (.fin ⟨two,v⟩)

variable [Fintype A.Wire]

open Cabin Sheet

variable (R)
variable (r : g.Ready C d)

include r

lemma sent (small : d ≤ 1/4) {c : Config S K α} (ok : c.Valid) (h : P.Shield d c) :
    R.cost c (0 + Ask B.J (g.desk r.pos) P.pin) ≤ (charge H v) (c + P.Out K) := by
  have ox := ok.add (P.good_Out K)
  have seq (s : Multiset B.F.Entry) :
      let ts := s.map (ask B.J (g.desk r.pos) P.pin)
      Valid (c + P.Out K) ts ∧ R.cost (c + P.Out K) ts ≤ (charge H v) (c + P.Out K) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨⟨ox,by simp⟩,(R.base ox).le⟩
    | cons j s ih =>
      dsimp only
      rw [Multiset.map_cons,← Multiset.singleton_add,add_comm _ (s.map _)]
      refine ⟨valid_add ih.1 (ask_held _ _ h.add.pin j),
        (free r small h.add ih.1 j ?_).trans ih.2⟩
      exact (Config.holds_sum (Finset.mem_univ j) Config.holds_record).add_left
  refine le_trans ?_ (seq Finset.univ.val).2
  have t := R.mono (ask_valid B.J (g.desk r.pos) h.pin (ts := 0) ⟨ok,by simp⟩)
    (d := P.Out K) (us := 0) (by simpa [Ask] using (seq Finset.univ.val).1)
  simpa only [Ask, zero_add, add_zero] using t

lemma kept [WAPI] :
    ∃ t, (∀ i, 0 ≤ t i) ∧
      ∀ {α : Type} [Finite α] [Nonempty α] (P : Cabin C α) (c : Config S K α), c.Valid →
        P.Shield d c → P.Back t c →
        (charge H v) (c + P.In K) ≤ R.cost c (0 + Full (g.desk r.pos) P.pin) + ∑ i, (fee g d i + d) := by
  choose t pos pay using fun i => pays (C := C) g R r.pos i r.pos
  refine ⟨t,pos,?_⟩
  intro α _ _ P c ok h b
  let ts := 0 + Full (g.desk r.pos) P.pin
  have valid (x : Config S K α) (gx : x.Good) : Valid (c+x) ts :=
    full_valid (g.desk r.pos) h.add.pin ⟨ok.add gx,by simp⟩
  rw [charge, ← R.base (ok.add (P.good_In K))]
  refine (drop_tests R ⟨ok.add (P.good_In K),by simp⟩
    (valid _ (P.good_In K))).trans ?_
  suffices seq : ∀ (s : Finset A.Wire),
      R.cost (c + ∑ i ∈ s, P.bill i) ts ≤ R.cost c ts + ∑ i ∈ s, (fee g d i + d) from
    seq Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_comm (P.bill i), ← add_assoc, add_comm (fee g d i + d), ← add_assoc]
    refine (pay i (valid _ (by simp [bill])) h.add (b.add i) ?_ ?_).trans
      (add_le_add_left ih _)
    · simp [ts,Full]
    · rw [add_assoc]
      exact valid _ (by simp [bill])

omit r
variable {R}

open Topology

theorem radar [WAPI] (bank : Bank R) (g : B.Good) (C : B.Coast) : Radar H v C := by
  let loss (d) := ∑ i, (B.depth i * (frame a).moment (g.area d i) + d)
  have lim : Tendsto (fun d => B.J.credit - loss d) (𝓝[>] 0) (𝓝 (B.J.credit - B.toll)) :=
    by
      have id : Tendsto (fun d => d) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      unfold toll loss
      apply tendsto_const_nhds.sub
      apply tendsto_finsetSum
      intro i _
      simpa using ((g.moment_limit i).const_mul (B.depth i)).add id
  intro p hp
  have sm : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1/4 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num))
  obtain ⟨d,r,small,win⟩ := ((g.ready C).and
    (sm.and (lim.eventually (lt_mem_nhds hp)))).exists
  change p < B.J.credit - loss d at win
  obtain ⟨t,pos,income⟩ := kept R r
  refine ⟨d,t,r.pos,pos,?_⟩
  intro α _ _ P c ok h b
  have loss_eq : loss d = (g.desk r.pos).cap + ∑ i, (fee g d i + d) := by
    rw [Desk.cap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Good.desk,fee]
    ring
  rw [loss_eq] at win
  change (charge H v) (c + P.In K) + p ≤ (charge H v) (c + P.Out K)
  linarith only [win, income P c ok h b, sent R r small ok h,
    bank.earn g.bank (g.fits r.pos) (ts := 0) ⟨ok,by simp⟩ h.pin P.unit]

end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Relay.Call -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Ping ANG

variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {v : FinEmb E.K Beacon.two} {R : Arena E.C v}

theorem call [WAPI] (bank : Bank R) : Call E := by
  intro A P x h
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  obtain ⟨B,g,k⟩ := h.shine E.a
  apply le_of_mul_le_mul_left _ (div_pos beat_pos E.D_pos)
  refine le_trans ?_ (credit P g (Beacon.radar bank g))
  refine le_trans ?_ (div_le_div_of_nonneg_right k E.Z_pos.le)
  have hp := E.D_pos
  have hz := E.Z_pos
  exact le_of_eq (by field_simp)

end OAI.NumberTheory.EllipticRank.Apex
end
end
